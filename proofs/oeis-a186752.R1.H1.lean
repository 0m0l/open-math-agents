import OMAReductions.R_oeis_a186752_R1
import Mathlib

/-!
# Sharp routing by rotation and adjacent exchange

The argument follows the upper bound in Sofia Alaniya, Uniqueness of the
furthest element in a Cayley graph of the symmetric group, 2612.00382v2,
Sections 2 to 4, building on the earlier work of Uskov and coauthors.
This is a new formalization. The proof uses a maximal proper closed set
to define the principal cycles, a colouring argument for inversion counts,
and discrete sums to control the cost of leaving a gap.

Concord team
* Codex 4e1cd5b1 and collaborators formalized the decomposition into cycles,
  assembly, gap estimates, complementary arcs and final deduction.
* Codex d6d80914 formalized the realization of periodic lifts and the
  inversion estimate by reducing the number of active labels.
* Antigravity 62c1c436 formalized deletion of exchanges, the minimizing lift,
  interval inequalities, the two-block construction and the case of one
  crossing per edge.
-/

namespace Alaniya
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

def dest (D : Fin n → ℤ) (x : Fin n) : Fin n := x + (D x : Fin n)
def Valid (D : Fin n → ℤ) : Prop := Function.Bijective (dest D)

def cross (D : Fin n → ℤ) (a i : Fin n) : Prop :=
  ((a-i).val : ℤ) < D i ∨ ((i-(a+1)).val : ℤ) < - D i

open Classical in
noncomputable def crossings (D : Fin n → ℤ) (a : Fin n) : ℕ :=
  (univ.filter (cross D a)).card

def Reach (D : Fin n → ℤ) (a : Fin n) : Prop :=
  ∀ A : Fin n → Prop, A a → A (a+1) →
    (∀ i, A i → ∀ b, cross D b i → A b ∧ A (b+1)) →
    ∀ i, D i ≠ 0 → A i

def step (a : Fin n) (x : ℤ) : ℤ :=
  if (x : Fin n) = a then x+1 else if (x : Fin n) = a+1 then x-1 else x

def turn (c : Fin 3) : ℤ := if c = 0 then 1 else if c = 1 then -1 else 0

def run (a : Fin n) : List (Fin 3) → ℤ → ℤ
  | [], x => x
  | c::w, x => run (a+(turn c : Fin n)) w (if c = 2 then step a x else x)

def rots (w : List (Fin 3)) := (w.filter (fun c => c != 2)).length

def Realizes (D : Fin n → ℤ) (a : Fin n) (w : List (Fin 3)) : Prop :=
  ∀ x : ℤ, run a w x = x + D (x : Fin n)

def Realization : Prop :=
  ∀ (n : ℕ) [NeZero n], 4 ≤ n →
    ∀ (D : Fin n → ℤ) (a : Fin n) (ω : ℤ), Valid D →
      (∀ i, |D i| < (n:ℤ)) → (∑ i, D i) = (n:ℤ)*ω → Reach D a →
      ∃ w : List (Fin 3), Realizes (fun i => D i - ω) a w ∧
        (w.map turn).sum = ((n:ℤ)-1)*ω ∧
        rots w + crossings D a = ∑ i, (D i).natAbs

/-!
## Lemma 2 (Deleting Redundant Exchanges), Word-to-Perm Bridge, and Lemma 3 (Minimizing Lift)
-/

def inv (D : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then (((j.val : ℤ) + D j - ((i.val : ℤ) + D i)) / (n : ℤ)).natAbs else 0

omit [NeZero n] in
lemma inv_add_const (D : Fin n → ℤ) (z : ℤ) :
    inv (fun i => D i + z) = inv D := by
  unfold inv
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · congr 2; ring
  · rfl

omit [NeZero n] in
lemma inv_zero : inv (fun _ : Fin n => (0 : ℤ)) = 0 := by
  unfold inv
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with hlt
  · have hlt' : i.val < j.val := hlt
    have hj : j.val < n := j.isLt
    have hd : ((j.val : ℤ) + 0 - ((i.val : ℤ) + 0)) / (n : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [hd]; rfl
  · rfl

section Lemma2

private lemma rots_nil : rots [] = 0 := rfl

private lemma rots_cons (c : Fin 3) (w : List (Fin 3)) :
    rots (c :: w) = (if c = 2 then 0 else 1) + rots w := by
  unfold rots
  by_cases h : c = 2
  · subst h; simp
  · simp [h]; omega

private lemma rots_append (w1 w2 : List (Fin 3)) :
    rots (w1 ++ w2) = rots w1 + rots w2 := by
  unfold rots
  rw [List.filter_append, List.length_append]

private lemma int_dvd_sub_of_emod_eq {a b m : ℤ} (h : a % m = b % m) : m ∣ a - b :=
  Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)

private lemma intCast_fin_eq_iff {n : ℕ} [NeZero n] (x : ℤ) (a : Fin n) :
    (x : Fin n) = a ↔ x % (n : ℤ) = (a.val : ℤ) := by
  have hn : 0 < n := NeZero.pos n
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hred : (x : Fin n) = ((x % (n : ℤ) : ℤ) : Fin n) := by
    have hq := Int.mul_ediv_add_emod x (n : ℤ)
    conv_lhs => rw [← hq]
    push_cast
    rw [Fin.natCast_self, zero_mul, zero_add]
  have hnn : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x hn0
  have hlt : x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x (by omega)
  let r : ℕ := Int.toNat (x % (n : ℤ))
  have hr_cast : (r : ℤ) = x % (n : ℤ) := Int.toNat_of_nonneg hnn
  have hr_lt : r < n := by omega
  have hfin : (x : Fin n) = ⟨r, hr_lt⟩ := by
    rw [hred, ← hr_cast, Int.cast_natCast]
    ext
    simp [Fin.val_natCast, Nat.mod_eq_of_lt hr_lt]
  rw [hfin]
  constructor
  · intro h
    have hv : r = a.val := congrArg Fin.val h
    omega
  · intro h
    apply Fin.ext
    dsimp only
    omega

private lemma fin_ne_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) : a ≠ a + 1 := by
  intro h
  have h1 : (1 : Fin n) = 0 := by
    have := congrArg (fun z : Fin n => z - a) h
    simpa using this.symm
  have hval : (1 : Fin n).val = (0 : Fin n).val := congrArg Fin.val h1
  have h0v : (0 : Fin n).val = 0 := rfl
  have h1v : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  omega

private lemma step_invol {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) (x : ℤ) :
    step a (step a x) = x := by
  have hne := fin_ne_add_one hn a
  unfold step
  by_cases h1 : (x : Fin n) = a
  · rw [if_pos h1]
    have h1' : ((x + 1 : ℤ) : Fin n) = a + 1 := by push_cast; rw [h1]
    rw [if_neg (by rw [h1']; exact hne.symm), if_pos h1']
    ring
  · rw [if_neg h1]
    by_cases h2 : (x : Fin n) = a + 1
    · rw [if_pos h2]
      have h2' : ((x - 1 : ℤ) : Fin n) = a := by push_cast; rw [h2]; ring
      rw [if_pos h2']
      ring
    · rw [if_neg h2, if_neg h1, if_neg h2]

private def stepPerm {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) : Equiv.Perm ℤ where
  toFun := step a
  invFun := step a
  left_inv := step_invol hn a
  right_inv := step_invol hn a

private lemma stepPerm_apply {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) (x : ℤ) :
    stepPerm hn a x = step a x := rfl

private def IsPeriodic (n : ℕ) (H : Equiv.Perm ℤ) : Prop :=
  ∀ i : ℤ, H (i + n) = H i + n

private lemma isPeriodic_add_mul {n : ℕ} {H : Equiv.Perm ℤ} (hH : IsPeriodic n H) (i k : ℤ) :
    H (i + k * n) = H i + k * n := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show i + (↑k + 1) * ↑n = (i + ↑k * ↑n) + ↑n by ring, hH, ih]
    ring
  | pred k ih =>
    have h1 := hH (i - (↑k + 1) * ↑n)
    rw [show i - (↑k + 1) * ↑n + ↑n = i - ↑k * ↑n by ring] at h1
    rw [show i + (-↑k - 1) * ↑n = i - (↑k + 1) * ↑n by ring]
    rw [show i + (-↑k) * ↑n = i - ↑k * ↑n by ring] at ih
    linarith

private lemma isPeriodic_one (n : ℕ) : IsPeriodic n 1 := fun _ => rfl

private lemma isPeriodic_mul {n : ℕ} {H1 H2 : Equiv.Perm ℤ}
    (h1 : IsPeriodic n H1) (h2 : IsPeriodic n H2) : IsPeriodic n (H1 * H2) := by
  intro i
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h2 i, h1 (H2 i)]

private lemma isPeriodic_stepPerm {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) :
    IsPeriodic n (stepPerm hn a) := by
  intro x
  have hmod : ((x + (n : ℤ) : ℤ) : Fin n) = (x : Fin n) := by
    push_cast; rw [Fin.natCast_self, add_zero]
  simp only [stepPerm_apply, step, hmod]
  split_ifs <;> ring

private lemma periodic_finCast_eq_iff {n : ℕ} [NeZero n] {H : Equiv.Perm ℤ}
    (hH : IsPeriodic n H) (x y : ℤ) :
    (H x : Fin n) = (H y : Fin n) ↔ (x : Fin n) = (y : Fin n) := by
  have hiff (u v : ℤ) : (u : Fin n) = (v : Fin n) ↔ (n : ℤ) ∣ u - v := by
    rw [intCast_fin_eq_iff u (v : Fin n)]
    have hv := (intCast_fin_eq_iff v (v : Fin n)).mp rfl
    rw [← hv]
    exact ⟨fun h => int_dvd_sub_of_emod_eq h, fun h => Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd h)⟩
  rw [hiff, hiff]
  constructor
  · rintro ⟨k, hk⟩
    have hHx : H x = H (y + k * n) := by rw [isPeriodic_add_mul hH]; linarith
    have hxy : x = y + k * n := H.injective hHx
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    have hxy : x = y + k * n := by linarith
    rw [hxy, isPeriodic_add_mul hH]
    exact ⟨k, by ring⟩

private def invPerm (n : ℕ) (H : Equiv.Perm ℤ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then ((H (j.val : ℤ) - H (i.val : ℤ)) / (n : ℤ)).natAbs else 0

private lemma invPerm_eq_inv {n : ℕ} [NeZero n] (D : Fin n → ℤ) (H : Equiv.Perm ℤ)
    (hH : ∀ x : ℤ, H x = x + D (x : Fin n)) :
    invPerm n H = inv D := by
  unfold invPerm inv
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · rw [hH (j.val : ℤ), hH (i.val : ℤ)]
    simp
  · rfl

private lemma invPerm_one (n : ℕ) : invPerm n 1 = 0 := by
  unfold invPerm
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with hlt
  · have hlt' : i.val < j.val := hlt
    have hj : j.val < n := j.isLt
    change (((j.val : ℤ) - (i.val : ℤ)) / (n : ℤ)).natAbs = 0
    have hd : ((j.val : ℤ) - (i.val : ℤ)) / (n : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [hd]; rfl
  · rfl

private lemma ediv_add_one_of_emod_lt {a m : ℤ} (hm : 0 < m)
    (h : a % m + 1 < m) : (a + 1) / m = a / m := by
  have hq := Int.mul_ediv_add_emod a m
  have hnn := Int.emod_nonneg a (by omega : m ≠ 0)
  have h1 : a + 1 = m * (a / m) + (a % m + 1) := by linarith
  rw [h1, Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) h, add_zero]

private lemma ediv_sub_one_of_emod_pos {a m : ℤ} (hm : 0 < m)
    (h : 0 < a % m) : (a - 1) / m = a / m := by
  have hq := Int.mul_ediv_add_emod a m
  have hlt := Int.emod_lt_of_pos a hm
  have h1 : a - 1 = m * (a / m) + (a % m - 1) := by linarith
  have hzero : (a % m - 1) / m = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [h1, Int.mul_add_ediv_left _ _ (by omega), hzero, add_zero]

private lemma invPerm_stepPerm_aux {n : ℕ} [NeZero n] (hn : 2 ≤ n) {H : Equiv.Perm ℤ}
    (hH : IsPeriodic n H) (J : ℤ) :
    (H.symm J < H.symm (J + 1) → invPerm n (stepPerm hn (J : Fin n) * H) = invPerm n H + 1) ∧
    (H.symm (J + 1) < H.symm J → invPerm n (stepPerm hn (J : Fin n) * H) + 1 = invPerm n H) := by
  have hn0 : (0 : ℤ) < n := by omega
  let aJ : Fin n := (J : Fin n)
  have hneJ : aJ ≠ aJ + 1 := fin_ne_add_one hn aJ
  have hJ1 : ((J + 1 : ℤ) : Fin n) = aJ + 1 := by simp [aJ]
  let u := H.symm J
  let v := H.symm (J + 1)
  have hHu : H u = J := H.apply_symm_apply J
  have hHv : H v = J + 1 := H.apply_symm_apply (J + 1)
  let i0 : Fin n := (u : Fin n)
  let j0 : Fin n := (v : Fin n)
  let qu : ℤ := u / (n : ℤ)
  let qv : ℤ := v / (n : ℤ)
  have hi0_mod : u % (n : ℤ) = (i0.val : ℤ) := (intCast_fin_eq_iff u i0).mp rfl
  have hj0_mod : v % (n : ℤ) = (j0.val : ℤ) := (intCast_fin_eq_iff v j0).mp rfl
  have hu_eq : u = (i0.val : ℤ) + qu * (n : ℤ) := by
    have := Int.mul_ediv_add_emod u (n : ℤ); linarith
  have hv_eq : v = (j0.val : ℤ) + qv * (n : ℤ) := by
    have := Int.mul_ediv_add_emod v (n : ℤ); linarith
  have hHi0 : H (i0.val : ℤ) = J - qu * (n : ℤ) := by
    have h1 : H u = H (i0.val : ℤ) + qu * (n : ℤ) := by
      rw [hu_eq, isPeriodic_add_mul hH]
    linarith
  have hHj0 : H (j0.val : ℤ) = J + 1 - qv * (n : ℤ) := by
    have h1 : H v = H (j0.val : ℤ) + qv * (n : ℤ) := by
      rw [hv_eq, isPeriodic_add_mul hH]
    linarith
  have hij_ne : i0 ≠ j0 := by
    intro heq
    have h1 : (H u : Fin n) = (H v : Fin n) := (periodic_finCast_eq_iff hH u v).mpr heq
    rw [hHu, hHv, hJ1] at h1
    exact hneJ h1
  have hmod_iff_i0 (k : Fin n) : (H (k.val : ℤ) : Fin n) = aJ ↔ k = i0 := by
    have hJa : aJ = (H u : Fin n) := by simp [aJ, hHu]
    rw [hJa, periodic_finCast_eq_iff hH]
    simp [i0]
  have hmod_iff_j0 (k : Fin n) : (H (k.val : ℤ) : Fin n) = aJ + 1 ↔ k = j0 := by
    rw [← hJ1, ← hHv, periodic_finCast_eq_iff hH]
    simp [j0]
  let H' : Equiv.Perm ℤ := stepPerm hn aJ * H
  have hH'_apply (k : Fin n) :
      H' (k.val : ℤ) = if k = i0 then H (k.val : ℤ) + 1 else if k = j0 then H (k.val : ℤ) - 1 else H (k.val : ℤ) := by
    change step aJ (H (k.val : ℤ)) = _
    unfold step
    simp only [hmod_iff_i0 k, hmod_iff_j0 k]
  have hterm_eq (a b : Fin n) (hab : a < b)
      (hnot : ¬ ((a = i0 ∧ b = j0) ∨ (a = j0 ∧ b = i0))) :
      (H' (b.val : ℤ) - H' (a.val : ℤ)) / (n : ℤ) = (H (b.val : ℤ) - H (a.val : ℤ)) / (n : ℤ) := by
    have hmod_ne (k : Fin n) (hki : k ≠ i0) (hkj : k ≠ j0) :
        (H (k.val : ℤ) : Fin n) ≠ aJ ∧ (H (k.val : ℤ) : Fin n) ≠ aJ + 1 :=
      ⟨(hmod_iff_i0 k).not.mpr hki, (hmod_iff_j0 k).not.mpr hkj⟩
    rw [hH'_apply a, hH'_apply b]
    by_cases hai : a = i0
    · subst hai
      have hbj : b ≠ j0 := fun h => hnot (Or.inl ⟨rfl, h⟩)
      have hbi : b ≠ i0 := ne_of_gt hab
      rw [if_pos rfl, if_neg hbi, if_neg hbj]
      have hmb := hmod_ne b hbi hbj
      have hma : (H (i0.val : ℤ) : Fin n) = aJ := (hmod_iff_i0 i0).mpr rfl
      have hgt1 : 1 < (H (b.val : ℤ) - H (i0.val : ℤ)) % (n : ℤ) := by
        have hn_ne : (n : ℤ) ≠ 0 := by omega
        have hnn := Int.emod_nonneg (H (b.val : ℤ) - H (i0.val : ℤ)) hn_ne
        by_contra hle
        have h01 : (H (b.val : ℤ) - H (i0.val : ℤ)) % (n : ℤ) = 0 ∨
            (H (b.val : ℤ) - H (i0.val : ℤ)) % (n : ℤ) = 1 := by omega
        rcases h01 with hz | h1
        · have hsub : ((H (b.val : ℤ) - H (i0.val : ℤ) : ℤ) : Fin n) = 0 := by
            rw [intCast_fin_eq_iff]; exact hz
          push_cast at hsub
          exact hmb.1 (by rw [← hma]; exact sub_eq_zero.mp hsub)
        · have hsub : ((H (b.val : ℤ) - H (i0.val : ℤ) : ℤ) : Fin n) = 1 := by
            rw [intCast_fin_eq_iff]
            have h1v : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [h1v]; exact h1
          push_cast at hsub
          exact hmb.2 (by rw [← hma]; exact eq_add_of_sub_eq' hsub)
      rw [show H (b.val : ℤ) - (H (i0.val : ℤ) + 1) = (H (b.val : ℤ) - H (i0.val : ℤ)) - 1 by ring]
      exact ediv_sub_one_of_emod_pos hn0 (by omega)
    · by_cases haj : a = j0
      · subst haj
        have hbi : b ≠ i0 := fun h => hnot (Or.inr ⟨rfl, h⟩)
        have hbj : b ≠ j0 := ne_of_gt hab
        rw [if_neg hai, if_pos rfl, if_neg hbi, if_neg hbj]
        have hmb := hmod_ne b hbi hbj
        have hma : (H (j0.val : ℤ) : Fin n) = aJ + 1 := (hmod_iff_j0 j0).mpr rfl
        have hlt1 : (H (b.val : ℤ) - H (j0.val : ℤ)) % (n : ℤ) + 1 < (n : ℤ) := by
          have hlt := Int.emod_lt_of_pos (H (b.val : ℤ) - H (j0.val : ℤ)) hn0
          by_contra hge
          have h1 : (H (b.val : ℤ) - H (j0.val : ℤ)) % (n : ℤ) = (n : ℤ) - 1 := by omega
          have hsub : ((H (b.val : ℤ) - H (j0.val : ℤ) + 1 : ℤ) : Fin n) = 0 := by
            rw [intCast_fin_eq_iff]
            have := Int.mul_ediv_add_emod (H (b.val : ℤ) - H (j0.val : ℤ)) (n : ℤ)
            have h2 : H (b.val : ℤ) - H (j0.val : ℤ) + 1 =
                (n : ℤ) * ((H (b.val : ℤ) - H (j0.val : ℤ)) / (n : ℤ) + 1) := by linarith
            rw [h2, Int.mul_emod_right]; rfl
          push_cast at hsub
          rw [hma] at hsub
          exact hmb.1 (by linear_combination hsub)
        rw [show H (b.val : ℤ) - (H (j0.val : ℤ) - 1) = (H (b.val : ℤ) - H (j0.val : ℤ)) + 1 by ring]
        exact ediv_add_one_of_emod_lt hn0 hlt1
      · rw [if_neg hai, if_neg haj]
        by_cases hbi : b = i0
        · subst hbi
          rw [if_pos rfl]
          have hma := hmod_ne a hai haj
          have hmb : (H (i0.val : ℤ) : Fin n) = aJ := (hmod_iff_i0 i0).mpr rfl
          have hlt1 : (H (i0.val : ℤ) - H (a.val : ℤ)) % (n : ℤ) + 1 < (n : ℤ) := by
            have hlt := Int.emod_lt_of_pos (H (i0.val : ℤ) - H (a.val : ℤ)) hn0
            by_contra hge
            have h1 : (H (i0.val : ℤ) - H (a.val : ℤ)) % (n : ℤ) = (n : ℤ) - 1 := by omega
            have hsub : ((H (i0.val : ℤ) - H (a.val : ℤ) + 1 : ℤ) : Fin n) = 0 := by
              rw [intCast_fin_eq_iff]
              have := Int.mul_ediv_add_emod (H (i0.val : ℤ) - H (a.val : ℤ)) (n : ℤ)
              have h2 : H (i0.val : ℤ) - H (a.val : ℤ) + 1 =
                  (n : ℤ) * ((H (i0.val : ℤ) - H (a.val : ℤ)) / (n : ℤ) + 1) := by linarith
              rw [h2, Int.mul_emod_right]; rfl
            push_cast at hsub
            rw [hmb] at hsub
            exact hma.2 (by linear_combination -hsub)
          rw [show H (i0.val : ℤ) + 1 - H (a.val : ℤ) = (H (i0.val : ℤ) - H (a.val : ℤ)) + 1 by ring]
          exact ediv_add_one_of_emod_lt hn0 hlt1
        · by_cases hbj : b = j0
          · subst hbj
            rw [if_neg hbi, if_pos rfl]
            have hma := hmod_ne a hai haj
            have hmb : (H (j0.val : ℤ) : Fin n) = aJ + 1 := (hmod_iff_j0 j0).mpr rfl
            have hpos : 0 < (H (j0.val : ℤ) - H (a.val : ℤ)) % (n : ℤ) := by
              have hn_ne : (n : ℤ) ≠ 0 := by omega
              have hnn := Int.emod_nonneg (H (j0.val : ℤ) - H (a.val : ℤ)) hn_ne
              by_contra hle
              have hz : (H (j0.val : ℤ) - H (a.val : ℤ)) % (n : ℤ) = 0 := by omega
              have hsub : ((H (j0.val : ℤ) - H (a.val : ℤ) : ℤ) : Fin n) = 0 := by
                rw [intCast_fin_eq_iff]; exact hz
              push_cast at hsub
              exact hma.2 (by rw [← hmb]; exact (sub_eq_zero.mp hsub).symm)
            rw [show H (j0.val : ℤ) - 1 - H (a.val : ℤ) = (H (j0.val : ℤ) - H (a.val : ℤ)) - 1 by ring]
            exact ediv_sub_one_of_emod_pos hn0 hpos
          · rw [if_neg hbi, if_neg hbj]
  let f (K : Equiv.Perm ℤ) (p : Fin n × Fin n) : ℕ :=
    if p.1 < p.2 then ((K (p.2.val : ℤ) - K (p.1.val : ℤ)) / (n : ℤ)).natAbs else 0
  have hinv_prod (K : Equiv.Perm ℤ) : invPerm n K = ∑ p : Fin n × Fin n, f K p := by
    unfold invPerm
    rw [Fintype.sum_prod_type]
  let p0 : Fin n × Fin n := if i0 < j0 then (i0, j0) else (j0, i0)
  have hsum_rest :
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).erase p0, f H' p =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).erase p0, f H p := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_erase] at hp
    dsimp only [f]
    split_ifs with hlt
    · have hnot : ¬ ((p.1 = i0 ∧ p.2 = j0) ∨ (p.1 = j0 ∧ p.2 = i0)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hp0 : p0 = (i0, j0) := by
            dsimp only [p0]; rw [if_pos (by rw [← h1, ← h2]; exact hlt)]
          exact hp.1 (by rw [hp0]; exact Prod.ext h1 h2)
        · have hp0 : p0 = (j0, i0) := by
            dsimp only [p0]; rw [if_neg (by rw [← h1, ← h2]; exact not_lt.mpr (le_of_lt hlt))]
          exact hp.1 (by rw [hp0]; exact Prod.ext h1 h2)
      rw [hterm_eq p.1 p.2 hlt hnot]
    · rfl
  have hinv_split (K : Equiv.Perm ℤ) :
      invPerm n K = f K p0 + ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).erase p0, f K p := by
    rw [hinv_prod, ← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
  change (H.symm J < H.symm (J + 1) → invPerm n H' = invPerm n H + 1) ∧
    (H.symm (J + 1) < H.symm J → invPerm n H' + 1 = invPerm n H)
  rw [hinv_split H', hinv_split H, hsum_rest]
  have hH'i0 : H' (i0.val : ℤ) = J + 1 - qu * (n : ℤ) := by
    rw [hH'_apply i0, if_pos rfl, hHi0]; ring
  have hH'j0 : H' (j0.val : ℤ) = J - qv * (n : ℤ) := by
    rw [hH'_apply j0, if_neg hij_ne.symm, if_pos rfl, hHj0]; ring
  have hi0_lt : i0.val < n := i0.isLt
  have hj0_lt : j0.val < n := j0.isLt
  by_cases hlt : i0 < j0
  · have hltv : i0.val < j0.val := hlt
    have hp0 : p0 = (i0, j0) := by dsimp only [p0]; rw [if_pos hlt]
    have hfH : f H p0 = (qu - qv).natAbs := by
      rw [hp0]; dsimp only [f]; rw [if_pos hlt, hHj0, hHi0]
      have h1 : J + 1 - qv * (n : ℤ) - (J - qu * (n : ℤ)) = (n : ℤ) * (qu - qv) + 1 := by ring
      rw [h1, Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
        add_zero]
    have hfH' : f H' p0 = (qu - qv - 1).natAbs := by
      rw [hp0]; dsimp only [f]; rw [if_pos hlt, hH'j0, hH'i0]
      have h1 : J - qv * (n : ℤ) - (J + 1 - qu * (n : ℤ)) =
          (n : ℤ) * (qu - qv - 1) + ((n : ℤ) - 1) := by ring
      rw [h1, Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
        add_zero]
    rw [hfH, hfH']
    constructor
    · intro huv
      have hq : qu ≤ qv := by
        have : (i0.val : ℤ) + qu * (n : ℤ) < (j0.val : ℤ) + qv * (n : ℤ) := by
          rw [← hu_eq, ← hv_eq]; exact huv
        nlinarith only [this, hi0_lt, hj0_lt, hltv]
      omega
    · intro hvu
      have hq : qv < qu := by
        have : (j0.val : ℤ) + qv * (n : ℤ) < (i0.val : ℤ) + qu * (n : ℤ) := by
          rw [← hu_eq, ← hv_eq]; exact hvu
        nlinarith only [this, hi0_lt, hj0_lt, hltv]
      omega
  · have hjlt : j0 < i0 := lt_of_le_of_ne (not_lt.mp hlt) hij_ne.symm
    have hjltv : j0.val < i0.val := hjlt
    have hp0 : p0 = (j0, i0) := by dsimp only [p0]; rw [if_neg hlt]
    have hfH : f H p0 = (qv - qu - 1).natAbs := by
      rw [hp0]; dsimp only [f]; rw [if_pos hjlt, hHi0, hHj0]
      have h1 : J - qu * (n : ℤ) - (J + 1 - qv * (n : ℤ)) =
          (n : ℤ) * (qv - qu - 1) + ((n : ℤ) - 1) := by ring
      rw [h1, Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
        add_zero]
    have hfH' : f H' p0 = (qv - qu).natAbs := by
      rw [hp0]; dsimp only [f]; rw [if_pos hjlt, hH'i0, hH'j0]
      have h1 : J + 1 - qu * (n : ℤ) - (J - qv * (n : ℤ)) = (n : ℤ) * (qv - qu) + 1 := by ring
      rw [h1, Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
        add_zero]
    rw [hfH, hfH']
    constructor
    · intro huv
      have hq : qu < qv := by
        have : (i0.val : ℤ) + qu * (n : ℤ) < (j0.val : ℤ) + qv * (n : ℤ) := by
          rw [← hu_eq, ← hv_eq]; exact huv
        nlinarith only [this, hi0_lt, hj0_lt, hjltv]
      omega
    · intro hvu
      have hq : qv ≤ qu := by
        have : (j0.val : ℤ) + qv * (n : ℤ) < (i0.val : ℤ) + qu * (n : ℤ) := by
          rw [← hu_eq, ← hv_eq]; exact hvu
        nlinarith only [this, hi0_lt, hj0_lt, hjltv]
      omega

private def runPerm {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) : List (Fin 3) → Equiv.Perm ℤ
  | [] => 1
  | c :: w => runPerm hn (a + (turn c : Fin n)) w * (if c = 2 then stepPerm hn a else 1)

private lemma runPerm_apply {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) (w : List (Fin 3)) (x : ℤ) :
    runPerm hn a w x = run a w x := by
  induction w generalizing a x with
  | nil => rfl
  | cons c rest ih =>
    simp only [runPerm, run, Equiv.Perm.mul_apply]
    rw [ih]
    split_ifs <;> rfl

private lemma isPeriodic_runPerm {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) (w : List (Fin 3)) :
    IsPeriodic n (runPerm hn a w) := by
  induction w generalizing a with
  | nil => exact isPeriodic_one n
  | cons c rest ih =>
    simp only [runPerm]
    refine isPeriodic_mul (ih _) ?_
    split_ifs
    · exact isPeriodic_stepPerm hn a
    · exact isPeriodic_one n

private lemma runPerm_append {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) (w1 w2 : List (Fin 3)) :
    runPerm hn a (w1 ++ w2) =
      runPerm hn (a + ((w1.map turn).sum : Fin n)) w2 * runPerm hn a w1 := by
  induction w1 generalizing a with
  | nil => simp [runPerm]
  | cons c rest ih =>
    simp only [List.cons_append, runPerm, List.map_cons, List.sum_cons, Int.cast_add]
    rw [ih, add_assoc, mul_assoc]

private lemma conj_stepPerm {n : ℕ} [NeZero n] (hn : 2 ≤ n) {G : Equiv.Perm ℤ}
    (hG : IsPeriodic n G) {a1 a2 x0 : ℤ}
    (hx0 : (x0 : Fin n) = (a1 : Fin n))
    (hG1 : G x0 = a2) (hG2 : G (x0 + 1) = a2 + 1) :
    stepPerm hn (a2 : Fin n) * G * stepPerm hn (a1 : Fin n) = G := by
  have hne2 := fin_ne_add_one hn (a2 : Fin n)
  have hx1 : ((x0 + 1 : ℤ) : Fin n) = (a1 : Fin n) + 1 := by push_cast; rw [hx0]
  have ha2_1 : ((a2 + 1 : ℤ) : Fin n) = (a2 : Fin n) + 1 := by push_cast; rfl
  ext x
  change step (a2 : Fin n) (G (step (a1 : Fin n) x)) = G x
  by_cases h1 : (x : Fin n) = (a1 : Fin n)
  · have hst : step (a1 : Fin n) x = x + 1 := by unfold step; rw [if_pos h1]
    rw [hst]
    have hdiff : (n : ℤ) ∣ x - x0 := by
      have hm1 := (intCast_fin_eq_iff x (a1 : Fin n)).mp h1
      have hm2 := (intCast_fin_eq_iff x0 (a1 : Fin n)).mp hx0
      exact int_dvd_sub_of_emod_eq (hm1.trans hm2.symm)
    obtain ⟨k, hk⟩ := hdiff
    have hx : x = x0 + k * (n : ℤ) := by linarith
    have hGx : G x = a2 + k * (n : ℤ) := by rw [hx, isPeriodic_add_mul hG, hG1]
    have hGx1 : G (x + 1) = a2 + 1 + k * (n : ℤ) := by
      rw [show x + 1 = (x0 + 1) + k * (n : ℤ) by linarith, isPeriodic_add_mul hG, hG2]
    have hfin1 : (G (x + 1) : Fin n) = (a2 : Fin n) + 1 := by
      rw [hGx1]; push_cast; rw [Fin.natCast_self, mul_zero, add_zero]
    unfold step
    rw [if_neg (by rw [hfin1]; exact hne2.symm), if_pos hfin1, hGx1, hGx]
    ring
  · by_cases h2 : (x : Fin n) = (a1 : Fin n) + 1
    · have hst : step (a1 : Fin n) x = x - 1 := by unfold step; rw [if_neg h1, if_pos h2]
      rw [hst]
      have hdiff : (n : ℤ) ∣ x - (x0 + 1) := by
        have hm1 := (intCast_fin_eq_iff x ((a1 : Fin n) + 1)).mp h2
        have hm2 := (intCast_fin_eq_iff (x0 + 1) ((a1 : Fin n) + 1)).mp hx1
        exact int_dvd_sub_of_emod_eq (hm1.trans hm2.symm)
      obtain ⟨k, hk⟩ := hdiff
      have hx : x = (x0 + 1) + k * (n : ℤ) := by linarith
      have hGx : G x = a2 + 1 + k * (n : ℤ) := by rw [hx, isPeriodic_add_mul hG, hG2]
      have hGx1 : G (x - 1) = a2 + k * (n : ℤ) := by
        rw [show x - 1 = x0 + k * (n : ℤ) by linarith, isPeriodic_add_mul hG, hG1]
      have hfin1 : (G (x - 1) : Fin n) = (a2 : Fin n) := by
        rw [hGx1]; push_cast; rw [Fin.natCast_self, mul_zero, add_zero]
      unfold step
      rw [if_pos hfin1, hGx1, hGx]
      ring
    · have hst : step (a1 : Fin n) x = x := by unfold step; rw [if_neg h1, if_neg h2]
      rw [hst]
      have hGx1 : (G x : Fin n) ≠ (a2 : Fin n) := by
        intro heq
        have h' : (G x : Fin n) = (G x0 : Fin n) := by rw [hG1]; exact heq
        rw [periodic_finCast_eq_iff hG, hx0] at h'
        exact h1 h'
      have hGx2 : (G x : Fin n) ≠ (a2 : Fin n) + 1 := by
        intro heq
        have h' : (G x : Fin n) = (G (x0 + 1) : Fin n) := by rw [hG2, ha2_1]; exact heq
        rw [periodic_finCast_eq_iff hG, hx1] at h'
        exact h2 h'
      unfold step
      rw [if_neg hGx1, if_neg hGx2]

private lemma step_flip_only {n : ℕ} [NeZero n] (a : Fin n) (x y : ℤ)
    (hxy : x < y) (hyx : step a y < step a x) :
    (x : Fin n) = a ∧ y = x + 1 := by
  unfold step at hyx
  split_ifs at hyx
  all_goals omega

private lemma word_exchange {n : ℕ} [NeZero n] (hn : 2 ≤ n) (J : ℤ) :
    ∀ (w : List (Fin 3)) (a : Fin n) (H0 : Equiv.Perm ℤ) (u v : ℤ),
      H0 v < H0 u →
      (runPerm hn a w * H0) u = J →
      (runPerm hn a w * H0) v = J + 1 →
      ∃ w' : List (Fin 3),
        runPerm hn a w' * H0 = stepPerm hn (J : Fin n) * (runPerm hn a w * H0) ∧
        (w'.map turn).sum = (w.map turn).sum ∧
        rots w' = rots w ∧
        w'.length + 1 = w.length := by
  intro w
  induction w with
  | nil =>
    intro a H0 u v hlt hu hv
    simp only [runPerm, one_mul] at hu hv
    omega
  | cons c rest ih =>
    intro a H0 u v hlt hu hv
    let a1 : Fin n := a + (turn c : Fin n)
    let s : Equiv.Perm ℤ := if c = 2 then stepPerm hn a else 1
    let H1 : Equiv.Perm ℤ := s * H0
    have hmul : runPerm hn a (c :: rest) * H0 = runPerm hn a1 rest * H1 := by
      simp only [runPerm, a1, H1, s, mul_assoc]
    rw [hmul] at hu hv ⊢
    by_cases h1 : H1 v < H1 u
    · obtain ⟨rest', hrun', hsum', hrots', hlen'⟩ := ih a1 H1 u v h1 hu hv
      refine ⟨c :: rest', ?_, ?_, ?_, ?_⟩
      · simpa only [runPerm, a1, H1, s, mul_assoc] using hrun'
      · simp [hsum']
      · rw [rots_cons, rots_cons, hrots']
      · simp [hlen']
    · have hc2 : c = 2 := by
        by_contra hne
        have hs1 : s = 1 := if_neg hne
        have : H1 = H0 := by simp [H1, hs1]
        rw [this] at h1
        exact h1 hlt
      subst hc2
      have hH1 : H1 = stepPerm hn a * H0 := by simp [H1, s]
      have hlt_flip : step a (H0 u) < step a (H0 v) := by
        have hne_uv : H1 u ≠ H1 v := by
          intro heq
          have : (runPerm hn a1 rest * H1) u = (runPerm hn a1 rest * H1) v := by
            simp only [Equiv.Perm.mul_apply, heq]
          omega
        have hle : H1 u ≤ H1 v := not_lt.mp h1
        have hlt' : H1 u < H1 v := lt_of_le_of_ne hle hne_uv
        simpa [hH1, stepPerm_apply] using hlt'
      obtain ⟨hmod, heq_uv⟩ := step_flip_only a (H0 v) (H0 u) hlt hlt_flip
      have hstep_v : step a (H0 v) = H0 v + 1 := by
        unfold step; rw [if_pos hmod]
      have hstep_u : step a (H0 u) = H0 v := by
        have hne := fin_ne_add_one hn a
        have hmod_u : (H0 u : Fin n) = a + 1 := by rw [heq_uv]; push_cast; rw [hmod]
        unfold step
        rw [if_neg (by rw [hmod_u]; exact hne.symm), if_pos hmod_u, heq_uv]
        ring
      have hG1 : runPerm hn a1 rest (H0 v) = J := by
        have : runPerm hn a1 rest (step a (H0 u)) = J := by
          simpa [hH1, stepPerm_apply, Equiv.Perm.mul_apply] using hu
        rwa [hstep_u] at this
      have hG2 : runPerm hn a1 rest (H0 v + 1) = J + 1 := by
        have : runPerm hn a1 rest (step a (H0 v)) = J + 1 := by
          simpa [hH1, stepPerm_apply, Equiv.Perm.mul_apply] using hv
        rwa [hstep_v] at this
      have ha1_eq : a1 = a := by simp [a1, turn]
      have hconj := conj_stepPerm hn (isPeriodic_runPerm hn a1 rest)
        (a1 := (a.val : ℤ)) (a2 := J) (x0 := H0 v) (by simpa using hmod) hG1 hG2
      have ha_cast : ((a.val : ℤ) : Fin n) = a := by simp
      rw [ha_cast] at hconj
      refine ⟨rest, ?_, ?_, ?_, ?_⟩
      · rw [← ha1_eq, hH1, ← mul_assoc, ← mul_assoc, hconj]
      · simp [turn]
      · rw [rots_cons]; simp
      · simp

private lemma delete_exchanges_perm {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) (w : List (Fin 3)) :
    ∃ w' : List (Fin 3),
      runPerm hn a w' = runPerm hn a w ∧
      (w'.map turn).sum = (w.map turn).sum ∧
      rots w' = rots w ∧
      w'.length = rots w + invPerm n (runPerm hn a w) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨[], rfl, rfl, rfl, ?_⟩
    rw [rots_nil, runPerm, invPerm_one]
    rfl
  | append_singleton w0 c ih =>
    obtain ⟨w0', hrun0, hsum0, hrots0, hlen0⟩ := ih
    let b : Fin n := a + ((w0.map turn).sum : Fin n)
    have hb' : a + ((w0'.map turn).sum : Fin n) = b := by simp [b, hsum0]
    by_cases hc2 : c = 2
    · subst hc2
      have hrun_app : runPerm hn a (w0 ++ [2]) = stepPerm hn b * runPerm hn a w0 := by
        rw [runPerm_append]; simp [b, runPerm]
      have hrots_app : rots (w0 ++ [2]) = rots w0 := by
        rw [rots_append, rots_cons, rots_nil]; simp
      have hsum_app : ((w0 ++ [2]).map turn).sum = (w0.map turn).sum := by simp [turn]
      let H0 := runPerm hn a w0
      have hH0_per : IsPeriodic n H0 := isPeriodic_runPerm hn a w0
      have hne_uv : H0.symm (b.val : ℤ) ≠ H0.symm ((b.val : ℤ) + 1) := by
        intro heq
        have := H0.symm.injective heq
        omega
      have hb_cast : ((b.val : ℤ) : Fin n) = b := by simp
      rcases lt_or_gt_of_ne hne_uv with hinc | hdec
      · have hinv_inc := (invPerm_stepPerm_aux hn hH0_per (b.val : ℤ)).1 hinc
        rw [hb_cast] at hinv_inc
        refine ⟨w0' ++ [2], ?_, ?_, ?_, ?_⟩
        · rw [runPerm_append, hb', hrun0, hrun_app]; simp [runPerm]
        · simp [hsum0, turn]
        · rw [rots_append, rots_cons, rots_nil, hrots_app, hrots0]; simp
        · rw [hrun_app, hrots_app]
          change (w0' ++ [2]).length = rots w0 + invPerm n (stepPerm hn b * H0)
          rw [hinv_inc, List.length_append, hlen0]
          change rots w0 + invPerm n H0 + 1 = rots w0 + (invPerm n H0 + 1)
          omega
      · have hinv_dec := (invPerm_stepPerm_aux hn hH0_per (b.val : ℤ)).2 hdec
        rw [hb_cast] at hinv_dec
        let u := H0.symm (b.val : ℤ)
        let v := H0.symm ((b.val : ℤ) + 1)
        have hlt_vu : (1 : Equiv.Perm ℤ) v < (1 : Equiv.Perm ℤ) u := hdec
        have hu : (runPerm hn a w0' * 1) u = (b.val : ℤ) := by
          rw [mul_one, hrun0]; exact H0.apply_symm_apply _
        have hv : (runPerm hn a w0' * 1) v = (b.val : ℤ) + 1 := by
          rw [mul_one, hrun0]; exact H0.apply_symm_apply _
        obtain ⟨w'', hrun'', hsum'', hrots'', hlen''⟩ :=
          word_exchange hn (b.val : ℤ) w0' a 1 u v hlt_vu hu hv
        rw [mul_one, mul_one, hb_cast, hrun0] at hrun''
        refine ⟨w'', ?_, ?_, ?_, ?_⟩
        · rw [hrun_app]; exact hrun''
        · rw [hsum_app, ← hsum0]; exact hsum''
        · rw [hrots_app, ← hrots0]; exact hrots''
        · rw [hrun_app, hrots_app]
          change w0'.length = rots w0 + invPerm n H0 at hlen0
          change w''.length = rots w0 + invPerm n (stepPerm hn b * H0)
          omega
    · have hrun_app : runPerm hn a (w0 ++ [c]) = runPerm hn a w0 := by
        rw [runPerm_append]; simp [runPerm, hc2]
      have hrots_app : rots (w0 ++ [c]) = rots w0 + 1 := by
        rw [rots_append, rots_cons, rots_nil, if_neg hc2]
      refine ⟨w0' ++ [c], ?_, ?_, ?_, ?_⟩
      · rw [runPerm_append, hb', hrun0, hrun_app]; simp [runPerm, hc2]
      · simp [hsum0]
      · rw [rots_append, rots_cons, rots_nil, if_neg hc2, hrots_app, hrots0]
      · rw [hrun_app, hrots_app, List.length_append, hlen0]
        simp; omega

theorem delete_exchanges {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (D : Fin n → ℤ) (a : Fin n) (w : List (Fin 3))
    (hreal : Realizes D a w) :
    ∃ w' : List (Fin 3),
      Realizes D a w' ∧
      (w'.map turn).sum = (w.map turn).sum ∧
      rots w' = rots w ∧
      w'.length = rots w + inv D := by
  obtain ⟨w', hrun', hsum', hrots', hlen'⟩ := delete_exchanges_perm hn a w
  have hinv_eq : invPerm n (runPerm hn a w) = inv D :=
    invPerm_eq_inv D (runPerm hn a w) (fun x => by rw [runPerm_apply]; exact hreal x)
  refine ⟨w', ?_, hsum', hrots', hinv_eq ▸ hlen'⟩
  intro x
  rw [← runPerm_apply hn, hrun', runPerm_apply]
  exact hreal x

end Lemma2

section WordBridge

def wordPerm (n : ℕ) [NeZero n] (w : List (Fin 3)) : Equiv.Perm (Fin n) :=
  (w.map (fun c => if c = 0 then finRotate n else if c = 1 then (finRotate n)⁻¹ else Equiv.swap 0 1)).prod

private lemma finRotate_eq_add_one {n : ℕ} [NeZero n] (k : Fin n) :
    finRotate n k = k + 1 := by
  have hn : 0 < n := NeZero.pos n
  rcases n with _ | m
  · omega
  · exact finRotate_apply k

private lemma finRotate_symm_eq_sub_one {n : ℕ} [NeZero n] (k : Fin n) :
    (finRotate n).symm k = k - 1 := by
  apply (finRotate n).injective
  rw [Equiv.apply_symm_apply, finRotate_eq_add_one]
  ring

private lemma run_wordPerm_inv {n : ℕ} [NeZero n] :
    ∀ (w : List (Fin 3)) (a : Fin n) (q : Equiv.Perm (Fin n)) (X : ℤ → ℤ),
      (∀ i : Fin n, (X (i.val : ℤ) : Fin n) = a + q.symm i) →
      ∀ i : Fin n, (run a w (X (i.val : ℤ)) : Fin n) =
        (a + ((w.map turn).sum : Fin n)) + (q * wordPerm n w).symm i := by
  intro w
  induction w with
  | nil =>
    intro a q X hX i
    simpa [run, wordPerm] using hX i
  | cons c rest ih =>
    intro a q X hX i
    let gen : Equiv.Perm (Fin n) :=
      if c = 0 then finRotate n else if c = 1 then (finRotate n)⁻¹ else Equiv.swap 0 1
    let a' : Fin n := a + (turn c : Fin n)
    let q' : Equiv.Perm (Fin n) := q * gen
    let X' : ℤ → ℤ := fun x => if c = 2 then step a (X x) else X x
    have hX' : ∀ j : Fin n, (X' (j.val : ℤ) : Fin n) = a' + q'.symm j := by
      intro j
      have hsymm : q'.symm j = gen.symm (q.symm j) := by
        simp [q', Equiv.Perm.mul_def]
      rw [hsymm]
      fin_cases c
      · have hgen : gen = finRotate n := by simp [gen]
        have ha' : a' = a + 1 := by simp [a', turn]
        have hX'j : X' (j.val : ℤ) = X (j.val : ℤ) := by simp [X']
        rw [hgen, ha', hX'j, hX j, finRotate_symm_eq_sub_one]
        ring
      · have hgen : gen = (finRotate n)⁻¹ := by simp [gen]
        have ha' : a' = a - 1 := by simp [a', turn]; ring
        have hX'j : X' (j.val : ℤ) = X (j.val : ℤ) := by simp [X']
        rw [hgen, ha', hX'j, hX j]
        change a + q.symm j = a - 1 + finRotate n (q.symm j)
        rw [finRotate_eq_add_one]
        ring
      · have hgen : gen = Equiv.swap 0 1 := by simp [gen]
        have ha' : a' = a := by simp [a', turn]
        have hX'j : X' (j.val : ℤ) = step a (X (j.val : ℤ)) := by simp [X']
        rw [hgen, ha', hX'j]
        change (step a (X (j.val : ℤ)) : Fin n) = a + Equiv.swap (0 : Fin n) 1 (q.symm j)
        unfold step
        rw [hX j]
        by_cases h0 : q.symm j = 0
        · rw [h0, add_zero, if_pos rfl, Equiv.swap_apply_left]
          push_cast; rw [hX j, h0, add_zero]
        · have hne0 : a + q.symm j ≠ a := by
            intro h
            have h' : a + q.symm j = a + 0 := by rwa [add_zero]
            exact h0 (add_left_cancel h')
          rw [if_neg hne0]
          by_cases h1 : q.symm j = 1
          · rw [h1, if_pos rfl, Equiv.swap_apply_right, add_zero]
            push_cast; rw [hX j, h1]; ring
          · have hne1 : a + q.symm j ≠ a + 1 := by
              intro h; exact h1 (add_left_cancel h)
            rw [if_neg hne1, Equiv.swap_apply_of_ne_of_ne h0 h1, hX j]
    have hrec := ih a' q' X' hX' i
    have hwp : q * wordPerm n (c :: rest) = q' * wordPerm n rest := by
      simp [wordPerm, q', gen, mul_assoc]
    have hsum : a + (((c :: rest).map turn).sum : Fin n) = a' + ((rest.map turn).sum : Fin n) := by
      simp [a', add_assoc]
    rw [hwp, hsum]
    simpa [run, a', X'] using hrec

theorem realizes_perm {n : ℕ} [NeZero n]
    (p : Equiv.Perm (Fin n)) (D : Fin n → ℤ) (w : List (Fin 3))
    (hreal : Realizes D 0 w)
    (hdest : ∀ i : Fin n, dest D i = ((w.map turn).sum : Fin n) + p.symm i) :
    wordPerm n w = p := by
  have h0 : ∀ i : Fin n, ((id (i.val : ℤ)) : Fin n) = 0 + (1 : Equiv.Perm (Fin n)).symm i := by
    intro i; simp [Equiv.Perm.one_def]
  have h1 := run_wordPerm_inv w 0 1 id h0
  have hsymm : (wordPerm n w).symm = p.symm := by
    apply Equiv.ext
    intro i
    have hi := h1 i
    simp only [id_eq, one_mul, zero_add] at hi
    rw [hreal (i.val : ℤ)] at hi
    have hdst : (((i.val : ℤ) + D ((i.val : ℤ) : Fin n) : ℤ) : Fin n) = dest D i := by
      unfold dest; push_cast; simp
    rw [hdst, hdest i] at hi
    exact (add_left_cancel hi).symm
  exact Equiv.symm_bijective.injective hsymm

end WordBridge

section Lemma3

theorem exists_min_lift {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) :
    ∃ c : Fin n, ∃ D : Fin n → ℤ,
      (∀ i : Fin n, dest D i = c + p.symm i) ∧
      (∑ i : Fin n, D i) = 0 ∧
      (∀ S : Finset (Fin n), 2 * (∑ i ∈ S, D i) ≤ (S.card : ℤ) * ((n : ℤ) - (S.card : ℤ))) := by
  have hn : 0 < n := NeZero.pos n
  let P : ℕ → Prop := fun k =>
    ∃ c : Fin n, ∃ D : Fin n → ℤ,
      (∀ i : Fin n, dest D i = c + p.symm i) ∧
      (∑ i : Fin n, D i) = 0 ∧
      (∑ i : Fin n, (D i).natAbs ^ 2) = k
  have hne : ∃ k : ℕ, P k := by
    let D0 : Fin n → ℤ := fun i => ((p.symm i).val : ℤ) - (i.val : ℤ)
    refine ⟨∑ i : Fin n, (D0 i).natAbs ^ 2, 0, D0, ?_, ?_, rfl⟩
    · intro i
      unfold dest D0
      push_cast
      simp
    · simp only [D0, Finset.sum_sub_distrib]
      rw [Equiv.sum_comp p.symm (fun x : Fin n => (x.val : ℤ)), sub_self]
  classical
  let kmin := Nat.find hne
  obtain ⟨c, D, hdest, hsum, hk⟩ := Nat.find_spec hne
  refine ⟨c, D, hdest, hsum, ?_⟩
  intro S
  let s : ℤ := (S.card : ℤ)
  let c' : Fin n := c + (S.card : Fin n)
  let D' : Fin n → ℤ := fun i => D i + s - if i ∈ S then (n : ℤ) else 0
  have hdest' : ∀ i : Fin n, dest D' i = c' + p.symm i := by
    intro i
    unfold dest D' c' s
    have hi : i + (D i : Fin n) = c + p.symm i := hdest i
    by_cases hmem : i ∈ S
    · rw [if_pos hmem]
      push_cast
      rw [Fin.natCast_self, sub_zero]
      linear_combination hi
    · rw [if_neg hmem]
      push_cast
      rw [sub_zero]
      linear_combination hi
  have hsum' : (∑ i : Fin n, D' i) = 0 := by
    simp only [D', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum, zero_add]
    dsimp only [s]
    ring
  have hle_nat : kmin ≤ ∑ i : Fin n, (D' i).natAbs ^ 2 :=
    Nat.find_min' hne ⟨c', D', hdest', hsum', rfl⟩
  have hsq_eq (K : Fin n → ℤ) : ((∑ i : Fin n, (K i).natAbs ^ 2 : ℕ) : ℤ) = ∑ i : Fin n, (K i) ^ 2 := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    exact sq_abs (K i)
  have hle_int : (∑ i : Fin n, (D i) ^ 2) ≤ ∑ i : Fin n, (D' i) ^ 2 := by
    rw [← hsq_eq D, ← hsq_eq D', hk]
    exact_mod_cast hle_nat
  have hdiff : (∑ i : Fin n, (D' i) ^ 2) - (∑ i : Fin n, (D i) ^ 2) =
      (n : ℤ) * (s * ((n : ℤ) - s) - 2 * ∑ i ∈ S, D i) := by
    rw [← Finset.sum_sub_distrib]
    have hpt (i : Fin n) :
        (D' i) ^ 2 - (D i) ^ 2 =
          2 * s * D i - (if i ∈ S then 2 * (n : ℤ) * D i else 0) +
          s ^ 2 - (if i ∈ S then 2 * s * (n : ℤ) else 0) +
          (if i ∈ S then (n : ℤ) ^ 2 else 0) := by
      dsimp only [D']
      split_ifs <;> ring
    have hs1 : (∑ i : Fin n, if i ∈ S then 2 * (n : ℤ) * D i else 0) =
        2 * (n : ℤ) * ∑ i ∈ S, D i := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    have hs2 : (∑ i : Fin n, if i ∈ S then 2 * s * (n : ℤ) else 0) =
        s * (2 * s * (n : ℤ)) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hs3 : (∑ i : Fin n, if i ∈ S then (n : ℤ) ^ 2 else 0) =
        s * (n : ℤ) ^ 2 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hs0 : (∑ i : Fin n, 2 * s * D i) = 2 * s * ∑ i : Fin n, D i :=
      (Finset.mul_sum _ _ _).symm
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hs0, hs1, hs2, hs3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
    dsimp only [s]
    ring
  have hnn : 0 ≤ (n : ℤ) * (s * ((n : ℤ) - s) - 2 * ∑ i ∈ S, D i) := by linarith
  have hpos : (0 : ℤ) < (n : ℤ) := by omega
  nlinarith only [hnn, hpos]

lemma min_lift_abs_le {n : ℕ} [NeZero n] {D : Fin n → ℤ}
    (hsum : (∑ i : Fin n, D i) = 0)
    (hS : ∀ S : Finset (Fin n), 2 * (∑ i ∈ S, D i) ≤ (S.card : ℤ) * ((n : ℤ) - (S.card : ℤ)))
    (i : Fin n) :
    |D i| ≤ ((n - 1) / 2 : ℕ) := by
  have hn : 0 < n := NeZero.pos n
  have h1 := hS {i}
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at h1
  have h2 := hS ({i}ᶜ : Finset (Fin n))
  have hcard : ({i}ᶜ : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  have hsum_c : (∑ j ∈ ({i}ᶜ : Finset (Fin n)), D j) = -D i := by
    have hsplit := Finset.sum_compl_add_sum ({i} : Finset (Fin n)) D
    rw [Finset.sum_singleton, hsum] at hsplit
    linarith
  rw [hcard, hsum_c] at h2
  have h2' : 2 * (-D i) ≤ (n : ℤ) - 1 := by
    have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hcast] at h2
    linarith
  rw [abs_le]
  omega

lemma valid_of_dest_eq_add_perm {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (c : Fin n)
    (D : Fin n → ℤ) (hdest : ∀ i : Fin n, dest D i = c + p.symm i) :
    Valid D := by
  have heq : dest D = fun i => (Equiv.addLeft c) (p.symm i) := by
    funext i; exact hdest i
  rw [Valid, heq]
  exact (Equiv.addLeft c).bijective.comp p.symm.bijective

end Lemma3

end Alaniya

/-!
# Realization of periodic lifts
Adapted from Alaniya, Lemmas 5 to 8. The scheduler uses a maximal
partial walk with insertion at the last visit to an unfinished source.
Integer coordinates preserve the lift throughout the execution.
-/

namespace ContractedRoute
open Finset
variable {ι V : Type} [Fintype ι] [DecidableEq ι] [DecidableEq V]
variable (P : ι → ℕ → V) (L : ι → ℕ)

def load (u : ι → ℕ) (x : V) : ℤ :=
  ∑ i, if P i (u i) = x then 1 else 0

def inc (u : ι → ℕ) (i : ι) := Function.update u i (u i + 1)

inductive Run (s : V) (a : ι → ℕ) : V → (ι → ℕ) → Prop where
  | start : Run s a s a
  | push {u : ι → ℕ} (i : ι) (h : Run s a (P i (u i)) u)
      (hl : u i < L i) : Run s a (P i (u i+1)) (inc u i)

variable {P L}
variable {s c d : V} {a u v : ι → ℕ}
omit [Fintype ι] [DecidableEq V] in
theorem plus (h : Run P L s a c u) : a ≤ u := by
  induction h with
  | start => exact le_rfl
  | @push z i _ hl ih =>
    intro j
    by_cases hj : j = i
    · subst j; simpa [inc] using (ih i).trans (Nat.le_succ _)
    · simpa [inc, hj] using ih j

omit [Fintype ι] [DecidableEq V] in
theorem limit (h : Run P L s a c u) (ha : a ≤ L) : u ≤ L := by
  induction h with
  | start => exact ha
  | @push z i _ hl ih =>
    intro j
    by_cases hj : j = i
    · subst j; simpa [inc] using hl
    · simpa [inc,hj] using ih j

omit [Fintype ι] [DecidableEq V] in
theorem join (g : Run P L s a c u) (h : Run P L c u d v) : Run P L s a d v := by
  induction h with
  | start => exact g
  | push i _ hl ih => exact .push i ih hl

theorem flow (h : Run P L s a c u) (x : V) :
    load P u x - load P a x = (if c=x then 1 else 0) - (if s=x then 1 else 0) := by
  induction h with
  | start => simp
  | @push z i _ _ ih =>
    have e : load P (inc z i) x - load P z x =
        (if P i (z i + 1) = x then 1 else 0) - (if P i (z i) = x then 1 else 0) := by
      unfold load
      rw [← sum_sub_distrib, Finset.sum_eq_single i]
      · simp [inc]
      · intro j _ hj
        simp [inc,hj]
      · simp
    omega

omit [DecidableEq V] in
theorem max_run (P : ι → ℕ → V) (s : V) (ha : a ≤ L) :
    ∃ c u, Run P L s a c u ∧ ∀ d v, Run P L s a d v → u ≤ v → u = v := by
  classical
  let S := {u | ∃ c, Run P L s a c u}
  have sub : S ⊆ Set.Icc a L := by
    rintro u ⟨c,h⟩
    exact ⟨plus h,limit h ha⟩
  have hf : S.Finite := (Set.finite_Icc a L).subset sub
  obtain ⟨u,hu,hm⟩ := hf.exists_maximal (show S.Nonempty from ⟨a,s,.start⟩)
  obtain ⟨c,h⟩ := hu
  exact ⟨c,u,h,fun d v hv huv => le_antisymm huv (hm ⟨d,hv⟩ huv)⟩

theorem finish (h : Run P L s a c u) (ha : a ≤ L)
    (ht : ∀ x, load P L x - load P a x = (if d=x then 1 else 0) - (if s=x then 1 else 0))
    (hm : ∀ y v, Run P L s a y v → u ≤ v → u = v) : c = d := by
  have he (i : ι) (hc : P i (u i) = c) : u i = L i := by
    by_contra hn
    have hl := lt_of_le_of_ne (limit h ha i) hn
    have hp : Run P L c u (P i (u i+1)) (inc u i) := by
      refine .push i ?_ hl
      rw [hc]
      exact .start
    have hz := congrFun (hm _ _ (join h hp) (plus hp)) i
    simp [inc] at hz
  have hu : load P u c ≤ load P L c := by
    unfold load
    refine sum_le_sum fun i _ => ?_
    by_cases hh : P i (u i) = c
    · rw [he i hh]
    · simp [hh]; split <;> norm_num
  by_contra hcd
  have hg := flow h c
  have hh := ht c
  simp [Ne.symm hcd] at hg hh
  linarith only [hg,hh,hu]

def paste (L u v z : ι → ℕ) (i : ι) := if u i < L i then v i else z i

omit [Fintype ι] [DecidableEq V] in
theorem rebase (h : Run P L c u d v) {z : ι → ℕ}
    (hz : ∀ i, u i < L i → z i = u i) :
    Run P L c z d (paste L u v z) := by
  induction h with
  | start =>
    have e : paste L u u z = z := by
      funext i
      unfold paste
      split
      · exact (hz _ ‹_›).symm
      · rfl
    rw [e]
    exact .start
  | @push x i h hi ih =>
    have hh := (plus h i).trans_lt hi
    have e : paste L u (inc x i) z = inc (paste L u x z) i := by
      funext j
      by_cases hj : j = i
      · subst j; simp [inc,paste,hh]
      · simp [inc,paste,hj]
    have he : paste L u x z i = x i := if_pos hh
    rw [e, ← he]
    exact .push i (by rwa [he]) (by rwa [he])

def Free (P : ι → ℕ → V) (L u : ι → ℕ) (x : V) :=
  ∀ i, u i < L i → P i (u i) ≠ x

theorem loop_at (hu : u ≤ L) (hb : ∀ x, load P u x = load P L x)
    (hc : ¬ Free P L u c) :
    ∃ v, u < v ∧ Run P L c u c v := by
  obtain ⟨d,v,h,hm⟩ := max_run P c hu
  have he : d = c := finish h hu (fun x => by rw [hb]; simp) hm
  subst d
  refine ⟨v,lt_of_le_of_ne (plus h) ?_,h⟩
  intro hv
  subst v
  apply hc
  intro i hi he
  have h0 : Run P L c u (P i (u i+1)) (inc u i) :=
    .push i (by rw [he]; exact .start) hi
  have hz := congrFun (hm _ _ h0 (plus h0)) i
  simp [inc] at hz

theorem barrier {z : ι → ℕ} (h : Run P L s 0 c z) (hu : u ≤ L)
    (hb : ∀ x, load P u x = load P L x)
    (hz : ∀ i, u i < L i → z i = u i)
    (hn : ∀ v, u < v → v ≤ L → ¬ Run P L s 0 c (paste L u v z)) :
    Free P L u s ∧ (∀ i, u i < L i → u i = 0) ∧
      ∀ i j, 0 < j → j ≤ z i → Free P L u (P i j) := by
  induction h with
  | start =>
    refine ⟨?_, fun i hi => (hz i hi).symm, fun i j hj hj' => by
      exact False.elim (Nat.not_lt_of_ge hj' hj)⟩
    by_contra h0
    obtain ⟨v,hv,hr⟩ := loop_at hu hb h0
    exact hn v hv (limit hr hu) (rebase hr hz)
  | @push z i h hi ih =>
    have hf : Free P L u (P i (z i + 1)) := by
      by_contra h0
      obtain ⟨v,hv,hr⟩ := loop_at hu hb h0
      exact hn v hv (limit hr hu) (join (.push i h hi) (rebase hr hz))
    have hfin : ¬u i < L i := by
      intro hi'
      have he := hz i hi'
      simp only [inc,Function.update_self] at he
      exact hf i hi' (congrArg (P i) he.symm)
    have hz' (j) (hj : u j < L j) : z j = u j := by
      have hne : j ≠ i := by rintro rfl; contradiction
      simpa [inc,hne] using hz j hj
    have hn' (v) (hv : u < v) (hv' : v ≤ L)
        (hr : Run P L s 0 (P i (z i)) (paste L u v z)) : False := by
      apply hn v hv hv'
      have he : paste L u v (inc z i) = inc (paste L u v z) i := by
        funext j
        by_cases hj : j = i
        · subst j; simp [paste,hfin,inc]
        · simp [paste,hj,inc]
      have hp : paste L u v z i = z i := if_neg hfin
      rw [he, ← hp]
      exact .push i (by rwa [hp]) (by rwa [hp])
    obtain ⟨h0,h1,h2⟩ := ih hz' hn'
    refine ⟨h0,h1,fun j k hk hk' => ?_⟩
    by_cases hj : j = i
    · subst j
      simp only [inc,Function.update_self] at hk'
      rcases hk'.eq_or_lt with rfl | hlt
      · exact hf
      · exact h2 _ _ hk (by omega)
    · exact h2 _ _ hk (by simpa [inc,hj] using hk')

theorem schedule (P : ι → ℕ → V) (L : ι → ℕ) (s d : V)
    (ht : ∀ x, load P L x - load P 0 x = (if d=x then 1 else 0) - (if s=x then 1 else 0))
    (hr : ∀ A : V → Prop, A s → (∀ i, A (P i 0) → ∀ j, j ≤ L i → A (P i j)) →
      ∀ i, 0 < L i → A (P i 0)) :
    Run P L s 0 d L := by
  have h0 : (0 : ι → ℕ) ≤ L := fun i => Nat.zero_le _
  obtain ⟨c,u,h,hm⟩ := max_run P s h0
  have he := finish h h0 ht hm
  subst c
  have hu := limit h h0
  have hb (x) : load P u x = load P L x := by
    exact sub_left_inj.mp ((flow h x).trans (ht x).symm)
  obtain ⟨h1,h2,h3⟩ := barrier h hu hb (fun _ _ => rfl) (by
    intro v hv hv' h'
    have hh : paste L u v u = v := by
      funext i
      unfold paste
      split
      · rfl
      · exact le_antisymm (hv.le i) ((hv' i).trans (le_of_not_gt ‹_›))
    rw [hh] at h'
    exact hv.ne (hm _ _ h' hv.le))
  have hz (i) (hi : Free P L u (P i 0)) : u i = L i := by
    refine le_antisymm (hu i) (le_of_not_gt (fun hl => ?_))
    exact hi i hl (congrArg (P i) (h2 i hl))
  have h4 := hr _ h1 (by
    intro i hi j hj
    rcases Nat.eq_zero_or_pos j with rfl|hp
    · exact hi
    · exact h3 _ _ hp (by rwa [hz i hi]))
  have hf : u = L := by
    funext i
    by_cases hi : 0 < L i
    · exact hz i (h4 i hi)
    · exact le_antisymm (hu i) (by omega)
  rwa [hf] at h

end ContractedRoute

namespace Alaniya.Contract
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

def F (n : ℕ) (x : ℤ) := x + (-x) / n

lemma per (x k : ℤ) : F n (x+n*k) = F n x + ((n:ℤ)-1)*k := by
  unfold F
  rw [show -(x+n*k) = -x+n*(-k) by ring,Int.add_mul_ediv_left _ _ (by exact_mod_cast NeZero.ne n)]
  ring

lemma cast_val (x : ℤ) : (((x:Fin n).val):ℤ) = x % n := by
  rw [Fin.val_intCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne n))]

lemma decomp (x : ℤ) : x = ((x:Fin n).val:ℤ) + (n:ℤ)*(x / n) := by
  rw [cast_val,Int.emod_add_mul_ediv]

lemma small (i : Fin n) : F n i.val = (i.val:ℤ) - (if i=0 then 0 else 1) := by
  by_cases h : i=0
  · subst i; simp [F]
  rw [if_neg h]
  have h0 : i.val ≠ 0 := fun he => h (Fin.ext he)
  have he : -(i.val:ℤ) / n = -1 := by
    conv_lhs => lhs; rw [show -(i.val:ℤ) = (n-i.val:ℤ)+n*(-1) by ring]
    rw [Int.add_mul_ediv_left _ _ (by exact_mod_cast NeZero.ne n),
      Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
  unfold F
  omega

lemma deltaF (x : ℤ) : F n (x+1) = F n x + if (x:Fin n) = 0 then 0 else 1 := by
  generalize he : (x:Fin n) = i
  have hd := decomp (n:=n) x
  rw [he] at hd
  have hx : F n x = F n i.val + ((n:ℤ)-1)*(x/n) := (congrArg (F n) hd).trans (per _ _)
  rw [hx,show x+1 = ((i.val:ℤ)+1)+n*(x/n) by linarith, per,small]
  have he' : (-(i.val+1:ℤ)) / n = -1 := by
    conv_lhs => lhs; rw [show -(i.val+1:ℤ) = (n-i.val-1:ℤ)+n*(-1) by ring]
    rw [Int.add_mul_ediv_left _ _ (by exact_mod_cast NeZero.ne n),
      Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
  unfold F
  rw [he']
  split <;> ring

lemma zero_iff (hn : 4 ≤ n) (x : ℤ) :
    (F n x : ZMod (n-1)) = 0 ↔ (x:Fin n) = 0 ∨ (x:Fin n) = 1 := by
  generalize he : (x:Fin n) = i
  have hd := decomp (n:=n) x
  rw [he] at hd
  rw [hd,per,small,show (n:ℤ)-1 = ((n-1:ℕ):ℤ) by omega]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero]
  by_cases h : i=0
  · simp [h]
  rw [if_neg h,or_iff_right h]
  have h0 : i.val ≠ 0 := fun he => h (Fin.ext he)
  have h1 : (1:Fin n).val = 1 := by change 1%n = 1; exact Nat.mod_eq_of_lt (by omega)
  have : NeZero (n-1) := ⟨by omega⟩
  rw [show (i.val:ℤ)-1 = ((i.val-1:ℕ):ℤ) by omega,Int.cast_natCast]
  constructor
  · intro ht
    have := congrArg ZMod.val ht
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
    exact Fin.ext (by omega)
  · intro hi
    rw [hi,h1]; simp

lemma mono (x y : ℤ) (h : x ≤ y) : F n x ≤ F n y := by
  induction y, h using Int.leInduction with
  | base => exact le_rfl
  | succ y _ ih => rw [deltaF]; split <;> omega

omit [NeZero n] in
lemma up (x d : ℤ) (hd : 0 ≤ d) (hu : d < n) :
    F n (x+d) = F n x + d - if ((-x) % n) < d then 1 else 0 := by
  let t := (-x) % n
  have ht : 0 ≤ t := Int.emod_nonneg _ (by omega)
  have ht' : t < n := Int.emod_lt_of_pos _ (by omega)
  have ha : -(x+d) = t-d + n*((-x)/n) := by
    have := Int.emod_add_mul_ediv (-x) n
    unfold t
    linarith
  unfold F
  rw [ha,Int.add_mul_ediv_left _ _ (by omega)]
  split
  · have hh : (t-d) / n = -1 := by
      conv_lhs => lhs; rw [show t-d = (t-d+n)+n*(-1) by ring]
      rw [Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
    omega
  · rw [Int.ediv_eq_zero_of_lt (by omega : 0 ≤ t-d) (by omega)]
    omega

lemma eq_fiber (hn : 4 ≤ n) (x y : ℤ) (he : F n x = F n y) :
    x = y ∨ ((x:Fin n)=0 ∧ y=x+1) ∨ ((y:Fin n)=0 ∧ x=y+1) := by
  have aux (a b : ℤ) (he : F n a = F n b) (hlt : a < b) :
      (a:Fin n)=0 ∧ b=a+1 := by
    have hle := mono (n:=n) (a+1) b (by omega)
    rw [deltaF] at hle
    split at hle
    · rename_i h
      refine ⟨h,?_⟩
      by_contra ht
      have hh := mono (n:=n) (a+1+1) b (by omega)
      have h1 : (1:Fin n) ≠ 0 := by
        intro hx
        have h1 : (1:Fin n).val=1 := Nat.mod_eq_of_lt (by omega : 1<n)
        rw [hx,Fin.val_zero] at h1
        omega
      rw [deltaF,deltaF,if_pos h,Int.cast_add,Int.cast_one,h,zero_add,if_neg h1] at hh
      omega
    · omega
  rcases lt_trichotomy x y with h|h|h
  · exact Or.inr (Or.inl (aux _ _ he h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (aux _ _ he.symm h))

omit [NeZero n] in
lemma back (x d : ℤ) (hd : 0 ≤ d) (hu : d < n) :
    F n (x-d) = F n x - d + if ((x-1)%n) < d then 1 else 0 := by
  have f (y : ℤ) : F n (1-y) = - F n y := by
    have h := Int.emod_add_mul_ediv (-y) n
    have ha : 0 ≤ -y%(n:ℤ) := Int.emod_nonneg _ (by omega)
    have hb : -y%(n:ℤ) < n := Int.emod_lt_of_pos _ (by omega)
    have hc : -(1-y) = (n-1-(-y%n)) + n*(-((-y)/n)-1) := by linarith
    unfold F
    rw [hc,Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    omega
  have := up (n:=n) (1-x) d hd hu
  rw [show 1-x+d = 1-(x-d) by ring,f,f,show -(1-x) = x-1 by ring] at this
  omega

lemma F_mod (x : ℤ) :
    (F n x : ZMod (n-1)) = (F n (x:Fin n).val : ZMod (n-1)) := by
  have hd := (congrArg (F n) (decomp (n:=n) x)).trans (per _ _)
  have := NeZero.pos n
  rw [hd,show (n:ℤ)-1=((n-1:ℕ):ℤ) by omega]
  simp

def origin (a i : Fin n) : ℤ := (i.val:ℤ)-a.val

lemma origin_cast (a i : Fin n) : (origin a i : Fin n) = i-a := by
  simp [origin]

def offset (D : Fin n → ℤ) (a i : Fin n) : ℤ := F n (origin a i+D i) - F n (origin a i)

open Classical in
lemma cost (D : Fin n → ℤ) (hD : ∀ i, |D i| < (n:ℤ)) (a i : Fin n) :
    (offset D a i).natAbs + (if cross D a i then 1 else 0) = (D i).natAbs := by
  have := abs_lt.mp (hD i)
  have e : ((a-i).val:ℤ) = (-origin a i) % (n:ℤ) := by
    rw [← cast_val, Int.cast_neg, origin_cast, neg_sub]
  have f : ((i-(a+1)).val:ℤ) = (origin a i-1) % (n:ℤ) := by
    rw [← cast_val, Int.cast_sub, origin_cast, Int.cast_one,sub_add_eq_sub_sub]
  unfold offset cross
  by_cases h : 0 ≤ D i
  · rw [up _ _ h (by omega),← e]
    split_ifs <;> omega
  · rw [show origin a i+D i = origin a i - (-D i) by omega,back _ _ (by omega) (by omega),← f]
    split_ifs <;> omega

lemma sum_offset (D : Fin n → ℤ) (hv : Valid D) (a : Fin n) (ω : ℤ)
    (hs : ∑ i, D i = (n:ℤ)*ω) :
    ∑ i, offset D a i = ((n:ℤ)-1)*ω := by
  let p := Equiv.ofBijective (dest D) hv
  let k := fun i : Fin n => ((i.val:ℤ)+D i)/(n:ℤ)
  have h (i : Fin n) : origin a i+D i = origin a (p i) + n*k i := by
    have := decomp (n:=n) ((i.val:ℤ) + D i)
    simp only [Int.cast_add,Int.cast_natCast,Fin.cast_val_eq_self] at this
    change (i.val:ℤ)+D i = (p i).val+n*k i at this
    unfold origin
    linarith
  have hs' : ∑ i, k i = ω := by
    have u := sum_congr (s₁:=univ) rfl (fun i _ => h i)
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp p (origin a),← mul_sum,hs] at u
    exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne n : (n:ℤ) ≠ 0) (add_left_cancel u).symm
  simp only [offset,h,per]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,hs',Equiv.sum_comp p (fun i => F n (origin a i))]
  abel

def pos (D : Fin n → ℤ) (a i : Fin n) (k : ℕ) :=
  F n (origin a i) + if offset D a i < 0 then -(k:ℤ) else (k:ℤ)
def B (D : Fin n → ℤ) (a i : Fin n) := (offset D a i).natAbs
def path (D : Fin n → ℤ) (a i : Fin n) (k : ℕ) : ZMod (n-1) := pos D a i k

omit [NeZero n] in
lemma pos_zero (D : Fin n → ℤ) (a i : Fin n) : pos D a i 0 = F n (origin a i) := by
  simp [pos]

omit [NeZero n] in
lemma pos_last (D : Fin n → ℤ) (a i : Fin n) :
    pos D a i (B D a i) = F n (origin a i + D i) := by
  unfold pos B offset
  split <;> omega

omit [NeZero n] in
lemma pos_step (D : Fin n → ℤ) (a i : Fin n) (k : ℕ) :
    pos D a i (k+1) = pos D a i k + 1 ∨ pos D a i (k+1) = pos D a i k - 1 := by
  unfold pos
  split <;> omega

lemma pos_mid (D : Fin n → ℤ) (a i : Fin n) (y : ℤ)
    (hy : (origin a i ≤ y ∧ y ≤ origin a i + D i) ∨
      (origin a i + D i ≤ y ∧ y ≤ origin a i)) :
    ∃ k, k ≤ B D a i ∧ pos D a i k = F n y := by
  refine ⟨(F n y - F n (origin a i)).natAbs,?_⟩
  unfold pos B offset
  rcases hy with ⟨p,q⟩|⟨p,q⟩ <;>
    have h1 := mono (n:=n) _ _ p <;> have h2 := mono (n:=n) _ _ q <;>
    split <;> omega

lemma enter (D : Fin n → ℤ) (a : Fin n) (hr : Reach D a) (A : ZMod (n-1) → Prop)
    (h0 : A 0) (hA : ∀ i, A (path D a i 0) → ∀ j, j ≤ B D a i → A (path D a i j)) :
    ∀ i, 0 < B D a i → A (path D a i 0) := by
  let V := fun i => A (path D a i 0)
  have link (y : ℤ) (b : Fin n) (e : (y:Fin n)=b-a) :
      V b ↔ A (F n y : ZMod (n-1)) := by
    unfold V path
    rw [pos_zero,F_mod (origin a b),F_mod y,origin_cast,e]
  have ha : V a := by
    rw [link 0 _ (by simp)]
    simpa [F] using h0
  have ha' : V (a+1) := by
    rw [link 1 _ (by simp), show (1:ℤ) = 0+1 by rfl, deltaF]
    simpa [F] using h0
  have stepV (i : Fin n) (hi : V i) (b : Fin n) (hc : cross D b i) : V b ∧ V (b+1) := by
    have mid (x : Fin n) (d : ℤ) (he : (d:Fin n) = x-i)
        (hd : (0 ≤ d ∧ d ≤ D i) ∨ (D i ≤ d ∧ d ≤ 0)) : V x := by
      rw [link (origin a i+d) _ (by rw [Int.cast_add,origin_cast,he]; abel)]
      obtain ⟨k,hk,hp⟩ := pos_mid D a i (origin a i+d) (by omega)
      rw [← hp]
      exact hA i hi k hk
    rcases hc with h|h
    · constructor
      · exact mid b (b-i).val (by simp) (by omega)
      · exact mid (b+1) ((b-i).val+1) (by simp; abel) (by omega)
    · constructor
      · exact mid b (-((i-(b+1)).val:ℤ)-1) (by simp; abel) (by omega)
      · exact mid (b+1) (-((i-(b+1)).val:ℤ)) (by simp) (by omega)
  intro i hi
  apply hr V ha ha' stepV i
  intro h
  simp [B,offset,h] at hi

open ContractedRoute

theorem reach_goal (D : Fin n → ℤ) (hv : Valid D) (a : Fin n) (hr : Reach D a) :
    Run (path D a) (B D a) 0 0 0 (B D a) := by
  refine schedule _ _ _ _ ?_ (enter D a hr)
  intro x
  let p := Equiv.ofBijective (dest D) hv
  have e (i : Fin n) : path D a i (B D a i) = path D a (p i) 0 := by
    unfold path
    rw [pos_last,pos_zero,F_mod (origin a i + D i),F_mod (origin a (p i)),Int.cast_add,origin_cast,origin_cast]
    have he : i-a+(D i:Fin n)=p i - a := by
      change i-a+(D i:Fin n)=i+(D i:Fin n)-a
      abel
    rw [he]
  simp only [load,e,Pi.zero_apply]
  rw [Equiv.sum_comp p (fun j => if path D a j 0 = x then (1:ℤ) else 0),sub_self,sub_self]

lemma one_ne (hn : 4 ≤ n) : (1:Fin n) ≠ 0 := by
  intro h
  have h1 : (1:Fin n).val=1 := Nat.mod_eq_of_lt (by omega : 1<n)
  rw [h,Fin.val_zero] at h1
  omega

lemma step_cast (a : Fin n) (x : ℤ) : (step a x : Fin n) = Equiv.swap a (a+1) (x:Fin n) := by
  unfold step
  split_ifs with h h'
  · rw [Int.cast_add,Int.cast_one,h,Equiv.swap_apply_left]
  · rw [Int.cast_sub,Int.cast_one,h',add_sub_cancel_right,Equiv.swap_apply_right]
  · exact (Equiv.swap_apply_of_ne_of_ne h h').symm

lemma rinj (w : List (Fin 3)) (a : Fin n) (x y : ℤ)
    (h : (run a w x : Fin n) = (run a w y : Fin n)) : (x:Fin n) = (y:Fin n) := by
  induction w generalizing a x y with
  | nil => exact h
  | cons c w ih =>
    simp only [run] at h
    have e := ih _ _ _ h
    split at e
    · rw [step_cast,step_cast] at e
      exact (Equiv.swap _ _).injective e
    · exact e

lemma rperiod (w : List (Fin 3)) (a : Fin n) (x k : ℤ) :
    run a w (x+n*k) = run a w x + n*k := by
  induction w generalizing a x with
  | nil => rfl
  | cons c w ih =>
    have h : step a (x+n*k) = step a x + n*k := by
      unfold step
      have e : ((x+n*k:ℤ):Fin n) = (x:Fin n) := by
        rw [Int.cast_add, Int.cast_mul,Int.cast_natCast,CharP.cast_eq_zero (Fin n) n,zero_mul,add_zero]
      rw [e]
      split_ifs <;> omega
    rw [run,run]
    split <;> simp only [h,ih]

abbrev W := List (Fin 3)
def J (w : W) := (w.map turn).sum

lemma rappend (w v : W) (a : Fin n) (x : ℤ) :
    run a (w++v) x = run (a+(J w:Fin n)) v (run a w x) := by
  induction w generalizing a x with
  | nil => simp [J,run]
  | cons c w ih =>
    rw [List.cons_append,run,run,ih]
    simp [J,add_assoc]

def Y (a : Fin n) (w : W) (i : Fin n) := run a w i.val - a.val - J w

lemma Yinj (a : Fin n) (w : W) :
    Function.Injective (fun i => (Y a w i : Fin n)) := by
  intro i j h
  simp only [Y,Int.cast_sub,sub_left_inj] at h
  simpa using rinj _ _ _ _ h

lemma yX (a : Fin n) (w : W) (i : Fin n) :
    Y a (w++[2]) i = step (0:Fin n) (Y a w i) := by
  unfold Y
  rw [rappend]
  have h : turn 2 = 0 := by decide
  have hi : (run a w i.val : Fin n) = a + (J w:Fin n) ↔
      ((run a w i.val - a.val - J w : ℤ):Fin n) = 0 := by
    simp [sub_eq_iff_eq_add',add_comm]
  have hj : (run a w i.val : Fin n) = a + (J w:Fin n) + 1 ↔
      ((run a w i.val - a.val - J w : ℤ):Fin n) = 1 := by
    simp [sub_eq_iff_eq_add',add_assoc]
  simp only [run,if_true,J,List.map_append,List.map_singleton,List.sum_append,
    List.sum_singleton,h,add_zero,step,zero_add]
  unfold J at hi hj
  simp only [← hi,← hj]
  split_ifs <;> omega

def coord (a : Fin n) (w : W) (i : Fin n) := F n (Y a w i) + J w

lemma coordX (a : Fin n) (w : W) :
    coord a (w++[2]) = coord a w := by
  funext i
  have e : J (w++[2]) = J w := by simp [J,turn]
  unfold coord
  rw [yX,e]
  unfold step
  rw [zero_add]
  split_ifs with h h'
  · rw [deltaF,if_pos h,add_zero]
  · have hh := deltaF (n:=n) (Y a w i - 1)
    rw [sub_add_cancel,Int.cast_sub,Int.cast_one,h',sub_self,if_pos rfl,add_zero] at hh
    rw [← hh]
  · rfl

lemma prepare (_hn : 4 ≤ n) (a : Fin n) (w : W) (i : Fin n) (t : Fin n)
    (ht : t = 0 ∨ t = 1) (hi : (Y a w i:Fin n)=0 ∨ (Y a w i:Fin n)=1) :
    ∃ v : W, coord a v = coord a w ∧ rots v = rots w ∧ J v = J w ∧ (Y a v i:Fin n) = t := by
  by_cases e : (Y a w i:Fin n) = t
  · exact ⟨w,rfl,rfl,rfl,e⟩
  refine ⟨w++[2],coordX a w,by simp [rots],by simp [J,turn],?_⟩
  rw [yX,step_cast,zero_add]
  rcases ht with rfl|rfl <;> rcases hi with h|h <;> simp_all

lemma coordL (a : Fin n) (w : W) (i : Fin n) :
    coord a (w++[0]) i = coord a w i + if (Y a w i:Fin n) = 1 then 1 else 0 := by
  have e : J (w++[0]) = J w+1 := by simp [J,turn]
  have z : Y a (w++[0]) i = Y a w i - 1 := by
    unfold Y
    rw [e,rappend]
    simp [run,sub_add_eq_sub_sub]
  have h := deltaF (n:=n) (Y a w i - 1)
  rw [sub_add_cancel,Int.cast_sub,Int.cast_one] at h
  simp only [sub_eq_zero] at h
  unfold coord
  rw [e,z]
  split_ifs at * <;> omega

lemma coordR (a : Fin n) (w : W) (i : Fin n) :
    coord a (w++[1]) i = coord a w i - if (Y a w i:Fin n) = 0 then 1 else 0 := by
  have e : J (w++[1]) = J w-1 := by simp [J,turn,sub_eq_add_neg]
  have z : Y a (w++[1]) i = Y a w i + 1 := by
    unfold Y
    rw [e,rappend]
    simp only [run,show (1:Fin 3) ≠ 2 by decide,if_false]
    omega
  unfold coord
  rw [e,z,deltaF]
  split <;> omega

omit [NeZero n] in
lemma rots_inc (u : Fin n → ℕ) (i : Fin n) : ∑ j, inc u i j = (∑ j, u j)+1 := by
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ u (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, inc u i j = ∑ j ∈ univ.erase i, u j :=
    sum_congr rfl fun j hj => by simp [inc,(mem_erase.mp hj).1]
  rw [he]
  simp [inc,add_right_comm]

omit [NeZero n] in
lemma total_inc (D : Fin n → ℤ) (a : Fin n) (u : Fin n → ℕ) (i : Fin n) :
    ∑ j, (pos D a j (inc u i j) - pos D a j 0) =
      (∑ j, (pos D a j (u j) - pos D a j 0)) +
      (pos D a i (u i+1) - pos D a i (u i)) := by
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => pos D a j (u j) - pos D a j 0) (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, (pos D a j (inc u i j) - pos D a j 0) =
      ∑ j ∈ univ.erase i, (pos D a j (u j) - pos D a j 0) :=
    sum_congr rfl fun j hj => by simp [inc,(mem_erase.mp hj).1]
  rw [he]
  simp only [inc,Function.update_self]
  abel

theorem perform (hn : 4 ≤ n) (D : Fin n → ℤ) (a : Fin n)
    {c : ZMod (n-1)} {u : Fin n → ℕ} (hr : Run (path D a) (B D a) 0 0 c u) :
    ∃ w : W, rots w = ∑ i, u i ∧ (J w : ZMod (n-1)) = c ∧
      J w = ∑ i, (pos D a i (u i) - pos D a i 0) ∧
      ∀ i, coord a w i = pos D a i (u i) := by
  induction hr with
  | start => exact ⟨[],by simp [rots],by simp [J],by simp [J],
      by simp [coord,Y,run,J,pos_zero,origin]⟩
  | @push z i _ hl ih =>
    obtain ⟨w,hw,hc,hj,hp⟩ := ih
    have hz : (F n (Y a w i) : ZMod (n-1)) = 0 := by
      have hh := hp i
      unfold coord at hh
      unfold path at hc
      rw [← hh, Int.cast_add] at hc
      exact add_right_cancel (hc.symm.trans (zero_add _).symm)
    have hi := (zero_iff hn _).mp hz
    rcases pos_step D a i (z i) with h|h
    · obtain ⟨v,hv,rv,jv,iv⟩ := prepare hn a w i 1 (Or.inr rfl) hi
      have jt : J (v++[0]) = J w+1 := by simp [J,turn] at jv ⊢; rw [jv]
      refine ⟨v++[0],?_,?_,?_,?_⟩
      · rw [rots_inc,← hw,← rv]
        simp [rots]
      · rw [jt,Int.cast_add,Int.cast_one,hc]
        unfold path
        simp [h]
      · rw [jt,hj,total_inc,h]
        omega
      · intro j
        have he : (Y a v j:Fin n)=1 ↔ j=i :=
          ⟨fun e => Yinj a v (e.trans iv.symm),by rintro rfl; exact iv⟩
        rw [coordL,hv,hp]
        by_cases q : j=i
        · subst j; simp [inc,h,iv]
        · simp [he,q,inc]
    · obtain ⟨v,hv,rv,jv,iv⟩ := prepare hn a w i 0 (Or.inl rfl) hi
      have jt : J (v++[1]) = J w-1 := by simp [J,turn,sub_eq_add_neg] at jv ⊢; rw [jv]
      refine ⟨v++[1],?_,?_,?_,?_⟩
      · rw [rots_inc,← hw,← rv]
        simp [rots]
      · rw [jt,Int.cast_sub,Int.cast_one,hc]
        unfold path
        simp [h]
      · rw [jt,hj,total_inc,h]
        omega
      · intro j
        have he : (Y a v j:Fin n)=0 ↔ j=i :=
          ⟨fun e => Yinj a v (e.trans iv.symm),by rintro rfl; exact iv⟩
        rw [coordR,hv,hp]
        by_cases q : j=i
        · subst j; simp [inc,h,iv]
        · simp [he,q,inc]

lemma align (hn : 4 ≤ n) (a : Fin n) (w : W) (T : Fin n → ℤ)
    (ht : Function.Bijective (fun i => (T i:Fin n)))
    (hf : ∀ i, F n (Y a w i) = F n (T i)) :
    ∃ v : W, rots v = rots w ∧ J v = J w ∧ Y a v = T := by
  obtain ⟨i,hi⟩ := ht.2 0
  change (T i:Fin n)=0 at hi
  have hi' : (Y a w i:Fin n) = 0 ∨ (Y a w i:Fin n) = 1 := by
    rcases eq_fiber hn _ _ (hf i) with e|⟨h,_⟩|⟨h,e⟩
    · exact Or.inl (e ▸ hi)
    · exact Or.inl h
    · exact Or.inr (by rw [e,Int.cast_add,Int.cast_one,h,zero_add])
  obtain ⟨v,hv,rv,jv,iv⟩ := prepare hn a w i 0 (Or.inl rfl) hi'
  refine ⟨v,rv,jv,?_⟩
  funext j
  have hh : F n (Y a v j) = F n (T j) := by
    have := congrFun hv j
    unfold coord at this
    rw [jv] at this
    exact (add_right_cancel this).trans (hf j)
  rcases eq_fiber hn _ _ hh with e|⟨h,e⟩|⟨h,e⟩
  · exact e
  · have eq : j=i := Yinj a v (h.trans iv.symm)
    subst j
    rw [e,Int.cast_add,Int.cast_one,h,zero_add] at hi
    exact False.elim (one_ne hn hi)
  · have eq : j=i := ht.1 (h.trans hi.symm)
    subst j
    rw [e,Int.cast_add,Int.cast_one,h,zero_add] at iv
    exact False.elim (one_ne hn iv)

theorem realize : Realization := by
  intro n inst hn D a ω hv hd hs hr
  obtain ⟨w,hw,_,hj,hp⟩ := perform hn D a (reach_goal D hv a hr)
  have he : J w = ((n:ℤ)-1)*ω := by
    simp only [pos_zero,pos_last] at hj
    exact hj.trans (sum_offset D hv a ω hs)
  let T := fun i => origin a i + D i - n*ω
  have ht : Function.Bijective (fun i => (T i:Fin n)) := by
    have e (i : Fin n) : (T i:Fin n) = dest D i - a := by
      unfold T dest
      rw [Int.cast_sub,Int.cast_add,origin_cast,Int.cast_mul,Int.cast_natCast,
        CharP.cast_eq_zero (Fin n) n]
      simp only [zero_mul,sub_zero]
      abel
    simp only [e]
    exact (Equiv.subRight a).bijective.comp hv
  have hf (i : Fin n) : F n (Y a w i) = F n (T i) := by
    have h := hp i
    rw [coord,he,pos_last] at h
    unfold T
    rw [sub_eq_add_neg, ← mul_neg, per]
    linarith
  obtain ⟨v,rv,jv,eq⟩ := align hn a w T ht hf
  refine ⟨v,?_,jv.trans he,?_⟩
  · intro x
    have e := congrFun eq (x:Fin n)
    unfold Y T origin at e
    rw [jv,he] at e
    have p := rperiod v a ((x:Fin n).val:ℤ) (x/n)
    rw [← decomp x] at p
    have hd' := decomp (n:=n) x
    linarith
  · classical
    rw [rv,hw]
    have eq := sum_congr (s₁:=univ) rfl (fun i _ => cost D hd a i)
    rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at eq
    exact eq

end Alaniya.Contract


namespace Alaniya
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

def Stable (D : Fin n → ℤ) (S : Finset (Fin n)) : Prop := ∀ i, dest D i ∈ S ↔ i ∈ S

open Classical in
noncomputable def hits (D : Fin n → ℤ) (S : Finset (Fin n)) (a : Fin n) : ℕ :=
  (S.filter (cross D a)).card

def restr (D : Fin n → ℤ) (S : Finset (Fin n)) (i : Fin n) : ℤ :=
  if i ∈ S then D i else 0

def FluxOK (D : Fin n → ℤ) : Prop :=
  ∀ S : Finset (Fin n), Stable D S → ∀ a : Fin n,
    ∃ f b : ℕ, hits D S a = f+b ∧ (∑ i ∈ S, D i) = (n:ℤ)*((f:ℤ)-b)

def EndOK (D : Fin n → ℤ) : Prop :=
  ∀ i, D i ≠ 0 → cross D (dest D i) i ∨ cross D (dest D i - 1) i

def Sealed (D : Fin n → ℤ) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ b, cross D b i → b ∈ S ∧ b+1 ∈ S

variable {D : Fin n → ℤ} {S T P : Finset (Fin n)}

theorem stable_of_maps (hv : Valid D) (hm : ∀ i ∈ S, dest D i ∈ S) : Stable D S := by
  have he : S.image (dest D) = S := eq_of_subset_of_card_le
    (image_subset_iff.mpr hm) (by rw [card_image_of_injective S hv.1])
  intro i
  exact ⟨fun h => by
    obtain ⟨j,hj,hji⟩ := mem_image.mp (show dest D i ∈ S.image (dest D) by rwa [he])
    rwa [← hv.1 hji], hm i⟩

theorem Sealed.stable (hs : Sealed D S) (hv : Valid D) (he : EndOK D) :
    Stable D S := by
  apply stable_of_maps hv
  intro i hi
  by_cases h : D i = 0
  · simpa [dest, h] using hi
  rcases he i h with h'|h'
  · exact (hs i hi _ h').1
  · simpa using (hs i hi _ h').2

theorem Sealed.zero (hs : Sealed D S) (hv : Valid D) (he : EndOK D)
    (hf : FluxOK D) (hp : S ≠ univ) : ∑ i ∈ S, D i = 0 := by
  classical
  obtain ⟨a,ha⟩ : ∃ a, a ∉ S := by
    by_contra! h
    exact hp (eq_univ_of_forall h)
  obtain ⟨f,b,hc,h⟩ := hf S (hs.stable hv he) a
  have hz : hits D S a = 0 := by
    unfold hits
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun i hi hi' => ha (hs i hi _ hi').1
  have h1 : f = 0 := by omega
  have h2 : b = 0 := by omega
  simpa [h1,h2] using h

theorem Sealed.inter (hs : Sealed D S) (ht : Sealed D T) : Sealed D (S ∩ T) := by
  intro i hi b hb
  obtain ⟨h1,h2⟩ := mem_inter.mp hi
  exact ⟨mem_inter.mpr ⟨(hs i h1 b hb).1,(ht i h2 b hb).1⟩,
    mem_inter.mpr ⟨(hs i h1 b hb).2,(ht i h2 b hb).2⟩⟩

theorem Sealed.union (hs : Sealed D S) (ht : Sealed D T) : Sealed D (S ∪ T) := by
  intro i hi b hb
  rcases mem_union.mp hi with h|h
  · exact ⟨mem_union_left _ (hs i h b hb).1,mem_union_left _ (hs i h b hb).2⟩
  · exact ⟨mem_union_right _ (ht i h b hb).1,mem_union_right _ (ht i h b hb).2⟩

theorem exists_periphery (hv : Valid D) (he : EndOK D) (hf : FluxOK D)
    (hs : (∑ i, D i) = (n:ℤ)) :
    ∃ U : Finset (Fin n), Sealed D U ∧ U ≠ univ ∧
      ∀ V, Sealed D V → V ≠ univ → V ⊆ U := by
  classical
  let F := (univ : Finset (Finset (Fin n))).filter fun V => Sealed D V ∧ V ≠ univ
  have hem : (∅ : Finset (Fin n)) ∈ F := by
    exact mem_filter.mpr ⟨mem_univ _, by simp [Sealed], Finset.univ_nonempty.ne_empty.symm⟩
  obtain ⟨U,hu,hmax⟩ := F.exists_max_image card ⟨_,hem⟩
  obtain ⟨hc,hp⟩ := (mem_filter.mp hu).2
  refine ⟨U,hc,hp,?_⟩
  intro V hV hpV
  have hne : U ∪ V ≠ univ := by
    intro heq
    have hip : U ∩ V ≠ univ := fun h =>
      hp (eq_univ_of_forall fun i => (mem_inter.mp (h.symm ▸ mem_univ i : i ∈ U ∩ V)).1)
    have h := sum_union_inter (s₁ := U) (s₂ := V) (f := D)
    rw [heq, hs, hc.zero hv he hf hp, hV.zero hv he hf hpV,
      (hc.inter hV).zero hv he hf hip] at h
    have : n ≠ 0 := NeZero.ne n
    omega
  have hu' := hmax (U ∪ V) (mem_filter.mpr ⟨mem_univ _,hc.union hV,hne⟩)
  have heq := eq_of_subset_of_card_le (subset_union_left : U ⊆ U ∪ V) hu'
  exact fun i hi => by rw [heq]; exact mem_union_right U hi


open Classical in
noncomputable def orbit (D : Fin n → ℤ) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => ∀ S, Stable D S → i ∈ S → j ∈ S

theorem mem_orbit {i j : Fin n} :
    j ∈ orbit D i ↔ ∀ S, Stable D S → i ∈ S → j ∈ S := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ j))

theorem self_orbit (i : Fin n) : i ∈ orbit D i :=
  mem_orbit.mpr fun _ _ h => h

theorem stable_orbit (i : Fin n) : Stable D (orbit D i) := by
  intro j
  simp only [mem_orbit]
  exact ⟨fun h S hs hi => (hs j).mp (h S hs hi),fun h S hs hi => (hs j).mpr (h S hs hi)⟩

theorem stable_diff (hs : Stable D S) (ht : Stable D T) : Stable D (S \ T) := by
  intro i
  simp only [mem_sdiff,hs i,ht i]

theorem stable_univ : Stable D univ := fun i => by simp

theorem orbit_reverse {i j : Fin n} (h : j ∈ orbit D i) : i ∈ orbit D j := by
  refine mem_orbit.mpr fun S hs hj => ?_
  by_contra hi
  exact (mem_sdiff.mp ((mem_orbit.mp h) _ (stable_diff stable_univ hs)
    (mem_sdiff.mpr ⟨mem_univ _, hi⟩))).2 hj

theorem orbit_eq {i j : Fin n} (h : j ∈ orbit D i) : orbit D i = orbit D j :=
  Subset.antisymm
    (fun _ hx => mem_orbit.mp hx _ (stable_orbit j) (orbit_reverse h))
    (fun _ hx => mem_orbit.mp hx _ (stable_orbit i) h)

noncomputable def outside (D : Fin n → ℤ) (U : Finset (Fin n)) :
    Finset (Finset (Fin n)) := (U.filter fun i => D i ≠ 0).image (orbit D)

theorem outside_disj (U : Finset (Fin n)) :
    (↑(outside D U) : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro S hs T ht hne
  obtain ⟨i,_,rfl⟩ := mem_image.mp (show S ∈ outside D U from hs)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (show T ∈ outside D U from ht)
  exact disjoint_left.mpr fun _ hx hy => hne ((orbit_eq hx).trans (orbit_eq hy).symm)

theorem outside_cover {U : Finset (Fin n)} {i : Fin n} (hi : i ∈ U) (hd : D i ≠ 0) :
    ∃ B ∈ outside D U, i ∈ B :=
  ⟨orbit D i, mem_image.mpr ⟨_,mem_filter.mpr ⟨hi,hd⟩,rfl⟩,self_orbit i⟩

theorem hits_zero_of_miss (hf : FluxOK D) (hs : Stable D S) (a : Fin n)
    (ha : ∀ i ∈ S, ¬cross D a i) : ∑ i ∈ S, D i = 0 := by
  classical
  obtain ⟨f,b,hc,h⟩ := hf S hs a
  have hz : hits D S a = 0 := by
    unfold hits
    rw [card_eq_zero, filter_eq_empty_iff]
    exact ha
  have h1 : f = 0 := by omega
  have h2 : b = 0 := by omega
  simpa [h1,h2] using h

theorem outside_props (hv : Valid D) (he : EndOK D) (hf : FluxOK D)
    {U : Finset (Fin n)} (hu : Sealed D U) (hp : U ≠ univ) (hb : S ∈ outside D U) :
    S.Nonempty ∧ Stable D S ∧ S ⊆ U ∧ (∀ i ∈ S, D i ≠ 0) ∧ (∑ i ∈ S, D i) = 0 ∧
      ∀ i ∈ S, orbit D i = S := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨hj,hz⟩ := mem_filter.mp hj
  have hu' : orbit D j ⊆ U := fun _ h => mem_orbit.mp h _ (hu.stable hv he) hj
  refine ⟨⟨j,self_orbit j⟩,stable_orbit j,hu',?_,?_,fun i hi => (orbit_eq hi).symm⟩
  · intro i hi h
    have hst : Stable D {i} := by
      apply stable_of_maps hv
      simp [dest, h]
    have hji := mem_orbit.mp (orbit_reverse hi) _ hst (mem_singleton_self _)
    exact hz (by rwa [mem_singleton.mp hji])
  · obtain ⟨a,ha⟩ : ∃ a, a ∉ U := by
      by_contra! h
      exact hp (eq_univ_of_forall h)
    exact hits_zero_of_miss hf (stable_orbit j) a fun i hi hc => ha (hu i (hu' hi) a hc).1

def Incident (S : Finset (Fin n)) (a : Fin n) : Prop := a ∈ S ∨ a+1 ∈ S

def RouteBound (D : Fin n → ℤ) (P : Finset (Fin n)) (B : Finset (Finset (Fin n))) : Prop :=
  ∀ (s t p : Fin n) (C : Finset (Finset (Fin n))) (r : Finset (Fin n) → Fin n)
    (L : ℕ) (g : ℕ → Fin n), C ⊆ B → Incident P p → (∀ S ∈ C, Incident S (r S)) →
    g 0 = s → g L = t+1 → (∀ j < L, g (j+1) = g j + 1 ∨ g (j+1) = g j - 1) →
    (∃ j ≤ L, g j = p) → (∀ S ∈ C, ∃ j ≤ L, g j = r S) →
    ∃ w : List (Fin 3), Realizes (fun i => D i - 1) s w ∧ s + ((w.map turn).sum : Fin n) = t ∧
      rots w + hits D P p + (∑ S ∈ C, hits D S (r S)) ≤ (∑ i, (D i).natAbs) + L

theorem restr_valid (hv : Valid D) (hs : Stable D S) : Valid (restr D S) := by
  apply Finite.injective_iff_bijective.mp
  intro i j h
  have act (x : Fin n) (hx : x ∈ S) : dest (restr D S) x = dest D x := by
    simp [dest, restr, hx]
  have idle (x : Fin n) (hx : x ∉ S) : dest (restr D S) x = x := by
    simp [dest, restr, hx]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rw [act _ hi, act _ hj] at h
    exact hv.1 h
  · rw [act _ hi, idle _ hj] at h
    exact (hj (h ▸ (hs i).mpr hi)).elim
  · rw [idle _ hi, act _ hj] at h
    exact (hi (h.symm ▸ (hs j).mpr hj)).elim
  · rwa [idle _ hi, idle _ hj] at h

omit [NeZero n] in
theorem restr_lt (hd : ∀ i, |D i| < (n:ℤ)) (S : Finset (Fin n)) :
    ∀ i, |restr D S i| < (n:ℤ) := by
  intro i
  have h := hd i
  unfold restr
  split
  · exact h
  · rw [abs_zero]; exact (abs_nonneg _).trans_lt h

omit [NeZero n] in
theorem restr_sum (D : Fin n → ℤ) (S : Finset (Fin n)) :
    ∑ i, restr D S i = ∑ i ∈ S, D i := by
  unfold restr
  rw [← sum_filter]
  simp

theorem restr_cross (D : Fin n → ℤ) (S : Finset (Fin n)) (a i : Fin n) :
    cross (restr D S) a i ↔ i ∈ S ∧ cross D a i := by
  by_cases hi : i ∈ S
  · simp [cross, restr, hi]
  · simp [cross, restr, hi]

theorem restr_hits (D : Fin n → ℤ) (S : Finset (Fin n)) (a : Fin n) :
    crossings (restr D S) a = hits D S a := by
  classical
  unfold crossings hits
  congr 1
  ext i
  simp [restr_cross]

theorem reach_finset (a : Fin n) :
    Reach D a ↔ ∀ A : Finset (Fin n), a ∈ A → a+1 ∈ A → Sealed D A →
      ∀ i, D i ≠ 0 → i ∈ A := by
  classical
  refine ⟨fun h A => h (· ∈ A), ?_⟩
  intro h A h1 h2 h3 i hi
  let T := univ.filter A
  have hm (x : Fin n) : x ∈ T ↔ A x := mem_filter.trans (and_iff_right (mem_univ _))
  apply (hm i).mp (h T ((hm _).mpr h1) ((hm _).mpr h2) ?_ i hi)
  intro x hx b hb
  obtain ⟨hl,hr⟩ := h3 x ((hm _).mp hx) _ hb
  exact ⟨(hm _).mpr hl,(hm _).mpr hr⟩

theorem reach_small (hv : Valid D) (he : EndOK D) (hs : Stable D S)
    (hc : ∀ i ∈ S, orbit D i = S) (a : Fin n) (ha : Incident S a) :
    Reach (restr D S) a := by
  rw [reach_finset]
  intro A h1 h2 h3 i hi
  have his : i ∈ S := by by_contra hn; simp [restr, hn] at hi
  have hst : Stable D (S ∩ A) := by
    apply stable_of_maps hv
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_inter.mp hj
    refine mem_inter.mpr ⟨(hs _).mpr hj,?_⟩
    by_cases h : D j = 0
    · simpa [dest, h] using hj'
    rcases he j h with h'|h'
    · exact (h3 j hj' _ ((restr_cross ..).mpr ⟨hj,h'⟩)).1
    · simpa using (h3 j hj' _ ((restr_cross ..).mpr ⟨hj,h'⟩)).2
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ S, j ∈ A := ha.elim (fun h => ⟨_,h,h1⟩) (fun h => ⟨_,h,h2⟩)
  have ho : i ∈ orbit D j := by rwa [hc j hj]
  exact (mem_inter.mp (mem_orbit.mp ho _ hst (mem_inter.mpr ⟨hj,hj'⟩))).2

theorem reach_large {U : Finset (Fin n)} (hu : Sealed D U)
    (hm : ∀ V, Sealed D V → V ≠ univ → V ⊆ U) (hf : FluxOK D)
    (hst : Stable D (univ \ U)) (hsum : (∑ i ∈ univ \ U, D i) = (n:ℤ))
    (hsub : univ \ U ⊆ S) (a : Fin n) (ha : Incident (univ \ U) a) :
    Reach (restr D S) a := by
  rw [reach_finset]
  intro A h1 h2 h3 i _
  have hall : U ∪ A = univ := by
    by_contra hne
    have hc : Sealed D (U ∪ A) := by
      intro j hj b hb
      rcases mem_union.mp hj with h|h
      · exact ⟨mem_union_left _ (hu j h b hb).1,mem_union_left _ (hu j h b hb).2⟩
      by_cases hj' : j ∈ U
      · exact ⟨mem_union_left _ (hu j hj' b hb).1,mem_union_left _ (hu j hj' b hb).2⟩
      have hh := h3 j h b ((restr_cross ..).mpr ⟨hsub (mem_sdiff.mpr ⟨mem_univ _,hj'⟩),hb⟩)
      exact ⟨mem_union_right _ hh.1,mem_union_right _ hh.2⟩
    have hh := hm _ hc hne
    rcases ha with h|h
    · exact (mem_sdiff.mp h).2 (hh (mem_union_right _ h1))
    · exact (mem_sdiff.mp h).2 (hh (mem_union_right _ h2))
  by_contra hi
  have hz : ∑ j ∈ univ \ U, D j = 0 := by
    apply hits_zero_of_miss hf hst i
    intro j hj h
    have hj' : j ∈ A := (mem_union.mp (by rw [hall]; exact mem_univ j : j ∈ U ∪ A)).resolve_left
      (mem_sdiff.mp hj).2
    exact hi (h3 j hj' i ((restr_cross ..).mpr ⟨hsub hj,h⟩)).1
  have : n ≠ 0 := NeZero.ne n
  omega

namespace AssemblyAux

private lemma step_sub (a : Fin n) (x d : ℤ) :
    step (a - (d : Fin n)) (x - d) = step a x - d := by
  simp only [step, Int.cast_sub, sub_left_inj, sub_add_eq_add_sub]
  split_ifs <;> omega

private lemma run_sub (a : Fin n) (w : List (Fin 3)) (x d : ℤ) :
    run (a - (d : Fin n)) w (x - d) = run a w x - d := by
  induction w generalizing a x with
  | nil => rfl
  | cons c w ih =>
    rw [run, run, sub_add_eq_add_sub, step_sub]
    by_cases hc : c = 2
    · simp only [if_pos hc, ih]
    · simp only [if_neg hc, ih]

private lemma run_append (a : Fin n) (u v : List (Fin 3)) (x : ℤ) :
    run a (u ++ v) x = run (a + ((u.map turn).sum : Fin n)) v (run a u x) := by
  induction u generalizing a x with
  | nil => simp [run]
  | cons c u ih =>
    rw [List.cons_append, run, run, ih]
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_assoc]

private lemma rots_append (u v : List (Fin 3)) :
    rots (u ++ v) = rots u + rots v := by
  simp [rots]

private lemma cast_turn (w : List (Fin 3)) (d : ℤ)
    (hw : (w.map turn).sum = ((n:ℤ)-1)*d) :
    ((w.map turn).sum : Fin n) = -(d : Fin n) := by
  simp [hw]

private lemma pass_restr (D : Fin n → ℤ) (S T : Finset (Fin n))
    (hst : Stable D S) (hdisj : Disjoint S T) (x : ℤ) :
    restr D T ((x + restr D S (x : Fin n) : ℤ) : Fin n) = restr D T (x : Fin n) := by
  by_cases hx : (x : Fin n) ∈ S
  · have hd : dest D (x : Fin n) ∈ S := (hst _).mpr hx
    have h₁ := Finset.disjoint_left.mp hdisj hx
    have h₂ := Finset.disjoint_left.mp hdisj hd
    unfold dest at h₂
    simp [restr, hx, h₁, h₂]
  · simp [restr, hx]

private lemma take_step (a b : Fin n) (h : b = a + 1 ∨ b = a - 1) :
    ∃ c : Fin 3, c ≠ 2 ∧ a + (turn c : Fin n) = b := by
  rcases h with rfl | rfl
  · exact ⟨0, by decide, by simp [turn]⟩
  · exact ⟨1, by decide, by simp [turn, sub_eq_add_neg]⟩

private lemma assembleCore (D : Fin n → ℤ) (K : Finset (Finset (Fin n)))
    (r : Finset (Fin n) → Fin n) (ω : Finset (Fin n) → ℤ) (L : ℕ) (g : ℕ → Fin n)
    (hdisj : ∀ S ∈ K, ∀ T ∈ K, S ≠ T → Disjoint S T)
    (hstab : ∀ S ∈ K, Stable D S)
    (hw : ∀ S ∈ K, ∃ w : List (Fin 3), Realizes (fun i => restr D S i - ω S) (r S) w ∧
      (w.map turn).sum = ((n:ℤ)-1)*ω S ∧
      rots w + crossings (restr D S) (r S) = ∑ i, (restr D S i).natAbs)
    (hstep : ∀ j < L, g (j+1) = g j + 1 ∨ g (j+1) = g j - 1)
    (hvisit : ∀ S ∈ K, ∃ j ≤ L, g j = r S) :
    ∃ w : List (Fin 3),
      Realizes (fun i => (∑ S ∈ K, restr D S i) - ∑ S ∈ K, ω S) (g 0) w ∧
      g 0 + ((w.map turn).sum : Fin n) = g L - ((∑ S ∈ K, ω S : ℤ) : Fin n) ∧
      rots w + ∑ S ∈ K, crossings (restr D S) (r S) =
        (∑ S ∈ K, ∑ i, (restr D S i).natAbs) + L := by
  by_cases h : ∃ S ∈ K, g 0 = r S
  · obtain ⟨S, hS, hr⟩ := h
    obtain ⟨u, hu, hut, hur⟩ := hw S hS
    obtain ⟨v, hv, hvt, hvr⟩ := assembleCore D (K.erase S) r ω L g
      (fun A hA B hB => hdisj A (mem_of_mem_erase hA) B (mem_of_mem_erase hB))
      (fun A hA => hstab A (mem_of_mem_erase hA))
      (fun A hA => hw A (mem_of_mem_erase hA)) hstep
      (fun A hA => hvisit A (mem_of_mem_erase hA))
    have hu' := cast_turn u (ω S) hut
    refine ⟨u ++ v, ?_, ?_, ?_⟩
    · intro x
      have hux : run (g 0) u x = x + restr D S (x : Fin n) - ω S := by
        rw [hr, hu, add_sub_assoc]
      rw [run_append, hux, hu', ← sub_eq_add_neg, run_sub, hv]
      have hrest :
          (∑ T ∈ K.erase S, restr D T ((x + restr D S (x : Fin n) : ℤ) : Fin n)) =
            ∑ T ∈ K.erase S, restr D T (x : Fin n) := by
        refine sum_congr rfl fun T hT => ?_
        exact pass_restr D S T (hstab S hS)
          (hdisj S hS T (mem_of_mem_erase hT) (mem_erase.mp hT).1.symm) x
      dsimp only
      rw [hrest, ← add_sum_erase K (fun T => restr D T (x : Fin n)) hS, ← add_sum_erase K ω hS]
      abel
    · rw [List.map_append, List.sum_append, Int.cast_add, hu',
        ← add_sum_erase K ω hS, Int.cast_add, add_comm (-(ω S : Fin n)), ← add_assoc, hvt]
      abel
    · rw [rots_append, ← add_sum_erase K (fun T => crossings (restr D T) (r T)) hS,
        ← add_sum_erase K (fun T => ∑ i, (restr D T i).natAbs) hS]
      omega
  · cases L with
    | zero =>
      have hK : K = ∅ := by
        apply eq_empty_of_forall_notMem
        intro S hS
        obtain ⟨j, hj, hjr⟩ := hvisit S hS
        exact h ⟨S, hS, by simpa [Nat.eq_zero_of_le_zero hj] using hjr⟩
      exact ⟨[], by simp [Realizes, run, hK], by simp [hK], by simp [rots, hK]⟩
    | succ L =>
      obtain ⟨c, hc, hcg⟩ := take_step _ _ (hstep 0 (Nat.zero_lt_succ L))
      have ht (S) (hS : S ∈ K) : ∃ j ≤ L, g (j+1) = r S := by
        obtain ⟨j, hj, hjr⟩ := hvisit S hS
        cases j with
        | zero => exact (h ⟨S, hS, hjr⟩).elim
        | succ j => exact ⟨j, Nat.le_of_succ_le_succ hj, hjr⟩
      obtain ⟨v, hv, hvt, hvr⟩ := assembleCore D K r ω L (fun j => g (j+1))
        hdisj hstab hw (fun j hj => hstep (j+1) (Nat.succ_lt_succ hj)) ht
      refine ⟨c :: v, ?_, ?_, ?_⟩
      · intro x
        rw [run, if_neg hc, hcg]
        exact hv x
      · rw [List.map_cons, List.sum_cons, Int.cast_add, ← add_assoc, hcg]
        exact hvt
      · have hr : rots (c :: v) = rots v + 1 := by simp [rots, hc]
        rw [hr]
        omega
termination_by K.card + L
decreasing_by
  · have := card_pos.mpr ⟨S, hS⟩
    rw [card_erase_of_mem hS]
    omega
  · omega

end AssemblyAux

/-- Assemble the block words during a walk through the prescribed cursor positions. -/
theorem assemble (D : Fin n → ℤ) (K : Finset (Finset (Fin n)))
    (r : Finset (Fin n) → Fin n) (ω : Finset (Fin n) → ℤ)
    (s t : Fin n) (L : ℕ) (g : ℕ → Fin n)
    (hcover : ∀ i, ∃ S ∈ K, i ∈ S)
    (hdisj : ∀ S ∈ K, ∀ T ∈ K, S ≠ T → Disjoint S T)
    (hstab : ∀ S ∈ K, Stable D S)
    (hω : ∑ S ∈ K, ω S = 1)
    (hw : ∀ S ∈ K, ∃ w : List (Fin 3), Realizes (fun i => restr D S i - ω S) (r S) w ∧
      (w.map turn).sum = ((n:ℤ)-1)*ω S ∧
      rots w + crossings (restr D S) (r S) = ∑ i, (restr D S i).natAbs)
    (hs : g 0 = s) (ht : g L = t+1)
    (hstep : ∀ j < L, g (j+1) = g j + 1 ∨ g (j+1) = g j - 1)
    (hvisit : ∀ S ∈ K, ∃ j ≤ L, g j = r S) :
    ∃ w : List (Fin 3), Realizes (fun i => D i - 1) s w ∧
      s + ((w.map turn).sum : Fin n) = t ∧
      rots w + ∑ S ∈ K, crossings (restr D S) (r S) = (∑ i, (D i).natAbs) + L := by
  have he (i : Fin n) :
      (∑ S ∈ K, restr D S i) = D i ∧ (∑ S ∈ K, (restr D S i).natAbs) = (D i).natAbs := by
    obtain ⟨S, hS, hi⟩ := hcover i
    have hz (T) (hT : T ∈ K) (hne : T ≠ S) : restr D T i = 0 := by
      exact if_neg (disjoint_left.mp (hdisj S hS T hT hne.symm) hi)
    constructor
    · rw [sum_eq_single_of_mem S hS hz]
      simp [restr, hi]
    · rw [sum_eq_single_of_mem S hS (fun T hT hne => by simp [hz T hT hne])]
      simp [restr, hi]
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := AssemblyAux.assembleCore D K r ω L g hdisj hstab hw hstep hvisit
  refine ⟨w, ?_, ?_, ?_⟩
  · simpa only [hs, hω, fun i => (he i).1] using hw₁
  · simpa [hs, ht, hω] using hw₂
  · rw [sum_comm (s := K) (t := univ)] at hw₃
    simpa only [fun i => (he i).2] using hw₃


theorem route_bound {U : Finset (Fin n)} (hr : Realization) (hn : 4 ≤ n) (hv : Valid D)
    (hd : ∀ i, |D i| < (n:ℤ)) (ht : (∑ i, D i) = (n:ℤ))
    (he : EndOK D) (hf : FluxOK D)
    (hu : Sealed D U) (hne : U ≠ univ) (hm : ∀ V, Sealed D V → V ≠ univ → V ⊆ U) :
    RouteBound D (univ \ U) (outside D U) := by
  classical
  intro s t p C r L g hc hp hci hs htg hstep hvp hvc
  let Z := C.biUnion id
  let R := univ \ Z
  let K := insert R C
  let ω : Finset (Fin n) → ℤ := fun S => if S = R then 1 else 0
  let d : Finset (Fin n) → Fin n := fun S => if S = R then p else r S
  have prop := fun S hS => outside_props hv he hf hu hne (hc (show S ∈ C from hS))
  have hz (i : Fin n) : i ∈ Z ↔ ∃ S ∈ C, i ∈ S := mem_biUnion
  have zU : Z ⊆ U := by
    intro i hi
    obtain ⟨S,hS,hi⟩ := (hz i).mp hi
    exact (prop S hS).2.2.1 hi
  have hsub : univ \ U ⊆ R := sdiff_subset_sdiff (Subset.refl _) zU
  have zst : Stable D Z := by
    intro i
    rw [hz, hz]
    exact ⟨fun ⟨S,hS,hi⟩ => ⟨S,hS,((prop S hS).2.1 _).mp hi⟩,
      fun ⟨S,hS,hi⟩ => ⟨S,hS,((prop S hS).2.1 _).mpr hi⟩⟩
  have hS0 : ∑ i ∈ Z, D i = 0 := by
    have hdis : (↑C : Set (Finset (Fin n))).PairwiseDisjoint id :=
      fun S hS T hT hn => outside_disj U (hc hS) (hc hT) hn
    rw [show Z = C.biUnion id from rfl, sum_biUnion hdis]
    exact sum_eq_zero fun S hS => (prop S hS).2.2.2.2.1
  have hR : ∑ i ∈ R, D i = (n:ℤ) := by
    have h := sum_sdiff (f := D) (subset_univ Z)
    rwa [ht,hS0, add_zero] at h
  have hP : ∑ i ∈ univ \ U, D i = (n:ℤ) := by
    have h := sum_sdiff (f := D) (subset_univ U)
    rwa [ht,hu.zero hv he hf hne,add_zero] at h
  have hnc : R ∉ C := by
    intro hr'
    have h := (prop R hr').2.2.2.2.1
    have h' := NeZero.ne n
    omega
  have hcov (i : Fin n) : ∃ S ∈ K, i ∈ S := by
    by_cases h : i ∈ Z
    · obtain ⟨S,hS,hi⟩ := (hz i).mp h
      exact ⟨S,mem_insert_of_mem hS,hi⟩
    · exact ⟨R,mem_insert_self ..,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩
  have hrdis (S) (hS : S ∈ C) : Disjoint R S :=
    disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp hi).2 ((hz i).mpr ⟨S,hS,hi'⟩)
  have hdis (S) (hS : S ∈ K) (T) (hT : T ∈ K) (hs : S ≠ T) : Disjoint S T := by
    rcases mem_insert.mp hS with rfl|hs'
    · exact hrdis _ ((mem_insert.mp hT).resolve_left hs.symm)
    rcases mem_insert.mp hT with rfl|ht'
    · exact (hrdis _ hs').symm
    exact outside_disj U (hc hs') (hc ht') hs
  have hstab (S) (hS : S ∈ K) : Stable D S := by
    rcases mem_insert.mp hS with rfl|hS
    · exact stable_diff stable_univ zst
    · exact (prop S hS).2.1
  have hω : ∑ S ∈ K, ω S = 1 := by simp [K, ω]
  have hw (S) (hS : S ∈ K) : ∃ w : List (Fin 3),
      Realizes (fun i => restr D S i - ω S) (d S) w ∧
      (w.map turn).sum = ((n:ℤ)-1)*ω S ∧
      rots w + crossings (restr D S) (d S) = ∑ i, (restr D S i).natAbs := by
    apply hr n hn (restr D S) (d S) (ω S) (restr_valid hv (hstab S hS)) (restr_lt hd S)
    · rw [restr_sum]
      rcases mem_insert.mp hS with rfl|hS
      · simpa [ω] using hR
      · have hSR : S ≠ R := by rintro rfl; contradiction
        simpa [ω,hSR] using (prop S hS).2.2.2.2.1
    · rcases mem_insert.mp hS with rfl|hS
      · rw [show d R = p by simp [d]]
        exact reach_large hu hm hf (stable_diff stable_univ (hu.stable hv he)) hP hsub p hp
      · have hSR : S ≠ R := by rintro rfl; contradiction
        rw [show d S = r S by simp [d,hSR]]
        exact reach_small hv he (prop S hS).2.1 (prop S hS).2.2.2.2.2 _ (hci S hS)
  have hvd (S) (hS : S ∈ K) : ∃ j ≤ L, g j = d S := by
    rcases mem_insert.mp hS with rfl|hS
    · simpa [d] using hvp
    · have hSR : S ≠ R := by rintro rfl; contradiction
      simpa [d,hSR] using hvc S hS
  obtain ⟨w, hw1, hw2, hw3⟩ := assemble D K d ω s t L g hcov hdis hstab hω hw hs htg hstep hvd
  have heq : (∑ S ∈ C, crossings (restr D S) (d S)) = ∑ S ∈ C, hits D S (r S) := by
    apply sum_congr rfl
    intro S hS
    have hSR : S ≠ R := by rintro rfl; contradiction
    simp [restr_hits,d,hSR]
  have hl : hits D (univ \ U) p ≤ hits D R p := card_le_card (filter_subset_filter _ hsub)
  rw [show K = insert R C from rfl,sum_insert hnc,heq,restr_hits,show d R = p by simp [d]] at hw3
  exact ⟨w,hw1,hw2,by omega⟩

end Alaniya

namespace Alaniya
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]
private lemma flux_value {i : Fin n} {z : ℤ} (hz : 0 ≤ z) (hn : z < n)
    (hi : (z : Fin n) = i) : (i.val : ℤ) = z := by
  have he : (z.toNat : Fin n) = i := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz, hi]
  rw [← he, Fin.val_cast_of_lt (by omega : z.toNat < n)]
  omega

private lemma flux_before (z : ℤ) (hz : 0 < z) :
    (((z : Fin n) - 1).val : ℤ) < z := by
  by_cases hn : z - 1 < n
  · have h : (((z : Fin n) - 1).val : ℤ) = z - 1 :=
      flux_value (by omega) hn (by simp)
    omega
  · omega

theorem dest_cross (D : Fin n → ℤ) (i : Fin n) (h : D i ≠ 0) :
    cross D (dest D i) i ∨ cross D (dest D i - 1) i := by
  rcases lt_or_gt_of_ne h with hn | hp
  · left
    right
    rw [show i - (dest D i + 1) = ((-D i : ℤ) : Fin n) - 1 by
      rw [dest, Int.cast_neg]
      abel]
    exact flux_before _ (by omega)
  · right
    left
    rw [show dest D i - 1 - i = (D i : Fin n) - 1 by
      rw [dest]
      abel]
    exact flux_before _ hp

private lemma flux_coord (D : Fin n → ℤ) (a i : Fin n) (h : |D i| < (n : ℤ)) :
    D i = (((dest D i - (a+1)).val : ℤ) - (i - (a+1)).val) +
      (n : ℤ) * ((if ((a-i).val : ℤ) < D i then (1:ℤ) else 0) -
        (if ((i-(a+1)).val : ℤ) < - D i then 1 else 0)) := by
  have hr : ((a-i).val : ℤ) = (n:ℤ) - 1 - (i-(a+1)).val := by
    apply flux_value
    · omega
    · omega
    · simp only [Int.cast_sub, Int.cast_one, Int.cast_natCast, Fin.natCast_self,
        Fin.cast_val_eq_self]
      abel
  have hb := abs_lt.mp h
  let c : ℤ := (if ((a-i).val : ℤ) < D i then (1:ℤ) else 0) -
    (if ((i-(a+1)).val : ℤ) < - D i then 1 else 0)
  have he : ((dest D i - (a+1)).val : ℤ) =
      ((i - (a+1)).val : ℤ) + D i - (n:ℤ)*c := by
    apply flux_value
    · unfold c
      split_ifs <;> simp <;> omega
    · unfold c
      split_ifs <;> simp <;> omega
    · simp only [dest, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        Fin.natCast_self, Fin.cast_val_eq_self, zero_mul, sub_zero]
      abel
  rw [he]
  unfold c
  ring

theorem flux (D : Fin n → ℤ) (hV : Valid D) (hD : ∀ i, |D i| < (n : ℤ))
    (S : Finset (Fin n)) (hS : Stable D S) (a : Fin n) :
    ∃ f b : ℕ, hits D S a = f+b ∧ (∑ i ∈ S, D i) = (n:ℤ)*((f:ℤ)-b) := by
  classical
  refine ⟨(S.filter (fun i => ((a-i).val : ℤ) < D i)).card,
    (S.filter (fun i => ((i-(a+1)).val : ℤ) < -D i)).card, ?_, ?_⟩
  · have hc : hits D S a = ∑ i ∈ S, if cross D a i then (1:ℕ) else 0 := by
      simp [hits]
    rw [hc, ← Nat.cast_id ((S.filter _).card), natCast_card_filter,
        ← Nat.cast_id ((S.filter _).card), natCast_card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold cross
    split_ifs <;> omega
  · have ht : (∑ i ∈ S, ((dest D i - (a+1)).val : ℤ)) =
        ∑ i ∈ S, ((i - (a+1)).val : ℤ) :=
      sum_bijective (dest D) hV (fun i => (hS i).symm) (fun _ _ => rfl)
    rw [sum_congr rfl (fun i _ => flux_coord D a i (hD i)),
      sum_add_distrib, sum_sub_distrib, ht, sub_self, zero_add, ← mul_sum,
      sum_sub_distrib, sum_boole, sum_boole]

end Alaniya

namespace Alaniya
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]
def apos (D : Fin n → ℤ) (S : Finset (Fin n)) : ℕ := (S.filter fun i => 0 < D i).card
def aneg (D : Fin n → ℤ) (S : Finset (Fin n)) : ℕ := (S.filter fun i => D i < 0).card
def signMin (D : Fin n → ℤ) (S : Finset (Fin n)) : ℕ :=
  min (apos D S - 1) (aneg D S + 1)

lemma sign_pos_two (D : Fin n → ℤ) (hd : ∀ i, D i < (n:ℤ))
    (S : Finset (Fin n)) (hs : ∑ i ∈ S, D i = (n:ℤ)) : 2 ≤ apos D S := by
  have hn := NeZero.pos n
  have hu : (n:ℤ) ≤ (apos D S : ℤ) * (n - 1 : ℤ) := by
    calc
      (n:ℤ) = ∑ i ∈ S, D i := hs.symm
      _ ≤ ∑ i ∈ S.filter (fun i => 0 < D i), D i := by
        rw [sum_filter]
        exact sum_le_sum (fun i _ => by split <;> omega)
      _ ≤ ∑ _i ∈ S.filter (fun i => 0 < D i), ((n:ℤ) - 1) :=
        sum_le_sum (fun i _ => by have := hd i; omega)
      _ = _ := by simp [apos]; ring
  by_contra! hh
  have hh' : (apos D S : ℤ) ≤ 1 := by omega
  nlinarith

omit [NeZero n] in
private lemma sg_count (P : Finset (Fin n)) (B : Finset (Finset (Fin n)))
    (hpw : (B : Set (Finset (Fin n))).PairwiseDisjoint id)
    (p : Fin n → Prop) [DecidablePred p]
    (hc : ∀ C ∈ B, (∃ i ∈ C, p i) ∧ Disjoint P C) :
    (P.filter p).card + B.card ≤ (univ.filter p).card := by
  let f := fun C : Finset (Fin n) => C.filter p
  have hdis : Disjoint (P.filter p) (B.biUnion f) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨C, hC, hiC⟩ := mem_biUnion.mp hj
    exact disjoint_left.mp (hc C hC).2 (mem_filter.mp hi).1 (mem_filter.mp hiC).1
  have hpw' : (B : Set (Finset (Fin n))).PairwiseDisjoint f := by
    intro C hC C' hC' hne
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hpw hC hC' hne)
  have hc' : B.card ≤ (B.biUnion f).card := by
    rw [card_biUnion hpw']
    calc
      B.card = ∑ _i ∈ B, 1 := by simp
      _ ≤ ∑ C ∈ B, (f C).card := by
        apply sum_le_sum
        intro C hC
        exact card_pos.mpr (filter_nonempty_iff.mpr (hc C hC).1)
  have hu : P.filter p ∪ B.biUnion f ⊆ univ.filter p := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hi with h | h
    · exact (mem_filter.mp h).2
    · obtain ⟨C, _, hC⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hC).2
  have h := card_le_card hu
  rw [card_union_of_disjoint hdis] at h
  omega

lemma sign_counts (D : Fin n → ℤ) (hd : ∀ i, D i < (n:ℤ)) (P : Finset (Fin n))
    (hP : ∑ i ∈ P, D i = (n:ℤ)) (B : Finset (Finset (Fin n)))
    (hpw : (B : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hb : ∀ C ∈ B, C.Nonempty ∧ (∀ i ∈ C, D i ≠ 0) ∧ (∑ i ∈ C, D i) = 0 ∧ Disjoint P C) :
    1 ≤ signMin D P ∧ signMin D P + B.card ≤ signMin D univ ∧
    2 * signMin D univ ≤ apos D univ + aneg D univ := by
  have hp : apos D P + B.card ≤ apos D univ := by
    refine sg_count P B hpw (fun i => 0 < D i) ?_
    intro C hC
    obtain ⟨hne, hnz, hs, hdj⟩ := hb C hC
    refine ⟨?_, hdj⟩
    by_contra! h
    have hu : ∑ i ∈ C, D i < 0 :=
      sum_neg (fun i hi => lt_of_le_of_ne (h i hi) (hnz i hi)) hne
    exact hu.ne hs
  have hn : aneg D P + B.card ≤ aneg D univ := by
    refine sg_count P B hpw (fun i => D i < 0) ?_
    intro C hC
    obtain ⟨hne, hnz, hs, hdj⟩ := hb C hC
    refine ⟨?_, hdj⟩
    by_contra! h
    have hu : 0 < ∑ i ∈ C, D i :=
      sum_pos (fun i hi => lt_of_le_of_ne (h i hi) (hnz i hi).symm) hne
    exact hu.ne hs.symm
  have h2 := sign_pos_two D hd P hP
  unfold signMin
  omega

omit [NeZero n] in
lemma sign_upper_both (D : Fin n → ℤ) (ht : ∑ i, D i = (n:ℤ))
    (hm : ∀ S : Finset (Fin n), 2 * ∑ i ∈ S, (D i - 1) ≤
      (S.card : ℤ) * ((n:ℤ) - S.card))
    (S : Finset (Fin n)) (hs : ∑ i ∈ S, D i = (n:ℤ)) :
    ((∑ i ∈ S, (D i).natAbs : ℕ) : ℤ) ≤
      ((apos D S:ℤ) - 1) * ((n:ℤ) - apos D S + 1) + 1 ∧
    ((∑ i ∈ S, (D i).natAbs : ℕ) : ℤ) ≤
      ((aneg D S:ℤ) + 1) * ((n:ℤ) - aneg D S - 1) + 1 := by
  let U := S.filter fun i => 0 < D i
  let V := S.filter fun i => D i < 0
  have hp : (∑ i ∈ S, ((D i).natAbs:ℤ)) + (∑ i ∈ S, D i) = 2 * ∑ i ∈ U, D i := by
    unfold U
    rw [sum_filter, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> omega
  have hn : (∑ i ∈ S, ((D i).natAbs:ℤ)) - (∑ i ∈ S, D i) = -2 * ∑ i ∈ V, D i := by
    unfold V
    rw [sum_filter, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    split <;> omega
  rw [hs] at hp hn
  have hup := hm U
  have hun := hm Vᶜ
  have hv : V.card ≤ n := by simpa using card_le_univ V
  have hvc : (∑ i ∈ V, (D i - 1)) + (∑ i ∈ Vᶜ, (D i - 1)) = 0 := by
    rw [sum_add_sum_compl, sum_sub_distrib, ht]
    simp
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hup hvc
  rw [card_compl, Fintype.card_fin, Nat.cast_sub hv] at hun
  change _ ≤ ((U.card:ℤ) - 1) * ((n:ℤ) - U.card + 1) + 1 ∧
    _ ≤ ((V.card:ℤ) + 1) * ((n:ℤ) - V.card - 1) + 1
  simp only [Nat.cast_sum]
  constructor <;> linarith

lemma sign_upper (D : Fin n → ℤ) (hd : ∀ i, D i < (n:ℤ)) (ht : ∑ i, D i = (n:ℤ))
    (hm : ∀ S : Finset (Fin n), 2 * ∑ i ∈ S, (D i - 1) ≤
      (S.card : ℤ) * ((n:ℤ) - S.card))
    (S : Finset (Fin n)) (hs : ∑ i ∈ S, D i = (n:ℤ)) :
    (∑ i ∈ S, (D i).natAbs) ≤ signMin D S * (n - signMin D S) + 1 := by
  have ha := sign_pos_two D hd S hs
  have hn : apos D S ≤ n := by simpa [apos] using card_le_univ (S.filter fun i => 0 < D i)
  have hz : signMin D S ≤ n := (min_le_left _ _).trans (by omega)
  obtain ⟨hp, hm'⟩ := sign_upper_both D ht hm S hs
  rw [← Nat.cast_le (α := ℤ), Nat.cast_add, Nat.cast_mul, Nat.cast_sub hz, Nat.cast_one]
  unfold signMin
  rcases min_choice (apos D S - 1) (aneg D S + 1) with h | h
  · rw [h, Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  · rw [h, Nat.cast_add, Nat.cast_one]
    linarith

lemma sign_Q (D : Fin n → ℤ) (hd : ∀ i, D i < (n:ℤ)) (ht : ∑ i, D i = (n:ℤ))
    (hm : ∀ S : Finset (Fin n), 2 * ∑ i ∈ S, (D i - 1) ≤
      (S.card : ℤ) * ((n:ℤ) - S.card)) :
    (∑ i, (D i).natAbs) ≤ n^2/4 + 1 := by
  refine (sign_upper D hd ht hm univ ht).trans (Nat.add_le_add_right ?_ _)
  generalize signMin D univ = z
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  by_cases h : z ≤ n
  · have hh : z + (n-z) = n := by omega
    nlinarith [sq_nonneg ((z:ℤ) - (n-z:ℕ))]
  · rw [Nat.sub_eq_zero_of_le (by omega), mul_zero, zero_mul]
    exact Nat.zero_le _


/- The least possible sum of distinct integers bounded below is obtained on an interval. -/
private lemma del_sum_lower {α : Type} [DecidableEq α] (f : α → ℤ)
    (hf : Function.Injective f) (T : Finset α) (b : ℤ) (hb : ∀ i ∈ T, b ≤ f i) :
    (T.card : ℤ) * (2*b + T.card - 1) ≤ 2 * ∑ i ∈ T, f i := by
  induction T using Finset.strongInductionOn generalizing b with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨i, hi, hmin⟩ := T.exists_min_image f h
    have hu : ∀ j ∈ T.erase i, b+1 ≤ f j := by
      intro j hj
      obtain ⟨hne, hj'⟩ := mem_erase.mp hj
      have hh := hmin j hj'
      have hn : f j ≠ f i := fun e => hne (hf e)
      have := hb i hi
      omega
    have hh := ih (T.erase i) (erase_ssubset hi) (b+1) hu
    rw [← insert_erase hi, sum_insert (notMem_erase _ _), card_insert_of_notMem (notMem_erase _ _)]
    push_cast
    linarith [hb i hi]

lemma linear_sign_bound {α : Type} [DecidableEq α] (x y : α → ℤ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (T : Finset α) (b N : ℤ) (hb : ∀ i ∈ T, b ≤ x i) (hN : ∀ i ∈ T, y i < N) :
    (∑ i ∈ T, (y i - x i)) ≤ (T.card : ℤ) * (N - b - T.card) := by
  have hl := del_sum_lower x hx T b hb
  have hu := del_sum_lower (fun i => -y i) (fun _ _ h => hy (neg_injective h))
    T (1-N) (fun i hi => by have := hN i hi; omega)
  rw [sum_neg_distrib] at hu
  rw [sum_sub_distrib]
  linarith

omit [NeZero n] in
lemma linear_displacement (x y : Fin n → ℤ) (hx : Function.Injective x) (hy : Function.Injective y)
    (P : Finset (Fin n)) (b N : ℤ)
    (hX : ∀ i ∈ P, b ≤ x i ∧ x i < N) (hY : ∀ i ∈ P, b ≤ y i ∧ y i < N)
    (hs : ∑ i ∈ P, (y i - x i) = 0) :
    let k := min (apos (fun i => y i - x i) P) (aneg (fun i => y i - x i) P)
    (∑ i ∈ P, |y i - x i|) ≤ 2 * (k:ℤ) * (N - b - k) := by
  let U := P.filter (fun i => 0 < y i - x i)
  let V := P.filter (fun i => y i - x i < 0)
  have hp := linear_sign_bound x y hx hy U b N
    (fun i hi => (hX i (mem_filter.mp hi).1).1)
    (fun i hi => (hY i (mem_filter.mp hi).1).2)
  have hn := linear_sign_bound y x hy hx V b N
    (fun i hi => (hY i (mem_filter.mp hi).1).1)
    (fun i hi => (hX i (mem_filter.mp hi).1).2)
  have hpu : (∑ i ∈ P, |y i - x i|) + (∑ i ∈ P, (y i - x i)) =
      2 * ∑ i ∈ U, (y i - x i) := by
    unfold U
    rw [sum_filter, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← Int.natCast_natAbs]
    split <;> omega
  have hnv : (∑ i ∈ P, |y i - x i|) - (∑ i ∈ P, (y i - x i)) =
      2 * ∑ i ∈ V, (x i - y i) := by
    unfold V
    rw [sum_filter, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← Int.natCast_natAbs]
    split <;> omega
  change _ ≤ 2 * ((min U.card V.card : ℕ):ℤ) * (N - b - (min U.card V.card : ℕ))
  rcases min_choice U.card V.card with h | h
  · rw [h]
    linarith
  · rw [h]
    linarith

omit [NeZero n] in
lemma sign_singleton (D : Fin n → ℤ) (ht : ∑ i, D i = (n:ℤ))
    (hm : ∀ S : Finset (Fin n), 2 * ∑ i ∈ S, (D i - 1) ≤
      (S.card : ℤ) * ((n:ℤ) - S.card)) (i : Fin n) :
    3 - (n:ℤ) ≤ 2 * D i ∧ 2 * D i ≤ (n:ℤ) + 1 := by
  have hi := i.isLt
  have hp := hm {i}
  have hn := hm ({i} : Finset (Fin n))ᶜ
  have he : (∑ j ∈ ({i} : Finset (Fin n)), (D j - 1)) +
      (∑ j ∈ ({i} : Finset (Fin n))ᶜ, (D j - 1)) = 0 := by
    rw [sum_add_sum_compl, sum_sub_distrib, ht]
    simp
  rw [card_compl, Fintype.card_fin, card_singleton, Nat.cast_sub (by omega), Nat.cast_one] at hn
  rw [sum_singleton] at he
  rw [sum_singleton, card_singleton, Nat.cast_one] at hp
  constructor <;> linarith

private lemma del_coord (D : Fin n → ℤ) (a i : Fin n) (hd : |D i| < (n:ℤ)) :
    let l := ((dest D i - a).val:ℤ) - (i-a).val
    D i = l ∨ D i = l + n ∨ D i = l - n := by
  let x := ((i-a).val:ℤ)
  let z := if x + D i < 0 then x + D i + n
    else if (n:ℤ) ≤ x + D i then x + D i - n else x + D i
  have hx : 0 ≤ x ∧ x < n := by unfold x; omega
  have h := abs_lt.mp hd
  have hz : 0 ≤ z ∧ z < n := by unfold z; split_ifs <;> omega
  have hz' : (z : Fin n) = dest D i - a := by
    unfold z x dest
    split_ifs <;> simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Fin.natCast_self,
      Fin.cast_val_eq_self] <;> abel
  have hy : ((dest D i - a).val:ℤ) = z := by
    have hu : (z.toNat : Fin n) = dest D i - a := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz.1, hz']
    rw [← hu, Fin.val_cast_of_lt (by omega : z.toNat < n)]
    omega
  dsimp only
  rw [hy]
  unfold z x
  split_ifs <;> omega

private lemma del_step (d l N : ℤ) (hd : |d| < N) (hl : -N < l ∧ l < N)
    (hc : 3-N ≤ 2*d ∧ 2*d ≤ N+1) (he : d = l ∨ d = l+N ∨ d = l-N) :
    d-l = N * ((if 0 < d then (1:ℤ) else 0) - (if 0 < l then 1 else 0)) ∧
    (if l < 0 then (1:ℤ) else 0) - (if d < 0 then 1 else 0) =
      (if 0 < d then (1:ℤ) else 0) - (if 0 < l then 1 else 0) ∧
    |d| - |l| ≤ (if 0 < d then (1:ℤ) else 0) - (if 0 < l then 1 else 0) := by
  have hd' := abs_lt.mp hd
  rcases he with he | he | he
  · simp [he]
  · have hp : 0 < d := by omega
    have hn : l < 0 := by omega
    simp only [if_pos hp, if_pos hn, if_neg hp.not_gt, if_neg hn.not_gt, abs_of_pos hp,
      abs_of_neg hn, sub_zero, mul_one]
    exact ⟨by omega, trivial, by omega⟩
  · have hn : d < 0 := by omega
    have hp : 0 < l := by omega
    simp only [if_pos hp, if_pos hn, if_neg hp.not_gt, if_neg hn.not_gt, abs_of_neg hn,
      abs_of_pos hp, zero_sub, mul_neg, mul_one]
    exact ⟨by omega, trivial, by omega⟩

/- Cut immediately before a and retain positions b through n−1. -/
theorem delete_gap (D : Fin n → ℤ) (hV : Valid D) (hD : ∀ i, |D i| < (n:ℤ))
    (ht : ∑ i, D i = (n:ℤ))
    (hm : ∀ S : Finset (Fin n), 2 * ∑ i ∈ S, (D i - 1) ≤
      (S.card : ℤ) * ((n:ℤ) - S.card))
    (P : Finset (Fin n)) (hP : Stable D P) (hs : ∑ i ∈ P, D i = (n:ℤ))
    (a : Fin n) (b : ℕ) (hb : ∀ i ∈ P, b ≤ (i-a).val) :
    (∑ i ∈ P, (D i).natAbs) + 2 * signMin D P * (b + signMin D P) ≤
      2 * signMin D P * n + 1 := by
  let x : Fin n → ℤ := fun i => (i-a).val
  let y : Fin n → ℤ := fun i => x (dest D i)
  let L : Fin n → ℤ := fun i => y i - x i
  have hx : Function.Injective x := by
    intro i j h
    change ((i-a).val:ℤ) = (j-a).val at h
    exact sub_left_inj.mp (Fin.ext (Nat.cast_injective h))
  have hy : Function.Injective y := hx.comp hV.injective
  have hx' (i : Fin n) (hi : i ∈ P) : (b:ℤ) ≤ x i ∧ x i < n := by
    unfold x
    have := hb i hi
    omega
  have hy' (i : Fin n) (hi : i ∈ P) : (b:ℤ) ≤ y i ∧ y i < n :=
    hx' _ ((hP i).mpr hi)
  have hL : ∑ i ∈ P, L i = 0 := by
    have he : ∑ i ∈ P, y i = ∑ i ∈ P, x i :=
      sum_bijective (dest D) hV (fun i => (hP i).symm) (fun _ _ => rfl)
    unfold L
    rw [sum_sub_distrib, he, sub_self]
  have hr (i : Fin n) (hi : i ∈ P) :=
    del_step (D i) (L i) n (hD i)
      (by have := hx' i hi; have := hy' i hi; unfold L; omega)
      (sign_singleton D ht hm i) (del_coord D a i (hD i))
  have hp : (apos D P:ℤ) - apos L P = 1 := by
    have he := sum_congr (s₁ := P) rfl (fun i hi => (hr i hi).1)
    rw [sum_sub_distrib, hs, hL, sub_zero, ← mul_sum, sum_sub_distrib,
      sum_boole, sum_boole] at he
    apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne n : (n:ℤ) ≠ 0)
    rw [mul_one]
    exact he.symm
  have hn : (aneg L P:ℤ) - aneg D P = 1 := by
    have he := sum_congr (s₁ := P) rfl (fun i hi => (hr i hi).2.1)
    simp only [sum_sub_distrib, sum_boole] at he
    exact he.trans hp
  have hw : (∑ i ∈ P, |D i|) - (∑ i ∈ P, |L i|) ≤ 1 := by
    have he := sum_le_sum (s := P) (fun i hi => (hr i hi).2.2)
    simp only [sum_sub_distrib, sum_boole] at he
    exact he.trans_eq hp
  have hk : min (apos L P) (aneg L P) = signMin D P := by
    unfold signMin
    omega
  have hu : (∑ i ∈ P, |L i|) ≤ 2 * (signMin D P:ℤ) * ((n:ℤ) - b - signMin D P) := by
    rw [← hk]
    exact linear_displacement x y hx hy P b n hx' hy' hL
  rw [← Nat.cast_le (α := ℤ)]
  push_cast
  linarith

end Alaniya

namespace Alaniya
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]
def Gap (P : Finset (Fin n)) (p : Fin n) (b : ℕ) : Prop :=
  p ∈ P ∧ b < n ∧ p + (b:Fin n) + 1 ∈ P ∧ ∀ i ∈ P, b ≤ (i-(p+1)).val

def insideGap (p : Fin n) (b : ℕ) : Finset (Fin n) :=
  univ.filter fun i => (i-(p+1)).val < b

theorem mem_insideGap {i p : Fin n} {b : ℕ} (hb : b < n) :
    i ∈ insideGap p b ↔ 0 < (i-p).val ∧ (i-p).val ≤ b := by
  simp only [insideGap, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    have hc : (((i-(p+1)).val + 1 : ℕ) : Fin n) = i-p := by
      rw [Nat.cast_add, Fin.cast_val_eq_self, Nat.cast_one]
      abel
    have hd := congrArg Fin.val hc
    rw [Fin.val_cast_of_lt (by omega)] at hd
    omega
  · rintro ⟨hl, hu⟩
    have hc : (((i-p).val - 1 : ℕ) : Fin n) = i-(p+1) := by
      rw [Nat.cast_sub hl, Fin.cast_val_eq_self, Nat.cast_one]
      abel
    have hd := congrArg Fin.val hc
    rw [Fin.val_cast_of_lt (by omega)] at hd
    omega

theorem card_insideGap (p : Fin n) (b : ℕ) (hb : b < n) :
    (insideGap p b).card = b := by
  refine Eq.trans ?_ (card_range b)
  apply card_bij' (fun i _ => (i-(p+1)).val) (fun j _ => (j : Fin n) + (p+1))
  · intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  · intro j hj
    have hj' := mem_range.mp hj
    simp [insideGap, Fin.val_cast_of_lt (hj'.trans hb), hj']
  · intro i _
    simp
  · intro j hj
    simp [Fin.val_cast_of_lt ((mem_range.mp hj).trans hb)]

private lemma gap_exists_at (P : Finset (Fin n)) (p : P) :
    ∃ b : ℕ, Gap P p.val b := by
  obtain ⟨i, hi, hmin⟩ := exists_min_image P (fun i => (i-(p.val+1)).val) ⟨p.val,p.property⟩
  refine ⟨(i-(p.val+1)).val, p.property, Fin.isLt _, ?_, hmin⟩
  rw [Fin.cast_val_eq_self, show p.val + (i-(p.val+1)) + 1 = i by abel]
  exact hi

private lemma gap_index (P : Finset (Fin n)) (hP : P.Nonempty)
    (b : P → ℕ) (hb : ∀ p : P, Gap P p.val (b p)) (i : Fin n) (hi : i ∉ P) :
    ∃ p : P, i ∈ insideGap p.val (b p) := by
  obtain ⟨x, hx, hmin⟩ := exists_min_image P (fun x => (i-x).val) hP
  let p : P := ⟨x,hx⟩
  obtain ⟨_, hb', hnext, _⟩ := hb p
  refine ⟨p, (mem_insideGap hb').mpr ⟨?_, ?_⟩⟩
  · have hne : i - p.val ≠ 0 := sub_ne_zero.mpr (fun he => hi (he ▸ p.property))
    exact Nat.pos_of_ne_zero (fun he => hne (Fin.ext he))
  · by_contra! h
    have hc : (((i-p.val).val - (b p + 1) : ℕ) : Fin n) = i - (p.val + (b p : Fin n) + 1) := by
      rw [Nat.cast_sub h, Fin.cast_val_eq_self, Nat.cast_succ]
      abel
    have hd := congrArg Fin.val hc
    rw [Fin.val_cast_of_lt (by omega)] at hd
    have he : (i-p.val).val ≤ (i - (p.val + (b p : Fin n) + 1)).val := hmin _ hnext
    omega

private lemma gap_nearest {P : Finset (Fin n)} {p q i : Fin n} {b : ℕ}
    (hg : Gap P p b) (hi : i ∈ insideGap p b) (hq : q ∈ P) (hne : q ≠ p) :
    (i-p).val < (i-q).val := by
  have hd := (mem_insideGap hg.2.1).mp hi
  by_contra! h
  have hl : (i-q).val < (i-p).val := lt_of_le_of_ne h fun he =>
    hne (sub_right_inj.mp (Fin.ext he))
  have hc : (((i-p).val - ((i-q).val+1) : ℕ) : Fin n) = q-(p+1) := by
    rw [Nat.cast_sub hl, Fin.cast_val_eq_self, Nat.cast_succ, Fin.cast_val_eq_self]
    abel
  have he := congrArg Fin.val hc
  rw [Fin.val_cast_of_lt (by omega)] at he
  have hb := hg.2.2.2 q hq
  omega

private lemma gap_sum (P : Finset (Fin n)) (hP : P.Nonempty)
    (b : P → ℕ) (hb : ∀ p : P, Gap P p.val (b p)) (f : Fin n → ℕ) :
    (∑ i, f i) = (∑ i ∈ P, f i) + ∑ p : P, ∑ i ∈ insideGap p.val (b p), f i := by
  have hp : (∑ i ∈ P, f i) = ∑ i, if i ∈ P then f i else 0 := by
    rw [← sum_filter]
    simp
  have hi (p : P) : (∑ i ∈ insideGap p.val (b p), f i) =
      ∑ i, if i ∈ insideGap p.val (b p) then f i else 0 := by
    rw [← sum_filter]
    simp
  simp only [hp, hi]
  rw [sum_comm (s := (univ : Finset P)), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ P
  · rw [if_pos h, sum_eq_zero, add_zero]
    intro p _
    apply if_neg
    intro he
    exact (not_lt.mpr ((hb p).2.2.2 i h)) (mem_filter.mp he).2
  obtain ⟨p, hip⟩ := gap_index P hP b hb i h
  rw [if_neg h, zero_add, sum_eq_single_of_mem p (mem_univ p), if_pos hip]
  intro q _ hqp
  apply if_neg
  intro hiq
  have hne : q.val ≠ p.val := fun he => hqp (Subtype.ext he)
  exact (gap_nearest (hb p) hip q.property hne).not_ge
    (gap_nearest (hb q) hiq p.property hne.symm).le

theorem gap_partition (P : Finset (Fin n)) (hP : P.Nonempty) :
    ∃ b : P → ℕ, (∀ p : P, Gap P p.val (b p)) ∧ (∑ p : P, b p) + P.card = n ∧
      ∀ f : Fin n → ℕ, (∑ i, f i) = (∑ i ∈ P, f i) + ∑ p : P, ∑ i ∈ insideGap p.val (b p), f i := by
  choose b hb using gap_exists_at P
  refine ⟨b, hb, ?_, gap_sum P hP b hb⟩
  have hcard (p : P) := card_insideGap p.val (b p) (hb p).2.1
  have he := gap_sum P hP b hb (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin, hcard] at he
  omega

private lemma same_gap_forward (P : Finset (Fin n)) (hP : P.Nonempty)
    (b : P → ℕ) (hb : ∀ p : P, Gap P p.val (b p)) (s : Fin n) (L : ℕ)
    (h : ¬∃ j ≤ L, Incident P (s + (j : Fin n))) :
    ∃ p : P, (s-p.val).val ≤ b p ∧ (s + (L : Fin n) - p.val).val ≤ b p := by
  have hs : s ∉ P := fun hs => h ⟨0, Nat.zero_le L, Or.inl (by simpa using hs)⟩
  obtain ⟨p, hp⟩ := gap_index P hP b hb s hs
  have hd := ((mem_insideGap (hb p).2.1).mp hp).2
  have hl : (s-p.val).val + L ≤ b p := by
    by_contra! hlt
    refine h ⟨b p - (s-p.val).val, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub hd, Fin.cast_val_eq_self,
      show s + ((b p : Fin n) - (s - p.val)) = p.val + (b p : Fin n) by abel]
    exact (hb p).2.2.1
  refine ⟨p, hd, ?_⟩
  have he : (((s-p.val).val + L : ℕ) : Fin n) = s + (L : Fin n) - p.val := by
    rw [Nat.cast_add, Fin.cast_val_eq_self]
    abel
  rw [← he, Fin.val_cast_of_lt (hl.trans_lt (hb p).2.1)]
  exact hl

theorem same_gap (P : Finset (Fin n)) (hP : P.Nonempty)
    (b : P → ℕ) (hb : ∀ p : P, Gap P p.val (b p)) (s t : Fin n)
    (h : ¬((∃ j ≤ (t+1-s).val, Incident P (s + (j : Fin n))) ∧
      (∃ j ≤ n - (t+1-s).val, Incident P (s - (j : Fin n))))) :
    ∃ p : P, (s-p.val).val ≤ b p ∧ (t+1-p.val).val ≤ b p := by
  by_cases hp : ∃ j ≤ (t+1-s).val, Incident P (s + (j : Fin n))
  · let L := n - (t+1-s).val
    have hl : t+1+(L : Fin n) = s := by
      unfold L
      rw [Nat.cast_sub (t+1-s).isLt.le, Fin.natCast_self, Fin.cast_val_eq_self]
      abel
    have h' : ¬∃ j ≤ L, Incident P (t+1 + (j : Fin n)) := by
      rintro ⟨j, hj, hjP⟩
      refine h ⟨hp, L-j, Nat.sub_le L j, ?_⟩
      rw [Nat.cast_sub hj, ← hl]
      convert hjP using 1
      abel
    obtain ⟨p, h₁, h₂⟩ := same_gap_forward P hP b hb (t+1) L h'
    rw [hl] at h₂
    exact ⟨p, h₂, h₁⟩
  · obtain ⟨p, h₁, h₂⟩ := same_gap_forward P hP b hb s _ hp
    exact ⟨p, h₁, by simpa using h₂⟩

end Alaniya

namespace Alaniya
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]
private lemma arc_cover (s x : Fin n) (d : ℕ) :
    (∃ j ≤ d, s + (j : Fin n) = x) ∨ (∃ j ≤ n - d, s - (j : Fin n) = x) := by
  by_cases h : (x-s).val ≤ d
  · exact Or.inl ⟨(x-s).val, h, by simp⟩
  · right
    refine ⟨n - (x-s).val, by omega, ?_⟩
    rw [Nat.cast_sub (x-s).isLt.le, Fin.natCast_self, Fin.cast_val_eq_self]
    abel

private lemma arc_main_choice (D : Fin n → ℤ) (P : Finset (Fin n)) (s : Fin n) (d : ℕ)
    (hplus : ∃ j ≤ d, Incident P (s + (j : Fin n)))
    (hminus : ∃ j ≤ n - d, Incident P (s - (j : Fin n)))
    (hpos : ∀ a, Incident P a → 1 ≤ hits D P a)
    (hhigh : ∃ a, Incident P a ∧ 3 ≤ hits D P a) :
    ∃ a b : Fin n, Incident P a ∧ Incident P b ∧
      (∃ j ≤ d, s + (j : Fin n) = a) ∧ (∃ j ≤ n - d, s - (j : Fin n) = b) ∧
      4 ≤ hits D P a + hits D P b := by
  obtain ⟨x, hx, hx3⟩ := hhigh
  rcases arc_cover s x d with h | h
  · obtain ⟨j, hj, hjP⟩ := hminus
    exact ⟨x, _, hx, hjP, h, ⟨j, hj, rfl⟩, Nat.add_le_add hx3 (hpos _ hjP)⟩
  · obtain ⟨j, hj, hjP⟩ := hplus
    exact ⟨_, x, hjP, hx, ⟨j, hj, rfl⟩, h, Nat.add_le_add (hpos _ hjP) hx3⟩

private lemma arc_hits_lower (D : Fin n → ℤ) (C : Finset (Finset (Fin n)))
    (r : Finset (Fin n) → Fin n) (h : ∀ S ∈ C, 2 ≤ hits D S (r S)) :
    C.card * 2 ≤ ∑ S ∈ C, hits D S (r S) := by
  simpa using sum_le_sum h

/-- Alaniya, Lemma 20. Both arcs include their endpoints, even when the endpoints agree. -/
theorem complementary_arcs (D : Fin n → ℤ) (P : Finset (Fin n))
    (B : Finset (Finset (Fin n))) (s t : Fin n) (hr : RouteBound D P B)
    (hplus : ∃ j ≤ (t+1-s).val, Incident P (s + (j : Fin n)))
    (hminus : ∃ j ≤ n - (t+1-s).val, Incident P (s - (j : Fin n)))
    (hpos : ∀ a, Incident P a → 1 ≤ hits D P a)
    (hhigh : ∃ a, Incident P a ∧ 3 ≤ hits D P a)
    (hB : ∀ S ∈ B, ∃ a, Incident S a ∧ 2 ≤ hits D S a) :
    ∃ w : List (Fin 3), Realizes (fun i => D i - 1) s w ∧ s + ((w.map turn).sum : Fin n) = t ∧
      rots w + B.card + 2 ≤ (∑ i, (D i).natAbs) + n / 2 := by
  classical
  let d := (t+1-s).val
  have hd : d ≤ n := (t+1-s).isLt.le
  obtain ⟨a, b, ha, hb, hva, hvb, hmain⟩ := arc_main_choice D P s d hplus hminus hpos hhigh
  choose! r hinc hhit using hB
  let C := B.filter fun S => ∃ j ≤ d, s + (j : Fin n) = r S
  have hC : C ⊆ B := filter_subset _ _
  have hR : B \ C ⊆ B := sdiff_subset
  have hvc (S) (hS : S ∈ C) : ∃ j ≤ d, s + (j : Fin n) = r S :=
    (mem_filter.mp hS).2
  have hvr (S) (hS : S ∈ B \ C) : ∃ j ≤ n - d, s - (j : Fin n) = r S := by
    obtain ⟨hSB, hSC⟩ := mem_sdiff.mp hS
    exact (arc_cover s (r S) d).resolve_left fun h => hSC (mem_filter.mpr ⟨hSB, h⟩)
  have he : s + (d : Fin n) = t + 1 := by simp [d]
  have he' : s - ((n-d : ℕ) : Fin n) = t + 1 := by
    rw [Nat.cast_sub hd, Fin.natCast_self, zero_sub, sub_neg_eq_add, he]
  obtain ⟨u, hu, hut, hur⟩ :=
    hr s t a C r d (fun j => s + (j : Fin n)) hC ha (fun S hS => hinc S (hC hS))
      (by simp) he (fun j _ => Or.inl (by simp [add_assoc])) hva hvc
  obtain ⟨v, hv, hvt, hvr'⟩ :=
    hr s t b (B \ C) r (n-d) (fun j => s - (j : Fin n)) hR hb (fun S hS => hinc S (hR hS))
      (by simp) he' (fun j _ => Or.inr (by simp [sub_sub])) hvb hvr
  have hcount := card_sdiff_add_card_eq_card hC
  have h₁ := arc_hits_lower D C r (fun S hS => hhit S (hC hS))
  have h₂ := arc_hits_lower D (B \ C) r (fun S hS => hhit S (hR hS))
  rcases le_total (rots u) (rots v) with h | h
  · exact ⟨u, hu, hut, by omega⟩
  · exact ⟨v, hv, hvt, by omega⟩

end Alaniya

namespace Alaniya
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]
private lemma gap_dist_sq (x y κ : ℕ) (h : y ≤ x) (h' : x ≤ y + κ) :
    x^2 + y^2 ≤ 2*x*y + κ^2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  nlinarith only [Nat.pow_le_pow_left (by omega : d ≤ κ) 2]

private lemma gap_max_bound (n κ ΔP B T : ℕ) (hB : 2*B ≤ n)
    (hp : ΔP + κ^2 ≤ κ*n + 1) (hp' : ΔP + 2*κ*(B + κ) ≤ 2*κ*n + 1)
    (hR : 2*κ + B ≤ n)
    (ht : ∀ R, n = 2*κ + B + R → T ≤ (B+R)*B ∧ T ≤ B^2 + R^2) :
    2*T + 4*ΔP ≤ n^2 + κ^2 + 4 := by
  obtain ⟨R, hn⟩ := Nat.exists_eq_add_of_le hR
  obtain ⟨ht₁, ht₂⟩ := ht R hn
  subst n
  rcases le_total B R with h | h
  · have hb := Nat.mul_le_mul_right (B+R) (by omega : 2*B ≤ B+R)
    nlinarith only [hp, ht₁, hb, Nat.zero_le (κ^2)]
  rcases le_total B (R+κ) with h' | h'
  · nlinarith only [hp, ht₂, gap_dist_sq B R κ h h']
  · have hm := gap_dist_sq (2*κ+B+R) (2*B) κ hB (by omega)
    nlinarith only [hp', ht₂, hm]

private lemma gap_sq_sum {ι : Type*} (s : Finset ι) (b : ι → ℕ) (m : ℕ)
    (h : ∀ i ∈ s, b i ≤ m) : (∑ i ∈ s, (b i)^2) ≤ (∑ i ∈ s, b i)*m := by
  rw [sum_mul]
  exact sum_le_sum fun i hi => by
    rw [sq]
    exact Nat.mul_le_mul_left _ (h i hi)

theorem gap_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (n κ Δ ΔP K : ℕ) (b : ι → ℕ)
    (hk : 2 ≤ κ) (hs : 2*κ + ∑ i, b i ≤ n) (hb : ∀ i, 2*b i ≤ n)
    (hp : ΔP + κ^2 ≤ κ*n+1) (hp' : ∀ i, ΔP + 2*κ*(b i + κ) ≤ 2*κ*n+1)
    (hd : Δ ≤ n^2/4+1) (hK : K^2 + 2*Δ ≤ (∑ i, (b i)^2) + 2*ΔP) :
    K + Δ ≤ n^2/4 + κ := by
  classical
  obtain ⟨j, hj, hjmax⟩ := exists_max_image univ b univ_nonempty
  have he : b j + ∑ i ∈ univ.erase j, b i = ∑ i, b i := add_sum_erase _ b hj
  have ht : 2*(∑ i, (b i)^2) + 4*ΔP ≤ n^2 + κ^2 + 4 := by
    apply gap_max_bound n κ ΔP (b j) _ (hb j) hp (hp' j) (by omega)
    intro R hn
    have hr : (∑ i ∈ univ.erase j, b i) ≤ R := by omega
    constructor
    · exact (gap_sq_sum univ b (b j) hjmax).trans (Nat.mul_le_mul_right _ (by omega))
    · rw [← add_sum_erase univ (fun i => (b i)^2) hj]
      apply Nat.add_le_add_left
      rw [sq R]
      refine (gap_sq_sum (univ.erase j) b R ?_).trans (Nat.mul_le_mul_right _ hr)
      exact fun i hi => (single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hi).trans hr
  by_contra h
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hd
  have hl : κ+E ≤ K := by omega
  have hl' : κ^2 + 2*E ≤ K^2 := by
    nlinarith only [Nat.pow_le_pow_left hl 2, Nat.mul_le_mul_right E hk,
      Nat.zero_le E, Nat.zero_le (E^2)]
  have hk' : 4 ≤ κ^2 := Nat.pow_le_pow_left hk 2
  omega

theorem inversion_bound (n κ inv Δ a b q z : ℕ)
    (hi : inv+a+b ≤ Δ+q) (hab : 2*z ≤ a+b) (hq : κ+q ≤ z)
    (hd : Δ+z^2 ≤ z*n+1) : inv+κ+n/2 ≤ n^2/4 + 1 := by
  have hn : n^2 ≤ 4*(n^2/4)+1 := by
    rcases (by omega : n = 2*(n/2) ∨ n = 2*(n/2)+1) with h | h
    · have h' : n^2 = 4*((n/2)^2) := by
        calc
          _ = (2*(n/2))^2 := congrArg (· ^ 2) h
          _ = _ := by ring
      omega
    · have h' : n^2 = 4*((n/2)^2+n/2)+1 := by
        calc
          _ = (2*(n/2)+1)^2 := congrArg (· ^ 2) h
          _ = _ := by ring
      omega
  have hs : 4*(z*n) + 2*n ≤ n^2 + 4*z^2 + 4*z + 1 := by
    zify
    nlinarith only [sq_nonneg ((n : ℤ)-2*z-1)]
  omega

end Alaniya

namespace Alaniya
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]
def VisitBound (D : Fin n → ℤ) (P : Finset (Fin n)) : Prop :=
  ∀ (s t p a : Fin n) (L : ℕ) (g : ℕ → Fin n), Incident P p → g 0 = s → g L = t+1 →
    (∀ j < L, g (j+1) = g j + 1 ∨ g (j+1) = g j - 1) →
    (∃ j ≤ L, g j = p) → (∃ j ≤ L, g j = a) →
    ∃ w : List (Fin 3), Realizes (fun i => D i - 1) s w ∧ s + ((w.map turn).sum : Fin n) = t ∧
      rots w + 1 + hits D (univ \ P) a ≤ (∑ i, (D i).natAbs) + L

private lemma visit_pred_val (x : Fin n) (hx : x ≠ 0) : (x-1).val + 1 = x.val := by
  have hp : 0 < x.val := Nat.pos_of_ne_zero (fun he => hx (Fin.ext he))
  have hc : ((x.val-1 : ℕ) : Fin n) = x-1 := by
    rw [Nat.cast_sub hp, Fin.cast_val_eq_self, Nat.cast_one]
  rw [← hc, Fin.val_cast_of_lt (by omega)]
  omega

theorem hits_adjacent (D : Fin n → ℤ) (S : Finset (Fin n)) (hs : Stable D S)
    (a : Fin n) (ha : a+1 ∉ S) : hits D S a = hits D S (a+1) := by
  classical
  unfold hits
  congr 1
  apply filter_congr
  intro i hi
  have hne : a+1 ≠ i := fun h => ha (h ▸ hi)
  have hdest : dest D i ≠ a+1 := fun h => ha (h ▸ (hs i).mpr hi)
  have h₁ := visit_pred_val (a+1-i) (sub_ne_zero.mpr hne)
  have h₂ := visit_pred_val (i-(a+1)) (sub_ne_zero.mpr hne.symm)
  rw [show a+1-i-1 = a-i by abel] at h₁
  rw [sub_sub] at h₂
  have hd : ((a+1-i).val : ℤ) ≠ D i := by
    intro he
    apply hdest
    rw [dest, ← he, Int.cast_natCast, Fin.cast_val_eq_self]
    abel
  have he : ((i-(a+1)).val : ℤ) ≠ -D i := by
    intro h
    apply hdest
    rw [dest, show D i = -((i-(a+1)).val : ℤ) by omega, Int.cast_neg,
      Int.cast_natCast, Fin.cast_val_eq_self]
    abel
  unfold cross
  omega

private lemma visit_hits_step (D : Fin n → ℤ) (S : Finset (Fin n)) (hs : Stable D S)
    (a b : Fin n) (h : b = a + 1 ∨ b = a - 1) (ha : ¬ Incident S a) :
    hits D S a = hits D S b := by
  rcases h with rfl | rfl
  · exact hits_adjacent D S hs a fun h => ha (Or.inr h)
  · have he := hits_adjacent D S hs (a-1) (by simpa using show a ∉ S from fun h => ha (Or.inl h))
    simpa using he.symm

private lemma visit_incident (D : Fin n → ℤ) (S : Finset (Fin n)) (hs : Stable D S)
    (p a : Fin n) (L : ℕ) (g : ℕ → Fin n)
    (hstep : ∀ j < L, g (j+1) = g j + 1 ∨ g (j+1) = g j - 1)
    (hp : ∃ j ≤ L, g j = p) (ha : ∃ j ≤ L, g j = a)
    (hz : hits D S p = 0) (hh : 0 < hits D S a) :
    ∃ r : Fin n, Incident S r ∧ (∃ j ≤ L, g j = r) ∧ hits D S r = hits D S a := by
  by_contra hn
  have hmiss (j : ℕ) (hj : j ≤ L) (he : hits D S (g j) = hits D S a) :
      ¬ Incident S (g j) := fun h => hn ⟨g j, h, ⟨j, hj, rfl⟩, he⟩
  have he (j : ℕ) (hj : j ≤ L) :
      hits D S (g j) = hits D S a ↔ hits D S (g 0) = hits D S a := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := hstep j hj
      rw [← ih (Nat.le_of_succ_le hj)]
      constructor
      · intro hx
        have h' : g j = g (j+1) + 1 ∨ g j = g (j+1) - 1 := by
          rcases h with h | h <;> simp [h]
        exact (visit_hits_step D S hs _ _ h' (hmiss _ hj hx)).symm.trans hx
      · intro hx
        exact (visit_hits_step D S hs _ _ h (hmiss _ (Nat.le_of_succ_le hj) hx)).symm.trans hx
  obtain ⟨j, hj, hjp⟩ := hp
  obtain ⟨k, hk, hka⟩ := ha
  have he' := (he j hj).mpr ((he k hk).mp (by rw [hka]))
  rw [hjp, hz] at he'
  exact hh.ne he'

theorem visit_bound (D : Fin n → ℤ) (P : Finset (Fin n)) (B : Finset (Finset (Fin n)))
    (hr : RouteBound D P B) (hpos : ∀ e, 1 ≤ hits D P e)
    (_hD : ∀ i, |D i| < (n:ℤ)) (hseal : Sealed D (univ \ P))
    (hcover : ∀ i ∈ univ \ P, D i ≠ 0 → ∃ S ∈ B, i ∈ S)
    (hB : ∀ S ∈ B, S ⊆ univ \ P ∧ Stable D S) : VisitBound D P := by
  classical
  intro s t p a L g hP hs ht hstep hp ha
  let C := B.filter fun S => 0 < hits D S a
  have hc : C ⊆ B := filter_subset _ _
  have hz (S) (hS : S ∈ C) : hits D S p = 0 := by
    unfold hits
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi h
    obtain ⟨hl, hr⟩ := hseal i ((hB S (hc hS)).1 hi) p h
    exact hP.elim (mem_sdiff.mp hl).2 (mem_sdiff.mp hr).2
  have hv (S) (hS : S ∈ C) := visit_incident D S (hB S (hc hS)).2 p a L g
    hstep hp ha (hz S hS) (mem_filter.mp hS).2
  choose! r hinc hvis hval using hv
  obtain ⟨w, hw, hwt, hwr⟩ := hr s t p C r L g hc hP hinc hs ht hstep hp hvis
  have hsub : ((univ \ P).filter (cross D a)) ⊆ C.biUnion (fun S => S.filter (cross D a)) := by
    intro i hi
    obtain ⟨hi, hcross⟩ := mem_filter.mp hi
    have hne : D i ≠ 0 := by
      unfold cross at hcross
      omega
    obtain ⟨S, hSB, hiS⟩ := hcover i hi hne
    have hx : i ∈ S.filter (cross D a) := mem_filter.mpr ⟨hiS,hcross⟩
    exact mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨hSB, card_pos.mpr ⟨i,hx⟩⟩, hx⟩
  have hle : hits D (univ \ P) a ≤ ∑ S ∈ C, hits D S (r S) := by
    calc
      _ ≤ (C.biUnion fun S => S.filter (cross D a)).card := card_le_card hsub
      _ ≤ ∑ S ∈ C, hits D S a := card_biUnion_le
      _ = _ := sum_congr rfl fun S hS => (hval S hS).symm
  exact ⟨w, hw, hwt, (Nat.add_le_add (Nat.add_le_add_left (hpos p) _) hle).trans hwr⟩

end Alaniya

namespace Alaniya
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]
section IntervalBounds

def deltaLin {b : ℕ} (π : Equiv.Perm (Fin b)) : ℕ :=
  ∑ i : Fin b, ((π i).val - (i.val : ℤ)).natAbs

def cutCross {b : ℕ} (π : Equiv.Perm (Fin b)) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin b => i.val < j ∧ j ≤ (π i).val)).card

lemma cutCross_zero {b : ℕ} (π : Equiv.Perm (Fin b)) : cutCross π 0 = 0 := by
  unfold cutCross
  simp

lemma cutCross_self {b : ℕ} (π : Equiv.Perm (Fin b)) : cutCross π b = 0 := by
  unfold cutCross
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have := (π i).isLt
  omega

lemma cutCross_le_left {b : ℕ} (π : Equiv.Perm (Fin b)) (j : ℕ) : cutCross π j ≤ j := by
  unfold cutCross
  have hsub : Finset.univ.filter (fun i : Fin b => i.val < j ∧ j ≤ (π i).val) ⊆
      Finset.univ.filter (fun i : Fin b => i.val < j) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  calc (Finset.univ.filter (fun i : Fin b => i.val < j ∧ j ≤ (π i).val)).card
      ≤ (Finset.univ.filter (fun i : Fin b => i.val < j)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range j).card := by
        refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hi ⊢
          exact hi
        · intro i _ k _ h; exact Fin.ext h
    _ = j := Finset.card_range j

lemma cutCross_le_right {b : ℕ} (π : Equiv.Perm (Fin b)) {j : ℕ} (_hj : j ≤ b) :
    cutCross π j ≤ b - j := by
  unfold cutCross
  calc (Finset.univ.filter (fun i : Fin b => i.val < j ∧ j ≤ (π i).val)).card
      ≤ (Finset.Ico j b).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin b => (π i).val) ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ico] at hi ⊢
          exact ⟨hi.2, (π i).isLt⟩
        · intro i _ k _ h
          exact π.injective (Fin.ext h)
    _ = b - j := Nat.card_Ico j b

lemma cutCross_step_le {b : ℕ} (π : Equiv.Perm (Fin b)) (j : ℕ) :
    cutCross π (j + 1) ≤ cutCross π j + 1 := by
  unfold cutCross
  by_cases hjb : j < b
  · let jF : Fin b := ⟨j, hjb⟩
    have hsub : Finset.univ.filter (fun i : Fin b => i.val < j + 1 ∧ j + 1 ≤ (π i).val) ⊆
        insert jF (Finset.univ.filter (fun i : Fin b => i.val < j ∧ j ≤ (π i).val)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi ⊢
      by_cases hij : i.val = j
      · exact Or.inl (Fin.ext hij)
      · exact Or.inr ⟨by omega, by omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · have hsub : Finset.univ.filter (fun i : Fin b => i.val < j + 1 ∧ j + 1 ≤ (π i).val) ⊆
        Finset.univ.filter (fun i : Fin b => i.val < j ∧ j ≤ (π i).val) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := (π i).isLt
      omega
    exact (Finset.card_le_card hsub).trans (Nat.le_succ _)

lemma cutCross_le_step {b : ℕ} (π : Equiv.Perm (Fin b)) (j : ℕ) :
    cutCross π j ≤ cutCross π (j + 1) + 1 := by
  unfold cutCross
  by_cases hjb : j < b
  · let jF : Fin b := π.symm ⟨j, hjb⟩
    have hsub : Finset.univ.filter (fun i : Fin b => i.val < j ∧ j ≤ (π i).val) ⊆
        insert jF (Finset.univ.filter (fun i : Fin b => i.val < j + 1 ∧ j + 1 ≤ (π i).val)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi ⊢
      by_cases hpi : (π i).val = j
      · left
        apply π.injective
        rw [π.apply_symm_apply]
        exact Fin.ext hpi
      · exact Or.inr ⟨by omega, by omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · have hsub : Finset.univ.filter (fun i : Fin b => i.val < j ∧ j ≤ (π i).val) ⊆
        Finset.univ.filter (fun i : Fin b => i.val < j + 1 ∧ j + 1 ≤ (π i).val) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := (π i).isLt
      omega
    exact (Finset.card_le_card hsub).trans (Nat.le_succ _)

private lemma cutCross_lipschitz {b : ℕ} (π : Equiv.Perm (Fin b)) {u v : ℕ} (huv : u ≤ v) :
    cutCross π v ≤ cutCross π u + (v - u) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := cutCross_step_le π (u + d)
    rw [← Nat.add_assoc]
    omega

lemma two_mul_sum_cutCross {b : ℕ} (π : Equiv.Perm (Fin b)) :
    2 * (∑ j ∈ Finset.range b, cutCross π j) = deltaLin π := by
  have hsum_cut : (∑ j ∈ Finset.range b, cutCross π j) =
      ∑ i : Fin b, ((π i).val - i.val) := by
    unfold cutCross
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hcard : (∑ j ∈ Finset.range b, if i.val < j ∧ j ≤ (π i).val then 1 else 0) =
        ((Finset.range b).filter (fun j => i.val < j ∧ j ≤ (π i).val)).card := by
      rw [Finset.card_filter]
    rw [hcard]
    have hset : (Finset.range b).filter (fun j => i.val < j ∧ j ≤ (π i).val) =
        Finset.Ioc i.val (π i).val := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      have hpi := (π i).isLt
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
    rw [hset, Nat.card_Ioc]
  have hbal : (∑ i : Fin b, (((π i).val : ℤ) - (i.val : ℤ))) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp π (fun x : Fin b => (x.val : ℤ)), sub_self]
  have hpos_neg :
      ((∑ i : Fin b, ((π i).val - i.val) : ℕ) : ℤ) * 2 = (deltaLin π : ℤ) := by
    unfold deltaLin
    push_cast
    rw [Finset.sum_mul]
    have hpt (i : Fin b) :
        (((π i).val - i.val : ℕ) : ℤ) * 2 =
          |((π i).val : ℤ) - (i.val : ℤ)| + (((π i).val : ℤ) - (i.val : ℤ)) := by
      by_cases hle : i.val ≤ (π i).val
      · have h1 : (((π i).val - i.val : ℕ) : ℤ) = ((π i).val : ℤ) - (i.val : ℤ) := by omega
        rw [h1, abs_of_nonneg (by omega)]; ring
      · have h1 : (π i).val - i.val = 0 := by omega
        rw [h1, abs_of_neg (by omega)]; push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, hbal, add_zero]
  rw [hsum_cut]
  omega

private lemma cutCross_rev {b : ℕ} (π : Equiv.Perm (Fin b)) {j : ℕ} (hj : j ≤ b) :
    cutCross (Fin.revPerm * π * Fin.revPerm) j = cutCross π (b - j) := by
  have hbal : (Finset.univ.filter (fun u : Fin b => b - j ≤ u.val ∧ (π u).val < b - j)).card =
      cutCross π (b - j) := by
    unfold cutCross
    let A := Finset.univ.filter (fun u : Fin b => u.val < b - j)
    let B := Finset.univ.filter (fun u : Fin b => (π u).val < b - j)
    have hcardAB : A.card = B.card := by
      refine Finset.card_bij (fun u _ => π.symm u) ?_ ?_ ?_
      · intro u hu
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        simpa using hu
      · intro u1 _ u2 _ h; exact π.symm.injective h
      · intro v hv
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨π v, hv, π.symm_apply_apply v⟩
    have hA := (Finset.card_filter_add_card_filter_not (s := A) (fun u : Fin b => (π u).val < b - j)).symm
    have hB := (Finset.card_filter_add_card_filter_not (s := B) (fun u : Fin b => u.val < b - j)).symm
    have hinter : A.filter (fun u => (π u).val < b - j) = B.filter (fun u => u.val < b - j) := by
      ext u; simp [A, B, and_comm]
    have h1 : B.filter (fun u => ¬ u.val < b - j) =
        Finset.univ.filter (fun u : Fin b => b - j ≤ u.val ∧ (π u).val < b - j) := by
      ext u; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have h2 : A.filter (fun u => ¬ (π u).val < b - j) =
        Finset.univ.filter (fun u : Fin b => u.val < b - j ∧ b - j ≤ (π u).val) := by
      ext u; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [h1] at hB
    rw [h2, hinter] at hA
    omega
  rw [← hbal]
  unfold cutCross
  refine Finset.card_bij (fun i _ => Fin.rev i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have h1 := Fin.val_rev i
    have h2 : ((Fin.revPerm * π * Fin.revPerm : Equiv.Perm (Fin b)) i).val =
        b - ((π (Fin.rev i)).val + 1) := by
      change (Fin.rev (π (Fin.rev i))).val = _
      exact Fin.val_rev _
    have hi_lt := i.isLt
    have hpi_lt := (π (Fin.rev i)).isLt
    omega
  · intro i1 _ i2 _ h; exact Fin.rev_injective h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨Fin.rev u, ?_, Fin.rev_rev u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := Fin.val_rev u
    have h2 : ((Fin.revPerm * π * Fin.revPerm : Equiv.Perm (Fin b)) (Fin.rev u)).val =
        b - ((π u).val + 1) := by
      change (Fin.rev (π (Fin.rev (Fin.rev u)))).val = _
      rw [Fin.rev_rev]
      exact Fin.val_rev _
    have hu_lt := u.isLt
    have hpu_lt := (π u).isLt
    omega

private lemma deltaLin_rev {b : ℕ} (π : Equiv.Perm (Fin b)) :
    deltaLin (Fin.revPerm * π * Fin.revPerm) = deltaLin π := by
  unfold deltaLin
  rw [← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro i _
  have h1 : (Fin.revPerm i).val = b - (i.val + 1) := Fin.val_rev i
  have h2 : ((Fin.revPerm * π * Fin.revPerm : Equiv.Perm (Fin b)) (Fin.revPerm i)).val =
      b - ((π i).val + 1) := by
    change (Fin.rev (π (Fin.rev (Fin.rev i)))).val = _
    rw [Fin.rev_rev]
    exact Fin.val_rev _
  have hi_lt := i.isLt
  have hpi_lt := (π i).isLt
  rw [h1, h2]
  have heq : ((b - ((π i).val + 1) : ℕ) : ℤ) - ((b - (i.val + 1) : ℕ) : ℤ) =
      -(((π i).val : ℤ) - (i.val : ℤ)) := by omega
  rw [heq, Int.natAbs_neg]

private lemma sum_min_triangle (b K : ℕ) (hK : K ≤ b) :
    2 * (∑ j ∈ Finset.range b, min (min (2 * j) (2 * (b - j))) (b - K)) + K ^ 2 ≤ b ^ 2 := by
  let r := (b - K) / 2
  let t := b - K - 2 * r
  have ht : t = 0 ∨ t = 1 := by dsimp only [t, r]; omega
  have h2r : 2 * r + t = b - K := by dsimp only [t, r]; omega
  by_cases hr0 : 2 * r = b
  · have hK0 : K = 0 := by omega
    subst hK0
    have hle : ∑ j ∈ Finset.range b, min (min (2 * j) (2 * (b - j))) (b - 0) ≤
        (∑ j ∈ Finset.range r, 2 * j) + (∑ j ∈ Finset.Ico r b, 2 * (b - j)) := by
      have hsplit : Finset.range b = Finset.range r ∪ Finset.Ico r b := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range r) (Finset.Ico r b) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      apply add_le_add
      · apply Finset.sum_le_sum; intro j _; exact (min_le_left _ _).trans (min_le_left _ _)
      · apply Finset.sum_le_sum; intro j _; exact (min_le_left _ _).trans (min_le_right _ _)
    have hs1 : ∑ j ∈ Finset.range r, 2 * j = r * (r - 1) := by
      rw [← Finset.mul_sum]
      have := Finset.sum_range_id_mul_two r
      omega
    have hs2 : ∑ j ∈ Finset.Ico r b, 2 * (b - j) = r * (r + 1) := by
      have hbij : ∑ j ∈ Finset.Ico r b, 2 * (b - j) = ∑ k ∈ Finset.range r, 2 * (k + 1) := by
        refine Finset.sum_bij (fun j _ => b - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨b - 1 - k, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      rw [hbij]
      have h2 : ∑ k ∈ Finset.range r, 2 * (k + 1) = (∑ k ∈ Finset.range r, k) * 2 + 2 * r := by
        simp_rw [mul_add, mul_one]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, smul_eq_mul]
        ring
      have h3 := Finset.sum_range_id_mul_two r
      rw [h2, h3]
      rcases r with _ | r'
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    have hsum_eq : r * (r - 1) + r * (r + 1) = 2 * r * r := by
      rcases r with _ | r'
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    have hb_sq : b ^ 2 = 2 * (2 * r * r) := by rw [← hr0]; ring
    omega
  · have hlt : 2 * r < b := by omega
    have hsplit : Finset.range b =
        (Finset.range (r + 1) ∪ Finset.Ico (r + 1) (b - r)) ∪ Finset.Ico (b - r) b := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd1 : Disjoint (Finset.range (r + 1)) (Finset.Ico (r + 1) (b - r)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hd2 : Disjoint (Finset.range (r + 1) ∪ Finset.Ico (r + 1) (b - r)) (Finset.Ico (b - r) b) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hle : ∑ j ∈ Finset.range b, min (min (2 * j) (2 * (b - j))) (b - K) ≤
        (∑ j ∈ Finset.range (r + 1), 2 * j) +
        (∑ _j ∈ Finset.Ico (r + 1) (b - r), (b - K)) +
        (∑ j ∈ Finset.Ico (b - r) b, 2 * (b - j)) := by
      rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1]
      apply add_le_add
      · apply add_le_add
        · apply Finset.sum_le_sum; intro j _; exact (min_le_left _ _).trans (min_le_left _ _)
        · apply Finset.sum_le_sum; intro j _; exact min_le_right _ _
      · apply Finset.sum_le_sum; intro j _; exact (min_le_left _ _).trans (min_le_right _ _)
    have hs1 : ∑ j ∈ Finset.range (r + 1), 2 * j = r * (r + 1) := by
      rw [← Finset.mul_sum]
      have := Finset.sum_range_id_mul_two (r + 1)
      have h0 : (r + 1 - 1) = r := by omega
      rw [h0] at this
      nlinarith only [this]
    have hs2 : ∑ _j ∈ Finset.Ico (r + 1) (b - r), (b - K) = (b - 2 * r - 1) * (b - K) := by
      rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      congr 1; omega
    have hs3 : ∑ j ∈ Finset.Ico (b - r) b, 2 * (b - j) = r * (r + 1) := by
      have hbij : ∑ j ∈ Finset.Ico (b - r) b, 2 * (b - j) = ∑ k ∈ Finset.range r, 2 * (k + 1) := by
        refine Finset.sum_bij (fun j _ => b - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨b - 1 - k, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      rw [hbij]
      have h2 : ∑ k ∈ Finset.range r, 2 * (k + 1) = (∑ k ∈ Finset.range r, k) * 2 + 2 * r := by
        simp_rw [mul_add, mul_one]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, smul_eq_mul]
        ring
      have h3 := Finset.sum_range_id_mul_two r
      rw [h2, h3]
      rcases r with _ | r'
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    have hsum_le : ∑ j ∈ Finset.range b, min (min (2 * j) (2 * (b - j))) (b - K) ≤
        2 * (r * (r + 1)) + (b - 2 * r - 1) * (b - K) := by
      omega
    have halg : 2 * (2 * (r * (r + 1)) + (b - 2 * r - 1) * (b - K)) + K ^ 2 ≤ b ^ 2 := by
      have hsub1 : ((b - 2 * r - 1 : ℕ) : ℤ) = (b : ℤ) - 2 * (r : ℤ) - 1 := by omega
      zify [hK]
      rw [hsub1]
      have h2rz : (2 : ℤ) * r + t = b - K := by
        have : (2 * r + t : ℕ) = b - K := h2r
        zify [hK] at this; linarith
      have ht_bd : (0 : ℤ) ≤ t * (2 - t) := by
        rcases ht with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; norm_num
      nlinarith only [h2rz, ht_bd]
    omega

private lemma lemma18_aux {b : ℕ} (π : Equiv.Perm (Fin b)) (x y α β K : ℕ)
    (hxy : x ≤ y) (hyb : y ≤ b) (hsumxy : x + y ≤ b)
    (hα : ∀ j ≤ y, cutCross π j ≤ α)
    (hβ : ∀ j, x ≤ j → j ≤ b → cutCross π j ≤ β)
    (hK1 : 2 * α + K ≤ x + y)
    (hK2 : 2 * β + K ≤ 2 * b - x - y) :
    2 * deltaLin π + K ^ 2 ≤ b ^ 2 := by
  have hKb : K ≤ b := by omega
  have hαβ : α + β + K ≤ b := by omega
  have hpair (j : ℕ) (hj : j < b) :
      cutCross π j + cutCross π (b - j) ≤ min (min (2 * j) (2 * (b - j))) (b - K) := by
    have hl1 := cutCross_le_left π j
    have hr1 := cutCross_le_right π (le_of_lt hj)
    have hl2 := cutCross_le_left π (b - j)
    have hr2 : cutCross π (b - j) ≤ j := by
      have := cutCross_le_right π (j := b - j) (by omega)
      omega
    have hmid : cutCross π j + cutCross π (b - j) ≤ b - K := by
      have hcase (u : ℕ) (hu : u ≤ b - u) (hub : u ≤ b) :
          cutCross π u + cutCross π (b - u) ≤ b - K := by
        by_cases huy : u ≤ y
        · have h1 := hα u huy
          have h2 := hβ (b - u) (by omega) (by omega)
          omega
        · have h1 := cutCross_lipschitz π (u := y) (v := u) (by omega)
          have h2 := cutCross_lipschitz π (u := y) (v := b - u) (by omega)
          have h3 := hα y le_rfl
          omega
      by_cases hjmid : j ≤ b - j
      · exact hcase j hjmid (le_of_lt hj)
      · have := hcase (b - j) (by omega) (by omega)
        rw [show b - (b - j) = j by omega] at this
        omega
    exact le_min (le_min (by omega) (by omega)) hmid
  have hsum_pair : ∑ j ∈ Finset.range b, (cutCross π j + cutCross π (b - j)) = deltaLin π := by
    rw [Finset.sum_add_distrib, ← two_mul_sum_cutCross π]
    have hrev_sum : ∑ j ∈ Finset.range b, cutCross π (b - j) = ∑ j ∈ Finset.range b, cutCross π j := by
      by_cases hb0 : b = 0
      · subst hb0; simp
      · have hsplit1 : Finset.range b = insert 0 (Finset.Ico 1 b) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit1, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Nat.sub_zero, cutCross_self, cutCross_zero, zero_add, zero_add]
        refine Finset.sum_bij (fun j _ => b - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk
          exact ⟨b - k, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro j _; rfl
    rw [hrev_sum]; omega
  have hsum_le : deltaLin π ≤
      ∑ j ∈ Finset.range b, min (min (2 * j) (2 * (b - j))) (b - K) := by
    rw [← hsum_pair]
    exact Finset.sum_le_sum (fun j hj => hpair j (Finset.mem_range.mp hj))
  have htri := sum_min_triangle b K hKb
  omega

theorem lemma18 {b : ℕ} (π : Equiv.Perm (Fin b)) (x y α β K : ℕ)
    (hxy : x ≤ y) (hyb : y ≤ b)
    (hα : ∀ j ≤ y, cutCross π j ≤ α)
    (hβ : ∀ j, x ≤ j → j ≤ b → cutCross π j ≤ β)
    (hK1 : 2 * α + K ≤ x + y)
    (hK2 : 2 * β + K ≤ 2 * b - x - y) :
    2 * deltaLin π + K ^ 2 ≤ b ^ 2 := by
  by_cases hsum : x + y ≤ b
  · exact lemma18_aux π x y α β K hxy hyb hsum hα hβ hK1 hK2
  · let π' := Fin.revPerm * π * Fin.revPerm
    have hα' : ∀ j ≤ b - x, cutCross π' j ≤ β := by
      intro j hj
      rw [cutCross_rev π (by omega)]
      exact hβ (b - j) (by omega) (by omega)
    have hβ' : ∀ j, b - y ≤ j → j ≤ b → cutCross π' j ≤ α := by
      intro j hj1 hj2
      rw [cutCross_rev π hj2]
      exact hα (b - j) (by omega)
    have hres := lemma18_aux π' (b - y) (b - x) β α K (by omega) (by omega) (by omega)
      hα' hβ' (by omega) (by omega)
    rwa [deltaLin_rev π] at hres

theorem lemma18_zero {b : ℕ} (π : Equiv.Perm (Fin b)) :
    2 * deltaLin π ≤ b ^ 2 := by
  have hpair (j : ℕ) (hj : j < b) :
      cutCross π j + cutCross π (b - j) ≤ min (min (2 * j) (2 * (b - j))) (b - 0) := by
    have hl1 := cutCross_le_left π j
    have hr1 := cutCross_le_right π (le_of_lt hj)
    have hl2 := cutCross_le_left π (b - j)
    have hr2 : cutCross π (b - j) ≤ j := by
      have := cutCross_le_right π (j := b - j) (by omega)
      omega
    exact le_min (le_min (by omega) (by omega)) (by omega)
  have hsum_pair : ∑ j ∈ Finset.range b, (cutCross π j + cutCross π (b - j)) = deltaLin π := by
    rw [Finset.sum_add_distrib, ← two_mul_sum_cutCross π]
    have hrev_sum : ∑ j ∈ Finset.range b, cutCross π (b - j) = ∑ j ∈ Finset.range b, cutCross π j := by
      by_cases hb0 : b = 0
      · subst hb0; simp
      · have hsplit1 : Finset.range b = insert 0 (Finset.Ico 1 b) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit1, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Nat.sub_zero, cutCross_self, cutCross_zero, zero_add, zero_add]
        refine Finset.sum_bij (fun j _ => b - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk
          exact ⟨b - k, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro j _; rfl
    rw [hrev_sum]; omega
  have hsum_le : deltaLin π ≤
      ∑ j ∈ Finset.range b, min (min (2 * j) (2 * (b - j))) (b - 0) := by
    rw [← hsum_pair]
    exact Finset.sum_le_sum (fun j hj => hpair j (Finset.mem_range.mp hj))
  have htri := sum_min_triangle b 0 (Nat.zero_le b)
  omega
end IntervalBounds

end Alaniya

namespace Alaniya
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]
section GapLinearize
variable {D : Fin n → ℤ} {P : Finset (Fin n)} {p : Fin n} {b : ℕ}

private def linEm (p : Fin n) (i : Fin b) : Fin n := p + 1 + (i.val : Fin n)

private lemma linEm_val (p : Fin n) (hb : b < n) (i : Fin b) :
    (linEm p i - (p + 1)).val = i.val := by
  rw [linEm, add_sub_cancel_left, Fin.val_cast_of_lt (by omega : i.val < n)]

private lemma linEm_inj (p : Fin n) (hb : b < n) :
    Function.Injective (linEm (b := b) p) := by
  intro i k h
  apply Fin.ext
  rw [← linEm_val p hb i, ← linEm_val p hb k, h]

private lemma linEm_ext (hg : Gap P p b) (i : Fin b) : linEm p i ∈ univ \ P := by
  refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
  have hh := hg.2.2.2 _ h
  rw [linEm_val p hg.2.1 i] at hh
  omega

private lemma linEm_right (p : Fin n) (hb : b < n) (i : Fin b) (j : ℕ)
    (hi : i.val < j) (hj : j ≤ b) :
    (p + (j:Fin n) - linEm p i).val = j - i.val - 1 := by
  have h : p + (j:Fin n) - linEm p i = ((j-i.val-1 : ℕ) : Fin n) := by
    rw [linEm, Nat.cast_sub (by omega : 1 ≤ j-i.val),
      Nat.cast_sub (by omega : i.val ≤ j), Nat.cast_one]
    abel
  rw [h, Fin.val_cast_of_lt (by omega : j-i.val-1 < n)]

private lemma linEm_left (p : Fin n) (hb : b < n) (i : Fin b) (j : ℕ)
    (hi : j ≤ i.val) :
    (linEm p i - (p + (j:Fin n) + 1)).val = i.val - j := by
  have h : linEm p i - (p + (j:Fin n) + 1) = ((i.val-j : ℕ) : Fin n) := by
    rw [linEm, Nat.cast_sub hi]
    abel
  rw [h, Fin.val_cast_of_lt (by omega : i.val-j < n)]

private lemma linEm_perm (hg : Gap P p b) (hs : Sealed D (univ \ P)) (hv : Valid D) :
    ∃ π : Equiv.Perm (Fin b), ∀ i, ((π i).val : ℤ) - i.val = D (linEm p i) := by
  have h : ∀ i : Fin b, ∃ y : Fin b, (y.val : ℤ) - i.val = D (linEm p i) := by
    intro i
    have hu := linEm_ext hg i
    have hl : ¬ ((linEm p i - (p+1)).val : ℤ) < - D (linEm p i) :=
      fun h => (mem_sdiff.mp (hs _ hu p (.inr h)).1).2 hg.1
    have hr : ¬ ((p + (b:Fin n) - linEm p i).val : ℤ) < D (linEm p i) :=
      fun h => (mem_sdiff.mp (hs _ hu _ (.inl h)).2).2 hg.2.2.1
    rw [linEm_val p hg.2.1 i] at hl
    rw [linEm_right p hg.2.1 i b i.isLt le_rfl] at hr
    refine ⟨⟨((i.val : ℤ) + D (linEm p i)).toNat, by omega⟩, ?_⟩
    dsimp
    omega
  choose f hf using h
  have he (i : Fin b) : dest D (linEm p i) = linEm p (f i) := by
    rw [dest, ← hf i, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, linEm, linEm]
    abel
  have hi : Function.Injective f := by
    intro i k h
    apply linEm_inj p hg.2.1
    apply hv.1
    rw [he, he, h]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), hf⟩

private lemma linEm_cut (π : Equiv.Perm (Fin b)) (j : ℕ) :
    2 * cutCross π j = (univ.filter fun i : Fin b =>
      (i.val < j ∧ j ≤ (π i).val) ∨ ((π i).val < j ∧ j ≤ i.val)).card := by
  let f : Fin b → ℕ := fun i => if i.val < j then 1 else 0
  have he (i : Fin b) :
      2 * (if i.val < j ∧ j ≤ (π i).val then 1 else 0) + f (π i) =
      (if (i.val < j ∧ j ≤ (π i).val) ∨ ((π i).val < j ∧ j ≤ i.val)
        then 1 else 0) + f i := by
    unfold f
    split_ifs <;> omega
  have h := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, Equiv.sum_comp π f] at h
  simpa only [cutCross, card_filter] using Nat.add_right_cancel h

theorem gap_linearize (hg : Gap P p b) (hs : Sealed D (univ \ P)) (hv : Valid D) :
    ∃ π : Equiv.Perm (Fin b), deltaLin π = ∑ i ∈ insideGap p b, (D i).natAbs ∧
      ∀ j ≤ b, 2 * cutCross π j ≤ hits D (univ \ P) (p + (j:Fin n)) := by
  classical
  obtain ⟨π, hπ⟩ := linEm_perm hg hs hv
  refine ⟨π, ?_, ?_⟩
  · unfold deltaLin
    refine sum_bij (fun i _ => linEm p i) ?_ (fun _ _ _ _ h => linEm_inj p hg.2.1 h) ?_ ?_
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _, by rw [linEm_val p hg.2.1 i]; exact i.isLt⟩
    · intro i hi
      refine ⟨⟨(i - (p+1)).val, (mem_filter.mp hi).2⟩, mem_univ _, ?_⟩
      simp [linEm]
    · intro i _
      rw [hπ]
  · intro j hj
    rw [linEm_cut, hits]
    refine card_le_card_of_injOn (linEm p) ?_ (linEm_inj p hg.2.1).injOn
    intro i hi
    refine mem_filter.mpr ⟨linEm_ext hg i, ?_⟩
    have hd := hπ i
    rcases (mem_filter.mp hi).2 with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · left
      rw [linEm_right p hg.2.1 i j h1 hj]
      omega
    · right
      rw [linEm_left p hg.2.1 i j h2]
      omega

end GapLinearize

end Alaniya

namespace Alaniya
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]
section LeaveGap
variable {D : Fin n → ℤ} {P : Finset (Fin n)} {p s t : Fin n} {b : ℕ}

private lemma leave_walk (hw : VisitBound D P) (f : ℕ → Fin n)
    (h0 : Incident P (f 0))
    (hf : ∀ j, f (j+1) = f j + 1 ∨ f (j+1) = f j - 1)
    (x y j : ℕ) (hx : f x = s) (hy : f y = t+1) (hj : j ≤ max x y) :
    ∃ w : List (Fin 3), Realizes (fun i => D i - 1) s w ∧ s + ((w.map turn).sum : Fin n) = t ∧
      rots w + 1 + hits D (univ \ P) (f j) ≤ (∑ i, (D i).natAbs) + (x+y) := by
  let d (i : ℕ) := x-i + (i-x)
  refine hw s t (f 0) (f j) (x+y) (fun i => f (d i)) h0 ?_ ?_ ?_ ?_ ?_
  · simpa [d] using hx
  · rw [show d (x+y) = y by unfold d; omega, hy]
  · intro i _
    rcases (by unfold d; omega : d (i+1) = d i + 1 ∨ d i = d (i+1) + 1) with h | h
    · rw [h]
      exact hf _
    · rw [h]
      rcases hf (d (i+1)) with hh | hh
      · right
        rw [hh, add_sub_cancel_right]
      · left
        rw [hh, sub_add_cancel]
  · exact ⟨x, by omega, by simp [d]⟩
  · by_cases h : j ≤ x
    · exact ⟨x-j, by omega, congrArg f (by unfold d; omega)⟩
    · exact ⟨x+j, by omega, congrArg f (by unfold d; omega)⟩

theorem leave_gap (hg : Gap P p b) (hs : Sealed D (univ \ P)) (hv : Valid D)
    (hw : VisitBound D P) (hx : (s-p).val ≤ b) (hy : (t+1-p).val ≤ b) :
    ∃ (w : List (Fin 3)) (K : ℕ), Realizes (fun i => D i - 1) s w ∧
      s + ((w.map turn).sum : Fin n) = t ∧ rots w + 1 ≤ (∑ i, (D i).natAbs) + K ∧
      K^2 + 2 * ∑ i ∈ insideGap p b, (D i).natAbs ≤ b^2 := by
  obtain ⟨π, hδ, hcut⟩ := gap_linearize hg hs hv
  let x := (s-p).val
  let y := (t+1-p).val
  change x ≤ b at hx
  change y ≤ b at hy
  have hx' : p + (x:Fin n) = s := by simp [x]
  have hy' : p + (y:Fin n) = t + 1 := by simp [y]
  obtain ⟨j,hj,hα⟩ := exists_max_image (Icc 0 (max x y)) (cutCross π)
    ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
  obtain ⟨k,hk,hβ⟩ := exists_max_image (Icc (min x y) b) (cutCross π)
    ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  replace hj := mem_Icc.mp hj
  replace hk := mem_Icc.mp hk
  obtain ⟨u,hu,hu',hur⟩ := leave_walk hw (fun i => p + (i:Fin n))
    (Or.inl (by simpa using hg.1))
    (fun i => Or.inl (by simp [add_assoc])) x y j hx' hy' hj.2
  have hrev (a : ℕ) (ha : a ≤ b) :
      p + (b:Fin n) - ((b-a : ℕ) : Fin n) = p + (a:Fin n) := by
    rw [Nat.cast_sub ha]
    abel
  obtain ⟨v,hv1,hv2,hvr⟩ := leave_walk hw (fun i => p + (b:Fin n) - (i:Fin n))
    (Or.inr (by simpa using hg.2.2.1))
    (fun i => Or.inr (by simp [sub_sub])) (b-x) (b-y) (b-k)
    ((hrev x hx).trans hx') ((hrev y hy).trans hy') (by omega)
  rw [hrev k hk.2] at hvr
  obtain ⟨w,hw1,hw2,hwu,hwv⟩ :
      ∃ w : List (Fin 3), Realizes (fun i => D i - 1) s w ∧
        s + ((w.map turn).sum : Fin n) = t ∧ rots w ≤ rots u ∧ rots w ≤ rots v := by
    rcases le_total (rots u) (rots v) with h | h
    · exact ⟨u,hu,hu',le_rfl,h⟩
    · exact ⟨v,hv1,hv2,h,le_rfl⟩
  let K := rots w + 1 - ∑ i, (D i).natAbs
  refine ⟨w,K,hw1,hw2,by unfold K; omega, ?_⟩
  rw [← hδ, Nat.add_comm]
  by_cases hz : K = 0
  · simpa [hz] using lemma18_zero π
  have hjc := hcut j (by omega)
  have hkc := hcut k hk.2
  refine lemma18 π (min x y) (max x y) (cutCross π j) (cutCross π k) K
    (by omega) (by omega) (fun i hi => hα i (mem_Icc.mpr ⟨Nat.zero_le _, hi⟩))
    (fun i hi hi' => hβ i (mem_Icc.mpr ⟨hi,hi'⟩)) ?_ ?_
  · unfold K at hz ⊢
    omega
  · unfold K at hz ⊢
    omega

end LeaveGap

end Alaniya

namespace Alaniya
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]
private lemma high_pos (D : Fin n → ℤ) (hV : Valid D) (hD : ∀ i, |D i| < (n:ℤ))
    (P : Finset (Fin n)) (hP : Stable D P) (hs : ∑ i ∈ P, D i = (n:ℤ)) (a : Fin n) :
    ∃ i ∈ P, ((a-i).val:ℤ) < D i ∧ ((dest D i - (a+1)).val:ℤ) < D i := by
  let x : Fin n → ℤ := fun i => (i - (a+1)).val
  have he : (∑ i ∈ P, x (dest D i)) = ∑ i ∈ P, x i :=
    sum_bijective (dest D) hV (fun i => (hP i).symm) (fun _ _ => rfl)
  obtain ⟨i, hi, hlt⟩ : ∃ i ∈ P, x (dest D i) < x i + D i := by
    by_contra! h
    have hu := sum_le_sum h
    rw [sum_add_distrib, hs, he] at hu
    have := NeZero.pos n
    omega
  have hv (z : ℤ) (hz : 0 ≤ z) (hu : z < n) : (((z:Fin n).val):ℤ) = z := by
    rw [Fin.val_intCast, Int.emod_eq_of_lt hz hu, Int.toNat_of_nonneg hz]
  have hw : (n:ℤ) ≤ x i + D i - x (dest D i) := by
    by_contra! hu
    have h := hv (x i + D i - x (dest D i)) (by omega) hu
    have hz : ((x i + D i - x (dest D i) : ℤ):Fin n) = 0 := by
      simp only [x, dest, Int.cast_add, Int.cast_sub, Int.cast_natCast, Fin.cast_val_eq_self]
      abel
    rw [hz, Fin.val_zero] at h
    omega
  have hxi : x i < n := by unfold x; omega
  have hy : x (dest D i) < D i := by omega
  have hy0 : 0 ≤ x (dest D i) := by unfold x; omega
  have hi' := (abs_lt.mp (hD i)).2
  have hza : ((D i - x (dest D i) - 1 : ℤ):Fin n) = a-i := by
    simp only [x, dest, Int.cast_sub, Int.cast_one, Int.cast_natCast, Fin.cast_val_eq_self]
    abel
  have ha := hv (D i - x (dest D i) - 1) (by omega) (by omega)
  rw [hza] at ha
  exact ⟨i, hi, by omega, hy⟩

omit [NeZero n] in
lemma sign_card (D : Fin n → ℤ) (P : Finset (Fin n)) : 2 * signMin D P ≤ P.card := by
  let U := P.filter (fun i => 0 < D i)
  let V := P.filter (fun i => D i < 0)
  have hd : Disjoint U V := by
    rw [disjoint_left]
    exact fun _ hp hn => (mem_filter.mp hp).2.not_gt (mem_filter.mp hn).2
  have hu : U ∪ V ⊆ P := union_subset (filter_subset _ _) (filter_subset _ _)
  have hc := card_le_card hu
  rw [card_union_of_disjoint hd] at hc
  change 2 * min (U.card - 1) (V.card + 1) ≤ P.card
  omega

theorem high_zero (D : Fin n → ℤ) (hV : Valid D) (hD : ∀ i, |D i| < (n:ℤ))
    (S : Finset (Fin n)) (hS : Stable D S) (hs : ∑ i ∈ S, D i = 0)
    (hne : S.Nonempty) (hnz : ∀ i ∈ S, D i ≠ 0) :
    ∃ a, Incident S a ∧ 2 ≤ hits D S a := by
  classical
  obtain ⟨i, hi⟩ := hne
  obtain ⟨a, ha, hc⟩ : ∃ a, Incident S a ∧ cross D a i := by
    rcases lt_or_gt_of_ne (hnz i hi) with h | h
    · exact ⟨i-1, Or.inr (by simpa using hi), Or.inr (by simpa using neg_pos.mpr h)⟩
    · exact ⟨i, Or.inl hi, Or.inl (by simpa using h)⟩
  have hp : 0 < hits D S a := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hc⟩⟩
  obtain ⟨f, b, he, ht⟩ := flux D hV hD S hS a
  rw [hs] at ht
  have hfb := (mul_eq_zero.mp ht.symm).resolve_left (by exact_mod_cast NeZero.ne n)
  exact ⟨a, ha, by omega⟩

theorem high_cross (D : Fin n → ℤ) (hV : Valid D) (hD : ∀ i, |D i| < (n:ℤ))
    (ht : ∑ i, D i = (n:ℤ))
    (hm : ∀ S : Finset (Fin n), 2 * ∑ i ∈ S, (D i - 1) ≤
      (S.card : ℤ) * ((n:ℤ) - S.card))
    (P : Finset (Fin n)) (hP : Stable D P) (hs : ∑ i ∈ P, D i = (n:ℤ))
    (hk : 2 ≤ signMin D P) :
    (∀ a, 1 ≤ hits D P a) ∧ (∃ a, Incident P a ∧ 3 ≤ hits D P a) ∧
    2 * signMin D P ≤ P.card ∧ ∀ (p : Fin n) (b : ℕ), Gap P p b → 2*b ≤ n := by
  classical
  have hh (a : Fin n) : ∃ t : ℕ, hits D P a = 2*t+1 := by
    obtain ⟨f, t, he, hu⟩ := flux D hV hD P hP a
    rw [hs] at hu
    have hft : (f:ℤ) - t = 1 := by
      apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne n : (n:ℤ) ≠ 0)
      rw [mul_one]
      exact hu.symm
    exact ⟨t, by omega⟩
  refine ⟨?_, ?_, sign_card D P, ?_⟩
  · intro a
    obtain ⟨t, he⟩ := hh a
    omega
  · have hn : 0 < aneg D P := by unfold signMin at hk; omega
    obtain ⟨i, hi⟩ := card_pos.mp hn
    obtain ⟨hi, hneg⟩ := mem_filter.mp hi
    let a := i - 1
    obtain ⟨j, hj, hjp, _⟩ := high_pos D hV hD P hP hs a
    have hij : i ≠ j := by intro he; subst j; omega
    have hc : cross D a i := Or.inr (by simpa [a] using neg_pos.mpr hneg)
    have hu : ({i, j} : Finset (Fin n)) ⊆ P.filter (cross D a) := by
      exact insert_subset (mem_filter.mpr ⟨hi, hc⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hj, Or.inl hjp⟩))
    have hb : 2 ≤ hits D P a := by
      simpa only [hits, card_pair hij] using card_le_card hu
    obtain ⟨t, he⟩ := hh a
    exact ⟨a, Or.inr (by simpa [a] using hi), by omega⟩
  · intro p b hgap
    obtain ⟨i, hi, _, hlt⟩ := high_pos D hV hD P hP hs p
    have hb := hgap.2.2.2 (dest D i) ((hP i).mpr hi)
    have hu := (sign_singleton D ht hm i).2
    omega

end Alaniya

namespace Alaniya
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]
variable {D : Fin n → ℤ}
namespace Peel


def gap (x y : Fin n) : ℕ := (y-x).val

lemma castgap (x y : Fin n) : (gap x y:Fin n) = y-x := by simp [gap]

omit [NeZero n] in
lemma gap_lt (x y : Fin n) : gap x y < n := (y-x).isLt

omit [NeZero n] in
lemma gzero (x y : Fin n) : gap x y = 0 ↔ y=x := by
  let _ : NeZero n := ⟨by have := x.isLt; omega⟩
  constructor
  · intro h
    have e := castgap x y
    rw [h,Nat.cast_zero] at e
    exact sub_eq_zero.mp e.symm
  · rintro rfl; simp [gap]

omit [NeZero n] in
lemma glt {x y : Fin n} (h : x < y) : gap x y = y.val-x.val := Fin.coe_sub_iff_le.mpr h.le

omit [NeZero n] in
lemma gflip {x y : Fin n} (h : x ≠ y) : gap x y + gap y x = n := by
  have aux (a b : Fin n) (h : a < b) : gap a b + gap b a = n := by
    have hh : a.val < b.val := h
    rw [glt h, gap, Fin.val_sub,Nat.mod_eq_of_lt (by omega)]
    omega
  rcases h.lt_or_gt with h|h
  · exact aux _ _ h
  · rw [add_comm]; exact aux _ _ h

lemma gtri (x y z : Fin n) : gap x z ≤ gap x y + gap y z := by
  unfold gap
  conv_lhs => rw [show z-x = (y-x)+(z-y) by abel,Fin.val_add]
  exact Nat.mod_le _ _

lemma guni (x y : Fin n) (a : ℤ) (ha : 0 ≤ a) (hv : a < (n:ℤ))
    (h : (a:Fin n) = y-x) : (gap x y:ℤ) = a := by
  unfold gap
  rw [← h,Fin.val_intCast,Int.emod_eq_of_lt ha hv,Int.toNat_of_nonneg ha]

def edge (D : Fin n → ℤ) (i j : Fin n) : ℕ :=
  if (gap i j:ℤ) + D j < D i then 1 else 0

def count (D : Fin n → ℤ) := ∑ i, ∑ j, edge D i j
def norm (D : Fin n → ℤ) := ∑ i, (D i).natAbs

lemma noeq {D : Fin n → ℤ} (hv : Valid D) {i j : Fin n} (h : i < j) :
    (j.val:ℤ)+D j-((i.val:ℤ)+D i) ≠ n := by
  intro he
  have e := congrArg (fun z : ℤ => (z:Fin n)) he
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,Fin.cast_val_eq_self,
    CharP.cast_eq_zero (Fin n) n,sub_eq_zero] at e
  exact h.ne (hv.1 e.symm)

lemma inv_le {D : Fin n → ℤ} (hv : Valid D)
    (hd : ∀ i, |D i - 1| ≤ (((n-1)/2:ℕ):ℤ)) : inv D ≤ count D := by
  have hpairs (i j : Fin n) (h : i < j) :
      (((j.val:ℤ)+D j-((i.val:ℤ)+D i)) / n).natAbs ≤ edge D i j + edge D j i := by
    have h1 := abs_le.mp (hd i)
    have h2 := abs_le.mp (hd j)
    have hg := gflip h.ne
    have e := glt h
    have hh : i.val < j.val := h
    let a := (j.val:ℤ)+D j-((i.val:ℤ)+D i)
    have ha : -(n:ℤ)<a ∧ a<2*n := by unfold a; omega
    change (a / n).natAbs ≤ _
    have hx : a ≠ (n:ℤ) := noeq hv h
    have e' : a = (j.val:ℤ)+D j-((i.val:ℤ)+D i) := rfl
    have hx' := Int.ediv_lt_of_lt_mul (by omega : (0:ℤ) < n) ha.2
    have hn' : (-1:ℤ) ≤ a/n := (Int.le_ediv_iff_mul_le (by omega : (0:ℤ)<n)).mpr (by omega)
    unfold edge
    by_cases hz : 0 ≤ a ∧ a < (n:ℤ)
    · rw [Int.ediv_eq_zero_of_lt hz.1 hz.2]; exact Nat.zero_le _
    split_ifs <;> omega
  have h (i j : Fin n) :
      (if i < j then (((j.val:ℤ)+D j-((i.val:ℤ)+D i)) / n).natAbs else 0) ≤
      (if i < j then edge D i j else 0) + (if i < j then edge D j i else 0) := by
    split
    · exact hpairs i j ‹_›
    · simp
  unfold inv count
  refine le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => h i j))) ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => if i < j then edge D j i else 0),← sum_add_distrib]
  refine sum_le_sum (fun i _ => ?_)
  rw [← sum_add_distrib]
  refine sum_le_sum (fun j _ => ?_)
  split_ifs <;> omega

lemma row (x : Fin n) (k : ℕ) :
    (∑ j, if 0 < gap x j ∧ gap x j ≤ k then 1 else 0) ≤ k := by
  let S := univ.filter (fun j => 0 < gap x j ∧ gap x j ≤ k)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have hi : Set.InjOn (gap x) S := by
    intro i _ j _ e
    have := congrArg (fun z : ℕ => (z:Fin n)) e
    simp only [castgap,sub_left_inj] at this
    exact this
  have hs : S.image (gap x) ⊆ Icc 1 k := by
    intro v h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_Icc.mpr (mem_filter.mp hj).2
  have he := card_le_card hs
  rw [card_image_of_injOn hi,Nat.card_Icc] at he
  change S.card ≤ k
  omega

lemma col (y : Fin n) (k : ℕ) :
    (∑ i, if 0 < gap i y ∧ gap i y < k then 1 else 0) ≤ k-1 := by
  let S := univ.filter (fun i => 0 < gap i y ∧ gap i y < k)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  let f := fun i => gap i y
  have hi : Set.InjOn f S := by
    intro i _ j _ e
    have := congrArg (fun z : ℕ => (z:Fin n)) e
    simp only [f,castgap,sub_right_inj] at this
    exact this
  have hs : S.image f ⊆ Ico 1 k := by
    intro v h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_Ico.mpr (mem_filter.mp hj).2
  have he := card_le_card hs
  rw [card_image_of_injOn hi,Nat.card_Ico] at he
  exact he

def delta (x y i : Fin n) : ℤ :=
  if i=x then (gap x y:ℤ) else if i=y then -(gap x y:ℤ) else 0

def reduce (D : Fin n → ℤ) (x y i : Fin n) : ℤ :=
  D (Equiv.swap x y i) + delta x y i

lemma delta_cast (x y i : Fin n) : (delta x y i:Fin n) = Equiv.swap x y i - i := by
  unfold delta
  split_ifs with h h'
  · subst i; simp [castgap]
  · subst i; simp [castgap]
  · rw [Equiv.swap_apply_of_ne_of_ne h h']; simp

lemma reduce_dest (D : Fin n → ℤ) (x y i : Fin n) :
    dest (reduce D x y) i = dest D (Equiv.swap x y i) := by
  rw [dest,dest,reduce,Int.cast_add,delta_cast]
  abel

omit [NeZero n] in
lemma reduce_rev (D : Fin n → ℤ) {x y : Fin n} (h : x ≠ y) (i : Fin n) :
    reduce D x y (Equiv.swap x y i) = D i - delta x y i := by
  unfold reduce
  rw [Equiv.swap_apply_self]
  by_cases hx : i=x
  · subst i; simp [delta,h.symm,sub_eq_add_neg]
  by_cases hy : i=y
  · subst i; simp [delta,h.symm]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  simp [delta,hx,hy]

lemma reduce_count (D : Fin n → ℤ) {x y : Fin n} (h : x ≠ y) :
    count D + 1 ≤ count (reduce D x y) + 2 * gap x y := by
  let s := Equiv.swap x y
  let u := fun j => if 0 < gap x j ∧ gap x j ≤ gap x y then 1 else (0:ℕ)
  let v := fun i => if 0 < gap i y ∧ gap i y < gap x y then 1 else (0:ℕ)
  have he (i j) : edge D i j ≤ edge (reduce D x y) (s i) (s j) +
      (if i=x then u j else 0) + (if j=y then v i else 0) := by
    by_cases hij : i=j
    · subst j
      simp [edge,(gzero _ _).mpr rfl]
    have hg : 0 < gap i j := Nat.pos_of_ne_zero (mt (gzero i j).mp (Ne.symm hij))
    let z := (gap i j:ℤ)+delta x y j-delta x y i
    by_cases hz : 0 ≤ z
    · have hz' : (gap (s i) (s j):ℤ) ≤ z := by
        have hcast : (z:Fin n)=s j-s i := by
          unfold z s
          rw [Int.cast_sub,Int.cast_add,Int.cast_natCast,castgap,delta_cast,delta_cast]
          abel
        by_cases hlt : z < n
        · exact (guni _ _ z hz hlt hcast).le
        · have := gap_lt (s i) (s j)
          omega
      unfold z s at hz'
      suffices edge D i j ≤ edge (reduce D x y) (s i) (s j) by omega
      unfold edge s
      rw [reduce_rev D h,reduce_rev D h]
      split_ifs <;> omega
    · suffices (if i=x then u j else 0) + (if j=y then v i else 0) ≥ 1 by
        have : edge D i j ≤ 1 := by unfold edge; split <;> omega
        omega
      unfold z delta at hz
      by_cases e : i=x
      · subst i
        simp only at hz
        by_cases q : j=y
        · subst j; simp [u,hg]
        · rw [if_neg (Ne.symm hij),if_neg q] at hz
          simp [u,hg,show gap x j ≤ gap x y by omega]
      · rw [if_neg e] at hz
        by_cases q : j=y
        · subst j
          rw [if_neg h.symm,if_pos rfl,if_neg hij] at hz
          simp [v,hg,show gap i y < gap x y by omega]
        · split_ifs at hz <;> omega
  have hh := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => he i j))
  simp only [sum_add_distrib,Equiv.sum_comp s (edge (reduce D x y) _), Fintype.sum_ite_eq'] at hh
  have hi : ∑ i, ∑ j, edge (reduce D x y) (s i) j = count (reduce D x y) :=
    Equiv.sum_comp s (fun i => ∑ j, edge (reduce D x y) i j)
  have hu : ∑ i, ∑ j, (if i=x then u j else 0) = ∑ j, u j := by
    rw [sum_comm]
    simp
  have hv : ∑ i, ∑ j, (if j=y then v i else 0) = ∑ i, v i := by simp
  have h1 : (∑ j, u j) ≤ gap x y := row x _
  have h2 : (∑ i, v i) ≤ gap x y - 1 := col y _
  have h3 : gap x y ≠ 0 := mt (gzero _ _).mp h.symm
  change count D ≤ _ at hh
  omega

structure Pick (D : Fin n → ℤ) (x y : Fin n) : Prop where
  ne : x ≠ y
  le : (gap x y:ℤ) ≤ D x
  ge : (gap x y:ℤ) ≤ -D y
  mid : ∀ z, 0 < gap x z → gap x z < gap x y → D z = 0

variable {x y : Fin n}

lemma choose_pair (hv : Valid D) (hs : ∑ i, D i = (n:ℤ)) (hn : ∃ y, D y < 0) :
    ∃ x y, Pick D x y := by
  have hp : ∃ x, 0 < D x := by
    by_contra! h
    have := sum_nonpos (s:=univ) (fun i _ => h i)
    have := NeZero.pos n
    omega
  let A := (univ : Finset (Fin n × Fin n)).filter (fun p => 0 < D p.1 ∧ D p.2 < 0)
  have ex : A.Nonempty := by
    obtain ⟨x,hx⟩ := hp
    obtain ⟨y,hy⟩ := hn
    exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hx,hy⟩⟩
  obtain ⟨⟨x,y⟩,hp,hmin⟩ := exists_min_image A (fun p => gap p.1 p.2) ex
  have hx : 0 < D x := (mem_filter.mp hp).2.1
  have hy : D y < 0 := (mem_filter.mp hp).2.2
  have ne : x ≠ y := by intro e; subst x; omega
  have mid (z : Fin n) (hz : 0 < gap x z) (hu : gap x z < gap x y) : D z = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · exact (not_le_of_gt hu) (hmin (x,z) (mem_filter.mpr ⟨mem_univ _,hx,h⟩))
    · have hle : gap x y ≤ gap z y := hmin (z,y) (mem_filter.mpr ⟨mem_univ _,h,hy⟩)
      have := gap_lt x y
      have hh := guni z y ((gap x y:ℤ) - gap x z) (by omega) (by omega)
        (by rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,castgap,castgap]; abel)
      omega
  have no (i : Fin n) (hi : D i ≠ 0) : D (dest D i) ≠ 0 := by
    intro he
    have hh : dest D (dest D i) = dest D i := by change dest D i + (D (dest D i):Fin n) = dest D i; simp [he]
    rw [hv.1 hh] at he
    contradiction
  refine ⟨x,y,ne,?_,?_,mid⟩
  · by_contra! h
    have := gap_lt x y
    have e := guni x (dest D x) (D x) hx.le (by omega) (by simp [dest])
    exact no x hx.ne' (mid _ (by omega) (by omega))
  · by_contra! h
    have := gap_lt x y
    have e := guni x (dest D y) ((gap x y:ℤ) + D y) (by omega) (by omega)
      (by rw [Int.cast_add,Int.cast_natCast,castgap,dest]; abel)
    exact no y hy.ne (mid _ (by omega) (by omega))

omit [NeZero n] in
lemma Pick.gpos (p : Pick D x y) : 0 < gap x y := by
  exact Nat.pos_of_ne_zero (mt (gzero _ _).mp p.ne.symm)

omit [NeZero n] in
lemma Pick.left (p : Pick D x y) : 0 < D x := by have := p.gpos; have := p.le; omega

omit [NeZero n] in
lemma Pick.right (p : Pick D x y) : D y < 0 := by have := p.gpos; have := p.ge; omega

omit [NeZero n] in
lemma reduce_x (D : Fin n → ℤ) (x y : Fin n) : reduce D x y x = D y + gap x y := by
  simp [reduce,delta]

omit [NeZero n] in
lemma reduce_y (D : Fin n → ℤ) {x y : Fin n} (h : x ≠ y) :
    reduce D x y y = D x - gap x y := by
  simp [reduce,delta,h.symm,sub_eq_add_neg]

omit [NeZero n] in
lemma reduce_other (D : Fin n → ℤ) {x y i : Fin n} (h : i ≠ x) (h' : i ≠ y) :
    reduce D x y i = D i := by
  simp [reduce,delta,Equiv.swap_apply_of_ne_of_ne h h',h,h']

omit [NeZero n] in
lemma Pick.mid' (p : Pick D x y) (i : Fin n) (h : 0 < gap x i) (h' : gap x i < gap x y) :
    reduce D x y i = 0 := by
  have hn : i ≠ x := fun e => (ne_of_gt h) ((gzero _ _).mpr e)
  have hn' : i ≠ y := by rintro rfl; omega
  rw [reduce_other D hn hn',p.mid _ h h']

lemma valid_reduce (hv : Valid D) (x y : Fin n) : Valid (reduce D x y) := by
  have e : dest (reduce D x y) = dest D ∘ Equiv.swap x y := funext (reduce_dest D x y)
  rw [Valid,e]
  exact hv.comp (Equiv.swap x y).bijective

omit [NeZero n] in
lemma summation {R : Type} [AddCommMonoid R] (f g : Fin n → R) {x y : Fin n} (h : x ≠ y)
    (hu : ∀ i, i ≠ x → i ≠ y → f i = g i) (v : R)
    (hv : f x + f y = g x + g y + v) : ∑ i, f i = ∑ i, g i + v := by
  have he : ∑ i ∈ (univ.erase x).erase y, f i = ∑ i ∈ (univ.erase x).erase y, g i := by
    refine sum_congr rfl ?_
    intro i hi
    simp only [mem_erase] at hi
    exact hu i hi.2.1 hi.1
  have hy : y ∈ univ.erase x := by simp [h.symm]
  rw [← add_sum_erase _ f (mem_univ x),← add_sum_erase _ g (mem_univ x),
    ← add_sum_erase _ f hy,← add_sum_erase _ g hy,he,← add_assoc,← add_assoc,hv]
  ac_rfl

omit [NeZero n] in
lemma Pick.norm (p : Pick D x y) :
    Peel.norm D = Peel.norm (reduce D x y) + 2 * gap x y := by
  apply summation _ _ p.ne (fun i h h' => by rw [reduce_other D h h'])
  rw [reduce_x,reduce_y D p.ne]
  have := p.le
  have := p.ge
  omega

omit [NeZero n] in
lemma Pick.sum (p : Pick D x y) : (∑ i, reduce D x y i) = ∑ i, D i := by
  have hs := summation (reduce D x y) D p.ne (fun i => reduce_other D) 0 (by
    rw [reduce_x,reduce_y D p.ne]; omega)
  simpa using hs

lemma gadd {u v w : Fin n} (h : gap u v ≤ gap u w) :
    gap u v + gap v w = gap u w := by
  have := gap_lt u w
  have e := guni v w ((gap u w:ℤ)-gap u v) (by omega) (by omega)
    (by rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,castgap,castgap]; abel)
  omega

lemma glast {u v w : Fin n} (h : gap v w ≤ gap u w) :
    gap u v + gap v w = gap u w := by
  have := gap_lt u w
  have e := guni u v ((gap u w:ℤ)-gap v w) (by omega) (by omega)
    (by rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,castgap,castgap]; abel)
  omega

lemma gone (hn : 2 ≤ n) (u : Fin n) : gap u (u+1) = 1 := by
  unfold gap
  rw [add_sub_cancel_left]
  exact Nat.mod_eq_of_lt (by omega : 1 < n)

def arc (x y : Fin n) := univ.filter (fun z => gap x z ≤ gap x y)

omit [NeZero n] in
lemma in_arc {z : Fin n} : z ∈ arc x y ↔ gap x z ≤ gap x y := by simp [arc]

lemma arcX (x y : Fin n) : x ∈ arc x y := in_arc.mpr (by simp [gap])

omit [NeZero n] in
lemma arcY (x y : Fin n) : y ∈ arc x y := in_arc.mpr le_rfl

lemma arcR {z : Fin n} : z ∈ arc x y ↔ gap z y ≤ gap x y :=
  in_arc.trans ⟨fun h => by have := gadd h; omega, fun h => by have := glast h; omega⟩

lemma arc_fixed (p : Pick D x y) {z : Fin n} (hz : z ∈ arc x y) (hx : z ≠ x) (hy : z ≠ y) :
    D z = 0 ∧ reduce D x y z = 0 := by
  have e := in_arc.mp hz
  have e' := gadd e
  have h1 := mt (gzero x z).mp hx
  have h2 := mt (gzero z y).mp hy.symm
  exact ⟨p.mid _ (by omega) (by omega),p.mid' _ (by omega) (by omega)⟩

lemma arc_cross (hn : 2 ≤ n) (p : Pick D x y) (b : Fin n) (i : Fin n) (h : cross D b i) :
    (i ≠ x ∧ i ≠ y ∧ cross (reduce D x y) b i) ∨
      (i=x ∨ i=y) ∧ ((b ∈ arc x y ∧ b+1 ∈ arc x y) ∨
        cross (reduce D x y) b x ∨ cross (reduce D x y) b y) := by
  by_cases hx : i=x
  · subst i
    refine Or.inr ⟨Or.inl rfl,?_⟩
    have hh : (gap x b:ℤ) < D x := h.resolve_right (by have := p.left; omega)
    by_cases hlt : gap x b < gap x y
    · have h1 := gtri x b (b+1)
      rw [gone hn] at h1
      exact Or.inl ⟨in_arc.mpr hlt.le,in_arc.mpr (by omega)⟩
    · have he := gadd (le_of_not_gt hlt)
      right; right; left
      change (gap y b:ℤ) < _
      rw [reduce_y D p.ne]
      omega
  by_cases hy : i=y
  · subst i
    refine Or.inr ⟨Or.inr rfl,?_⟩
    have hh : (gap (b+1) y:ℤ) < - D y := h.resolve_left (by have := p.right; omega)
    by_cases hlt : gap (b+1) y < gap x y
    · have h1 := gtri b (b+1) y
      rw [gone hn] at h1
      exact Or.inl ⟨arcR.mpr (by omega),arcR.mpr hlt.le⟩
    · have he := glast (le_of_not_gt hlt)
      right; left; right
      change (gap (b+1) x:ℤ) < _
      rw [reduce_x]
      omega
  left
  exact ⟨hx,hy,by unfold cross; rw [reduce_other D hx hy]; exact h⟩

structure Cover (D : Fin n → ℤ) (c : Fin n → Fin n) (k i : Fin n) (S : Finset (Fin n)) : Prop where
  mem : i ∈ S
  miss : k ∉ S
  sat : ∀ u ∈ S, ∀ v, c v = c u → v ∈ S
  sealedSet : Sealed D S
  boundary : ∀ u ∈ S, ∀ v, v ∉ S → gap u v = 1 ∨ gap v u = 1 → c u = c i

structure Palette (D : Fin n → ℤ) (c : Fin n → Fin n) (k : Fin n) : Prop where
  core : D k ≠ 0
  perm : ∀ i, c (dest D i) = c i
  single : ∀ i, D i = 0 → ∀ j, c j = c i → j = i
  coverAux : ∀ i, D i ≠ 0 → c i ≠ c k → ∃ S, Cover D c k i S

variable {c : Fin n → Fin n} {k i : Fin n}

lemma Palette.cover (p : Palette D c k) (i : Fin n) (h : c i ≠ c k) : ∃ S, Cover D c k i S := by
  by_cases e : D i = 0
  · refine ⟨{i},mem_singleton_self _,fun q => h (congrArg c (mem_singleton.mp q).symm),?_,?_,?_⟩
    · intro u hu v hv
      rw [mem_singleton.mp hu] at hv
      exact mem_singleton.mpr (p.single i e v hv)
    · intro u hu b hb
      rw [mem_singleton.mp hu] at hb
      unfold cross at hb
      rw [e] at hb
      omega
    · intro u hu _ _ _
      rw [mem_singleton.mp hu]
  · exact p.coverAux i e h

lemma arc_inner (hn : 2 ≤ n) {S : Finset (Fin n)} (hs : x ∈ S) (ht : y ∉ S) :
    ∃ u ∈ arc x y, u ∈ S ∧ ∃ v, v ∉ S ∧ gap u v = 1 := by
  let T := (arc x y).filter (· ∈ S)
  obtain ⟨u,hu,hm⟩ := exists_max_image T (gap x) ⟨x,mem_filter.mpr ⟨arcX _ _,hs⟩⟩
  obtain ⟨ha,hb⟩ := mem_filter.mp hu
  refine ⟨u,ha,hb,u+1,?_,gone hn u⟩
  have ne : u ≠ y := by rintro rfl; contradiction
  have h := gadd (in_arc.mp ha)
  have he := mt (gzero u y).mp ne.symm
  have hl := gap_lt x y
  have eq := guni x (u+1) ((gap x u:ℤ)+1) (by omega) (by omega)
    (by rw [Int.cast_add,Int.cast_natCast,castgap,Int.cast_one];abel)
  intro h'
  have := hm (u+1) (mem_filter.mpr ⟨in_arc.mpr (by omega),h'⟩)
  omega

lemma arc_inner' (hn : 2 ≤ n) {S : Finset (Fin n)} (hs : x ∉ S) (ht : y ∈ S) :
    ∃ u ∈ arc x y, u ∈ S ∧ ∃ v, v ∉ S ∧ gap v u = 1 := by
  let T := (arc x y).filter (· ∈ S)
  obtain ⟨u,hu,hm⟩ := exists_max_image T (fun i => gap i y) ⟨y,mem_filter.mpr ⟨arcY _ _,ht⟩⟩
  obtain ⟨ha,hb⟩ := mem_filter.mp hu
  refine ⟨u,ha,hb,u-1,?_,by simpa using gone hn (u-1)⟩
  have ne : u ≠ x := by rintro rfl; contradiction
  have h := gadd (in_arc.mp ha)
  have he := mt (gzero x u).mp ne
  have hl := gap_lt x y
  have eq := guni (u-1) y ((gap u y:ℤ)+1) (by omega) (by omega)
    (by rw [Int.cast_add,Int.cast_natCast,castgap,Int.cast_one];abel)
  intro h'
  have := hm (u-1) (mem_filter.mpr ⟨arcR.mpr (by omega),h'⟩)
  omega

def join (c : Fin n → Fin n) (x y u : Fin n) : Fin n := if c u = c y then c x else c u

omit [NeZero n] in
lemma join_eq (c : Fin n → Fin n) (x y : Fin n) : join c x y x = join c x y y := by
  simp [join]

omit [NeZero n] in
lemma join_same (h : c i = c k) : join c x y i = join c x y k := by simp [join,h]

omit [NeZero n] in
lemma join_cases (h : join c x y i = join c x y k) :
    c i = c k ∨ ((c i = c x ∨ c i = c y) ∧ (c k = c x ∨ c k = c y)) := by
  unfold join at h
  split_ifs at h <;> grind

lemma arc_bd {u v : Fin n} (hu : u ∈ arc x y) (hv : v ∉ arc x y)
    (h : gap u v = 1 ∨ gap v u = 1) : u=x ∨ u=y := by
  by_contra! hne
  have he := gadd (in_arc.mp hu)
  have := mt (gzero x u).mp hne.1
  have := mt (gzero u y).mp hne.2.symm
  have hx := gtri x u v
  have hy := gtri v u y
  rcases h with h | h
  · exact hv (in_arc.mpr (by omega))
  · exact hv (arcR.mpr (by omega))

lemma liftCover (hn : 2 ≤ n) (p : Pick D x y) (q : Palette (reduce D x y) c k)
    (S : Finset (Fin n)) (hi : i ∈ S) (hk : k ∉ S)
    (hs : ∀ u ∈ S, ∀ v, c v = c u → v ∈ S) (hseal : Sealed (reduce D x y) S)
    (hb : ∀ u ∈ S, ∀ v, v ∉ S → gap u v = 1 ∨ gap v u = 1 → join c x y u = join c x y i)
    (hxy : x ∈ S ↔ y ∈ S) :
    ∃ T, Cover D (join c x y) k i T := by
  let T := S ∪ (if x ∈ S then arc x y else ∅)
  have mem (u) : u ∈ T ↔ u ∈ S ∨ (x ∈ S ∧ u ∈ arc x y) := by
    by_cases h : x ∈ S <;> simp [T,h]
  have sub : S ⊆ T := fun u hu => (mem u).mpr (.inl hu)
  have mx : x ∈ T ↔ x ∈ S := by rw [mem]; tauto
  have my : y ∈ T ↔ x ∈ S := by rw [mem,← hxy]; tauto
  have stable (u) (hu : u ∈ T) (v) (e : c v = c u) : v ∈ T := by
    rcases (mem u).mp hu with h|⟨h,ha⟩
    · exact sub (hs u h v e)
    by_cases hx : u=x
    · exact sub (hs u (hx.symm ▸ h) v e)
    by_cases hy : u=y
    · exact sub (hs u (hy.symm ▸ (hxy.mp h)) v e)
    rwa [q.single u (arc_fixed p ha hx hy).2 v e]
  refine ⟨T,sub hi,?_,?_,?_,?_⟩
  · intro h
    rcases (mem k).mp h with h|⟨h,ha⟩
    · exact hk h
    exact q.core (arc_fixed p ha (fun e => hk (e.symm ▸ h))
      (fun e => hk (e.symm ▸ hxy.mp h))).2
  · intro u hu v h
    rcases join_cases h with h|⟨h1,h2⟩
    · exact stable u hu v h
    have hx : x ∈ S := h2.elim (fun e => mx.mp (stable u hu x e.symm))
      (fun e => my.mp (stable u hu y e.symm))
    exact h1.elim (stable x (mx.mpr hx) v) (stable y (my.mpr hx) v)
  · intro u hu b hc
    have aux (j) (hj : j ∈ S) (he : cross (reduce D x y) b j) : b ∈ T ∧ b+1 ∈ T :=
      ⟨sub (hseal j hj b he).1,sub (hseal j hj b he).2⟩
    rcases arc_cross hn p b u hc with ⟨hx,hy,he⟩|⟨h,he⟩
    · rcases (mem u).mp hu with h|⟨_,ha⟩
      · exact aux u h he
      unfold cross at hc
      rw [(arc_fixed p ha hx hy).1] at hc
      omega
    · have h' : x ∈ S := h.elim (fun e => mx.mp (e ▸ hu)) (fun e => my.mp (e ▸ hu))
      exact he.elim (fun e => ⟨(mem _).mpr (.inr ⟨h',e.1⟩),(mem _).mpr (.inr ⟨h',e.2⟩)⟩)
        (fun e => e.elim (aux x h') (aux y (hxy.mp h')))
  · intro u hu v hv e
    apply hb u _ v (fun h => hv (sub h)) e
    rcases (mem u).mp hu with h|⟨h,ha⟩
    · exact h
    have he := arc_bd ha (fun h' => hv ((mem v).mpr (.inr ⟨h,h'⟩))) e
    exact he.elim (fun e => e.symm ▸ h) (fun e => e.symm ▸ hxy.mp h)

lemma palette_step (hn : 2 ≤ n) (p : Pick D x y) (q : Palette (reduce D x y) c k) :
    Palette D (join c x y) k := by
  have fix (j) (hj : D j = 0) : reduce D x y j = 0 ∧ j ≠ x ∧ j ≠ y := by
    have e : j ≠ x := fun h => p.left.ne' (h ▸ hj)
    have e' : j ≠ y := fun h => p.right.ne (h ▸ hj)
    exact ⟨by rw [reduce_other D e e',hj],e,e'⟩
  refine ⟨fun h => q.core (fix _ h).1,?_,?_,?_⟩
  · intro j
    have e := q.perm (Equiv.swap x y j)
    rw [reduce_dest,Equiv.swap_apply_self] at e
    refine (join_same e).trans ?_
    by_cases h : j=x
    · subst j; rw [Equiv.swap_apply_left,join_eq]
    by_cases h' : j=y
    · subst j; rw [Equiv.swap_apply_right,join_eq]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  · intro i hi j h
    obtain ⟨e,hx,hy⟩ := fix i hi
    rcases join_cases h with h|⟨_,h|h⟩
    · exact q.single i e j h
    · exact (hx (q.single i e x h.symm).symm).elim
    · exact (hy (q.single i e y h.symm).symm).elim
  · intro i hi hk
    by_cases h : join c x y i = join c x y x
    · have hnx : c x ≠ c k := fun e => hk (h.trans (join_same e))
      have hny : c y ≠ c k := fun e => hk (h.trans ((join_eq c x y).trans (join_same e)))
      obtain ⟨S,hs⟩ := q.cover x hnx
      obtain ⟨T,ht⟩ := q.cover y hny
      apply liftCover hn p q (S ∪ T)
      · rcases join_cases h with e|⟨e|e,_⟩
        · exact mem_union_left _ (hs.sat _ hs.mem _ e)
        · exact mem_union_left _ (hs.sat _ hs.mem _ e)
        · exact mem_union_right _ (ht.sat _ ht.mem _ e)
      · simpa only [mem_union,not_or] using And.intro hs.miss ht.miss
      · intro u hu v he
        exact (mem_union.mp hu).elim (fun e => mem_union_left _ (hs.sat _ e _ he))
          (fun e => mem_union_right _ (ht.sat _ e _ he))
      · exact hs.sealedSet.union ht.sealedSet
      · intro u hu v hv e
        rw [h]
        rcases mem_union.mp hu with a|a
        · exact join_same (hs.boundary u a v (fun h => hv (mem_union_left _ h)) e)
        · rw [join_eq]
          exact join_same (ht.boundary u a v (fun h => hv (mem_union_right _ h)) e)
      · exact iff_of_true (mem_union_left _ hs.mem) (mem_union_right _ ht.mem)
    · obtain ⟨S,hs⟩ := q.cover i (fun e => hk (join_same e))
      refine liftCover hn p q S hs.mem hs.miss hs.sat hs.sealedSet
        (fun u hu v hv e => join_same (hs.boundary u hu v hv e)) ?_
      have no (u) (ha : u ∈ arc x y) (hu : c u = c i) : False := by
        have h1 : join c x y i = join c x y u := join_same hu.symm
        have hx : u ≠ x := by rintro rfl; exact h h1
        have hy : u ≠ y := by rintro rfl; exact h (h1.trans (join_eq _ _ _).symm)
        have e := arc_fixed p ha hx hy
        exact hi ((q.single u e.2 i hu.symm).symm ▸ e.1)
      constructor
      · intro hx
        by_contra hy
        obtain ⟨u,ha,hu,v,hv,e⟩ := arc_inner hn hx hy
        exact no u ha (hs.boundary _ hu _ hv (.inl e))
      · intro hy
        by_contra hx
        obtain ⟨u,ha,hu,v,hv,e⟩ := arc_inner' hn hx hy
        exact no u ha (hs.boundary _ hu _ hv (.inr e))

def zeros (D : Fin n → ℤ) := univ.filter (fun i => D i = 0)
def colors (c : Fin n → Fin n) := (univ.image c).card

omit [NeZero n] in
lemma card_merge (c : Fin n → Fin n) (x y : Fin n) :
    colors c ≤ colors (join c x y) + 1 := by
  have h : univ.image c ⊆ insert (c y) (univ.image (join c x y)) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    by_cases h : c j = c y
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (mem_image.mpr ⟨j,hj,by simp [join,h]⟩))
  exact le_trans (card_le_card h) (card_insert_le _ _)

lemma first_card (p : Palette D c k) : (zeros D).card + 1 ≤ colors c := by
  have h : insert (c k) ((zeros D).image c) ⊆ univ.image c := by
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact mem_image_of_mem _ (mem_univ _)
    · exact image_subset_image (subset_univ _) h
  have hx : c k ∉ (zeros D).image c := by
    intro e
    obtain ⟨j,hj,he⟩ := mem_image.mp e
    have hz := (mem_filter.mp hj).2
    exact p.core ((p.single j hz k he.symm).symm ▸ hz)
  have he := card_le_card h
  rw [card_insert_of_notMem hx,card_image_of_injOn] at he
  · exact he
  · exact fun _ _ _ hj h => p.single _ (mem_filter.mp hj).2 _ h

omit [NeZero n] in
lemma gap_inj (i : Fin n) : Function.Injective (gap i) := by
  let _ : NeZero n := ⟨by have := i.isLt; omega⟩
  intro j k h
  have := congrArg (fun z : ℕ => (z:Fin n)) h
  simp only [castgap,sub_left_inj] at this
  exact this

omit [NeZero n] in
lemma terminal (hp : ∀ i, 0 ≤ D i) : count D + n ≤ norm D + (zeros D).card := by
  have h (i : Fin n) : (∑ j, edge D i j) + 1 ≤ (D i).natAbs + if D i=0 then 1 else 0 := by
    let T := univ.filter (fun j => (gap i j:ℤ)+D j < D i)
    have ht : T.image (gap i) ⊆ Ico 1 (D i).natAbs := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      have hh := (mem_filter.mp hj).2
      have he : gap i j ≠ 0 := by
        intro e
        rw [(gzero _ _).mp e] at hh
        omega
      have := hp j
      exact mem_Ico.mpr (by omega)
    have he := card_le_card ht
    rw [card_image_of_injective _ (gap_inj _),Nat.card_Ico] at he
    unfold edge
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    change T.card+1 ≤ _
    have := hp i
    split <;> omega
  have he := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    mul_one,← sum_filter,sum_const,smul_eq_mul,mul_one] at he
  exact he

theorem build {D : Fin n → ℤ} (hn : 2 ≤ n) (hv : Valid D) (hs : ∑ i, D i = (n:ℤ)) :
    ∃ c k, Palette D c k ∧ count D + n + 1 ≤ norm D + colors c := by
  by_cases neg : ∃ y, D y < 0
  · obtain ⟨x,y,p⟩ := choose_pair hv hs neg
    have h := p.norm
    have := p.gpos
    have lt : norm (reduce D x y) < norm D := by omega
    obtain ⟨c,k,q,hc⟩ := build hn (valid_reduce hv x y) (p.sum.trans hs)
    have := reduce_count D p.ne
    have := card_merge c x y
    exact ⟨_,_,palette_step hn p q,by omega⟩
  · push Not at neg
    obtain ⟨k,hk⟩ : ∃ k, D k ≠ 0 := by
      by_contra! h
      simp [h] at hs
      omega
    let c := fun i => if D i = 0 then i else k
    have h (i : Fin n) (e : D i ≠ 0) : c i = k := if_neg e
    have p : Palette D c k := by
      refine ⟨hk,?_,?_,?_⟩
      · intro i
        by_cases e : D i = 0
        · simp [dest,e]
        have e' : D (dest D i) ≠ 0 := by
          intro h
          have he : dest D (dest D i) = dest D i := by
            change dest D i + (D (dest D i):Fin n) = dest D i
            simp [h]
          exact e ((hv.1 he) ▸ h)
        rw [h _ e,h _ e']
      · intro i hi j hji
        unfold c at hji
        rw [if_pos hi] at hji
        split at hji
        · exact hji
        · exact (hk (hji.symm ▸ hi)).elim
      · intro i hi he
        exact (he ((h i hi).trans (h k hk).symm)).elim
    have := terminal neg
    have := first_card p
    exact ⟨_,_,p,by omega⟩
termination_by norm D

lemma last_card (p : Palette D c k) (U : Finset (Fin n))
    (hm : ∀ V, Sealed D V → V ≠ univ → V ⊆ U) :
    colors c ≤ (zeros D).card + (outside D U).card + 1 := by
  let f := fun T : Finset (Fin n) => if h : T.Nonempty then c (T.min' h) else c k
  have h : univ.image c ⊆ insert (c k) ((zeros D).image c ∪ (outside D U).image f) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    by_cases h : c i = c k
    · exact mem_insert.mpr (.inl h)
    refine mem_insert.mpr (.inr (mem_union.mpr ?_))
    by_cases e : D i = 0
    · exact .inl (mem_image_of_mem c (mem_filter.mpr ⟨mem_univ _,e⟩))
    obtain ⟨S,hs⟩ := p.cover i h
    have hu := hm S hs.sealedSet (fun h => hs.miss (h.symm ▸ mem_univ k)) hs.mem
    have ho : orbit D i ∈ outside D U := mem_image_of_mem _ (mem_filter.mpr ⟨hu,e⟩)
    refine .inr (mem_image.mpr ⟨_,ho,?_⟩)
    have hn : (orbit D i).Nonempty := ⟨i,self_orbit _⟩
    unfold f
    rw [dif_pos hn]
    let T := univ.filter (fun j => c j = c i)
    have ht : Stable D T := by intro j; simp [T,p.perm]
    have hx := mem_orbit.mp (min'_mem _ hn) T ht (by simp [T])
    exact (mem_filter.mp hx).2
  have h1 := (card_le_card h).trans (card_insert_le _ _)
  have h2 := card_union_le ((zeros D).image c) ((outside D U).image f)
  have h3 : ((zeros D).image c).card ≤ (zeros D).card := card_image_le
  have h4 : ((outside D U).image f).card ≤ (outside D U).card := card_image_le
  unfold colors
  omega

omit [NeZero n] in
lemma total (D : Fin n → ℤ) : apos D univ + aneg D univ + (zeros D).card = n := by
  have hh (i : Fin n) : (if 0 < D i then 1 else 0) + (if D i < 0 then 1 else 0) +
      (if D i = 0 then 1 else 0) = (1:ℕ) := by split_ifs <;> omega
  have h := sum_congr (s₁:=univ) rfl (fun i _ => hh i)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,card_univ,
    Fintype.card_fin] at h
  exact h

end Peel

theorem lemma13 {U : Finset (Fin n)} (hn : 4 ≤ n) (hv : Valid D)
    (hs : ∑ i, D i = (n:ℤ)) (hd : ∀ i, |D i - 1| ≤ (((n-1)/2:ℕ):ℤ))
    (hm : ∀ V, Sealed D V → V ≠ univ → V ⊆ U) :
    inv D + apos D univ + aneg D univ ≤ (∑ i, (D i).natAbs) + (outside D U).card := by
  obtain ⟨c,k,p,h⟩ := Peel.build (by omega) hv hs
  have := Peel.last_card p U hm
  have := Peel.total D
  have := Peel.inv_le hv hd
  unfold Peel.norm at h
  omega

end Alaniya


namespace Alaniya
open Finset
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

private lemma round_tri (n : ℕ) : 2*(n^2/4) = n*(n-1)/2 + n/2 ∧
    2*((n-1)^2/4) + n/2 = n*(n-1)/2 := by
  obtain ⟨k, rfl|rfl⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by omega⟩
  · by_cases h : k = 0
    · simp [h]
    have he : (2*k-1)^2 + 4*k = 4*k^2+1 := by
      have hh : 2*k-1 + 1 = 2*k := by omega
      nlinarith
    rw [Nat.mul_sub, mul_one, show (2*k)^2 = 4*k^2 by ring, show 2*k*(2*k) = 4*k^2 by ring]
    omega
  · rw [Nat.add_sub_cancel, show (2*k+1)^2 = 4*k^2+4*k+1 by ring,
      show (2*k)^2 = 4*k^2 by ring, show (2*k+1)*(2*k) = 4*k^2+2*k by ring]
    omega

private lemma arc_arith (n I Δ a b q z r : ℕ) (hn : 4 ≤ n)
    (hi : I+a+b ≤ Δ+q) (hab : 2*z ≤ a+b) (hd : Δ+z^2 ≤ z*n+1)
    (hr : r+q+2 ≤ Δ+n/2) : r+I ≤ n*(n-1)/2 := by
  have hh : 4*(z*n) ≤ 4*z^2+4*z+(n-1)^2 := by
    have hu : n = n-1+1 := by omega
    conv => lhs; rw [hu]
    zify
    nlinarith only [sq_nonneg (((n-1 : ℕ):ℤ)-2*z)]
  have he := (round_tri n).2
  omega

private lemma add_sq (D : Fin n → ℤ) (hd : ∀ i, D i < (n:ℤ)) (ht : ∑ i, D i = (n:ℤ))
    (hm : ∀ S : Finset (Fin n), 2 * ∑ i ∈ S, (D i - 1) ≤
      (S.card : ℤ) * ((n:ℤ) - S.card))
    (S : Finset (Fin n)) (hs : ∑ i ∈ S, D i = (n:ℤ)) :
    (∑ i ∈ S, (D i).natAbs) + (signMin D S)^2 ≤ signMin D S*n+1 := by
  have hl := sign_card D S
  have hc : S.card ≤ n := by simpa using card_le_univ S
  have he := sign_upper D hd ht hm S hs
  have h := congrArg (fun m => signMin D S * m) (Nat.sub_add_cancel (show signMin D S ≤ n by omega))
  simp only [Nat.mul_add, ← sq] at h
  omega

theorem large_route {D : Fin n → ℤ} {U : Finset (Fin n)}
    (hn : 4 ≤ n) (hv : Valid D) (ht : ∑ i, D i = (n:ℤ))
    (hd : ∀ i, |D i - 1| ≤ (((n-1)/2:ℕ):ℤ))
    (hm : ∀ S : Finset (Fin n), 2 * ∑ i ∈ S, (D i - 1) ≤ (S.card : ℤ) * ((n:ℤ) - S.card))
    (hu : Sealed D U) (hne : U ≠ univ) (hmax : ∀ V, Sealed D V → V ≠ univ → V ⊆ U)
    (hk : 2 ≤ signMin D (univ \ U)) (s t : Fin n) :
    ∃ w : List (Fin 3), Realizes (fun i => D i - 1) s w ∧ s + ((w.map turn).sum : Fin n) = t ∧
      rots w + inv D ≤ n*(n-1)/2 := by
  classical
  let P := univ \ U
  let B := outside D U
  have hD (i) : |D i| < (n:ℤ) := by
    have hh := abs_le.mp (hd i)
    rw [abs_lt]
    omega
  have hdi (i) := (abs_lt.mp (hD i)).2
  have he : EndOK D := dest_cross D
  have hf : FluxOK D := flux D hv hD
  have hP : Stable D P := stable_diff stable_univ (hu.stable hv he)
  have hp : (∑ i ∈ P, D i) = (n:ℤ) := by
    have h := sum_sdiff (f := D) (subset_univ U)
    rwa [ht,hu.zero hv he hf hne,add_zero] at h
  have hneP : P.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hp
    omega
  have hb (C) (hC : C ∈ B) := outside_props hv he hf hu hne hC
  obtain ⟨_,hq,hab⟩ := sign_counts D hdi P hp B (outside_disj U) (by
    intro C hC
    obtain ⟨hc,_,hsub,hz,h0,_⟩ := hb C hC
    exact ⟨hc,hz,h0,disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp hi).2 (hsub hi')⟩)
  have hsum := add_sq D hdi ht hm univ ht
  have hi := lemma13 hn hv ht hd hmax
  have hr := route_bound Contract.realize hn hv hD ht he hf hu hne hmax
  obtain ⟨hpos,hhigh,hcard,hsize⟩ := high_cross D hv hD ht hm P hP hp hk
  by_cases harc : (∃ j ≤ (t+1-s).val, Incident P (s + (j : Fin n))) ∧
      (∃ j ≤ n - (t+1-s).val, Incident P (s - (j : Fin n)))
  · obtain ⟨w,hw,hend,hcost⟩ := complementary_arcs D P B s t hr harc.1 harc.2
      (fun a _ => hpos a) hhigh (by
        intro S hS
        obtain ⟨hc,hst,_,hz,h0,_⟩ := hb S hS
        exact high_zero D hv hD S hst h0 hc hz)
    exact ⟨w,hw,hend,arc_arith _ _ _ _ _ _ _ _ hn hi hab hsum hcost⟩
  have hU : univ \ P = U := by ext i; simp [P]
  have hseal : Sealed D (univ \ P) := hU.symm ▸ hu
  have hvisit := visit_bound D P B hr hpos hD hseal
    (by rw [hU]; exact fun _ h h' => outside_cover h h')
    (by
      rw [hU]
      intro S hS
      exact ⟨(hb S hS).2.2.1,(hb S hS).2.1⟩)
  obtain ⟨b,hb',hsumB,hpart⟩ := gap_partition P hneP
  obtain ⟨p,hx,hy⟩ := same_gap P hneP b hb' s t harc
  obtain ⟨w,K,hw,hend,hcost,hK⟩ := leave_gap (hb' p) hseal hv hvisit hx hy
  let f := fun i => (D i).natAbs
  have hall (j : P) :
      (if j = p then K^2 else 0) + 2 * (∑ i ∈ insideGap j.val (b j), f i) ≤ (b j)^2 := by
    by_cases hj : j = p
    · subst j
      simpa only [if_true] using hK
    rw [if_neg hj, zero_add]
    obtain ⟨π,hπ,_⟩ := gap_linearize (hb' j) hseal hv
    exact hπ ▸ lemma18_zero π
  have hsquares : K^2 + 2*(∑ i, f i) ≤ (∑ j, (b j)^2) + 2*(∑ i ∈ P, f i) := by
    have hh := sum_le_sum (s := univ) fun j _ => hall j
    rw [sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos (mem_univ p)] at hh
    rw [hpart f, mul_add]
    omega
  have : Nonempty P := ⟨p⟩
  have hl := gap_bound n (signMin D P) _ _ K b hk (by omega)
    (fun j => hsize _ _ (hb' j)) (add_sq D hdi ht hm P hp)
    (fun j => delete_gap D hv hD ht hm P hP hp (j.val+1) _ (hb' j).2.2.2)
    (sign_Q D hdi ht hm) hsquares
  have hI := inversion_bound n _ _ _ _ _ _ _ hi hab hq hsum
  have hN := (round_tri n).1
  exact ⟨w,hw,hend,by omega⟩

end Alaniya
namespace OMA.S_oeis_a186752
namespace TwoSplit

/-! ### Part 1: Inversion count of a list with respect to a key function -/

def invCount {α : Type*} (key : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => xs.countP (fun y => decide (key y < key x)) + invCount key xs

def inv {α : Type*} [DecidableEq α] (l r : List α) : ℕ :=
  invCount (fun x => r.idxOf x) l

private lemma invCount_congr {α : Type*} {k1 k2 : α → ℕ} {l : List α}
    (h : ∀ x ∈ l, k1 x = k2 x) : invCount k1 l = invCount k2 l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [invCount]
    have hx : k1 x = k2 x := h x (by simp)
    have hxs : ∀ y ∈ xs, k1 y = k2 y := fun y hy => h y (by simp [hy])
    rw [ih hxs]
    congr 1
    apply List.countP_congr
    intro y hy
    rw [hx, hxs y hy]

private lemma invCount_append_max {α : Type*} (key : α → ℕ) (p q : List α) (b : α)
    (hmax : ∀ x ∈ p ++ q, key x < key b) :
    invCount key (p ++ b :: q) = invCount key (p ++ q) + q.length := by
  induction p with
  | nil =>
    simp only [List.nil_append, invCount]
    have hq : q.countP (fun y => decide (key y < key b)) = q.length := by
      rw [List.countP_eq_length]
      intro y hy
      exact decide_eq_true (hmax y hy)
    rw [hq, Nat.add_comm]
  | cons x xs ih =>
    simp only [List.cons_append, invCount]
    have hmax' : ∀ y ∈ xs ++ q, key y < key b := fun y hy =>
      hmax y (by simp only [List.cons_append, List.mem_cons]; exact Or.inr hy)
    have hxb : ¬ key b < key x := by
      have := hmax x (by simp)
      omega
    have hcp : (xs ++ b :: q).countP (fun y => decide (key y < key x)) =
        (xs ++ q).countP (fun y => decide (key y < key x)) := by
      simp [List.countP_append, decide_eq_false hxb]
    rw [hcp, ih hmax']
    omega

private lemma invCount_append_min {α : Type*} (key : α → ℕ) (u v : List α) (a : α)
    (hmin : ∀ x ∈ u ++ v, key a < key x) :
    invCount key (u ++ a :: v) = invCount key (u ++ v) + u.length := by
  induction u with
  | nil =>
    simp only [List.nil_append, invCount, List.length_nil, Nat.add_zero]
    have hv : v.countP (fun y => decide (key y < key a)) = 0 := by
      rw [List.countP_eq_zero]
      intro y hy
      have hna : ¬ key y < key a := by
        have := hmin y (by simp [hy])
        omega
      rw [decide_eq_true_eq]
      exact hna
    rw [hv, Nat.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, invCount, List.length_cons]
    have hmin' : ∀ y ∈ xs ++ v, key a < key y := fun y hy =>
      hmin y (by simp only [List.cons_append, List.mem_cons]; exact Or.inr hy)
    have hax : key a < key x := hmin x (by simp)
    have hcp : (xs ++ a :: v).countP (fun y => decide (key y < key x)) =
        (xs ++ v).countP (fun y => decide (key y < key x)) + 1 := by
      simp [List.countP_append, decide_eq_true hax]
      omega
    rw [hcp, ih hmin']
    omega

private lemma list_getElem_cons_pos {α : Type*} (x : α) (xs : List α) {k : ℕ}
    (hk : 0 < k) (hlt : k < (x :: xs).length) :
    (x :: xs)[k] = xs[k - 1]'(by simp at hlt; omega) := by
  cases k with
  | zero => omega
  | succ j => rfl

private lemma countP_eq_card_filter {α : Type*} (p : α → Bool) (xs : List α) :
    xs.countP p = ((Finset.univ : Finset (Fin xs.length)).filter (fun j => p xs[j.val] = true)).card := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.countP_cons, ih]
    let U := (Finset.univ : Finset (Fin (ys.length + 1))).filter
      (fun j => p (y :: ys)[j.val] = true)
    let U0 := U.filter (fun j => j.val = 0)
    let U1 := U.filter (fun j => j.val ≠ 0)
    have hu : U.card = U0.card + U1.card :=
      (Finset.card_filter_add_card_filter_not (s := U) (fun j => j.val = 0)).symm
    have hU1 : U1.card = ((Finset.univ : Finset (Fin ys.length)).filter
        (fun j => p ys[j.val] = true)).card := by
      refine Finset.card_bij
        (fun j hj => ⟨j.val - 1, by
          simp only [U1, U, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have := j.isLt; omega⟩)
        ?_ ?_ ?_
      · intro j hj
        simp only [U1, U, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hpos : 0 < j.val := Nat.pos_of_ne_zero hj.2
        have hget := list_getElem_cons_pos y ys hpos j.isLt
        have h1 := hj.1
        rwa [hget] at h1
      · intro j1 hj1 j2 hj2 heq
        simp only [U1, U, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        have hval : j1.val - 1 = j2.val - 1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ?_, ?_⟩
        · simp only [U1, U, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hj, by omega⟩
        · apply Fin.ext; simp
    have hU0 : U0.card = if p y = true then 1 else 0 := by
      by_cases hy : p y = true
      · rw [if_pos hy]
        have heq : U0 = {⟨0, Nat.zero_lt_succ _⟩} := by
          ext j
          simp only [U0, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; exact Fin.ext h.2
          · intro h; subst h; exact ⟨hy, rfl⟩
        rw [heq]; simp
      · rw [if_neg hy]
        have heq : U0 = ∅ := by
          ext j
          simp only [U0, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          rintro ⟨h1, h0⟩
          have : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
          subst this
          exact hy h1
        rw [heq]; simp
    change _ = U.card
    rw [hu, hU0, hU1]
    cases p y
    · simp
    · simp
      omega

private lemma invCount_eq_card_pairs {α : Type*} (key : α → ℕ) (l : List α) :
    invCount key l =
      ((Finset.univ : Finset (Fin l.length × Fin l.length)).filter
        (fun p => p.1 < p.2 ∧ key l[p.2.val] < key l[p.1.val])).card := by
  induction l with
  | nil =>
    simp [invCount]
  | cons x xs ih =>
    simp only [invCount, ih]
    let S := (Finset.univ : Finset (Fin (xs.length + 1) × Fin (xs.length + 1))).filter
      (fun p => p.1 < p.2 ∧ key (x :: xs)[p.2.val] < key (x :: xs)[p.1.val])
    let S0 := S.filter (fun p => p.1.val = 0)
    let S1 := S.filter (fun p => p.1.val ≠ 0)
    have hsplit : S.card = S0.card + S1.card :=
      (Finset.card_filter_add_card_filter_not (s := S) (fun p => p.1.val = 0)).symm
    have hS0 : S0.card = xs.countP (fun y => decide (key y < key x)) := by
      rw [countP_eq_card_filter]
      refine Finset.card_bij
        (fun p hp => ⟨p.2.val - 1, by
          simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have h1 : p.1.val < p.2.val := hp.1.1
          have h2 : p.2.val < xs.length + 1 := p.2.isLt
          omega⟩)
        ?_ ?_ ?_
      · intro p hp
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hp ⊢
        have h1 : p.1.val < p.2.val := hp.1.1
        have h0 : p.1.val = 0 := hp.2
        have hget2 := list_getElem_cons_pos x xs (by omega) p.2.isLt
        have hget1 : (x :: xs)[p.1.val] = x := by simp [h0]
        have hlt := hp.1.2
        rwa [hget2, hget1] at hlt
      · intro p1 hp1 p2 hp2 heq
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hval : p1.2.val - 1 = p2.2.val - 1 := congrArg Fin.val heq
        have h1 : p1.1.val < p1.2.val := hp1.1.1
        have h2 : p2.1.val < p2.2.val := hp2.1.1
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj
        refine ⟨(⟨0, Nat.zero_lt_succ _⟩, ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩), ?_, ?_⟩
        · simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨Nat.zero_lt_succ _, hj⟩, trivial⟩
        · apply Fin.ext; simp
    have hS1 : S1.card = ((Finset.univ : Finset (Fin xs.length × Fin xs.length)).filter
        (fun p => p.1 < p.2 ∧ key xs[p.2.val] < key xs[p.1.val])).card := by
      refine Finset.card_bij
        (fun p hp =>
          (⟨p.1.val - 1, by
            simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have := p.1.isLt; omega⟩,
           ⟨p.2.val - 1, by
            simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have := p.2.isLt; omega⟩))
        ?_ ?_ ?_
      · intro p hp
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hlt : p.1.val < p.2.val := hp.1.1
        have hne : p.1.val ≠ 0 := hp.2
        have hget1 := list_getElem_cons_pos x xs (Nat.pos_of_ne_zero hne) p.1.isLt
        have hget2 := list_getElem_cons_pos x xs (by omega) p.2.isLt
        have hk := hp.1.2
        rw [hget1, hget2] at hk
        exact ⟨by simp only [Fin.lt_def]; omega, hk⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have h1 : p1.1.val - 1 = p2.1.val - 1 := congrArg (fun q => q.1.val) heq
        have h2 : p1.2.val - 1 = p2.2.val - 1 := congrArg (fun q => q.2.val) heq
        have hlt1 : p1.1.val < p1.2.val := hp1.1.1
        have hlt2 : p2.1.val < p2.2.val := hp2.1.1
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩,
                ⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩), ?_, ?_⟩
        · simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨Nat.succ_lt_succ hp.1, hp.2⟩, by omega⟩
        · exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
    change _ = S.card
    rw [hsplit, hS0, hS1]

private lemma invCount_reverse_sub {α : Type*} (key : α → ℕ) (M : ℕ) (l : List α)
    (hM : ∀ x ∈ l, key x ≤ M) :
    invCount (fun x => M - key x) l.reverse = invCount key l := by
  rw [invCount_eq_card_pairs, invCount_eq_card_pairs]
  have hlen : l.reverse.length = l.length := List.length_reverse
  refine Finset.card_bij
    (fun p _ => (⟨l.length - 1 - p.2.val, by have := p.2.isLt; omega⟩,
                 ⟨l.length - 1 - p.1.val, by have := p.1.isLt; omega⟩))
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hlt : p.1.val < p.2.val := hp.1
    have h2lt : p.2.val < l.reverse.length := p.2.isLt
    have h1lt : p.1.val < l.reverse.length := p.1.isLt
    have hget1 : l.reverse[p.1.val] = l[l.length - 1 - p.1.val] := List.getElem_reverse ..
    have hget2 : l.reverse[p.2.val] = l[l.length - 1 - p.2.val] := List.getElem_reverse ..
    have hk := hp.2
    rw [hget1, hget2] at hk
    have hm1 : key l[l.length - 1 - p.1.val] ≤ M := hM _ (List.getElem_mem _)
    have hm2 : key l[l.length - 1 - p.2.val] ≤ M := hM _ (List.getElem_mem _)
    exact ⟨by simp only [Fin.lt_def]; omega, by omega⟩
  · intro p1 hp1 p2 hp2 heq
    have h1 : l.length - 1 - p1.2.val = l.length - 1 - p2.2.val := congrArg (fun q => q.1.val) heq
    have h2 : l.length - 1 - p1.1.val = l.length - 1 - p2.1.val := congrArg (fun q => q.2.val) heq
    have := p1.1.isLt; have := p1.2.isLt; have := p2.1.isLt; have := p2.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hq1 : q.1.val < l.length := q.1.isLt
    have hq2 : q.2.val < l.length := q.2.isLt
    have hlt : q.1.val < q.2.val := hq.1
    refine ⟨(⟨l.length - 1 - q.2.val, by omega⟩, ⟨l.length - 1 - q.1.val, by omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hget1 : l.reverse[l.length - 1 - q.2.val] = l[q.2.val] := by
        rw [List.getElem_reverse]
        congr 1; omega
      have hget2 : l.reverse[l.length - 1 - q.1.val] = l[q.1.val] := by
        rw [List.getElem_reverse]
        congr 1; omega
      have hm1 : key l[q.1.val] ≤ M := hM _ (List.getElem_mem _)
      have hm2 : key l[q.2.val] ≤ M := hM _ (List.getElem_mem _)
      refine ⟨by simp only [Fin.lt_def]; omega, ?_⟩
      rw [hget1, hget2]
      omega
    · exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))

lemma inv_symm {α : Type*} [DecidableEq α] {l r : List α}
    (hnd : l.Nodup) (hperm : l.Perm r) : inv l r = inv r l := by
  unfold inv
  rw [invCount_eq_card_pairs, invCount_eq_card_pairs]
  have hndr : r.Nodup := hperm.nodup_iff.mp hnd
  have hlen : l.length = r.length := hperm.length_eq
  have hidx_lt (j : Fin l.length) : r.idxOf l[j.val] < r.length :=
    List.idxOf_lt_length_of_mem (hperm.subset (List.getElem_mem j.isLt))
  have hidx_r_lt (j : Fin r.length) : l.idxOf r[j.val] < l.length :=
    List.idxOf_lt_length_of_mem (hperm.symm.subset (List.getElem_mem j.isLt))
  refine Finset.card_bij
    (fun p _ => (⟨r.idxOf l[p.2.val], hidx_lt p.2⟩, ⟨r.idxOf l[p.1.val], hidx_lt p.1⟩))
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.2, ?_⟩
    have hg1 : r[r.idxOf l[p.1.val]]'(hidx_lt p.1) = l[p.1.val] := List.getElem_idxOf (hidx_lt p.1)
    have hg2 : r[r.idxOf l[p.2.val]]'(hidx_lt p.2) = l[p.2.val] := List.getElem_idxOf (hidx_lt p.2)
    rw [hg1, hg2, List.Nodup.idxOf_getElem hnd, List.Nodup.idxOf_getElem hnd]
    exact hp.1
  · intro p1 _ p2 _ heq
    have h1 : r.idxOf l[p1.2.val] = r.idxOf l[p2.2.val] := congrArg (fun q => q.1.val) heq
    have h2 : r.idxOf l[p1.1.val] = r.idxOf l[p2.1.val] := congrArg (fun q => q.2.val) heq
    have he1 : l[p1.1.val] = l[p2.1.val] := by
      have a := List.getElem_idxOf (hidx_lt p1.1)
      have b := List.getElem_idxOf (hidx_lt p2.1)
      rw [← a, ← b]; congr 1
    have he2 : l[p1.2.val] = l[p2.2.val] := by
      have a := List.getElem_idxOf (hidx_lt p1.2)
      have b := List.getElem_idxOf (hidx_lt p2.2)
      rw [← a, ← b]; congr 1
    exact Prod.ext
      (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp he1))
      (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp he2))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(⟨l.idxOf r[q.2.val], hidx_r_lt q.2⟩, ⟨l.idxOf r[q.1.val], hidx_r_lt q.1⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hg1 : l[l.idxOf r[q.1.val]]'(hidx_r_lt q.1) = r[q.1.val] := List.getElem_idxOf (hidx_r_lt q.1)
      have hg2 : l[l.idxOf r[q.2.val]]'(hidx_r_lt q.2) = r[q.2.val] := List.getElem_idxOf (hidx_r_lt q.2)
      refine ⟨hq.2, ?_⟩
      rw [hg1, hg2, List.Nodup.idxOf_getElem hndr, List.Nodup.idxOf_getElem hndr]
      exact hq.1
    · have hg1 : l[l.idxOf r[q.1.val]]'(hidx_r_lt q.1) = r[q.1.val] := List.getElem_idxOf (hidx_r_lt q.1)
      have hg2 : l[l.idxOf r[q.2.val]]'(hidx_r_lt q.2) = r[q.2.val] := List.getElem_idxOf (hidx_r_lt q.2)
      exact Prod.ext
        (Fin.ext (by simp [hg1, List.Nodup.idxOf_getElem hndr]))
        (Fin.ext (by simp [hg2, List.Nodup.idxOf_getElem hndr]))

lemma inv_reverse {α : Type*} [DecidableEq α] {l r : List α}
    (hnd : l.Nodup) (hperm : l.Perm r) : inv l.reverse r.reverse = inv l r := by
  unfold inv
  have hndr : r.Nodup := hperm.nodup_iff.mp hnd
  have hcongr : ∀ x ∈ l.reverse, r.reverse.idxOf x = r.length - 1 - r.idxOf x := by
    intro x hx
    have hxr : x ∈ r := hperm.subset (List.mem_reverse.mp hx)
    have hlt : r.idxOf x < r.length := List.idxOf_lt_length_of_mem hxr
    have hget : r.reverse[r.length - 1 - r.idxOf x]'(by simp; omega) = x := by
      rw [List.getElem_reverse]
      have : r.length - 1 - (r.length - 1 - r.idxOf x) = r.idxOf x := by omega
      simp [this, List.getElem_idxOf hlt]
    have hndrev : r.reverse.Nodup := List.nodup_reverse.mpr hndr
    have := List.Nodup.idxOf_getElem hndrev (r.length - 1 - r.idxOf x) (by simp; omega)
    rwa [hget] at this
  rw [invCount_congr hcongr]
  exact invCount_reverse_sub (fun x => r.idxOf x) (r.length - 1) l (fun x hx => by
    have := List.idxOf_lt_length_of_mem (hperm.subset hx); omega)

lemma inv_le_choose {α : Type*} [DecidableEq α] (l r : List α) :
    inv l r ≤ l.length * (l.length - 1) / 2 := by
  unfold inv
  induction l with
  | nil => simp [invCount]
  | cons x xs ih =>
    simp only [invCount, List.length_cons]
    have hcp : xs.countP (fun y => decide (r.idxOf y < r.idxOf x)) ≤ xs.length :=
      List.countP_le_length
    have heq : (xs.length + 1) * xs.length / 2 = xs.length + xs.length * (xs.length - 1) / 2 := by
      cases hk : xs.length with
      | zero => simp
      | succ k =>
        have h1 : (k + 1) * k = 2 * ((k + 1) * k / 2) := by
          rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
          · subst ht
            rw [show (t + t + 1) * (t + t) = 2 * ((t + t + 1) * t) by ring,
              Nat.mul_div_cancel_left _ (by omega)]
          · subst ht
            rw [show (2 * t + 1 + 1) * (2 * t + 1) = 2 * ((t + 1) * (2 * t + 1)) by ring,
              Nat.mul_div_cancel_left _ (by omega)]
        have h2 : (k + 1 + 1) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by ring
        rw [show k + 1 - 1 = k by omega, h2, h1,
          show 2 * (k + 1) + 2 * ((k + 1) * k / 2) = 2 * (k + 1 + (k + 1) * k / 2) by ring,
          Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    rw [show xs.length + 1 - 1 = xs.length by omega, heq]
    omega

/-! ### Part 2: Exact-inversion two-ended cocktail sort on `List α` -/

section ListWalk

variable {α : Type*}

private inductive Walk : List α → List α → ℕ → Prop where
  | stay (x : List α) : Walk x x 0
  | turn (x : List α) (n : ℕ) : Walk x (x.rotate n) n
  | back (x : List α) (n : ℕ) : Walk (x.rotate n) x n
  | swap (a b : α) (t : List α) : Walk (a :: b :: t) (b :: a :: t) 1
  | chain {x y z : List α} {n k : ℕ} : Walk x y n → Walk y z k → Walk x z (n + k)

private def WalkLe (x y : List α) (k : ℕ) : Prop :=
  ∃ c ≤ k, Walk x y c

private lemma Walk.symm {x y : List α} {n : ℕ} (h : Walk x y n) : Walk y x n := by
  induction h with
  | stay x => exact .stay x
  | turn x n => exact .back x n
  | back x n => exact .turn x n
  | swap a b t => exact .swap b a t
  | chain _ _ u v => rw [Nat.add_comm]; exact v.chain u

private lemma Walk.left (a : α) (l : List α) : Walk (a :: l) (l ++ [a]) 1 := by
  simpa [List.rotate_cons_succ] using Walk.turn (a :: l) 1

private lemma WalkLe.mono {x y : List α} {k1 k2 : ℕ} (h : WalkLe x y k1) (hle : k1 ≤ k2) :
    WalkLe x y k2 := by
  obtain ⟨c, hc, hw⟩ := h
  exact ⟨c, le_trans hc hle, hw⟩

private lemma WalkLe.of_walk {x y : List α} {k : ℕ} (h : Walk x y k) : WalkLe x y k :=
  ⟨k, le_rfl, h⟩

private lemma WalkLe.symm {x y : List α} {k : ℕ} (h : WalkLe x y k) : WalkLe y x k := by
  obtain ⟨c, hc, hw⟩ := h
  exact ⟨c, hc, hw.symm⟩

private lemma WalkLe.chain {x y z : List α} {k1 k2 : ℕ}
    (h1 : WalkLe x y k1) (h2 : WalkLe y z k2) : WalkLe x z (k1 + k2) := by
  obtain ⟨c1, hc1, hw1⟩ := h1
  obtain ⟨c2, hc2, hw2⟩ := h2
  exact ⟨c1 + c2, Nat.add_le_add hc1 hc2, hw1.chain hw2⟩

private lemma Walk.length_eq {x y : List α} {n : ℕ} (h : Walk x y n) : x.length = y.length := by
  induction h with
  | stay _ => rfl
  | turn _ _ => simp
  | back _ _ => simp
  | swap _ _ _ => simp
  | chain _ _ ih1 ih2 => exact ih1.trans ih2

private def flip (x : List α) : List α :=
  match x with
  | a :: b :: t => b :: a :: t.reverse
  | _ => x

private lemma flip_flip (x : List α) : flip (flip x) = x := by
  match x with
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => simp [flip]

private lemma flip_rotate_one {x : List α} (hx : 2 ≤ x.length) :
    (flip (x.rotate 1)).rotate 1 = flip x := by
  match x with
  | [] => simp at hx
  | [_] => simp at hx
  | [a, b] => simp [flip]
  | a :: b :: c :: t => simp [flip, List.rotate_cons_succ]

private lemma flip_rotate_cancel {x : List α} (hx : 2 ≤ x.length) (k : ℕ) :
    (flip (x.rotate k)).rotate k = flip x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrot : 2 ≤ (x.rotate k).length := by simpa using hx
    have h1 := flip_rotate_one hrot
    rw [show x.rotate (k + 1) = (x.rotate k).rotate 1 by rw [List.rotate_rotate]]
    rw [show k + 1 = 1 + k by omega, ← List.rotate_rotate, h1, ih]

private lemma Walk.flip_walk {x y : List α} {n : ℕ} (h : Walk x y n) (hx : 2 ≤ x.length) :
    Walk (flip x) (flip y) n := by
  induction h with
  | stay x => exact .stay (flip x)
  | turn x k =>
    have heq := flip_rotate_cancel hx k
    rw [← heq]
    exact .back (flip (x.rotate k)) k
  | back x k =>
    have hx' : 2 ≤ x.length := by simpa using hx
    have heq := flip_rotate_cancel hx' k
    rw [← heq]
    exact .turn (flip (x.rotate k)) k
  | swap a b t =>
    simpa [flip] using Walk.swap b a t.reverse
  | chain h1 _ ih1 ih2 =>
    exact (ih1 hx).chain (ih2 (h1.length_eq ▸ hx))

private lemma WalkLe.flip_walk {x y : List α} {k : ℕ} (h : WalkLe x y k) (hx : 2 ≤ x.length) :
    WalkLe (flip x) (flip y) k := by
  obtain ⟨c, hc, hw⟩ := h
  exact ⟨c, hc, hw.flip_walk hx⟩

private lemma flip_append_rotate {l t : List α} (hl : 2 ≤ l.length) :
    flip ((l ++ t).rotate (l.length - 2)) = l.reverse ++ t.reverse := by
  have hsplit : ∃ p a b, l = p ++ [a, b] := by
    induction l using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton l1 b _ =>
      induction l1 using List.reverseRecOn with
      | nil => simp at hl
      | append_singleton p a _ =>
        exact ⟨p, a, b, by simp [List.append_assoc]⟩
  obtain ⟨p, a, b, rfl⟩ := hsplit
  have hlen : (p ++ [a, b]).length - 2 = p.length := by simp
  rw [hlen, List.append_assoc, List.rotate_append_length_eq]
  simp [flip]

private lemma sweepRight (b : α) (q t : List α) :
    Walk (b :: (q ++ t)) (b :: (t ++ q)) (2 * q.length) := by
  induction q generalizing t with
  | nil => simpa using Walk.stay (b :: t)
  | cons c q ih =>
    have h := (Walk.swap b c (q ++ t)).chain (Walk.left c (b :: (q ++ t)))
    simp only [List.cons_append, List.append_assoc] at h
    simpa [List.append_assoc, Nat.mul_succ, Nat.add_comm] using h.chain (ih (t ++ [c]))

private lemma sweepLeft (a : α) (u t : List α) :
    Walk (a :: (t ++ u)) (a :: (u ++ t)) (2 * u.length) :=
  (sweepRight a u t).symm

private lemma list_cons_split (c : α) (q' : List α) : ∃ q1 d, c :: q' = q1 ++ [d] := by
  induction q' generalizing c with
  | nil => exact ⟨[], c, rfl⟩
  | cons e rest ih =>
    obtain ⟨q1, d, hd⟩ := ih e
    exact ⟨c :: q1, d, by simp [hd]⟩

private lemma bubbleRight_exact (b : α) (p q t : List α) (hpos : 1 ≤ p.length + q.length) :
    WalkLe ((p ++ b :: q) ++ t) (((p ++ q) ++ b :: t).rotate (p.length + q.length - 1))
      ((p.length + q.length - 1) + q.length) := by
  cases q with
  | nil =>
    have hp : 1 ≤ p.length := by simpa using hpos
    have hrot : Walk ((p ++ [b]) ++ t) (((p ++ [b]) ++ t).rotate (p.length - 1)) (p.length - 1) :=
      Walk.turn _ _
    refine ⟨p.length - 1, by simp, ?_⟩
    simpa [List.append_assoc] using hrot
  | cons c q' =>
    obtain ⟨q1, d, hqd⟩ := list_cons_split c q'
    have h1 : Walk ((p ++ b :: (q1 ++ [d])) ++ t) (b :: (q1 ++ (d :: (t ++ p)))) p.length := by
      have hr := Walk.turn (p ++ (b :: q1 ++ (d :: t))) p.length
      rw [List.rotate_append_length_eq] at hr
      simpa [List.append_assoc] using hr
    have h2 : Walk (b :: (q1 ++ (d :: (t ++ p)))) (b :: ((d :: (t ++ p)) ++ q1)) (2 * q1.length) :=
      sweepRight b q1 (d :: (t ++ p))
    have h3 : Walk (b :: (d :: ((t ++ p) ++ q1))) (d :: (b :: ((t ++ p) ++ q1))) 1 :=
      Walk.swap b d ((t ++ p) ++ q1)
    have h123 : Walk ((p ++ b :: (q1 ++ [d])) ++ t) (d :: (b :: ((t ++ p) ++ q1)))
        (p.length + 2 * q1.length + 1) := by
      have h12 := h1.chain h2
      simp only [List.cons_append, List.append_assoc] at h12 h3 ⊢
      exact h12.chain h3
    have htarget : (((p ++ (q1 ++ [d])) ++ b :: t).rotate (p.length + (q1 ++ [d]).length - 1)) =
        d :: (b :: ((t ++ p) ++ q1)) := by
      have hlen : p.length + (q1 ++ [d]).length - 1 = (p ++ q1).length := by simp
      rw [hlen]
      have heq : (p ++ (q1 ++ [d])) ++ b :: t = (p ++ q1) ++ (d :: b :: t) := by
        simp [List.append_assoc]
      rw [heq, List.rotate_append_length_eq]
      simp [List.append_assoc]
    have hlen_q : (c :: q').length = q1.length + 1 := by rw [hqd]; simp
    refine ⟨p.length + 2 * q1.length + 1, by omega, ?_⟩
    rw [hqd, htarget]
    exact h123

private lemma bubbleLeft_exact (a : α) (u v t : List α) :
    WalkLe (((u ++ a :: v) ++ t).rotate (u.length + v.length)) (a :: ((u ++ v) ++ t))
      ((u.length + v.length) + u.length) := by
  have hrot1 : (((u ++ a :: v) ++ t).rotate (u.length + v.length)) =
      (((a :: (v ++ t ++ u))).rotate v.length) := by
    have heq : (u ++ a :: v) ++ t = u ++ (a :: (v ++ t)) := by simp [List.append_assoc]
    rw [heq, ← List.rotate_rotate, List.rotate_append_length_eq]
    simp [List.append_assoc]
  have h1 : Walk (((a :: (v ++ t ++ u))).rotate v.length) (a :: ((v ++ t) ++ u)) v.length :=
    Walk.back (a :: ((v ++ t) ++ u)) v.length
  have h2 : Walk (a :: ((v ++ t) ++ u)) (a :: (u ++ (v ++ t))) (2 * u.length) :=
    sweepLeft a u (v ++ t)
  refine ⟨v.length + 2 * u.length, by omega, ?_⟩
  rw [hrot1]
  simpa [List.append_assoc] using h1.chain h2

private lemma extract_ends_exact (key : α → ℕ) {l : List α} {a b : α} {m : List α} {t : List α}
    (hperm : l.Perm (a :: m ++ [b]))
    (hsorted : (a :: m ++ [b]).Pairwise (fun x y => key x < key y)) :
    ∃ m0 : List α, m0.Perm m ∧
      invCount key l = invCount key m0 + (invCount key l - invCount key m0) ∧
      WalkLe (l ++ t) ((a :: m0 ++ [b]) ++ t)
        (2 * m.length + (invCount key l - invCount key m0)) := by
  have hb_mem : b ∈ l := hperm.symm.subset (by simp)
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hb_mem
  have hpq_perm : (p ++ q).Perm (a :: m) := by
    have h1 : (p ++ b :: q).Perm (b :: (p ++ q)) := List.perm_middle
    have h2 : (a :: m ++ [b]).Perm (b :: (a :: m)) := by
      simpa using List.perm_append_singleton b (a :: m)
    exact (h1.symm.trans (hperm.trans h2)).cons_inv
  have ha_mem : a ∈ p ++ q := hpq_perm.symm.subset (by simp)
  obtain ⟨u, v, huv⟩ := List.append_of_mem ha_mem
  have hm0_perm : (u ++ v).Perm m := by
    have h1 : (u ++ a :: v).Perm (a :: (u ++ v)) := List.perm_middle
    exact (h1.symm.trans (huv ▸ hpq_perm)).cons_inv
  have hmax : ∀ x ∈ p ++ q, key x < key b := by
    intro x hx
    have hxm : x ∈ a :: m := hpq_perm.subset hx
    have hpw := List.pairwise_append.mp hsorted
    exact hpw.2.2 x hxm b (by simp)
  have hmin : ∀ x ∈ u ++ v, key a < key x := by
    intro x hx
    have hxm : x ∈ m := hm0_perm.subset hx
    have hpw1 := (List.pairwise_append.mp hsorted).1
    exact (List.pairwise_cons.mp hpw1).1 x hxm
  have hinv1 := invCount_append_max key p q b hmax
  have hinv2 := invCount_append_min key u v a hmin
  rw [huv] at hinv1
  have hinv_eq : invCount key (p ++ b :: q) = invCount key (u ++ v) + (q.length + u.length) := by
    omega
  have hlen_pq : p.length + q.length = m.length + 1 := by
    have := hpq_perm.length_eq; simp at this; omega
  have hlen_uv : u.length + v.length = m.length := by
    have := hm0_perm.length_eq; simp at this; omega
  have hright := bubbleRight_exact b p q t (by omega)
  have hleft := bubbleLeft_exact a u v (b :: t)
  rw [hlen_pq, show m.length + 1 - 1 = m.length by omega] at hright
  rw [hlen_uv] at hleft
  rw [huv] at hright
  have hcomb : WalkLe ((p ++ b :: q) ++ t) ((a :: (u ++ v) ++ [b]) ++ t)
      ((m.length + q.length) + (m.length + u.length)) := by
    simpa [List.append_assoc] using hright.chain hleft
  refine ⟨u ++ v, hm0_perm, by omega, ?_⟩
  exact hcomb.mono (by omega)

private def offset (s : ℕ) : ℕ := (s - 2) / 2
private def rotCost (s : ℕ) : ℕ := s * (s - 1) / 2 - 1

private lemma genSnake_exact (key : α → ℕ) (l r t : List α)
    (hl : 2 ≤ l.length) (hperm : l.Perm r)
    (hsorted : r.Pairwise (fun x y => key x < key y)) :
    WalkLe (l ++ t) ((r ++ t).rotate (offset l.length)) (rotCost l.length + invCount key l) := by
  have hlen_r : 2 ≤ r.length := by rw [← hperm.length_eq]; exact hl
  induction r using List.bidirectionalRec generalizing l t with
  | nil => simp at hlen_r
  | singleton x => simp at hlen_r
  | cons_append a m b ih =>
    have hlen_l : l.length = m.length + 2 := by
      have := hperm.length_eq; simp at this; omega
    have hsorted' : (a :: m ++ [b]).Pairwise (fun x y => key x < key y) := by
      simpa [List.cons_append] using hsorted
    obtain ⟨m0, hm0_perm, hinv_split, hstep⟩ :=
      extract_ends_exact key (t := t) (by simpa [List.cons_append] using hperm) hsorted'
    by_cases h2 : 2 ≤ m.length
    · have hlen_m0 : m0.length = m.length := hm0_perm.length_eq
      have hsorted_m : m.Pairwise (fun x y => key x < key y) :=
        (List.pairwise_cons.mp (List.pairwise_append.mp hsorted').1).2
      have hleft : WalkLe ((a :: m0 ++ [b]) ++ t) (m0 ++ (b :: t ++ [a])) 1 := by
        refine WalkLe.of_walk ?_
        simpa [List.cons_append, List.append_assoc] using Walk.left a (m0 ++ (b :: t))
      have hih := ih m0 (b :: t ++ [a]) (by omega) hm0_perm hsorted_m (by omega)
      have hcomb := (hstep.chain hleft).chain hih
      have hoff : offset l.length = offset m0.length + 1 := by unfold offset; omega
      have hrc : (2 * m.length + 1) + rotCost m0.length = rotCost l.length := by
        unfold rotCost
        rw [hlen_l, hlen_m0, show m.length + 2 - 1 = m.length + 1 by omega]
        have heven : ∀ k : ℕ, 2 ∣ k * (k - 1) := by
          intro k
          rcases Nat.even_or_odd k with ⟨u, hu⟩ | ⟨u, hu⟩
          · refine ⟨u * (k - 1), ?_⟩; rw [hu]; ring
          · refine ⟨k * u, ?_⟩; rw [show k - 1 = 2 * u by omega]; ring
        have h1 : 2 * (m.length * (m.length - 1) / 2) = m.length * (m.length - 1) :=
          Nat.mul_div_cancel' (heven m.length)
        have h2' : 2 * ((m.length + 2) * (m.length + 1) / 2) = (m.length + 2) * (m.length + 1) :=
          Nat.mul_div_cancel' (heven (m.length + 2))
        have hge1 : 1 ≤ m.length * (m.length - 1) / 2 := by
          have : 2 ≤ m.length * (m.length - 1) := by
            have : 1 ≤ m.length - 1 := by omega
            nlinarith
          omega
        have hge2 : 1 ≤ (m.length + 2) * (m.length + 1) / 2 := by
          have : 2 ≤ (m.length + 2) * (m.length + 1) := by nlinarith
          omega
        have hsq : (m.length + 2) * (m.length + 1) = m.length * (m.length - 1) + 4 * m.length + 2 := by
          zify [show 1 ≤ m.length by omega]; ring
        omega
      have hrot : (m ++ (b :: t ++ [a])).rotate (offset m0.length) =
          (((a :: (m ++ [b])) ++ t).rotate (offset l.length)) := by
        rw [hoff, hlen_m0, show offset m.length + 1 = 1 + offset m.length by omega,
          ← List.rotate_rotate]
        congr 1
        simp [List.rotate_cons_succ, List.append_assoc]
      rw [hrot] at hcomb
      exact hcomb.mono (by omega)
    · match m with
      | [] =>
        have hlen2 : l.length = 2 := by omega
        have hm0_nil : m0 = [] := List.eq_nil_of_length_eq_zero (by simpa using hm0_perm.length_eq)
        subst hm0_nil
        simp only [invCount, List.length_nil, Nat.mul_zero, Nat.sub_zero] at hstep
        simpa [hlen2, offset, rotCost] using hstep
      | [z] =>
        have hlen3 : l.length = 3 := by omega
        have hm0_eq : m0 = [z] := List.perm_singleton.mp hm0_perm
        subst hm0_eq
        simp only [invCount, List.countP_nil, Nat.add_zero, List.length_singleton,
          Nat.sub_zero] at hstep
        simpa [hlen3, offset, rotCost] using hstep
      | _ :: _ :: _ => simp at h2

private lemma genSnake_idxOf [DecidableEq α] (l r t : List α)
    (hl : 2 ≤ l.length) (hnd : l.Nodup) (hperm : l.Perm r) :
    WalkLe (l ++ t) ((r ++ t).rotate (offset l.length)) (rotCost l.length + inv l r) := by
  have hndr : r.Nodup := hperm.nodup_iff.mp hnd
  have hsorted : r.Pairwise (fun x y => r.idxOf x < r.idxOf y) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.Nodup.idxOf_getElem hndr i hi, List.Nodup.idxOf_getElem hndr j hj]
    exact hij
  exact genSnake_exact (fun x => r.idxOf x) l r t hl hperm hsorted

private lemma genSnakeRight_idxOf [DecidableEq α] (l r t : List α)
    (hl : 2 ≤ l.length) (hnd : l.Nodup) (hperm : l.Perm r) :
    WalkLe ((l ++ t).rotate (l.length - 2)) ((r ++ t).rotate (l.length - 2 - offset l.length))
      (rotCost l.length + inv l r) := by
  have hl' : 2 ≤ l.reverse.length := by simpa using hl
  have hnd' : l.reverse.Nodup := List.nodup_reverse.mpr hnd
  have hperm' : l.reverse.Perm r.reverse :=
    (List.reverse_perm l).trans (hperm.trans (List.reverse_perm r).symm)
  have h := (genSnake_idxOf l.reverse r.reverse t.reverse hl' hnd' hperm').flip_walk
    (by simp; omega)
  have hstart : flip (l.reverse ++ t.reverse) = (l ++ t).rotate (l.length - 2) := by
    rw [← flip_append_rotate hl, flip_flip]
  have hrlen : r.length = l.length := hperm.length_eq.symm
  have hoff_le : offset l.length ≤ l.length - 2 := by unfold offset; omega
  have hend : flip ((r.reverse ++ t.reverse).rotate (offset l.reverse.length)) =
      (r ++ t).rotate (l.length - 2 - offset l.length) := by
    apply List.rotate_injective (offset l.length)
    have h1 := flip_rotate_cancel (x := r.reverse ++ t.reverse) (by simp; omega) (offset l.length)
    simp only [List.length_reverse] at h1 ⊢
    rw [h1, ← flip_append_rotate (hrlen.symm ▸ hl), flip_flip, hrlen, List.rotate_rotate,
      Nat.sub_add_cancel hoff_le]
  rw [hstart, hend, List.length_reverse, inv_reverse hnd hperm] at h
  exact h

private lemma rotCost_two_split (i j : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    rotCost i + 2 + rotCost j = i * (i - 1) / 2 + j * (j - 1) / 2 := by
  unfold rotCost
  have h1 : 1 ≤ i * (i - 1) / 2 := by
    have : 2 ≤ i * (i - 1) := by
      have : 1 ≤ i - 1 := by omega
      nlinarith
    omega
  have h2 : 1 ≤ j * (j - 1) / 2 := by
    have : 2 ≤ j * (j - 1) := by
      have : 1 ≤ j - 1 := by omega
      nlinarith
    omega
  omega

private lemma walk_A1_to_B0 [DecidableEq α] (l1 l2 r1 r2 : List α)
    (h1 : 2 ≤ l1.length) (h2 : 2 ≤ l2.length)
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (hp1 : l1.Perm r1) (hp2 : l2.Perm r2) :
    WalkLe ((l1 ++ l2).rotate (l1.length - 2 - offset l1.length))
           ((r1 ++ r2).rotate (l1.length + offset l2.length))
           (inv l1 r1 + inv l2 r2 + l1.length * (l1.length - 1) / 2 + l2.length * (l2.length - 1) / 2) := by
  have w1 := (genSnakeRight_idxOf r1 l1 l2 (hp1.length_eq ▸ h1)
    (hp1.nodup_iff.mp hnd1) hp1.symm).symm
  rw [hp1.length_eq.symm, inv_symm (hp1.nodup_iff.mp hnd1) hp1.symm] at w1
  have w2 : WalkLe ((r1 ++ l2).rotate (l1.length - 2)) (l2 ++ r1) 2 := by
    refine WalkLe.of_walk ?_
    have heq : ((r1 ++ l2).rotate (l1.length - 2)).rotate 2 = l2 ++ r1 := by
      rw [List.rotate_rotate, Nat.sub_add_cancel h1, hp1.length_eq, List.rotate_append_length_eq]
    rw [← heq]
    exact Walk.turn _ 2
  have w3 := genSnake_idxOf l2 r2 r1 h2 hnd2 hp2
  have hend : (r2 ++ r1).rotate (offset l2.length) = (r1 ++ r2).rotate (l1.length + offset l2.length) := by
    rw [← List.rotate_rotate, hp1.length_eq, List.rotate_append_length_eq]
  rw [hend] at w3
  have hall := (w1.chain w2).chain w3
  have hrc := rotCost_two_split l1.length l2.length h1 h2
  exact hall.mono (by omega)

private lemma walk_A0_to_B1 [DecidableEq α] (l1 l2 r1 r2 : List α)
    (h1 : 2 ≤ l1.length) (h2 : 2 ≤ l2.length)
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (hp1 : l1.Perm r1) (hp2 : l2.Perm r2) :
    WalkLe ((l1 ++ l2).rotate (offset l1.length))
           ((r1 ++ r2).rotate (l1.length + (l2.length - 2 - offset l2.length)))
           (inv l1 r1 + inv l2 r2 + l1.length * (l1.length - 1) / 2 + l2.length * (l2.length - 1) / 2) := by
  have w1 := (genSnake_idxOf r1 l1 l2 (hp1.length_eq ▸ h1)
    (hp1.nodup_iff.mp hnd1) hp1.symm).symm
  rw [hp1.length_eq.symm, inv_symm (hp1.nodup_iff.mp hnd1) hp1.symm] at w1
  have w2 : WalkLe (r1 ++ l2) ((l2 ++ r1).rotate (l2.length - 2)) 2 := by
    refine WalkLe.of_walk ?_
    have heq : ((l2 ++ r1).rotate (l2.length - 2)).rotate 2 = r1 ++ l2 := by
      rw [List.rotate_rotate, Nat.sub_add_cancel h2, List.rotate_append_length_eq]
    rw [← heq]
    exact Walk.back _ 2
  have w3 := genSnakeRight_idxOf l2 r2 r1 h2 hnd2 hp2
  have hend : (r2 ++ r1).rotate (l2.length - 2 - offset l2.length) =
      (r1 ++ r2).rotate (l1.length + (l2.length - 2 - offset l2.length)) := by
    rw [← List.rotate_rotate, hp1.length_eq, List.rotate_append_length_eq]
  rw [hend] at w3
  have hall := (w1.chain w2).chain w3
  have hrc := rotCost_two_split l1.length l2.length h1 h2
  exact hall.mono (by omega)

/-! ### Part 3: Circular distance and 4-endpoint averaging for arbitrary split `(i, j)` -/

private def cdist (n x y : ℕ) : ℕ :=
  let d := (y % n + n - x % n) % n
  min d (n - d)

private lemma list_rotate_add_mul_len (L : List α) (a q : ℕ) :
    L.rotate (a + L.length * q) = L.rotate a := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ← List.rotate_rotate]
    have hr : (L.rotate (a + L.length * q)).rotate L.length = L.rotate (a + L.length * q) := by
      simpa [List.length_rotate] using List.rotate_length (L.rotate (a + L.length * q))
    rw [hr, ih]

private lemma list_rotate_eq_of_mod_eq (L : List α) {a b : ℕ} (hmod : a % L.length = b % L.length) :
    L.rotate a = L.rotate b := by
  have ha : L.rotate a = L.rotate (a % L.length) := by
    have := list_rotate_add_mul_len L (a % L.length) (a / L.length)
    rwa [show a % L.length + L.length * (a / L.length) = a by
      rw [Nat.add_comm]; exact Nat.div_add_mod a L.length] at this
  have hb : L.rotate b = L.rotate (b % L.length) := by
    have := list_rotate_add_mul_len L (b % L.length) (b / L.length)
    rwa [show b % L.length + L.length * (b / L.length) = b by
      rw [Nat.add_comm]; exact Nat.div_add_mod b L.length] at this
  rw [ha, hb, hmod]

private lemma walk_rotate_cdist (L : List α) (x y : ℕ) (hn : L.length = n) (hpos : 0 < n) :
    WalkLe (L.rotate x) (L.rotate y) (cdist n x y) := by
  let d := (y % n + n - x % n) % n
  have hd_lt : d < n := Nat.mod_lt _ hpos
  have hrot_add : (L.rotate x).rotate d = L.rotate y := by
    rw [List.rotate_rotate]
    apply list_rotate_eq_of_mod_eq L
    rw [hn]
    have hx : x % n < n := Nat.mod_lt _ hpos
    have hy : y % n < n := Nat.mod_lt _ hpos
    have h1 : (x + d) % n = (x % n + (y % n + n - x % n)) % n := by
      dsimp only [d]; simp [Nat.add_mod]
    rw [h1, show x % n + (y % n + n - x % n) = y % n + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hy]
  have hrot_sub : (L.rotate y).rotate (n - d) = L.rotate x := by
    rw [← hrot_add, List.rotate_rotate, Nat.add_sub_of_le (le_of_lt hd_lt), ← hn]
    have hlen : (L.rotate x).length = L.length := List.length_rotate _ _
    rw [← hlen, List.rotate_length]
  by_cases h : d ≤ n - d
  · refine ⟨d, by unfold cdist; rw [min_eq_left h], ?_⟩
    rw [← hrot_add]
    exact Walk.turn _ d
  · refine ⟨n - d, by unfold cdist; rw [min_eq_right (by omega)], ?_⟩
    rw [← hrot_sub]
    exact Walk.back _ (n - d)

private lemma cdist_symm (n x y : ℕ) (hpos : 0 < n) : cdist n x y = cdist n y x := by
  unfold cdist
  let a := x % n
  let b := y % n
  have ha : a < n := Nat.mod_lt x hpos
  have hb : b < n := Nat.mod_lt y hpos
  change min ((b + n - a) % n) (n - (b + n - a) % n) =
         min ((a + n - b) % n) (n - (a + n - b) % n)
  by_cases hab : a = b
  · rw [hab]
  · by_cases hlt : a < b
    · have h1 : (b + n - a) % n = b - a := by
        rw [show b + n - a = (b - a) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (a + n - b) % n = a + n - b := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; omega
    · have h1 : (a + n - b) % n = a - b := by
        rw [show a + n - b = (a - b) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (b + n - a) % n = b + n - a := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; omega

private lemma cdist_antipodal_even (k x a : ℕ) (hk : 1 ≤ k) :
    cdist (2 * k) x a + cdist (2 * k) x (a + k) = k := by
  unfold cdist
  have hpos : 0 < 2 * k := by omega
  let d1 := (a % (2 * k) + 2 * k - x % (2 * k)) % (2 * k)
  let d2 := ((a + k) % (2 * k) + 2 * k - x % (2 * k)) % (2 * k)
  have hd1 : d1 < 2 * k := Nat.mod_lt _ hpos
  have hd2 : d2 = (d1 + k) % (2 * k) := by
    have ha := Nat.mod_lt a hpos
    have hx := Nat.mod_lt x hpos
    dsimp only [d1, d2]
    by_cases h1 : a % (2 * k) < k
    · have ha1 : (a + k) % (2 * k) = a % (2 * k) + k := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : k < 2 * k), Nat.mod_eq_of_lt (by omega)]
      rw [ha1]
      by_cases h2 : x % (2 * k) ≤ a % (2 * k)
      · rw [show a % (2 * k) + k + 2 * k - x % (2 * k) = (a % (2 * k) - x % (2 * k) + k) + 2 * k by omega,
          Nat.add_mod_right,
          show a % (2 * k) + 2 * k - x % (2 * k) = (a % (2 * k) - x % (2 * k)) + 2 * k by omega,
          Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : a % (2 * k) - x % (2 * k) < 2 * k)]
      · rw [show a % (2 * k) + k + 2 * k - x % (2 * k) = (a % (2 * k) + 2 * k - x % (2 * k)) + k by omega,
          Nat.mod_eq_of_lt (by omega : a % (2 * k) + 2 * k - x % (2 * k) < 2 * k)]
    · have ha1 : (a + k) % (2 * k) = a % (2 * k) - k := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : k < 2 * k),
          show a % (2 * k) + k = (a % (2 * k) - k) + 2 * k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [ha1]
      by_cases h2 : x % (2 * k) ≤ a % (2 * k) - k
      · rw [show a % (2 * k) - k + 2 * k - x % (2 * k) = (a % (2 * k) - k - x % (2 * k)) + 2 * k by omega,
          Nat.add_mod_right,
          show a % (2 * k) + 2 * k - x % (2 * k) = (a % (2 * k) - x % (2 * k)) + 2 * k by omega,
          Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : a % (2 * k) - x % (2 * k) < 2 * k),
          show a % (2 * k) - x % (2 * k) + k = (a % (2 * k) - k - x % (2 * k)) + 2 * k by omega,
          Nat.add_mod_right]
      · by_cases h3 : x % (2 * k) ≤ a % (2 * k)
        · rw [show a % (2 * k) + 2 * k - x % (2 * k) = (a % (2 * k) - x % (2 * k)) + 2 * k by omega,
            Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : a % (2 * k) - x % (2 * k) < 2 * k),
            show a % (2 * k) - x % (2 * k) + k = a % (2 * k) - k + 2 * k - x % (2 * k) by omega]
        · rw [Nat.mod_eq_of_lt (by omega : a % (2 * k) + 2 * k - x % (2 * k) < 2 * k),
            show a % (2 * k) + 2 * k - x % (2 * k) + k = (a % (2 * k) - k + 2 * k - x % (2 * k)) + 2 * k by omega,
            Nat.add_mod_right]
  change min d1 (2 * k - d1) + min d2 (2 * k - d2) = k
  rw [hd2]
  by_cases h : d1 < k
  · rw [Nat.mod_eq_of_lt (by omega : d1 + k < 2 * k)]; omega
  · rw [show d1 + k = (d1 - k) + 2 * k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : d1 - k < 2 * k)]; omega

private lemma cdist_antipodal_odd (k x a : ℕ) (hk : 1 ≤ k) :
    min (cdist (2 * k + 1) x (a + k)) (cdist (2 * k + 1) x (a + k + 1)) +
      cdist (2 * k + 1) x a = k := by
  unfold cdist
  have hpos : 0 < 2 * k + 1 := by omega
  let n := 2 * k + 1
  let d0 := (a % n + n - x % n) % n
  let d1 := ((a + k) % n + n - x % n) % n
  let d2 := ((a + k + 1) % n + n - x % n) % n
  have hd0 : d0 < n := Nat.mod_lt _ hpos
  have hshift (c : ℕ) (hc : c < n) :
      ((a + c) % n + n - x % n) % n = (d0 + c) % n := by
    have ha : a % n < n := Nat.mod_lt a hpos
    have hx : x % n < n := Nat.mod_lt x hpos
    dsimp only [d0]
    have h1 : ((a + c) % n + n - x % n) % n = ((a % n + c) % n + n - x % n) % n := by
      rw [Nat.add_mod a c n, Nat.mod_eq_of_lt hc]
    rw [h1]
    by_cases hac : a % n + c < n
    · rw [Nat.mod_eq_of_lt hac]
      by_cases hxa : x % n ≤ a % n
      · rw [show a % n + c + n - x % n = (a % n - x % n + c) + n by omega, Nat.add_mod_right,
          show a % n + n - x % n = (a % n - x % n) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : a % n - x % n < n)]
      · rw [Nat.mod_eq_of_lt (by omega : a % n + n - x % n < n),
          show a % n + c + n - x % n = a % n + n - x % n + c by omega]
    · rw [show a % n + c = (a % n + c - n) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a % n + c - n < n)]
      by_cases hxa1 : x % n ≤ a % n + c - n
      · rw [show a % n + c - n + n - x % n = (a % n + c - n - x % n) + n by omega, Nat.add_mod_right,
          show a % n + n - x % n = (a % n - x % n) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : a % n - x % n < n),
          show a % n - x % n + c = (a % n + c - n - x % n) + n by omega, Nat.add_mod_right]
      · by_cases hxa2 : x % n ≤ a % n
        · rw [show a % n + n - x % n = (a % n - x % n) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : a % n - x % n < n),
            show a % n - x % n + c = a % n + c - n + n - x % n by omega]
        · rw [Nat.mod_eq_of_lt (by omega : a % n + n - x % n < n),
            show a % n + n - x % n + c = (a % n + c - n + n - x % n) + n by omega,
            Nat.add_mod_right]
  have hd1 : d1 = (d0 + k) % n := hshift k (by omega)
  have hd2 : d2 = (d0 + (k + 1)) % n := by
    dsimp only [d2]; rw [Nat.add_assoc]; exact hshift (k + 1) (by omega)
  change min (min d1 (n - d1)) (min d2 (n - d2)) + min d0 (n - d0) = k
  rw [hd1, hd2]
  by_cases h0 : d0 = 0
  · rw [h0]
    simp only [Nat.zero_add, Nat.mod_eq_of_lt (by omega : k < n),
      Nat.mod_eq_of_lt (by omega : k + 1 < n)]
    omega
  · by_cases hle : d0 ≤ k
    · rw [Nat.mod_eq_of_lt (by omega : d0 + k < n)]
      by_cases hk1 : d0 = k
      · rw [hk1, show k + (k + 1) = n by omega, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega : d0 + (k + 1) < n)]; omega
    · rw [show d0 + k = (d0 + k - n) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : d0 + k - n < n),
        show d0 + (k + 1) = (d0 + k + 1 - n) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : d0 + k + 1 - n < n)]
      omega

private lemma best_four_endpoints_split (i j s t : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    let n := i + j
    let A0 := offset i
    let A1 := i - 2 - offset i
    let B0 := i + offset j
    let B1 := i + (j - 2 - offset j)
    min (min (cdist n s A1 + cdist n B0 t) (cdist n s B0 + cdist n A1 t))
        (min (cdist n s A0 + cdist n B1 t) (cdist n s B1 + cdist n A0 t)) ≤ n / 2 := by
  intro n A0 A1 B0 B1
  have hpos : 0 < n := by omega
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn2k : n = 2 * k := by omega
    have hk2 : 2 ≤ k := by omega
    have hB0 : B0 = A0 + k := by dsimp only [B0, A0, offset]; omega
    have hB1 : B1 = A1 + k := by dsimp only [B1, A1, offset]; omega
    have hs0 := cdist_antipodal_even k s A0 (by omega)
    have hs1 := cdist_antipodal_even k s A1 (by omega)
    have ht0 := cdist_antipodal_even k t A0 (by omega)
    have ht1 := cdist_antipodal_even k t A1 (by omega)
    rw [← hn2k, ← hB0] at hs0 ht0
    rw [← hn2k, ← hB1] at hs1 ht1
    rw [cdist_symm n B0 t hpos, cdist_symm n A1 t hpos, cdist_symm n B1 t hpos,
      cdist_symm n A0 t hpos]
    omega
  · have hn2k1 : n = 2 * k + 1 := by omega
    have hk2 : 2 ≤ k := by omega
    rw [cdist_symm n B0 t hpos, cdist_symm n A1 t hpos, cdist_symm n B1 t hpos,
      cdist_symm n A0 t hpos]
    rcases Nat.even_or_odd i with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hA : A0 = r - 1 ∧ A1 = r - 1 := by dsimp only [A0, A1, offset]; omega
      have hB : B0 = (r - 1) + k ∧ B1 = (r - 1) + k + 1 := by
        dsimp only [B0, B1, offset]; omega
      have hs := cdist_antipodal_odd k s (r - 1) (by omega)
      have ht := cdist_antipodal_odd k t (r - 1) (by omega)
      rw [← hn2k1] at hs ht
      rw [hA.1, hA.2, hB.1, hB.2]
      omega
    · have hB : B0 = i + (j - 2) / 2 ∧ B1 = i + (j - 2) / 2 := by
        dsimp only [B0, B1, offset]; omega
      let B := i + (j - 2) / 2
      have hmod0 : A0 % n = (B + k) % n := by
        have hA0 : A0 = r - 1 := by dsimp only [A0, offset]; omega
        have hBk : B + k = (r - 1) + n := by dsimp only [B]; omega
        rw [hA0, hBk, Nat.add_mod_right]
      have hmod1 : A1 % n = (B + k + 1) % n := by
        have hA1 : A1 = r := by dsimp only [A1, offset]; omega
        have hBk1 : B + k + 1 = r + n := by dsimp only [B]; omega
        rw [hA1, hBk1, Nat.add_mod_right]
      have hAmod0s : cdist n s A0 = cdist n s (B + k) := by unfold cdist; rw [hmod0]
      have hAmod1s : cdist n s A1 = cdist n s (B + k + 1) := by unfold cdist; rw [hmod1]
      have hAmod0t : cdist n t A0 = cdist n t (B + k) := by unfold cdist; rw [hmod0]
      have hAmod1t : cdist n t A1 = cdist n t (B + k + 1) := by unfold cdist; rw [hmod1]
      have hs := cdist_antipodal_odd k s B (by omega)
      have ht := cdist_antipodal_odd k t B (by omega)
      rw [← hn2k1] at hs ht
      change min (min (cdist n s A1 + cdist n t B0) (cdist n s B0 + cdist n t A1))
                 (min (cdist n s A0 + cdist n t B1) (cdist n s B1 + cdist n t A0)) ≤ n / 2
      rw [show B0 = B from hB.1, show B1 = B from hB.2, hAmod0s, hAmod1s, hAmod0t, hAmod1t]
      omega

private lemma walk_two_split_any [DecidableEq α] (L0 L1 : List α) (i s t : ℕ)
    (hi : 2 ≤ i) (hj : i + 2 ≤ L0.length) (hlen1 : L1.length = L0.length)
    (hnd0 : L0.Nodup)
    (h1 : ((L0.rotate s).take i).Perm ((L1.rotate t).take i))
    (h2 : ((L0.rotate s).drop i).Perm ((L1.rotate t).drop i)) :
    WalkLe L0 L1
      (inv ((L0.rotate s).take i) ((L1.rotate t).take i) +
       inv ((L0.rotate s).drop i) ((L1.rotate t).drop i) +
       i * (i - 1) / 2 + (L0.length - i) * (L0.length - i - 1) / 2 + L0.length / 2) := by
  let n := L0.length
  let j := n - i
  let S0 := L0.rotate s
  let S1 := L1.rotate t
  let l1 := S0.take i
  let l2 := S0.drop i
  let r1 := S1.take i
  let r2 := S1.drop i
  have hS0len : S0.length = n := by simp [S0, n]
  have hS1len : S1.length = n := by simp [S1, hlen1, n]
  have hl1 : l1.length = i := by simp [l1, hS0len]; omega
  have hl2 : l2.length = j := by simp [l2, hS0len, j]
  have hr1 : r1.length = i := h1.length_eq.symm.trans hl1
  have hr2 : r2.length = j := h2.length_eq.symm.trans hl2
  have hS0 : l1 ++ l2 = S0 := List.take_append_drop i S0
  have hS1 : r1 ++ r2 = S1 := List.take_append_drop i S1
  have hndS0 : S0.Nodup := List.nodup_rotate.mpr hnd0
  have hnd_l1 : l1.Nodup := hndS0.take
  have hnd_l2 : l2.Nodup := hndS0.drop
  have hnd_r1 : r1.Nodup := h1.nodup_iff.mp hnd_l1
  have hnd_r2 : r2.Nodup := h2.nodup_iff.mp hnd_l2
  have hj2 : 2 ≤ j := by dsimp only [j]; omega
  have hL0_eq : L0 = S0.rotate (n - s % n) := by
    dsimp only [S0]
    rw [List.rotate_rotate]
    have hs : s % n < n := Nat.mod_lt s (by omega)
    have hdiv := Nat.div_add_mod s n
    have hmul : s + (n - s % n) = n * (s / n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hmod : (s + (n - s % n)) % L0.length = 0 % L0.length := by
      change (s + (n - s % n)) % n = 0 % n
      rw [hmul, Nat.mul_mod_right, Nat.zero_mod]
    simpa using (list_rotate_eq_of_mod_eq L0 hmod).symm
  have hL1_eq : L1 = S1.rotate (n - t % n) := by
    dsimp only [S1]
    rw [List.rotate_rotate]
    have ht : t % n < n := Nat.mod_lt t (by omega)
    have hdiv := Nat.div_add_mod t n
    have hmul : t + (n - t % n) = n * (t / n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hmod : (t + (n - t % n)) % L1.length = 0 % L1.length := by
      rw [hlen1]
      change (t + (n - t % n)) % n = 0 % n
      rw [hmul, Nat.mul_mod_right, Nat.zero_mod]
    simpa using (list_rotate_eq_of_mod_eq L1 hmod).symm
  let s' := n - s % n
  let t' := n - t % n
  let A0 := offset i
  let A1 := i - 2 - offset i
  let B0 := i + offset j
  let B1 := i + (j - 2 - offset j)
  let base := inv l1 r1 + inv l2 r2 + i * (i - 1) / 2 + j * (j - 1) / 2
  have hroute1 : WalkLe (S0.rotate A1) (S1.rotate B0) base := by
    have hw := walk_A1_to_B0 l1 l2 r1 r2 (hl1.symm ▸ hi) (hl2.symm ▸ hj2) hnd_l1 hnd_l2 h1 h2
    simpa [hS0, hS1, hl1, hl2, A1, B0, base] using hw
  have hroute2 : WalkLe (S0.rotate B0) (S1.rotate A1) base := by
    have hw := (walk_A1_to_B0 r1 r2 l1 l2 (hr1.symm ▸ hi) (hr2.symm ▸ hj2)
      hnd_r1 hnd_r2 h1.symm h2.symm).symm
    rw [inv_symm hnd_r1 h1.symm, inv_symm hnd_r2 h2.symm] at hw
    simpa [hS0, hS1, hr1, hr2, A1, B0, base] using hw
  have hroute3 : WalkLe (S0.rotate A0) (S1.rotate B1) base := by
    have hw := walk_A0_to_B1 l1 l2 r1 r2 (hl1.symm ▸ hi) (hl2.symm ▸ hj2) hnd_l1 hnd_l2 h1 h2
    simpa [hS0, hS1, hl1, hl2, A0, B1, base] using hw
  have hroute4 : WalkLe (S0.rotate B1) (S1.rotate A0) base := by
    have hw := (walk_A0_to_B1 r1 r2 l1 l2 (hr1.symm ▸ hi) (hr2.symm ▸ hj2)
      hnd_r1 hnd_r2 h1.symm h2.symm).symm
    rw [inv_symm hnd_r1 h1.symm, inv_symm hnd_r2 h2.symm] at hw
    simpa [hS0, hS1, hr1, hr2, A0, B1, base] using hw
  have hbridge (p q : ℕ) (hmid : WalkLe (S0.rotate p) (S1.rotate q) base) :
      WalkLe L0 L1 (cdist n s' p + base + cdist n q t') := by
    rw [hL0_eq, hL1_eq]
    exact ((walk_rotate_cdist S0 s' p hS0len (by omega)).chain hmid).chain
      (walk_rotate_cdist S1 q t' hS1len (by omega))
  change WalkLe L0 L1 (base + n / 2)
  have hmin := best_four_endpoints_split i j s' t' hi hj2
  have hij_eq : i + j = n := by dsimp only [j]; omega
  rw [hij_eq] at hmin
  change min (min (cdist n s' A1 + cdist n B0 t') (cdist n s' B0 + cdist n A1 t'))
             (min (cdist n s' A0 + cdist n B1 t') (cdist n s' B1 + cdist n A0 t')) ≤ n / 2 at hmin
  rcases min_cases (min (cdist n s' A1 + cdist n B0 t') (cdist n s' B0 + cdist n A1 t'))
                   (min (cdist n s' A0 + cdist n B1 t') (cdist n s' B1 + cdist n A0 t')) with
    ⟨hL, _⟩ | ⟨hR, _⟩
  · rw [hL] at hmin
    rcases min_cases (cdist n s' A1 + cdist n B0 t') (cdist n s' B0 + cdist n A1 t') with
      ⟨h1', _⟩ | ⟨h2', _⟩
    · rw [h1'] at hmin; exact (hbridge A1 B0 hroute1).mono (by omega)
    · rw [h2'] at hmin; exact (hbridge B0 A1 hroute2).mono (by omega)
  · rw [hR] at hmin
    rcases min_cases (cdist n s' A0 + cdist n B1 t') (cdist n s' B1 + cdist n A0 t') with
      ⟨h3', _⟩ | ⟨h4', _⟩
    · rw [h3'] at hmin; exact (hbridge A0 B1 hroute3).mono (by omega)
    · rw [h4'] at hmin; exact (hbridge B1 A0 hroute4).mono (by omega)

end ListWalk

/-! ### Part 4: Bridge to `len m g` and corollaries -/

abbrev P (m : ℕ) := Equiv.Perm (Fin (m + 2))
def row {m : ℕ} (p : P m) : List (Fin (m + 2)) := List.ofFn p

private lemma row_left {m : ℕ} (p : P m) (k : ℕ) :
    row (p * finRotate (m + 2) ^ k) = (row p).rotate k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ← List.rotate_rotate, ← ih]
    generalize p * finRotate (m + 2) ^ k = q
    unfold row
    apply List.ext_getElem
    · simp
    intro i hi hj
    rw [List.getElem_rotate, List.getElem_ofFn, List.getElem_ofFn, Equiv.Perm.mul_apply,
      finRotate_apply]
    apply congrArg q
    apply Fin.ext
    rw [Fin.val_add]
    simp

private lemma row_swap {m : ℕ} (p : P m) (a b : Fin (m + 2)) (t : List (Fin (m + 2)))
    (e : row p = a :: b :: t) :
    row (p * Equiv.swap 0 1) = b :: a :: t := by
  unfold row at *
  rw [List.ofFn_succ, List.ofFn_succ] at e ⊢
  simp only [List.cons.injEq] at e ⊢
  obtain ⟨rfl, rfl, rfl⟩ := e
  refine ⟨by simp, by simp, ?_⟩
  apply congrArg List.ofFn
  funext i
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  · intro h; have := congrArg Fin.val h; simp at this
  · intro h; have := congrArg Fin.val h; simp at this

private lemma walk_word {m : ℕ} {x y : List (Fin (m + 2))} {k : ℕ} (h : Walk x y k)
    (p : P m) (hp : row p = x) :
    ∃ w : List (P m), w.length = k ∧ (∀ r ∈ w, r ∈ gens m) ∧ row (p * w.prod) = y := by
  induction h generalizing p with
  | stay _ => exact ⟨[], rfl, by simp, by simpa using hp⟩
  | turn _ n =>
    refine ⟨List.replicate n (finRotate (m + 2)), by simp, ?_, ?_⟩
    · intro r hr
      rw [(List.mem_replicate.mp hr).2]
      simp [gens]
    · rw [List.prod_replicate, row_left, hp]
  | back _ n =>
    refine ⟨List.replicate n (finRotate (m + 2))⁻¹, by simp, ?_, ?_⟩
    · intro r hr
      rw [(List.mem_replicate.mp hr).2]
      simp [gens]
    · apply List.rotate_injective n
      simp only [← row_left, List.prod_replicate, inv_pow, inv_mul_cancel_right, hp]
  | swap a b t =>
    exact ⟨[Equiv.swap 0 1], by simp, by simp [gens], by simpa using row_swap p a b t hp⟩
  | chain _ _ ih ih' =>
    obtain ⟨u, hu, gu, eu⟩ := ih p hp
    obtain ⟨v, hv, gv, ev⟩ := ih' _ eu
    refine ⟨u ++ v, by simp [hu, hv], ?_, by simpa [mul_assoc] using ev⟩
    intro r hr
    exact (List.mem_append.mp hr).elim (gu r) (gv r)

private lemma row_nodup {m : ℕ} (p : P m) : (row p).Nodup := by
  unfold row
  rw [List.nodup_ofFn]
  exact p.injective

private lemma row_perm {m : ℕ} (p q : P m) : (row p).Perm (row q) := by
  refine (List.perm_ext_iff_of_nodup (row_nodup p) (row_nodup q)).mpr ?_
  intro x
  simp only [row, List.mem_ofFn]
  exact ⟨fun _ => ⟨q.symm x, q.apply_symm_apply x⟩, fun _ => ⟨p.symm x, p.apply_symm_apply x⟩⟩

def blockInv (m : ℕ) (g : P m) (i s t : ℕ) : ℕ :=
  inv (((row (1 : P m)).rotate s).take i) (((row g).rotate t).take i) +
  inv (((row (1 : P m)).rotate s).drop i) (((row g).rotate t).drop i)

def shiftPos (n s : ℕ) (x : Fin n) : ℕ :=
  (x.val + (n - s % n)) % n

private lemma two_mul_choose_two (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd k with ⟨u, hu⟩ | ⟨u, hu⟩
  · refine ⟨u * (k - 1), ?_⟩; rw [hu]; ring
  · refine ⟨k * u, ?_⟩; rw [show k - 1 = 2 * u by omega]; ring

private lemma shiftPos_add_mod {n : ℕ} (hn : 0 < n) (u : ℕ) (a : Fin n) :
    (shiftPos n u a + u) % n = a.val := by
  have hu : u % n < n := Nat.mod_lt u hn
  have hule : u % n ≤ u := Nat.mod_le u n
  have ha : a.val < n := a.isLt
  unfold shiftPos
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show a.val + (n - u % n) + u = a.val + n + (u - u % n) by omega]
  have hdvd : n ∣ (u - u % n) := ⟨u / n, by have := Nat.div_add_mod u n; omega⟩
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, show a.val + n + n * q = a.val + n * (q + 1) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private lemma shiftPos_of_add_mod {n : ℕ} (hn : 0 < n) (u idx : ℕ) (hidx : idx < n) :
    shiftPos n u ⟨(idx + u) % n, Nat.mod_lt _ hn⟩ = idx := by
  have hu : u % n < n := Nat.mod_lt u hn
  unfold shiftPos
  dsimp only
  have h1 : (idx + u) % n = (idx + u % n) % n := by simp [Nat.add_mod]
  rw [h1]
  by_cases hlt : idx + u % n < n
  · rw [Nat.mod_eq_of_lt hlt,
      show idx + u % n + (n - u % n) = idx + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
  · rw [show idx + u % n = (idx + u % n - n) + n by omega,
      Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : idx + u % n - n < n),
      show idx + u % n - n + (n - u % n) = idx by omega,
      Nat.mod_eq_of_lt hidx]

private lemma mem_row_rotate_take_iff {m : ℕ} (p : P m) (u i : ℕ) (hi : i ≤ m + 2)
    (x : Fin (m + 2)) :
    x ∈ ((row p).rotate u).take i ↔ shiftPos (m + 2) u (p.symm x) < i := by
  unfold row
  rw [List.mem_iff_getElem]
  have hlen_p : (List.ofFn p).length = m + 2 := by simp
  have hlen_take : (((List.ofFn p).rotate u).take i).length = i := by
    rw [List.length_take, List.length_rotate, hlen_p]
    exact min_eq_left hi
  constructor
  · rintro ⟨idx, hidx, hget⟩
    rw [hlen_take] at hidx
    rw [List.getElem_take, List.getElem_rotate, List.getElem_ofFn] at hget
    have hidx_eq : p.symm x = ⟨(idx + u) % (m + 2), Nat.mod_lt _ (by omega)⟩ := by
      rw [Equiv.symm_apply_eq]
      simpa using hget.symm
    rw [hidx_eq, shiftPos_of_add_mod (by omega) u idx (by omega)]
    exact hidx
  · intro hlt
    let idx := shiftPos (m + 2) u (p.symm x)
    refine ⟨idx, by rw [hlen_take]; exact hlt, ?_⟩
    rw [List.getElem_take, List.getElem_rotate, List.getElem_ofFn]
    have hfin : (⟨(idx + u) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = p.symm x :=
      Fin.ext (shiftPos_add_mod (by omega) u (p.symm x))
    simp only [List.length_ofFn]
    rw [hfin, p.apply_symm_apply]

private lemma idxOf_row_rotate_take {m : ℕ} (p : P m) (u i : ℕ) (hi : i ≤ m + 2)
    (x : Fin (m + 2)) (hx : shiftPos (m + 2) u (p.symm x) < i) :
    (((row p).rotate u).take i).idxOf x = shiftPos (m + 2) u (p.symm x) := by
  have hnd : (((row p).rotate u).take i).Nodup := (List.nodup_rotate.mpr (row_nodup p)).take
  have hlen : (((row p).rotate u).take i).length = i := by
    rw [List.length_take, List.length_rotate]; simp [row]; omega
  let idx := shiftPos (m + 2) u (p.symm x)
  have hget : (((row p).rotate u).take i)[idx]'(by omega) = x := by
    unfold row
    rw [List.getElem_take, List.getElem_rotate, List.getElem_ofFn]
    have hfin : (⟨(idx + u) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = p.symm x :=
      Fin.ext (shiftPos_add_mod (by omega) u (p.symm x))
    simp only [List.length_ofFn]
    rw [hfin, p.apply_symm_apply]
  have h := List.Nodup.idxOf_getElem hnd idx (by omega)
  rwa [hget] at h

private lemma idxOf_row_rotate_drop {m : ℕ} (p : P m) (u i : ℕ) (hi : i ≤ m + 2)
    (x : Fin (m + 2)) (hx : i ≤ shiftPos (m + 2) u (p.symm x)) :
    (((row p).rotate u).drop i).idxOf x = shiftPos (m + 2) u (p.symm x) - i := by
  have hnd : (((row p).rotate u).drop i).Nodup := (List.nodup_rotate.mpr (row_nodup p)).drop
  have hlen : (((row p).rotate u).drop i).length = m + 2 - i := by
    rw [List.length_drop, List.length_rotate]; simp [row]
  have hlt : shiftPos (m + 2) u (p.symm x) < m + 2 := Nat.mod_lt _ (by omega)
  let idx := shiftPos (m + 2) u (p.symm x) - i
  have hget : (((row p).rotate u).drop i)[idx]'(by omega) = x := by
    unfold row
    rw [List.getElem_drop, List.getElem_rotate, List.getElem_ofFn]
    have hfin : (⟨(i + idx + u) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = p.symm x := by
      have heq : i + idx = shiftPos (m + 2) u (p.symm x) := by dsimp only [idx]; omega
      rw [heq]
      exact Fin.ext (shiftPos_add_mod (by omega) u (p.symm x))
    simp only [List.length_ofFn]
    rw [hfin, p.apply_symm_apply]
  have h := List.Nodup.idxOf_getElem hnd idx (by omega)
  rwa [hget] at h

theorem blockInv_eq_card (m : ℕ) (g : P m) (i s t : ℕ) (hi : i ≤ m + 2)
    (hsplit : ∀ x : Fin (m + 2),
      shiftPos (m + 2) s x < i ↔ shiftPos (m + 2) t (g.symm x) < i) :
    blockInv m g i s t =
      ((Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun q =>
        (shiftPos (m + 2) s q.1 < i ↔ shiftPos (m + 2) s q.2 < i) ∧
        shiftPos (m + 2) s q.1 < shiftPos (m + 2) s q.2 ∧
        shiftPos (m + 2) t (g.symm q.2) < shiftPos (m + 2) t (g.symm q.1))).card := by
  let l1 := ((row (1 : P m)).rotate s).take i
  let r1 := ((row g).rotate t).take i
  let l2 := ((row (1 : P m)).rotate s).drop i
  let r2 := ((row g).rotate t).drop i
  have hl1 : l1.length = i := by
    dsimp only [l1]; rw [List.length_take, List.length_rotate]; simp [row]; omega
  have hl2 : l2.length = m + 2 - i := by
    dsimp only [l2]; rw [List.length_drop, List.length_rotate]; simp [row]
  let A := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun q =>
    shiftPos (m + 2) s q.1 < i ∧ shiftPos (m + 2) s q.2 < i ∧
    shiftPos (m + 2) s q.1 < shiftPos (m + 2) s q.2 ∧
    shiftPos (m + 2) t (g.symm q.2) < shiftPos (m + 2) t (g.symm q.1))
  let B := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun q =>
    i ≤ shiftPos (m + 2) s q.1 ∧ i ≤ shiftPos (m + 2) s q.2 ∧
    shiftPos (m + 2) s q.1 < shiftPos (m + 2) s q.2 ∧
    shiftPos (m + 2) t (g.symm q.2) < shiftPos (m + 2) t (g.symm q.1))
  have hA : inv l1 r1 = A.card := by
    unfold inv
    rw [invCount_eq_card_pairs]
    refine Finset.card_bij
      (fun p _ => (l1[p.1.val], l1[p.2.val])) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have h1lt : p.1.val < i := by omega
      have h2lt : p.2.val < i := by omega
      have hsp (k : ℕ) (hk : k < l1.length) : shiftPos (m + 2) s l1[k] = k := by
        have hget : l1[k] = ⟨(k + s) % (m + 2), Nat.mod_lt _ (by omega)⟩ := by
          dsimp only [l1] at hk ⊢; unfold row at hk ⊢
          rw [List.getElem_take, List.getElem_rotate, List.getElem_ofFn]; simp
        rw [hget]
        exact shiftPos_of_add_mod (by omega) s k (by omega)
      have hs1 := hsp p.1.val p.1.isLt
      have hs2 := hsp p.2.val p.2.isLt
      have ht1 : shiftPos (m + 2) t (g.symm l1[p.1.val]) < i := (hsplit _).mp (by omega)
      have ht2 : shiftPos (m + 2) t (g.symm l1[p.2.val]) < i := (hsplit _).mp (by omega)
      have hi1 := idxOf_row_rotate_take g t i hi l1[p.1.val] ht1
      have hi2 := idxOf_row_rotate_take g t i hi l1[p.2.val] ht2
      have hlt_inv := hp.2
      change r1.idxOf l1[p.2.val] < r1.idxOf l1[p.1.val] at hlt_inv
      rw [show r1.idxOf l1[p.2.val] = shiftPos (m + 2) t (g.symm l1[p.2.val]) from hi2,
          show r1.idxOf l1[p.1.val] = shiftPos (m + 2) t (g.symm l1[p.1.val]) from hi1] at hlt_inv
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega, by have := hp.1; omega, hlt_inv⟩
    · intro p1 _ p2 _ heq
      have hnd1 : l1.Nodup := (List.nodup_rotate.mpr (row_nodup 1)).take
      have he1 : l1[p1.1.val] = l1[p2.1.val] := congrArg Prod.fst heq
      have he2 : l1[p1.2.val] = l1[p2.2.val] := congrArg Prod.snd heq
      exact Prod.ext
        (Fin.ext ((List.Nodup.getElem_inj_iff hnd1).mp he1))
        (Fin.ext ((List.Nodup.getElem_inj_iff hnd1).mp he2))
    · intro q hq
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      let a : Fin l1.length := ⟨shiftPos (m + 2) s q.1, by omega⟩
      let b : Fin l1.length := ⟨shiftPos (m + 2) s q.2, by omega⟩
      have hget (x : Fin (m + 2)) (hx : shiftPos (m + 2) s x < l1.length) :
          l1[shiftPos (m + 2) s x] = x := by
        dsimp only [l1] at hx ⊢; unfold row at hx ⊢
        rw [List.getElem_take, List.getElem_rotate, List.getElem_ofFn]
        simp only [List.length_ofFn, Equiv.Perm.one_apply]
        exact Fin.ext (shiftPos_add_mod (by omega) s x)
      refine ⟨(a, b), ?_, Prod.ext (hget q.1 (by omega)) (hget q.2 (by omega))⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hg1 := hget q.1 (by omega)
      have hg2 := hget q.2 (by omega)
      have ht1 : shiftPos (m + 2) t (g.symm q.1) < i := (hsplit q.1).mp hq.1
      have ht2 : shiftPos (m + 2) t (g.symm q.2) < i := (hsplit q.2).mp hq.2.1
      refine ⟨hq.2.2.1, ?_⟩
      change r1.idxOf l1[b.val] < r1.idxOf l1[a.val]
      rw [show l1[b.val] = q.2 from hg2, show l1[a.val] = q.1 from hg1,
          idxOf_row_rotate_take g t i hi q.2 ht2, idxOf_row_rotate_take g t i hi q.1 ht1]
      exact hq.2.2.2
  have hB : inv l2 r2 = B.card := by
    unfold inv
    rw [invCount_eq_card_pairs]
    refine Finset.card_bij
      (fun p _ => (l2[p.1.val], l2[p.2.val])) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hsp (k : ℕ) (hk : k < l2.length) : shiftPos (m + 2) s l2[k] = i + k := by
        have hget : l2[k] = ⟨(i + k + s) % (m + 2), Nat.mod_lt _ (by omega)⟩ := by
          dsimp only [l2] at hk ⊢; unfold row at hk ⊢
          rw [List.getElem_drop, List.getElem_rotate, List.getElem_ofFn]; simp
        rw [hget]
        exact shiftPos_of_add_mod (by omega) s (i + k) (by omega)
      have hs1 := hsp p.1.val p.1.isLt
      have hs2 := hsp p.2.val p.2.isLt
      have ht1 : i ≤ shiftPos (m + 2) t (g.symm l2[p.1.val]) := by
        by_contra hlt
        have := (hsplit _).mpr (Nat.lt_of_not_ge hlt); omega
      have ht2 : i ≤ shiftPos (m + 2) t (g.symm l2[p.2.val]) := by
        by_contra hlt
        have := (hsplit _).mpr (Nat.lt_of_not_ge hlt); omega
      have hi1 := idxOf_row_rotate_drop g t i hi l2[p.1.val] ht1
      have hi2 := idxOf_row_rotate_drop g t i hi l2[p.2.val] ht2
      have hlt_inv := hp.2
      change r2.idxOf l2[p.2.val] < r2.idxOf l2[p.1.val] at hlt_inv
      rw [show r2.idxOf l2[p.2.val] = shiftPos (m + 2) t (g.symm l2[p.2.val]) - i from hi2,
          show r2.idxOf l2[p.1.val] = shiftPos (m + 2) t (g.symm l2[p.1.val]) - i from hi1] at hlt_inv
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega, by have := hp.1; omega, by omega⟩
    · intro p1 _ p2 _ heq
      have hnd2 : l2.Nodup := (List.nodup_rotate.mpr (row_nodup 1)).drop
      have he1 : l2[p1.1.val] = l2[p2.1.val] := congrArg Prod.fst heq
      have he2 : l2[p1.2.val] = l2[p2.2.val] := congrArg Prod.snd heq
      exact Prod.ext
        (Fin.ext ((List.Nodup.getElem_inj_iff hnd2).mp he1))
        (Fin.ext ((List.Nodup.getElem_inj_iff hnd2).mp he2))
    · intro q hq
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hq1lt : shiftPos (m + 2) s q.1 < m + 2 := Nat.mod_lt _ (by omega)
      have hq2lt : shiftPos (m + 2) s q.2 < m + 2 := Nat.mod_lt _ (by omega)
      let a : Fin l2.length := ⟨shiftPos (m + 2) s q.1 - i, by omega⟩
      let b : Fin l2.length := ⟨shiftPos (m + 2) s q.2 - i, by omega⟩
      have hget (x : Fin (m + 2)) (hx : i ≤ shiftPos (m + 2) s x)
          (hxl : shiftPos (m + 2) s x - i < l2.length) :
          l2[shiftPos (m + 2) s x - i] = x := by
        dsimp only [l2] at hxl ⊢; unfold row at hxl ⊢
        rw [List.getElem_drop, List.getElem_rotate, List.getElem_ofFn]
        simp only [List.length_ofFn, Equiv.Perm.one_apply]
        have heq : i + (shiftPos (m + 2) s x - i) = shiftPos (m + 2) s x := by omega
        apply Fin.ext
        dsimp only
        rw [heq]
        exact shiftPos_add_mod (by omega) s x
      refine ⟨(a, b), ?_, Prod.ext (hget q.1 hq.1 (by omega)) (hget q.2 hq.2.1 (by omega))⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hg1 := hget q.1 hq.1 (by omega)
      have hg2 := hget q.2 hq.2.1 (by omega)
      have ht1 : i ≤ shiftPos (m + 2) t (g.symm q.1) := by
        by_contra hlt; have := (hsplit q.1).mpr (Nat.lt_of_not_ge hlt); omega
      have ht2 : i ≤ shiftPos (m + 2) t (g.symm q.2) := by
        by_contra hlt; have := (hsplit q.2).mpr (Nat.lt_of_not_ge hlt); omega
      refine ⟨by change a.val < b.val; dsimp only [a, b]; omega, ?_⟩
      change r2.idxOf l2[b.val] < r2.idxOf l2[a.val]
      rw [show l2[b.val] = q.2 from hg2, show l2[a.val] = q.1 from hg1,
          idxOf_row_rotate_drop g t i hi q.2 ht2, idxOf_row_rotate_drop g t i hi q.1 ht1]
      omega
  change inv l1 r1 + inv l2 r2 = _
  rw [hA, hB]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro q hqA hqB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hqA hqB
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext q
  simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨⟨fun _ => h2, fun _ => h1⟩, h3, h4⟩
    · exact ⟨⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩, h3, h4⟩
  · rintro ⟨hiff, h3, h4⟩
    by_cases h1 : shiftPos (m + 2) s q.1 < i
    · exact Or.inl ⟨h1, hiff.mp h1, h3, h4⟩
    · exact Or.inr ⟨by omega, by by_contra h2; exact h1 (hiff.mpr (by omega)), h3, h4⟩

theorem two_split_word (m : ℕ) (g : P m) (i s t : ℕ)
    (hi : 2 ≤ i) (hj : i + 2 ≤ m + 2)
    (h1 : (((row (1 : P m)).rotate s).take i).Perm (((row g).rotate t).take i)) :
    ∃ w : List (P m), (∀ x ∈ w, x ∈ gens m) ∧ w.prod = g ∧
      w.length ≤
        inv (((row (1 : P m)).rotate s).take i) (((row g).rotate t).take i) +
        inv (((row (1 : P m)).rotate s).drop i) (((row g).rotate t).drop i) +
        i * (i - 1) / 2 + (m + 2 - i) * (m + 2 - i - 1) / 2 + (m + 2) / 2 := by
  have hlen0 : (row (1 : P m)).length = m + 2 := by simp [row]
  have hlen1 : (row g).length = m + 2 := by simp [row]
  have hfull : ((row (1 : P m)).rotate s).Perm ((row g).rotate t) :=
    (List.rotate_perm _ s).trans ((row_perm 1 g).trans (List.rotate_perm _ t).symm)
  have h2 : (((row (1 : P m)).rotate s).drop i).Perm (((row g).rotate t).drop i) := by
    have hsplit0 := List.take_append_drop i ((row (1 : P m)).rotate s)
    have hsplit1 := List.take_append_drop i ((row g).rotate t)
    rw [← hsplit0, ← hsplit1] at hfull
    exact (List.perm_append_left_iff _).mp (hfull.trans (h1.symm.append_right _))
  have hw := walk_two_split_any (row (1 : P m)) (row g) i s t hi
    (hlen0.symm ▸ hj) (hlen1.trans hlen0.symm) (row_nodup 1) h1 h2
  obtain ⟨c, hc, hwalk⟩ := hw
  obtain ⟨w, hwlen, hgens, hrow⟩ := walk_word hwalk 1 rfl
  rw [one_mul] at hrow
  have hprod : w.prod = g := Equiv.ext (congrFun (List.ofFn_injective hrow))
  rw [hlen0] at hc
  exact ⟨w, hgens, hprod, by omega⟩

theorem two_split_bound (m : ℕ) (g : P m) (i s t : ℕ)
    (hi : 2 ≤ i) (hj : i + 2 ≤ m + 2)
    (h1 : (((row (1 : P m)).rotate s).take i).Perm (((row g).rotate t).take i)) :
    len m g ≤
      inv (((row (1 : P m)).rotate s).take i) (((row g).rotate t).take i) +
      inv (((row (1 : P m)).rotate s).drop i) (((row g).rotate t).drop i) +
      i * (i - 1) / 2 + (m + 2 - i) * (m + 2 - i - 1) / 2 + (m + 2) / 2 := by
  obtain ⟨w, hgens, hprod, hlen⟩ := two_split_word m g i s t hi hj h1
  have hle : len m g ≤ w.length := Nat.sInf_le ⟨w, rfl, hgens, hprod⟩
  exact hle.trans hlen

theorem two_split_fits (m : ℕ) (g : P m) (i s t : ℕ)
    (hi : 2 ≤ i) (hj : i + 2 ≤ m + 2)
    (h1 : (((row (1 : P m)).rotate s).take i).Perm (((row g).rotate t).take i))
    (hinv : blockInv m g i s t ≤ i * (m + 2 - i) - (m + 2) / 2) :
    ∃ w : List (P m), (∀ x ∈ w, x ∈ gens m) ∧ w.prod = g ∧ w.length ≤ (m + 2) * (m + 1) / 2 := by
  obtain ⟨w, hgens, hprod, hlen⟩ := two_split_word m g i s t hi hj h1
  refine ⟨w, hgens, hprod, ?_⟩
  let n := m + 2
  let j := n - i
  have h1' := two_mul_choose_two i
  have h2' := two_mul_choose_two j
  have hn' := two_mul_choose_two n
  have hsum : i * (i - 1) + j * (j - 1) + 2 * (i * j) = n * (n - 1) := by
    have hij : i + j = n := by dsimp only [j, n]; omega
    zify [show 1 ≤ i by omega, show 1 ≤ j by omega, show 1 ≤ n by omega]
    have hijz : (i : ℤ) + (j : ℤ) = (n : ℤ) := by exact_mod_cast hij
    nlinarith only [hijz]
  have hdiv : i * (i - 1) / 2 + j * (j - 1) / 2 + i * j = n * (n - 1) / 2 := by
    omega
  have hprod_ge : n / 2 ≤ i * j := by
    have hmul : 2 * (n - 2) ≤ i * j := by
      have : (i - 2) * (j - 2) ≥ 0 := Nat.zero_le _
      zify [show 2 ≤ i by omega, show 2 ≤ j by omega, show 2 ≤ n by omega] at this ⊢
      have hijz : (i : ℤ) + (j : ℤ) = (n : ℤ) := by dsimp only [j, n]; omega
      nlinarith only [this, hijz]
    omega
  change w.length ≤ blockInv m g i s t + i * (i - 1) / 2 + j * (j - 1) / 2 + n / 2 at hlen
  change blockInv m g i s t ≤ i * j - n / 2 at hinv
  change w.length ≤ n * (n - 1) / 2
  omega

theorem two_split_of_interval (m : ℕ) (g : P m) (i s t : ℕ)
    (hi : 2 ≤ i) (hj : i + 2 ≤ m + 2)
    (hsplit : ∀ x : Fin (m + 2),
      shiftPos (m + 2) s x < i ↔ shiftPos (m + 2) t (g.symm x) < i)
    (hinv : blockInv m g i s t ≤ i * (m + 2 - i) - (m + 2) / 2) :
    ∃ w : List (P m), (∀ x ∈ w, x ∈ gens m) ∧ w.prod = g ∧ w.length ≤ (m + 2) * (m + 1) / 2 := by
  apply two_split_fits m g i s t hi hj _ hinv
  have hnd1 : (((row (1 : P m)).rotate s).take i).Nodup :=
    (List.nodup_rotate.mpr (row_nodup 1)).take
  have hnd2 : (((row g).rotate t).take i).Nodup :=
    (List.nodup_rotate.mpr (row_nodup g)).take
  refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr ?_
  intro x
  rw [mem_row_rotate_take_iff 1 s i (by omega) x, mem_row_rotate_take_iff g t i (by omega) x]
  exact hsplit x

theorem two_half_fits (m : ℕ) (hm : 2 ≤ m) (g : P m) (s t : ℕ)
    (hsplit : ∀ x : Fin (m + 2),
      shiftPos (m + 2) s x < (m + 2) / 2 ↔ shiftPos (m + 2) t (g.symm x) < (m + 2) / 2) :
    ∃ w : List (P m), (∀ x ∈ w, x ∈ gens m) ∧ w.prod = g ∧ w.length ≤ (m + 2) * (m + 1) / 2 := by
  let n := m + 2
  let i := n / 2
  let j := n - i
  apply two_split_of_interval m g i s t (by omega) (by omega) hsplit
  have hlen1 : (((row (1 : P m)).rotate s).take i).length = i := by
    rw [List.length_take, List.length_rotate]; simp [row]; omega
  have hlen2 : (((row (1 : P m)).rotate s).drop i).length = j := by
    rw [List.length_drop, List.length_rotate]; simp [row, j, n]
  have hinv1 : inv (((row (1 : P m)).rotate s).take i) (((row g).rotate t).take i) ≤
      i * (i - 1) / 2 := by
    simpa [hlen1] using inv_le_choose (((row (1 : P m)).rotate s).take i) (((row g).rotate t).take i)
  have hinv2 : inv (((row (1 : P m)).rotate s).drop i) (((row g).rotate t).drop i) ≤
      j * (j - 1) / 2 := by
    simpa [hlen2] using inv_le_choose (((row (1 : P m)).rotate s).drop i) (((row g).rotate t).drop i)
  have h1' := two_mul_choose_two i
  have h2' := two_mul_choose_two j
  have harith : i * (i - 1) / 2 + j * (j - 1) / 2 + n / 2 ≤ i * j := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hi' : i = k := by dsimp only [i]; omega
      have hj' : j = k := by dsimp only [j]; omega
      have htot : i * (i - 1) + j * (j - 1) + n = 2 * (i * j) := by
        rw [hi', hj', show n = 2 * k by omega]
        zify [show 1 ≤ k by omega]; ring
      omega
    · have hi' : i = k := by dsimp only [i]; omega
      have hj' : j = k + 1 := by dsimp only [j]; omega
      have htot : i * (i - 1) + j * (j - 1) + (n - 1) = 2 * (i * j) := by
        rw [hi', hj', show n = 2 * k + 1 by omega, show k + 1 - 1 = k by omega,
          show 2 * k + 1 - 1 = 2 * k by omega]
        zify [show 1 ≤ k by omega]; ring
      omega
  change inv (((row (1 : P m)).rotate s).take i) (((row g).rotate t).take i) +
      inv (((row (1 : P m)).rotate s).drop i) (((row g).rotate t).drop i) ≤ i * j - n / 2
  omega

theorem two_half_bound (m : ℕ) (hm : 2 ≤ m) (g : P m) (s t : ℕ)
    (h1 : (((row (1 : P m)).rotate s).take ((m + 2) / 2)).Perm
          (((row g).rotate t).take ((m + 2) / 2))) :
    2 * len m g ≤ (m + 2) * (m + 1) := by
  let n := m + 2
  let i := n / 2
  let j := n - i
  have hbd := two_split_bound m g i s t (by omega) (by omega) h1
  have hlen1 : (((row (1 : P m)).rotate s).take i).length = i := by
    rw [List.length_take, List.length_rotate]; simp [row]; omega
  have hlen2 : (((row (1 : P m)).rotate s).drop i).length = j := by
    rw [List.length_drop, List.length_rotate]; simp [row, j, n]
  have hinv1 : inv (((row (1 : P m)).rotate s).take i) (((row g).rotate t).take i) ≤
      i * (i - 1) / 2 := by
    simpa [hlen1] using inv_le_choose (((row (1 : P m)).rotate s).take i) (((row g).rotate t).take i)
  have hinv2 : inv (((row (1 : P m)).rotate s).drop i) (((row g).rotate t).drop i) ≤
      j * (j - 1) / 2 := by
    simpa [hlen2] using inv_le_choose (((row (1 : P m)).rotate s).drop i) (((row g).rotate t).drop i)
  have h1' := two_mul_choose_two i
  have h2' := two_mul_choose_two j
  have harith : 2 * (i * (i - 1) / 2 + j * (j - 1) / 2 + i * (i - 1) / 2 + j * (j - 1) / 2 + n / 2) ≤
      n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hi' : i = k := by dsimp only [i]; omega
      have hj' : j = k := by dsimp only [j]; omega
      have htot : 2 * (i * (i - 1) + j * (j - 1)) + n = n * (n - 1) := by
        rw [hi', hj', show n = 2 * k by omega]
        zify [show 1 ≤ k by omega, show 1 ≤ 2 * k by omega]; ring
      omega
    · have hi' : i = k := by dsimp only [i]; omega
      have hj' : j = k + 1 := by dsimp only [j]; omega
      have htot : 2 * (i * (i - 1) + j * (j - 1)) + (n - 1) = n * (n - 1) := by
        rw [hi', hj', show n = 2 * k + 1 by omega, show k + 1 - 1 = k by omega,
          show 2 * k + 1 - 1 = 2 * k by omega]
        zify [show 1 ≤ k by omega]; ring
      omega
  change len m g ≤
    inv (((row (1 : P m)).rotate s).take i) (((row g).rotate t).take i) +
    inv (((row (1 : P m)).rotate s).drop i) (((row g).rotate t).drop i) +
    i * (i - 1) / 2 + j * (j - 1) / 2 + n / 2 at hbd
  change 2 * len m g ≤ n * (n - 1)
  omega

end TwoSplit
end OMA.S_oeis_a186752


/-!
## Alaniya (2612.00382v2) Lemma 16 (Small Invariant Intervals) and Corollary 17 (κ = 1)
-/

namespace OMA.S_oeis_a186752
namespace TwoSplit

open Finset

private lemma shiftPos_add {n : ℕ} (hn : 0 < n) (u a : ℕ) (ha : a ≤ n) (x : Fin n) :
    shiftPos n (u + a) x =
      if a ≤ shiftPos n u x then shiftPos n u x - a else shiftPos n u x + (n - a) := by
  have hx : shiftPos n u x < n := Nat.mod_lt _ hn
  have hback : (shiftPos n u x + u) % n = x.val := shiftPos_add_mod hn u x
  split_ifs with hle
  · have hlt : shiftPos n u x - a < n := by omega
    have h1 := shiftPos_of_add_mod hn (u + a) (shiftPos n u x - a) hlt
    have hfin : (⟨(shiftPos n u x - a + (u + a)) % n, Nat.mod_lt _ hn⟩ : Fin n) = x := by
      apply Fin.ext
      dsimp only
      rw [show shiftPos n u x - a + (u + a) = shiftPos n u x + u by omega]
      exact hback
    rwa [hfin] at h1
  · have hlt : shiftPos n u x + (n - a) < n := by omega
    have h1 := shiftPos_of_add_mod hn (u + a) (shiftPos n u x + (n - a)) hlt
    have hfin : (⟨(shiftPos n u x + (n - a) + (u + a)) % n, Nat.mod_lt _ hn⟩ : Fin n) = x := by
      apply Fin.ext
      dsimp only
      rw [show shiftPos n u x + (n - a) + (u + a) = shiftPos n u x + u + n by omega,
        Nat.add_mod_right]
      exact hback
    rwa [hfin] at h1

private lemma finRotate_pow_apply {n : ℕ} [NeZero n] (d : ℕ) (x : Fin n) :
    ((finRotate n ^ d : Equiv.Perm (Fin n)) x).val = (x.val + d) % n := by
  have hn : 0 < n := NeZero.pos n
  induction d with
  | zero =>
    simp [Nat.mod_eq_of_lt x.isLt]
  | succ d ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hr : ∀ y : Fin n, (finRotate n y).val = (y.val + 1) % n := by
      intro y
      rcases n with _ | m
      · omega
      · rw [finRotate_apply, Fin.val_add_one]
        split_ifs with hlast
        · subst hlast
          simp [Fin.val_last]
        · have hy : y.val < m := by
            have := y.isLt
            have hne : y.val ≠ m := fun h => hlast (Fin.ext h)
            omega
          rw [Nat.mod_eq_of_lt (by omega)]
    rw [hr, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma rot_word_fits (m : ℕ) (hm : 2 ≤ m) (g : P m) (d : ℕ) (hd : d < m + 2)
    (hg : g = finRotate (m + 2) ^ d) :
    ∃ w : List (P m), (∀ x ∈ w, x ∈ gens m) ∧ w.prod = g ∧ w.length ≤ (m + 2) * (m + 1) / 2 := by
  have hquad : (m + 2) / 2 ≤ (m + 2) * (m + 1) / 2 := by
    have : m + 2 ≤ (m + 2) * (m + 1) := Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.div_le_div_right this
  by_cases hle : d ≤ (m + 2) / 2
  · refine ⟨List.replicate d (finRotate (m + 2)), ?_, ?_, ?_⟩
    · intro x hx; rw [(List.mem_replicate.mp hx).2]; simp [gens]
    · rw [List.prod_replicate, hg]
    · rw [List.length_replicate]; omega
  · refine ⟨List.replicate (m + 2 - d) (finRotate (m + 2))⁻¹, ?_, ?_, ?_⟩
    · intro x hx; rw [(List.mem_replicate.mp hx).2]; simp [gens]
    · rw [List.prod_replicate, hg, inv_pow]
      apply Equiv.Perm.ext
      intro x
      apply (finRotate (m + 2) ^ (m + 2 - d)).injective
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      apply Fin.ext
      rw [← Equiv.Perm.mul_apply, ← pow_add, show m + 2 - d + d = m + 2 by omega,
        finRotate_pow_apply, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    · rw [List.length_replicate]; omega

private lemma ordered_pairs_card_le (n : ℕ) (f : Fin n → ℕ) (S : Finset (Fin n))
    (_hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) :
    2 * ((S ×ˢ S).filter (fun p => f p.1 < f p.2)).card ≤ S.card * (S.card - 1) := by
  let A := (S ×ˢ S).filter (fun p => f p.1 < f p.2)
  let B := (S ×ˢ S).filter (fun p => f p.2 < f p.1)
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      simp only [A, B, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter] at hpA hpB
    omega
  have hsub : A ∪ B ⊆ (S ×ˢ S).filter (fun p => ¬ p.1 = p.2) := by
    intro p hp
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product] at hp ⊢
    rcases hp with ⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hlt⟩
    · exact ⟨⟨h1, h2⟩, fun heq => by rw [heq] at hlt; omega⟩
    · exact ⟨⟨h1, h2⟩, fun heq => by rw [heq] at hlt; omega⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hAB] at hle
  have hsplit := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (fun p : Fin n × Fin n => p.1 = p.2)
  have hdiag : ((S ×ˢ S).filter (fun p : Fin n × Fin n => p.1 = p.2)).card = S.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
    · intro p1 hp1 p2 hp2 h
      simp only [Finset.mem_filter] at hp1 hp2
      exact Prod.ext h (hp1.2.symm.trans (h.trans hp2.2))
    · intro x hx; exact ⟨(x, x), by simp [hx], rfl⟩
  rw [Finset.card_product, hdiag] at hsplit
  have hsq : S.card * S.card - S.card = S.card * (S.card - 1) := by
    rcases S.card with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; rw [Nat.mul_add, mul_one, Nat.add_sub_cancel]
  change 2 * A.card ≤ S.card * (S.card - 1)
  omega

theorem small_invariant_intervals (m : ℕ) (hm : 2 ≤ m) (g : P m)
    (s t : ℕ) (C : Finset ℕ)
    (h0 : 0 ∈ C) (hn : m + 2 ∈ C) (hle : ∀ k ∈ C, k ≤ m + 2)
    (hgap : ∀ u ∈ C, u < m + 2 → ∃ v ∈ C, u < v ∧ v - u ≤ (m + 3) / 2)
    (hinv : ∀ k ∈ C, ∀ x : Fin (m + 2),
      shiftPos (m + 2) s x < k ↔ shiftPos (m + 2) t (g.symm x) < k) :
    ∃ w : List (P m), (∀ x ∈ w, x ∈ gens m) ∧ w.prod = g ∧ w.length ≤ (m + 2) * (m + 1) / 2 := by
  let n := m + 2
  have hn_pos : 0 < n := by omega
  change ∀ k ∈ C, ∀ x : Fin n, shiftPos n s x < k ↔ shiftPos n t (g.symm x) < k at hinv
  let nextC (u : ℕ) : ℕ :=
    if hu : u < n then (C.filter (fun v => u < v)).min' ⟨n, Finset.mem_filter.mpr ⟨hn, hu⟩⟩ else n
  have hnext_mem (u : ℕ) (hu : u < n) : nextC u ∈ C := by
    dsimp only [nextC]; rw [dif_pos hu]
    exact (Finset.mem_filter.mp (Finset.min'_mem (C.filter (fun v => u < v)) _)).1
  have hnext_gt (u : ℕ) (hu : u < n) : u < nextC u := by
    dsimp only [nextC]; rw [dif_pos hu]
    exact (Finset.mem_filter.mp (Finset.min'_mem (C.filter (fun v => u < v)) _)).2
  have hnext_le (u : ℕ) (hu : u < n) (v : ℕ) (hv : v ∈ C) (huv : u < v) : nextC u ≤ v := by
    dsimp only [nextC]; rw [dif_pos hu]
    exact Finset.min'_le _ v (Finset.mem_filter.mpr ⟨hv, huv⟩)
  have hnext_le_n (u : ℕ) (hu : u < n) : nextC u ≤ n := hle _ (hnext_mem u hu)
  have hnext_gap (u : ℕ) (huC : u ∈ C) (hu : u < n) : nextC u - u ≤ (n + 1) / 2 := by
    obtain ⟨v, hvC, huv, hdiff⟩ := hgap u huC hu
    have := hnext_le u hu v hvC huv
    omega
  let prevC (k : ℕ) : ℕ :=
    (C.filter (fun u => u ≤ k)).max' ⟨0, Finset.mem_filter.mpr ⟨h0, Nat.zero_le k⟩⟩
  have hprev_mem (k : ℕ) : prevC k ∈ C :=
    (Finset.mem_filter.mp (Finset.max'_mem (C.filter (fun u => u ≤ k)) _)).1
  have hprev_le (k : ℕ) : prevC k ≤ k :=
    (Finset.mem_filter.mp (Finset.max'_mem (C.filter (fun u => u ≤ k)) _)).2
  have hprev_ge (k u : ℕ) (huC : u ∈ C) (huk : u ≤ k) : u ≤ prevC k :=
    Finset.le_max' _ u (Finset.mem_filter.mpr ⟨huC, huk⟩)
  have hprev_lt_next (k : ℕ) (hk : k < n) : k < nextC (prevC k) := by
    have hplt : prevC k < n := by have := hprev_le k; omega
    by_contra hge
    have hle' : nextC (prevC k) ≤ k := by omega
    have h1 := hprev_ge k _ (hnext_mem (prevC k) hplt) hle'
    have h2 := hnext_gt (prevC k) hplt
    omega
  have hprev_eq_of_mem (u k : ℕ) (huC : u ∈ C) (hu : u < n)
      (h1 : u ≤ k) (h2 : k < nextC u) : prevC k = u := by
    apply le_antisymm
    · by_contra hgt
      have h3 := hnext_le u hu (prevC k) (hprev_mem k) (by omega)
      have h4 := hprev_le k
      omega
    · exact hprev_ge k u huC h1
  have hprev_inv (x : Fin n) : prevC (shiftPos n t (g.symm x)) = prevC (shiftPos n s x) := by
    have hs_lt : shiftPos n s x < n := Nat.mod_lt _ hn_pos
    let u := prevC (shiftPos n s x)
    have huC : u ∈ C := hprev_mem _
    have hu_lt : u < n := by have := hprev_le (shiftPos n s x); omega
    have h1 : ¬ shiftPos n s x < u := by have := hprev_le (shiftPos n s x); omega
    have h2 : shiftPos n s x < nextC u := hprev_lt_next _ hs_lt
    have ht1 : u ≤ shiftPos n t (g.symm x) := by
      have := (hinv u huC x).not.mp h1; omega
    have ht2 : shiftPos n t (g.symm x) < nextC u := (hinv _ (hnext_mem u hu_lt) x).mp h2
    exact hprev_eq_of_mem u (shiftPos n t (g.symm x)) huC hu_lt ht1 ht2
  let Cs := C.erase n
  have hCs_ne : Cs.Nonempty := ⟨0, Finset.mem_erase.mpr ⟨by omega, h0⟩⟩
  have hCs_lt (u : ℕ) (hu : u ∈ Cs) : u < n := by
    have h1 := Finset.mem_erase.mp hu
    have h2 := hle u h1.2
    omega
  let gapLen (u : ℕ) : ℕ := nextC u - u
  obtain ⟨u0, hu0Cs, hu0max⟩ := Cs.exists_max_image gapLen hCs_ne
  have hu0C : u0 ∈ C := (Finset.mem_erase.mp hu0Cs).2
  have hu0_lt : u0 < n := hCs_lt u0 hu0Cs
  let L := nextC u0 - u0
  have hL_pos : 1 ≤ L := by have := hnext_gt u0 hu0_lt; omega
  have hL_le_half : L ≤ (n + 1) / 2 := hnext_gap u0 hu0C hu0_lt
  have hL_max (u : ℕ) (hu : u ∈ Cs) : nextC u - u ≤ L := hu0max u hu
  by_cases hL1 : L = 1
  · have heq_pos (x : Fin n) : shiftPos n s x = shiftPos n t (g.symm x) := by
      have hs_lt : shiftPos n s x < n := Nat.mod_lt _ hn_pos
      let u := prevC (shiftPos n s x)
      have huC : u ∈ C := hprev_mem _
      have hu_lt : u < n := by have := hprev_le (shiftPos n s x); omega
      have huCs : u ∈ Cs := Finset.mem_erase.mpr ⟨by omega, huC⟩
      have hgap1 : nextC u - u ≤ 1 := by have := hL_max u huCs; omega
      have hnext1 : nextC u = u + 1 := by have := hnext_gt u hu_lt; omega
      have hs_eq : shiftPos n s x = u := by
        have h1 : u ≤ shiftPos n s x := hprev_le _
        have h2 : shiftPos n s x < nextC u := hprev_lt_next _ hs_lt
        omega
      have ht_ge : u ≤ shiftPos n t (g.symm x) := by
        have := hprev_le (shiftPos n t (g.symm x))
        rw [hprev_inv x] at this
        exact this
      have ht_lt : shiftPos n t (g.symm x) < u + 1 := by
        have h2 := hprev_lt_next (shiftPos n t (g.symm x)) (Nat.mod_lt _ hn_pos)
        rw [hprev_inv x] at h2
        change shiftPos n t (g.symm x) < nextC u at h2
        omega
      omega
    let d := (s + (n - t % n)) % n
    have hd : d < n := Nat.mod_lt _ hn_pos
    have hg_eq : g = finRotate n ^ d := by
      apply Equiv.Perm.ext
      intro y
      let x := g y
      have hy : y = g.symm x := (g.symm_apply_apply y).symm
      rw [hy]
      apply Fin.ext
      rw [Equiv.apply_symm_apply, finRotate_pow_apply]
      have hst := heq_pos x
      have h1 : (shiftPos n s x + s) % n = x.val := shiftPos_add_mod hn_pos s x
      have h2 : (shiftPos n s x + t) % n = (g.symm x).val := by
        rw [hst]; exact shiftPos_add_mod hn_pos t (g.symm x)
      have htm : t % n < n := Nat.mod_lt _ hn_pos
      have htle : t % n ≤ t := Nat.mod_le t n
      have hdiv : n ∣ (t - t % n) := ⟨t / n, by have := Nat.div_add_mod t n; omega⟩
      obtain ⟨q, hq⟩ := hdiv
      rw [← h2, ← h1]
      dsimp only [d]
      change (shiftPos n s x + s) % n =
        ((shiftPos n s x + t) % n + (s + (n - t % n)) % n) % n
      rw [Nat.add_mod ((shiftPos n s x + t) % n), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : shiftPos n s x + t + (s + (n - t % n)) =
          (shiftPos n s x + s) + n * (q + 1) := by
        have ht_eq : t = t % n + n * q := by omega
        rw [Nat.mul_add, mul_one]
        omega
      rw [hsum, Nat.add_mul_mod_self_left]
    exact rot_word_fits m hm g d hd hg_eq
  · have hL2 : 2 ≤ L := by omega
    let s' := s + u0
    let t' := t + u0
    have hsplit' : ∀ x : Fin n, shiftPos n s' x < L ↔ shiftPos n t' (g.symm x) < L := by
      intro x
      rw [shiftPos_add hn_pos s u0 (by omega) x, shiftPos_add hn_pos t u0 (by omega) (g.symm x)]
      have hiff_u0 := hinv u0 hu0C x
      have hiff_nx := hinv (nextC u0) (hnext_mem u0 hu0_lt) x
      have hs_lt : shiftPos n s x < n := Nat.mod_lt _ hn_pos
      have ht_lt : shiftPos n t (g.symm x) < n := Nat.mod_lt _ hn_pos
      have hnx_le : nextC u0 ≤ n := hnext_le_n u0 hu0_lt
      split_ifs <;> omega
    by_cases hLbig : n / 2 < L
    · have hcomp_eq : n - L = n / 2 := by omega
      let s'' := s' + L
      let t'' := t' + L
      apply two_half_fits m hm g s'' t''
      intro x
      change shiftPos n s'' x < n / 2 ↔ shiftPos n t'' (g.symm x) < n / 2
      rw [shiftPos_add hn_pos s' L (by omega) x, shiftPos_add hn_pos t' L (by omega) (g.symm x)]
      have hsp := hsplit' x
      have hs'_lt : shiftPos n s' x < n := Nat.mod_lt _ hn_pos
      have ht'_lt : shiftPos n t' (g.symm x) < n := Nat.mod_lt _ hn_pos
      split_ifs <;> omega
    · have hL_le : L ≤ n / 2 := by omega
      apply two_split_of_interval m g L s' t' hL2 (by omega) hsplit'
      rw [blockInv_eq_card m g L s' t' (by omega) hsplit']
      let InvSet := (Finset.univ : Finset (Fin n × Fin n)).filter (fun q =>
        (shiftPos n s' q.1 < L ↔ shiftPos n s' q.2 < L) ∧
        shiftPos n s' q.1 < shiftPos n s' q.2 ∧
        shiftPos n t' (g.symm q.2) < shiftPos n t' (g.symm q.1))
      have hsame_u (q : Fin n × Fin n) (hq : q ∈ InvSet) :
          prevC (shiftPos n s q.1) = prevC (shiftPos n s q.2) := by
        simp only [InvSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        obtain ⟨_hblock, hs_lt, ht_lt⟩ := hq
        rw [shiftPos_add hn_pos s u0 (by omega) q.1, shiftPos_add hn_pos s u0 (by omega) q.2] at hs_lt
        rw [shiftPos_add hn_pos t u0 (by omega) (g.symm q.1),
            shiftPos_add hn_pos t u0 (by omega) (g.symm q.2)] at ht_lt
        let u1 := prevC (shiftPos n s q.1)
        let u2 := prevC (shiftPos n s q.2)
        have hu1_le : u1 ≤ shiftPos n s q.1 := hprev_le _
        have hu2_le : u2 ≤ shiftPos n s q.2 := hprev_le _
        have hu1_lt : shiftPos n s q.1 < nextC u1 := hprev_lt_next _ (Nat.mod_lt _ hn_pos)
        have hu2_lt : shiftPos n s q.2 < nextC u2 := hprev_lt_next _ (Nat.mod_lt _ hn_pos)
        have ht1_le : u1 ≤ shiftPos n t (g.symm q.1) := by
          have := hprev_le (shiftPos n t (g.symm q.1)); rw [hprev_inv q.1] at this; exact this
        have ht2_le : u2 ≤ shiftPos n t (g.symm q.2) := by
          have := hprev_le (shiftPos n t (g.symm q.2)); rw [hprev_inv q.2] at this; exact this
        have ht1_lt : shiftPos n t (g.symm q.1) < nextC u1 := by
          have := hprev_lt_next (shiftPos n t (g.symm q.1)) (Nat.mod_lt _ hn_pos)
          rwa [hprev_inv q.1] at this
        have ht2_lt : shiftPos n t (g.symm q.2) < nextC u2 := by
          have := hprev_lt_next (shiftPos n t (g.symm q.2)) (Nat.mod_lt _ hn_pos)
          rwa [hprev_inv q.2] at this
        have hu1_ltn : u1 < n := by have : shiftPos n s q.1 < n := Nat.mod_lt _ hn_pos; omega
        have hu2_ltn : u2 < n := by have : shiftPos n s q.2 < n := Nat.mod_lt _ hn_pos; omega
        by_contra hne
        have hlt_or : u1 < u2 ∨ u2 < u1 := lt_or_gt_of_ne hne
        rcases hlt_or with h12 | h21
        · have hnx1 : nextC u1 ≤ u2 := hnext_le u1 hu1_ltn u2 (hprev_mem _) h12
          by_cases hc1 : u0 ≤ u1
          · have h1t : u0 ≤ shiftPos n t (g.symm q.1) := by omega
            have h2t : u0 ≤ shiftPos n t (g.symm q.2) := by omega
            rw [if_pos h1t, if_pos h2t] at ht_lt
            omega
          · have h1s : ¬ u0 ≤ shiftPos n s q.1 := by
              have := hnext_le u1 hu1_ltn u0 hu0C (by omega); omega
            have h1t : ¬ u0 ≤ shiftPos n t (g.symm q.1) := by
              have := hnext_le u1 hu1_ltn u0 hu0C (by omega); omega
            by_cases hc2 : u0 ≤ u2
            · have h2s : u0 ≤ shiftPos n s q.2 := by omega
              rw [if_neg h1s, if_pos h2s] at hs_lt
              have hs1_lt : shiftPos n s q.1 < n := Nat.mod_lt _ hn_pos
              have hs2_lt : shiftPos n s q.2 < n := Nat.mod_lt _ hn_pos
              omega
            · have h2t : ¬ u0 ≤ shiftPos n t (g.symm q.2) := by
                have := hnext_le u2 hu2_ltn u0 hu0C (by omega); omega
              rw [if_neg h1t, if_neg h2t] at ht_lt
              omega
        · have hnx2 : nextC u2 ≤ u1 := hnext_le u2 hu2_ltn u1 (hprev_mem _) h21
          by_cases hc2 : u0 ≤ u2
          · have h1s : u0 ≤ shiftPos n s q.1 := by omega
            have h2s : u0 ≤ shiftPos n s q.2 := by omega
            rw [if_pos h1s, if_pos h2s] at hs_lt
            omega
          · have h2s : ¬ u0 ≤ shiftPos n s q.2 := by
              have := hnext_le u2 hu2_ltn u0 hu0C (by omega); omega
            have h2t : ¬ u0 ≤ shiftPos n t (g.symm q.2) := by
              have := hnext_le u2 hu2_ltn u0 hu0C (by omega); omega
            by_cases hc1 : u0 ≤ u1
            · have h1t : u0 ≤ shiftPos n t (g.symm q.1) := by omega
              rw [if_pos h1t, if_neg h2t] at ht_lt
              have ht1_lt : shiftPos n t (g.symm q.1) < n := Nat.mod_lt _ hn_pos
              have ht2_lt : shiftPos n t (g.symm q.2) < n := Nat.mod_lt _ hn_pos
              omega
            · have h1s : ¬ u0 ≤ shiftPos n s q.1 := by
                have := hnext_le u1 hu1_ltn u0 hu0C (by omega); omega
              rw [if_neg h1s, if_neg h2s] at hs_lt
              omega
      let fib (u : ℕ) : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => prevC (shiftPos n s x) = u)
      have hsub_bi : InvSet ⊆ Cs.biUnion (fun u => (fib u ×ˢ fib u).filter (fun q => shiftPos n s' q.1 < shiftPos n s' q.2)) := by
        intro q hq
        have hsame := hsame_u q hq
        have hu1C : prevC (shiftPos n s q.1) ∈ C := hprev_mem _
        have hu1lt : prevC (shiftPos n s q.1) < n := by
          have := hprev_le (shiftPos n s q.1); have : shiftPos n s q.1 < n := Nat.mod_lt _ hn_pos; omega
        rw [Finset.mem_biUnion]
        refine ⟨prevC (shiftPos n s q.1), Finset.mem_erase.mpr ⟨by omega, hu1C⟩, ?_⟩
        simp only [InvSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [fib, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨hsame.symm, hq.2.1⟩
      have hcard_le : InvSet.card ≤ ∑ u ∈ Cs, ((fib u ×ˢ fib u).filter (fun q => shiftPos n s' q.1 < shiftPos n s' q.2)).card :=
        (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
      have hfib_card (u : ℕ) (hu : u ∈ Cs) : (fib u).card = nextC u - u := by
        have hbij : (fib u).card = (Finset.Ico u (nextC u)).card := by
          refine Finset.card_bij (fun x _ => shiftPos n s x) ?_ ?_ ?_
          · intro x hx
            simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rw [Finset.mem_Ico]
            refine ⟨by rw [← hx]; exact hprev_le _, ?_⟩
            have h1 := hprev_lt_next (shiftPos n s x) (Nat.mod_lt _ hn_pos)
            rwa [hx] at h1
          · intro x1 _ x2 _ heq
            have h1 := shiftPos_add_mod hn_pos s x1
            have h2 := shiftPos_add_mod hn_pos s x2
            rw [heq] at h1
            exact Fin.ext (h1.symm.trans h2)
          · intro k hk
            rw [Finset.mem_Ico] at hk
            have hk_lt : k < n := by have := hnext_le_n u (hCs_lt u hu); omega
            let x : Fin n := ⟨(k + s) % n, Nat.mod_lt _ hn_pos⟩
            have hx_pos : shiftPos n s x = k := shiftPos_of_add_mod hn_pos s k hk_lt
            refine ⟨x, ?_, hx_pos⟩
            simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hx_pos]
            exact hprev_eq_of_mem u k (Finset.mem_erase.mp hu).2 (hCs_lt u hu) hk.1 hk.2
        rw [hbij, Nat.card_Ico]
      have hsum_fib : ∑ u ∈ Cs, (fib u).card = n := by
        have hdisj : Set.PairwiseDisjoint (Cs : Set ℕ) fib := by
          intro u1 _ u2 _ hne
          change Disjoint (fib u1) (fib u2)
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
          exact hne (hx1.symm.trans hx2)
        have huni : Cs.biUnion fib = Finset.univ := by
          ext x
          simp only [Finset.mem_biUnion, fib, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have hlt : prevC (shiftPos n s x) < n := by
            have := hprev_le (shiftPos n s x); have : shiftPos n s x < n := Nat.mod_lt _ hn_pos; omega
          exact ⟨prevC (shiftPos n s x), Finset.mem_erase.mpr ⟨by omega, hprev_mem _⟩, rfl⟩
        rw [← Finset.card_biUnion hdisj, huni, Finset.card_univ, Fintype.card_fin]
      have hpair_le (u : ℕ) (hu : u ∈ Cs) :
          2 * ((fib u ×ˢ fib u).filter (fun q => shiftPos n s' q.1 < shiftPos n s' q.2)).card ≤
            (fib u).card * (L - 1) := by
        have h1 := ordered_pairs_card_le n (shiftPos n s') (fib u) (fun x _ y _ heq => by
          have hx := shiftPos_add_mod hn_pos s' x
          have hy := shiftPos_add_mod hn_pos s' y
          rw [heq] at hx
          exact Fin.ext (hx.symm.trans hy))
        have h2 : (fib u).card ≤ L := by rw [hfib_card u hu]; exact hL_max u hu
        exact h1.trans (Nat.mul_le_mul_left _ (by omega))
      have h2inv : 2 * InvSet.card ≤ n * (L - 1) := by
        calc 2 * InvSet.card
            ≤ 2 * ∑ u ∈ Cs, ((fib u ×ˢ fib u).filter (fun q => shiftPos n s' q.1 < shiftPos n s' q.2)).card :=
              Nat.mul_le_mul_left 2 hcard_le
          _ = ∑ u ∈ Cs, 2 * ((fib u ×ˢ fib u).filter (fun q => shiftPos n s' q.1 < shiftPos n s' q.2)).card :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ u ∈ Cs, (fib u).card * (L - 1) := Finset.sum_le_sum hpair_le
          _ = (∑ u ∈ Cs, (fib u).card) * (L - 1) := (Finset.sum_mul _ _ _).symm
          _ = n * (L - 1) := by rw [hsum_fib]
      have harith : n * (L - 1) + 2 * (n / 2) ≤ 2 * (L * (n - L)) := by
        have hhalf_nat : 2 * (n / 2) ≤ n := by omega
        zify [show 1 ≤ L by omega, show L ≤ n by omega] at hhalf_nat ⊢
        nlinarith only [hhalf_nat, show (2 : ℤ) * (L : ℤ) ≤ (n : ℤ) by omega, show (2 : ℤ) ≤ (L : ℤ) by omega]
      change InvSet.card ≤ L * (n - L) - n / 2
      omega

theorem small_invariant_intervals_fin3 (n : ℕ) [NeZero n] (hn : 4 ≤ n)
    (g : Equiv.Perm (Fin n)) (s t : ℕ) (C : Finset ℕ)
    (h0 : 0 ∈ C) (hnn : n ∈ C) (hle : ∀ k ∈ C, k ≤ n)
    (hgap : ∀ u ∈ C, u < n → ∃ v ∈ C, u < v ∧ v - u ≤ (n + 1) / 2)
    (hinv : ∀ k ∈ C, ∀ x : Fin n,
      shiftPos n s x < k ↔ shiftPos n t (g.symm x) < k) :
    ∃ w : List (Fin 3),
      (w.map (fun c => if c = 0 then finRotate n else if c = 1 then (finRotate n)⁻¹ else Equiv.swap 0 1)).prod = g ∧
      w.length ≤ n * (n - 1) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨w, hw, hprod, hlen⟩ := small_invariant_intervals m (by omega) g s t C h0 hnn hle
    (fun u hu hult => by simpa [show m + 2 + 1 = m + 3 by omega] using hgap u hu hult) hinv
  let L := finRotate (m + 2)
  let X : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 1
  let enc : Equiv.Perm (Fin (m + 2)) → Fin 3 := fun x =>
    if x = L then 0 else if x = L⁻¹ then 1 else 2
  let dec : Fin 3 → Equiv.Perm (Fin (m + 2)) := fun c =>
    if c = 0 then L else if c = 1 then L⁻¹ else X
  have he (x : Equiv.Perm (Fin (m + 2))) (hx : x ∈ w) : dec (enc x) = x := by
    have hmem := hw x hx
    simp only [gens, List.mem_cons, List.not_mem_nil, or_false] at hmem
    change x = X ∨ x = L ∨ x = L⁻¹ at hmem
    dsimp only [enc]
    split_ifs with h0' h1'
    · simpa [dec] using h0'.symm
    · simpa [dec] using h1'.symm
    · simpa [dec] using (hmem.resolve_right (not_or.mpr ⟨h0', h1'⟩)).symm
  refine ⟨w.map enc, ?_, ?_⟩
  · change ((w.map enc).map dec).prod = g
    have hw' : (w.map enc).map dec = w := by
      rw [List.map_map, List.map_congr_left (f := dec ∘ enc) (g := id) (fun x hx => he x hx), List.map_id]
    rw [hw', hprod]
  · rw [List.length_map, show m + 2 - 1 = m + 1 by omega]
    exact hlen

end TwoSplit
end OMA.S_oeis_a186752

namespace Alaniya
open Finset
open scoped Fin.CommRing

section KappaOne

variable {n : ℕ} [NeZero n]

private lemma shiftPos_eq_sub_val {n : ℕ} [NeZero n] (u x : Fin n) :
    OMA.S_oeis_a186752.TwoSplit.shiftPos n u.val x = (x - u).val := by
  have hn : 0 < n := NeZero.pos n
  unfold OMA.S_oeis_a186752.TwoSplit.shiftPos
  rw [Nat.mod_eq_of_lt u.isLt]
  have hx := x.isLt
  have hu := u.isLt
  rw [Fin.val_sub]
  by_cases h : u.val ≤ x.val
  · rw [show x.val + (n - u.val) = (x.val - u.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    rw [show n - u.val + x.val = (x.val - u.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega), show n - u.val + x.val = x.val + (n - u.val) by omega,
      Nat.mod_eq_of_lt (by omega)]

private lemma natAbs_le_of_min_cond (D : Fin n → ℤ)
    (ht : (∑ i : Fin n, D i) = (n : ℤ))
    (hm : ∀ S : Finset (Fin n), 2 * (∑ i ∈ S, (D i - 1)) ≤ (S.card : ℤ) * ((n : ℤ) - (S.card : ℤ)))
    (i : Fin n) :
    -(n : ℤ) < D i ∧ D i ≤ ((n + 1) / 2 : ℕ) := by
  have hn : 0 < n := NeZero.pos n
  have hsum0 : (∑ j : Fin n, (D j - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sub_self]
  have h1 := hm {i}
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at h1
  have h2 := hm ({i}ᶜ : Finset (Fin n))
  have hcard : ({i}ᶜ : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  have hsum_c : (∑ j ∈ ({i}ᶜ : Finset (Fin n)), (D j - 1)) = -(D i - 1) := by
    have hsplit := Finset.sum_compl_add_sum ({i} : Finset (Fin n)) (fun j => D j - 1)
    rw [Finset.sum_singleton, hsum0] at hsplit
    linarith
  rw [hcard, hsum_c] at h2
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [hcast] at h2
  omega

private lemma sign_upper_kappa_one (D : Fin n → ℤ) (hn : 4 ≤ n)
    (ht : (∑ i : Fin n, D i) = (n : ℤ))
    (hm : ∀ S : Finset (Fin n), 2 * (∑ i ∈ S, (D i - 1)) ≤ (S.card : ℤ) * ((n : ℤ) - (S.card : ℤ)))
    (P : Finset (Fin n)) (hPsum : (∑ i ∈ P, D i) = (n : ℤ))
    (hκ : signMin D P = 1) :
    ∀ i ∈ P, 0 ≤ D i := by
  have hbd (i : Fin n) : D i < (n : ℤ) := by
    have := (natAbs_le_of_min_cond D ht hm i).2; omega
  have ha2 : 2 ≤ apos D P := by
    have hu : (n : ℤ) ≤ (apos D P : ℤ) * ((n : ℤ) - 1) := by
      calc (n : ℤ) = ∑ i ∈ P, D i := hPsum.symm
        _ ≤ ∑ i ∈ P.filter (fun i => 0 < D i), D i := by
            rw [Finset.sum_filter]
            exact Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
        _ ≤ ∑ _i ∈ P.filter (fun i => 0 < D i), ((n : ℤ) - 1) :=
            Finset.sum_le_sum (fun i _ => by have := hbd i; omega)
        _ = (apos D P : ℤ) * ((n : ℤ) - 1) := by simp [apos]; ring
    by_contra hlt
    have h1 : (apos D P : ℤ) ≤ 1 := by omega
    nlinarith only [hu, h1, show (4 : ℤ) ≤ (n : ℤ) by omega]
  let A := P.filter (fun i => 0 < D i)
  let B := P.filter (fun i => D i < 0)
  have hp : (∑ i ∈ P, ((D i).natAbs : ℤ)) + (∑ i ∈ P, D i) = 2 * ∑ i ∈ A, D i := by
    unfold A
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> omega
  have hneg : (∑ i ∈ P, ((D i).natAbs : ℤ)) - (∑ i ∈ P, D i) = -2 * ∑ i ∈ B, D i := by
    unfold B
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> omega
  rw [hPsum] at hp hneg
  have hup := hm A
  have hun := hm Bᶜ
  have hBv : B.card ≤ n := by simpa using Finset.card_le_univ B
  have hBc : (∑ i ∈ B, (D i - 1)) + (∑ i ∈ Bᶜ, (D i - 1)) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, ht]
    simp
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hup hBc
  rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hBv] at hun
  have hub1 : (∑ i ∈ P, ((D i).natAbs : ℤ)) ≤ ((A.card : ℤ) - 1) * ((n : ℤ) - A.card + 1) + 1 := by
    linarith
  have hub2 : (∑ i ∈ P, ((D i).natAbs : ℤ)) ≤ ((B.card : ℤ) + 1) * ((n : ℤ) - B.card - 1) + 1 := by
    linarith
  have hsum_le_n : (∑ i ∈ P, ((D i).natAbs : ℤ)) ≤ (n : ℤ) := by
    unfold signMin apos aneg at hκ
    change min (A.card - 1) (B.card + 1) = 1 at hκ
    have hcase : A.card - 1 = 1 ∨ B.card + 1 = 1 := by
      rcases min_choice (A.card - 1) (B.card + 1) with h | h <;> rw [h] at hκ
      · exact Or.inl hκ
      · exact Or.inr hκ
    rcases hcase with hA | hB
    · have hA2 : (A.card : ℤ) = 2 := by omega
      rw [hA2] at hub1; linarith
    · have hB0 : (B.card : ℤ) = 0 := by omega
      rw [hB0] at hub2; linarith
  have hsum_ge_n : (n : ℤ) ≤ ∑ i ∈ P, ((D i).natAbs : ℤ) := by
    rw [← hPsum]
    exact Finset.sum_le_sum (fun i _ => by omega)
  have hsum_eq : ∑ i ∈ P, (((D i).natAbs : ℤ) - D i) = 0 := by
    rw [Finset.sum_sub_distrib, hPsum]
    omega
  intro i hi
  have hnn : ∀ j ∈ P, 0 ≤ (((D j).natAbs : ℤ) - D j) := fun j _ => by omega
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_eq i hi
  omega

theorem kappa_one (n : ℕ) [NeZero n] (hn : 4 ≤ n)
    (p : Equiv.Perm (Fin n)) (c : Fin n) (D : Fin n → ℤ)
    (U : Finset (Fin n))
    (hv : Valid D)
    (hdest : ∀ i : Fin n, dest D i = c + p.symm i + 1)
    (ht : (∑ i : Fin n, D i) = (n : ℤ))
    (hm : ∀ S : Finset (Fin n), 2 * (∑ i ∈ S, (D i - 1)) ≤ (S.card : ℤ) * ((n : ℤ) - (S.card : ℤ)))
    (hU : Sealed D U)
    (hPsum : (∑ i ∈ Finset.univ \ U, D i) = (n : ℤ))
    (hPstab : Stable D (Finset.univ \ U))
    (hκ : signMin D (Finset.univ \ U) = 1) :
    ∃ w : List (Fin 3),
      (w.map (fun a => if a = 0 then finRotate n else if a = 1 then (finRotate n)⁻¹ else Equiv.swap 0 1)).prod = p ∧
      w.length ≤ n * (n - 1) / 2 := by
  have hn_pos : 0 < n := NeZero.pos n
  let P := Finset.univ \ U
  have hPnonneg : ∀ i ∈ P, 0 ≤ D i := sign_upper_kappa_one D hn ht hm P hPsum hκ
  have hbd (i : Fin n) : -(n : ℤ) < D i ∧ D i ≤ ((n + 1) / 2 : ℕ) :=
    natAbs_le_of_min_cond D ht hm i
  let P' := P.filter (fun i => 0 < D i)
  have hP'_sub : P' ⊆ P := Finset.filter_subset _ _
  have hP'_sum : (∑ i ∈ P', D i) = (n : ℤ) := by
    rw [← hPsum]
    change (∑ i ∈ P', D i) = (∑ i ∈ P, D i)
    apply Finset.sum_subset hP'_sub
    intro i hiP hiNot
    have hnn := hPnonneg i hiP
    have hnotpos : ¬ 0 < D i := fun h => hiNot (Finset.mem_filter.mpr ⟨hiP, h⟩)
    omega
  have hP'_ne : P'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hP'_sum
    omega
  have hP'_maps : ∀ i ∈ P', dest D i ∈ P' := by
    intro i hi
    have hiP : i ∈ P := hP'_sub hi
    have hpos : 0 < D i := (Finset.mem_filter.mp hi).2
    have hdiP : dest D i ∈ P := (hPstab i).mpr hiP
    refine Finset.mem_filter.mpr ⟨hdiP, ?_⟩
    have hnn := hPnonneg (dest D i) hdiP
    by_contra hle0
    have hz : D (dest D i) = 0 := by omega
    have hfix : dest D (dest D i) = dest D i := by
      change dest D i + (D (dest D i) : Fin n) = dest D i
      rw [hz]; simp
    have heq : dest D i = i := hv.1 hfix
    have hd0 : (D i : Fin n) = 0 := by
      unfold dest at heq
      have := add_left_cancel (a := i) (by simpa using heq)
      exact this
    have hdi_lt : D i < (n : ℤ) := by have := (hbd i).2; omega
    let k : ℕ := Int.toNat (D i)
    have hk_cast : (k : ℤ) = D i := Int.toNat_of_nonneg (by omega)
    have hk_pos : 0 < k := by omega
    have hk_lt : k < n := by omega
    have hk0 : (k : Fin n) = 0 := by rw [← Int.cast_natCast, hk_cast]; exact hd0
    have hkv := congrArg Fin.val hk0
    rw [Fin.val_natCast, Nat.mod_eq_of_lt hk_lt] at hkv
    have h0v : (0 : Fin n).val = 0 := rfl
    omega
  -- Pick `v0 ∈ P'` and define cuts `C = insert n (P'.image (fun v => (v - v0).val))`!
  obtain ⟨v0, hv0⟩ := hP'_ne
  let s : ℕ := v0.val
  let t : ℕ := (v0 - c).val
  let C : Finset ℕ := insert n (P'.image (fun v => (v - v0).val))
  have h0C : 0 ∈ C := by
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v0, hv0, ?_⟩)
    simp
  have hnC : n ∈ C := Finset.mem_insert_self _ _
  have hleC : ∀ k ∈ C, k ≤ n := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hmem
    · exact le_rfl
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hmem
      exact le_of_lt (v - v0).isLt
  -- For each `v ∈ P'`, let `nextP' v` be the next element of `C` strictly above `(v - v0).val`.
  let nextC (u : ℕ) (hu : u < n) : ℕ :=
    (C.filter (fun w => u < w)).min' ⟨n, Finset.mem_filter.mpr ⟨hnC, hu⟩⟩
  have hnext_gt (u : ℕ) (hu : u < n) : u < nextC u hu :=
    (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  have hnext_mem (u : ℕ) (hu : u < n) : nextC u hu ∈ C :=
    (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
  have hnext_le (u : ℕ) (hu : u < n) (w : ℕ) (hw : w ∈ C) (huw : u < w) : nextC u hu ≤ w :=
    Finset.min'_le _ w (Finset.mem_filter.mpr ⟨hw, huw⟩)
  -- Show `(D v).toNat ≥ nextC (v - v0).val - (v - v0).val` for every `v ∈ P'`, and sum of gaps is `n`!
  have hDv_ge (v : Fin n) (hvP : v ∈ P') :
      ((nextC (v - v0).val (v - v0).isLt - (v - v0).val : ℕ) : ℤ) ≤ D v := by
    have hpos : 0 < D v := (Finset.mem_filter.mp hvP).2
    have hlt : D v < (n : ℤ) := by have := (hbd v).2; omega
    let dv : ℕ := Int.toNat (D v)
    have hdv_cast : (dv : ℤ) = D v := Int.toNat_of_nonneg (by omega)
    have hdv_pos : 0 < dv := by omega
    have hdv_lt : dv < n := by omega
    by_cases hwrap : (v - v0).val + dv < n
    · have hdest_mem : dest D v ∈ P' := hP'_maps v hvP
      have hval_dest : (dest D v - v0).val = (v - v0).val + dv := by
        have heq : dest D v - v0 = (v - v0) + (dv : Fin n) := by
          unfold dest
          rw [← hdv_cast, Int.cast_natCast]
          abel
        rw [heq, Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hdv_lt, Nat.mod_eq_of_lt hwrap]
      have hmemC : (v - v0).val + dv ∈ C := by
        rw [← hval_dest]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨dest D v, hdest_mem, rfl⟩)
      have hle' := hnext_le (v - v0).val (v - v0).isLt ((v - v0).val + dv) hmemC (by omega)
      omega
    · have hle' := hnext_le (v - v0).val (v - v0).isLt n hnC (v - v0).isLt
      omega
  have hgap_sum : (∑ v ∈ P', ((nextC (v - v0).val (v - v0).isLt - (v - v0).val : ℕ) : ℤ)) = (n : ℤ) := by
    have hinj : Set.InjOn (fun v : Fin n => (v - v0).val) (P' : Set (Fin n)) := by
      intro a _ b _ h
      have := Fin.ext h
      exact sub_left_inj.mp this
    have h1 : (∑ v ∈ P', (nextC (v - v0).val (v - v0).isLt - (v - v0).val)) =
        ∑ u ∈ P'.image (fun v => (v - v0).val),
          if hu : u < n then nextC u hu - u else 0 := by
      rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      apply Finset.sum_congr rfl
      intro v _
      rw [dif_pos (v - v0).isLt]
    have hsum_nat : (∑ u ∈ P'.image (fun v => (v - v0).val),
        if hu : u < n then nextC u hu - u else 0) = n := by
      let S0 := P'.image (fun v => (v - v0).val)
      have hS0_sub : S0 ⊆ C := fun u hu => Finset.mem_insert_of_mem hu
      have hS0_lt : ∀ u ∈ S0, u < n := by
        intro u hu
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
        exact (v - v0).isLt
      have hC_eq : C = insert n S0 := rfl
      let prevC (k : ℕ) : ℕ :=
        (C.filter (fun u => u ≤ k)).max' ⟨0, Finset.mem_filter.mpr ⟨h0C, Nat.zero_le k⟩⟩
      let fib (u : ℕ) : Finset ℕ := (Finset.range n).filter (fun k => prevC k = u)
      have hfib_eq (u : ℕ) (hu : u ∈ S0) : fib u = Finset.Ico u (nextC u (hS0_lt u hu)) := by
        ext k
        simp only [fib, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        have hu_lt := hS0_lt u hu
        have hnx_le : nextC u hu_lt ≤ n := hleC _ (hnext_mem u hu_lt)
        constructor
        · rintro ⟨hk_lt, hpk⟩
          have h1 : u ≤ k := by
            rw [← hpk]
            exact (Finset.mem_filter.mp (Finset.max'_mem (C.filter (fun w => w ≤ k)) _)).2
          have h2 : k < nextC u hu_lt := by
            by_contra hge
            have hle1 : nextC u hu_lt ≤ prevC k :=
              Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hnext_mem u hu_lt, by omega⟩)
            have hgt1 := hnext_gt u hu_lt
            omega
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨by omega, le_antisymm ?_ ?_⟩
          · by_contra hgt
            have hp_mem : prevC k ∈ C :=
              (Finset.mem_filter.mp (Finset.max'_mem (C.filter (fun w => w ≤ k)) _)).1
            have hp_le : prevC k ≤ k :=
              (Finset.mem_filter.mp (Finset.max'_mem (C.filter (fun w => w ≤ k)) _)).2
            have hle1 := hnext_le u hu_lt (prevC k) hp_mem (by omega)
            omega
          · exact Finset.le_max' _ u (Finset.mem_filter.mpr ⟨hS0_sub hu, h1⟩)
      have hdisj : Set.PairwiseDisjoint (S0 : Set ℕ) fib := by
        intro u1 _ u2 _ hne
        change Disjoint (fib u1) (fib u2)
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [fib, Finset.mem_filter] at hk1 hk2
        exact hne (hk1.2.symm.trans hk2.2)
      have huni : S0.biUnion fib = Finset.range n := by
        ext k
        simp only [Finset.mem_biUnion, fib, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, _, hk, _⟩; exact hk
        · intro hk
          have hp_mem : prevC k ∈ C :=
            (Finset.mem_filter.mp (Finset.max'_mem (C.filter (fun w => w ≤ k)) _)).1
          have hp_le : prevC k ≤ k :=
            (Finset.mem_filter.mp (Finset.max'_mem (C.filter (fun w => w ≤ k)) _)).2
          have hp_S0 : prevC k ∈ S0 := by
            rcases Finset.mem_insert.mp hp_mem with heq | hmem
            · omega
            · exact hmem
          exact ⟨prevC k, hp_S0, hk, rfl⟩
      have hcard := Finset.card_biUnion hdisj
      rw [huni, Finset.card_range] at hcard
      change (∑ u ∈ S0, if hu : u < n then nextC u hu - u else 0) = n
      refine Eq.trans ?_ hcard.symm
      apply Finset.sum_congr rfl
      intro u hu
      rw [dif_pos (hS0_lt u hu), hfib_eq u hu, Nat.card_Ico]
    rw [← Nat.cast_sum, h1, hsum_nat]
  -- Hence `D v = nextC (v - v0).val - (v - v0).val` for EVERY `v ∈ P'`!
  have hDv_eq (v : Fin n) (hvP : v ∈ P') :
      D v = ((nextC (v - v0).val (v - v0).isLt - (v - v0).val : ℕ) : ℤ) := by
    have hdiff_sum : ∑ w ∈ P', (D w - ((nextC (w - v0).val (w - v0).isLt - (w - v0).val : ℕ) : ℤ)) = 0 := by
      rw [Finset.sum_sub_distrib, hP'_sum, hgap_sum, sub_self]
    have hnn : ∀ w ∈ P', 0 ≤ D w - ((nextC (w - v0).val (w - v0).isLt - (w - v0).val : ℕ) : ℤ) :=
      fun w hw => sub_nonneg.mpr (hDv_ge w hw)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff_sum v hvP
    omega
  -- Now verify `hgap` and `hinv` for `small_invariant_intervals_fin3`!
  apply OMA.S_oeis_a186752.TwoSplit.small_invariant_intervals_fin3 n hn p s t C h0C hnC hleC
  · intro u huC hu_lt
    rcases Finset.mem_insert.mp huC with rfl | hmem
    · omega
    · obtain ⟨v, hvP, rfl⟩ := Finset.mem_image.mp hmem
      refine ⟨nextC (v - v0).val (v - v0).isLt, hnext_mem _ hu_lt, hnext_gt _ hu_lt, ?_⟩
      have heq := hDv_eq v hvP
      have hle_half := (hbd v).2
      omega
  · -- Show every cut `k ∈ C` is invariant under `x ↦ c + p.symm x` (which equals `dest D x - 1`)!
    -- Equivalently, for every `x : Fin n`, `dest D x - 1` lies in the SAME interval of `C` as `x`!
    have hsame_cut (k : ℕ) (hkC : k ∈ C) (x : Fin n) :
        (x - v0).val < k ↔ (dest D x - 1 - v0).val < k := by
      -- Since `dest D x - 1 = c + p.symm x`, check `x ∈ P'` vs `x ∉ P'`!
      have hstep_in (y : Fin n) (hy : y ∈ P') :
          (y - v0).val < k ↔ (dest D y - 1 - v0).val < k := by
        have hdv := hDv_eq y hy
        have hpos : 0 < D y := (Finset.mem_filter.mp hy).2
        let dv : ℕ := nextC (y - v0).val (y - v0).isLt - (y - v0).val
        have hdv_pos : 1 ≤ dv := by have := hnext_gt (y - v0).val (y - v0).isLt; omega
        have hdv_le : (y - v0).val + dv ≤ n := by
          have := hleC _ (hnext_mem (y - v0).val (y - v0).isLt); omega
        have hval : (dest D y - 1 - v0).val = (y - v0).val + (dv - 1) := by
          have heq : dest D y - 1 - v0 = (y - v0) + ((dv - 1 : ℕ) : Fin n) := by
            unfold dest
            have hcast : ((dv - 1 : ℕ) : Fin n) = (D y : Fin n) - 1 := by
              rw [hdv, Int.cast_natCast, Nat.cast_sub hdv_pos, Nat.cast_one]
            rw [hcast]; abel
          rw [heq, Fin.val_add, Fin.val_cast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hval]
        constructor
        · intro hlt
          by_contra hge
          have hle_nx := hnext_le (y - v0).val (y - v0).isLt k hkC hlt
          omega
        · intro hlt; omega
      by_cases hxP' : x ∈ P'
      · exact hstep_in x hxP'
      · by_cases hx0 : D x = 0
        · -- `x ∉ P'` and `D x = 0`, so `(x - v0).val ∉ C` (cannot be 0 since `v0 ∈ P'`), hence `(x - v0).val ≥ 1`!
          have hx_ne : x ≠ v0 := fun heq => hxP' (heq ▸ hv0)
          have hx_pos : 0 < (x - v0).val := by
            have hne : x - v0 ≠ 0 := sub_ne_zero.mpr hx_ne
            exact Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
          have hx_notC : (x - v0).val ∉ C := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · have := (x - v0).isLt; omega
            · obtain ⟨v, hvP, hv_eq⟩ := Finset.mem_image.mp h2
              have : v = x := sub_left_inj.mp (Fin.ext hv_eq)
              exact hxP' (this ▸ hvP)
          have hval : (dest D x - 1 - v0).val = (x - v0).val - 1 := by
            have heq : dest D x - 1 - v0 = (x - v0) - 1 := by unfold dest; rw [hx0]; simp; abel
            rw [heq, Fin.val_sub_one_of_ne_zero (sub_ne_zero.mpr hx_ne)]
          rw [hval]
          constructor
          · intro hlt; omega
          · intro hlt
            by_contra hge
            have heq_k : (x - v0).val = k := by omega
            exact hx_notC (heq_k ▸ hkC)
        · -- `x ∉ P'` and `D x ≠ 0`, so `x ∈ U` (sealed!), hence no arrow from `x` touches `P'`!
          have hxU : x ∈ U := by
            by_contra hnotU
            have hxP : x ∈ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnotU⟩
            have hnn := hPnonneg x hxP
            exact hxP' (Finset.mem_filter.mpr ⟨hxP, by omega⟩)
          have havoid (b : Fin n) (hb : cross D b x) : b ∉ P' ∧ b + 1 ∉ P' := by
            have h1 := hU x hxU b hb
            exact ⟨fun h => (Finset.mem_sdiff.mp (hP'_sub h)).2 h1.1,
                   fun h => (Finset.mem_sdiff.mp (hP'_sub h)).2 h1.2⟩
          have hx_ne : x ≠ v0 := fun heq => (Finset.mem_sdiff.mp (hP'_sub hv0)).2 (heq ▸ hxU)
          have hx_pos : 0 < (x - v0).val :=
            Nat.pos_of_ne_zero (fun h => sub_ne_zero.mpr hx_ne (Fin.ext h))
          have hnot_in_C (y : Fin n) (hy : y ∉ P') : (y - v0).val ∉ C := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · have := (y - v0).isLt; omega
            · obtain ⟨v, hvP, hv_eq⟩ := Finset.mem_image.mp h2
              exact hy (sub_left_inj.mp (Fin.ext hv_eq) ▸ hvP)
          rcases lt_or_gt_of_ne hx0 with hneg | hpos
          · -- `D x < 0`: `-n < D x < 0`, let `d = (-D x).toNat`, `1 ≤ d < n`.
            let d : ℕ := Int.toNat (-D x)
            have hd_cast : (d : ℤ) = -D x := Int.toNat_of_nonneg (by omega)
            have hd_pos : 1 ≤ d := by omega
            have hd_lt : d < n := by have := (hbd x).1; omega
            -- For every `j` with `1 ≤ j ≤ d`, `b = x - j` satisfies `cross D b x`, so `b ∉ P'`!
            have hstep_notP' (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ d) : x - (j : Fin n) ∉ P' := by
              have hcr : cross D (x - (j : Fin n)) x := by
                right
                have heq : x - (x - (j : Fin n) + 1) = ((j - 1 : ℕ) : Fin n) := by
                  rw [Nat.cast_sub hj1, Nat.cast_one]; abel
                rw [heq, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
                omega
              exact (havoid _ hcr).1
            -- In particular `d < (x - v0).val` (since if `(x - v0).val ≤ d`, then `j = (x - v0).val` gives `x - j = v0 ∈ P'`, contradiction!)
            have hd_lt_pos : d < (x - v0).val := by
              by_contra hge
              have h1 : 1 ≤ (x - v0).val := hx_pos
              have h2 : (x - v0).val ≤ d := by omega
              have hnot := hstep_notP' (x - v0).val h1 h2
              have heq : x - ((x - v0).val : Fin n) = v0 := by
                rw [Fin.cast_val_eq_self]; abel
              rw [heq] at hnot
              exact hnot hv0
            have hval : (dest D x - 1 - v0).val = (x - v0).val - d - 1 := by
              have heq : dest D x - 1 - v0 = (x - v0) - ((d + 1 : ℕ) : Fin n) := by
                unfold dest
                have hcast : (D x : Fin n) = -((d : ℕ) : Fin n) := by
                  rw [← Int.cast_natCast, hd_cast]; push_cast; ring
                rw [hcast, Nat.cast_add, Nat.cast_one]; abel
              rw [heq, Fin.val_sub]
              have hlt1 : d + 1 < n := by omega
              rw [Fin.val_natCast, Nat.mod_eq_of_lt hlt1]
              have hle1 : d + 1 ≤ (x - v0).val := by omega
              rw [show n - (d + 1) + (x - v0).val = ((x - v0).val - d - 1) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hval]
            constructor
            · intro hlt; omega
            · intro hlt
              by_contra hge
              -- Then `(x - v0).val - d ≤ k ≤ (x - v0).val`, so `j = (x - v0).val - k` has `0 ≤ j ≤ d` and `x - j` has `((x - j) - v0).val = k ∈ C`!
              by_cases hk_eq : k = (x - v0).val
              · exact hnot_in_C x hxP' (hk_eq ▸ hkC)
              · let j := (x - v0).val - k
                have hj1 : 1 ≤ j := by omega
                have hj2 : j ≤ d := by omega
                have hnot := hstep_notP' j hj1 hj2
                have hval_j : (x - (j : Fin n) - v0).val = k := by
                  have heq : x - (j : Fin n) - v0 = (x - v0) - (j : Fin n) := by abel
                  rw [heq, Fin.val_sub, Fin.val_cast_of_lt (by omega)]
                  rw [show n - j + (x - v0).val = k + n by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                exact hnot_in_C (x - (j : Fin n)) hnot (hval_j ▸ hkC)
          · -- `D x > 0`: `1 ≤ d < n`. For `1 ≤ j ≤ d`, `b = x + (j - 1)` crosses, so `b + 1 = x + j ∉ P'`!
            let d : ℕ := Int.toNat (D x)
            have hd_cast : (d : ℤ) = D x := Int.toNat_of_nonneg (by omega)
            have hd_pos : 1 ≤ d := by omega
            have hd_lt : d < n := by have := (hbd x).2; omega
            have hstep_notP' (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ d) : x + (j : Fin n) ∉ P' := by
              have hcr : cross D (x + ((j - 1 : ℕ) : Fin n)) x := by
                left
                have heq : x + ((j - 1 : ℕ) : Fin n) - x = ((j - 1 : ℕ) : Fin n) := by abel
                rw [heq, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
                omega
              have h2 := (havoid _ hcr).2
              have heq2 : x + ((j - 1 : ℕ) : Fin n) + 1 = x + (j : Fin n) := by
                rw [Nat.cast_sub hj1, Nat.cast_one]; abel
              rwa [heq2] at h2
            -- In particular `(x - v0).val + d < n` (otherwise `j = n - (x - v0).val` has `1 ≤ j ≤ d` and `x + j = v0 ∈ P'`!)
            have hsum_lt : (x - v0).val + d < n := by
              by_contra hge
              let j := n - (x - v0).val
              have hj1 : 1 ≤ j := by have := (x - v0).isLt; omega
              have hj2 : j ≤ d := by omega
              have hnot := hstep_notP' j hj1 hj2
              have heq : x + (j : Fin n) = v0 := by
                have h1 : (j : Fin n) = -(x - v0) := by
                  rw [Nat.cast_sub (le_of_lt (x - v0).isLt), Fin.natCast_self, Fin.cast_val_eq_self]
                  abel
                rw [h1]; abel
              rw [heq] at hnot
              exact hnot hv0
            have hval : (dest D x - 1 - v0).val = (x - v0).val + (d - 1) := by
              have heq : dest D x - 1 - v0 = (x - v0) + ((d - 1 : ℕ) : Fin n) := by
                unfold dest
                have hcast : ((d - 1 : ℕ) : Fin n) = (D x : Fin n) - 1 := by
                  rw [Nat.cast_sub hd_pos, Nat.cast_one, ← Int.cast_natCast, hd_cast]
                rw [hcast]; abel
              rw [heq, Fin.val_add, Fin.val_cast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hval]
            constructor
            · intro hlt
              by_contra hge
              let j := k - (x - v0).val
              have hj1 : 1 ≤ j := by omega
              have hj2 : j ≤ d := by omega
              have hnot := hstep_notP' j hj1 hj2
              have hval_j : (x + (j : Fin n) - v0).val = k := by
                have heq : x + (j : Fin n) - v0 = (x - v0) + (j : Fin n) := by abel
                rw [heq, Fin.val_add, Fin.val_cast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
              exact hnot_in_C (x + (j : Fin n)) hnot (hval_j ▸ hkC)
            · intro hlt; omega
    intro k hkC x
    rw [shiftPos_eq_sub_val v0 x, shiftPos_eq_sub_val (v0 - c) (p.symm x)]
    have heq : p.symm x - (v0 - c) = dest D x - 1 - v0 := by
      have := hdest x
      linear_combination -this
    rw [heq]
    exact hsame_cut k hkC x

end KappaOne

end Alaniya


namespace Alaniya
open Finset
open scoped Fin.CommRing

theorem short_word (n : ℕ) [NeZero n] (hn : 4 ≤ n) (p : Equiv.Perm (Fin n)) :
    ∃ w : List (Fin 3), wordPerm n w = p ∧ w.length ≤ n * (n - 1) / 2 := by
  obtain ⟨c,E,hE,h0,hmin⟩ := exists_min_lift p
  let D := fun i => E i + 1
  have hd (i) : |D i - 1| ≤ (((n-1)/2:ℕ):ℤ) := by
    simpa [D] using min_lift_abs_le h0 hmin i
  have hD (i) : |D i| < (n:ℤ) := by
    have hh := abs_le.mp (hd i)
    rw [abs_lt]
    omega
  have hm (S : Finset (Fin n)) : 2 * ∑ i ∈ S, (D i - 1) ≤ (S.card : ℤ) * ((n:ℤ) - S.card) := by
    simpa [D] using hmin S
  have ht : ∑ i, D i = (n:ℤ) := by simp [D,sum_add_distrib,h0]
  have hdest (i) : dest D i = c + p.symm i + 1 := by
    rw [← hE i]
    simp [dest,D,add_assoc]
  have hv := valid_of_dest_eq_add_perm p (c+1) D fun i => by rw [hdest]; abel
  have he : EndOK D := dest_cross D
  have hf : FluxOK D := flux D hv hD
  obtain ⟨U,hu,hne,hmax⟩ := exists_periphery hv he hf ht
  by_cases hk : 2 ≤ signMin D (univ \ U)
  · obtain ⟨w,hw,hturn,hc⟩ := large_route hn hv ht hd hm hu hne hmax hk 0 c
    have hreal : Realizes E 0 w := by simpa [D] using hw
    obtain ⟨w',hw',hturn',_,hl⟩ := delete_exchanges (by omega) E 0 w hreal
    rw [zero_add] at hturn
    refine ⟨w',realizes_perm p E w' hw' (fun i => by rw [hturn',hturn,hE]),?_⟩
    rw [show inv D = inv E from inv_add_const _ _] at hc
    exact hl.trans_le hc
  · have hs : ∑ i ∈ univ \ U, D i = (n:ℤ) := by
      have h := sum_sdiff (f := D) (subset_univ U)
      rwa [ht,hu.zero hv he hf hne,add_zero] at h
    have hst := stable_diff stable_univ (hu.stable hv he)
    have hpos := sign_pos_two D (fun i => (abs_lt.mp (hD i)).2) _ hs
    apply kappa_one n hn p c D U hv hdest ht hm hu hs hst
    unfold signMin at *
    omega

theorem all_pairs (n : ℕ) [NeZero n] (hn : 4 ≤ n) (a b : Equiv.Perm (Fin n)) :
    ∃ w : List (Fin 3), a * (w.map (fun c =>
      if c = 0 then finRotate n else if c = 1 then (finRotate n)⁻¹ else Equiv.swap 0 1)).prod = b ∧
        w.length ≤ n * (n - 1) / 2 := by
  obtain ⟨w,hw,hl⟩ := short_word n hn (a⁻¹ * b)
  exact ⟨w, show a * wordPerm n w = b by rw [hw,mul_inv_cancel_left],hl⟩

end Alaniya

theorem OMA.solution : OMA.R_oeis_a186752_R1.H1 :=
  @Alaniya.all_pairs
