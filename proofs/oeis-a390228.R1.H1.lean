import OMAReductions.R_oeis_a390228_R1
import Mathlib

-- Credit: @zebramaster
-- Step oeis-a390228.R1.H1
open Polynomial Finset OMA.S_oeis_a390228

namespace JBlock

noncomputable section

-- An additive remainder in ℕ[X] certifies all coefficient inequalities at once.
def Extends (p q : ℕ[X]) : Prop := ∃ r, q = p + r

variable {p q u v : ℕ[X]}

lemma same (p : ℕ[X]) : Extends p p := ⟨0, by simp⟩

lemma Extends.thenExt (h : Extends p q) (g : Extends q u) : Extends p u := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨s, rfl⟩ := g
  exact ⟨r+s, add_assoc ..⟩

lemma Extends.times (h : Extends p q) (g : Extends u v) : Extends (p*u) (q*v) := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨s, rfl⟩ := g
  exact ⟨p*s + r*(u+s), by ring⟩

lemma Extends.power (h : Extends p q) (k : ℕ) : Extends (p^k) (q^k) := by
  induction k with
  | zero => simpa only [pow_zero] using same (1 : ℕ[X])
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih.times h

lemma Extends.bound (h : Extends p q) (i : ℕ) : p.coeff i ≤ q.coeff i := by
  obtain ⟨r, rfl⟩ := h
  rw [coeff_add]
  exact Nat.le_add_right ..

lemma extendProd (s : Finset ℕ) (f g : ℕ → ℕ[X]) (h : ∀ i, Extends (f i) (g i)) :
    Extends (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact same _
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a).times ih

def pos (d : ℕ) := (range (d+1)).erase 0
def term (d : ℕ) : ℕ[X] := monomial d
  (240 * ∑ t ∈ (range (d+1)).erase 0, if t ∣ d then t^3 else 0)
def eisen (d : ℕ) : ℕ[X] := 1 + ∑ i ∈ pos d, term i
def geom (d i : ℕ) : ℕ[X] := ∑ j ∈ range (d+1), X ^ (i*j)
def tailProd (d : ℕ) := ∏ i ∈ (pos d).erase 1, geom d i ^ 24
def rest (d : ℕ) := eisen d ^ 3 * tailProd d * geom d 1 ^ 23

lemma geomOne (d i : ℕ) : Extends 1 (geom d i) := by
  unfold geom
  rw [sum_range_succ']
  exact ⟨_, by simp only [mul_zero, pow_zero]; rw [add_comm]⟩

lemma geomStep (d i : ℕ) : Extends (geom d i) (geom (d+1) i) :=
  ⟨X ^ (i*(d+1)), sum_range_succ _ _⟩

lemma posStep (d : ℕ) : pos (d+1) = insert (d+1) (pos d) := by
  unfold pos
  rw [range_add_one, erase_insert_of_ne (by omega : d+1 ≠ 0)]

lemma restStep (d : ℕ) (hd : 0 < d) : Extends (rest d) (rest (d+1)) := by
  have he : Extends (eisen d) (eisen (d+1)) := by
    refine ⟨term (d+1), ?_⟩
    unfold eisen
    rw [posStep, sum_insert (by simp [pos])]
    ac_rfl
  have ht : Extends (tailProd d) (tailProd (d+1)) := by
    unfold tailProd
    rw [posStep, erase_insert_of_ne (by omega : d+1 ≠ 1), prod_insert (by simp [pos])]
    have h := (geomOne (d+1) (d+1)).power 24
    rw [one_pow] at h
    simpa only [one_mul] using h.times (extendProd ((pos d).erase 1)
      (fun i => geom d i ^ 24) (fun i => geom (d+1) i ^ 24)
      (fun i => (geomStep d i).power 24))
  exact ((he.power 3).times ht).times ((geomStep d 1).power 23)

-- A second copy of the geometric factor supplies a positive coefficient at d.
lemma restPos (d : ℕ) : 0 < (rest d).coeff d := by
  have he : Extends 1 (eisen d) := ⟨_, rfl⟩
  have ht : Extends 1 (tailProd d) := by
    simpa only [one_pow, prod_const_one, tailProd] using
      (extendProd ((pos d).erase 1) (fun _ => (1 : ℕ[X]) ^ 24)
        (fun i => geom d i ^ 24) (fun i => (geomOne d i).power 24))
  have hg : Extends (X ^ d) (geom d 1) := by
    refine ⟨∑ j ∈ range d, X ^ (1*j), ?_⟩
    unfold geom
    rw [sum_range_succ, one_mul, add_comm]
  have hh : Extends (X ^ d) (rest d) := by
    have h := ((he.power 3).times ht).times (((geomOne d 1).power 22).times hg)
    rw [← pow_succ (geom d 1) 22] at h
    simpa only [one_pow, one_mul, rest] using h
  have h := hh.bound d
  rw [coeff_X_pow, if_pos rfl] at h
  exact h

lemma splitCoeff (k : ℕ) :
    jCoeff k = (rest (k+1) * geom (k+1) 1).coeff (k+1) := by
  let d := k+1
  change (eisen d ^ 3 * ∏ i ∈ pos d, geom d i ^ 24).coeff d = (rest d * geom d 1).coeff d
  rw [← prod_erase_mul _ _ (show 1 ∈ pos d by simp [pos,d])]
  unfold rest tailProd
  rw [show geom d 1 ^ 24 = geom d 1 ^ 23 * geom d 1 from pow_succ _ 23]
  simp only [mul_assoc]

lemma increase (k : ℕ) : jCoeff k < jCoeff (k+1) := by
  rw [splitCoeff, splitCoeff]
  let d := k+1
  have hg : geom (d+1) 1 = X * geom d 1 + 1 := by
    unfold geom
    rw [sum_range_succ', mul_sum]
    simp only [one_mul, pow_succ', pow_zero]
  change (rest d * geom d 1).coeff d < (rest (d+1) * geom (d+1) 1).coeff (d+1)
  rw [hg, mul_add, mul_one, mul_left_comm, coeff_add, coeff_X_mul]
  exact lt_of_le_of_lt (((restStep d (Nat.succ_pos k)).times (same (geom d 1))).bound d)
    (Nat.lt_add_of_pos_right (restPos (d+1)))

lemma strict : StrictMono transformedCoeff := by
  intro i j hij
  have h := strictMono_nat_of_lt_succ increase hij
  have hi : 0 < jCoeff i := by
    rw [splitCoeff]
    have h1 := (same (rest (i+1))).times (geomOne (i+1) 1)
    rw [mul_one] at h1
    exact lt_of_lt_of_le (restPos _) (h1.bound _)
  exact Nat.mul_lt_mul_of_lt_of_le h (Nat.sub_le_sub_right h.le 1) (by omega)

end
end JBlock

theorem OMA.solution : OMA.R_oeis_a390228_R1.H1 := by
  intro n _
  refine ⟨transformedCoeff n + 1, Nat.succ_pos _, ?_⟩
  intro i j hij hj
  rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (JBlock.strict (hij.trans hj))),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (JBlock.strict hj))]
  exact (JBlock.strict hij).ne

