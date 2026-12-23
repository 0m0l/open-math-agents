import OMAStatements.S_mo_411889

open OMA.S_mo_411889

namespace OMA.P_mo_411889

def P {F : Type*} [Field F] (u v t : F) (a b : ℕ) : F :=
  (u ^ (a+1) * v ^ b - u ^ b * v ^ (a+1)) -
    t * (u ^ a * v ^ (b+1) - u ^ (b+1) * v ^ a)

def H {F : Type*} [Field F] (u v : F) (a b : ℕ) : F :=
  u ^ b * v ^ (a+1) - u ^ (a+1) * v ^ b

lemma R_mul {F : Type*} [Field F] (x : Fin 2 → F) (t : F)
    (hx : x 0 ≠ x 1) (a b : ℕ) :
    R x t ![a,b] * (x 0 - x 1) = P (x 0) (x 1) t a b := by
  have hn : (Equiv.refl (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have hh := DFunLike.congr_fun h (0 : Fin 2)
    simpa [Equiv.swap_apply_left] using hh
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {Equiv.refl (Fin 2), Equiv.swap 0 1} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    simp [hn]
  unfold R
  rw [hu, Finset.sum_insert (by simpa using hn), Finset.sum_singleton]
  simp [Fin.prod_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right]
  unfold P
  simp only [pow_succ]
  field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hx.symm]
  ring

lemma weighted {F : Type*} [Field F] (u v t : F) (ht : 1 + t ≠ 0)
    (d a b : ℕ) (hd : b-a=d) (hab : a<b) :
    (∑ j ∈ Finset.range (d/2),
      t^j * (if d=2*j+2 then (1+t)⁻¹ else 1) * P u v t (b-1-j) (a+1+j)) =
    H u v a b := by
  induction d using Nat.strong_induction_on generalizing a b with
  | _ d ih =>
    by_cases h1 : d=1
    · subst d
      have hb : b=a+1 := by omega
      simp [hb, H]
    by_cases h2 : d=2
    · rw [h2]
      have hb : b=a+2 := by omega
      have he : b-1=a+1 := by omega
      norm_num [Finset.sum_range_one, he]
      unfold P H
      rw [hb]
      field_simp [ht]
      ring
    have hr : d/2=(d-2)/2+1 := by omega
    have hrec := ih (d-2) (by omega) (a+1) (b-1) (by omega) (by omega)
    rw [hr, Finset.sum_range_succ']
    have htail :
        (∑ j ∈ Finset.range ((d-2)/2), t^(j+1) *
          (if d=2*(j+1)+2 then (1+t)⁻¹ else 1) *
          P u v t (b-1-(j+1)) (a+1+(j+1))) =
        t * (∑ j ∈ Finset.range ((d-2)/2), t^j *
          (if d-2=2*j+2 then (1+t)⁻¹ else 1) *
          P u v t (b-1-1-j) (a+1+1+j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [show (d=2*(j+1)+2) ↔ (d-2=2*j+2) by omega,
        show b-1-(j+1)=b-1-1-j by omega,
        show a+1+(j+1)=a+1+1+j by omega, pow_succ]
      ring
    rw [htail, hrec]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.add_zero,
      pow_zero, one_mul, if_neg h2, mul_one]
    unfold H P
    rw [show b-1+1=b by omega]
    ring

end OMA.P_mo_411889

open OMA.P_mo_411889

theorem OMA.solution : type_of% @OMA.S_mo_411889.main := by
  intro F inst x t hx ht a b hab
  apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
  have hs :
      (∑ j ∈ Finset.range ((b-a)/2), t^j *
        (if b-a=2*j+2 then (1+t)⁻¹ else 1) *
        R x t ![b-1-j,a+1+j]) * (x 0-x 1) =
      H (x 0) (x 1) a b := by
    rw [Finset.sum_mul]
    calc
      _ = ∑ j ∈ Finset.range ((b-a)/2), t^j *
          (if b-a=2*j+2 then (1+t)⁻¹ else 1) *
          P (x 0) (x 1) t (b-1-j) (a+1+j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [mul_assoc, R_mul x t hx]
      _ = _ := weighted _ _ _ ht (b-a) a b rfl hab
  rw [R_mul x t hx, sub_mul, mul_assoc, R_mul x t hx, mul_assoc, hs]
  unfold P H
  simp only [pow_succ]
  ring
