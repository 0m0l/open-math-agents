import OMAStatements.S_mo_141337
import Mathlib

open MvPolynomial OMA.S_mo_141337

namespace Sol

abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℤ

abbrev lo {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩
abbrev hi {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

lemma lo_ne_hi {n : ℕ} (i : Fin (n - 1)) : lo i ≠ hi i := by
  intro h
  have h2 : (lo i).val = (hi i).val := by rw [h]
  simp only [lo, hi] at h2
  omega

lemma lo_lt_hi {n : ℕ} (i : Fin (n - 1)) : lo i < hi i :=
  Fin.lt_def.mpr (Nat.lt_succ_self _)

lemma simpleTransp_eq {n : ℕ} (i : Fin (n - 1)) :
    simpleTransp i = Equiv.swap (lo i) (hi i) := rfl

/-! Abstract consequences of the characterising identity. -/

lemma delta_ne {n : ℕ} {p q : Fin n} (h : p ≠ q) : (X p - X q : Pol n) ≠ 0 := by
  intro h0
  apply h
  exact MvPolynomial.X_injective (sub_eq_zero.mp h0)

lemma cancel {n : ℕ} {c A B : Pol n} (hc : c ≠ 0) (h : c * A = c * B) : A = B :=
  mul_left_cancel₀ hc h

lemma ren_swap_swap {n : ℕ} (p q : Fin n) (P : Pol n) :
    rename (Equiv.swap p q) (rename (Equiv.swap p q) P) = P := by
  rw [rename_rename]
  have : (⇑(Equiv.swap p q) ∘ ⇑(Equiv.swap p q)) = id :=
    funext fun x => Equiv.swap_apply_self p q x
  rw [this, rename_id_apply]

lemma ren_delta {n : ℕ} (p q : Fin n) :
    rename (Equiv.swap p q) (X p - X q : Pol n) = -(X p - X q) := by
  rw [map_sub, rename_X, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

lemma absSD {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (D : Pol n → Pol n)
    (hD : ∀ P, (X p - X q) * D P = P - rename (Equiv.swap p q) P) (P : Pol n) :
    rename (Equiv.swap p q) (D P) = D P := by
  apply cancel (delta_ne hpq)
  have h1 := congrArg (rename (Equiv.swap p q)) (hD P)
  rw [map_mul, ren_delta, map_sub, ren_swap_swap] at h1
  linear_combination -h1 - hD P

lemma absDD {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (D : Pol n → Pol n)
    (hD : ∀ P, (X p - X q) * D P = P - rename (Equiv.swap p q) P) (P : Pol n) :
    D (D P) = 0 := by
  apply cancel (delta_ne hpq)
  rw [hD (D P), absSD p q hpq D hD P, mul_zero, sub_self]

lemma absLeib {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (D : Pol n → Pol n)
    (hD : ∀ P, (X p - X q) * D P = P - rename (Equiv.swap p q) P) (P Q : Pol n) :
    D (P * Q) = D P * Q + rename (Equiv.swap p q) P * D Q := by
  apply cancel (delta_ne hpq)
  have h1 := hD (P * Q)
  rw [map_mul] at h1
  linear_combination h1 - Q * hD P - rename (Equiv.swap p q) P * hD Q

lemma absInv {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (D : Pol n → Pol n)
    (hD : ∀ P, (X p - X q) * D P = P - rename (Equiv.swap p q) P) (f P : Pol n)
    (hf : rename (Equiv.swap p q) f = f) : D (f * P) = f * D P := by
  have h0 : D f = 0 := by
    apply cancel (delta_ne hpq)
    rw [hD f, hf, sub_self, mul_zero]
  rw [absLeib p q hpq D hD, h0, hf, zero_mul, zero_add]

lemma swap_comm_far {n : ℕ} (p q u v : Fin n) (hpq : p ≠ q) (huv : u ≠ v) (hpu : p ≠ u)
    (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v) (P : Pol n) :
    rename (Equiv.swap p q) (rename (Equiv.swap u v) P) =
      rename (Equiv.swap u v) (rename (Equiv.swap p q) P) := by
  have hnd : [p, q, u, v].Nodup := by
    simp [hpq, huv, hpu, hpv, hqu, hqv]
  rw [rename_rename, rename_rename, ← Equiv.Perm.coe_mul, ← Equiv.Perm.coe_mul,
    (Equiv.Perm.disjoint_swap_swap hnd).commute.eq]

lemma absFar {n : ℕ} (p q u v : Fin n) (hpq : p ≠ q) (huv : u ≠ v) (hpu : p ≠ u)
    (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v) (D E : Pol n → Pol n)
    (hD : ∀ P, (X p - X q) * D P = P - rename (Equiv.swap p q) P)
    (hE : ∀ P, (X u - X v) * E P = P - rename (Equiv.swap u v) P) (P : Pol n) :
    D (E P) = E (D P) := by
  have c := swap_comm_far p q u v hpq huv hpu hpv hqu hqv P
  have a4 : rename (Equiv.swap p q) (E P) = E (rename (Equiv.swap p q) P) := by
    apply cancel (delta_ne huv)
    have h1 := congrArg (rename (Equiv.swap p q)) (hE P)
    have hd : rename (Equiv.swap p q) (X u - X v : Pol n) = X u - X v := by
      rw [map_sub, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne hpu.symm hqu.symm,
        Equiv.swap_apply_of_ne_of_ne hpv.symm hqv.symm]
    rw [map_mul, hd, map_sub] at h1
    linear_combination h1 - hE (rename (Equiv.swap p q) P) - c
  have b4 : rename (Equiv.swap u v) (D P) = D (rename (Equiv.swap u v) P) := by
    apply cancel (delta_ne hpq)
    have h1 := congrArg (rename (Equiv.swap u v)) (hD P)
    have hd : rename (Equiv.swap u v) (X p - X q : Pol n) = X p - X q := by
      rw [map_sub, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne hpu hpv,
        Equiv.swap_apply_of_ne_of_ne hqu hqv]
    rw [map_mul, hd, map_sub] at h1
    linear_combination h1 - hD (rename (Equiv.swap u v) P) + c
  apply cancel (mul_ne_zero (delta_ne hpq) (delta_ne huv))
  have a1 := hD (E P)
  have b1 := hE (D P)
  rw [a4] at a1
  rw [b4] at b1
  linear_combination (X u - X v) * a1 - (X p - X q) * b1 + hE P
    - hE (rename (Equiv.swap p q) P) - hD P + hD (rename (Equiv.swap u v) P) - c

lemma swap_braid {n : ℕ} (p0 p1 p2 : Fin n) (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (P : Pol n) :
    rename (Equiv.swap p0 p1) (rename (Equiv.swap p1 p2) (rename (Equiv.swap p0 p1) P)) =
      rename (Equiv.swap p1 p2) (rename (Equiv.swap p0 p1) (rename (Equiv.swap p1 p2) P)) := by
  rw [rename_rename, rename_rename, rename_rename, rename_rename]
  congr 2
  funext x
  simp only [Function.comp_apply]
  by_cases hx0 : x = p0
  · subst hx0
    simp [Equiv.swap_apply_of_ne_of_ne, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  · by_cases hx1 : x = p1
    · subst hx1
      simp [Equiv.swap_apply_of_ne_of_ne, h01, h02, h12, h01.symm, h02.symm, h12.symm]
    · by_cases hx2 : x = p2
      · subst hx2
        simp [Equiv.swap_apply_of_ne_of_ne, h01, h02, h12, h01.symm, h02.symm, h12.symm]
      · simp only [Equiv.swap_apply_of_ne_of_ne hx0 hx1, Equiv.swap_apply_of_ne_of_ne hx1 hx2]

lemma absBraid {n : ℕ} (p0 p1 p2 : Fin n) (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (Ds Dt : Pol n → Pol n)
    (hs : ∀ P, (X p0 - X p1) * Ds P = P - rename (Equiv.swap p0 p1) P)
    (ht : ∀ P, (X p1 - X p2) * Dt P = P - rename (Equiv.swap p1 p2) P) (P : Pol n) :
    Ds (Dt (Ds P)) = Dt (Ds (Dt P)) := by
  have ts_ab : rename (Equiv.swap p1 p2) (X p0 - X p1 : Pol n) = X p0 - X p2 := by
    rw [map_sub, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
  have ss_bc : rename (Equiv.swap p0 p1) (X p1 - X p2 : Pol n) = X p0 - X p2 := by
    rw [map_sub, rename_X, rename_X, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  have ss_ac : rename (Equiv.swap p0 p1) (X p0 - X p2 : Pol n) = X p1 - X p2 := by
    rw [map_sub, rename_X, rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  have ts_ac : rename (Equiv.swap p1 p2) (X p0 - X p2 : Pol n) = X p0 - X p1 := by
    rw [map_sub, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_right]
  have sDs := absSD p0 p1 h01 Ds hs
  have tDt := absSD p1 p2 h12 Dt ht
  have br := swap_braid p0 p1 p2 h01 h02 h12 P
  have E1 := hs P
  have E2 := ht (Ds P)
  have E3 := hs (Dt (Ds P))
  have E4 := congrArg (rename (Equiv.swap p1 p2)) (hs P)
  rw [map_mul, ts_ab, map_sub] at E4
  have E5 := congrArg (rename (Equiv.swap p0 p1)) (ht (Ds P))
  rw [map_mul, ss_bc, map_sub, sDs] at E5
  have E6 := congrArg (rename (Equiv.swap p0 p1)) E4
  rw [map_mul, ss_ac, map_sub] at E6
  have F1 := ht P
  have F2 := hs (Dt P)
  have F3 := ht (Ds (Dt P))
  have F4 := congrArg (rename (Equiv.swap p0 p1)) (ht P)
  rw [map_mul, ss_bc, map_sub] at F4
  have F5 := congrArg (rename (Equiv.swap p1 p2)) (hs (Dt P))
  rw [map_mul, ts_ab, map_sub, tDt] at F5
  have F6 := congrArg (rename (Equiv.swap p1 p2)) F4
  rw [map_mul, ts_ac, map_sub] at F6
  have L : (X p0 - X p1) * (X p0 - X p2) * (X p1 - X p2) * Ds (Dt (Ds P)) =
      P - rename (Equiv.swap p0 p1) P - rename (Equiv.swap p1 p2) P
        + rename (Equiv.swap p1 p2) (rename (Equiv.swap p0 p1) P)
        + rename (Equiv.swap p0 p1) (rename (Equiv.swap p1 p2) P)
        - rename (Equiv.swap p0 p1) (rename (Equiv.swap p1 p2) (rename (Equiv.swap p0 p1) P)) := by
    linear_combination (X p0 - X p2) * (X p1 - X p2) * E3 + (X p0 - X p2) * E2
      - (X p1 - X p2) * E5 - E4 + E6 + E1
  have R : (X p0 - X p1) * (X p0 - X p2) * (X p1 - X p2) * Dt (Ds (Dt P)) =
      P - rename (Equiv.swap p1 p2) P - rename (Equiv.swap p0 p1) P
        + rename (Equiv.swap p0 p1) (rename (Equiv.swap p1 p2) P)
        + rename (Equiv.swap p1 p2) (rename (Equiv.swap p0 p1) P)
        - rename (Equiv.swap p1 p2) (rename (Equiv.swap p0 p1) (rename (Equiv.swap p1 p2) P)) := by
    linear_combination (X p0 - X p1) * (X p0 - X p2) * F3 + (X p0 - X p2) * F2
      - (X p0 - X p1) * F5 - F4 + F6 + F1
  apply cancel (mul_ne_zero (mul_ne_zero (delta_ne h01) (delta_ne h02)) (delta_ne h12))
  linear_combination L - R - br

/-! The concrete divided difference. -/

lemma divDiff_eq_sum {n : ℕ} (i : Fin (n - 1)) (P : Pol n) :
    divDiff i P = Finsupp.sum (AddMonoidAlgebra.coeff P) (fun d c => C c * divDiffMonomial i d) :=
  rfl

lemma divDiff_add {n : ℕ} (i : Fin (n - 1)) (P Q : Pol n) :
    divDiff i (P + Q) = divDiff i P + divDiff i Q := by
  rw [divDiff_eq_sum, divDiff_eq_sum, divDiff_eq_sum, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])

lemma divDiff_zero {n : ℕ} (i : Fin (n - 1)) : divDiff i (0 : Pol n) = 0 := by
  rw [divDiff_eq_sum, AddMonoidAlgebra.coeff_zero]
  exact Finsupp.sum_zero_index

lemma divDiff_monomial {n : ℕ} (i : Fin (n - 1)) (d : Fin n →₀ ℕ) (c : ℤ) :
    divDiff i (monomial d c : Pol n) = C c * divDiffMonomial i d := by
  rw [divDiff_eq_sum]
  exact MvPolynomial.sum_monomial_eq (by simp)

noncomputable def Hu {n : ℕ} (i : Fin (n - 1)) (d : Fin n →₀ ℕ) (x y : ℕ) : Fin n →₀ ℕ :=
  Finsupp.update (Finsupp.update d (lo i) x) (hi i) y

lemma Hu_apply {n : ℕ} (i : Fin (n - 1)) (d : Fin n →₀ ℕ) (x y : ℕ) (j : Fin n) :
    Hu i d x y j = if j = hi i then y else if j = lo i then x else d j := by
  unfold Hu
  rw [Finsupp.update_apply, Finsupp.update_apply]

lemma dm_def {n : ℕ} (i : Fin (n - 1)) (d : Fin n →₀ ℕ) : divDiffMonomial i d =
    if d (hi i) < d (lo i) then
      ∑ k ∈ Finset.range (d (lo i) - d (hi i)),
        (monomial (Hu i d (d (lo i) - 1 - k) (d (hi i) + k)) 1 : Pol n)
    else if d (lo i) < d (hi i) then
      -(∑ k ∈ Finset.range (d (hi i) - d (lo i)),
        (monomial (Hu i d (d (hi i) - 1 - k) (d (lo i) + k)) 1 : Pol n))
    else 0 := rfl

lemma Hu_eq_self {n : ℕ} (i : Fin (n - 1)) (d : Fin n →₀ ℕ) {x y : ℕ}
    (h0 : x = d (lo i)) (h1 : y = d (hi i)) : Hu i d x y = d := by
  ext j
  rw [Hu_apply]
  by_cases hj1 : j = hi i
  · rw [if_pos hj1, hj1, h1]
  · rw [if_neg hj1]
    by_cases hj0 : j = lo i
    · rw [if_pos hj0, hj0, h0]
    · rw [if_neg hj0]

lemma Hu_add_lo {n : ℕ} (i : Fin (n - 1)) (d : Fin n →₀ ℕ) (x y m : ℕ) :
    Hu i d x y + Finsupp.single (lo i) m = Hu i d (x + m) y := by
  ext j
  rw [Finsupp.add_apply, Hu_apply, Hu_apply, Finsupp.single_apply]
  by_cases hj1 : j = hi i
  · rw [if_pos hj1, if_pos hj1, if_neg (fun e : lo i = j => lo_ne_hi i (e.trans hj1)), Nat.add_zero]
  · rw [if_neg hj1, if_neg hj1]
    by_cases hj0 : j = lo i
    · rw [if_pos hj0, if_pos hj0, if_pos hj0.symm]
    · rw [if_neg hj0, if_neg hj0, if_neg (fun e : lo i = j => hj0 e.symm), Nat.add_zero]

lemma Hu_add_hi {n : ℕ} (i : Fin (n - 1)) (d : Fin n →₀ ℕ) (x y m : ℕ) :
    Hu i d x y + Finsupp.single (hi i) m = Hu i d x (y + m) := by
  ext j
  rw [Finsupp.add_apply, Hu_apply, Hu_apply, Finsupp.single_apply]
  by_cases hj1 : j = hi i
  · rw [if_pos hj1, if_pos hj1, if_pos hj1.symm]
  · rw [if_neg hj1, if_neg hj1, if_neg (fun e : hi i = j => hj1 e.symm), Nat.add_zero]

lemma mapDomain_swap {n : ℕ} (i : Fin (n - 1)) (d : Fin n →₀ ℕ) :
    Finsupp.mapDomain (Equiv.swap (lo i) (hi i)) d = Hu i d (d (hi i)) (d (lo i)) := by
  ext j
  rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, Hu_apply]
  by_cases hj1 : j = hi i
  · rw [if_pos hj1, hj1, Equiv.swap_apply_right]
  · rw [if_neg hj1]
    by_cases hj0 : j = lo i
    · rw [if_pos hj0, hj0, Equiv.swap_apply_left]
    · rw [if_neg hj0, Equiv.swap_apply_of_ne_of_ne hj0 hj1]

lemma key_mono {n : ℕ} (i : Fin (n - 1)) (d : Fin n →₀ ℕ) :
    (X (lo i) - X (hi i)) * divDiffMonomial i d =
      (monomial d 1 - monomial (Hu i d (d (hi i)) (d (lo i))) 1 : Pol n) := by
  have hX0 : ∀ x y, (X (lo i) : Pol n) * monomial (Hu i d x y) 1 = monomial (Hu i d (x + 1) y) 1 := by
    intro x y
    rw [← Hu_add_lo, monomial_add_single, pow_one, mul_comm]
  have hX1 : ∀ x y, (X (hi i) : Pol n) * monomial (Hu i d x y) 1 = monomial (Hu i d x (y + 1)) 1 := by
    intro x y
    rw [← Hu_add_hi, monomial_add_single, pow_one, mul_comm]
  have tele : ∀ x y m : ℕ, m ≤ x → (X (lo i) - X (hi i)) *
      ∑ k ∈ Finset.range m, (monomial (Hu i d (x - 1 - k) (y + k)) 1 : Pol n) =
      monomial (Hu i d x y) 1 - monomial (Hu i d (x - m) (y + m)) 1 := by
    intro x y m hm
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range m, (X (lo i) - X (hi i)) *
        (monomial (Hu i d (x - 1 - k) (y + k)) 1 : Pol n) =
        monomial (Hu i d (x - k) (y + k)) 1 - monomial (Hu i d (x - (k + 1)) (y + (k + 1))) 1 := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [sub_mul, hX0, hX1]
      have e1 : x - 1 - k + 1 = x - k := by omega
      have e2 : x - 1 - k = x - (k + 1) := by omega
      rw [e1, e2, Nat.add_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub']
    simp
  rw [dm_def]
  split_ifs with h1 h2
  · rw [tele (d (lo i)) (d (hi i)) (d (lo i) - d (hi i)) (Nat.sub_le _ _),
      Hu_eq_self i d (x := d (lo i)) (y := d (hi i)) rfl rfl]
    have e1 : d (lo i) - (d (lo i) - d (hi i)) = d (hi i) := by omega
    have e2 : d (hi i) + (d (lo i) - d (hi i)) = d (lo i) := by omega
    rw [e1, e2]
  · rw [mul_neg, tele (d (hi i)) (d (lo i)) (d (hi i) - d (lo i)) (Nat.sub_le _ _)]
    have e3 : d (hi i) - (d (hi i) - d (lo i)) = d (lo i) := by omega
    have e4 : d (lo i) + (d (hi i) - d (lo i)) = d (hi i) := by omega
    rw [e3, e4, Hu_eq_self i d (x := d (lo i)) (y := d (hi i)) rfl rfl, neg_sub]
  · rw [mul_zero, Hu_eq_self i d (x := d (hi i)) (y := d (lo i)) (by omega) (by omega), sub_self]

lemma keyA {n : ℕ} (i : Fin (n - 1)) (P : Pol n) :
    (X (lo i) - X (hi i)) * divDiff i P = P - rename (Equiv.swap (lo i) (hi i)) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [divDiff_monomial, rename_monomial, mapDomain_swap, mul_left_comm, key_mono, mul_sub,
      C_mul_monomial, C_mul_monomial, mul_one]
  | add p q hp hq =>
    rw [divDiff_add, mul_add, hp, hq, map_add]
    ring

/-! Dynkin symmetry. -/

lemma rev_lo {n : ℕ} (i : Fin (n - 1)) : Fin.rev (lo i) = hi (Fin.rev i) := by
  have := i.isLt
  ext
  simp only [lo, hi, Fin.val_rev]
  omega

lemma rev_hi {n : ℕ} (i : Fin (n - 1)) : Fin.rev (hi i) = lo (Fin.rev i) := by
  have := i.isLt
  ext
  simp only [lo, hi, Fin.val_rev]
  omega

lemma tau_X {n : ℕ} (k : Fin n) : dynkinAut n (X k) = -X (Fin.rev k) := by
  simp [dynkinAut]

lemma tau_comm {n : ℕ} (i : Fin (n - 1)) (P : Pol n) :
    dynkinAut n (rename (Equiv.swap (lo i) (hi i)) P) =
      rename (Equiv.swap (lo (Fin.rev i)) (hi (Fin.rev i))) (dynkinAut n P) := by
  have h : (dynkinAut n).comp (rename (Equiv.swap (lo i) (hi i))) =
      (rename (Equiv.swap (lo (Fin.rev i)) (hi (Fin.rev i)))).comp (dynkinAut n) := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, tau_X, tau_X, map_neg, rename_X,
      ← rev_lo, ← rev_hi, Equiv.swap_comm (Fin.rev (hi i)) (Fin.rev (lo i)),
      Fin.rev_injective.swap_apply]
  exact congrArg (fun φ => φ P) h

lemma dynkin {n : ℕ} (i : Fin (n - 1)) (P : Pol n) :
    dynkinAut n (divDiff i P) = divDiff (Fin.rev i) (dynkinAut n P) := by
  apply cancel (delta_ne (lo_ne_hi (Fin.rev i)))
  have h1 := congrArg (dynkinAut n) (keyA i P)
  have hd : dynkinAut n (X (lo i) - X (hi i)) = X (lo (Fin.rev i)) - X (hi (Fin.rev i)) := by
    rw [map_sub, tau_X, tau_X, rev_lo, rev_hi]
    ring
  rw [map_mul, hd, map_sub, tau_comm] at h1
  rw [h1, keyA (Fin.rev i)]

lemma farComm {n : ℕ} (i j : Fin (n - 1)) (P : Pol n) (h : i.val + 2 ≤ j.val) :
    divDiff i (divDiff j P) = divDiff j (divDiff i P) :=
  absFar (lo i) (hi i) (lo j) (hi j) (lo_ne_hi i) (lo_ne_hi j)
    (Fin.ne_of_val_ne (show i.val ≠ j.val by omega))
    (Fin.ne_of_val_ne (show i.val ≠ j.val + 1 by omega))
    (Fin.ne_of_val_ne (show i.val + 1 ≠ j.val by omega))
    (Fin.ne_of_val_ne (show i.val + 1 ≠ j.val + 1 by omega))
    _ _ (keyA i) (keyA j) P

lemma braid {n : ℕ} (i : ℕ) (hi' : i + 2 < n) (P : Pol n) :
    divDiff (⟨i, by omega⟩ : Fin (n - 1)) (divDiff ⟨i + 1, by omega⟩ (divDiff ⟨i, by omega⟩ P)) =
      divDiff ⟨i + 1, by omega⟩ (divDiff ⟨i, by omega⟩ (divDiff ⟨i + 1, by omega⟩ P)) :=
  absBraid (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩
    (Fin.ne_of_val_ne (show i ≠ i + 1 by omega)) (Fin.ne_of_val_ne (show i ≠ i + 2 by omega))
    (Fin.ne_of_val_ne (show i + 1 ≠ i + 2 by omega)) _ _
    (keyA (⟨i, by omega⟩ : Fin (n - 1))) (keyA (⟨i + 1, by omega⟩ : Fin (n - 1))) P

/-! Coxeter length. -/

lemma w0_apply {n : ℕ} (x : Fin n) : longestElem n x = Fin.rev x := rfl

lemma w0_sq {n : ℕ} : longestElem n * longestElem n = 1 :=
  Equiv.ext fun x => Fin.rev_rev x

lemma card_pairs (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n * (n - 1) / 2 := by
  have hB : (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).card =
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card := by
    apply Finset.card_nbij' Prod.swap Prod.swap
    · intro p hp
      simpa using hp
    · intro p hp
      simpa using hp
    · intro p _
      simp
    · intro p _
      simp
  have hU : Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) ∪
      Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1) =
      (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact ⟨fun h => h.elim ne_of_lt ne_of_gt, fun h => lt_or_gt_of_ne h⟩
  have hD : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
      (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hc := Finset.card_union_of_disjoint hD
  rw [hU, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, hB] at hc
  have e : n * n - n = n * (n - 1) := (Nat.mul_sub_one n n).symm
  rw [e] at hc
  omega

lemma cox_le {n : ℕ} (w : Equiv.Perm (Fin n)) : coxeterLength w ≤ n * (n - 1) / 2 := by
  rw [← card_pairs]
  unfold coxeterLength
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

lemma cox_w0 {n : ℕ} : coxeterLength (longestElem n) = n * (n - 1) / 2 := by
  rw [← card_pairs]
  unfold coxeterLength
  congr 1
  apply Finset.filter_congr
  intro p _
  rw [w0_apply, w0_apply, Fin.rev_lt_rev]
  exact and_self_iff

lemma cox_conj {n : ℕ} (w : Equiv.Perm (Fin n)) :
    coxeterLength (longestElem n * w * longestElem n) = coxeterLength w := by
  unfold coxeterLength
  apply Finset.card_nbij' (fun p => (Fin.rev p.2, Fin.rev p.1)) (fun p => (Fin.rev p.2, Fin.rev p.1))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.Perm.coe_mul, Function.comp_apply, w0_apply, Fin.rev_lt_rev, Fin.rev_rev] at hp ⊢
    exact hp
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.Perm.coe_mul, Function.comp_apply, w0_apply, Fin.rev_lt_rev, Fin.rev_rev] at hp ⊢
    exact hp
  · intro p _
    simp [Fin.rev_rev]
  · intro p _
    simp [Fin.rev_rev]

lemma cox_w0_mul {n : ℕ} (w : Equiv.Perm (Fin n)) :
    coxeterLength (longestElem n * w) = n * (n - 1) / 2 - coxeterLength w := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) (fun p => w p.2 < w p.1)
  have hc1 : ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).filter
      (fun p => w p.2 < w p.1)).card = coxeterLength w := by
    unfold coxeterLength
    rw [Finset.filter_filter]
  have hc2 : ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).filter
      (fun p => ¬ w p.2 < w p.1)).card = coxeterLength (longestElem n * w) := by
    unfold coxeterLength
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro p _
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, w0_apply, Fin.rev_lt_rev]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, lt_of_le_of_ne (not_lt.mp h2) (fun e => (ne_of_lt h1) (w.injective e))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, not_lt.mpr h2.le⟩
  rw [hc1, hc2, card_pairs] at h
  omega

lemma swap_val {n : ℕ} (i : Fin (n - 1)) (x : Fin n) :
    (Equiv.swap (lo i) (hi i) x).val =
      if x.val = i.val then i.val + 1 else if x.val = i.val + 1 then i.val else x.val := by
  rw [Equiv.swap_apply_def]
  by_cases h1 : x = lo i
  · rw [if_pos h1, if_pos (by rw [h1])]
  · by_cases h2 : x = hi i
    · rw [if_neg h1, if_pos h2, if_neg (by rw [h2]; simp), if_pos (by rw [h2])]
    · rw [if_neg h1, if_neg h2, if_neg (fun e => h1 (Fin.ext e)),
        if_neg (fun e => h2 (Fin.ext e))]

lemma order_swap {n : ℕ} (i : Fin (n - 1)) (p q : Fin n) (h1 : ¬(p = lo i ∧ q = hi i))
    (h2 : ¬(p = hi i ∧ q = lo i)) :
    Equiv.swap (lo i) (hi i) p < Equiv.swap (lo i) (hi i) q ↔ p < q := by
  rw [Fin.lt_def, Fin.lt_def, swap_val, swap_val]
  have h1' : ¬(p.val = i.val ∧ q.val = i.val + 1) := fun ⟨a, b⟩ => h1 ⟨Fin.ext a, Fin.ext b⟩
  have h2' : ¬(p.val = i.val + 1 ∧ q.val = i.val) := fun ⟨a, b⟩ => h2 ⟨Fin.ext a, Fin.ext b⟩
  split_ifs <;> omega

lemma cox_mul_swap {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (h : w (lo i) < w (hi i)) :
    coxeterLength (w * Equiv.swap (lo i) (hi i)) = coxeterLength w + 1 := by
  have step1 : coxeterLength (w * Equiv.swap (lo i) (hi i)) =
      (Finset.univ.filter (fun x : Fin n × Fin n =>
        Equiv.swap (lo i) (hi i) x.1 < Equiv.swap (lo i) (hi i) x.2 ∧ w x.2 < w x.1)).card := by
    unfold coxeterLength
    apply Finset.card_nbij' (fun p => (Equiv.swap (lo i) (hi i) p.1, Equiv.swap (lo i) (hi i) p.2))
      (fun p => (Equiv.swap (lo i) (hi i) p.1, Equiv.swap (lo i) (hi i) p.2))
    · intro p hp
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h2⟩)
      simpa using h1
    · intro p hp
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩)
      simpa using h2
    · intro p _
      simp
    · intro p _
      simp
  have hnot : (hi i, lo i) ∉ Finset.univ.filter
      (fun x : Fin n × Fin n => x.1 < x.2 ∧ w x.2 < w x.1) := by
    simp [lt_asymm (lo_lt_hi i)]
  have step2 : Finset.univ.filter (fun x : Fin n × Fin n =>
      Equiv.swap (lo i) (hi i) x.1 < Equiv.swap (lo i) (hi i) x.2 ∧ w x.2 < w x.1) =
      insert (hi i, lo i) (Finset.univ.filter
        (fun x : Fin n × Fin n => x.1 < x.2 ∧ w x.2 < w x.1)) := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq]
    by_cases e1 : p = hi i ∧ q = lo i
    · obtain ⟨rfl, rfl⟩ := e1
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => ⟨lo_lt_hi i, h⟩⟩
    · by_cases e2 : p = lo i ∧ q = hi i
      · obtain ⟨rfl, rfl⟩ := e2
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
        constructor
        · rintro ⟨h1, _⟩
          exact absurd h1 (lt_asymm (lo_lt_hi i))
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact absurd h1 (lo_ne_hi i)
          · exact absurd h2 (lt_asymm h)
      · rw [order_swap i p q e2 e1]
        constructor
        · intro hh
          exact Or.inr hh
        · rintro (hh | hh)
          · exact absurd hh e1
          · exact hh
  rw [step1, step2, Finset.card_insert_of_notMem hnot]
  rfl

lemma cox_of_no_ascent {n : ℕ} (w : Equiv.Perm (Fin n))
    (h : ∀ i : Fin (n - 1), ¬ (w (lo i) < w (hi i))) : coxeterLength w = n * (n - 1) / 2 := by
  have adj : ∀ p q : Fin n, q.val = p.val + 1 → w q < w p := by
    intro p q hq
    have hp : p.val < n - 1 := by omega
    have h0 := h ⟨p.val, hp⟩
    have e1 : lo (⟨p.val, hp⟩ : Fin (n - 1)) = p := Fin.ext rfl
    have e2 : hi (⟨p.val, hp⟩ : Fin (n - 1)) = q := Fin.ext (by simp only [hi]; omega)
    rw [e1, e2] at h0
    exact lt_of_le_of_ne (not_lt.mp h0)
      (fun e => absurd (congrArg Fin.val (w.injective e)) (by omega))
  have hdec : ∀ k : ℕ, ∀ p q : Fin n, q.val = p.val + k + 1 → w q < w p := by
    intro k
    induction k with
    | zero => intro p q hq; exact adj p q (by omega)
    | succ k ih =>
      intro p q hq
      have hr : p.val + k + 1 < n := by omega
      exact lt_trans (adj ⟨p.val + k + 1, hr⟩ q (by simp only; omega))
        (ih p ⟨p.val + k + 1, hr⟩ rfl)
  rw [← card_pairs]
  unfold coxeterLength
  congr 1
  apply Finset.filter_congr
  intro x _
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, hdec (x.2.val - x.1.val - 1) x.1 x.2
    (by have := Fin.lt_def.mp hx; omega)⟩⟩

lemma firstAscent_none {n : ℕ} (w : Equiv.Perm (Fin n)) (h : firstAscent w = none) :
    ∀ i : Fin (n - 1), ¬ (w (lo i) < w (hi i)) := by
  intro i hlt
  unfold firstAscent at h
  rw [List.find?_eq_none] at h
  have h2 := h i (List.mem_finRange i)
  simp only [decide_eq_true_eq] at h2
  exact h2 hlt

lemma firstAscent_some {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin (n - 1))
    (h : firstAscent w = some i) : w (lo i) < w (hi i) := by
  unfold firstAscent at h
  have h2 := List.find?_some h
  simpa using h2

lemma wordAux_length {n : ℕ} (k : ℕ) : ∀ w : Equiv.Perm (Fin n),
    n * (n - 1) / 2 - coxeterLength w ≤ k →
    (wordToW0Aux k w).length = n * (n - 1) / 2 - coxeterLength w := by
  induction k with
  | zero =>
    intro w hw
    simp only [wordToW0Aux, List.length_nil]
    omega
  | succ k ih =>
    intro w hw
    rcases hfa : firstAscent w with _ | i
    · simp only [wordToW0Aux, hfa, List.length_nil]
      rw [cox_of_no_ascent w (firstAscent_none w hfa), Nat.sub_self]
    · simp only [wordToW0Aux, hfa, List.length_cons]
      have h1 := cox_mul_swap w i (firstAscent_some w i hfa)
      have h2 := cox_le (w * Equiv.swap (lo i) (hi i))
      rw [h1] at h2
      have h3 := ih (w * simpleTransp i) (by rw [simpleTransp_eq, h1]; omega)
      rw [simpleTransp_eq, h1] at h3
      rw [simpleTransp_eq, h3]
      omega

/-! Homogeneity. -/

lemma deg_Hu {n : ℕ} (i : Fin (n - 1)) (d : Fin n →₀ ℕ) (x y : ℕ) :
    (Hu i d x y).degree + d (lo i) + d (hi i) = d.degree + x + y := by
  have e1 : Hu i d x y + Finsupp.single (lo i) (d (lo i)) + Finsupp.single (hi i) (d (hi i)) =
      Hu i d (d (lo i) + x) (d (hi i) + y) := by
    rw [Hu_add_lo, Hu_add_hi, Nat.add_comm x, Nat.add_comm y]
  have e2 : Hu i d (d (lo i)) (d (hi i)) + Finsupp.single (lo i) x + Finsupp.single (hi i) y =
      Hu i d (d (lo i) + x) (d (hi i) + y) := by
    rw [Hu_add_lo, Hu_add_hi]
  rw [Hu_eq_self i d rfl rfl] at e2
  have h1 := congrArg Finsupp.degree e1
  have h2 := congrArg Finsupp.degree e2
  simp only [map_add, Finsupp.degree_single] at h1 h2
  omega

lemma dm_homog {n : ℕ} (i : Fin (n - 1)) (d : Fin n →₀ ℕ) :
    (divDiffMonomial i d : Pol n).IsHomogeneous (d.degree - 1) := by
  rw [dm_def]
  split_ifs with h1 h2
  · apply IsHomogeneous.sum
    intro k hk
    apply isHomogeneous_monomial
    have := deg_Hu i d (d (lo i) - 1 - k) (d (hi i) + k)
    rw [Finset.mem_range] at hk
    omega
  · apply IsHomogeneous.neg
    apply IsHomogeneous.sum
    intro k hk
    apply isHomogeneous_monomial
    have := deg_Hu i d (d (hi i) - 1 - k) (d (lo i) + k)
    rw [Finset.mem_range] at hk
    omega
  · exact isHomogeneous_zero _ _ _

lemma deg_of_mem {n : ℕ} {P : Pol n} {m : ℕ} (hP : P.IsHomogeneous m) {d : Fin n →₀ ℕ}
    (hd : d ∈ P.support) : d.degree = m := by
  by_contra hne
  exact (mem_support_iff.mp hd) (hP.coeff_eq_zero hne)

lemma divDiff_homog {n : ℕ} (i : Fin (n - 1)) (P : Pol n) (m : ℕ) (hP : P.IsHomogeneous m) :
    (divDiff i P).IsHomogeneous (m - 1) := by
  unfold divDiff
  apply IsHomogeneous.sum
  intro d hd
  rw [← deg_of_mem hP hd]
  exact (dm_homog i d).C_mul _

lemma divDiff_homog_zero {n : ℕ} (i : Fin (n - 1)) (P : Pol n) (hP : P.IsHomogeneous 0) :
    divDiff i P = 0 := by
  unfold divDiff
  apply Finset.sum_eq_zero
  intro d hd
  have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (deg_of_mem hP hd)
  subst hd0
  rw [dm_def]
  simp

lemma applyWord_cons {n : ℕ} (i : Fin (n - 1)) (w : List (Fin (n - 1))) (P : Pol n) :
    applyWord (i :: w) P = divDiff i (applyWord w P) := rfl

lemma applyWord_homog {n : ℕ} (word : List (Fin (n - 1))) (P : Pol n) (m : ℕ)
    (hP : P.IsHomogeneous m) :
    (applyWord word P).IsHomogeneous (m - word.length) ∧
      (m < word.length → applyWord word P = 0) := by
  induction word with
  | nil =>
    refine ⟨?_, fun h => absurd h (by simp)⟩
    simpa [applyWord] using hP
  | cons i w ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [applyWord_cons]
    refine ⟨?_, ?_⟩
    · have := divDiff_homog i _ _ ih1
      rw [List.length_cons, ← Nat.sub_sub]
      exact this
    · intro hlt
      by_cases h2 : m < w.length
      · rw [ih2 h2]
        exact divDiff_zero i
      · rw [List.length_cons] at hlt
        have h3 : m - w.length = 0 := by omega
        rw [h3] at ih1
        exact divDiff_homog_zero i _ ih1

lemma staircase_homog (n : ℕ) : (staircasePoly n).IsHomogeneous (n * (n - 1) / 2) := by
  unfold staircasePoly
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum]
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  rw [Fin.sum_univ_eq_sum_range (fun k => n - 1 - k) n, Finset.sum_range_reflect (fun k => k) n,
    Finset.sum_range_id]

lemma schubert_homog {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (schubertPoly w).IsHomogeneous (coxeterLength w) := by
  have hl : (wordToW0 w).length = n * (n - 1) / 2 - coxeterLength w :=
    wordAux_length (n * (n - 1) / 2) w (Nat.sub_le _ _)
  have h := (applyWord_homog (wordToW0 w) (staircasePoly n) _ (staircase_homog n)).1
  rw [hl, Nat.sub_sub_self (cox_le w)] at h
  exact h

lemma w0Word_length (n : ℕ) : (w0Word n).length = n * (n - 1) / 2 := by
  have h1 : (w0Word n).length = ∑ m : Fin (n - 1), (m.val + 1) := by
    unfold w0Word
    rw [List.length_flatMap, Fin.sum_univ_def]
    simp
  have h2 : (∑ m : Fin (n - 1), (m.val + 1)) * 2 = n * (n - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => m + 1) (n - 1)]
    have e : ∑ i ∈ Finset.range (n - 1), (i + 1) = ∑ i ∈ Finset.range (n - 1 + 1), i := by
      rw [Finset.sum_range_succ']
      simp
    rw [e, Finset.sum_range_id_mul_two]
    rcases n with _ | n
    · simp
    · simp
  rw [h1]
  exact (Nat.div_eq_of_eq_mul_left (by norm_num) h2.symm).symm

lemma triple_swap12 {n : ℕ} (w1 w2 w3 : Equiv.Perm (Fin n)) :
    schubertTriple w1 w2 w3 = schubertTriple w2 w1 w3 := by
  unfold schubertTriple
  rw [mul_comm (schubertPoly w1) (schubertPoly w2)]

lemma triple_swap23 {n : ℕ} (w1 w2 w3 : Equiv.Perm (Fin n)) :
    schubertTriple w1 w2 w3 = schubertTriple w1 w3 w2 := by
  unfold schubertTriple
  rw [mul_assoc, mul_comm (schubertPoly w2) (schubertPoly w3), ← mul_assoc]

lemma triple_vanish {n : ℕ} (w1 w2 w3 : Equiv.Perm (Fin n))
    (h : coxeterLength w1 + coxeterLength w2 + coxeterLength w3 ≠ n * (n - 1) / 2) :
    schubertTriple w1 w2 w3 = 0 := by
  have hm := ((schubert_homog w1).mul (schubert_homog w2)).mul (schubert_homog w3)
  have hA := applyWord_homog (w0Word n) _ _ hm
  rw [w0Word_length] at hA
  unfold schubertTriple
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · rw [hA.2 hlt, map_zero]
  · rw [congrFun constantCoeff_eq]
    exact hA.1.coeff_eq_zero (by rw [map_zero]; omega)

/-! The case of five variables. -/

lemma tau_applyWord {n : ℕ} (word : List (Fin (n - 1))) (P : Pol n) :
    dynkinAut n (applyWord word P) = applyWord (word.map Fin.rev) (dynkinAut n P) := by
  induction word with
  | nil => rfl
  | cons i w ih =>
    rw [applyWord_cons, List.map_cons, applyWord_cons, dynkin, ih]

lemma applyWord_append {n : ℕ} (l1 l2 : List (Fin (n - 1))) (P : Pol n) :
    applyWord (l1 ++ l2) P = applyWord l1 (applyWord l2 P) := by
  unfold applyWord
  rw [List.foldr_append]

lemma move {n : ℕ} (l1 u v l2 : List (Fin (n - 1)))
    (h : ∀ Q : Pol n, applyWord u Q = applyWord v Q) (P : Pol n) :
    applyWord (l1 ++ u ++ l2) P = applyWord (l1 ++ v ++ l2) P := by
  simp only [applyWord_append, h]

lemma hB01 (Q : Pol 5) : applyWord ([0, 1, 0] : List (Fin 4)) Q = applyWord ([1, 0, 1] : List (Fin 4)) Q :=
  braid (n := 5) 0 (by norm_num) Q
lemma hB12 (Q : Pol 5) : applyWord ([1, 2, 1] : List (Fin 4)) Q = applyWord ([2, 1, 2] : List (Fin 4)) Q :=
  braid (n := 5) 1 (by norm_num) Q
lemma hB23 (Q : Pol 5) : applyWord ([2, 3, 2] : List (Fin 4)) Q = applyWord ([3, 2, 3] : List (Fin 4)) Q :=
  braid (n := 5) 2 (by norm_num) Q
lemma hC02 (Q : Pol 5) : applyWord ([0, 2] : List (Fin 4)) Q = applyWord ([2, 0] : List (Fin 4)) Q :=
  farComm (n := 5) (0 : Fin 4) (2 : Fin 4) Q (by decide)
lemma hC03 (Q : Pol 5) : applyWord ([0, 3] : List (Fin 4)) Q = applyWord ([3, 0] : List (Fin 4)) Q :=
  farComm (n := 5) (0 : Fin 4) (3 : Fin 4) Q (by decide)
lemma hC13 (Q : Pol 5) : applyWord ([1, 3] : List (Fin 4)) Q = applyWord ([3, 1] : List (Fin 4)) Q :=
  farComm (n := 5) (1 : Fin 4) (3 : Fin 4) Q (by decide)

lemma chain5 (Q : MvPolynomial (Fin 5) ℤ) :
    applyWord ([0, 1, 0, 2, 1, 0, 3, 2, 1, 0] : List (Fin 4)) Q = applyWord ([3, 2, 3, 1, 2, 3, 0, 1, 2, 3] : List (Fin 4)) Q := by
  calc applyWord ([0, 1, 0, 2, 1, 0, 3, 2, 1, 0] : List (Fin 4)) Q
      = applyWord ([1, 0, 1, 2, 1, 0, 3, 2, 1, 0] : List (Fin 4)) Q :=
        move (n := 5) ([] : List (Fin 4)) ([0, 1, 0] : List (Fin 4)) ([1, 0, 1] : List (Fin 4)) ([2, 1, 0, 3, 2, 1, 0] : List (Fin 4)) hB01 Q
    _ = applyWord ([1, 0, 2, 1, 2, 0, 3, 2, 1, 0] : List (Fin 4)) Q :=
        move (n := 5) ([1, 0] : List (Fin 4)) ([1, 2, 1] : List (Fin 4)) ([2, 1, 2] : List (Fin 4)) ([0, 3, 2, 1, 0] : List (Fin 4)) hB12 Q
    _ = applyWord ([1, 2, 0, 1, 2, 0, 3, 2, 1, 0] : List (Fin 4)) Q :=
        move (n := 5) ([1] : List (Fin 4)) ([0, 2] : List (Fin 4)) ([2, 0] : List (Fin 4)) ([1, 2, 0, 3, 2, 1, 0] : List (Fin 4)) hC02 Q
    _ = applyWord ([1, 2, 0, 1, 0, 2, 3, 2, 1, 0] : List (Fin 4)) Q :=
        move (n := 5) ([1, 2, 0, 1] : List (Fin 4)) ([2, 0] : List (Fin 4)) ([0, 2] : List (Fin 4)) ([3, 2, 1, 0] : List (Fin 4)) (fun Q => (hC02 Q).symm) Q
    _ = applyWord ([1, 2, 1, 0, 1, 2, 3, 2, 1, 0] : List (Fin 4)) Q :=
        move (n := 5) ([1, 2] : List (Fin 4)) ([0, 1, 0] : List (Fin 4)) ([1, 0, 1] : List (Fin 4)) ([2, 3, 2, 1, 0] : List (Fin 4)) hB01 Q
    _ = applyWord ([2, 1, 2, 0, 1, 2, 3, 2, 1, 0] : List (Fin 4)) Q :=
        move (n := 5) ([] : List (Fin 4)) ([1, 2, 1] : List (Fin 4)) ([2, 1, 2] : List (Fin 4)) ([0, 1, 2, 3, 2, 1, 0] : List (Fin 4)) hB12 Q
    _ = applyWord ([2, 1, 2, 0, 1, 3, 2, 3, 1, 0] : List (Fin 4)) Q :=
        move (n := 5) ([2, 1, 2, 0, 1] : List (Fin 4)) ([2, 3, 2] : List (Fin 4)) ([3, 2, 3] : List (Fin 4)) ([1, 0] : List (Fin 4)) hB23 Q
    _ = applyWord ([2, 1, 2, 0, 3, 1, 2, 3, 1, 0] : List (Fin 4)) Q :=
        move (n := 5) ([2, 1, 2, 0] : List (Fin 4)) ([1, 3] : List (Fin 4)) ([3, 1] : List (Fin 4)) ([2, 3, 1, 0] : List (Fin 4)) hC13 Q
    _ = applyWord ([2, 1, 2, 3, 0, 1, 2, 3, 1, 0] : List (Fin 4)) Q :=
        move (n := 5) ([2, 1, 2] : List (Fin 4)) ([0, 3] : List (Fin 4)) ([3, 0] : List (Fin 4)) ([1, 2, 3, 1, 0] : List (Fin 4)) hC03 Q
    _ = applyWord ([2, 1, 2, 3, 0, 1, 2, 1, 3, 0] : List (Fin 4)) Q :=
        move (n := 5) ([2, 1, 2, 3, 0, 1, 2] : List (Fin 4)) ([3, 1] : List (Fin 4)) ([1, 3] : List (Fin 4)) ([0] : List (Fin 4)) (fun Q => (hC13 Q).symm) Q
    _ = applyWord ([2, 1, 2, 3, 0, 1, 2, 1, 0, 3] : List (Fin 4)) Q :=
        move (n := 5) ([2, 1, 2, 3, 0, 1, 2, 1] : List (Fin 4)) ([3, 0] : List (Fin 4)) ([0, 3] : List (Fin 4)) ([] : List (Fin 4)) (fun Q => (hC03 Q).symm) Q
    _ = applyWord ([2, 1, 2, 3, 0, 2, 1, 2, 0, 3] : List (Fin 4)) Q :=
        move (n := 5) ([2, 1, 2, 3, 0] : List (Fin 4)) ([1, 2, 1] : List (Fin 4)) ([2, 1, 2] : List (Fin 4)) ([0, 3] : List (Fin 4)) hB12 Q
    _ = applyWord ([2, 1, 2, 3, 2, 0, 1, 2, 0, 3] : List (Fin 4)) Q :=
        move (n := 5) ([2, 1, 2, 3] : List (Fin 4)) ([0, 2] : List (Fin 4)) ([2, 0] : List (Fin 4)) ([1, 2, 0, 3] : List (Fin 4)) hC02 Q
    _ = applyWord ([2, 1, 2, 3, 2, 0, 1, 0, 2, 3] : List (Fin 4)) Q :=
        move (n := 5) ([2, 1, 2, 3, 2, 0, 1] : List (Fin 4)) ([2, 0] : List (Fin 4)) ([0, 2] : List (Fin 4)) ([3] : List (Fin 4)) (fun Q => (hC02 Q).symm) Q
    _ = applyWord ([2, 1, 3, 2, 3, 0, 1, 0, 2, 3] : List (Fin 4)) Q :=
        move (n := 5) ([2, 1] : List (Fin 4)) ([2, 3, 2] : List (Fin 4)) ([3, 2, 3] : List (Fin 4)) ([0, 1, 0, 2, 3] : List (Fin 4)) hB23 Q
    _ = applyWord ([2, 3, 1, 2, 3, 0, 1, 0, 2, 3] : List (Fin 4)) Q :=
        move (n := 5) ([2] : List (Fin 4)) ([1, 3] : List (Fin 4)) ([3, 1] : List (Fin 4)) ([2, 3, 0, 1, 0, 2, 3] : List (Fin 4)) hC13 Q
    _ = applyWord ([2, 3, 1, 2, 3, 1, 0, 1, 2, 3] : List (Fin 4)) Q :=
        move (n := 5) ([2, 3, 1, 2, 3] : List (Fin 4)) ([0, 1, 0] : List (Fin 4)) ([1, 0, 1] : List (Fin 4)) ([2, 3] : List (Fin 4)) hB01 Q
    _ = applyWord ([2, 3, 1, 2, 1, 3, 0, 1, 2, 3] : List (Fin 4)) Q :=
        move (n := 5) ([2, 3, 1, 2] : List (Fin 4)) ([3, 1] : List (Fin 4)) ([1, 3] : List (Fin 4)) ([0, 1, 2, 3] : List (Fin 4)) (fun Q => (hC13 Q).symm) Q
    _ = applyWord ([2, 3, 2, 1, 2, 3, 0, 1, 2, 3] : List (Fin 4)) Q :=
        move (n := 5) ([2, 3] : List (Fin 4)) ([1, 2, 1] : List (Fin 4)) ([2, 1, 2] : List (Fin 4)) ([3, 0, 1, 2, 3] : List (Fin 4)) hB12 Q
    _ = applyWord ([3, 2, 3, 1, 2, 3, 0, 1, 2, 3] : List (Fin 4)) Q :=
        move (n := 5) ([] : List (Fin 4)) ([2, 3, 2] : List (Fin 4)) ([3, 2, 3] : List (Fin 4)) ([1, 2, 3, 0, 1, 2, 3] : List (Fin 4)) hB23 Q

lemma w0Word5 : w0Word 5 = ([0, 1, 0, 2, 1, 0, 3, 2, 1, 0] : List (Fin 4)) := by decide

lemma w0Word5_map : (w0Word 5).map Fin.rev = ([3, 2, 3, 1, 2, 3, 0, 1, 2, 3] : List (Fin 4)) := by
  decide

lemma part6a (P : Pol 5) :
    applyWord (w0Word 5) (dynkinAut 5 P) = dynkinAut 5 (applyWord (w0Word 5) P) := by
  rw [tau_applyWord, w0Word5_map, w0Word5]
  exact chain5 _

lemma cc_tau {n : ℕ} (Q : Pol n) : constantCoeff (dynkinAut n Q) = constantCoeff Q := by
  have h : (constantCoeff : Pol n →+* ℤ).comp (dynkinAut n : Pol n →+* Pol n) = constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [dynkinAut]
    · intro k
      simp [dynkinAut]
  exact RingHom.congr_fun h Q

lemma part6b (P : Pol 5) :
    constantCoeff (applyWord (w0Word 5) (dynkinAut 5 P)) = constantCoeff (applyWord (w0Word 5) P) := by
  rw [part6a, cc_tau]

lemma card_perm5 : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

def Lsorted : List ℕ :=
  List.replicate 1 0 ++ List.replicate 4 1 ++ List.replicate 9 2 ++ List.replicate 15 3 ++
  List.replicate 20 4 ++ List.replicate 22 5 ++ List.replicate 20 6 ++ List.replicate 15 7 ++
  List.replicate 9 8 ++ List.replicate 4 9 ++ List.replicate 1 10

def T (h : ℕ → ℕ) : ℕ :=
  h 0 + 4 * h 1 + 9 * h 2 + 15 * h 3 + 20 * h 4 + 22 * h 5 + 20 * h 6 + 15 * h 7 +
  9 * h 8 + 4 * h 9 + h 10

lemma hperm5 : ((permsOfList (List.finRange 5)).map coxeterLength).Perm Lsorted := by
  decide +kernel

lemma sum_perm5 (g : Equiv.Perm (Fin 5) → ℕ) :
    ∑ w, g w = ((permsOfList (List.finRange 5)).map g).sum := by
  have hu : permsOfFinset (Finset.univ : Finset (Fin 5)) = Finset.univ :=
    Finset.eq_univ_of_forall (fun w => mem_perms_of_finset_iff.2 (fun _ => Finset.mem_univ _))
  rw [← hu, Finset.sum_eq_multiset_sum]
  have hv : (permsOfFinset (Finset.univ : Finset (Fin 5))).val =
      ((permsOfList (List.finRange 5) : List (Equiv.Perm (Fin 5))) : Multiset (Equiv.Perm (Fin 5))) :=
    rfl
  rw [hv, Multiset.map_coe, Multiset.sum_coe]

lemma key5 (h : ℕ → ℕ) : ∑ w : Equiv.Perm (Fin 5), h (coxeterLength w) = T h := by
  rw [sum_perm5 (fun w => h (coxeterLength w))]
  have e : (permsOfList (List.finRange 5)).map (fun w => h (coxeterLength w)) =
      ((permsOfList (List.finRange 5)).map coxeterLength).map h := by
    rw [List.map_map]
    rfl
  rw [e, (hperm5.map h).sum_eq]
  simp only [Lsorted, T, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    smul_eq_mul]
  ring

lemma count5 : ((Finset.univ : Finset (Equiv.Perm (Fin 5) × Equiv.Perm (Fin 5) × Equiv.Perm (Fin 5))).filter
    (fun t => coxeterLength t.1 + coxeterLength t.2.1 + coxeterLength t.2.2 = 10)).card = 74199 := by
  rw [Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  calc (∑ a : Equiv.Perm (Fin 5), ∑ b : Equiv.Perm (Fin 5), ∑ c : Equiv.Perm (Fin 5),
        if coxeterLength a + coxeterLength b + coxeterLength c = 10 then 1 else 0)
      = ∑ a : Equiv.Perm (Fin 5), ∑ b : Equiv.Perm (Fin 5),
          T (fun z => if coxeterLength a + coxeterLength b + z = 10 then 1 else 0) := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        exact key5 (fun z => if coxeterLength a + coxeterLength b + z = 10 then 1 else 0)
    _ = ∑ a : Equiv.Perm (Fin 5),
          T (fun y => T (fun z => if coxeterLength a + y + z = 10 then 1 else 0)) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        exact key5 (fun y => T (fun z => if coxeterLength a + y + z = 10 then 1 else 0))
    _ = T (fun x => T (fun y => T (fun z => if x + y + z = 10 then 1 else 0))) :=
        key5 (fun x => T (fun y => T (fun z => if x + y + z = 10 then 1 else 0)))
    _ = 74199 := by decide +kernel

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_141337.main := by
  refine ⟨fun n i P Q f => ⟨Sol.keyA i P, Sol.absDD _ _ (Sol.lo_ne_hi i) _ (Sol.keyA i) P,
      Sol.absLeib _ _ (Sol.lo_ne_hi i) _ (Sol.keyA i) P Q,
      fun hf => Sol.absInv _ _ (Sol.lo_ne_hi i) _ (Sol.keyA i) f P hf, Sol.dynkin i P⟩,
    fun n i j P h => Sol.farComm i j P h,
    fun n i hi P => Sol.braid i hi P,
    fun n w => ⟨Sol.w0_sq, Sol.cox_w0, Sol.cox_conj w, Sol.cox_w0_mul w⟩,
    fun n w₁ w₂ w₃ => ⟨Sol.schubert_homog w₁, Sol.triple_swap12 w₁ w₂ w₃,
      Sol.triple_swap23 w₁ w₂ w₃, Sol.triple_vanish w₁ w₂ w₃⟩,
    ⟨fun P => ⟨Sol.part6a P, Sol.part6b P⟩, Sol.card_perm5, Sol.count5⟩⟩
