/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit f92803dfff58a40abe99b05892b5eef27eb3687c).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a172671.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a172671

namespace Rec172671
open scoped BigOperators
open MvPolynomial
abbrev J := Fin 6
abbrev Poly := MvPolynomial J ℚ
abbrev Row := {v : J → Fin 3 // (∑ j, (v j).val) = 2}
abbrev Pair := {p : J × J // p.1 ≤ p.2}
def rowFun (p : J × J) (j : J) : Fin 3 :=
  ⟨(if j = p.1 then 1 else 0) + (if j = p.2 then 1 else 0), by split <;> split <;> omega⟩
lemma rowSum (p : J × J) : (∑ j, (rowFun p j).val) = 2 := by
  simp [rowFun, Finset.sum_add_distrib]
def rowOf (p : Pair) : Row := ⟨rowFun p, rowSum p⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma rowBij : Function.Bijective rowOf := by constructor <;> decide
noncomputable def enc (d : J → ℕ) : J →₀ ℕ := Finsupp.equivFunOnFinite.symm d
@[simp] lemma enc_apply (d : J → ℕ) (i : J) : enc d i = d i := by simp [enc]
noncomputable def P : Poly := ∑ v : Row, monomial (enc (fun j => (v.val j).val)) 1
noncomputable def S : Poly := ∑ j : J, X j
lemma pairMono (p : Pair) : monomial (enc (fun j => ((rowOf p).val j).val)) (1 : ℚ) = X p.val.1 * X p.val.2 := by
  rw [X, X, monomial_mul, one_mul]
  apply congrArg (fun m => monomial m (1 : ℚ))
  ext j
  simp [rowOf, rowFun, Finsupp.single_apply, eq_comm]
lemma half_two : (C (2⁻¹ : ℚ) : Poly) * 2 = 1 := by
  rw [show (2 : Poly) = C (2 : ℚ) by exact (map_ofNat C 2).symm, ← map_mul]
  norm_num
lemma P_eq : P = C (1/2 : ℚ) * (S^2 + ∑ j : J, X j^2) := by
  classical
  have hp : P = ∑ x : J × J, if x.1 ≤ x.2 then X x.1 * X x.2 else 0 := by
    rw [P, ← (Equiv.ofBijective rowOf rowBij).sum_comp]
    simp only [Equiv.ofBijective_apply, pairMono]
    rw [← Finset.sum_subtype ((Finset.univ : Finset (J × J)).filter (fun x => x.1 ≤ x.2)) (by simp) (fun x : J × J => (X x.1 * X x.2 : Poly)), Finset.sum_filter]
  have hh : S^2 + (∑ j : J, (X j : Poly)^2) = 2 * P := by
    rw [hp, Fintype.sum_prod_type]
    simp [S, Fin.sum_univ_succ]
    ring
  rw [hh, ← mul_assoc]
  simp only [one_div, half_two, one_mul]
lemma pderivP (i : J) : pderiv i P = S + X i := by
  have hS : pderiv i S = 1 := by simp [S, map_sum, pderiv_X, Pi.single_apply]
  have hX : pderiv i (∑ j : J, (X j : Poly)^2) = 2 * X i := by
    simp [map_sum, pderiv_X, Pi.single_apply, mul_ite]
  rw [P_eq, pderiv_C_mul, map_add, hX, pderiv_pow, hS]
  simp only [Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat, one_div]
  rw [← mul_add, ← mul_assoc, half_two, one_mul]
lemma pren (e : Equiv.Perm J) : rename e P = P := by
  have hS : rename e S = S := by
    simpa [S, map_sum] using Equiv.sum_comp e (fun j => (X j : Poly))
  rw [P_eq, map_mul, map_add, map_pow, hS, map_sum, rename_C]
  simp only [map_pow, rename_X]
  rw [Equiv.sum_comp e (fun j => (X j : Poly)^2)]
noncomputable def f (n : ℕ) : ℚ := ↑n.factorial
@[simp] lemma f_succ (n : ℕ) : f (n+1) = (n+1 : ℚ) * f n := by simp [f, Nat.factorial_succ]
lemma f_ne (n : ℕ) : f n ≠ 0 := by simp [f, Nat.factorial_ne_zero]
noncomputable def W (r : ℕ) (m : J →₀ ℕ) : ℚ := (P^r).coeff m * (∏ j, f (m j)) / f r
lemma W_perm (r : ℕ) (e : Equiv.Perm J) (d : J → ℕ) : W r (enc (d ∘ e)) = W r (enc d) := by
  have hh : enc d = Finsupp.mapDomain e (enc (d ∘ e)) := by
    ext j
    obtain ⟨k, rfl⟩ := e.surjective j
    simp [Finsupp.mapDomain_apply e.injective]
  unfold W
  have he : (P^r).coeff (enc d) = (P^r).coeff (enc (d ∘ e)) := by
    rw [hh]
    simpa only [map_pow, pren] using coeff_rename_mapDomain e e.injective (P^r) (enc (d ∘ e))
  simp [he, Function.comp_def, Equiv.prod_comp e (fun j => f (d j))]
lemma coeffCount (r : ℕ) (d : J → ℕ) : (P^r).coeff (enc d) = (Fintype.card {A : Fin r → Row // ∀ j, (∑ i, ((A i).val j).val) = d j} : ℚ) := by
  classical
  have hp : P^r = ∑ A : Fin r → Row, ∏ i, monomial (enc (fun j => ((A i).val j).val)) (1 : ℚ) := by
    calc
      _ = ∏ _ : Fin r, P := by simp
      _ = _ := by rw [P, Finset.prod_univ_sum]; simp
  rw [hp, coeff_sum]
  have hm (A : Fin r → Row) (s : Finset (Fin r)) : (∏ i ∈ s, monomial (enc (fun j => ((A i).val j).val)) (1 : ℚ)) = monomial (∑ i ∈ s, enc (fun j => ((A i).val j).val)) (1 : ℚ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [hi, ih, monomial_mul]
  have he (A : Fin r → Row) : (∑ i, enc (fun j => ((A i).val j).val)) = enc d ↔ ∀ j, (∑ i, ((A i).val j).val) = d j := by
    rw [DFunLike.ext_iff]
    simp [Finsupp.finsetSum_apply]
  simp only [hm, coeff_monomial, he, ← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun A : Fin r → Row => ∀ j, (∑ i, ((A i).val j).val) = d j)
    (Finset.univ.filter (fun A : Fin r → Row => ∀ j, (∑ i, ((A i).val j).val) = d j)) (by simp) (fun _ => (1:ℚ))]
  all_goals first | infer_instance | simp
lemma W_diag (n : ℕ) : W (3*n) (enc (fun _ => n)) = (OMA.S_oeis_a172671.a n : ℚ) * f n ^ 6 / f (3*n) := by
  classical
  unfold W
  rw [coeffCount]
  simp only [enc_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold OMA.S_oeis_a172671.a
  let e : {A : Fin (3*n) → Row // ∀ j, (∑ i, ((A i).val j).val) = n} ≃
      {A : Fin (3*n) → J → Fin 3 // (∀ i, (∑ j, (A i j).val) = 2) ∧ ∀ j, (∑ i, (A i j).val) = n} :=
    { toFun := fun A => ⟨fun i j => (A.val i).val j, fun i => (A.val i).property, A.property⟩
      invFun := fun A => ⟨fun i => ⟨A.val i, A.property.1 i⟩, A.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]
noncomputable def u (i : J) : J →₀ ℕ := Finsupp.single i 1
lemma prod_raise (m : J →₀ ℕ) (i : J) : (∏ j, f ((m + u i) j)) = ((m i : ℚ) + 1) * ∏ j, f (m j) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
  congr 1
  · simp [u]
  · apply Finset.prod_congr rfl
    intro j hj
    have h : j ≠ i := Finset.ne_of_mem_erase hj
    simp [u, h]
lemma lower_raise (m : J →₀ ℕ) (i : J) (hi : 1 ≤ m i) : m - u i + u i = m := by
  ext j
  by_cases h : j = i
  · subst j; simp [u, Nat.sub_add_cancel hi]
  · simp [u, h]
lemma coeff_raise (r : ℕ) (m : J →₀ ℕ) (i : J) :
    (P^(r+1)).coeff (m+u i) * ((m i : ℚ)+1) =
      (r+1 : ℚ) * ((∑ j, (P^r * X j).coeff m) + (P^r * X i).coeff m) := by
  have hh := congrArg (coeff m) (pderiv_pow (i := i) (f := P) (n := r+1))
  rw [coeff_pderiv, pderivP, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    show ((r : Poly) + 1) = C ((r : ℚ) + 1) by simp, mul_assoc, coeff_C_mul,
    show P^r * (S + X i) = (∑ j : J, P^r * X j) + P^r * X i by rw [S, mul_add, Finset.mul_sum],
    coeff_add, coeff_sum] at hh
  exact hh
lemma W_raise (r : ℕ) (m : J →₀ ℕ) (i : J) :
    W (r+1) (m + u i) = (∑ j, (m j : ℚ) * W r (m - u j)) + (m i : ℚ) * W r (m - u i) := by
  have hlow (j : J) : (m j : ℚ) * W r (m-u j) = (P^r * X j).coeff m * (∏ k, f (m k)) / f r := by
    by_cases hj : m j = 0
    · rw [coeff_mul_X']
      simp [hj, Finsupp.mem_support_iff]
    have h1 : 1 ≤ m j := by omega
    have hp := prod_raise (m-u j) j
    rw [lower_raise _ _ h1] at hp
    have hv : (((m-u j) j : ℕ) : ℚ)+1 = (m j : ℚ) := by
      exact_mod_cast (show (m-u j) j + 1 = m j by simpa [u] using Nat.sub_add_cancel h1)
    rw [hv] at hp
    have hc : (P^r * X j).coeff m = (P^r).coeff (m-u j) := by
      conv_lhs => rw [← lower_raise m j h1]
      apply coeff_mul_X
    rw [hc, W, mul_div_assoc', mul_left_comm, ← hp]
  rw [W, prod_raise, ← mul_assoc, coeff_raise, f_succ]
  simp_rw [hlow]
  rw [← Finset.sum_div, ← Finset.sum_mul, ← add_div, ← add_mul]
  have hr : (r+1 : ℚ) ≠ 0 := by positivity
  field_simp

lemma G_list_perm (G : ℕ → (J → ℕ) → ℚ) (hG : ∀ r (e : Equiv.Perm J) d, G r (d ∘ e) = G r d)
    (r : ℕ) (a b : J → ℕ) (h : (List.ofFn a).Perm (List.ofFn b)) : G r a = G r b := by
  let e := (finCongr (List.length_ofFn.symm : 6 = (List.ofFn a).length)).trans
    ((Equiv.ofBijective h.idxBij ⟨h.idxBij_injective, h.idxBij_surjective⟩).trans
    (finCongr (List.length_ofFn : (List.ofFn b).length = 6)))
  have hab : a = b ∘ e := by
    funext i
    have hp := h.getElem_idxBij_eq_getElem (Fin.cast (List.length_ofFn.symm : 6 = (List.ofFn a).length) i)
    rw [List.getElem_ofFn, List.getElem_ofFn] at hp
    exact hp.symm
  rw [hab, hG r e b]

def shape (h l : ℕ) (j : J) : ℕ := if j.val < h then 2 else if j.val < 6-l then 1 else 0
def minus (d : J → ℕ) (i : J) (j : J) : ℕ := d j - if j = i then 1 else 0
def plus (d : J → ℕ) (i : J) (j : J) : ℕ := d j + if j = i then 1 else 0
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma lowInc : ∀ (h l : Fin 7) (j : J), 1 ≤ h.val → h.val+l.val≤6 → 6-l.val ≤ j.val →
    (List.ofFn (plus (minus (shape h.val l.val) 0) j)).Perm (List.ofFn (shape (h.val-1) (l.val-1))) := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma hiDec : ∀ (h l : Fin 7) (j : J), 1 ≤ h.val → h.val+l.val≤6 → j.val < 6-l.val →
    (List.ofFn (minus (minus (shape h.val l.val) 0) j)).Perm (List.ofFn (if j ≠ 0 ∧ j.val < h.val then shape (h.val-2) l.val else shape (h.val-1) (l.val+1))) := by decide
lemma scalar_balance (A V : J → ℚ) (L : Finset J) (i : J) (H : ∀ j, A j = (∑ k, V k) + V j) :
    ((L.card : ℚ)+1) * A i = (∑ j ∈ Finset.univ \ L, V j) + ((L.card : ℚ)+1)*V i + ∑ j ∈ L, A j := by
  have ha := Finset.sum_congr (s₁ := L) (s₂ := L) rfl (fun j _ => H j)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at ha
  have hb := Finset.sum_sdiff (f := V) (Finset.subset_univ L)
  rw [H i]
  linear_combination -ha - hb

noncomputable def G (t r : ℕ) (d : J → ℕ) : ℚ := W r (enc fun j => t+d j)
lemma G_sym (t r : ℕ) (e : Equiv.Perm J) (d : J → ℕ) : G t r (d ∘ e) = G t r d := W_perm r e (fun j => t+d j)
lemma G_balance (t r : ℕ) (d : J → ℕ) (L : Finset J) (i : J) (hd : ∀ j ∉ L, 1 ≤ d j) (hi : i ∉ L) :
    ((L.card : ℚ)+1) * G t (r+1) (plus d i) =
      (∑ j ∈ Finset.univ \ L, ((t+d j : ℕ):ℚ) * G t r (minus d j)) +
      ((L.card : ℚ)+1) * ((t+d i : ℕ):ℚ) * G t r (minus d i) + ∑ j ∈ L, G t (r+1) (plus d j) := by
  let m := enc (fun j => t+d j)
  let V (j : J) := (m j : ℚ) * W r (m-u j)
  have hup (j : J) : m+u j = enc (fun k => t+plus d j k) := by
    ext k
    simp [m, u, plus, add_assoc, Finsupp.single_apply, eq_comm]
  have hdn (j : J) (hj : j ∉ L) : m-u j = enc (fun k => t+minus d j k) := by
    ext k
    by_cases h : k=j
    · subst k
      have hj' := hd j hj
      simp [m, u, minus]
      omega
    · simp [m, u, minus, h]
  have H (j : J) : G t (r+1) (plus d j) = (∑ k, V k)+V j := by
    rw [G, ← hup]
    exact W_raise r m j
  have hv (j : J) (hj : j ∉ L) : V j = ((t+d j : ℕ):ℚ) * G t r (minus d j) := by
    simp [V, G, hdn j hj, m]
  have hh := scalar_balance (fun j => G t (r+1) (plus d j)) V L i H
  rw [Finset.sum_congr rfl (fun j hj => hv j (Finset.mem_sdiff.mp hj).2), hv i hi, ← mul_assoc] at hh
  exact hh

def low (l : ℕ) : Finset J := Finset.univ.filter (fun j => 6-l ≤ j.val)
set_option maxHeartbeats 8000000 in
lemma shape_step (t r : ℕ) (h l : Fin 7) (hh : 1 ≤ h.val) (hl : h.val+l.val≤6) (hp : (h.val+l.val)%2=0) :
  ((l.val : ℚ)+1) * G t (r+1) (shape h.val l.val) = ((h.val-1 : ℕ):ℚ)*((t:ℚ)+2) * G t r (shape (h.val-2) l.val) +
  ((8-h.val : ℕ):ℚ)*((t:ℚ)+1) * G t r (shape (h.val-1) (l.val+1)) + (l.val:ℚ) * G t (r+1) (shape (h.val-1) (l.val-1)) := by
  let d := minus (shape h.val l.val) 0
  let L := low l.val
  have h0 : (0 : J) ∉ L := by simp [L, low]; omega
  have hsh : shape h.val l.val 0 = 2 := by unfold shape; rw [if_pos (by change 0 < h.val; omega)]
  have hJ (j : J) (hj : j ∉ L) : j.val < 6-l.val := by
    simp [L, low] at hj
    omega
  have h_d (j : J) (hj : j ∉ L) : 1 ≤ d j := by
    have hj' := hJ j hj
    by_cases he : j = 0
    · subst j; simp [d, minus, hsh]
    · simp [d, minus, shape, he, hj']; split <;> omega
  have hplus : plus d 0 = shape h.val l.val := by
    funext j
    by_cases he : j = 0
    · subst j; simp [d, plus, minus, hsh]
    · simp [d, plus, minus, he]
  have he (j : J) (hj : j ∈ Finset.univ \ L) :
      G t r (minus d j) = G t r (if j ≠ 0 ∧ j.val < h.val then shape (h.val-2) l.val else shape (h.val-1) (l.val+1)) := by
    apply G_list_perm (G t) (G_sym t)
    exact hiDec h l j hh hl (hJ j (Finset.mem_sdiff.mp hj).2)
  have he' (j : J) (hj : j ∈ L) : G t (r+1) (plus d j) = G t (r+1) (shape (h.val-1) (l.val-1)) := by
    apply G_list_perm (G t) (G_sym t)
    exact lowInc h l j hh hl (by simpa [L, low] using hj)
  have H := G_balance t r d L 0 h_d h0
  rw [hplus, Finset.sum_congr rfl (fun j hj => congrArg (((t+d j : ℕ):ℚ) * ·) (he j hj)),
    he 0 (by simp [h0]), Finset.sum_congr rfl he', Finset.sum_const, nsmul_eq_mul] at H
  have hL : L.card = l.val := by
    have hcard : ∀ l : Fin 7, (low l.val).card = l.val := by decide
    exact hcard l
  rw [hL] at H
  dsimp [L, d] at H
  have L_f : Finset.univ \ low l.val = Finset.univ.filter (fun j : J => j.val < 6-l.val) := by
    ext j
    simp [low]
    omega
  rw [L_f, Finset.sum_filter] at H
  clear h0 h_d he he' hplus hL L_f hJ d L hsh
  fin_cases h <;> fin_cases l <;> (norm_num at hh) <;> (norm_num at hl) <;> (norm_num at hp) <;>
    (norm_num [Fin.sum_univ_succ, minus, shape] at H ⊢) <;> linear_combination H

def idx (n h l : ℕ) : ℕ := 3*n+(6+h-l)/2
noncomputable def B (n h l : ℕ) : ℚ := G n (idx n h l) (shape h l)
set_option maxHeartbeats 4000000 in
lemma B_step (n : ℕ) (h l : Fin 7) (hh : 1 ≤ h.val) (hl : h.val+l.val ≤ 6) (hp : (h.val+l.val)%2 = 0) :
    ((l.val : ℚ)+1) * B n h.val l.val = ((h.val-1 : ℕ):ℚ)*(((n:ℚ)+1)+1) * B n (h.val-2) l.val +
  ((8-h.val : ℕ):ℚ)*((n:ℚ)+1) * B n (h.val-1) (l.val+1) + (l.val:ℚ) * B n (h.val-1) (l.val-1) := by
  have H := shape_step n (3*n+((6+h.val-l.val)/2-1)) h l hh hl hp
  fin_cases h <;> fin_cases l <;> (norm_num at hh) <;> (norm_num at hl) <;> (norm_num at hp) <;>
    (norm_num [B, idx] at H ⊢) <;> linear_combination H
lemma B_shift (n l : ℕ) (hl : l ≤ 6) (hp : l%2 = 0) : B (n+1) 0 l = B n (6-l) 0 := by
  unfold B G
  have he : idx (n+1) 0 l = idx n (6-l) 0 := by unfold idx; omega
  rw [he]
  congr 2
  funext j
  have hj := j.isLt
  simp only [shape, Nat.not_lt_zero, if_false, Nat.sub_zero]
  by_cases h : j.val < 6-l <;> simp [h, hj]

abbrev State := Fin 4 → ℚ
noncomputable def T (t : ℚ) (v : State) : State :=
  let b11 := (7*t*v 1+v 0)/2
  let b13 := (7*t*v 2+3*v 1)/4
  let b15 := (7*t*v 3+5*v 2)/6
  let b20 := (t+1)*v 0+6*t*b11
  let b22 := ((t+1)*v 1+6*t*b13+2*b11)/3
  let b24 := ((t+1)*v 2+6*t*b15+4*b13)/5
  let b31 := (2*(t+1)*b11+5*t*b22+b20)/2
  let b33 := (2*(t+1)*b13+5*t*b24+3*b22)/4
  let b40 := 3*(t+1)*b20+4*t*b31
  let b42 := (3*(t+1)*b22+4*t*b33+2*b31)/3
  let b51 := (4*(t+1)*b31+3*t*b42+b40)/2
  let b60 := 5*(t+1)*b40+2*t*b51
  ![b60,b40,b20,v 0]
lemma transfer (B : ℕ → ℕ → ℚ) (t : ℚ) (H : ∀ (h l : Fin 7), 1 ≤ h.val → h.val+l.val≤6 → (h.val+l.val)%2=0 →
  ((l.val : ℚ)+1) * B h.val l.val = ((h.val-1 : ℕ):ℚ)*(t+1) * B (h.val-2) l.val +
  ((8-h.val : ℕ):ℚ)*t * B (h.val-1) (l.val+1) + (l.val:ℚ) * B (h.val-1) (l.val-1)) :
  ![B 6 0, B 4 0, B 2 0, B 0 0] = T t ![B 0 0, B 0 2, B 0 4, B 0 6] := by
  have h11 := H 1 1 (by decide) (by decide) (by decide)
  have h13 := H 1 3 (by decide) (by decide) (by decide)
  have h15 := H 1 5 (by decide) (by decide) (by decide)
  have h20 := H 2 0 (by decide) (by decide) (by decide)
  have h22 := H 2 2 (by decide) (by decide) (by decide)
  have h24 := H 2 4 (by decide) (by decide) (by decide)
  have h31 := H 3 1 (by decide) (by decide) (by decide)
  have h33 := H 3 3 (by decide) (by decide) (by decide)
  have h40 := H 4 0 (by decide) (by decide) (by decide)
  have h42 := H 4 2 (by decide) (by decide) (by decide)
  have h51 := H 5 1 (by decide) (by decide) (by decide)
  have h60 := H 6 0 (by decide) (by decide) (by decide)
  norm_num at h11 h13 h15 h20 h22 h24 h31 h33 h40 h42 h51 h60
  rw [mul_comm, ← eq_div_iff (by norm_num)] at h11 h13 h15 h22 h24 h31 h33 h42 h51
  funext i
  fin_cases i <;> simp [T] <;>
    simp only [h60, h51, h42, h40, h33, h31, h24, h22, h20, h15, h13, h11]
def TM (x : ℚ) (v : State) : State := ![
 (117*x+261*x^2+174*x^3+15)*v 0 + (420*x^2+1425*x^3+1140*x^4)*v 1 + (225*x^4+300*x^5)*v 2 + 7*x^6*v 3,
 (19*x+76/3*x^2+3)*v 0 + (241/3*x^2+482/3*x^3)*v 1 + 35*x^4*v 2,
 (4*x+1)*v 0+21*x^2*v 1, v 0]
lemma expand (x : ℚ) (v : State) : T x v = TM x v := by
  funext i
  fin_cases i <;> simp [T, TM] <;> ring
noncomputable def U (n : ℕ) : State := ![B n 0 0, B n 0 2, B n 0 4, B n 0 6]
lemma U_succ (n : ℕ) : U (n+1) = TM ((n:ℚ)+1) (U n) := by
  rw [← expand]
  have hh := transfer (B n) ((n:ℚ)+1) (B_step n)
  unfold U
  rw [B_shift n 0 (by decide) (by decide), B_shift n 2 (by decide) (by decide), B_shift n 4 (by decide) (by decide), B_shift n 6 (by decide) (by decide)]
  exact hh

def q4 (x : ℚ) := 3784*x^4 + 32164*x^3 + 100749*x^2 + 137862*x + 69678
def q3 (x : ℚ) := 3799136*x^7 + 72183584*x^6 + 579689880*x^5 + 2548427912*x^4 + 6617561702*x^3 + 10141503096*x^2 + 8487349821*x + 2991586122
def q2 (x : ℚ) := 10844944*x^8 + 222321352*x^7 + 1973930222*x^6 + 9916013134*x^5 + 30831383530*x^4 + 60768378830*x^3 + 74160044251*x^2 + 51243135187*x + 15352797306
def q1 (x : ℚ) := 29681696*x^7 + 504588832*x^6 + 3602458816*x^5 + 14001842392*x^4 + 32010306742*x^3 + 43078657918*x^2 + 31639900193*x + 9799573455
def q0 (x : ℚ) := 3784*x^4 + 47300*x^3 + 219945*x^2 + 450988*x + 344237
def R (x y0 y1 y2 y3 y4 : ℚ) := 3*q4 x*y4 - q3 x*y3 - 3*(x+3)^2*q2 x*y2 + (x+2)^4*(x+3)^2*q1 x*y1 + 15435*(x+1)^6*(x+2)^4*(x+3)^2*q0 x*y0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma algebra_step (x : ℚ) (v : State) :
  let w := TM x v
  let y := TM (x+1) w
  let z := TM (x+2) y
  let k := TM (x+3) z
  R x (v 0) (w 0) (y 0) (z 0) (k 0) = 0 := by
  simp [TM, R, q0, q1, q2, q3, q4]
  ring
lemma recU (n : ℕ) : R ((n:ℚ)+1) (U n 0) (U (n+1) 0) (U (n+2) 0) (U (n+3) 0) (U (n+4) 0) = 0 := by
  rw [U_succ (n+3), U_succ (n+2), U_succ (n+1), U_succ n]
  have h := algebra_step ((n:ℚ)+1) (U n)
  norm_num [Nat.cast_add, add_assoc] at h ⊢
  exact h

def Q (x y0 y1 y2 y3 y4 : ℚ) :=
    (x+2)*(x+3)^3*q4 x*(x+4)^5*y4 - (x+2)*(x+3)^3*(3*x+10)*(3*x+11)*q3 x*y3 -
    9*(x+2)*(3*x+7)*(3*x+8)*(3*x+10)*(3*x+11)*q2 x*y2 +
    9*(3*x+4)*(3*x+5)*(3*x+7)*(3*x+8)*(3*x+10)*(3*x+11)*q1 x*y1 +
    416745*(x+1)*(3*x+1)*(3*x+2)*(3*x+4)*(3*x+5)*(3*x+7)*(3*x+8)*(3*x+10)*(3*x+11)*q0 x*y0
def ratio (x : ℚ) := 3*(3*x+1)*(3*x+2)/(x+1)^5
noncomputable def scale (n : ℕ) : ℚ := f (3*n) / f n^6
lemma scale_succ (n : ℕ) : scale (n+1) = ratio (n:ℚ) * scale n := by
  unfold scale ratio
  rw [show 3*(n+1)=((3*n+1)+1)+1 by omega]
  simp only [f_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  have H : ((n:ℚ)+1) ≠ 0 := by positivity
  field_simp [f_ne]
  ring
lemma U_diag (n : ℕ) : (OMA.S_oeis_a172671.a (n+1) : ℚ) = scale (n+1) * U n 0 := by
  have he : idx n 0 0 = 3*(n+1) := by unfold idx; omega
  have hm : (fun j => n+shape 0 0 j) = fun _ : J => n+1 := by
    funext j
    simp [shape, j.isLt]
  change _ = scale (n+1) * W (idx n 0 0) (enc (fun j => n+shape 0 0 j))
  rw [he, hm, W_diag, scale]
  field_simp [f_ne]
set_option maxHeartbeats 5000000 in
lemma scale_rec (x s y0 y1 y2 y3 y4 : ℚ) (hx : 0 ≤ x) :
  Q x (s*y0) ((ratio x*s)*y1) ((ratio (x+1)*(ratio x*s))*y2)
      ((ratio (x+2)*(ratio (x+1)*(ratio x*s)))*y3)
      ((ratio (x+3)*(ratio (x+2)*(ratio (x+1)*(ratio x*s))))*y4) =
    (27*s*(3*x+1)*(3*x+2)*(3*x+4)*(3*x+5)*(3*x+7)*(3*x+8)*(3*x+10)*(3*x+11)/
      ((x+1)^5*(x+2)^4*(x+3)^2)) * R x y0 y1 y2 y3 y4 := by
  have h1 : x+1 ≠ 0 := by positivity
  have h2 : x+2 ≠ 0 := by positivity
  have h3 : x+3 ≠ 0 := by positivity
  have h4 : x+4 ≠ 0 := by positivity
  norm_num [Q, R, ratio, add_assoc]
  field_simp [h1,h2,h3,h4]
  ring
open OMA.S_oeis_a172671 in
lemma recA (n : ℕ) : Q ((n:ℚ)+1) (a (n+1)) (a (n+2)) (a (n+3)) (a (n+4)) (a (n+5)) = 0 := by
  rw [U_diag (n+4), U_diag (n+3), U_diag (n+2), U_diag (n+1), U_diag n]
  rw [scale_succ (n+4), scale_succ (n+3), scale_succ (n+2), scale_succ (n+1)]
  have h := scale_rec ((n:ℚ)+1) (scale (n+1)) (U n 0) (U (n+1) 0) (U (n+2) 0) (U (n+3) 0) (U (n+4) 0) (by positivity)
  rw [recU, mul_zero] at h
  norm_num [Nat.cast_add, add_assoc] at h ⊢
  exact h
lemma intzero (v : ℤ) (hv : (v:ℚ)=0) : v=0 := by exact_mod_cast hv
end Rec172671

open Rec172671 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a172671.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  apply intzero
  push_cast [Nat.succ_eq_add_one]
  have h := recA k
  unfold Q q0 q1 q2 q3 q4 at h
  exact h