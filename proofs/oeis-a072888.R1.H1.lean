import OMAReductions.R_oeis_a072888_R1
import Mathlib

/-!
The unrestricted and parity-restricted sums are obtained from signed pairings of exponents.
Substituting inverse pairs of variables converts the two pairing kernels to Laurent constant
terms. A constant-term differentiation identity compares the corresponding moments.
-/

namespace A072888H1

open Finset
open scoped BigOperators

noncomputable section

private abbrev Laurent (ι : Type*) := AddMonoidAlgebra ℚ (ι → ℤ)

private def ct {ι : Type*} : Laurent ι →ₗ[ℚ] ℚ where
  toFun p := p.coeff 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def mon {ι : Type*} (e : ι → ℤ) : Laurent ι := AddMonoidAlgebra.single e 1

@[simp] private lemma mon_zero {ι : Type*} : mon (0 : ι → ℤ) = 1 := rfl

private lemma mon_add {ι : Type*} (a b : ι → ℤ) : mon (a + b) = mon a * mon b := by
  simp [mon]

@[simp] private lemma ct_mon {ι : Type*} (a : ι → ℤ) [Decidable (a = 0)] :
    ct (mon a) = if a = 0 then 1 else 0 := by
  change (AddMonoidAlgebra.single a (1 : ℚ)).coeff 0 = _
  simp [Finsupp.single_apply]

private def evec {ι : Type*} [DecidableEq ι] (i : ι) (a : ℤ) : ι → ℤ :=
  Pi.single i a

private def u {ι : Type*} [DecidableEq ι] (i : ι) (a : ℤ) : Laurent ι :=
  mon (evec i a)

private lemma u_add {ι : Type*} [DecidableEq ι] (i : ι) (a b : ℤ) :
    u i (a+b) = u i a * u i b := by
  rw [u, show evec i (a+b) = evec i a + evec i b from (by ext j; by_cases h : j = i <;> simp [evec, h])]
  exact mon_add _ _

@[simp] private lemma u_inv {ι : Type*} [DecidableEq ι] (i : ι) :
    u i 1 * u i (-1) = 1 := by rw [← u_add]; simp [u, evec]

private def z {ι : Type*} [DecidableEq ι] (i : ι) : Laurent ι := u i 1 + u i (-1) + 2
private def v {ι : Type*} [DecidableEq ι] (i : ι) : Laurent ι := u i 1 - u i (-1)

private lemma v_sq {ι : Type*} [DecidableEq ι] (i : ι) :
    v i ^ 2 = z i * (z i - 4) := by
  unfold z v
  linear_combination -4 * (u_inv i)

private def diff {ι : Type*} (i : ι) : Laurent ι →ₗ[ℚ] Laurent ι :=
  (Finsupp.lsum ℚ fun e => LinearMap.toSpanSingleton ℚ (Laurent ι)
    (AddMonoidAlgebra.single e (e i : ℚ))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

private lemma diff_single {ι : Type*} (i : ι) (e : ι → ℤ) (c : ℚ) :
    diff i (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single e ((e i : ℚ) * c) := by
  simp [diff, mul_comm, AddMonoidAlgebra.smul_single]

@[simp] private lemma ct_diff {ι : Type*} (i : ι) (p : Laurent ι) : ct (diff i p) = 0 := by
  classical
  induction p using AddMonoidAlgebra.induction_on with
  | of e =>
    change ct (diff i (AddMonoidAlgebra.single e 1)) = _
    rw [diff_single]
    change (AddMonoidAlgebra.single _ _).coeff 0 = _
    by_cases h : e = 0 <;> simp [h]
  | add p q hp hq => simp [hp, hq]
  | smul r p hp => simp [hp]

private lemma diff_mul {ι : Type*} (i : ι) (p q : Laurent ι) :
    diff i (p * q) = p * diff i q + q * diff i p := by
  induction p using AddMonoidAlgebra.induction_on with
  | add p₁ p₂ h₁ h₂ =>
    simp only [add_mul, mul_add, map_add, h₁, h₂]
    abel
  | smul c p hp => simp only [smul_mul_assoc, mul_smul_comm, map_smul, hp, smul_add]
  | of e =>
    induction q using AddMonoidAlgebra.induction_on with
    | add q₁ q₂ h₁ h₂ =>
      simp only [add_mul, mul_add, map_add, h₁, h₂]
      abel
    | smul c q hq => simp only [smul_mul_assoc, mul_smul_comm, map_smul, hq, smul_add]
    | of f =>
      change diff i (AddMonoidAlgebra.single e 1 * AddMonoidAlgebra.single f 1) = _
      simp [diff_single, Pi.add_apply, add_comm e f,
        ← AddMonoidAlgebra.single_add]

private def deriv {ι : Type*} (i : ι) : Derivation ℚ (Laurent ι) (Laurent ι) where
  toLinearMap := diff i
  leibniz' := diff_mul i
  map_one_eq_zero' := by change diff i (AddMonoidAlgebra.single 0 1) = _; simp [diff_single]

private lemma d_prod {ι α : Type*} [DecidableEq α] (i : ι) (s : Finset α)
    (f : α → Laurent ι) :
    deriv i (∏ j ∈ s, f j) = ∑ j ∈ s, deriv i (f j) * ∏ k ∈ s.erase j, f k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj, (deriv i).leibniz, ih, sum_insert hj, erase_insert hj]
    simp only [smul_eq_mul, mul_sum]
    rw [add_comm, mul_comm (∏ k ∈ s, f k)]
    congr 1
    exact sum_congr rfl fun k hk => by
      have hkj : j ≠ k := fun h => hj (h ▸ hk)
      rw [erase_insert_of_ne hkj, prod_insert (fun h => hj (mem_of_mem_erase h))]
      ring

@[simp] private lemma d_u {ι : Type*} [DecidableEq ι] (i j : ι) (a : ℤ) :
    deriv i (u j a) = if i = j then (a : ℚ) • u j a else 0 := by
  change diff i (AddMonoidAlgebra.single _ 1) = _
  rw [diff_single]
  by_cases h : i = j <;> simp [u, mon, evec, h, AddMonoidAlgebra.smul_single]

@[simp] private lemma d_z {ι : Type*} [DecidableEq ι] (i j : ι) :
    deriv i (z j) = if i = j then v j else 0 := by
  by_cases h : i = j <;> simp [z, v, h, sub_eq_add_neg, ← one_add_one_eq_two]

@[simp] private lemma d_v {ι : Type*} [DecidableEq ι] (i j : ι) :
    deriv i (v j) = if i = j then z j - 2 else 0 := by
  by_cases h : i = j <;> simp [z, v, h, sub_eq_add_neg]

section Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def reindexExp (σ : Equiv.Perm ι) : (ι → ℤ) ≃+ (ι → ℤ) where
  toFun := fun a k => a (σ.symm k)
  invFun := fun a k => a (σ k)
  left_inv := by intro a; ext k; simp
  right_inv := by intro a; ext k; simp
  map_add' := by intros; rfl

private def reindex (σ : Equiv.Perm ι) : Laurent ι ≃+* Laurent ι :=
  AddMonoidAlgebra.mapDomainRingEquiv ℚ (reindexExp σ)

omit [Fintype ι] [DecidableEq ι] in
@[simp] private lemma ct_reindex (σ : Equiv.Perm ι) (p : Laurent ι) :
    ct (reindex σ p) = ct p := by
  change (reindex σ p).coeff 0 = p.coeff 0
  rw [reindex, AddMonoidAlgebra.coeff_mapDomainRingEquiv]
  simp

omit [Fintype ι] in
@[simp] private lemma reindex_u (σ : Equiv.Perm ι) (i : ι) (a : ℤ) :
    reindex σ (u i a) = u (σ i) a := by
  unfold reindex u mon
  rw [AddMonoidAlgebra.mapDomainRingEquiv_single]
  congr 1
  ext k
  by_cases hk : k = σ i
  · subst k; simp [reindexExp, evec]
  · have hh : σ.symm k ≠ i := fun h => hk (by simpa using congrArg σ h)
    simp [reindexExp, evec, hk, hh]

omit [Fintype ι] in
@[simp] private lemma reindex_z (σ : Equiv.Perm ι) (i : ι) :
    reindex σ (z i) = z (σ i) := by simp [z, map_ofNat]

omit [Fintype ι] in
@[simp] private lemma reindex_v (σ : Equiv.Perm ι) (i : ι) :
    reindex σ (v i) = v (σ i) := by simp [v]

omit [Fintype ι] in
private lemma z_ne {i j : ι} (h : i ≠ j) : z i - z j ≠ 0 := by
  rw [sub_ne_zero]
  intro hz
  have H := congrArg (fun p : Laurent ι => p.coeff (evec i 1)) hz
  have h₁ : evec i (-1) ≠ evec i 1 := by
    intro he; have := congrFun he i; norm_num [evec] at this
  have h₂ : evec j 1 ≠ evec i 1 := by
    intro he; have := congrFun he i; simp [evec, h] at this
  have h₃ : evec j (-1) ≠ evec i 1 := by
    intro he; have := congrFun he i; simp [evec, h] at this
  have h₄ : (0 : ι → ℤ) ≠ evec i 1 := by
    intro he; have := congrFun he i; simp [evec] at this
  have H2 : (2 : Laurent ι).coeff (evec i 1) = 0 := by
    change (AddMonoidAlgebra.single 0 (2 : ℚ)).coeff (evec i 1) = 0
    simp [h₄]
  simp [z, u, mon, *, AddMonoidAlgebra.coeff_add] at H

private def localWeight (q : ℕ) (i : ι) : Laurent ι := v i ^ 2 * (z i - 4) ^ q

private def edges (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι × ι) :=
  univ.filter fun ij => ij.1 ≠ ij.2

private def edge (ij : ι × ι) : Laurent ι := (z ij.1 - z ij.2) ^ 3

private def weight (q : ℕ) : Laurent ι :=
  (∏ i : ι, localWeight q i) * ∏ ij ∈ edges ι, edge ij

private lemma edges_mem (ij : ι × ι) : ij ∈ edges ι ↔ ij.1 ≠ ij.2 := by simp [edges]

@[simp] private lemma reindex_weight (σ : Equiv.Perm ι) (q : ℕ) :
    reindex σ (weight (ι := ι) q) = weight q := by
  unfold weight localWeight edge
  simp only [map_mul, map_prod, map_pow, map_sub, map_ofNat, reindex_v, reindex_z]
  have hl := Fintype.prod_equiv σ
    (fun j => v (σ j) ^ 2 * (z (σ j) - 4)^q) (fun j => v j ^ 2 * (z j - 4)^q) (fun _ => rfl)
  have he : (∏ ij ∈ edges ι, (z (σ ij.1) - z (σ ij.2)) ^ 3) =
      ∏ ij ∈ edges ι, (z ij.1 - z ij.2) ^ 3 :=
    prod_equiv (Equiv.prodCongr σ σ)
      (by intro ij; simp [edges]) (by intros; rfl)
  rw [hl, he]

private def divided (q : ℕ) (i j : ι) : Laurent ι :=
  (∏ k : ι, localWeight q k) *
    ((z i - z j) ^ 2 * ∏ kl ∈ (edges ι).erase (i,j), edge kl)

private lemma divided_mul (q : ℕ) {i j : ι} (h : i ≠ j) :
    (z i - z j) * divided q i j = weight q := by
  unfold divided weight
  rw [← mul_prod_erase _ edge ((edges_mem (i,j)).2 h)]
  unfold edge
  ring

private lemma divided_flip (q : ℕ) {i j : ι} (h : i ≠ j) :
    divided q j i = -divided q i j := by
  apply mul_left_cancel₀ (z_ne h.symm)
  rw [divided_mul q h.symm, mul_neg, ← neg_mul, neg_sub, divided_mul q h]

private lemma reindex_divided (σ : Equiv.Perm ι) (q : ℕ) {i j : ι} (h : i ≠ j) :
    reindex σ (divided q i j) = divided q (σ i) (σ j) := by
  apply mul_left_cancel₀ (z_ne (σ.injective.ne h))
  rw [divided_mul q (σ.injective.ne h), ← reindex_weight σ q, ← reindex_z σ,
    ← reindex_z σ, ← map_sub, ← map_mul, divided_mul q h]

omit [Fintype ι] in
private lemma d_local (q : ℕ) (i j : ι) :
    deriv i (localWeight q j) =
      if i = j then 2 * v j * (z j - 2) * (z j - 4) ^ q +
        q * v j ^ 3 * (z j - 4) ^ (q-1) else 0 := by
  have d4 (k : ι) : deriv k (4 : Laurent ι) = 0 := by
    simpa using Derivation.map_intCast (deriv k) 4
  by_cases h : i = j
  · subst i
    simp [localWeight, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, nsmul_eq_mul, d4]
    ring
  · simp [localWeight, Derivation.leibniz, Derivation.leibniz_pow, h, smul_eq_mul, d4]

omit [Fintype ι] in
private lemma local_identity (q : ℕ) (i : ι) :
    deriv i (v i) * localWeight q i + v i * deriv i (localWeight q i) =
      ((3 + (q : Laurent ι)) * z i - 6) * localWeight q i := by
  rw [d_local, if_pos rfl, d_v, if_pos rfl]
  cases q with
  | zero => simp [localWeight]; ring
  | succ q =>
    simp only [Nat.succ_sub_one, localWeight, pow_succ _ q, Nat.cast_succ]
    have hv := v_sq i
    linear_combination ((q : Laurent ι) + 1) * v i ^ 2 * (z i - 4) ^ q * hv

private lemma d_weighted (q : ℕ) (i : ι) :
    deriv i (v i * weight q) =
      ((3 + (q : Laurent ι)) * z i - 6) * weight q +
      6 * v i ^ 2 * ∑ j ∈ univ.erase i, divided q i j := by
  let L : Laurent ι := ∏ k : ι, localWeight q k
  let E : Laurent ι := ∏ kl ∈ edges ι, edge kl
  change deriv i (v i * (L * E)) = _
  rw [← mul_assoc, (deriv i).leibniz, (deriv i).leibniz (a := v i)]
  simp only [smul_eq_mul]
  have hL : deriv i L = deriv i (localWeight q i) * ∏ k ∈ univ.erase i, localWeight q k := by
    unfold L
    rw [d_prod, sum_eq_single i (fun j hj hji => by simp [d_local, hji.symm])]
    simp
  have hLE : E * (v i * deriv i L + L * deriv i (v i)) =
      ((3 + (q : Laurent ι)) * z i - 6) * weight q := by
    rw [hL, show L = localWeight q i * ∏ k ∈ univ.erase i, localWeight q k from
      (mul_prod_erase _ _ (mem_univ i)).symm]
    change _ = _ * (L * E)
    rw [show L = localWeight q i * ∏ k ∈ univ.erase i, localWeight q k from
      (mul_prod_erase _ _ (mem_univ i)).symm]
    linear_combination E * (∏ k ∈ univ.erase i, localWeight q k) * local_identity q i
  rw [hLE, add_comm]
  congr 1
  unfold E
  rw [d_prod, mul_sum, mul_sum]
  have hterm (kl : ι × ι) (hk : kl ∈ edges ι) :
      v i * L * (deriv i (edge kl) * ∏ e ∈ (edges ι).erase kl, edge e) =
        (if kl.1 = i then 3 * v i ^ 2 * divided q i kl.2 else 0) +
        (if kl.2 = i then 3 * v i ^ 2 * divided q i kl.1 else 0) := by
    rcases kl with ⟨k,l⟩
    have hkl := (edges_mem (k,l)).1 hk
    by_cases h₁ : k = i
    · subst k
      simp [edge, Derivation.leibniz_pow, d_z, hkl, hkl.symm,
        divided, L, smul_eq_mul, nsmul_eq_mul]
      ring
    · by_cases h₂ : l = i
      · subst l
        simp only [h₁, if_false, if_true, zero_add]
        rw [show divided q i k = - divided q k i from divided_flip q h₁]
        simp [edge, Derivation.leibniz_pow, d_z, Ne.symm h₁,
          divided, L, smul_eq_mul, nsmul_eq_mul]
        ring
      · simp [edge, Derivation.leibniz_pow, d_z, h₁, h₂, Ne.symm h₁, Ne.symm h₂]
  rw [sum_congr rfl hterm, sum_add_distrib]
  simp_rw [← sum_filter]
  have hfirst : (∑ kl ∈ (edges ι).filter (fun kl => kl.1 = i),
      3 * v i ^ 2 * divided q i kl.2) =
      ∑ j ∈ univ.erase i, 3 * v i ^ 2 * divided q i j := by
    refine sum_nbij Prod.snd ?_ ?_ ?_ ?_
    · rintro ⟨k,l⟩ hm; simp [edges] at hm ⊢; exact hm.2 ▸ Ne.symm hm.1
    · rintro ⟨k,l⟩ hk ⟨a,b⟩ ha hab
      simp [edges] at hk ha
      exact Prod.ext (hk.2.trans ha.2.symm) hab
    · intro j hj
      exact ⟨(i,j), by simpa [edges, ne_comm] using hj, rfl⟩
    · intros; rfl
  have hsecond : (∑ kl ∈ (edges ι).filter (fun kl => kl.2 = i),
      3 * v i ^ 2 * divided q i kl.1) =
      ∑ j ∈ univ.erase i, 3 * v i ^ 2 * divided q i j := by
    refine sum_nbij Prod.fst ?_ ?_ ?_ ?_
    · rintro ⟨k,l⟩ hm; simp [edges] at hm ⊢; exact hm.2 ▸ hm.1
    · rintro ⟨k,l⟩ hk ⟨a,b⟩ ha hab
      simp [edges] at hk ha
      exact Prod.ext hab (hk.2.trans ha.2.symm)
    · intro j hj
      exact ⟨(j,i), by simpa [edges] using hj, rfl⟩
    · intros; rfl
  rw [hfirst, hsecond, ← mul_sum, ← mul_sum]
  ring

private def moment (q : ℕ) (s : Finset ι) : ℚ :=
  ct (weight q * ∏ j ∈ s, z j)

private lemma moment_card (q : ℕ) {s t : Finset ι} (h : s.card = t.card) :
    moment q s = moment q t := by
  classical
  let e := Finset.equivOfCardEq h
  let f := Finset.equivOfCardEq (s := sᶜ) (t := tᶜ) (by simp [card_compl, h])
  let σ : Equiv.Perm ι := Equiv.subtypeCongr e
    ((Equiv.subtypeEquivRight (by simp)).symm.trans
      (f.trans (Equiv.subtypeEquivRight (by simp))))
  unfold moment
  rw [← ct_reindex σ, map_mul, reindex_weight, map_prod]
  simp only [reindex_z]
  congr 1
  apply congrArg (weight q * ·)
  refine prod_equiv σ ?_ (f := fun x => z (σ x)) (g := z) (by intros; rfl)
  intro x
  by_cases hx : x ∈ s
  · have H : σ x = (e ⟨x,hx⟩).val := by
      simp [σ, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hx]
    simp [hx, H, (e ⟨x,hx⟩).property]
  · have H : σ x ∈ tᶜ := by
      simp [σ, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hx]
    simpa [hx] using H

omit [Fintype ι] [DecidableEq ι] in
private lemma ct_nat_mul (k : ℕ) (p : Laurent ι) :
    ct ((k : Laurent ι) * p) = (k : ℚ) * ct p := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
private lemma ct_ofNat_mul (k : ℕ) [k.AtLeastTwo] (p : Laurent ι) :
    ct (OfNat.ofNat k * p) = OfNat.ofNat k * ct p := ct_nat_mul k p

private lemma edge_out (q : ℕ) (s : Finset ι) {i j : ι}
    (hi : i ∉ s) (hj : j ∉ s) (hij : i ≠ j) :
    2 * ct (v i ^ 2 * divided q i j * ∏ k ∈ s, z k) =
      2 * moment q (insert i s) - 4 * moment q s := by
  let B : Laurent ι := ∏ k ∈ s, z k
  let σ := Equiv.swap i j
  have hB : reindex σ B = B := by
    unfold B
    rw [map_prod]
    exact prod_congr rfl fun k hk => by
      rw [reindex_z, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hk hi)
        (ne_of_mem_of_not_mem hk hj)]
  have he : ct (v i ^ 2 * divided q i j * B) =
      -ct (v j ^ 2 * divided q i j * B) := by
    rw [← ct_reindex σ (v i ^ 2 * divided q i j * B)]
    rw [map_mul (reindex σ), map_mul (reindex σ), map_pow, reindex_v, reindex_divided σ q hij, hB]
    simp [σ, divided_flip q hij]
  have hh : (v i ^ 2 - v j ^ 2) * divided q i j * B =
      (z i + z j - 4) * weight q * B := by
    rw [v_sq, v_sq, ← divided_mul q hij]
    ring
  have hm : moment q (insert i s) = moment q (insert j s) :=
    moment_card q (by simp [card_insert_of_notMem, hi, hj])
  have H := congrArg (fun p => ct p) hh
  simp only [sub_mul, add_mul, map_sub, map_add] at H
  unfold moment at hm ⊢
  rw [prod_insert hi, prod_insert hj] at hm
  rw [prod_insert hi]
  change ct (weight q * (z i * B)) = ct (weight q * (z j * B)) at hm
  change 2 * ct (v i ^ 2 * divided q i j * B) =
    2 * ct (weight q * (z i * B)) - 4 * ct (weight q * B)
  rw [show 4 * weight q * B = 4 * (weight q * B) by ring, ct_ofNat_mul] at H
  simp only [mul_comm, mul_left_comm] at H hm he ⊢
  linarith

private lemma edge_in (q : ℕ) (s : Finset ι) {i j : ι}
    (hi : i ∉ s) (hj : j ∈ s) (hij : i ≠ j) :
    2 * ct (v i ^ 2 * divided q i j * ∏ k ∈ s, z k) =
      moment q (insert i s) := by
  let B : Laurent ι := ∏ k ∈ s.erase j, z k
  let σ := Equiv.swap i j
  have hB : reindex σ B = B := by
    unfold B
    rw [map_prod]
    exact prod_congr rfl fun k hk => by
      rw [reindex_z, Equiv.swap_apply_of_ne_of_ne
        (ne_of_mem_of_not_mem (mem_of_mem_erase hk) hi) (ne_of_mem_erase hk)]
  rw [← mul_prod_erase _ z hj]
  change 2 * ct (v i ^ 2 * divided q i j * (z j * B)) = _
  have he : ct (v i ^ 2 * divided q i j * (z j * B)) =
      -ct (v j ^ 2 * divided q i j * (z i * B)) := by
    rw [← ct_reindex σ (v i ^ 2 * divided q i j * (z j * B))]
    rw [map_mul (reindex σ), map_mul (reindex σ), map_pow, reindex_v, reindex_divided σ q hij,
      map_mul (reindex σ), reindex_z, hB]
    simp [σ, divided_flip q hij]
  have hh : (z j * v i ^ 2 - z i * v j ^ 2) * divided q i j * B =
      z i * z j * weight q * B := by
    rw [v_sq, v_sq, ← divided_mul q hij]
    ring
  have H := congrArg (fun p => ct p) hh
  simp only [sub_mul, map_sub] at H
  unfold moment
  rw [prod_insert hi, ← mul_prod_erase _ z hj]
  change _ = ct (weight q * (z i * (z j * B)))
  simp only [mul_assoc, mul_comm, mul_left_comm] at H he ⊢
  linarith

/-- The constant term of the derivative of the weight times an inverse-pair difference
gives the recurrence for adjoining one factor `z i` to a moment. -/
private lemma moment_step (q : ℕ) (s : Finset ι) {i : ι} (hi : i ∉ s) :
    (2 * (Fintype.card ι : ℚ) - 1 - s.card + q / 3) * moment q (insert i s) =
      (4 * (Fintype.card ι : ℚ) - 2 - 4 * s.card) * moment q s := by
  let B : Laurent ι := ∏ j ∈ s, z j
  have hd : deriv i B = 0 := by
    unfold B
    rw [d_prod]
    apply sum_eq_zero
    intro j hj
    simp [ne_of_mem_of_not_mem hj hi |>.symm]
  have hc : ct (deriv i (v i * weight q * B)) = 0 := ct_diff _ _
  rw [(deriv i).leibniz, smul_eq_mul, smul_eq_mul, hd, mul_zero, zero_add, d_weighted] at hc
  have hsum : (∑ j ∈ univ.erase i, 2 * ct (v i ^ 2 * divided q i j * B)) =
      (s.card : ℚ) * moment q (insert i s) +
        ((Fintype.card ι : ℚ) - 1 - s.card) * (2 * moment q (insert i s) - 4 * moment q s) := by
    let T : Finset ι := univ.erase i
    have hs : s ⊆ T := fun j hj => by
      simp [T, ne_of_mem_of_not_mem hj hi]
    have hcard : ((T \ s).card : ℚ) = (Fintype.card ι : ℚ) - 1 - s.card := by
      rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
      simp [T, card_erase_of_mem, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩)]
    change (∑ j ∈ T, _) = _
    rw [← sum_sdiff hs, add_comm]
    congr 1
    · rw [sum_congr rfl (fun j hj => edge_in q s hi hj (ne_of_mem_erase (hs hj)).symm),
        sum_const, nsmul_eq_mul]
    · rw [sum_congr rfl (fun j hj => edge_out q s hi (mem_sdiff.mp hj).2
          (ne_of_mem_erase (mem_sdiff.mp hj).1).symm),
        sum_const, nsmul_eq_mul, hcard]
  have hc' : (3 + (q : ℚ)) * moment q (insert i s) - 6 * moment q s +
      3 * (∑ j ∈ univ.erase i, 2 * ct (v i ^ 2 * divided q i j * B)) = 0 := by
    have hexp : B * (((3 + (q : Laurent ι)) * z i - 6) * weight q +
      6 * v i ^ 2 * ∑ j ∈ univ.erase i, divided q i j) =
      (3 * (weight q * (z i * B)) + (q : Laurent ι) * (weight q * (z i * B)) -
        6 * (weight q * B)) +
        ∑ j ∈ univ.erase i, 6 * (v i ^ 2 * divided q i j * B) := by
      simp only [mul_add, mul_sub, add_mul, sub_mul, mul_sum]
      ring_nf
    rw [hexp] at hc
    simp only [map_add, map_sub, map_sum, ct_nat_mul, ct_ofNat_mul
      (ι := ι) 3, ct_ofNat_mul (ι := ι) 6] at hc
    unfold moment
    rw [prod_insert hi]
    change (3 + (q : ℚ)) * ct (weight q * (z i * B)) - 6 * ct (weight q * B) +
      3 * (∑ j ∈ univ.erase i, 2 * ct (v i ^ 2 * divided q i j * B)) = 0
    simp_rw [← mul_sum] at hc ⊢
    linarith
  rw [hsum] at hc'
  linarith

private lemma scaled_moment (b : ℕ) (hm : 0 < Fintype.card ι) (s : Finset ι) :
    let m := Fintype.card ι
    let r := m - s.card
    let a := m + b - 1
    ((2*r).factorial : ℚ) * (a.factorial : ℚ) * moment (3*b) s =
      (r.factorial : ℚ) * ((a+r).factorial : ℚ) * moment (3*b) (univ : Finset ι) := by
  let m := Fintype.card ι
  let a := m + b - 1
  have ham : a + 1 = m + b := by dsimp [a,m]; omega
  suffices H : ∀ r : ℕ, ∀ t : Finset ι, t.card + r = m →
      ((2*r).factorial : ℚ) * (a.factorial : ℚ) * moment (3*b) t =
        (r.factorial : ℚ) * ((a+r).factorial : ℚ) * moment (3*b) (univ : Finset ι) by
    exact H (m-s.card) s (by have := card_le_univ s; omega)
  intro r
  induction r with
  | zero =>
    intro t ht
    have hu : t = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa [m] using ht.ge)
    subst t
    simp
  | succ r ih =>
    intro t ht
    have htu : t ≠ univ := by intro H; simp [H,m] at ht
    obtain ⟨i, -, hi⟩ := exists_of_ssubset (ssubset_univ_iff.mpr htu)
    have hii := ih (insert i t) (by rw [card_insert_of_notMem hi]; omega)
    have hr := moment_step (3*b) t hi
    have ht' : (t.card : ℚ) + (r : ℚ) + 1 = (m : ℚ) := by exact_mod_cast (by omega : t.card + r + 1 = m)
    have ha' : (a : ℚ) + 1 = (m : ℚ) + (b : ℚ) := by exact_mod_cast ham
    have hr' : 2 * (2 * (r : ℚ) + 1) * moment (3*b) t =
        ((a : ℚ) + (r : ℚ) + 1) * moment (3*b) (insert i t) := by
      change (2 * (m : ℚ) - 1 - t.card + (↑(3*b) : ℚ) / 3) * _ =
        (4 * (m : ℚ) - 2 - 4 * t.card) * _ at hr
      push_cast at hr
      linear_combination -hr + (4 * moment (3*b) t - moment (3*b) (insert i t)) * ht' -
        moment (3*b) (insert i t) * ha'
    rw [show 2 * (r+1) = 2*r+1+1 by omega, Nat.factorial_succ (2*r+1),
      Nat.factorial_succ (2*r), Nat.factorial_succ r,
      show a + (r+1) = a+r+1 by omega, Nat.factorial_succ (a+r)]
    push_cast
    linear_combination ((r : ℚ)+1) * ((2*r).factorial : ℚ) * (a.factorial : ℚ) * hr' +
      ((r : ℚ)+1) * ((a : ℚ) + (r : ℚ) + 1) * hii

private lemma moment_univ (b : ℕ) (hb : b ≤ 1) (hm : 0 < Fintype.card ι) :
    moment (3*b) (univ : Finset ι) = (2 - (b : ℚ)) * moment (3*b) (∅ : Finset ι) := by
  let m := Fintype.card ι
  have H := scaled_moment b hm (∅ : Finset ι)
  simp only [card_empty, Nat.sub_zero] at H
  change ((2*m).factorial : ℚ) * ((m+b-1).factorial : ℚ) * moment _ _ =
    (m.factorial : ℚ) * ((m+b-1+m).factorial : ℚ) * moment _ _ at H
  have Hm : 0 < m := hm
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · have h₁ : 2*m = (m-1+m)+1 := by omega
    have h₂ : m = (m-1)+1 := by omega
    have hn : (m : ℚ) * ((m-1).factorial : ℚ) * ((m-1+m).factorial : ℚ) ≠ 0 := by
      have : (m : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt Hm)
      positivity
    simp only [Nat.add_zero, Nat.cast_zero, sub_zero] at H ⊢
    rw [h₁, Nat.factorial_succ] at H
    have hf : (m.factorial : ℚ) = (m : ℚ) * ((m-1).factorial : ℚ) := by
      have hh := Nat.factorial_succ (m-1)
      rw [← h₂] at hh
      exact_mod_cast hh
    rw [hf] at H
    push_cast at H
    have ha : (↑(m-1) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast h₂.symm
    apply mul_left_cancel₀ hn
    linear_combination -H + ha * ((m-1+m).factorial : ℚ) *
      ((m-1).factorial : ℚ) * moment 0 (∅ : Finset ι)
  · simp only [Nat.add_sub_cancel, ← two_mul, Nat.cast_one, show (2-1 : ℚ) = 1 by norm_num,
      one_mul] at H ⊢
    exact (mul_left_cancel₀ (a := (m.factorial : ℚ) * ((2*m).factorial : ℚ))
      (by positivity) (by linear_combination -H))

end Moments

section Folding

private abbrev size (m b : ℕ) := b + 2 * m

private def slots (m b : ℕ) : (Fin m × Fin 2) ⊕ Fin b ≃ Fin (size m b) :=
  ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (by unfold size; omega))

private def left {m b : ℕ} (i : Fin m) : Fin (size m b) := slots m b (Sum.inl (i,0))
private def right {m b : ℕ} (i : Fin m) : Fin (size m b) := slots m b (Sum.inl (i,1))
private def tailSlot {m b : ℕ} (j : Fin b) : Fin (size m b) := slots m b (Sum.inr j)

@[simp] private lemma left_val {m b : ℕ} (i : Fin m) :
    (left (b := b) i).val = 2*i.val := by simp [left, slots, finProdFinEquiv]

@[simp] private lemma right_val {m b : ℕ} (i : Fin m) :
    (right (b := b) i).val = 2*i.val+1 := by simp [right, slots, finProdFinEquiv]; omega

@[simp] private lemma tailSlot_val {m b : ℕ} (j : Fin b) :
    (tailSlot (m := m) j).val = 2*m+j.val := by simp [tailSlot, slots]; omega

private lemma prod_slots {m b : ℕ} {R : Type*} [CommMonoid R] (f : Fin (size m b) → R) :
    ∏ k, f k = (∏ i : Fin m, f (left i) * f (right i)) *
      ∏ j : Fin b, f (tailSlot j) := by
  rw [← Fintype.prod_equiv (slots m b) (f ∘ slots m b) f (fun _ => rfl)]
  simp [Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_two, left, right, tailSlot]

private def vand {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → R) : R :=
  ∏ i, ∏ j ∈ Ioi i, (f i - f j)


private lemma vand_cons {R : Type*} [CommRing R] {n : ℕ} (f : Fin (n+1) → R) :
    vand f = (∏ j : Fin n, (f 0 - f j.succ)) * vand (f ∘ Fin.succ) := by
  unfold vand
  simp only [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Fin.Ioi_succ, prod_map, Fin.coe_succEmb,
    Function.comp_def]

private def folded {R : Type*} [One R] {m b : ℕ} (a c : Fin m → R)
    (k : Fin (size m b)) : R :=
  match (slots m b).symm k with
  | Sum.inl (i,j) => if j = 0 then a i else c i
  | Sum.inr _ => 1

@[simp] private lemma folded_left {R : Type*} [One R] {m b : ℕ} (a c : Fin m → R) (i : Fin m) :
    folded (b := b) a c (left i) = a i := by simp [folded, left]

@[simp] private lemma folded_right {R : Type*} [One R] {m b : ℕ} (a c : Fin m → R) (i : Fin m) :
    folded (b := b) a c (right i) = c i := by simp [folded, right]

@[simp] private lemma folded_single {R : Type*} [One R] {m b : ℕ} (a c : Fin m → R) (j : Fin b) :
    folded a c (tailSlot (m := m) j) = 1 := by simp [folded, tailSlot]

private lemma folded_tail {R : Type*} [One R] {m b : ℕ} (a c : Fin (m+1) → R) :
    (fun k : Fin (size m b) => folded (b := b) a c k.succ.succ) =
      folded (a ∘ Fin.succ) (c ∘ Fin.succ) := by
  ext k
  obtain ⟨k, rfl⟩ := (slots m b).surjective k
  rcases k with ⟨i,j⟩ | j
  · have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · change folded a c (left i).succ.succ = folded _ _ (left i)
      rw [show (left (b := b) i).succ.succ = left i.succ by apply Fin.ext; simp; omega]
      simp
    · change folded a c (right i).succ.succ = folded _ _ (right i)
      rw [show (right (b := b) i).succ.succ = right i.succ by apply Fin.ext; simp; omega]
      simp
  · change folded a c (tailSlot j).succ.succ = folded _ _ (tailSlot j)
    rw [show (tailSlot (m := m) j).succ.succ = tailSlot (m := m+1) j by apply Fin.ext; simp; omega]
    simp

private lemma fold_vand {R : Type*} [CommRing R] {m b : ℕ} (hb : b ≤ 1)
    (a c : Fin m → R) (hc : ∀ i, a i * c i = 1) :
    vand (folded (b := b) a c) =
      (∏ i : Fin m, (a i - c i)) *
      (∏ i : Fin m, (2 - (a i + c i)) ^ b) *
      ∏ i : Fin m, ∏ j ∈ Ioi i, ((a i + c i) - (a j + c j)) ^ 2 := by
  induction m with
  | zero =>
    have H : size 0 b = b := by simp [size]
    have : Subsingleton (Fin (size 0 b)) := by
      constructor
      intro i j
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      omega
    have H0 (i : Fin (size 0 b)) : Ioi i = ∅ := by
      ext j
      rw [Subsingleton.elim j i]
      simp
    simp [vand, H0]
  | succ m ih =>
    let f := folded (b := b) a c
    have h0 : f 0 = a 0 := by
      rw [show (0 : Fin (size (m+1) b)) = left (0 : Fin (m+1)) by apply Fin.ext; simp]
      exact folded_left _ _ _
    have h1 : f (Fin.succ 0) = c 0 := by
      rw [show (Fin.succ 0 : Fin (size (m+1) b)) = right (0 : Fin (m+1)) by apply Fin.ext; simp]
      exact folded_right _ _ _
    have ht : (fun k : Fin (size m b) => f k.succ.succ) =
        folded (a ∘ Fin.succ) (c ∘ Fin.succ) := folded_tail a c
    change vand f = _
    have hv : vand f = (a 0 - c 0) *
          (∏ j : Fin (size m b), ((a 0 - f j.succ.succ) * (c 0 - f j.succ.succ))) *
          vand (fun j : Fin (size m b) => f j.succ.succ) := by
      rw [vand_cons (n := size m b+1) f,
        Fin.prod_univ_succ (fun j : Fin (size m b+1) => f 0 - f j.succ),
        vand_cons (n := size m b) (f ∘ Fin.succ)]
      simp only [Function.comp_apply, h0, h1, prod_mul_distrib]
      ac_rfl
    rw [hv]
    simp only [show (fun j : Fin (size m b) => (a 0 - f j.succ.succ) *
        (c 0 - f j.succ.succ)) =
        fun j => (a 0 - folded (a ∘ Fin.succ) (c ∘ Fin.succ) j) *
          (c 0 - folded (a ∘ Fin.succ) (c ∘ Fin.succ) j) by
        ext j; rw [congrFun ht j]]
    change (a 0 - c 0) *
        (∏ j : Fin (size m b), ((a 0 - folded (a ∘ Fin.succ) (c ∘ Fin.succ) j) *
          (c 0 - folded (a ∘ Fin.succ) (c ∘ Fin.succ) j))) *
        vand (fun j : Fin (size m b) => f j.succ.succ) = _
    rw [ht, ih (a ∘ Fin.succ) (c ∘ Fin.succ) (fun i => hc i.succ), prod_slots (m := m) (b := b)]
    simp only [folded_left, folded_right, folded_single, Function.comp_apply,
      Finset.prod_const, card_univ, Fintype.card_fin]
    have cross (i : Fin m) :
        (a 0 - a i.succ) * (c 0 - a i.succ) *
          ((a 0 - c i.succ) * (c 0 - c i.succ)) =
          ((a 0 + c 0) - (a i.succ + c i.succ)) ^ 2 := by
      linear_combination
        ((a i.succ + c i.succ)^2 - (a 0 + c 0) * (a i.succ + c i.succ) +
          a 0 * c 0 - 1) * hc 0 +
        ((a 0 + c 0)^2 + a i.succ * c i.succ + 1 - (a 0 + c 0) *
          (a i.succ + c i.succ) - 2 * a 0 * c 0) * hc i.succ
    have own : (a 0 - 1) * (c 0 - 1) = 2 - (a 0 + c 0) := by
      linear_combination hc 0
    simp_rw [cross, own]
    simp only [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Fin.Ioi_succ, prod_map, Fin.coe_succEmb]
    ac_rfl

end Folding

section CoefficientKernel

private def linearWeight {ι : Type*} (h : (ι → ℤ) → ℚ) :
    Laurent ι →ₗ[ℚ] ℚ :=
  (Finsupp.lsum ℚ fun e => LinearMap.toSpanSingleton ℚ ℚ (h e)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

@[simp] private lemma linearWeight_mon {ι : Type*} (h : (ι → ℤ) → ℚ) (e : ι → ℤ) :
    linearWeight h (mon e) = h e := by simp [linearWeight, mon]

private def coordWeight {ι : Type*} [Fintype ι] (g : ι → ℤ → ℚ) :=
  linearWeight (fun e => ∏ i, g i (e i))

private def kernel (odd : Bool) (a : ℤ) : ℚ :=
  if odd && decide (a % 2 = 0) then 0 else if 0 < a then 1 else if a < 0 then -1 else 0

private def delta (a : ℤ) : ℚ := if a = 0 then 1 else 0

private lemma kernel_step (odd : Bool) (a : ℤ) :
    kernel odd (a+1) - kernel odd (a-1) =
      if odd then 2 * delta a else delta (a+1) + delta (a-1) + 2 * delta a := by
  cases odd <;> simp only [kernel, delta, Bool.false_and, Bool.true_and, Bool.false_eq_true,
    ite_false, decide_eq_true_eq, if_true] <;> split_ifs <;> (try omega) <;> norm_num

private lemma coordWeight_eq_ct {ι : Type*} [Fintype ι] (p : Laurent ι) :
    coordWeight (fun _ => delta) p = ct p := by
  classical
  induction p using AddMonoidAlgebra.induction_on with
  | of e =>
    change linearWeight _ (mon e) = ct (mon e)
    rw [linearWeight_mon, ct_mon]
    by_cases h : e = 0
    · simp [delta, h]
    · obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
        by_contra! h'; exact h (funext h')
      rw [if_neg h]
      exact prod_eq_zero (mem_univ i) (by simp [delta, hi])
  | add p q hp hq => simp [hp, hq]
  | smul r p hp => simp [hp]

private def coordFactor {ι : Type*} [DecidableEq ι] (c d : ℚ) (i : ι) : Laurent ι :=
  u i 1 + c • u i (-1) + d • (1 : Laurent ι)

private def step (c d : ℚ) (h : ℤ → ℚ) (a : ℤ) : ℚ :=
  h (a + 1) + c * h (a - 1) + d * h a

private lemma coordWeight_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℤ → ℚ) (c d : ℚ) (i : ι) (p : Laurent ι) :
    coordWeight g (coordFactor c d i * p) =
      coordWeight (Function.update g i (step c d (g i))) p := by
  induction p using AddMonoidAlgebra.induction_on with
  | add p q hp hq => simp [mul_add, hp, hq]
  | smul r p hp => simp [hp]
  | of e =>
    change coordWeight g (coordFactor c d i * mon e) =
      coordWeight (Function.update g i (step c d (g i))) (mon e)
    unfold coordFactor u coordWeight
    simp only [add_mul, smul_mul_assoc, one_mul, ← mon_add, map_add, map_smul,
      linearWeight_mon, smul_eq_mul]
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i)]
    simp only [Function.update_self, step, Pi.add_apply, evec, Pi.single_eq_same]
    have R (a : ℤ) : (∏ j ∈ univ.erase i, g j ((Pi.single i a : ι → ℤ) j + e j)) =
        ∏ j ∈ univ.erase i, g j (e j) := by
      exact prod_congr rfl fun j hj => by simp [Pi.single_eq_of_ne (ne_of_mem_erase hj)]
    have S : (∏ j ∈ univ.erase i, Function.update g i (step c d (g i)) j (e j)) =
        ∏ j ∈ univ.erase i, g j (e j) :=
      prod_congr rfl fun j hj => by simp [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [R, R, S]
    simp only [sub_eq_add_neg, add_comm (1 : ℤ), add_comm (-1 : ℤ)]
    ring

private lemma coordWeight_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (g : ι → ℤ → ℚ) (c d : ℚ) (p : Laurent ι) :
    coordWeight g ((∏ i ∈ s, coordFactor c d i) * p) =
      coordWeight (fun i => if i ∈ s then step c d (g i) else g i) p := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, mul_assoc, coordWeight_factor, ih]
    apply congrArg (fun h => coordWeight h p)
    funext j
    by_cases hji : j = i
    · subst j; simp [hi]
    · by_cases hjs : j ∈ s <;> simp [hji, hjs]

private lemma kernel_folded {ι : Type*} [Fintype ι] [DecidableEq ι] (odd : Bool)
    (p : Laurent ι) :
    coordWeight (fun _ => kernel odd) ((∏ i : ι, v i) * p) =
      if odd then (2 : ℚ) ^ Fintype.card ι * ct p
      else ct ((∏ i : ι, z i) * p) := by
  have hv : (fun i : ι => v i) = coordFactor (-1) 0 := by
    funext i; simp [v, coordFactor, sub_eq_add_neg]
  have hz : (fun i : ι => z i) = coordFactor 1 2 := by
    funext i; simp [z, coordFactor, two_smul, one_add_one_eq_two]
  rw [hv, coordWeight_prod]
  simp only [mem_univ, if_true]
  have H (a : ℤ) : step (-1) 0 (kernel odd) a =
      if odd then 2 * delta a else step 1 2 delta a := by
    simpa [step, sub_eq_add_neg] using kernel_step odd a
  rw [show step (-1) 0 (kernel odd) = _ from funext H]
  cases odd
  · simp only [Bool.false_eq_true, if_false]
    rw [← coordWeight_eq_ct, hz, coordWeight_prod]
    simp
  · simp only [if_true]
    rw [← coordWeight_eq_ct]
    induction p using AddMonoidAlgebra.induction_on with
    | of e =>
      change linearWeight _ (mon e) = _ * linearWeight _ (mon e)
      simp [prod_mul_distrib]
    | add p q hp hq => simp [hp, hq, mul_add]
    | smul r p hp => simp [hp, smul_eq_mul]; ring

end CoefficientKernel

section PairingSum

open Equiv

private def psign {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) : ℚ := (σ.sign : ℤ)

@[simp] private lemma psign_mul {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Perm α) :
    psign (σ*τ) = psign σ * psign τ := by simp [psign]

@[simp] private lemma psign_swap {α : Type*} [Fintype α] [DecidableEq α] {i j : α} (h : i ≠ j) :
    psign (swap i j) = -1 := by simp [psign, Perm.sign_swap h]

private def pairTerm {m b : ℕ} (K : Fin (size m b) → Fin (size m b) → ℚ)
    (F : Fin (size m b) → ℚ) (σ : Perm (Fin (size m b))) : ℚ :=
  psign σ * ((∏ i : Fin m, K (σ (left i)) (σ (right i))) *
    ∏ j : Fin b, F (σ (tailSlot j)))

private def pairSum {m b : ℕ} (K : Fin (size m b) → Fin (size m b) → ℚ)
    (F : Fin (size m b) → ℚ) : ℚ := ∑ σ, pairTerm K F σ

private lemma pairSum_relabel {m b : ℕ} (K : Fin (size m b) → Fin (size m b) → ℚ)
    (F : Fin (size m b) → ℚ) (τ : Perm (Fin (size m b))) :
    pairSum (fun i j => K (τ i) (τ j)) (F ∘ τ) = psign τ * pairSum K F := by
  have H := Fintype.sum_equiv (Equiv.mulLeft τ) (fun σ => pairTerm K F (τ*σ))
    (pairTerm K F) (fun _ => rfl)
  unfold pairSum
  rw [← H, mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [pairTerm, psign_mul, Perm.mul_apply, Function.comp_apply]
  have hs : psign τ * psign τ = 1 := by
    have h : (τ.sign : ℤ) * (τ.sign : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    unfold psign
    exact_mod_cast h
  calc
    _ = (psign τ * psign τ) *
      (psign σ * ((∏ i : Fin m, K (τ (σ (left i))) (τ (σ (right i)))) *
        ∏ j : Fin b, F (τ (σ (tailSlot j))))) := by rw [hs, one_mul]
    _ = _ := by ring

private lemma pairSum_duplicate {m b : ℕ} (K : Fin (size m b) → Fin (size m b) → ℚ)
    (F : Fin (size m b) → ℚ) {i j : Fin (size m b)} (hij : i ≠ j)
    (hK : ∀ k, K i k = K j k) (hK' : ∀ k, K k i = K k j) (hF : F i = F j) :
    pairSum K F = 0 := by
  have h := pairSum_relabel K F (swap i j)
  have he : (fun a c => K (swap i j a) (swap i j c)) = K := by
    funext a c
    rw [apply_swap_eq_self (v := fun x => K (swap i j a) x) (hK' _) c,
      apply_swap_eq_self (v := fun x => K x c) (hK _) a]
  have hf : F ∘ swap i j = F := funext (apply_swap_eq_self hF)
  rw [he, hf, psign_swap hij] at h
  linarith

private lemma pairSum_subtract {m b : ℕ} (K : Fin (size m b) → Fin (size m b) → ℚ)
    (F : Fin (size m b) → ℚ) {a c : Fin (size m b)} (hac : a ≠ c) :
    let K' := fun i j =>
      if i = a then K i j - K c j else if j = a then K i j - K i c else K i j
    let F' := fun i => if i = a then F i - F c else F i
    pairSum K' F' = pairSum K F := by
  dsimp only
  let f : Fin (size m b) → Fin (size m b) := fun i => if i = a then c else i
  have he : f a = f c := by simp [f]
  have hz : pairSum (fun i j => K (f i) (f j)) (F ∘ f) = 0 :=
    pairSum_duplicate _ _ hac (fun _ => by rw [he]) (fun _ => by rw [he]) (by simp [he])
  suffices H : pairSum (fun i j =>
      if i = a then K i j - K c j else if j = a then K i j - K i c else K i j)
      (fun i => if i = a then F i - F c else F i) =
      pairSum K F - pairSum (fun i j => K (f i) (f j)) (F ∘ f) by
    rw [H, hz, sub_zero]
  unfold pairSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro σ _
  let p := (slots m b).symm (σ.symm a)
  have hp : σ (slots m b p) = a := by simp [p]
  have pos (x : (Fin m × Fin 2) ⊕ Fin b) (hx : x ≠ p) : σ (slots m b x) ≠ a := by
    intro h
    exact hx ((slots m b).injective (σ.injective (h.trans hp.symm)))
  rcases hp' : p with ⟨i,j⟩ | j
  · have htail (k : Fin b) : σ (tailSlot k) ≠ a := pos _ (by simp [hp'])
    have hpair (k : Fin m) (hk : k ∈ univ.erase i) :
        σ (left k) ≠ a ∧ σ (right k) ≠ a := by
      have hh := ne_of_mem_erase hk
      exact ⟨pos _ (by simp [hp', hh]), pos _ (by simp [hp', hh])⟩
    unfold pairTerm
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ (mem_univ i)]
    simp only [Function.comp_apply]
    have hR : (∏ k ∈ univ.erase i, K (f (σ (left k))) (f (σ (right k)))) =
        ∏ k ∈ univ.erase i, K (σ (left k)) (σ (right k)) :=
      prod_congr rfl fun k hk => by simp [f, (hpair k hk).1, (hpair k hk).2]
    have hD : (∏ k ∈ univ.erase i, if σ (left k) = a then
        K (σ (left k)) (σ (right k)) - K c (σ (right k)) else if σ (right k) = a then
        K (σ (left k)) (σ (right k)) - K (σ (left k)) c else
        K (σ (left k)) (σ (right k))) =
        ∏ k ∈ univ.erase i, K (σ (left k)) (σ (right k)) :=
      prod_congr rfl fun k hk => by simp [(hpair k hk).1, (hpair k hk).2]
    rw [hR, hD]
    simp only [htail, if_false, f]
    fin_cases j
    · have h0 : σ (left i) = a := by simpa [left, hp'] using hp
      have h1 : σ (right i) ≠ a := pos _ (by simp [hp'])
      simp [h0, h1]
      ring
    · have h1 : σ (right i) = a := by simpa [right, hp'] using hp
      have h0 : σ (left i) ≠ a := pos _ (by simp [hp'])
      simp [h0, h1]
      ring
  · have ha : σ (tailSlot j) = a := by simpa [tailSlot, hp'] using hp
    have hpair (i : Fin m) : σ (left i) ≠ a ∧ σ (right i) ≠ a :=
      ⟨pos _ (by simp [hp']), pos _ (by simp [hp'])⟩
    have htail (k : Fin b) (hk : k ∈ univ.erase j) : σ (tailSlot k) ≠ a :=
      pos _ (by simp [hp', ne_of_mem_erase hk])
    unfold pairTerm
    rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ (mem_univ j),
      ← mul_prod_erase _ _ (mem_univ j)]
    have hR : ∀ i : Fin m, K (f (σ (left i))) (f (σ (right i))) =
        K (σ (left i)) (σ (right i)) := fun i => by simp [f, (hpair i).1, (hpair i).2]
    have hD : ∀ i : Fin m, (if σ (left i) = a then K (σ (left i)) (σ (right i)) -
        K c (σ (right i)) else if σ (right i) = a then K (σ (left i)) (σ (right i)) -
        K (σ (left i)) c else K (σ (left i)) (σ (right i))) =
        K (σ (left i)) (σ (right i)) := fun i => by simp [(hpair i).1, (hpair i).2]
    simp only [hR, hD, Function.comp_apply, ha, f, if_true]
    have hDR : (∏ k ∈ univ.erase j, if σ (tailSlot k) = a then F (σ (tailSlot k)) - F c
        else F (σ (tailSlot k))) = ∏ k ∈ univ.erase j, F (σ (tailSlot k)) :=
      prod_congr rfl fun k hk => by simp [htail k hk]
    have hRR : (∏ k ∈ univ.erase j, F (if σ (tailSlot k) = a then c else σ (tailSlot k))) =
        ∏ k ∈ univ.erase j, F (σ (tailSlot k)) :=
      prod_congr rfl fun k hk => by simp [htail k hk]
    rw [hDR, hRR]
    ring

private def blockPerm {m b : ℕ} (ρ : Perm (Fin m)) : Perm (Fin (size m b)) :=
  (slots m b).permCongr (Perm.sumCongr (Equiv.prodCongrLeft (fun _ : Fin 2 => ρ)) 1)

@[simp] private lemma block_left {m b : ℕ} (ρ : Perm (Fin m)) (i : Fin m) :
    blockPerm (b := b) ρ (left i) = left (ρ i) := by
  simp [blockPerm, left, Equiv.prodCongrLeft_apply]

@[simp] private lemma block_right {m b : ℕ} (ρ : Perm (Fin m)) (i : Fin m) :
    blockPerm (b := b) ρ (right i) = right (ρ i) := by
  simp [blockPerm, right, Equiv.prodCongrLeft_apply]

@[simp] private lemma block_tail {m b : ℕ} (ρ : Perm (Fin m)) (i : Fin b) :
    blockPerm ρ (tailSlot (m := m) i) = tailSlot i := by simp [blockPerm, tailSlot]

@[simp] private lemma psign_block {m b : ℕ} (ρ : Perm (Fin m)) :
    psign (blockPerm (b := b) ρ) = 1 := by
  simp [psign, blockPerm, Perm.sign_sumCongr, Perm.sign_prodCongrLeft]

private lemma pairTerm_block {m b : ℕ} (K : Fin (size m b) → Fin (size m b) → ℚ)
    (F : Fin (size m b) → ℚ) (σ : Perm (Fin (size m b))) (ρ : Perm (Fin m)) :
    pairTerm K F (σ * blockPerm ρ) = pairTerm K F σ := by
  simp only [pairTerm, psign_mul, psign_block, mul_one, Perm.mul_apply, block_left,
    block_right, block_tail]
  rw [Equiv.prod_comp ρ (fun i => K (σ (left i)) (σ (right i)))]

private lemma pairTerm_flip {m b : ℕ} (K : Fin (size m b) → Fin (size m b) → ℚ)
    (F : Fin (size m b) → ℚ) (hK : ∀ i j, i ≠ j → K i j = -K j i)
    (σ : Perm (Fin (size m b))) (i : Fin m) :
    pairTerm K F (σ * swap (left i) (right i)) = pairTerm K F σ := by
  have H : left (b := b) i ≠ right i := by
    intro h; have h' := congrArg Fin.val h; simp at h'
  simp only [pairTerm, psign_mul, psign_swap H, Perm.mul_apply]
  have HS (j : Fin b) : swap (left i) (right i) (tailSlot j) = tailSlot j := by
    apply swap_apply_of_ne_of_ne <;> simp [left, right, tailSlot]
  simp only [HS]
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i)]
  simp only [swap_apply_left, swap_apply_right]
  have hP : (∏ j ∈ univ.erase i,
      K (σ (swap (left i) (right i) (left j))) (σ (swap (left i) (right i) (right j)))) =
      ∏ j ∈ univ.erase i, K (σ (left j)) (σ (right j)) := by
    refine prod_congr rfl fun j hj => ?_
    have hj' := ne_of_mem_erase hj
    rw [swap_apply_of_ne_of_ne, swap_apply_of_ne_of_ne] <;> simp [left, right, hj']
  rw [hP, hK (σ (right i)) (σ (left i)) (σ.injective.ne H.symm)]
  ring

private def fixZero {n : ℕ} (σ : Perm (Fin n)) : Perm (Fin (n+1)) :=
  Perm.decomposeFin.symm (0, σ)

@[simp] private lemma fixZero_zero {n : ℕ} (σ : Perm (Fin n)) : fixZero σ 0 = 0 := by
  simp [fixZero]

@[simp] private lemma fixZero_succ {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    fixZero σ i.succ = (σ i).succ := by simp [fixZero, Perm.decomposeFin_symm_apply_succ]

@[simp] private lemma psign_fixZero {n : ℕ} (σ : Perm (Fin n)) :
    psign (fixZero σ) = psign σ := by simp [psign, fixZero, Perm.decomposeFin.symm_sign]

private lemma sum_fixZero {n : ℕ} (f : Perm (Fin (n+1)) → ℚ) :
    (∑ σ, if σ 0 = 0 then f σ else 0) = ∑ σ, f (fixZero σ) := by
  rw [← Equiv.sum_comp Perm.decomposeFin.symm]
  rw [Fintype.sum_prod_type]
  simp only [Perm.decomposeFin_symm_apply_zero]
  rw [sum_eq_single 0]
  · simp [fixZero]
  · intro j hj h; simp [h]
  · simp

private lemma left_zero (m b : ℕ) :
    left (b := b) (0 : Fin (m+1)) = (0 : Fin (size (m+1) b)) := by apply Fin.ext; simp

private lemma right_zero (m b : ℕ) :
    right (b := b) (0 : Fin (m+1)) = (Fin.succ 0 : Fin (size (m+1) b)) := by
  apply Fin.ext
  change (right (b := b) (0 : Fin (m+1))).val = 1
  simp

/-- A first row supported at the second column forces the first two labels to pair.
There are two orientations and one choice of position for the pair among the remaining blocks. -/
private lemma pairSum_pivot {m b : ℕ}
    (K : Fin (size (m+1) b) → Fin (size (m+1) b) → ℚ)
    (F : Fin (size (m+1) b) → ℚ)
    (hs : ∀ i j, i ≠ j → K i j = -K j i)
    (hk : ∀ j, j ≠ 0 → j ≠ Fin.succ 0 → K 0 j = 0)
    (hf : Fin b → F 0 = 0) :
    pairSum K F = (2 * (m+1 : ℚ)) * K 0 (Fin.succ 0) *
      pairSum (m := m) (b := b) (fun i j => K i.succ.succ j.succ.succ)
        (fun i => F i.succ.succ) := by
  let L : Fin (size (m+1) b) → ℚ := fun k => ∑ σ, if σ k = 0 then pairTerm K F σ else 0
  have H : pairSum K F = ∑ i : Fin (m+1), (L (left i) + L (right i)) := by
    unfold pairSum L
    simp_rw [← sum_add_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    let p := (slots (m+1) b).symm (σ.symm 0)
    have hp : σ (slots (m+1) b p) = 0 := by simp [p]
    have hn (k : (Fin (m+1) × Fin 2) ⊕ Fin b) (hh : k ≠ p) :
        σ (slots (m+1) b k) ≠ 0 := by
      exact fun he => hh ((slots _ _).injective (σ.injective (he.trans hp.symm)))
    rcases hh : p with ⟨i,j⟩ | j
    · rw [sum_eq_single i]
      · fin_cases j
        · have h₀ : σ (left i) = 0 := by simpa [left, hh] using hp
          have h₁ : σ (right i) ≠ 0 := hn _ (by simp [hh])
          simp [h₀,h₁]
        · have h₁ : σ (right i) = 0 := by simpa [right, hh] using hp
          have h₀ : σ (left i) ≠ 0 := hn _ (by simp [hh])
          simp [h₀,h₁]
      · intro k _ hki
        have h₀ : σ (left k) ≠ 0 := hn _ (by simp [hh,hki])
        have h₁ : σ (right k) ≠ 0 := hn _ (by simp [hh,hki])
        simp [h₀,h₁]
      · simp
    · have h₀ : σ (tailSlot j) = 0 := by simpa [tailSlot, hh] using hp
      have hz : pairTerm K F σ = 0 := by
        have hf0 : F (σ (tailSlot j)) = 0 := h₀ ▸ hf j
        have hprod := prod_eq_zero (s := (univ : Finset (Fin b))) (f := fun j => F (σ (tailSlot j))) (mem_univ j) hf0
        simp [pairTerm, hprod]
      simp [hz]
  have HL (i : Fin (m+1)) : L (left i) = L (left 0) := by
    unfold L
    let ρ := blockPerm (b := b) (swap 0 i)
    refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ ?_
    intro σ
    change (if σ (left i) = 0 then pairTerm K F σ else 0) =
      if (σ * ρ) (left 0) = 0 then pairTerm K F (σ * ρ) else 0
    rw [pairTerm_block]
    simp [ρ]
  have HR (i : Fin (m+1)) : L (right i) = L (left i) := by
    unfold L
    refine Fintype.sum_equiv (Equiv.mulRight (swap (left i) (right i))) _ _ ?_
    intro σ
    change (if σ (right i) = 0 then pairTerm K F σ else 0) =
      if ((σ * swap (left i) (right i)) : Perm (Fin (size (m+1) b))) (left i) = 0
      then pairTerm K F (σ * swap (left i) (right i)) else 0
    rw [pairTerm_flip _ _ hs]
    simp
  rw [H]
  simp only [HR, HL, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, left_zero]
  have Hfix : L 0 = K 0 (Fin.succ 0) *
      pairSum (m := m) (b := b) (fun i j => K i.succ.succ j.succ.succ)
        (fun i => F i.succ.succ) := by
    have hfirst : L 0 = ∑ σ : Perm (Fin (size m b + 1)), pairTerm K F (fixZero σ) :=
      sum_fixZero (n := size m b + 1) (pairTerm K F)
    rw [hfirst]
    have hfilter : (∑ σ : Perm (Fin (size m b+1)), pairTerm K F (fixZero σ)) =
        ∑ σ : Perm (Fin (size m b+1)),
          if σ 0 = 0 then pairTerm K F (fixZero σ) else 0 := by
      refine sum_congr rfl fun σ _ => ?_
      by_cases h : σ 0 = 0
      · simp [h]
      · have hk' : K (fixZero σ (left (b := b) (0 : Fin (m+1))))
            (fixZero σ (right (b := b) (0 : Fin (m+1)))) = 0 := by
          simp only [left_zero, right_zero, fixZero_zero, fixZero_succ]
          exact hk _ (Fin.succ_ne_zero _) (fun he => h (Fin.succ_injective _ he))
        have hh := prod_eq_zero (s := (univ : Finset (Fin (m+1))))
          (f := fun i => K (fixZero σ (left (b := b) i)) (fixZero σ (right (b := b) i)))
          (mem_univ 0) hk'
        rw [if_neg h]
        unfold pairTerm
        rw [hh]
        ring
    refine hfilter.trans ((sum_fixZero (n := size m b) (fun σ => pairTerm K F (fixZero σ))).trans ?_)
    rw [pairSum, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [pairTerm, psign_fixZero, Fin.prod_univ_succ, left_zero, right_zero,
      fixZero_zero, fixZero_succ]
    have hL (i : Fin m) : left (b := b) i.succ = (left (b := b) i).succ.succ := by
      apply Fin.ext; simp; omega
    have hR (i : Fin m) : right (b := b) i.succ = (right (b := b) i).succ.succ := by
      apply Fin.ext; simp; omega
    have hB (j : Fin b) : tailSlot (m := m+1) j = (tailSlot (m := m) j).succ.succ := by
      apply Fin.ext; simp; omega
    simp_rw [hL, hR, hB, fixZero_succ]
    ring
  rw [Hfix]
  push_cast
  ring

private def rawKernel {n : ℕ} (odd : Bool) (C : Fin n → ℕ) (i j : Fin n) : ℚ :=
  if odd && decide (C i = C j) then 0 else if i < j then 1 else if j < i then -1 else 0

private def altColor {n : ℕ} (C : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, j.val = i.val+1 → C i ≠ C j

private lemma rawKernel_skew {n : ℕ} (odd : Bool) (C : Fin n → ℕ) (i j : Fin n) :
    rawKernel odd C i j = -rawKernel odd C j i := by
  by_cases h : C i = C j <;> cases odd <;>
    simp [rawKernel, h] <;> split_ifs <;> (try omega) <;> norm_num

private lemma pairSum_bad {m b : ℕ} (C : Fin (size m b) → ℕ) (h : ¬altColor C) :
    pairSum (rawKernel true C) (fun _ => 1) = 0 := by
  unfold altColor at h
  push Not at h
  obtain ⟨i,j,hij,hC⟩ := h
  have E (k : Fin (size m b)) : rawKernel true C i k = rawKernel true C j k := by
    by_cases h₁ : k = i
    · subst k; simp [rawKernel, hC]
    by_cases h₂ : k = j
    · subst k; simp [rawKernel, hC]
    have hn₁ : i.val ≠ k.val := fun H => h₁ (Fin.ext H).symm
    have hn₂ : j.val ≠ k.val := fun H => h₂ (Fin.ext H).symm
    have hlt : i < k ↔ j < k := by change i.val < k.val ↔ j.val < k.val; omega
    have hgt : k < i ↔ k < j := by change k.val < i.val ↔ k.val < j.val; omega
    simp [rawKernel, hC, hlt, hgt]
  exact pairSum_duplicate _ _ (by intro h; subst j; omega) E
    (fun k => by rw [rawKernel_skew _ _ k i, rawKernel_skew _ _ k j, E]) rfl

private lemma pairSum_empty (b : ℕ) (hb : b ≤ 1) (K : Fin (size 0 b) → Fin (size 0 b) → ℚ) :
    pairSum K (fun _ => 1) = 1 := by
  have : Subsingleton (Fin (size 0 b)) := by
    constructor; intro i j
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    change i.val < b at hi
    change j.val < b at hj
    omega
  let : Unique (Perm (Fin (size 0 b))) := uniqueOfSubsingleton 1
  simp [pairSum, pairTerm, psign]

private lemma tail_color {m b : ℕ} (C : Fin (size (m+1) b) → ℕ) (h : altColor C) :
    altColor (fun i : Fin (size m b) => C i.succ.succ) := by
  intro i j hij
  exact h _ _ (by simp; omega)

private lemma pairSum_head {m b : ℕ} (odd : Bool) (C : Fin (size (m+1) b) → ℕ)
    (j : Fin (size (m+1) b)) (hj : j ≠ 0)
    (hp : ∀ k, k ≠ 0 → rawKernel odd C 0 k - rawKernel odd C j k =
      if k = Fin.succ 0 then (if odd then 2 else 1) else 0) :
    pairSum (rawKernel odd C) (fun _ => 1) =
      (2*(m+1 : ℚ)) * (if odd then 2 else 1) *
        pairSum (m := m) (b := b) (rawKernel odd (fun i => C i.succ.succ)) (fun _ => 1) := by
  let K := rawKernel odd C
  let K' : Fin (size (m+1) b) → Fin (size (m+1) b) → ℚ := fun i k =>
    if i = 0 then K i k - K j k else if k = 0 then K i k - K i j else K i k
  let F' : Fin (size (m+1) b) → ℚ := fun i => if i = 0 then 1-1 else 1
  have hK : ∀ i k, K i k = -K k i := rawKernel_skew _ _
  have hs : ∀ i k, i ≠ k → K' i k = -K' k i := by
    intro i k hik
    by_cases hi : i = 0
    · subst i
      simp only [K', if_true, if_neg hik.symm]
      rw [hK 0 k, hK j k]
      ring
    · by_cases hk : k = 0
      · subst k
        simp only [K', if_true, if_neg hi]
        rw [hK i 0, hK i j]
        ring
      · simp [K', hi, hk, hK i k]
  have h0 (k : Fin (size (m+1) b)) (hk : k ≠ 0) (hk' : k ≠ Fin.succ 0) :
      K' 0 k = 0 := by simpa only [K', K, if_pos rfl, if_neg hk'] using hp k hk
  have h1 : K' 0 (Fin.succ 0) = (if odd then 2 else 1) := by
    simpa [K', K] using hp (Fin.succ 0) (Fin.succ_ne_zero _)
  have he : pairSum K' F' = pairSum K (fun _ => 1) :=
    pairSum_subtract K (fun _ => 1) hj.symm
  rw [← he, pairSum_pivot K' F' hs h0 (by intro x; simp [F']), h1]
  congr 1
  unfold pairSum
  refine sum_congr rfl fun σ _ => ?_
  simp [pairTerm, K', F', K, Fin.succ_ne_zero, rawKernel]

private lemma pairSum_all (m b : ℕ) (hb : b ≤ 1) (C : Fin (size m b) → ℕ) :
    pairSum (rawKernel false C) (fun _ => 1) = (2 : ℚ)^m * m.factorial := by
  induction m with
  | zero => simpa using pairSum_empty b hb (rawKernel false C)
  | succ m ih =>
    rw [pairSum_head false C (Fin.succ 0) (Fin.succ_ne_zero _)]
    · rw [ih, pow_succ, Nat.factorial_succ]
      push_cast
      norm_num
      ring
    · intro k hk
      have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
      have hk0' : (0 : Fin (size (m+1) b)) < k := by change 0 < k.val; omega
      by_cases h : k = Fin.succ 0
      · subst k
        simp only [rawKernel, Bool.false_and, Bool.false_eq_true, if_false,
          if_pos hk0', lt_irrefl, if_neg (not_lt_of_ge (Fin.zero_le _))]
        norm_num
      · have hk1 : k.val ≠ 1 := fun hh => h (Fin.ext hh)
        have hl : (Fin.succ 0 : Fin (size (m+1) b)) < k := by change 1 < k.val; omega
        simp only [rawKernel, Bool.false_and, Bool.false_eq_true, if_false,
          if_pos hk0', if_pos hl, if_neg h, sub_self]

private lemma pairSum_odd (m b : ℕ) (hb : b ≤ 1) (C : Fin (size m b) → ℕ)
    (hC : ∀ i, C i < 2) (ha : altColor C) :
    pairSum (rawKernel true C) (fun _ => 1) =
      ((2 : ℚ)^m * m.factorial) * (2 : ℚ)^(m-(1-b)) := by
  induction m with
  | zero => simpa using pairSum_empty b hb (rawKernel true C)
  | succ m ih =>
    by_cases hs : 2 < size (m+1) b
    · let j : Fin (size (m+1) b) := ⟨2,hs⟩
      have h01 : C 0 ≠ C (Fin.succ 0) := ha _ _ rfl
      have h12 : C (Fin.succ 0) ≠ C j := ha _ _ rfl
      have h02 : C 0 = C j := by
        have h0 := hC 0
        have h1 := hC (Fin.succ 0)
        have h2 := hC j
        omega
      have hp (k : Fin (size (m+1) b)) (hk : k ≠ 0) :
          rawKernel true C 0 k - rawKernel true C j k =
            if k = Fin.succ 0 then (2 : ℚ) else 0 := by
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        have hk0' : (0 : Fin (size (m+1) b)) < k := by change 0 < k.val; omega
        by_cases h : k = Fin.succ 0
        · subst k
          have hlt : (Fin.succ 0 : Fin (size (m+1) b)) < j := by change 1 < 2; decide
          have hnot := Ne.symm h12
          simp only [rawKernel, Bool.true_and, decide_eq_true_eq, if_neg h01, if_neg hnot,
            if_pos hk0', if_pos hlt, if_neg hlt.not_gt]
          norm_num
        · by_cases hj : k = j
          · subst k
            simp only [rawKernel, Bool.true_and, decide_eq_true_eq, h02, if_true, if_neg h, sub_self]
          · have hk1 : k.val ≠ 1 := fun hh => h (Fin.ext hh)
            have hk2 : k.val ≠ 2 := fun hh => hj (Fin.ext hh)
            have hlt : j < k := by change 2 < k.val; omega
            simp only [rawKernel, Bool.true_and, decide_eq_true_eq, if_pos hk0', if_pos hlt,
              if_neg h, h02, sub_self]
      have hJ : j ≠ 0 := by intro h; have H := congrArg Fin.val h; change 2 = 0 at H; omega
      rw [pairSum_head true C j hJ (by exact hp)]
      simp only [if_true]
      rw [ih _ (fun i => hC _) (tail_color C ha), pow_succ _ m, Nat.factorial_succ]
      have hM : m+1-(1-b) = m-(1-b)+1 := by unfold size at hs; omega
      rw [hM, pow_succ]
      push_cast
      ring
    · have hmb : m = 0 ∧ b = 0 := by unfold size at hs; omega
      rcases hmb with ⟨rfl,rfl⟩
      rw [pairSum_pivot _ _ (fun i j _ => rawKernel_skew _ _ i j)]
      · rw [pairSum_empty _ (by decide)]
        have h01 : C 0 ≠ C (Fin.succ 0) := ha _ _ rfl
        simp only [rawKernel, Bool.true_and, decide_eq_true_eq, if_neg h01]
        norm_num
      · intro j h0 h1
        exact False.elim (by fin_cases j <;> contradiction)
      · exact Fin.elim0

end PairingSum

section FoldEvaluation

private def foldExp (m b : ℕ) : (Fin (size m b) →₀ ℕ) →+ (Fin m → ℤ) where
  toFun e i := (e (left i) : ℤ) - e (right i)
  map_zero' := by ext i; simp
  map_add' e f := by ext i; simp only [Finsupp.add_apply, Nat.cast_add, Pi.add_apply]; ring

private def foldHom (m b : ℕ) : MvPolynomial (Fin (size m b)) ℤ →+* Laurent (Fin m) :=
  (AddMonoidAlgebra.mapDomainRingHom ℚ (foldExp m b)).comp
    (MvPolynomial.map (Int.castRingHom ℚ))

private lemma foldHom_monomial {m b : ℕ} (e : Fin (size m b) →₀ ℕ) (c : ℤ) :
    foldHom m b (MvPolynomial.monomial e c) = (c : ℚ) • mon (foldExp m b e) := by
  rw [foldHom, RingHom.comp_apply, MvPolynomial.map_monomial]
  change AddMonoidAlgebra.mapDomain (foldExp m b) (AddMonoidAlgebra.single e (Int.castRingHom ℚ c)) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  simp [mon, AddMonoidAlgebra.smul_single]

private lemma foldHom_X {m b : ℕ} (k : Fin (size m b)) :
    foldHom m b (.X k) = folded (fun i => u i 1) (fun i => u i (-1)) k := by
  rw [MvPolynomial.X, foldHom_monomial]
  simp only [Int.cast_one, one_smul]
  obtain ⟨k, rfl⟩ := (slots m b).surjective k
  rcases k with ⟨i,j⟩ | j
  · have H : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases H with rfl | rfl
    · change mon (foldExp m b (Finsupp.single (left i) 1)) = folded _ _ (left i)
      rw [folded_left]
      congr 1
      ext k
      simp only [foldExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, evec, left, right]
      by_cases h : k = i
      · subst k; simp
      · simp [h]
    · change mon (foldExp m b (Finsupp.single (right i) 1)) = folded _ _ (right i)
      rw [folded_right]
      congr 1
      ext k
      simp only [foldExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, evec, left, right]
      by_cases h : k = i
      · subst k; simp
      · simp [h]
  · change mon (foldExp m b (Finsupp.single (tailSlot j) 1)) = folded _ _ (tailSlot j)
    rw [folded_single, ← mon_zero]
    congr 1
    ext k
    simp [foldExp, left, right, tailSlot]

private lemma oriented_edges (m : ℕ) :
    (∏ ij ∈ edges (Fin m), edge ij) =
      (∏ i : Fin m, ∏ j ∈ Ioi i, ((-1 : ℚ) • ((z i - z j) ^ 6 : Laurent (Fin m)))) := by
  let S : Finset (Fin m × Fin m) := univ.filter fun ij => ij.1 < ij.2
  let T : Finset (Fin m × Fin m) := univ.filter fun ij => ij.2 < ij.1
  have H : edges (Fin m) = S ∪ T := by
    ext ij
    simp only [edges, S, T, mem_union, mem_filter, mem_univ, true_and]
    exact ne_iff_lt_or_gt
  have Hd : Disjoint S T := by
    refine disjoint_left.2 ?_
    intro ⟨i,j⟩ hi hj
    simp [S,T] at hi hj
    exact hi.asymm hj
  rw [H, prod_union Hd]
  have Ht : (∏ ij ∈ T, edge ij) = ∏ ij ∈ S, edge ij.swap :=
    prod_equiv (Equiv.prodComm _ _) (by simp [S,T]) (by intros; rfl)
  rw [Ht, ← prod_mul_distrib]
  have Hs := prod_finset_product S (univ : Finset (Fin m)) Ioi
    (by intro ij; simp [S]) (f := fun ij => edge ij * edge ij.swap)
  exact Hs.trans (by
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    simp only [edge, Prod.swap, neg_one_smul]
    ring)

private lemma prod_smul_rat {α R : Type*} [CommSemiring R] [Algebra ℚ R]
    (s : Finset α) (a : α → ℚ) (f : α → R) :
    (∏ i ∈ s, a i • f i) = (∏ i ∈ s, a i) • ∏ i ∈ s, f i := by
  simp only [Algebra.smul_def, ← prod_mul_distrib, map_prod]

private lemma folded_cube (m b : ℕ) (hb : b ≤ 1) :
    ∃ c : ℚ, c ≠ 0 ∧
      foldHom m b (OMA.S_oeis_a072888.vandermonde (size m b) ^ 3) =
        c • ((∏ i : Fin m, v i) * weight (ι := Fin m) (3*b)) := by
  let σ : ℚ := ∏ _i : Fin m, (-1 : ℚ)^(3*b)
  let τ : ℚ := ∏ i : Fin m, ∏ _j ∈ Ioi i, (-1 : ℚ)
  refine ⟨σ * τ, mul_ne_zero (Finset.prod_ne_zero_iff.mpr (by simp))
    (Finset.prod_ne_zero_iff.mpr (by simp)), ?_⟩
  simp only [OMA.S_oeis_a072888.vandermonde, map_pow, map_prod, map_sub, foldHom_X]
  have Hfilter (i : Fin (size m b)) : univ.filter (fun j => i < j) = Ioi i := by ext; simp
  simp_rw [Hfilter]
  change vand (folded (b := b) (fun i => u i 1) (fun i => u i (-1))) ^ 3 = _
  rw [fold_vand hb _ _ u_inv]
  simp only [mul_pow, ← prod_pow, ← pow_mul, v]
  have h₁ (i : Fin m) :
      (2 - (u i 1 + u i (-1))) ^ (b*3) =
        ((-1 : ℚ) ^ (3*b)) • ((z i - 4) ^ (3*b)) := by
    rw [Nat.mul_comm b]
    have H : 2 - (u i 1 + u i (-1)) = (-1 : ℚ) • (z i - 4) := by
      simp only [neg_one_smul, z]
      ring
    rw [H, smul_pow]
  have h₂ (i j : Fin m) :
      (u i 1 + u i (-1) - (u j 1 + u j (-1))) ^ (2*3) = (z i - z j) ^ 6 := by
    unfold z
    congr 1
    ring
  simp_rw [h₁, h₂]
  rw [prod_smul_rat]
  unfold weight localWeight
  rw [oriented_edges m]
  simp_rw [prod_smul_rat]
  change _ = (σ * τ) • (_ * (((∏ i : Fin m, _ * _)) * (τ • _)))
  simp only [prod_mul_distrib, Algebra.smul_def, map_mul]
  have ht : (algebraMap ℚ (Laurent (Fin m))) τ * (algebraMap ℚ (Laurent (Fin m))) τ = 1 := by
    rw [← map_mul]
    have H : τ * τ = 1 := by
      simp only [τ, ← prod_mul_distrib, neg_one_mul, neg_neg, prod_const_one]
    rw [H, map_one]
  have hv : (∏ i : Fin m, v i) * (∏ i : Fin m, v i ^ 2) =
      ∏ i : Fin m, (u i 1 - u i (-1)) ^ 3 := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by unfold v; ring
  rw [← hv]
  -- Each directed edge and its reverse contribute the sign (-1).
  let V₁ : Laurent (Fin m) := ∏ i : Fin m, v i
  let V₂ : Laurent (Fin m) := ∏ i : Fin m, v i ^ 2
  let S : Laurent (Fin m) := ∏ i : Fin m, (z i - 4) ^ (3*b)
  let E : Laurent (Fin m) := ∏ i : Fin m, ∏ j ∈ Ioi i, (z i - z j) ^ 6
  let a := algebraMap ℚ (Laurent (Fin m)) σ
  let t := algebraMap ℚ (Laurent (Fin m)) τ
  change (V₁ * V₂) * (a*S) * E = (a*t) * (V₁ * ((V₂*S) * (t*E)))
  linear_combination -(V₁ * V₂ * S * E * a) * ht

private lemma folded_weight_ratio (m b : ℕ) (hm : 0 < m) (hb : b ≤ 1) :
    let P := foldHom m b (OMA.S_oeis_a072888.vandermonde (size m b) ^ 3)
    coordWeight (fun _ => kernel true) P =
      (2 : ℚ) ^ (m - (1-b)) * coordWeight (fun _ => kernel false) P := by
  dsimp only
  obtain ⟨c, -, hc⟩ := folded_cube m b hb
  rw [hc, map_smul, map_smul, kernel_folded true, kernel_folded false]
  simp only [if_true, Bool.false_eq_true, if_false, Fintype.card_fin, smul_eq_mul]
  have H := moment_univ (ι := Fin m) b hb (by simpa)
  simp only [moment, prod_empty, mul_comm (weight (ι := Fin m) (3*b))] at H
  rw [H]
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · have Hm : m = (m-1)+1 := by omega
    nth_rw 1 [Hm]
    rw [pow_succ]
    norm_num
    ring
  · norm_num
    ring

private lemma coordWeight_support (m b : ℕ) (odd : Bool)
    (p : MvPolynomial (Fin (size m b)) ℤ) :
    coordWeight (fun _ => kernel odd) (foldHom m b p) =
      ∑ e ∈ p.support, ((MvPolynomial.coeff e p : ℤ) : ℚ) *
        ∏ i : Fin m, kernel odd ((e (left i) : ℤ) - e (right i)) := by
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, foldHom_monomial, coordWeight, map_smul, linearWeight_mon, smul_eq_mul]
  rfl

end FoldEvaluation

section SortedCoefficients

open Equiv
private abbrev cube (n : ℕ) := OMA.S_oeis_a072888.vandermonde n ^ 3

private def reorder {n : ℕ} (σ : Perm (Fin n)) (e : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivMapDomain σ.symm e

@[simp] private lemma reorder_apply {n : ℕ} (σ : Perm (Fin n)) (e : Fin n →₀ ℕ) (i : Fin n) :
    reorder σ e i = e (σ i) := by simp [reorder, Finsupp.equivMapDomain_apply]

private lemma coeff_reorder {n : ℕ} (σ : Perm (Fin n)) (e : Fin n →₀ ℕ) :
    MvPolynomial.coeff (reorder σ e) (cube n) = (σ.sign : ℤ) * MvPolynomial.coeff e (cube n) := by
  let V := OMA.S_oeis_a072888.vandermonde n
  let a : ℤ := σ.sign
  have ha : a*a = 1 := by
    change ((σ.sign : ℤ) * (σ.sign : ℤ)) = 1
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hσ : MvPolynomial.rename σ.symm V = MvPolynomial.C a * V := by
    unfold V OMA.S_oeis_a072888.vandermonde
    simp only [map_prod, map_sub, MvPolynomial.rename_X]
    have H (i : Fin n) : univ.filter (fun j => i < j) = Ioi i := by ext; simp
    simp_rw [H]
    rw [show MvPolynomial.C a = (a : MvPolynomial (Fin n) ℤ) from
      map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) a]
    have h := Equiv.Perm.prod_Ioi_comp_eq_sign_mul_prod σ.symm
      (f := fun i j => (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℤ))
      (fun i j => (neg_sub _ _).symm)
    rw [Perm.sign_symm] at h
    exact h
  have hσ3 : MvPolynomial.rename σ.symm (V^3) = MvPolynomial.C a * V^3 := by
    rw [map_pow, hσ, mul_pow, ← map_pow]
    congr 2
    rw [pow_succ, pow_two, ha, one_mul]
  have hc := MvPolynomial.coeff_rename_mapDomain σ.symm σ.symm.injective (V^3) e
  rw [← Finsupp.equivMapDomain_eq_mapDomain, ← reorder, hσ3, MvPolynomial.coeff_C_mul] at hc
  change _ = a * MvPolynomial.coeff e (V^3)
  linear_combination a * hc - MvPolynomial.coeff (reorder σ e) (V^3) * ha

private lemma reorder_support {n : ℕ} (σ : Perm (Fin n)) (e : Fin n →₀ ℕ) :
    reorder σ e ∈ (cube n).support ↔ e ∈ (cube n).support := by
  simp only [MvPolynomial.mem_support_iff, coeff_reorder, mul_ne_zero_iff]
  have hz : (σ.sign : ℤ) ≠ 0 := Units.ne_zero _
  simp [hz]

private lemma support_injective {n : ℕ} (e : Fin n →₀ ℕ) (he : e ∈ (cube n).support) :
    Function.Injective (fun i => e i) := by
  intro i j h
  by_contra hn
  have hswap : reorder (swap i j) e = e := by
    ext k
    exact apply_swap_eq_self h k
  have H := coeff_reorder (swap i j) e
  rw [hswap, Perm.sign_swap hn] at H
  have Hz : MvPolynomial.coeff e (cube n) ≠ 0 := MvPolynomial.mem_support_iff.mp he
  simp only [Units.val_neg, Units.val_one, neg_one_mul] at H
  exact Hz (by omega)

private lemma exists_sorted {n : ℕ} (e : Fin n →₀ ℕ) (he : Function.Injective (fun i => e i)) :
    ∃ d : Fin n →₀ ℕ, ∃ σ : Equiv.Perm (Fin n),
      StrictAnti (fun i => d i) ∧ reorder σ d = e := by
  let s : Finset ℕ := univ.image (fun i => e i)
  have hc : s.card = n := by simp [s, card_image_of_injective _ he]
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (s.orderEmbOfFin hc ∘ Fin.rev)
  let f : Fin n ≃ s := Equiv.ofBijective (fun i => ⟨e i, mem_image_of_mem _ (mem_univ i)⟩) (by
    constructor
    · intro i j h; exact he (congrArg Subtype.val h)
    · intro x
      obtain ⟨i, -, hi⟩ := mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩)
  let σ : Perm (Fin n) := (f.trans (s.orderIsoOfFin hc).symm.toEquiv).trans Fin.revPerm
  refine ⟨d, σ, ?_, ?_⟩
  · have H := (s.orderEmbOfFin hc).strictMono.comp_strictAnti Fin.rev_strictAnti
    simpa [d, Function.comp_def] using H
  · ext i
    simp [d, σ, f, ← coe_orderIsoOfFin_apply]
    rfl

private lemma sorted_unique {n : ℕ} {d e : Fin n →₀ ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hd : StrictAnti (fun i => d i)) (he : StrictAnti (fun i => e i))
    (h : reorder σ d = reorder τ e) : d = e ∧ σ = τ := by
  let ρ := τ * σ⁻¹
  have H (i : Fin n) : d i = e (ρ i) := by
    simpa [ρ, Perm.mul_apply] using DFunLike.congr_fun h (σ.symm i)
  have hρ : StrictMono ρ := by
    intro i j hij
    apply he.lt_iff_gt.mp
    rw [← H, ← H]
    exact hd hij
  have hi : ∀ i, ρ i = i := congrFun hρ.eq_id
  have hde : d = e := by ext i; simpa [hi] using H i
  subst e
  exact ⟨rfl, Perm.ext fun i => hd.injective (by simpa using DFunLike.congr_fun h i)⟩

private lemma sorted_orbit_sum {n : ℕ} (f : (Fin n →₀ ℕ) → ℚ) :
    (∑ e ∈ (cube n).support, f e) =
      ∑ e ∈ (cube n).support.filter (fun e => StrictAnti (fun i => e i)),
        ∑ σ : Equiv.Perm (Fin n), f (reorder σ e) := by
  classical
  rw [← sum_product' _ _ (fun e σ => f (reorder σ e))]
  symm
  refine sum_nbij (fun x => reorder x.2 x.1) ?_ ?_ ?_ ?_
  · intro x hx
    exact (reorder_support _ _).2 (mem_filter.mp (mem_product.mp hx).1).1
  · rintro ⟨e,σ⟩ hx ⟨d,τ⟩ hy hh
    exact Prod.ext (sorted_unique (mem_filter.mp (mem_product.mp hx).1).2
      (mem_filter.mp (mem_product.mp hy).1).2 hh).1
      (sorted_unique (mem_filter.mp (mem_product.mp hx).1).2
        (mem_filter.mp (mem_product.mp hy).1).2 hh).2
  · intro e he
    obtain ⟨d,σ,hd,rfl⟩ := exists_sorted e (support_injective e he)
    exact ⟨(d,σ), mem_product.mpr ⟨mem_filter.mpr ⟨(reorder_support _ _).mp he,hd⟩,
      mem_univ _⟩, rfl⟩
  · intros; rfl

private lemma kernel_sorted {n : ℕ} (odd : Bool) {e : Fin n →₀ ℕ}
    (he : StrictAnti (fun i => e i)) (i j : Fin n) :
    kernel odd ((e i : ℤ) - e j) = rawKernel odd (fun k => e k % 2) i j := by
  have hpar : ((e i : ℤ) - (e j : ℤ)) % 2 = 0 ↔ e i % 2 = e j % 2 := by omega
  have hlt : 0 < (e i : ℤ) - (e j : ℤ) ↔ i < j := by
    rw [sub_pos, Int.ofNat_lt]
    exact he.lt_iff_gt
  have hgt : (e i : ℤ) - (e j : ℤ) < 0 ↔ j < i := by
    rw [sub_neg, Int.ofNat_lt]
    exact he.lt_iff_gt
  simp only [kernel, rawKernel, hpar, hlt, hgt]

private lemma folded_sorted (m b : ℕ) (odd : Bool) :
    coordWeight (fun _ => kernel odd) (foldHom m b (cube (size m b))) =
      ∑ e ∈ (cube (size m b)).support.filter (fun e => StrictAnti (fun i => e i)),
        ((MvPolynomial.coeff e (cube (size m b)) : ℤ) : ℚ) *
          pairSum (rawKernel odd (fun i => e i % 2)) (fun _ => 1) := by
  classical
  rw [coordWeight_support, sorted_orbit_sum]
  refine sum_congr rfl fun e he => ?_
  have h := (mem_filter.mp he).2
  unfold pairSum
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [coeff_reorder, Int.cast_mul, reorder_apply, kernel_sorted odd h, pairTerm,
    prod_const_one, mul_one, psign]
  ring

private lemma alt_iff_uniform {n : ℕ} {e : Fin n →₀ ℕ} (he : StrictAnti (fun i => e i)) :
    altColor (fun i => e i % 2) ↔
      (∀ i : Fin n, (e i - (n-1-i.val)) % 2 = 0) ∨ (∀ i : Fin n, (e i - (n-1-i.val)) % 2 = 1) := by
  let r (i : Fin n) := (e i - (n-1-i.val)) % 2
  have hpair (i j : Fin n) (hij : j.val = i.val+1) :
      e i % 2 ≠ e j % 2 ↔ r i = r j := by
    have hi := OMA.R_oeis_a072888_R1.strictAnti_lower he i
    have hj := OMA.R_oeis_a072888_R1.strictAnti_lower he j
    have hj' := j.isLt
    dsimp [r]
    omega
  change altColor (fun i => e i %2) ↔ (∀ i, r i = 0) ∨ (∀ i, r i = 1)
  constructor
  · intro hc
    cases n with
    | zero => exact Or.inl (fun j => Fin.elim0 j)
    | succ n =>
      have hr (i : Fin (n+1)) : r i = r 0 := by
        induction i using Fin.induction with
        | zero => rfl
        | succ i ih =>
          exact ((hpair i.castSucc i.succ rfl).mp (hc _ _ rfl)).symm.trans ih
      have hh : r 0 = 0 ∨ r 0 = 1 := by dsimp [r]; omega
      exact hh.imp (fun h i => (hr i).trans h) (fun h i => (hr i).trans h)
  · rintro (ha|ha) i j h
    · exact (hpair _ _ h).mpr ((ha i).trans (ha j).symm)
    · exact (hpair _ _ h).mpr ((ha i).trans (ha j).symm)

private theorem mixed_zero (m b : ℕ) (hm : 0 < m) (hb : b ≤ 1) :
    let n := size m b
    ∑ e ∈ (cube n).support.filter (fun e => StrictAnti (fun i => e i) ∧
        ¬ (∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 0) ∧
        ¬ (∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 1)),
      MvPolynomial.coeff e (cube n) = 0 := by
  classical
  dsimp only
  let n := size m b
  let S := (cube n).support.filter (fun e => StrictAnti (fun i => e i))
  let C (e : Fin n →₀ ℕ) := altColor (fun i => e i % 2)
  let f (e : Fin n →₀ ℕ) : ℚ := (MvPolynomial.coeff e (cube n) : ℤ)
  let A : ℚ := 2 ^ (m - (1-b))
  let B : ℚ := 2 ^ m * m.factorial
  have HA : A ≠ 0 := by unfold A; positivity
  have HB : B ≠ 0 := by unfold B; positivity
  have H := folded_weight_ratio m b hm hb
  dsimp only at H
  rw [folded_sorted, folded_sorted] at H
  change (∑ e ∈ S, f e * _) = A * ∑ e ∈ S, f e * _ at H
  have hAll (e : Fin n →₀ ℕ) :
      pairSum (rawKernel false (fun i => e i % 2)) (fun _ => 1) = B :=
    pairSum_all m b hb _
  have hOdd (e : Fin n →₀ ℕ) :
      pairSum (rawKernel true (fun i => e i % 2)) (fun _ => 1) = if C e then B*A else 0 := by
    by_cases h : C e
    · rw [if_pos h]
      exact pairSum_odd m b hb _ (fun i => Nat.mod_lt _ (by decide)) h
    · rw [if_neg h]
      exact pairSum_bad _ h
  simp_rw [hOdd, hAll, mul_ite, mul_zero, ← sum_filter, ← sum_mul] at H
  have hsum : (∑ e ∈ S.filter C, f e) = ∑ e ∈ S, f e := by
    apply mul_right_cancel₀ (mul_ne_zero HB HA)
    linear_combination H
  have hs := sum_filter_add_sum_filter_not S C f
  have Hz : ∑ e ∈ S.filter (fun e => ¬ C e), f e = 0 := by linarith
  have hfilter : S.filter (fun e => ¬ C e) =
      (cube n).support.filter (fun e => StrictAnti (fun i => e i) ∧
        ¬ (∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 0) ∧
        ¬ (∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 1)) := by
    ext e
    simp only [S, mem_filter, and_assoc]
    by_cases h : StrictAnti (fun i => e i)
    · simp [C, h, alt_iff_uniform h, not_or]
    · simp [h]
  rw [hfilter] at Hz
  simpa only [f, ← Int.cast_sum, Int.cast_eq_zero] using Hz

end SortedCoefficients

end

end A072888H1

theorem OMA.solution : OMA.R_oeis_a072888_R1.H1 := by
  intro n hn
  have he : n = A072888H1.size (n/2) (n%2) := by unfold A072888H1.size; omega
  have H := A072888H1.mixed_zero (n/2) (n%2) (by omega) (by omega)
  rwa [← he] at H

