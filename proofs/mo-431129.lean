import OMAStatements.S_mo_431129

/-!
Fedor Petrov's answer to Brendan McKay's question uses finite-dimensional
norm equivalence and replication of samples. This proof builds a finite
testing set: put integer masses at k distinct positive atoms, with each mass
between zero and k. The moment matrix is invertible by Vandermonde, and
polynomial interpolation on the grid shows that the tests separate every
coefficient vector. Replicate all masses and add zeros for any n ≥ k².
-/

namespace OMA.S_mo_431129
open Finset MvPolynomial Matrix

private noncomputable def atom {k : ℕ} (i : Fin k) : ℝ := ((i.val:ℝ)+1)/k
private def lengthSum {k : ℕ} (e : Part k) := ∑ j, (e.val j).val
private lemma lengthSum_le {k : ℕ} (e : Part k) : lengthSum e ≤ k := by
  exact (sum_le_sum fun j _ => Nat.le_mul_of_pos_left (e.val j).val (Nat.succ_pos j.val)).trans_eq e.property

private noncomputable def powers (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j i => (atom i)^(j.val+1)

private lemma powers_surjective {k : ℕ} (hk : 0<k) : Function.Surjective (powers k).mulVec := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hinj : Function.Injective (atom (k:=k)) := by
    intro i j he
    apply Fin.ext
    exact_mod_cast (show (i.val:ℝ)=j.val by
      have := (div_left_inj' hk'.ne').mp he
      simpa using this)
  have hmat : powers k=(Matrix.vandermonde (atom (k:=k))).transpose*Matrix.diagonal atom := by
    ext i j
    simp [powers,pow_succ,Matrix.vandermonde_apply]
  apply Matrix.mulVec_surjective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [isUnit_iff_ne_zero,hmat,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal]
  exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
    (prod_ne_zero_iff.mpr fun i _ => (div_pos (by positivity) hk').ne')

private abbrev Grid (k : ℕ) := Fin k → Fin (k+1)
private noncomputable def values {k : ℕ} (z : Fin k → ℝ) (e : Part k) : ℝ :=
  ∏ j, z j^(e.val j).val
private noncomputable def testing (k : ℕ) : (Part k → ℝ) →ₗ[ℝ] (Grid k → ℝ) where
  toFun a r := ∑ e, a e * values ((powers k).mulVec (fun i => (r i).val)) e
  map_add' a b := by funext r; simp [add_mul,sum_add_distrib]
  map_smul' c a := by funext r; simp [mul_assoc,Finset.mul_sum]

private noncomputable def exponent {k : ℕ} (e : Part k) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (e.val j).val)
private lemma exponent_injective {k : ℕ} : Function.Injective (exponent (k:=k)) := by
  intro e f h
  apply Subtype.ext
  funext j
  exact Fin.ext (congrArg (fun x : Fin k →₀ ℕ => x j) h)

private lemma testing_injective {k : ℕ} (hk : 0<k) : Function.Injective (testing k) := by
  classical
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro a ha
  let L (j : Fin k) : MvPolynomial (Fin k) ℝ := ∑ i, C (powers k j i) * X i
  let P : MvPolynomial (Fin k) ℝ := ∑ e, C (a e) * ∏ j, (L j)^(e.val j).val
  let Q : MvPolynomial (Fin k) ℝ := ∑ e, monomial (exponent e) (a e)
  have hL (x : Fin k → ℝ) (j : Fin k) : eval x (L j)=(powers k).mulVec x j := by
    simp [L,Matrix.mulVec,dotProduct]
  have hP (x : Fin k → ℝ) : eval x P=∑ e, a e*values ((powers k).mulVec x) e := by
    simp [P,values,hL]
  have hLdeg (j : Fin k) : (L j).totalDegree≤1 :=
    totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by simp)
  have hpdeg : P.totalDegree≤k := by
    apply totalDegree_finsetSum_le
    intro e _
    apply (totalDegree_mul ..).trans
    simp only [totalDegree_C,zero_add]
    apply (totalDegree_finsetProd ..).trans
    apply le_trans _ (lengthSum_le e)
    apply sum_le_sum
    intro j _
    exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hLdeg j)).trans_eq (Nat.mul_one _))
  let S := (Finset.univ : Finset (Fin (k+1))).image (fun i => (i.val:ℝ))
  have hinj : Function.Injective (fun i : Fin (k+1) => (i.val:ℝ)) := by
    intro i j h
    exact Fin.ext (Nat.cast_injective h)
  have hcard : S.card=k+1 := by simp [S,card_image_of_injective _ hinj]
  have hP0 : P=0 := eq_zero_of_eval_zero_at_prod_finset P (fun _ => S)
    (fun i => by rw [hcard]; exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree ..).trans hpdeg)) (by
      intro x hx
      choose r _ hr using fun j => Finset.mem_image.mp (hx j)
      rw [hP]
      have he : (fun j => ((r j).val:ℝ)) = x := funext hr
      rw [← he]
      exact congrFun ha r)
  have hQ (x : Fin k → ℝ) : eval x Q=∑ e, a e*values x e := by
    simp only [Q,map_sum,eval_monomial,values]
    apply sum_congr rfl
    intro e _
    congr 1
    rw [Finsupp.prod_fintype]
    · rfl
    · simp
  have hQ0 : Q=0 := MvPolynomial.funext fun z => by
    obtain ⟨x,rfl⟩ := powers_surjective hk z
    rw [hQ,← hP,hP0]
    simp
  funext e
  have h := congrArg (coeff (exponent e)) hQ0
  simpa [Q,coeff_sum,coeff_monomial,exponent_injective.eq_iff] using h

private lemma sample_grid {k n t : ℕ} (hk : 0<k) (htn : t*(k*k)≤n)
    (r : Grid k) : ∃ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (-1) 1) ∧
    ∀ j : Fin k, moment x (j.val+1) = ((t:ℝ)/n) * (powers k).mulVec (fun i => (r i).val) j := by
  classical
  let d (i : Fin k) := t*(r i).val
  let m := ∑ i, d i
  have hdim : m≤n := calc
    m ≤ ∑ _i : Fin k, t*k := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (r i).isLt)
    _ = t*(k*k) := by simp; ring
    _ ≤ n := htn
  let S := (Σ i : Fin k, Fin (d i)) ⊕ Fin (n-m)
  let E : Fin n ≃ S := Fintype.equivOfCardEq (by simp [S,m]; omega)
  let y : S → ℝ := Sum.elim (fun p => atom p.1) (fun _ => 0)
  refine ⟨y ∘ E,?_,?_⟩
  · intro i
    dsimp [Function.comp]
    cases E i with
    | inl v =>
      have hk' : 0<(k:ℝ) := by exact_mod_cast hk
      have hi : (v.1.val:ℝ)+1≤k := by exact_mod_cast v.1.isLt
      change -1 ≤ ((v.1.val:ℝ)+1)/k ∧ ((v.1.val:ℝ)+1)/k ≤ 1
      exact ⟨le_trans (by norm_num) (div_nonneg (by positivity) hk'.le), (div_le_one hk').mpr hi⟩
    | inr v => simp [y]
  · intro j
    have hs : (∑ i : Fin n, (y (E i))^(j.val+1)) = ∑ u : S, (y u)^(j.val+1) :=
      Fintype.sum_equiv E _ _ (fun _ => rfl)
    change (∑ i : Fin n, (y (E i))^(j.val+1)) / n = _
    rw [hs,Fintype.sum_sum_type,Fintype.sum_sigma]
    simp only [y,Sum.elim_inl,Sum.elim_inr,zero_pow (Nat.succ_ne_zero _),
      Finset.sum_const_zero,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,d,Nat.cast_mul]
    change (∑ i, ((t:ℝ)*(r i).val) * atom i^(j.val+1)) / n =
      (t/n) * ∑ i, (powers k j i)* (r i).val
    simp only [powers,Matrix.of_apply,Finset.sum_div,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring

end OMA.S_mo_431129

open Finset OMA.S_mo_431129

theorem OMA.solution : type_of% @OMA.S_mo_431129.main := by
  classical
  intro k hk
  obtain ⟨C,hC,hanti⟩ := (testing k).injective_iff_antilipschitz.mp (testing_injective hk)
  let M := k*k
  have hM : 0<M := Nat.mul_pos hk hk
  let δ := 1/((2:ℝ)*M)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hC' : (0:ℝ)<C := by exact_mod_cast hC
  refine ⟨δ^k/C,div_pos (pow_pos hδ _) hC',M,?_⟩
  intro n hn a _ha he
  let t := n/M
  have ht : 1≤t := (Nat.one_le_div_iff hM).mpr hn
  have htn : t*M≤n := Nat.div_mul_le_self _ _
  have hn2 : n≤2*t*M := by
    have hlt : n<(t+1)*M := (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self t)
    nlinarith
  have hnp : 0<n := lt_of_lt_of_le hM hn
  have ht_le : t≤n := (Nat.le_mul_of_pos_right _ hM).trans htn
  let α : ℝ := (t:ℝ)/n
  have hα : 0<α := by dsimp [α]; positivity
  have hα1 : α≤1 := (div_le_one (by exact_mod_cast hnp)).mpr (by exact_mod_cast ht_le)
  have hδα : δ≤α := by
    apply (div_le_div_iff₀ (by positivity : 0<(2:ℝ)*M) (by exact_mod_cast hnp : (0:ℝ)<n)).mpr
    have hh : (n:ℝ)≤2*(t:ℝ)*M := by exact_mod_cast hn2
    linarith
  let b (e : Part k) := a e * α^(lengthSum e)
  obtain ⟨e,he⟩ := he
  have hb : δ^k ≤ ‖b‖ := calc
    _ ≤ α^k := pow_le_pow_left₀ hδ.le hδα _
    _ ≤ α^(lengthSum e) := pow_le_pow_of_le_one hα.le hα1 (lengthSum_le e)
    _ = |b e| := by simp [b,abs_mul,abs_of_pos hα,he]
    _ ≤ ‖b‖ := norm_le_pi_norm b e
  have hh : ‖b‖ ≤ (C:ℝ)*‖testing k b‖ := by
    simpa using hanti.le_mul_dist b 0
  obtain ⟨r,_,hr⟩ := (Finset.univ : Finset (Grid k)).exists_max_image
    (fun r => |testing k b r|) Finset.univ_nonempty
  have hnorm : ‖testing k b‖ ≤ |testing k b r| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (fun i => hr i (mem_univ _))
  obtain ⟨x,hx,hxmom⟩ := sample_grid hk htn r
  refine ⟨x,hx,?_⟩
  have hxform : form a x=testing k b r := by
    change (∑ e, a e*∏ j, moment x (j.val+1) ^ (e.val j).val) =
      ∑ e, b e * values _ e
    apply sum_congr rfl
    intro e _
    simp_rw [hxmom,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]
    simp [b,lengthSum,α,values,mul_assoc]
  rw [hxform,div_le_iff₀ hC',mul_comm]
  exact hb.trans (hh.trans (mul_le_mul_of_nonneg_left hnorm hC'.le))
