import OMAStatements.S_oeis_a275345
import Mathlib

/-!
# Which eigenvalues determine the prime signature?

For Granvik's matrix (statement by @rgoldman73-dev), remove the trivial
unit eigenvalues by comparing the two characteristic polynomials after
padding each with `(X-1)` factors. The rank-one determinant identity below
identifies this normalized spectrum with the ordered-factorization counts.
For prime powers the reciprocal of the spectral radius is the root of
`(1-r)^e = r^2` in `(0,1)`. The unproved step concerns the largest root
for pairs above radius ten whose counts of ordered factorizations cross.
For those pairs it suffices to show stability of a common radius upon adjoining
a common fresh prime. The fifth-extension uniqueness theorem verifies the
separate rigidity step proposed in PR #174559.

PR #174443 gives a different proof of the signature-to-radius direction
using permutation similarity of divisor blocks.
-/

namespace OMA.R_oeis_a275345_R3
open OMA.S_oeis_a275345 Matrix Polynomial ArithmeticFunction
open scoped zeta PowerSeries NNReal ENNReal

/-- For the remaining pairs, adjoining the same fresh prime preserves equal radii. -/
def H1 : Prop := ∀ m n : ℕ, 0 < m → 0 < n → 10 < b m → ¬ (IsPrimePow m ∧ IsPrimePow n) →
  (∃ i : ℕ, (ζ^(i+1)) m < (ζ^(i+1)) n) →
  (∃ j : ℕ, (ζ^(j+1)) n < (ζ^(j+1)) m) →
  b m = b n → ∀ p : ℕ, p.Prime → ¬p ∣ m → ¬p ∣ n → b (p*m) = b (p*n)

/-- Recover all prime exponents from all non-unit eigenvalues with multiplicity. -/
def H2 : Prop := ∀ m n : ℕ, 0 < m → 0 < n →
  ((B m).charpoly * (X-1)^n = (B n).charpoly * (X-1)^m ↔ signature m = signature n) ∧
  ((∀ k : ℕ, (ζ^(k+1)) m = (ζ^(k+1)) n) ↔ signature m = signature n)

/-- The radius distinguishes every pair of positive prime-power exponents. -/
def H3 : Prop := ∀ p q a d : ℕ, p.Prime → q.Prime → a ≠ 0 → d ≠ 0 →
  (b (p^a) = b (q^d) ↔ a=d)

/-- Pointwise domination of the factorization counts, with one strict inequality,
    strictly orders the radii outside the prime-power case. Exact rational bounds
    distinguish every signature occurring at spectral radius at most ten. -/
def H4 : Prop := (∀ m n : ℕ, 0 < m → 0 < n → ¬ (IsPrimePow m ∧ IsPrimePow n) →
  (∀ k : ℕ, (ζ^(k+1)) m ≤ (ζ^(k+1)) n) →
  (∃ k : ℕ, (ζ^(k+1)) m < (ζ^(k+1)) n) → b m < b n) ∧
  (∀ m n : ℕ, 0 < m → 0 < n → b m ≤ 10 → b m = b n → signature m = signature n) ∧
  (∀ (a d : ℕ) (u v : ℕ → ℕ), 0<a → 0<d → (∀ k, 0<u k) → (∀ k, 0<v k) →
    (∀ k, signature (u k) = signature a + Multiset.replicate k 1) →
    (∀ k, signature (v k) = signature d + Multiset.replicate k 1) →
    (∀ k, b (u k) = b (v k)) → signature a = signature d)

section

/-- A rank-one column update recovers the ordered-factorization series. -/
theorem determinant_formula (n : ℕ) :
  let t : PowerSeries ℂ := PowerSeries.X
  let W : PowerSeries ℂ := PowerSeries.mk (fun k : ℕ => ((ArithmeticFunction.zeta^k) (n+1) : ℕ))
  (1-t) * ((B (n+1)).charpolyRev : PowerSeries ℂ) = (1-t*(1-t)*W)*(1-t)^(n+1) := by
  let base (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) (PowerSeries ℂ) := fun i j =>
    (if i = j then 1 else 0) - (if j.val+1 ∣ i.val+1 then (PowerSeries.X : PowerSeries ℂ) else 0)

  let series (n : ℕ) : (PowerSeries ℂ) := PowerSeries.mk (fun k => ((ζ^k) n : ℕ))

  have weight_sum {n : ℕ} (i : Fin (n+1)) (k : ℕ) :
      ∑ j : Fin (n+1), (if j.val+1 ∣ i.val+1 then (ζ^k) (j.val+1) else 0) = (ζ^(k+1)) (i.val+1) := by
    rw [pow_succ, mul_zeta_apply, ← Finset.sum_filter]
    apply Finset.sum_bij (fun (j : Fin (n+1)) _ => j.val+1)
    · intro j hj; simpa using hj
    · intro a _ b _ hab; apply Fin.ext; omega
    · intro a ha
      obtain ⟨hd,hpos⟩ := Nat.mem_divisors.mp ha
      have ha' := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _)
      have hb := Nat.le_of_dvd (Nat.succ_pos _) hd
      refine ⟨⟨a-1,by omega⟩,?_,by dsimp; omega⟩
      simp [Nat.sub_add_cancel ha',hd]
    · intro _ _; rfl

  let atom {n : ℕ} (j i : Fin (n+1)) : (PowerSeries ℂ) := if i=j then 1 else 0

  have weight_rec {n : ℕ} (i : Fin (n+1)) :
      series (i.val+1) - (PowerSeries.X : PowerSeries ℂ) * ∑ j : Fin (n+1), (if j.val+1 ∣ i.val+1 then series (j.val+1) else 0) = atom 0 i := by
    ext k
    cases k with
    | zero =>
      simp only [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        PowerSeries.constantCoeff_X,zero_mul,sub_zero]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [series,PowerSeries.coeff_mk]
      by_cases h : i=0
      · subst i; simp [atom]
      · have h' : i.val ≠ 0 := fun hv => h (Fin.ext hv)
        simp [atom, h, h']
    | succ k =>
      simp only [map_sub, PowerSeries.coeff_succ_X_mul, map_sum, series,PowerSeries.coeff_mk,apply_ite,_root_.map_zero]
      have eq := congrArg (Nat.cast : ℕ → ℂ) (weight_sum i k)
      push_cast at eq
      rw [eq,sub_self]; by_cases h : i=0 <;> simp [atom,h,PowerSeries.coeff_one]

  have solve_base {n : ℕ} :
      base n *ᵥ (fun i => series (i.val+1)) = atom 0 := by
    funext i
    simp only [mulVec, dotProduct,base,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [← weight_rec i, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _; split_ifs <;> simp

  have last_col {n : ℕ} : base n *ᵥ atom (Fin.last n) = (1-(PowerSeries.X : PowerSeries ℂ)) • atom (Fin.last n) := by
    funext i
    simp only [mulVec, dotProduct,atom,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      Pi.smul_apply,smul_eq_mul,base]
    by_cases h : i = Fin.last n
    · subst i; simp
    · have hd : ¬ (Fin.last n).val+1 ∣ i.val+1 := by
        intro hd
        have := Nat.le_of_dvd (Nat.succ_pos _) hd
        apply h; apply Fin.ext; simp at *; omega
      change ¬ n+1 ∣ i.val+1 at hd
      simp [h,hd]

  have base_det (n : ℕ) : (base n).det = (1-(PowerSeries.X : PowerSeries ℂ))^(n+1) := by
    have low : (base n).IsLowerTriangular := by
      intro i j h
      have hne : i ≠ j := ne_of_lt h
      have hd : ¬ j.val+1 ∣ i.val+1 := by intro hf; have := Nat.le_of_dvd (Nat.succ_pos _) hf; change i.val < j.val at h; omega
      simp [base,hne,hd]
    rw [det_of_isLowerTriangular _ low]; simp [base]

  let pencil (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) (PowerSeries ℂ) :=
    (base n).updateCol (Fin.last n) (fun i => atom (Fin.last n) i - (PowerSeries.X : PowerSeries ℂ) * atom 0 i)

  have poly_det (n : ℕ) : ((B (n+1)).charpolyRev : (PowerSeries ℂ)) = (pencil n).det := by
    change Polynomial.coeToPowerSeries.ringHom ((B (n+1)).charpolyRev) = _
    rw [Matrix.charpolyRev,RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_X,
      Matrix.one_apply,Polynomial.coe_C]
    by_cases hj : j=Fin.last n
    · subst j
      have hz : i = 0 ↔ i.val = 0 := ⟨fun h => h ▸ rfl,fun h => Fin.ext h⟩
      by_cases h : i=Fin.last n <;> by_cases he : i.val=0 <;> simp [pencil,B,atom,h,he,hz]
    · have hv : j.val ≠ n := fun h => hj (Fin.ext h)
      have entry : pencil n i j = base n i j := Matrix.updateCol_ne hj
      rw [entry]
      by_cases he : i=j <;> by_cases hd : j.val+1 ∣ i.val+1 <;> simp [base,B,hv,he,hd]

  change (1-(PowerSeries.X : PowerSeries ℂ)) * ((B (n+1)).charpolyRev : PowerSeries ℂ) = (1-(PowerSeries.X : PowerSeries ℂ)*(1-(PowerSeries.X : PowerSeries ℂ))*series (n+1))*(1-(PowerSeries.X : PowerSeries ℂ))^(n+1)
  let j := Fin.last n
  let v : Fin (n+1) → (PowerSeries ℂ) := atom j - ((PowerSeries.X : PowerSeries ℂ)*(1-(PowerSeries.X : PowerSeries ℂ))) • (fun i => series (i.val+1))
  have hv : base n *ᵥ v = (1-(PowerSeries.X : PowerSeries ℂ)) • (fun i => atom j i - (PowerSeries.X : PowerSeries ℂ) * atom 0 i) := by
    rw [show v = _ from rfl, mulVec_sub, mulVec_smul,solve_base,last_col]
    funext i; simp [Pi.smul_apply, smul_eq_mul]; ring
  have hdet := det_updateCol_sum (base n) j v
  have cols : (fun k => ∑ i, v i • base n k i) = base n *ᵥ v := by
    funext k; simp only [mulVec,dotProduct,smul_eq_mul]; apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _
  rw [cols,hv,det_updateCol_smul,base_det] at hdet
  rw [poly_det]; simpa [v,j,atom,smul_eq_mul,pencil,series] using hdet


private theorem root_one {n : ℕ} (hn : 3 ≤ n) : (1:ℂ) ∈ spectrum ℂ (B n) := by
  rw [mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,eval_charpoly]
  let j : Fin n := ⟨n-2,by omega⟩
  apply det_eq_zero_of_column_eq_zero j
  intro i
  have jlast : j.val+1 ≠ n := by dsimp [j]; omega
  have hd : (j.val+1 ∣ i.val+1) ↔ i=j := by
    constructor
    · intro hd
      have bound := Nat.le_of_dvd (Nat.succ_pos _) hd
      have h := i.isLt
      have hj : j.val = n-2 := rfl
      by_contra he
      have hne : i.val ≠ j.val := fun e => he (Fin.ext e)
      have hn' : i.val+1 = (j.val+1)+1 := by omega
      rw [hn',Nat.dvd_add_self_left] at hd
      have := Nat.le_of_dvd Nat.zero_lt_one hd; omega
    · rintro rfl; rfl
  by_cases h : i=j <;> simp [Matrix.scalar_apply, B, jlast, hd,h]

private theorem radius_one_le (n : ℕ) (hn : 0 < n) : (1:ℝ≥0∞) ≤ spectralRadius ℂ (B n) := by
  have member {z : ℂ} (hz : z ∈ spectrum ℂ (B n)) : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (B n) :=
    le_iSup_of_le z (le_iSup_of_le hz le_rfl)
  rcases Nat.lt_or_ge n 3 with h|h
  · interval_cases n
    · apply (show ((‖(1:ℂ)‖₊ : ℝ≥0∞)) = 1 by simp) ▸ member _
      rw [mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,eval_charpoly,Matrix.det_unique]
      simp [B,Matrix.scalar_apply]
    · let z : ℝ := (1+Real.sqrt 5)/2
      have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
      have hz : z*z-z-1=0 := by dsimp [z]; nlinarith
      have hge : 1 ≤ z := by dsimp [z]; nlinarith [Real.sqrt_nonneg 5]
      have hmem : (z:ℂ) ∈ spectrum ℂ (B 2) := by
        rw [mem_spectrum_iff_isRoot_charpoly,Polynomial.IsRoot,eval_charpoly,Matrix.det_fin_two]
        norm_num [B,Matrix.scalar_apply,Matrix.diagonal_apply,Fin.isValue]
        norm_cast; linarith
      apply le_trans _ (member hmem)
      change ((1:ℝ≥0):ℝ≥0∞) ≤ _
      rw [ENNReal.coe_le_coe]; change (1:ℝ) ≤ ‖(z:ℂ)‖
      simpa [abs_of_nonneg (by linarith : 0≤z)] using hge
  · simpa using member (root_one h)

theorem same_radius {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : (B m).charpoly * (X-1)^n = (B n).charpoly * (X-1)^m) :
    spectralRadius ℂ (B m) = spectralRadius ℂ (B n) := by
  have oneWay (a b : ℕ) (hb : 0<b) (e : (B a).charpoly * (X-1)^b = (B b).charpoly * (X-1)^a) : spectralRadius ℂ (B a) ≤ spectralRadius ℂ (B b) := by
    refine iSup_le (fun z => iSup_le (fun hz => ?_))
    by_cases h1 : z=1
    · subst z; simpa using radius_one_le b hb
    · have hne : z-1 ≠ 0 := sub_ne_zero.mpr h1
      have hh := congrArg (Polynomial.eval z) e
      have hroot := (mem_spectrum_iff_isRoot_charpoly.mp hz).eq_zero
      simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_one,hroot,zero_mul,zero_eq_mul] at hh
      have hzb := mem_spectrum_iff_isRoot_charpoly.mpr (hh.resolve_right (pow_ne_zero _ hne))
      exact le_iSup_of_le z (le_iSup_of_le hzb le_rfl)
  exact le_antisymm (oneWay m n hn h) (oneWay n m hm (Eq.symm h))


private theorem sig_power {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) : signature (p^a) = {a} := by
  simp [signature,Nat.primeFactors_pow _ ha,hp.primeFactors,Nat.factorization_pow,hp.factorization_self]

end

/-- A new prime contributes a single new exponent one. -/
private theorem fresh_signature {n p : ℕ} (hn : 0<n) (hp : p.Prime) (fresh : ¬p ∣ n) :
    signature (p*n) = 1 ::ₘ signature n := by
  have out : p ∉ n.primeFactors := fun h => fresh (Nat.dvd_of_mem_primeFactors h)
  have primes : (p*n).primeFactors = insert p n.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero hn.ne',hp.primeFactors,Finset.singleton_union]
  have head : (p*n).factorization p=1 := by
    rw [Nat.factorization_mul hp.ne_zero hn.ne',Finsupp.add_apply,hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd fresh,add_zero]
  have tail (q : ℕ) (hq : q∈n.primeFactors) : (p*n).factorization q=n.factorization q := by
    have ne : p ≠ q := fun he => out (he ▸ hq)
    rw [Nat.factorization_mul hp.ne_zero hn.ne',Finsupp.add_apply,hp.factorization,Finsupp.single_eq_of_ne ne.symm,zero_add]
  unfold signature; rw [primes,Finset.insert_val_of_notMem out,Multiset.map_cons,head]; congr 1
  exact Multiset.map_congr rfl tail

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a275345.main := by
  intro transfer identify powers known
  have forward {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (s : signature m=signature n) : b m = b n :=
    congrArg ENNReal.toReal (same_radius hm hn ((identify m n hm hn).1.mpr s))
  have stable {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (eq : b m=b n) {p : ℕ} (hp : p.Prime)
      (fm : ¬ p ∣ m) (fn : ¬ p ∣ n) : b (p*m) = b (p*n) := by
    have lift (s : signature m = signature n) : b (p*m) = b (p*n) :=
      forward (Nat.mul_pos hp.pos hm) (Nat.mul_pos hp.pos hn) (by rw [fresh_signature hm hp fm,fresh_signature hn hp fn,s])
    by_cases low : b m ≤ 10
    · exact lift (known.2.1 m n hm hn low eq)
    have high : 10 < b m := lt_of_not_ge low
    by_cases hpow : IsPrimePow m ∧ IsPrimePow n
    · obtain ⟨q,a,hq,ha,rfl⟩ := (isPrimePow_nat_iff _).1 hpow.1
      obtain ⟨u,d,hu,hd,rfl⟩ := (isPrimePow_nat_iff _).1 hpow.2
      apply lift; rw [sig_power hq ha.ne',sig_power hu hd.ne',(powers _ _ _ _ hq hu ha.ne' hd.ne').mp eq]
    · by_cases mn : ∃ k : ℕ, (ζ^(k+1)) m < (ζ^(k+1)) n
      · by_cases nm : ∃ k : ℕ, (ζ^(k+1)) n < (ζ^(k+1)) m
        · exact transfer m n hm hn high hpow mn nm eq p hp fm fn
        · exact False.elim ((known.1 m n hm hn hpow (fun k => le_of_not_gt (fun hk => nm ⟨k,hk⟩)) mn).ne eq)
      · by_cases nm : ∃ k : ℕ, (ζ^(k+1)) n < (ζ^(k+1)) m
        · exact False.elim ((known.1 n m hn hm (fun h => hpow h.symm) (fun k => le_of_not_gt (fun hk => mn ⟨k,hk⟩)) nm).ne eq.symm)
        · exact lift ((identify m n hm hn).2.mp (fun k => le_antisymm
            (le_of_not_gt (fun hk => nm ⟨k,hk⟩)) (le_of_not_gt (fun hk => mn ⟨k,hk⟩))))
  intro m n hm hn
  refine ⟨?_,forward hm hn⟩; intro equal
  have extend (k : ℕ) : ∃ u v : ℕ, 0<u ∧ 0<v ∧
      signature u=signature m+Multiset.replicate k 1 ∧ signature v=signature n+Multiset.replicate k 1 ∧ b u=b v := by
    induction k with
    | zero => exact ⟨m,n,hm,hn,by simp,by simp,equal⟩
    | succ k ih =>
      obtain ⟨u,v,hu,hv,su,sv,e⟩ := ih
      obtain ⟨p,hbig,hp⟩ := Nat.exists_infinite_primes (u+v+1)
      have fu : ¬p ∣ u := fun h => (by have := Nat.le_of_dvd hu h; omega)
      have fv : ¬p ∣ v := fun h => (by have := Nat.le_of_dvd hv h; omega)
      exact ⟨p*u,p*v,Nat.mul_pos hp.pos hu,Nat.mul_pos hp.pos hv,
        by rw [fresh_signature hu hp fu,su,Multiset.replicate_succ,Multiset.add_cons],
        by rw [fresh_signature hv hp fv,sv,Multiset.replicate_succ,Multiset.add_cons],stable hu hv e hp fu fv⟩
  choose u v hu hv su sv eq using extend
  exact known.2.2 m n u v hm hn hu hv su sv eq

end OMA.R_oeis_a275345_R3
