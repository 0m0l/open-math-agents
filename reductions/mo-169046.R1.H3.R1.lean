import OMAReductions.R_mo_169046_R1
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Reverse

-- Reduction mo-169046.R1.H3.R1 of step mo-169046.R1.H3
-- Credit: @ordinarybob

namespace OMA.R_mo_169046_R1_H3_R1

open OMA.S_mo_169046 Matrix Polynomial Filter Set
open scoped BigOperators Classical Topology

/-- A polynomial with nonnegative endpoints on the positive half-line can only
take a negative value at or above a negative interior minimum. -/
theorem critical_nonneg (P : ℝ[X]) (h0 : 0 ≤ P.eval 0) (ht : 0 ≤ P.leadingCoeff)
    (hc : ∀ z : ℝ, 0 < z → P.derivative.eval z = 0 → 0 ≤ P.eval z) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ P.eval x := by
  intro x hx
  by_cases hdeg : 0 < P.degree
  · by_contra! hneg
    have htend := P.tendsto_atTop_of_leadingCoeff_nonneg hdeg ht
    obtain ⟨b, hb, hfar⟩ := ((eventually_ge_atTop (x+1)).and ((tendsto_atTop.mp htend) 0)).exists
    have xin : x ∈ Icc 0 b := ⟨hx, by linarith⟩
    obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, xin⟩ P.continuous.continuousOn
    have below : P.eval z < 0 := lt_of_le_of_lt (hmin xin) hneg
    have left : 0 < z := lt_of_le_of_ne hz.1 (by rintro rfl; linarith)
    have right : z < b := lt_of_le_of_ne hz.2 (by rintro rfl; linarith)
    have crit := (hmin.isLocalMin (Icc_mem_nhds left right)).hasDerivAt_eq_zero (P.hasDerivAt z)
    exact (not_lt_of_ge (hc z left crit)) below
  · have hconst := eq_C_of_degree_le_zero (le_of_not_gt hdeg)
    have same : P.eval x = P.eval 0 := by
      conv_lhs => rw [hconst, eval_C]
      conv_rhs => rw [hconst, eval_C]
    rwa [same]

/-- Cramer's rule commutes with any specialization of the entries. -/
private theorem map_cramer_entry {A B I : Type*} [CommRing A] [CommRing B] [Fintype I]
    [DecidableEq I] (φ : A →+* B) (K : Matrix I I A) (v : I → A) (i : I) :
    φ (K.cramer v i) = (K.map φ).cramer (fun j => φ (v j)) i := by
  rw [Matrix.cramer_apply, Matrix.cramer_apply, φ.map_det]
  exact congrArg Matrix.det (Matrix.map_updateCol _)

private theorem determinant_degree {I : Type*} [Fintype I] [DecidableEq I]
    {d : ℕ} (K : Matrix I I ℚ[X]) (hK : ∀ i j, (K i j).natDegree ≤ d) :
    K.det.natDegree ≤ Fintype.card I * d := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hprod := natDegree_prod_le Finset.univ (fun i : I => K (σ i) i)
  have hsum := Finset.sum_le_card_nsmul Finset.univ (fun i : I => (K (σ i) i).natDegree)
      d (fun i _ => hK (σ i) i)
  have bound : (∏ i, K (σ i) i).natDegree ≤ Fintype.card I * d := by simpa using hprod.trans hsum
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rwa [h, one_smul]
  · rwa [h, Units.neg_smul, one_smul, natDegree_neg]

private theorem cramer_degree {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
    (K : Matrix I I ℚ[X]) (v : I → ℚ[X]) (i : I)
    (hK : ∀ z j, (K z j).natDegree ≤ d) (hv : ∀ z, (v z).natDegree ≤ d) :
    (K.cramer v i).natDegree ≤ Fintype.card I * d := by
  rw [Matrix.cramer_apply]
  apply determinant_degree
  intro x y
  rw [Matrix.updateCol_apply]
  split <;> first | exact hv _ | exact hK _ _

private theorem length_le_degree {d : ℕ} (ρ : Nat.Partition d) : ρ.parts.card ≤ d := by
  have positive_sum (m : Multiset ℕ) (pos : ∀ i ∈ m, 0 < i) : m.card ≤ m.sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons i t ih =>
      have hhead := pos i (by simp)
      have htail := ih (fun j hj => pos j (by simp [hj]))
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  simpa only [ρ.parts_sum] using positive_sum ρ.parts (fun _ hi => ρ.parts_pos hi)

/-- An explicit upper bound on the polynomial degree, giving the number of exact
interpolation samples needed for each fixed triple of partitions. -/
theorem numerator_degree {e f : ℕ} (μ : Nat.Partition e) (ν : Nat.Partition f)
    (lam : Nat.Partition (e+f)) :
  let m (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=
    (Matrix.of fun ρ κ => (MvPolynomial.psumPart (Fin d) ℚ ρ).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin d =>
        ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0))⁻¹
  let w {d : ℕ} (ρ : Nat.Partition d) : ℚ[X] :=
    X ^ ρ.parts.card * C (centralizerFactor ρ : ℚ)
  let g {d : ℕ} (i j : Nat.Partition d) :=
    ∑ ρ, C (m d i ρ * m d j ρ) * w ρ
  let M {d : ℕ} (l : Nat.Partition d) :
      Matrix {i // StrictlyDominated i l} {i // StrictlyDominated i l} ℚ[X] :=
    fun i j => g i.val j.val
  let u {d : ℕ} (l ρ : Nat.Partition d) :=
    (M l).det * C (m d l ρ) - ∑ i : {i // StrictlyDominated i l},
      (M l).cramer (fun j => g j.val l) i * C (m d i.val ρ)
  let join {i j : ℕ} (ρ : Nat.Partition i) (σ : Nat.Partition j) : Nat.Partition (i+j) :=
    ⟨ρ.parts + σ.parts, fun h => (Multiset.mem_add.mp h).elim ρ.parts_pos σ.parts_pos,
      by simp [Nat.Partition.parts_sum]⟩
  let P : ℚ[X] := ∑ ρ, ∑ σ, u μ ρ * u ν σ * u lam (join ρ σ) * w (join ρ σ)
  P.natDegree ≤ Fintype.card {i // StrictlyDominated i μ} * e +
    Fintype.card {i // StrictlyDominated i ν} * f +
    Fintype.card {i // StrictlyDominated i lam} * (e+f) + (e+f) := by
  dsimp only []
  have weights {d : ℕ} (ρ : Nat.Partition d) :
      (X ^ ρ.parts.card * C (centralizerFactor ρ : ℚ) : ℚ[X]).natDegree ≤ d := by
    apply natDegree_mul_le.trans
    simpa using length_le_degree ρ
  have grams {d : ℕ} (m : Matrix (Nat.Partition d) (Nat.Partition d) ℚ)
      (i j : Nat.Partition d) :
      (∑ ρ, C (m i ρ * m j ρ) * (X ^ ρ.parts.card * C (centralizerFactor ρ : ℚ))).natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro ρ _
    apply natDegree_mul_le.trans
    simpa only [natDegree_C, Nat.zero_add] using weights ρ
  have rows {d : ℕ} (m : Matrix (Nat.Partition d) (Nat.Partition d) ℚ)
      (l ρ : Nat.Partition d) :
      let g (i j : Nat.Partition d) :=
        ∑ r, C (m i r * m j r) * (X ^ r.parts.card * C (centralizerFactor r : ℚ))
      let K : Matrix {i // StrictlyDominated i l} {i // StrictlyDominated i l} ℚ[X] :=
        fun i j => g i.val j.val
      ((K.det * C (m l ρ)) - ∑ i : {i // StrictlyDominated i l},
        K.cramer (fun j => g j.val l) i * C (m i.val ρ)).natDegree ≤
        Fintype.card {i // StrictlyDominated i l} * d := by
    intro g K
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      simpa only [natDegree_C, Nat.add_zero] using determinant_degree K (fun a b => grams m a.val b.val)
    · apply natDegree_sum_le_of_forall_le
      intro a _
      apply natDegree_mul_le.trans
      simpa only [natDegree_C, Nat.add_zero] using cramer_degree K (fun j => g j.val l) a (fun i j => grams m i.val j.val)
        (fun i => grams m i.val l)
  apply natDegree_sum_le_of_forall_le
  intro ρ _
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply natDegree_mul_le.trans
  apply Nat.add_le_add _ (weights _)
  apply natDegree_mul_le.trans
  apply Nat.add_le_add _ (rows _ _ _)
  exact natDegree_mul_le.trans (Nat.add_le_add (rows _ _ _) (rows _ _ _))

/-- Restricting a power-sum product to a single variable gives that variable
to the full degree, with coefficient one. -/
theorem single_power_coefficient {d : ℕ} (hd : 0<d) (ρ : Nat.Partition d) :
    (MvPolynomial.psumPart (Fin d) ℚ ρ).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin d =>
        (((Nat.Partition.indiscrete d).parts.sort (· ≥ ·))[i.val]?).getD 0) = 1 := by
  classical
  let first : Fin d := ⟨0,hd⟩
  let f : Unit → Fin d := fun _ => first
  have inj : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  let φ := MvPolynomial.killCompl (R := ℚ) inj
  have x_at : φ (MvPolynomial.X first) = MvPolynomial.X () := by
    have e := MvPolynomial.killCompl_rename_app (R := ℚ) inj (MvPolynomial.X ())
    simpa only [φ,MvPolynomial.rename_X] using e
  have x_off (i : Fin d) (hi : i≠first) : φ (MvPolynomial.X i)=0 := by
    simp [φ,MvPolynomial.killCompl,f,hi]
  have power (n : ℕ) (hn : 0<n) :
      φ (MvPolynomial.psum (Fin d) ℚ n) = MvPolynomial.X () ^ n := by
    simp only [MvPolynomial.psum,map_sum,map_pow]
    rw [Finset.sum_eq_single first]
    · rw [x_at]
    · intro i _ diff; simp [x_off i diff,hn.ne']
    · simp
  have prod (s : Multiset ℕ) (pos : ∀ n ∈ s, 0<n) :
      φ ((s.map (MvPolynomial.psum (Fin d) ℚ)).prod) =
        (MvPolynomial.X () : MvPolynomial Unit ℚ)^s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons n s ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,map_mul,Multiset.sum_cons,pow_add]
      rw [power n (pos n (by simp)),ih (fun x hx => pos x (Multiset.mem_cons_of_mem hx))]
  have reduced : φ (MvPolynomial.psumPart (Fin d) ℚ ρ) = MvPolynomial.X () ^ d := by
    simpa only [MvPolynomial.psumPart,Nat.Partition.parts_sum] using prod ρ.parts (fun _ h => ρ.parts_pos h)
  have idx : (Finsupp.equivFunOnFinite.symm fun i : Fin d =>
        (((Nat.Partition.indiscrete d).parts.sort (· ≥ ·))[i.val]?).getD 0) =
      (Finsupp.single () d).mapDomain f := by
    rw [Nat.Partition.indiscrete_parts hd.ne',Multiset.sort_singleton,Finsupp.mapDomain_single]
    ext i
    change ([d][i.val]?).getD 0 = Finsupp.single first d i
    by_cases e : i=first
    · subst i; simp [first]
    · have ni : i.val≠0 := fun h => e (Fin.ext h)
      cases eq : i.val with
      | zero => exact (ni eq).elim
      | succ n => simp [Finsupp.single_eq_of_ne e]
  rw [idx,← MvPolynomial.coeff_killCompl inj]
  change (φ (MvPolynomial.psumPart (Fin d) ℚ ρ)).coeff _ = 1
  rw [reduced,MvPolynomial.coeff_X_pow,if_pos rfl]

theorem partition_below_single {d : ℕ} (hd : 0<d) {ρ : Nat.Partition d}
    (h : ρ ≠ Nat.Partition.indiscrete d) : StrictlyDominated ρ (Nat.Partition.indiscrete d) := by
  refine ⟨h,fun k => ?_⟩
  rw [Nat.Partition.indiscrete_parts hd.ne',Multiset.sort_singleton]
  cases k with
  | zero => simp
  | succ k =>
    let l := ρ.parts.sort (· ≥ ·)
    have total : l.sum = d := by rw [← Multiset.sum_coe,Multiset.sort_eq,ρ.parts_sum]
    have split : (l.take (k+1) ++ l.drop (k+1)).sum = _ := List.sum_append
    rw [List.take_append_drop,total] at split
    change (l.take (k+1)).sum ≤ ([d].take (k+1)).sum
    simpa using (by omega : (l.take (k+1)).sum ≤ d)

/-- No partition strictly dominates the single-part partition. -/
theorem single_not_below {d : ℕ} (hd : 0<d) (ρ : Nat.Partition d) :
    ¬StrictlyDominated (Nat.Partition.indiscrete d) ρ := by
  rintro ⟨ne,dominates⟩
  let l := ρ.parts.sort (· ≥ ·)
  have total : l.sum=d := by rw [← Multiset.sum_coe,Multiset.sort_eq,ρ.parts_sum]
  have pos : ∀ x ∈ l, 0<x := by
    intro x hx
    exact ρ.parts_pos ((Multiset.mem_sort _).mp hx)
  have top := dominates 1
  rw [Nat.Partition.indiscrete_parts hd.ne',Multiset.sort_singleton] at top
  change d+0 ≤ (l.take 1).sum at top
  have sole : l=[d] := by
    cases hl : l with
    | nil => rw [hl] at total; simp at total; omega
    | cons x xs =>
      rw [hl] at total top pos
      simp at total top
      cases xs with
      | nil => simp_all
      | cons y ys =>
        have py := pos y (by simp)
        simp only [List.sum_cons] at total
        omega
  apply ne
  apply Nat.Partition.ext
  rw [Nat.Partition.indiscrete_parts hd.ne']
  have sorted := congrArg (fun t : List ℕ => (t : Multiset ℕ)) sole
  simpa [l] using sorted.symm


private theorem rational_gram_nonneg {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (B : Matrix J I ℚ) (w : I → ℚ) (hw : ∀ r, 0 ≤ w r) :
    0 ≤ Matrix.det (fun i j : J => ∑ r, B i r * B j r * w r) := by
  classical
  let K : Matrix J J ℚ := fun i j => ∑ r, B i r * B j r * w r
  let T : Matrix J I ℝ := fun j r => (Rat.castHom ℝ) (B j r)
  let wr (r : I) := (Rat.castHom ℝ) (w r)
  have hw' (r : I) : 0 ≤ wr r := by change (0 : ℝ) ≤ (w r : ℝ); exact_mod_cast hw r
  have hmat : (Rat.castHom ℝ).mapMatrix K = T * Matrix.diagonal wr * T.conjTranspose := by
    ext i j
    rw [Matrix.mul_apply]
    change (Rat.castHom ℝ) (∑ r, B i r * B j r * w r) = _
    simp only [map_sum,map_mul,Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    exact Finset.sum_congr rfl fun r _ => mul_right_comm _ _ _
  have h := ((Matrix.PosSemidef.diagonal hw').mul_mul_conjTranspose_same T).det_nonneg
  rw [← hmat, ← (Rat.castHom ℝ).map_det] at h
  change (0 : ℝ) ≤ (K.det : ℝ) at h
  exact_mod_cast h

private theorem residual_orthogonal {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (m : Matrix I I ℚ) (l : I) (ι : J → I) (w : I → ℚ) :
    let g i j := ∑ r, m i r * m j r * w r
    let K : Matrix J J ℚ := fun i j => g (ι i) (ι j)
    let t := K.cramer (fun j => g (ι j) l)
    let u r := K.det * m l r - ∑ j, t j * m (ι j) r
    ∀ i, ∑ r, m (ι i) r * (u r * w r) = 0 := by
  classical
  intro g K t u i
  have each (r : I) : m (ι i) r * (u r * w r) =
      K.det * (m (ι i) r * m l r * w r) -
      ∑ j, t j * (m (ι i) r * m (ι j) r * w r) := by
    simp only [u,sub_mul,mul_sub,Finset.sum_mul,Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [each]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  apply sub_eq_zero.mpr
  have hc := congrFun (K.mulVec_cramer (fun j => g (ι j) l)) i
  change (∑ j, K i j * t j) = K.det * g (ι i) l at hc
  simpa [K,g,mul_comm] using hc.symm


/-- For any sampled basis whose last column is one, the weighted last residual
is constant. Evaluation at one variable kills every earlier residual. -/
private theorem final_column {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ)
    (z : I) (R : I → I → Prop) [DecidableRel R] (w : I → ℚ)
    (hw : ∀ r, 0 < w r) (hA : ∀ r, A r z = 1)
    (lower : ∀ i, i ≠ z → R i z) (greatest : ∀ i, ¬ R z i) :
    let m := A⁻¹
    let g (i j : I) := ∑ r, m i r * m j r * w r
    let K (l : I) : Matrix {i // R i l} {i // R i l} ℚ := fun i j => g i.val j.val
    let u (l r : I) := (K l).det * m l r -
      ∑ i : {i // R i l}, (K l).cramer (fun j => g j.val l) i * m i.val r
    (∀ l, 0 ≤ ∑ r, u l r) ∧ (∀ l, l ≠ z → ∑ r, u l r = 0) ∧
      ∃ c : ℚ, 0 ≤ c ∧ ∀ r, u z r * w r = c := by
  classical
  intro m g K u
  by_cases inv : IsUnit A.det
  · have mass (i : I) : ∑ r, m i r = if i = z then 1 else 0 := by
      have eq := congrArg (fun N : Matrix I I ℚ => N i z) (A.nonsing_inv_mul inv)
      simpa only [Matrix.mul_apply,hA,mul_one,Matrix.one_apply] using eq
    have total (l : I) : ∑ r, u l r = if l = z then (K l).det else 0 := by
      simp only [u,Finset.sum_sub_distrib,←Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [←Finset.mul_sum,mass]
      have off (i : {i // R i l}) : i.val ≠ z := fun h => greatest l (h ▸ i.property)
      simp [off]
    have nonneg (l : I) : 0 ≤ ∑ r, u l r := by
      rw [total]
      split
      · exact rational_gram_nonneg (fun (i : {i // R i l}) r => m i.val r) w (fun r => (hw r).le)
      · exact le_rfl
    refine ⟨nonneg,fun l hl => by rw [total,if_neg hl], ?_⟩
    let y (r : I) := u z r * w r
    let c := (m *ᵥ y) z
    have only_top : m *ᵥ y = Pi.single z c := by
      funext i
      by_cases eq : i = z
      · subst i; simp [c]
      · rw [Pi.single_eq_of_ne eq]
        exact residual_orthogonal m z (fun j : {k // R k z} => j.val) w ⟨i,lower i eq⟩
    have constancy (r : I) : y r = c := by
      have id : A *ᵥ (m *ᵥ y) = y := by
        rw [Matrix.mulVec_mulVec,A.mul_nonsing_inv inv,Matrix.one_mulVec]
      rw [only_top,Matrix.mulVec_single] at id
      have entry := congrFun id r
      change A r z * c = y r at entry
      simpa [hA] using entry.symm
    refine ⟨c,?_,constancy⟩
    by_contra! hc
    have hn (r : I) : u z r < 0 := by
      by_contra! hr
      exact (not_lt_of_ge (mul_nonneg hr (hw r).le)) ((constancy r).trans_lt hc)
    have hsum : (∑ r, u z r) < 0 :=
      Finset.sum_neg' (fun r _ => (hn r).le) ⟨z,Finset.mem_univ _,hn z⟩
    exact (nonneg z).not_gt hsum
  · have hm : m = 0 := A.nonsing_inv_apply_not_isUnit inv
    have zero_row (l r : I) : u l r = 0 := by simp [u,hm]
    refine ⟨fun l => by simp [zero_row],fun l _ => by simp [zero_row],0,le_rfl,fun r => by simp [zero_row]⟩


private theorem jack_weight_positive {d : ℕ} (ρ : Nat.Partition d) {q : ℚ} (hq : 0 < q) :
    0 < q ^ ρ.parts.card * (centralizerFactor ρ : ℚ) := by
  apply mul_pos (pow_pos hq _)
  change 0 < ((∏ i ∈ ρ.parts.toFinset,
    i ^ ρ.parts.count i * (ρ.parts.count i).factorial : ℕ) : ℚ)
  exact_mod_cast Finset.prod_pos fun i hi =>
    mul_pos (pow_pos (ρ.parts_pos (Multiset.mem_toFinset.mp hi)) _) (Nat.factorial_pos _)

private theorem hook_sorted {d : ℕ} (hd : 2 ≤ d) {l : Nat.Partition d}
    (hl : l.parts = (d-1) ::ₘ {1}) : l.parts.sort (· ≥ ·) = [d-1,1] := by
  rw [hl,Multiset.sort_cons,Multiset.sort_singleton]
  intro b hb
  have : b = 1 := by simpa using hb
  omega

private theorem below_second {d : ℕ} (hd : 2 ≤ d) (l : Nat.Partition d)
    (hl : l.parts = (d-1) ::ₘ {1}) (i : Nat.Partition d)
    (hi : i ≠ l) (hz : i ≠ Nat.Partition.indiscrete d) : StrictlyDominated i l := by
  refine ⟨hi,fun k => ?_⟩
  rw [hook_sorted hd hl]
  let t := i.parts.sort (· ≥ ·)
  have total : t.sum = d := by rw [←Multiset.sum_coe,Multiset.sort_eq,i.parts_sum]
  have pos : ∀ x ∈ t, 0<x := fun _ hx => i.parts_pos ((Multiset.mem_sort _).mp hx)
  change (t.take k).sum ≤ ([d-1,1].take k).sum
  match k with
  | 0 => simp
  | 1 =>
    cases ht : t with
    | nil => simp
    | cons x xs =>
      have tail : xs ≠ [] := by
        intro eq
        rw [eq] at ht
        rw [ht] at total
        simp at total
        have parts := congrArg (fun a : List ℕ => (a : Multiset ℕ)) ht
        apply hz
        apply Nat.Partition.ext
        simpa [t,Nat.Partition.indiscrete_parts (by omega : d≠0),total] using parts
      cases xs with
      | nil => exact (tail rfl).elim
      | cons y ys =>
        have yp := pos y (by rw [ht]; simp)
        rw [ht] at total
        simp only [List.sum_cons] at total
        simp
        omega
  | k+2 =>
    have b : (t.take (k+2) ++ t.drop (k+2)).sum = _ := List.sum_append
    rw [List.take_append_drop,total] at b
    simp
    omega

/-- A homogeneous bivariate polynomial retains every coefficient after
substitution of the first variable by one, with the second exponent as index. -/
private theorem bivariate_slice (B : MvPolynomial (Fin 2) ℚ) {d : ℕ}
    (h : B.IsHomogeneous d) (r : ℕ) (hr : r ≤ d) :
    let exp := Finsupp.equivFunOnFinite.symm ![d-r,r]
    (MvPolynomial.eval₂ Polynomial.C ![1,Polynomial.X] B).coeff r = B.coeff exp := by
  classical
  intro exp
  have deg (s : Fin 2 →₀ ℕ) (hs : s∈B.support) : s 0+s 1=d := by
    have mass := h.degree_eq_sum_deg_support hs
    have extend : ∑ i ∈ s.support, s i = ∑ i, s i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hx => Finsupp.notMem_support_iff.mp hx)
    rw [extend,Fin.sum_univ_two] at mass
    exact mass.symm
  have pair (s : Fin 2 →₀ ℕ) (hs : s∈B.support) : s 1=r ↔ s=exp := by
    constructor
    · intro he
      have hd := deg s hs
      ext i
      fin_cases i
      · change s 0=d-r
        omega
      · exact he
    · rintro rfl; rfl
  rw [MvPolynomial.eval₂_eq',Polynomial.finsetSum_coeff]
  have entry (s : Fin 2 →₀ ℕ) (hs : s∈B.support) :
      (C (B.coeff s) * ∏ i : Fin 2, (![1,Polynomial.X] i : ℚ[X]) ^ s i).coeff r =
        if s=exp then B.coeff s else 0 := by
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      one_pow,one_mul,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
    by_cases eq : s 1=r
    · simp only [if_pos eq.symm,if_pos ((pair s hs).mp eq),mul_one]
    · have neq : s≠exp := (pair s hs).not.mp eq
      simp only [if_neg (Ne.symm eq),if_neg neq,mul_zero]
  rw [Finset.sum_congr rfl entry]
  by_cases yes : exp∈B.support
  · simp [yes]
  · simp [yes,MvPolynomial.notMem_support_iff.mp yes]


/-- In two variables, the complete set of two-row samples is encoded by
the subset-sum polynomial of the parts. -/
private theorem two_variable_power_samples {d : ℕ} (hd : 2 ≤ d) (ρ : Nat.Partition d)
    (r : ℕ) (hr : r≤d) :
    let exp := Finsupp.equivFunOnFinite.symm ![d-r,r]
    let F : ℚ[X] := (ρ.parts.map (fun n => 1+X^n : ℕ → ℚ[X])).prod
    (MvPolynomial.psumPart (Fin d) ℚ ρ).coeff (exp.mapDomain (Fin.castLE hd)) = F.coeff r := by
  classical
  intro exp F
  let f := Fin.castLE hd
  have inj := Fin.castLE_injective hd
  let L := MvPolynomial.killCompl (R := ℚ) inj
  have hit (i : Fin 2) : L (MvPolynomial.X (f i)) = MvPolynomial.X i := by
    simpa only [L,f,MvPolynomial.rename_X] using
      (MvPolynomial.killCompl_rename_app (R := ℚ) inj (MvPolynomial.X i))
  have restrict (n : ℕ) (hn : 0<n) :
      L (MvPolynomial.psum (Fin d) ℚ n) = MvPolynomial.psum (Fin 2) ℚ n := by
    simp only [MvPolynomial.psum,map_sum,map_pow]
    symm
    apply Fintype.sum_of_injective f inj
    · intro i hi
      have hmiss : L (MvPolynomial.X i) = 0 := by
        simp only [L,MvPolynomial.killCompl,MvPolynomial.aeval_X]
        exact dif_neg hi
      simp [hmiss,hn.ne']
    · intro i; rw [hit]
  have whole : L (MvPolynomial.psumPart (Fin d) ℚ ρ) = MvPolynomial.psumPart (Fin 2) ℚ ρ := by
    simp only [MvPolynomial.psumPart,map_multiset_prod,Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun n hn => restrict n (ρ.parts_pos hn))
  have hom (s : Multiset ℕ) :
      ((s.map (MvPolynomial.psum (Fin 2) ℚ)).prod).IsHomogeneous s.sum := by
    induction s using Multiset.induction_on with
    | empty => simpa using (MvPolynomial.isHomogeneous_one (Fin 2) ℚ)
    | cons n s ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
      apply MvPolynomial.IsHomogeneous.mul _ ih
      exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_X_pow (R := ℚ) i n
  have hB : (MvPolynomial.psumPart (Fin 2) ℚ ρ).IsHomogeneous d := by
    simpa only [MvPolynomial.psumPart,ρ.parts_sum] using hom ρ.parts
  let eval := MvPolynomial.eval₂Hom Polynomial.C (![1,Polynomial.X] : Fin 2 → ℚ[X])
  have image (n : ℕ) : eval (MvPolynomial.psum (Fin 2) ℚ n) = 1+X^n := by
    simp [eval,MvPolynomial.psum,Fin.sum_univ_two]
  have all : eval (MvPolynomial.psumPart (Fin 2) ℚ ρ) = F := by
    simp only [MvPolynomial.psumPart,map_multiset_prod,Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun n _ => image n)
  rw [←MvPolynomial.coeff_killCompl inj]
  change (L (MvPolynomial.psumPart (Fin d) ℚ ρ)).coeff exp = F.coeff r
  rw [whole,←all]
  exact (bivariate_slice _ hB r hr).symm


private theorem two_row_sample {d r : ℕ} (hd : 2 ≤ d) (h : r ≤ d-r) (l ρ : Nat.Partition d)
    (shape : l.parts = (d-r) ::ₘ {r}) :
    (MvPolynomial.psumPart (Fin d) ℚ ρ).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin d =>
        ((l.parts.sort (· ≥ ·))[i.val]?).getD 0) =
      ((ρ.parts.map (fun n => 1+Polynomial.X^n : ℕ → ℚ[X])).prod).coeff r := by
  classical
  let exp := Finsupp.equivFunOnFinite.symm ![d-r,r]
  have pair : exp = Finsupp.single (0 : Fin 2) (d-r) + Finsupp.single 1 r := by
    ext i; fin_cases i <;> simp [exp]
  have sorted : l.parts.sort (·≥·) = [d-r,r] := by
    rw [shape,Multiset.sort_cons,Multiset.sort_singleton]
    intro x hx
    have : x=r := by simpa using hx
    omega
  have same : (Finsupp.equivFunOnFinite.symm fun i : Fin d =>
      ((l.parts.sort (· ≥ ·))[i.val]?).getD 0) = exp.mapDomain (Fin.castLE hd) := by
    rw [sorted,pair,Finsupp.mapDomain_add,Finsupp.mapDomain_single,Finsupp.mapDomain_single]
    let a := Fin.castLE hd (0 : Fin 2)
    let b := Fin.castLE hd (1 : Fin 2)
    have ab : a≠b := by simp [a,b,Fin.ext_iff]
    ext i
    change ([d-r,r][i.val]?).getD 0 = Finsupp.single a (d-r) i + Finsupp.single b r i
    by_cases i0 : i=a
    · subst i; simp [a,Finsupp.single_eq_of_ne ab]
    by_cases i1 : i=b
    · subst i; simp [b,Finsupp.single_eq_of_ne ab.symm]
    have n0 : i.val≠0 := fun h => i0 (Fin.ext h)
    have n1 : i.val≠1 := fun h => i1 (Fin.ext h)
    cases hi : i.val with
    | zero => exact (n0 hi).elim
    | succ k =>
      cases k with
      | zero => exact (n1 hi).elim
      | succ k => simp [Finsupp.single_eq_of_ne i0,Finsupp.single_eq_of_ne i1]
  rw [same]
  exact two_variable_power_samples hd ρ r (by omega)

private theorem subset_polynomial_coeffs (s : Multiset ℕ) (pos : ∀ j∈s, 0<j) :
    let F := (s.map (fun n => 1+Polynomial.X^n : ℕ → ℚ[X])).prod
    F.coeff 0 = 1 ∧ F.coeff 1 = (s.count 1 : ℚ) := by
  intro F
  induction s using Multiset.induction_on with
  | empty => simp [F,Polynomial.coeff_one]
  | @cons n s ih =>
    have hn := pos n (by simp)
    obtain ⟨c0,c1⟩ := ih (fun j hj => pos j (Multiset.mem_cons_of_mem hj))
    let P := (s.map (fun k => 1+Polynomial.X^k : ℕ → ℚ[X])).prod
    dsimp only [F]
    rw [Multiset.map_cons,Multiset.prod_cons]
    change ((1+X^n)*P).coeff 0=1 ∧ ((1+X^n)*P).coeff 1=((n ::ₘ s).count 1 : ℚ)
    simp only [add_mul,one_mul,Polynomial.coeff_add,Polynomial.coeff_X_pow_mul']
    by_cases eq : n=1
    · subst n; simp [c0,c1,P,Multiset.count_cons_self]
    · have h0 : ¬n≤0 := by omega
      have h1 : ¬n≤1 := by omega
      simp only [if_neg h0,if_neg h1,add_zero,Multiset.count_cons_of_ne (Ne.symm eq)]
      exact ⟨c0,c1⟩


/-- The coefficient in the second-largest shape counts the parts of size one. -/
private theorem second_power_coefficient {d : ℕ} (hd : 2 ≤ d) (l : Nat.Partition d)
    (hl : l.parts = (d-1) ::ₘ {1}) (ρ : Nat.Partition d) :
    (MvPolynomial.psumPart (Fin d) ℚ ρ).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin d =>
        ((l.parts.sort (· ≥ ·))[i.val]?).getD 0) = (ρ.parts.count 1 : ℚ) := by
  rw [two_row_sample hd (by omega) l ρ hl]
  exact (subset_polynomial_coeffs ρ.parts (fun _ h => ρ.parts_pos h)).2

/-- When all but two sampled shapes are below the target, its weighted
residual is a linear combination of those two sampling columns. -/
private theorem two_columns {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ)
    (z l : I) (neq : l ≠ z) (R : I → I → Prop) [DecidableRel R] (w : I → ℚ)
    (lower : ∀ i, i ≠ l → i ≠ z → R i l) :
    let m := A⁻¹
    let g (i j : I) := ∑ r, m i r * m j r * w r
    let K : Matrix {i // R i l} {i // R i l} ℚ := fun i j => g i.val j.val
    let u (r : I) := K.det * m l r -
      ∑ i : {i // R i l}, K.cramer (fun j => g j.val l) i * m i.val r
    ∃ a b : ℚ, ∀ r, u r * w r = A r z * a + A r l * b := by
  classical
  intro m g K u
  by_cases inv : IsUnit A.det
  · let y (r : I) := u r * w r
    let v := m *ᵥ y
    have support : v = Pi.single z (v z) + Pi.single l (v l) := by
      funext i
      by_cases hiz : i=z
      · subst i; simp [Pi.single_eq_of_ne neq.symm]
      by_cases hil : i=l
      · subst i; simp [Pi.single_eq_of_ne neq]
      rw [Pi.add_apply,Pi.single_eq_of_ne hiz,Pi.single_eq_of_ne hil,add_zero]
      exact residual_orthogonal m l (fun j : {k // R k l} => j.val) w ⟨i,lower i hil hiz⟩
    have id : A *ᵥ v = y := by
      change A *ᵥ (m *ᵥ y) = y
      rw [Matrix.mulVec_mulVec,A.mul_nonsing_inv inv,Matrix.one_mulVec]
    conv_lhs at id => rw [support,Matrix.mulVec_add,Matrix.mulVec_single,Matrix.mulVec_single]
    exact ⟨v z,v l,fun r => (congrFun id r).symm⟩
  · have hm : m = 0 := A.nonsing_inv_apply_not_isUnit inv
    exact ⟨0,0,fun r => by simp [u,hm]⟩

private theorem second_not_below {d : ℕ} (hd : 2 ≤ d) (l : Nat.Partition d)
    (hl : l.parts = (d-1) ::ₘ {1}) (i : Nat.Partition d) (hz : i ≠ Nat.Partition.indiscrete d) :
    ¬StrictlyDominated l i := by
  rintro ⟨ne,dom⟩
  let t := i.parts.sort (· ≥ ·)
  have total : t.sum = d := by rw [←Multiset.sum_coe,Multiset.sort_eq,i.parts_sum]
  have pos : ∀ x ∈ t, 0<x := fun _ hx => i.parts_pos ((Multiset.mem_sort _).mp hx)
  have large := dom 1
  rw [hook_sorted hd hl] at large
  change d-1+0 ≤ (t.take 1).sum at large
  cases ht : t with
  | nil => rw [ht] at total; simp at total; omega
  | cons x xs =>
    rw [ht] at total large pos
    simp at total large
    cases xs with
    | nil =>
      have equal : i = Nat.Partition.indiscrete d := by
        apply Nat.Partition.ext
        have parts := congrArg (fun a : List ℕ => (a : Multiset ℕ)) ht
        simp at total
        simpa [t,Nat.Partition.indiscrete_parts (by omega : d≠0),total] using parts
      exact hz equal
    | cons y ys =>
      have hy := pos y (by simp)
      cases ys with
      | nil =>
        simp at total
        have hy' : y=1 := by omega
        have hx : x=d-1 := by omega
        apply ne
        apply Nat.Partition.ext
        rw [hl]
        have parts := congrArg (fun a : List ℕ => (a : Multiset ℕ)) ht
        simpa only [t,Multiset.sort_eq,hx,hy',←Multiset.cons_coe,Multiset.coe_nil,Multiset.cons_zero] using parts.symm
      | cons v vs =>
        have hv := pos v (by simp)
        simp only [List.sum_cons] at total
        omega

private theorem column_moment {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ)
    (l k : I) (R : I → I → Prop) [DecidableRel R] (w : I → ℚ) (hw : ∀ r, 0 ≤ w r)
    (excluded : ¬ R k l) :
    let m := A⁻¹
    let g (i j : I) := ∑ r, m i r * m j r * w r
    let K : Matrix {i // R i l} {i // R i l} ℚ := fun i j => g i.val j.val
    let u (r : I) := K.det * m l r -
      ∑ i : {i // R i l}, K.cramer (fun j => g j.val l) i * m i.val r
    0 ≤ ∑ r, u r * A r k := by
  classical
  intro m g K u
  by_cases inv : IsUnit A.det
  · have mass (i : I) : ∑ r, m i r * A r k = if i=k then 1 else 0 := by
      have eq := congrArg (fun N : Matrix I I ℚ => N i k) (A.nonsing_inv_mul inv)
      simpa only [Matrix.mul_apply,Matrix.one_apply] using eq
    have off (i : {i // R i l}) : i.val ≠ k := fun h => excluded (h ▸ i.property)
    simp only [u,sub_mul,Finset.sum_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,mass]
    simp [off]
    by_cases eq : l=k
    · simp [eq]
      exact rational_gram_nonneg (fun (i : {i // R i l}) r => m i.val r) w hw
    · simp [eq]
  · have hm : m = 0 := A.nonsing_inv_apply_not_isUnit inv
    simp [u,hm]

private theorem affine_convolution {I J : Type*} [Fintype I] [Fintype J]
    (x : I → ℚ) (y : J → ℚ) (n : I → ℚ) (k : J → ℚ) (a b : ℚ) :
    ∑ i, ∑ j, x i * y j * (a + (n i + k j)*b) =
      (∑ i, x i) * (∑ j, y j) * a +
      ((∑ i, x i*n i) * (∑ j, y j) + (∑ i, x i) * (∑ j, y j*k j))*b := by
  have prod (p : I → ℚ) (s : J → ℚ) :
      (∑ i, ∑ j, p i * s j) = (∑ i, p i) * (∑ j, s j) := by
    simp_rw [←Finset.mul_sum]
    rw [←Finset.sum_mul]
  have entry (i : I) (j : J) : x i*y j*(a+(n i+k j)*b) =
      (x i*a)*y j + (x i*n i*b)*y j + (x i*b)*(y j*k j) := by ring
  simp_rw [entry]
  simp only [Finset.sum_add_distrib]
  rw [prod (fun i => x i*a) y,prod (fun i => x i*n i*b) y,prod (fun i => x i*b) (fun j => y j*k j)]
  simp only [←Finset.sum_mul]
  ring

private theorem centralizer_insert (s : Multiset ℕ) (j : ℕ) :
    let Z (p : Multiset ℕ) := ∏ i ∈ p.toFinset, i ^ p.count i * (p.count i).factorial
    Z (j ::ₘ s) = j * (s.count j + 1) * Z s := by
  classical
  intro Z
  let F (s : Multiset ℕ) (i : ℕ) := i ^ s.count i * (s.count i).factorial
  let other := s.toFinset.erase j
  have all : (j ::ₘ s).toFinset = insert j other := by ext i; by_cases h : i=j <;> simp [other,h]
  have replace : (∏ i ∈ other, F (j ::ₘ s) i) = ∏ i ∈ other, F s i := by
    apply Finset.prod_congr rfl
    intro i h
    simp [F,Multiset.count_cons_of_ne (Finset.ne_of_mem_erase h)]
  have hj : j ∉ other := Finset.notMem_erase _ _
  have before : Z s = F s j * ∏ i ∈ other, F s i := by
    change (∏ i ∈ s.toFinset, F s i) = _
    by_cases h : j ∈ s.toFinset
    · exact (Finset.mul_prod_erase _ _ h).symm
    · have count : s.count j=0 := Multiset.count_eq_zero.mpr (by simpa using h)
      simp [other,Finset.erase_eq_of_notMem h,F,count]
  change (∏ i ∈ (j ::ₘ s).toFinset, F (j ::ₘ s) i) = _
  rw [all,Finset.prod_insert hj,replace,before]
  simp only [F,Multiset.count_cons_self,pow_succ,Nat.factorial_succ]
  ring

/-- A partition containing a specified part is determined by deleting a
single copy of that part. -/
private theorem erase_part_equiv (n j : ℕ) (hj : 0<j) :
    ∃ E : Nat.Partition n ≃ {p : Nat.Partition (n+j) // j ∈ p.parts},
      ∀ p, (E p).val.parts = j ::ₘ p.parts := by
  classical
  let add (p : Nat.Partition n) : Nat.Partition (n+j) := ⟨j ::ₘ p.parts,fun h => by
    rcases Multiset.mem_cons.mp h with rfl|h
    · exact hj
    · exact p.parts_pos h, by simp [Nat.Partition.parts_sum,Nat.add_comm]⟩
  let del (p : {p : Nat.Partition (n+j) // j∈p.parts}) : Nat.Partition n :=
    ⟨p.val.parts.erase j,fun h => p.val.parts_pos (Multiset.mem_of_mem_erase h),by
      have eq := congrArg Multiset.sum (Multiset.cons_erase p.property)
      simp only [Multiset.sum_cons,Nat.Partition.parts_sum] at eq
      omega⟩
  exact ⟨{ toFun := fun p => ⟨add p,Multiset.mem_cons_self _ _⟩
           invFun := del
           left_inv := fun p => Nat.Partition.ext (Multiset.erase_cons_head _ _)
           right_inv := fun p => Subtype.ext (Nat.Partition.ext (Multiset.cons_erase p.property)) },fun _ => rfl⟩


private theorem centralizer_positive {d : ℕ} (p : Nat.Partition d) : 0 < centralizerFactor p :=
  Finset.prod_pos fun _ hi =>
    mul_pos (pow_pos (p.parts_pos (Multiset.mem_toFinset.mp hi)) _) (Nat.factorial_pos _)

private theorem marked_weighted_sum {q : ℚ} (hq : 0<q) (n j : ℕ) (hj : 0<j) (L : Multiset ℕ → ℚ) :
    let W {d : ℕ} (p : Nat.Partition d) := (q^p.parts.card * (centralizerFactor p : ℚ))⁻¹
    (∑ p : Nat.Partition (n+j), ((j * p.parts.count j : ℕ) : ℚ) * W p * L (p.parts.erase j)) =
      q⁻¹ * ∑ p : Nat.Partition n, W p * L p.parts := by
  classical
  intro W
  obtain ⟨E,hE⟩ := erase_part_equiv n j hj
  let F (p : Nat.Partition (n+j)) := ((j * p.parts.count j : ℕ) : ℚ) * W p * L (p.parts.erase j)
  have missing (p : {p : Nat.Partition (n+j) // j ∉ p.parts}) : F p.val = 0 := by
    simp [F,Multiset.count_eq_zero.mpr p.property]
  have before : (∑ p : Nat.Partition (n+j), F p) =
      ∑ p : {p : Nat.Partition (n+j) // j∈p.parts}, F p.val := by
    rw [←Fintype.sum_subtype_add_sum_subtype (fun p : Nat.Partition (n+j) => j∈p.parts) F]
    simp only [missing,Finset.sum_const_zero,add_zero]
  have term (p : Nat.Partition n) : F (E p).val = q⁻¹ * (W p * L p.parts) := by
    have z : centralizerFactor (E p).val = j * (p.parts.count j+1) * centralizerFactor p := by
      unfold centralizerFactor
      rw [hE]
      exact centralizer_insert p.parts j
    have zpos : (centralizerFactor p : ℚ) ≠ 0 := by exact_mod_cast (centralizer_positive p).ne'
    have jpos : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne'
    have cpos : (p.parts.count j : ℚ) + 1 ≠ 0 := by positivity
    simp only [F,W,hE,z,Multiset.count_cons_self,Multiset.card_cons,Nat.cast_add,Nat.cast_mul,
      Nat.cast_one,pow_succ,Multiset.erase_cons_head]
    field_simp [zpos,jpos,cpos,hq.ne']
  change (∑ p, F p) = _
  rw [before,Finset.mul_sum]
  exact (Fintype.sum_equiv E (fun p => q⁻¹ * (W p * L p.parts)) (fun p => F p.val) (fun p => (term p).symm)).symm


/-- Summing the number of marked parts of size j deletes one such part.
The remaining partition has degree n and carries the same Jack weight up to 1/q. -/
private theorem marked_part_mass {q : ℚ} (hq : 0<q) (n j : ℕ) (hj : 0<j) :
    let W {d : ℕ} (p : Nat.Partition d) := (q^p.parts.card * (centralizerFactor p : ℚ))⁻¹
    (∑ p : Nat.Partition (n+j), ((j * p.parts.count j : ℕ) : ℚ) * W p) =
      q⁻¹ * ∑ p : Nat.Partition n, W p := by
  simpa only [mul_one] using marked_weighted_sum hq n j hj (fun _ => 1)

private theorem sum_size_counts (n : ℕ) (s : Multiset ℕ) (bounds : ∀ a∈s, 0<a ∧ a≤n) :
    ∑ k ∈ Finset.range n, (n-k) * s.count (n-k) = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    obtain ⟨ha,han⟩ := bounds a (by simp)
    have old := ih (fun b h => bounds b (Multiset.mem_cons_of_mem h))
    have term (k : ℕ) (hk : k∈Finset.range n) :
        (n-k) * (a ::ₘ s).count (n-k) = (n-k)*s.count (n-k) + if k=n-a then a else 0 := by
      have hkn := Finset.mem_range.mp hk
      by_cases eq : k=n-a
      · have eq' : n-k=a := by omega
        rw [if_pos eq,eq',Multiset.count_cons_self,Nat.mul_add,Nat.mul_one]
      · have eq' : n-k≠a := by omega
        simp [eq,Multiset.count_cons_of_ne eq']
    rw [Finset.sum_congr rfl term,Finset.sum_add_distrib,old,Multiset.sum_cons]
    simp [show n-a<n by omega,Nat.add_comm]

private theorem partition_mass_recurrence {q : ℚ} (hq : 0<q) :
    let W {d : ℕ} (p : Nat.Partition d) := (q^p.parts.card * (centralizerFactor p : ℚ))⁻¹
    let D (d : ℕ) := ∑ p : Nat.Partition d, W p
    ∀ n : ℕ, (n+1 : ℚ)*D (n+1) = (q⁻¹+(n : ℚ))*D n := by
  classical
  intro W D
  have cumul (n : ℕ) : (n : ℚ)*D n = q⁻¹ * ∑ k ∈ Finset.range n, D k := by
    have deg (p : Nat.Partition n) : (n : ℚ) =
        ∑ k ∈ Finset.range n, (((n-k)*p.parts.count (n-k) : ℕ) : ℚ) := by
      have nat := sum_size_counts n p.parts (fun a ha => ⟨p.parts_pos ha,by
        have eq := congrArg Multiset.sum (Multiset.cons_erase ha)
        simp only [Multiset.sum_cons,p.parts_sum] at eq
        omega⟩)
      rw [p.parts_sum] at nat
      exact_mod_cast nat.symm
    have marked (k : ℕ) (hk : k∈Finset.range n) :
        (∑ p : Nat.Partition n, (((n-k)*p.parts.count (n-k) : ℕ) : ℚ)*W p) = q⁻¹ * D k := by
      have lt := Finset.mem_range.mp hk
      let j := n-k
      have add : k+j=n := by dsimp [j]; omega
      have m := marked_part_mass hq k j (by dsimp [j]; omega)
      change (∑ p : Nat.Partition (k+j), ((j*p.parts.count j : ℕ) : ℚ)*W p) = q⁻¹*D k at m
      rw [add] at m
      exact m
    change (n : ℚ)*(∑ p : Nat.Partition n, W p) = _
    rw [Finset.mul_sum]
    calc
      _ = ∑ p : Nat.Partition n, ∑ k ∈ Finset.range n,
            (((n-k)*p.parts.count (n-k) : ℕ) : ℚ)*W p :=
        Finset.sum_congr rfl fun p _ => by rw [←Finset.sum_mul,←deg p]
      _ = ∑ k ∈ Finset.range n, q⁻¹*D k := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl marked
      _ = _ := (Finset.mul_sum ..).symm
  intro n
  have next := cumul (n+1)
  rw [Finset.sum_range_succ,mul_add,←cumul n] at next
  push_cast at next
  linarith


private theorem fixed_part_mean {q : ℚ} (hq : 0<q) :
    let W {n : ℕ} (p : Nat.Partition n) := (q^p.parts.card * (centralizerFactor p : ℚ))⁻¹
    let D (n : ℕ) := ∑ p : Nat.Partition n, W p
    let E (n : ℕ) := (n : ℚ)*q⁻¹ / (q⁻¹ + ((n-1 : ℕ) : ℚ))
    (∀ n, 0 < D n) ∧
    (∀ n, 0<n → (∑ p : Nat.Partition n, W p * (p.parts.count 1 : ℚ)) = D n * E n) ∧
    ∀ e f, E (e+f) ≤ E e + E f := by
  classical
  intro W D E
  have pos (n : ℕ) : 0 < D n := by
    have wp (p : Nat.Partition n) : 0 < W p := by
      apply inv_pos.mpr
      exact mul_pos (pow_pos hq _) (by exact_mod_cast centralizer_positive p)
    exact Finset.sum_pos' (fun p _ => (wp p).le)
      ⟨Nat.Partition.indiscrete n,Finset.mem_univ _,wp _⟩
  refine ⟨pos,?_,?_⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      have fixed := marked_part_mass hq n 1 (by decide)
      have norm := partition_mass_recurrence hq n
      change ((n:ℚ)+1)*D (n+1) = (q⁻¹+(n:ℚ))*D n at norm
      have measure : (∑ p : Nat.Partition (n+1), W p * (p.parts.count 1 : ℚ)) = q⁻¹*D n := by
        simpa only [one_mul,mul_comm] using fixed
      rw [measure]
      simp only [E,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      have den : q⁻¹+(n:ℚ) ≠ 0 := by positivity
      rw [←mul_div_assoc,eq_div_iff den]
      linear_combination q⁻¹ * norm.symm
  · intro e f
    have bound (k d : ℕ) (hk : k ≤ d) :
        (k:ℚ)*q⁻¹ / (q⁻¹ + ((d-1 : ℕ):ℚ)) ≤ E k := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact add_le_add le_rfl (Nat.cast_le.mpr (Nat.sub_le_sub_right hk 1))
    calc
      E (e+f) = (e:ℚ)*q⁻¹ / (q⁻¹ + ((e+f-1 : ℕ):ℚ)) +
          (f:ℚ)*q⁻¹ / (q⁻¹ + ((e+f-1 : ℕ):ℚ)) := by simp only [E,Nat.cast_add]; ring
      _ ≤ _ := add_le_add (bound _ _ (by omega)) (bound _ _ (by omega))


private theorem constant_weighted_mean {I : Type*} [Fintype I] (x w k : I → ℚ) (E c : ℚ)
    (hw : ∀ i, w i ≠ 0) (hc : ∀ i, x i * w i = c)
    (mean : (∑ i, (w i)⁻¹ * k i) = (∑ i, (w i)⁻¹) * E) :
    (∑ i, x i*k i) = (∑ i, x i)*E := by
  have point (i : I) : x i = c * (w i)⁻¹ := by rw [←hc i,mul_assoc,mul_inv_cancel₀ (hw i),mul_one]
  simp_rw [point,mul_assoc]
  rw [←Finset.mul_sum,mean,←Finset.mul_sum,mul_assoc]

private theorem affine_zero_mean {I : Type*} [Fintype I] (x w k : I → ℚ) (E a b : ℚ)
    (hw : ∀ i, w i ≠ 0) (total : 0 < ∑ i, (w i)⁻¹)
    (weighted : ∀ i, x i * w i = a + k i*b) (zero : ∑ i, x i = 0)
    (mean : (∑ i, (w i)⁻¹ * k i) = (∑ i, (w i)⁻¹) * E) :
    a + E*b = 0 := by
  have point (i : I) : x i = (w i)⁻¹ * a + ((w i)⁻¹ * k i) * b := by
    calc
      x i = (x i * w i) * (w i)⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ (hw i),mul_one]
      _ = _ := by rw [weighted]; ring
  simp_rw [point] at zero
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,mean] at zero
  apply (mul_eq_zero.mp (show (∑ i, (w i)⁻¹)*(a+E*b) = 0 by linarith only [zero])).resolve_left total.ne'

private theorem square_tail_below {d : ℕ} (hd : 4 ≤ d) (l s i : Nat.Partition d)
    (shape : l.parts = (d-2) ::ₘ {2}) (second : s.parts = (d-1) ::ₘ {1})
    (hz : i ≠ Nat.Partition.indiscrete d) (hs : i ≠ s) (hi : i ≠ l) :
    StrictlyDominated i l := by
  have sorted : l.parts.sort (·≥·) = [d-2,2] := by
    rw [shape,Multiset.sort_cons,Multiset.sort_singleton]
    intro x hx
    have : x=2 := by simpa using hx
    omega
  let t := i.parts.sort (·≥·)
  have total : t.sum=d := by rw [←Multiset.sum_coe,Multiset.sort_eq,i.parts_sum]
  have pos : ∀ x∈t, 0<x := fun _ hx => i.parts_pos ((Multiset.mem_sort _).mp hx)
  refine ⟨hi,fun k => ?_⟩
  rw [sorted]
  change (t.take k).sum ≤ ([d-2,2].take k).sum
  match k with
  | 0 => simp
  | 1 =>
    cases ht : t with
    | nil => simp
    | cons x xs =>
      rw [ht] at total pos
      simp only [List.sum_cons] at total
      cases xs with
      | nil =>
        simp only [List.sum_nil,add_zero] at total
        exfalso
        apply hz
        apply Nat.Partition.ext
        have eq := congrArg (fun v : List ℕ => (v : Multiset ℕ)) ht
        simpa only [t,Multiset.sort_eq,Nat.Partition.indiscrete_parts (by omega : d≠0),
          total,Multiset.coe_singleton] using eq
      | cons y ys =>
        have py := pos y (by simp)
        cases ys with
        | nil =>
          simp only [List.sum_cons,List.sum_nil,add_zero] at total
          have xy : x ≤ d-2 := by
            by_contra! big
            have hx : x=d-1 := by omega
            have hy : y=1 := by omega
            apply hs
            apply Nat.Partition.ext
            rw [second]
            have eq := congrArg (fun v : List ℕ => (v : Multiset ℕ)) ht
            simpa only [t,Multiset.sort_eq,hx,hy,←Multiset.cons_coe,Multiset.coe_nil,Multiset.cons_zero] using eq
          simpa using xy
        | cons z zs =>
          have pz := pos z (by simp)
          simp only [List.sum_cons] at total
          simp
          omega
  | k+2 =>
    have split : (t.take (k+2) ++ t.drop (k+2)).sum = _ := List.sum_append
    rw [List.take_append_drop,total] at split
    simp
    omega

private theorem subset_union_two (p s : Multiset ℕ) (hp : ∀ n∈p, 0<n) (hs : ∀ n∈s, 0<n) :
    let F (v : Multiset ℕ) := (v.map (fun n => 1+Polynomial.X^n : ℕ → ℚ[X])).prod
    (F (p+s)).coeff 2 = (F p).coeff 2 + (p.count 1 : ℚ)*(s.count 1 : ℚ) + (F s).coeff 2 := by
  intro F
  have prod : F (p+s) = F p * F s := by simp [F]
  rw [prod,Polynomial.coeff_mul,Finset.Nat.antidiagonal_eq_map]
  obtain ⟨p0,p1⟩ := subset_polynomial_coeffs p hp
  obtain ⟨s0,s1⟩ := subset_polynomial_coeffs s hs
  change (F p).coeff 0 = 1 at p0
  change (F p).coeff 1 = _ at p1
  change (F s).coeff 0 = 1 at s0
  change (F s).coeff 1 = _ at s1
  simp only [Finset.sum_map,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  change (F p).coeff 0*(F s).coeff 2+(F p).coeff 1*(F s).coeff 1+
    (F p).coeff 2*(F s).coeff 0 = _
  rw [p0,p1,s0,s1]
  ring

private theorem residual_expansion {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ)
    (l : I) (R : I → I → Prop) [DecidableRel R] (w : I → ℚ) :
    let m := A⁻¹
    let g (i j : I) := ∑ r, m i r * m j r * w r
    let K : Matrix {i // R i l} {i // R i l} ℚ := fun i j => g i.val j.val
    let u (r : I) := K.det * m l r -
      ∑ i : {i // R i l}, K.cramer (fun j => g j.val l) i * m i.val r
    ∃ v : I → ℚ, (∀ i, R i l → v i=0) ∧ ∀ r, u r*w r = ∑ i, A r i*v i := by
  classical
  intro m g K u
  by_cases inv : IsUnit A.det
  · let y r := u r*w r
    refine ⟨m *ᵥ y,fun i hi => ?_,fun r => ?_⟩
    · exact residual_orthogonal m l (fun j : {k // R k l} => j.val) w ⟨i,hi⟩
    · have id : A *ᵥ (m *ᵥ y) = y := by
        rw [Matrix.mulVec_mulVec,A.mul_nonsing_inv inv,Matrix.one_mulVec]
      exact (congrFun id r).symm
  · have hm : m = 0 := A.nonsing_inv_apply_not_isUnit inv
    exact ⟨fun _ => 0,fun _ _ => rfl,fun r => by simp [u,hm]⟩

private theorem three_term_sum {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℚ)
    (a b c : I) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (off : ∀ i, i≠a → i≠b → i≠c → v i=0) :
    ∑ i, v i = v a + v b + v c := by
  classical
  let span : Finset I := {a,b,c}
  have all : ∑ i∈span, v i = ∑ i, v i := Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hn => off i (fun h => hn (by simp [span,h])) (fun h => hn (by simp [span,h]))
      (fun h => hn (by simp [span,h])))
  rw [←all]
  simp [span,hab,hac,hbc,add_assoc]

private theorem absent_column_zero {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ)
    (l k : I) (R : I → I → Prop) [DecidableRel R] (w : I → ℚ) (ne : l ≠ k) (excluded : ¬R k l) :
    let m := A⁻¹
    let g (i j : I) := ∑ r, m i r * m j r * w r
    let K : Matrix {i // R i l} {i // R i l} ℚ := fun i j => g i.val j.val
    let u (r : I) := K.det * m l r -
      ∑ i : {i // R i l}, K.cramer (fun j => g j.val l) i * m i.val r
    ∑ r, u r * A r k = 0 := by
  intro m g K u
  by_cases inv : IsUnit A.det
  · have mass (i : I) : ∑ r, m i r * A r k = if i=k then 1 else 0 := by
      have eq := congrArg (fun N : Matrix I I ℚ => N i k) (A.nonsing_inv_mul inv)
      simpa only [Matrix.mul_apply,Matrix.one_apply] using eq
    have off (i : {i // R i l}) : i.val ≠ k := fun h => excluded (h ▸ i.property)
    simp only [u,sub_mul,Finset.sum_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,mass]
    simp [off,ne]
  · have hm : m=0 := A.nonsing_inv_apply_not_isUnit inv
    simp [u,hm]

private theorem nonnegative_last_term {I : Type*} [Fintype I] (u w low k : I → ℚ) (c : ℚ)
    (hw : ∀ i, 0 < w i) (orth : ∑ i, u i * low i = 0)
    (hm : 0 ≤ ∑ i, u i * k i) (formula : ∀ i, u i * w i = low i + k i*c) :
    0 ≤ c ∨ ∀ i, u i=0 := by
  by_cases hc : 0 ≤ c
  · exact Or.inl hc
  · right
    have term (i : I) : u i ^ 2 * w i = u i * low i + (u i*k i)*c := by
      calc
        _ = u i*(u i*w i) := by ring
        _ = _ := by rw [formula]; ring
    have norm : (∑ i, u i^2*w i) ≤ 0 := by
      simp_rw [term]
      rw [Finset.sum_add_distrib,orth,zero_add,←Finset.sum_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hm (not_le.mp hc).le
    intro i
    have hi := Finset.single_le_sum (f := fun j : I => u j ^ 2 * w j)
      (fun j _ => mul_nonneg (sq_nonneg _) (hw j).le) (Finset.mem_univ i)
    by_contra ne
    exact ((mul_pos (sq_pos_of_ne_zero ne) (hw i)).not_ge (hi.trans norm))

/-- Complementing a subset preserves the number of choices and replaces its
total weight r by d-r. -/
private theorem subset_complement (s : Multiset ℕ) (r : ℕ) (hr : r ≤ s.sum) :
    let F := (s.map (fun n => 1+Polynomial.X^n : ℕ → ℚ[X])).prod
    F.coeff r = F.coeff (s.sum-r) := by
  intro F
  have aux (v : Multiset ℕ) :
      let P := (v.map (fun n => 1+Polynomial.X^n : ℕ → ℚ[X])).prod
      P.natDegree ≤ v.sum ∧ P.reflect v.sum = P := by
    induction v using Multiset.induction_on with
    | empty => simp [Polynomial.reflect_one]
    | cons n v ih =>
      let Q := (v.map (fun n => 1+Polynomial.X^n : ℕ → ℚ[X])).prod
      let P := (1+X^n : ℚ[X])
      obtain ⟨deg,eq⟩ := ih
      have bound : P.natDegree ≤ n :=
        (Polynomial.natDegree_add_le ..).trans (by simp)
      have symm : P.reflect n = P := by
        simp only [P,Polynomial.reflect_add,Polynomial.reflect_one,Polynomial.reflect_monomial,
          Polynomial.revAt_le (le_refl n),Nat.sub_self,pow_zero,add_comm]
      simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
      refine ⟨(Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add bound deg),?_⟩
      rw [Polynomial.reflect_mul P Q bound deg,symm,eq]
  have pal := (aux s).2
  have value := congrArg (fun P : ℚ[X] => P.coeff r) pal
  simpa only [Polynomial.coeff_reflect,Polynomial.revAt_le hr] using value.symm

/-- A partition strictly dominating (d-2,2) must be the top or second
shape. The other partitions have zero or nonnegative second sampled moment. -/
private theorem square_tail_not_below {d : ℕ} (hd : 4≤d) (l s i : Nat.Partition d)
    (shape : l.parts=(d-2) ::ₘ {2}) (second : s.parts=(d-1) ::ₘ {1})
    (hz : i≠Nat.Partition.indiscrete d) (hs : i≠s) : ¬StrictlyDominated l i := by
  rintro ⟨ne,dom⟩
  let t := i.parts.sort (·≥·)
  have total : t.sum=d := by rw [←Multiset.sum_coe,Multiset.sort_eq,i.parts_sum]
  have pos : ∀ x∈t, 0<x := fun _ hx => i.parts_pos ((Multiset.mem_sort _).mp hx)
  have sort : l.parts.sort (·≥·)=[d-2,2] := by
    rw [shape,Multiset.sort_cons,Multiset.sort_singleton]
    intro x hx
    have : x=2 := by simpa using hx
    omega
  have h1 := dom 1
  have h2 := dom 2
  rw [sort] at h1 h2
  change d-2+0 ≤ (t.take 1).sum at h1
  change d-2+(2+0) ≤ (t.take 2).sum at h2
  have parts : (t : Multiset ℕ) = i.parts := Multiset.sort_eq ..
  cases ht : t with
  | nil => rw [ht] at total; simp at total; omega
  | cons x xs =>
    rw [ht] at total pos h1 h2 parts
    simp at h1
    cases xs with
    | nil =>
      simp at total
      apply hz
      apply Nat.Partition.ext
      simpa only [Nat.Partition.indiscrete_parts (by omega : d≠0),total,Multiset.coe_singleton] using parts.symm
    | cons y ys =>
      have yp := pos y (by simp)
      cases ys with
      | nil =>
        simp at total
        have small : y=1 ∨ y=2 := by omega
        rcases small with hy|hy
        · have hx : x=d-1 := by omega
          apply hs
          apply Nat.Partition.ext
          rw [second]
          simpa only [hx,hy,←Multiset.cons_coe,Multiset.coe_nil,Multiset.cons_zero] using parts.symm
        · have hx : x=d-2 := by omega
          apply ne
          apply Nat.Partition.ext
          rw [shape]
          simpa only [hx,hy,←Multiset.cons_coe,Multiset.coe_nil,Multiset.cons_zero] using parts
      | cons z zs =>
        have zp := pos z (by simp)
        simp at total h2
        omega


private theorem quadratic_convolution {I J : Type*} [Fintype I] [Fintype J]
    (x : I → ℚ) (y : J → ℚ) (k p : I → ℚ) (m s : J → ℚ) (a b c : ℚ) :
    ∑ i, ∑ j, x i*y j*(a+(k i+m j)*b+(p i+k i*m j+s j)*c) =
      (∑ i, x i)*(∑ j, y j)*a +
      ((∑ i, x i*k i)*(∑ j, y j)+(∑ i, x i)*(∑ j, y j*m j))*b +
      ((∑ i, x i*p i)*(∑ j, y j)+(∑ i, x i*k i)*(∑ j, y j*m j)+
        (∑ i, x i)*(∑ j, y j*s j))*c := by
  have sep (u : I → ℚ) (v : J → ℚ) :
      (∑ i, ∑ j, u i*v j) = (∑ i, u i)*(∑ j, v j) := by
    simp_rw [←Finset.mul_sum]
    rw [←Finset.sum_mul]
  have entry (i : I) (j : J) : x i*y j*(a+(k i+m j)*b+(p i+k i*m j+s j)*c) =
      (x i*a)*y j+(x i*k i*b)*y j+x i*(y j*m j*b)+(x i*p i*c)*y j+
      (x i*k i*c)*(y j*m j)+x i*(y j*s j*c) := by ring
  simp_rw [entry]
  simp only [Finset.sum_add_distrib]
  rw [sep (fun i => x i*a) y,sep (fun i => x i*k i*b) y,sep x (fun j => y j*m j*b),
    sep (fun i => x i*p i*c) y,sep (fun i => x i*k i*c) (fun j => y j*m j),
    sep x (fun j => y j*s j*c)]
  simp only [←Finset.sum_mul]
  ring

private theorem marked_joint_moments {q : ℚ} (hq : 0<q) :
    let W {d : ℕ} (p : Nat.Partition d) := (q^p.parts.card * (centralizerFactor p : ℚ))⁻¹
    let D (d : ℕ) := ∑ p : Nat.Partition d, W p
    let k {d : ℕ} (p : Nat.Partition d) := (p.parts.count 1 : ℚ)
    let m {d : ℕ} (p : Nat.Partition d) := (p.parts.count 2 : ℚ)
    ∀ n : ℕ,
      (∑ p : Nat.Partition (n+1), W p*k p) = q⁻¹*D n ∧
      (∑ p : Nat.Partition (n+2), W p*k p*(k p-1)) = (q⁻¹)^2*D n ∧
      (∑ p : Nat.Partition (n+3), W p*k p*(k p-1)*(k p-2)) = (q⁻¹)^3*D n ∧
      (∑ p : Nat.Partition (n+2), W p*m p) = (q⁻¹/2)*D n ∧
      (∑ p : Nat.Partition (n+3), W p*k p*m p) = ((q⁻¹)^2/2)*D n := by
  classical
  intro W D k m
  have one (n : ℕ) : (∑ p : Nat.Partition (n+1), W p*k p)=q⁻¹*D n := by
    have eq := marked_weighted_sum hq n 1 (by decide) (fun _ => 1)
    simpa only [one_mul,mul_one,mul_comm] using eq
  have two (n : ℕ) : (∑ p : Nat.Partition (n+2),W p*k p*(k p-1))=(q⁻¹)^2*D n := by
    have eq := marked_weighted_sum hq (n+1) 1 (by decide) (fun s => (s.count 1 : ℚ))
    change (∑ p : Nat.Partition (n+2), _ * W p * ((p.parts.erase 1).count 1 : ℚ)) =
      q⁻¹ * ∑ p : Nat.Partition (n+1), W p*k p at eq
    rw [one] at eq
    calc
      _ = ∑ p : Nat.Partition (n+2), ((1*p.parts.count 1 : ℕ):ℚ)*W p*((p.parts.erase 1).count 1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases h : 0 < p.parts.count 1
        · simp only [one_mul,Multiset.count_erase_self,Nat.cast_sub h,Nat.cast_one,k]
          ring
        · have z : p.parts.count 1=0 := by omega
          simp [k,z]
      _ = _ := by rw [eq]; ring
  intro n
  refine ⟨one n,two n,?_,?_,?_⟩
  · have eq := marked_weighted_sum hq (n+2) 1 (by decide) (fun s => (s.count 1 : ℚ)*((s.count 1 : ℚ)-1))
    have right : (∑ p : Nat.Partition (n+2), W p*(k p*(k p-1))) = (q⁻¹)^2*D n := by
      simpa only [mul_assoc] using two n
    change (∑ p : Nat.Partition (n+3), _ * W p * _) = q⁻¹ * ∑ p, W p*(k p*(k p-1)) at eq
    rw [right] at eq
    calc
      _ = ∑ p : Nat.Partition (n+3), ((1*p.parts.count 1 : ℕ):ℚ)*W p*
            (((p.parts.erase 1).count 1 : ℚ)*(((p.parts.erase 1).count 1 : ℚ)-1)) := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases h : 0 < p.parts.count 1
        · simp only [one_mul,Multiset.count_erase_self,Nat.cast_sub h,Nat.cast_one,k]
          ring
        · have z : p.parts.count 1=0 := by omega
          simp [k,z]
      _ = _ := by rw [eq]; ring
  · have eq := marked_weighted_sum hq n 2 (by decide) (fun _ => 1)
    have norm : 2*(∑ p : Nat.Partition (n+2), W p*m p)=q⁻¹*D n := by
      rw [Finset.mul_sum]
      simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_one,one_mul,m,mul_left_comm,mul_comm,mul_assoc] using eq
    linarith
  · have eq := marked_weighted_sum hq (n+1) 2 (by decide) (fun s => (s.count 1 : ℚ))
    have norm : 2*(∑ p : Nat.Partition (n+3), W p*k p*m p)=q⁻¹*(q⁻¹*D n) := by
      rw [←one n,Finset.mul_sum]
      simpa only [Nat.cast_mul,Nat.cast_ofNat,Multiset.count_erase_of_ne (by decide : (1:ℕ)≠2),
        k,m,mul_left_comm,mul_comm,mul_assoc] using eq
    linarith

private theorem second_subset_statistic (s : Multiset ℕ) (pos : ∀ j∈s, 0<j) :
    let P := (s.map (fun n => 1+Polynomial.X^n : ℕ → ℚ[X])).prod
    2 * P.coeff 2 = (s.count 1 : ℚ)*((s.count 1 : ℚ)-1) + 2*(s.count 2 : ℚ) := by
  induction s using Multiset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @cons n s ih =>
    have hn := pos n (by simp)
    have hs := fun j hj => pos j (Multiset.mem_cons_of_mem hj)
    have old := ih hs
    obtain ⟨constant,linear⟩ := subset_polynomial_coeffs s hs
    let P := (s.map (fun n => 1+Polynomial.X^n : ℕ → ℚ[X])).prod
    change 2*P.coeff 2 = _ at old
    change P.coeff 0 = 1 at constant
    change P.coeff 1 = _ at linear
    simp only [Multiset.map_cons,Multiset.prod_cons,add_mul,one_mul,Polynomial.coeff_add,Polynomial.coeff_X_pow_mul']
    by_cases one : n=1
    · subst n
      simp only [show 1≤2 by decide,if_true,show 2-1=1 by decide,Multiset.count_cons_self,
        Multiset.count_cons_of_ne (by decide : (2:ℕ)≠1),Nat.cast_add,Nat.cast_one]
      change 2*(P.coeff 2+P.coeff 1) = _
      rw [linear]
      linarith only [old]
    by_cases two : n=2
    · subst n
      simp only [le_refl,if_true,Nat.sub_self,Multiset.count_cons_self,
        Multiset.count_cons_of_ne (by decide : (1:ℕ)≠2),Nat.cast_add,Nat.cast_one]
      change 2*(P.coeff 2+P.coeff 0) = _
      rw [constant]
      linarith only [old]
    · have gt : ¬n≤2 := by omega
      simp only [if_neg gt,add_zero,Multiset.count_cons_of_ne (Ne.symm one),
        Multiset.count_cons_of_ne (Ne.symm two)]
      exact old

/-- Exact sign of the third centered sample on a pair of one-row inputs.
After taking the common denominator, the numerator factors into nine linear factors. -/
private theorem top_pair_square_tail (t e f : ℚ) (ht : 0<t) (he : 1≤e) (hf : 1≤f)
    (hd : 4≤e+f) (gap_e : e=1 ∨ 2≤e) (gap_f : f=1 ∨ 2≤f) :
    let E (n : ℚ) := t*n/(t+n-1)
    let H (n : ℚ) := t*(t+1)*n*(n-1)/(2*(t+n-1)*(t+n-2))
    let d := e+f
    0 ≤ H e + H f + E e*E f - H d - E (d-2)*(E e + E f - E d) := by
  intro E H d
  have one_boundary (n : ℚ) (hn : 3≤n) :
      H 1 + H n + E 1*E n - H (1+n) - E (1+n-2)*(E 1+E n-E (1+n)) = 0 := by
    have A : t+n-1 ≠ 0 := by linarith
    have B : t+n-2 ≠ 0 := by linarith
    have C : t+n ≠ 0 := by linarith
    have H1 : H 1 = 0 := by simp [H]
    have E1 : E 1 = 1 := by simp [E,ht.ne']
    rw [H1,E1]
    dsimp only [H,E]
    rw [show t+(1+n)-1 = t+n by ring,show t+(1+n)-2 = t+n-1 by ring,
      show t+(1+n-2)-1 = t+n-2 by ring]
    field_simp [A,B,C]
    ring
  rcases gap_e with eq|e2
  · subst e
    exact (one_boundary f (by linarith)).ge
  rcases gap_f with eq|f2
  · subst f
    have h := (one_boundary e (by linarith)).ge
    simpa only [d,add_comm,mul_comm] using h
  have A : 0<t+e-1 := by linarith
  have B : 0<t+e-2 := by linarith
  have C : 0<t+f-1 := by linarith
  have D : 0<t+f-2 := by linarith
  have U : 0<t+d-1 := by dsimp [d]; linarith
  have V : 0<t+d-2 := by dsimp [d]; linarith
  have W : 0<t+d-3 := by dsimp [d]; linarith
  have L : 0≤2*t+d-3 := by dsimp [d]; linarith
  have M : 0≤2*t+d-4 := by dsimp [d]; linarith
  have eq : H e + H f + E e*E f - H d - E (d-2)*(E e + E f - E d) =
      (t*(t+1)*e*(e-1)*f*(f-1)*(2*t+d-3)*(2*t+d-4)) /
      (2*(t+e-1)*(t+e-2)*(t+f-1)*(t+f-2)*(t+d-2)*(t+d-3)) := by
    dsimp only [H,E]
    rw [show t+(d-2)-1=t+d-3 by ring]
    field_simp [A.ne',B.ne',C.ne',D.ne',U.ne',V.ne',W.ne']
    dsimp [d]
    ring
  rw [eq]
  have e1 : 0≤e-1 := by linarith
  have f1 : 0≤f-1 := by linarith
  positivity

/-- Regression of the second subset count on the number of singletons
has slope equal to the singleton mean at degree two less. -/
private theorem centered_subset_slope (t d : ℚ) (ht : 0<t) (hd : 3≤d) :
    let A := t+d-1
    let B := t+d-2
    let C := t+d-3
    let mean := t*d/A
    let pair := t*(t+1)*d*(d-1)/(2*A*B)
    let second := t*t*d*(d-1)/(A*B)+mean
    let mixed := t*t*(t+1)*d*(d-1)*(d-2)/(2*A*B*C)+t*t*d*(d-1)/(A*B)
    mixed-mean*pair = (t*(d-2)/C)*(second-mean^2) := by
  intro A B C mean pair second mixed
  have hA : A≠0 := by dsimp [A]; linarith
  have hB : B≠0 := by dsimp [B]; linarith
  have hC : C≠0 := by dsimp [C]; linarith
  dsimp only [mixed,mean,pair,second]
  field_simp [hA,hB,hC]
  dsimp [A,B,C]
  ring

private theorem square_tail_expectations {q : ℚ} (hq : 0<q) :
    let W {d : ℕ} (p : Nat.Partition d) := (q^p.parts.card*(centralizerFactor p : ℚ))⁻¹
    let D (d : ℕ) := ∑ p : Nat.Partition d, W p
    let k {d : ℕ} (p : Nat.Partition d) := (p.parts.count 1 : ℚ)
    let h {d : ℕ} (p : Nat.Partition d) := ((p.parts.map (fun n => 1+X^n : ℕ → ℚ[X])).prod).coeff 2
    let t := q⁻¹
    let E (n : ℕ) := t*(n : ℚ)/(t+(n : ℚ)-1)
    let H (n : ℕ) := t*(t+1)*(n : ℚ)*((n : ℚ)-1)/(2*(t+(n : ℚ)-1)*(t+(n : ℚ)-2))
    (∀ n, 0<n → (∑ p : Nat.Partition n, W p*k p) = D n*E n) ∧
    (∀ n, 0<n → (∑ p : Nat.Partition n, W p*h p) = D n*H n) ∧
    (∀ n, 2≤n → (∑ p : Nat.Partition n, W p*k p*h p) - E n*(∑ p : Nat.Partition n, W p*h p) =
      E (n-2)*((∑ p : Nat.Partition n, W p*k p*k p) - E n*(∑ p : Nat.Partition n, W p*k p))) := by
  classical
  intro W D k h t E H
  let m {n : ℕ} (p : Nat.Partition n) := (p.parts.count 2 : ℚ)
  have ht : 0<t := inv_pos.mpr hq
  have stat {n} (p : Nat.Partition n) : 2*h p=k p*(k p-1)+2*m p :=
    second_subset_statistic p.parts (fun _ hj => p.parts_pos hj)
  have back (n : ℕ) : D n = D (n+1)*((n:ℚ)+1)/(t+(n:ℚ)) := by
    have recurrence := partition_mass_recurrence hq n
    change ((n:ℚ)+1)*D (n+1) = (t+(n:ℚ))*D n at recurrence
    apply (eq_div_iff (by positivity)).mpr
    linarith only [recurrence]
  have first (n : ℕ) (hn : 0<n) : (∑ p : Nat.Partition n, W p*k p)=D n*E n := by
    have v := (fixed_part_mean hq).2.1 n hn
    simpa only [D,E,W,k,t,Nat.cast_sub hn,Nat.cast_one,←add_sub_assoc,mul_comm] using v
  have second_raw (n : ℕ) : 2*(∑ p : Nat.Partition (n+2), W p*h p)=t*(t+1)*D n := by
    obtain ⟨_,fact,_,twos,_⟩ := marked_joint_moments hq n
    change (∑ p : Nat.Partition (n+2), W p*k p*(k p-1)) = t^2*D n at fact
    change (∑ p : Nat.Partition (n+2), W p*m p) = t/2*D n at twos
    have term (p : Nat.Partition (n+2)) : 2*(W p*h p) = W p*k p*(k p-1)+2*(W p*m p) := by
      linear_combination W p * stat p
    rw [Finset.mul_sum]
    simp_rw [term]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,fact,twos]
    ring
  have second (d : ℕ) (hd : 0<d) : (∑ p : Nat.Partition d, W p*h p)=D d*H d := by
    match d with
    | 0 => omega
    | 1 =>
      have empty (p : Nat.Partition 1) : h p = 0 := by
        have eq := Subsingleton.elim p (Nat.Partition.indiscrete 1)
        simp [h,eq,Polynomial.coeff_one,Polynomial.coeff_X]
      simp [empty,H]
    | n+2 =>
      have raw := second_raw n
      rw [back n,back (n+1)] at raw
      dsimp only [H]
      push_cast at raw ⊢
      have b0 : t+(n:ℚ) ≠ 0 := by positivity
      have b1 : t+(n:ℚ)+1 ≠ 0 := by positivity
      rw [show t+((n:ℚ)+2)-1=t+(n:ℚ)+1 by ring,show t+((n:ℚ)+2)-2=t+(n:ℚ) by ring]
      rw [show t+((n:ℚ)+1)=t+(n:ℚ)+1 by ring] at raw
      field_simp [b0,b1] at raw ⊢
      linarith only [raw]
  refine ⟨first,second,?_⟩
  intro d hd
  match d with
  | 0 | 1 => omega
  | 2 =>
    have empty (p : Nat.Partition 2) : h p=1 := by
      have rev := subset_complement p.parts 2 (by rw [p.parts_sum])
      rw [p.parts_sum] at rev
      exact rev.trans (subset_polynomial_coeffs p.parts (fun _ hj => p.parts_pos hj)).1
    simp_rw [empty,mul_one]
    rw [first 2 (by decide)]
    simp [E,D,mul_comm]
  | n+3 =>
    let num := (n:ℚ)+3
    let A := t+num-1
    let B := t+num-2
    let C := t+num-3
    let M := D (n+3)
    have a0 : A≠0 := by dsimp [A,num]; linarith [show (0:ℚ)≤n by positivity]
    have b0 : B≠0 := by dsimp [B,num]; linarith [show (0:ℚ)≤n by positivity]
    have c0 : C≠0 := by dsimp [C,num]; linarith [show (0:ℚ)≤n by positivity]
    have prior1 : D (n+2)=M*num/A := by
      have eq := back (n+2)
      push_cast at eq
      convert eq using 2 <;> dsimp [A,num,M] <;> ring
    have prior2 : D (n+1)=M*num*(num-1)/(A*B) := by
      rw [back (n+1),prior1]
      push_cast
      rw [show t+((n:ℚ)+1)=B by dsimp [B,num]; ring]
      field_simp [a0,b0]
      dsimp [num]; ring
    have prior3 : D n=M*num*(num-1)*(num-2)/(A*B*C) := by
      rw [back n,prior2]
      rw [show t+(n:ℚ)=C by dsimp [C,num]; ring]
      field_simp [a0,b0,c0]
      dsimp [num]; ring
    have e : E (n+3)=t*num/A := by simp [E,num,A]
    have hp : H (n+3)=t*(t+1)*num*(num-1)/(2*A*B) := by simp [H,num,A,B]
    have slope : E (n+3-2)=t*(num-2)/C := by
      simp only [E,show n+3-2=n+1 by omega,Nat.cast_add,Nat.cast_one]
      dsimp [num,C]; ring_nf
    have first' := first (n+3) (by omega)
    have second' := second (n+3) (by omega)
    rw [e] at first'
    rw [hp] at second'
    obtain ⟨_,f2,_,_,_⟩ := marked_joint_moments hq (n+1)
    obtain ⟨_,_,f3,_,cross⟩ := marked_joint_moments hq n
    change (∑ p : Nat.Partition (n+3), W p*k p*(k p-1))=t^2*D (n+1) at f2
    change (∑ p : Nat.Partition (n+3), W p*k p*(k p-1)*(k p-2))=t^3*D n at f3
    change (∑ p : Nat.Partition (n+3), W p*k p*m p)=(t^2/2)*D n at cross
    have sq : (∑ p : Nat.Partition (n+3), W p*k p*k p) =
        M*(t*t*num*(num-1)/(A*B)+t*num/A) := by
      simp_rw [show ∀ p : Nat.Partition (n+3), W p*k p*k p=W p*k p*(k p-1)+W p*k p by intro p; ring]
      rw [Finset.sum_add_distrib,f2,first',prior2]
      change _ = D (n+3)*_
      dsimp only [M]
      ring
    have mixed : (∑ p : Nat.Partition (n+3), W p*k p*h p) =
        M*(t*t*(t+1)*num*(num-1)*(num-2)/(2*A*B*C)+t*t*num*(num-1)/(A*B)) := by
      have term (p : Nat.Partition (n+3)) : 2*(W p*k p*h p) =
          W p*k p*(k p-1)*(k p-2)+2*(W p*k p*(k p-1))+2*(W p*k p*m p) := by
        linear_combination W p*k p*stat p
      have eq : 2*(∑ p : Nat.Partition (n+3), W p*k p*h p) =
          t^3*D n+2*t^2*D (n+1)+t^2*D n := by
        rw [Finset.mul_sum]
        simp_rw [term]
        simp only [Finset.sum_add_distrib,← Finset.mul_sum]
        rw [f3,f2,cross]
        ring
      rw [prior2,prior3] at eq
      field_simp [a0,b0,c0] at eq ⊢
      linarith only [eq]
    rw [mixed,second',sq,first',slope,e]
    have reg := centered_subset_slope t num ht (by dsimp [num]; exact_mod_cast (by omega : 3≤n+3))
    change _ = _ at reg
    change M*_-(t*num/A)*(M*_) = (t*(num-2)/C)*(M*_-(t*num/A)*(M*(t*num/A)))
    linear_combination M*reg

private theorem regression_variance {I : Type*} [Fintype I] (W k : I → ℚ) (E : ℚ) (z : I)
    (hw : ∀ i, 0<W i) (he : k z≠E) (mean : ∑ i, W i*k i = (∑ i,W i)*E) :
    0 < (∑ i, W i*k i*k i)-E*(∑ i, W i*k i) := by
  have term (i : I) : W i*(k i-E)^2 =
      W i*k i*k i - (W i*k i)*(2*E) + W i*(E^2) := by ring
  have positive : 0 < ∑ i, W i*(k i-E)^2 := Finset.sum_pos'
    (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
    ⟨z,Finset.mem_univ _,mul_pos (hw z) (sq_pos_of_ne_zero (sub_ne_zero.mpr he))⟩
  simp_rw [term] at positive
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_mul,mean] at positive
  rw [mean]
  linarith only [positive]

private theorem regression_affine_input {I : Type*} [Fintype I] (x W k h : I → ℚ)
    (E R a b : ℚ) (total : 0 < ∑ i,W i) (zero : ∑ i,x i=0)
    (formula : ∀ i, x i=W i*(a+k i*b))
    (first : ∑ i,W i*k i=(∑ i,W i)*E)
    (reg : (∑ i,W i*k i*h i)-E*(∑ i,W i*h i) =
      R*((∑ i,W i*k i*k i)-E*(∑ i,W i*k i))) :
    (∑ i, x i*h i) = R*(∑ i, x i*k i) := by
  have center : a+E*b=0 := by
    simp_rw [formula,mul_add,←mul_assoc] at zero
    rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,first] at zero
    exact (mul_eq_zero.mp (show (∑ i,W i)*(a+E*b)=0 by linarith only [zero])).resolve_left total.ne'
  have weighted (v : I → ℚ) :
      (∑ i, x i*v i) = (∑ i,W i*v i)*a + (∑ i,W i*k i*v i)*b := by
    have part (i : I) : x i*v i = (W i*v i)*a+(W i*k i*v i)*b := by rw [formula]; ring
    simp_rw [part]
    rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul]
  rw [weighted h,weighted k]
  linear_combination b*reg + ((∑ i,W i*h i)-R*(∑ i,W i*k i))*center

private theorem two_centering_equations {I : Type*} [Fintype I] (x W k h : I → ℚ)
    (E H R a b c : ℚ) (total : 0<∑ i,W i) (zero : ∑ i,x i=0) (slope : ∑ i,x i*k i=0)
    (formula : ∀ i, x i=W i*(a+k i*b+h i*c))
    (first : ∑ i,W i*k i=(∑ i,W i)*E) (second : ∑ i,W i*h i=(∑ i,W i)*H)
    (reg : (∑ i,W i*k i*h i)-E*(∑ i,W i*h i) =
      R*((∑ i,W i*k i*k i)-E*(∑ i,W i*k i)))
    (variance : 0 < (∑ i,W i*k i*k i)-E*(∑ i,W i*k i)) :
    a+E*b+H*c=0 ∧ b+R*c=0 := by
  have center : a+E*b+H*c=0 := by
    simp_rw [formula,mul_add,←mul_assoc] at zero
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,←Finset.sum_mul,
      first,second] at zero
    exact (mul_eq_zero.mp (show (∑ i,W i)*(a+E*b+H*c)=0 by linarith only [zero])).resolve_left total.ne'
  refine ⟨center,?_⟩
  have term (i : I) : x i*k i = (W i*k i)*a + (W i*k i*k i)*b + (W i*k i*h i)*c := by
    rw [formula]; ring
  simp_rw [term] at slope
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,←Finset.sum_mul] at slope
  rw [second,first] at reg
  rw [first] at variance slope
  apply (mul_eq_zero.mp ?_).resolve_right variance.ne'
  linear_combination slope - ((∑ i,W i)*E)*center - c*reg

/-- The one-row-factor boundary is proved by grouping power sums according to their union. The basis and Gram determinants are nonsingular, giving strict positivity at the boundary. -/
private theorem power_assignment_count {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I]
    [DecidableEq V] (k : I → ℕ) (m : V →₀ ℕ) :
    (∏ i, MvPolynomial.psum V ℚ (k i)).coeff m =
      ∑ f : I → V, if (∑ i, Finsupp.single (f i) (k i))=m then (1 : ℚ) else 0 := by
  classical
  simp only [MvPolynomial.psum,Fintype.prod_sum,MvPolynomial.X_pow_eq_monomial,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [← MvPolynomial.monomial_sum_prod Finset.univ (fun i => Finsupp.single (f i) (k i)) (fun _ => (1:ℚ))]
  simp [MvPolynomial.coeff_monomial,eq_comm]

private theorem assigned_support {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (k : I → ℕ) (pos : ∀ i, 0<k i) (f : I → V) :
    let m := ∑ i, Finsupp.single (f i) (k i)
    m.support = Finset.univ.image f := by
  classical
  intro m
  ext v
  rw [Finsupp.mem_support_iff,Finset.mem_image]
  constructor
  · intro nz
    by_contra! no
    apply nz
    change (∑ i, Finsupp.single (f i) (k i)) v = 0
    simp only [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (no i (Finset.mem_univ i)))
  · rintro ⟨i,_,rfl⟩
    change (∑ j, Finsupp.single (f j) (k j)) (f i) ≠ 0
    simp only [Finsupp.finsetSum_apply]
    have bound := Finset.single_le_sum (f := fun j : I => Finsupp.single (f j) (k j) (f i))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [Finsupp.single_eq_same] at bound
    exact (lt_of_lt_of_le (pos i) bound).ne'

private theorem nonzero_sample_assignment {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I]
    [DecidableEq V] (k : I → ℕ) (m : V →₀ ℕ)
    (nonzero : (∏ i, MvPolynomial.psum V ℚ (k i)).coeff m ≠ 0) :
    ∃ f : I → V, (∑ i, Finsupp.single (f i) (k i))=m := by
  classical
  by_contra! absent
  apply nonzero
  rw [power_assignment_count]
  simp [absent]

private theorem equal_length_sample {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I]
    [DecidableEq V] (k : I → ℕ) (pos : ∀ i, 0<k i) (m : V →₀ ℕ)
    (nonzero : (∏ i, MvPolynomial.psum V ℚ (k i)).coeff m ≠ 0) (eq : m.support.card=Fintype.card I) :
    ∃ f : I → V, Function.Injective f ∧ m.support=Finset.univ.image f ∧ ∀ i, m (f i)=k i := by
  classical
  obtain ⟨f,id⟩ := nonzero_sample_assignment k m nonzero
  have supp : m.support=Finset.univ.image f := id ▸ assigned_support k pos f
  have card : (Finset.univ.image f).card = (Finset.univ : Finset I).card := by simpa only [←supp,Finset.card_univ] using eq
  have inj := (Finset.card_image_iff.mp card)
  have all : Function.Injective f := fun _ _ hf => inj (Finset.mem_univ _) (Finset.mem_univ _) hf
  refine ⟨f,all,supp,fun i => ?_⟩
  rw [←id,Finsupp.finsetSum_apply,Finset.sum_eq_single i]
  · exact Finsupp.single_eq_same
  · intro j _ ne
    exact Finsupp.single_eq_of_ne (Ne.symm (fun equal => ne (all equal)))
  · simp

private theorem sample_parts_values {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (k : I → ℕ) (m : V →₀ ℕ) (f : I → V) (inj : Function.Injective f)
    (supp : m.support = Finset.univ.image f) (val : ∀ i, m (f i)=k i) :
    m.support.val.map (fun v => m v) = Finset.univ.val.map k := by
  classical
  let emb : I ↪ V := ⟨f,inj⟩
  have h : m.support = Finset.univ.map emb := supp.trans (Finset.map_eq_image emb (Finset.univ : Finset I)).symm
  rw [h]
  change ((Finset.univ : Finset I).val.map f).map _ = _
  rw [Multiset.map_map]
  exact congrArg (fun g : I → ℕ => (Finset.univ : Finset I).val.map g) (funext val)

private theorem sample_decomposition (l : List ℕ) {d : ℕ} (hd : l.length ≤ d) :
    (Finsupp.equivFunOnFinite.symm fun v : Fin d => l[v.val]?.getD 0)
      = ∑ i : Fin l.length, Finsupp.single (Fin.castLE hd i) (l.get i) := by
  classical
  ext v
  change l[v.val]?.getD 0 = _
  rw [Finsupp.finsetSum_apply]
  by_cases hv : v.val < l.length
  · let i : Fin l.length := ⟨v.val,hv⟩
    have hit : Fin.castLE hd i = v := Fin.ext rfl
    rw [Finset.sum_eq_single i,hit,Finsupp.single_eq_same]
    · simp [i,hv,List.get_eq_getElem]
    · intro j _ hji
      exact Finsupp.single_eq_of_ne (fun eq => hji (Fin.ext (congrArg Fin.val eq).symm))
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [List.getElem?_eq_none (by omega : l.length ≤ v.val)]
    · intro i _
      apply Finsupp.single_eq_of_ne
      intro eq
      exact hv ((congrArg Fin.val eq).symm ▸ i.isLt)

private theorem sample_shape (l : List ℕ) {d : ℕ} (hd : l.length ≤ d)
    (pos : ∀ i : Fin l.length, 0 < l.get i) :
    let m := Finsupp.equivFunOnFinite.symm fun v : Fin d => l[v.val]?.getD 0
    m.support.card = l.length ∧ m.support.val.map (fun v => m v) = (l : Multiset ℕ) := by
  classical
  intro m
  let f : Fin l.length → Fin d := Fin.castLE hd
  have inj : Function.Injective f := fun _ _ he => Fin.ext (congrArg (fun v : Fin d => v.val) he)
  have decomp : m = ∑ i, Finsupp.single (f i) (l.get i) := sample_decomposition l hd
  have supp : m.support = Finset.univ.image f := decomp ▸ assigned_support l.get pos f
  refine ⟨?_,?_⟩
  · rw [supp,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  · have val : ∀ i, m (f i) = l.get i := by
      intro i
      change l[i.val]?.getD 0 = l.get i
      simp [i.isLt,List.get_eq_getElem]
    rw [sample_parts_values l.get m f inj supp val,Fin.univ_val_map,List.ofFn_get]

private theorem indexed_product {d : ℕ} (ρ : Nat.Partition d) :
    MvPolynomial.psumPart (Fin d) ℚ ρ =
      ∏ i : Fin (ρ.parts.sort (· ≥ ·)).length, MvPolynomial.psum (Fin d) ℚ ((ρ.parts.sort (· ≥ ·)).get i) := by
  classical
  rw [← Fin.prod_ofFn]
  simp only [List.get_eq_getElem,List.ofFn_getElem_eq_map]
  rw [MvPolynomial.psumPart]
  change (ρ.parts.map _).prod = (((ρ.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ).map _).prod
  rw [Multiset.sort_eq]

private noncomputable abbrev sampledMatrix (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=
  Matrix.of fun ρ κ => (MvPolynomial.psumPart (Fin d) ℚ ρ).coeff
    (Finsupp.equivFunOnFinite.symm fun i : Fin d => ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0)

private theorem partition_length {d : ℕ} (ρ : Nat.Partition d) : (ρ.parts.sort (· ≥ ·)).length ≤ d := by
  have positive_sum (m : Multiset ℕ) (pos : ∀ i ∈ m, 0 < i) : m.card ≤ m.sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons i t ih =>
      have hi := pos i (by simp)
      have ht := ih (fun j hj => pos j (by simp [hj]))
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  simpa only [Multiset.length_sort,ρ.parts_sum] using positive_sum ρ.parts (fun _ hi => ρ.parts_pos hi)

private theorem sorted_pos {d : ℕ} (ρ : Nat.Partition d) (i : Fin (ρ.parts.sort (· ≥ ·)).length) :
    0 < (ρ.parts.sort (· ≥ ·)).get i := by
  apply ρ.parts_pos
  exact (Multiset.mem_sort (r := (· ≥ ·))).mp (List.get_mem _ _)

private theorem entry_shape {d : ℕ} (ρ κ : Nat.Partition d) (ne : sampledMatrix d ρ κ ≠ 0) :
    κ.parts.card ≤ ρ.parts.card ∧ (κ.parts.card = ρ.parts.card → κ = ρ) := by
  classical
  let l := ρ.parts.sort (· ≥ ·)
  let t := κ.parts.sort (· ≥ ·)
  let m := Finsupp.equivFunOnFinite.symm fun i : Fin d => t[i.val]?.getD 0
  change (MvPolynomial.psumPart (Fin d) ℚ ρ).coeff m ≠ 0 at ne
  rw [indexed_product] at ne
  have shape := sample_shape t (partition_length κ) (sorted_pos κ)
  change m.support.card = t.length ∧ m.support.val.map (fun v => m v) = (t : Multiset ℕ) at shape
  obtain ⟨f,eq⟩ := nonzero_sample_assignment l.get m ne
  have supp : m.support = Finset.univ.image f := eq ▸ assigned_support l.get (sorted_pos ρ) f
  have le : t.length ≤ l.length := by
    rw [←shape.1,supp]
    simpa using (Finset.card_image_le (s := Finset.univ) (f := f))
  refine ⟨by simpa [t,l] using le,?_⟩
  intro equal
  have card : m.support.card = Fintype.card (Fin l.length) := by simpa [shape.1,t,l] using equal
  obtain ⟨g,inj,suppg,val⟩ := equal_length_sample l.get (sorted_pos ρ) m ne card
  have bags := sample_parts_values l.get m g inj suppg val
  rw [shape.2,Fin.univ_val_map,List.ofFn_get] at bags
  exact Nat.Partition.ext (by simpa [t,l] using bags)

private theorem entry_diagonal {d : ℕ} (ρ : Nat.Partition d) : 0 < sampledMatrix d ρ ρ := by
  classical
  let l := ρ.parts.sort (· ≥ ·)
  let m := Finsupp.equivFunOnFinite.symm fun i : Fin d => l[i.val]?.getD 0
  change 0 < (MvPolynomial.psumPart (Fin d) ℚ ρ).coeff m
  rw [indexed_product,power_assignment_count]
  apply Finset.sum_pos'
  · intro f _
    split <;> norm_num
  · refine ⟨Fin.castLE (partition_length ρ),Finset.mem_univ _,?_⟩
    rw [if_pos (sample_decomposition l (partition_length ρ)).symm]
    norm_num

/-- The samples are triangular by partition length and have positive diagonal. -/
theorem sampled_basis_det_ne_zero (d : ℕ) : (sampledMatrix d).det ≠ 0 := by
  classical
  intro hz
  obtain ⟨v,vnz,kernel⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  let S := Finset.univ.filter (fun ρ : Nat.Partition d => v ρ ≠ 0)
  have nonempty : S.Nonempty := by
    by_contra! empty
    apply vnz
    funext ρ
    by_contra hn
    have member : ρ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    simp [empty] at member
  obtain ⟨κ,hκ,maximal⟩ := S.exists_max_image (fun ρ => ρ.parts.card) nonempty
  have vk := (Finset.mem_filter.mp hκ).2
  have sum : ∑ ρ, v ρ * sampledMatrix d ρ κ = 0 := congrFun kernel κ
  rw [Finset.sum_eq_single κ] at sum
  · exact (mul_ne_zero vk (entry_diagonal κ).ne') sum
  · intro ρ _ distinct
    by_cases hv : v ρ = 0
    · simp [hv]
    · have bound := maximal ρ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)
      suffices sampledMatrix d ρ κ = 0 by simp [this]
      by_contra ha
      obtain ⟨le,eq⟩ := entry_shape ρ κ ha
      exact distinct (eq (le_antisymm le bound)).symm
  · simp

/-- Every principal Gram determinant at positive weights is positive. -/
theorem sampled_gram_det_pos (d : ℕ) (w : Nat.Partition d → ℚ) (hw : ∀ r, 0 < w r)
    {J : Type*} [Fintype J] [DecidableEq J] (ι : J → Nat.Partition d) (hi : Function.Injective ι) :
    0 < Matrix.det (fun i j : J => ∑ r, (sampledMatrix d)⁻¹ (ι i) r * (sampledMatrix d)⁻¹ (ι j) r * w r) := by
  classical
  let B := (sampledMatrix d)⁻¹
  let φ := Rat.castHom ℝ
  let T := φ.mapMatrix B
  let K : Matrix J J ℚ := fun i j => ∑ r, B (ι i) r * B (ι j) r * w r
  have bunit : IsUnit B := Matrix.isUnit_nonsing_inv_iff.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (sampled_basis_det_ne_zero d)))
  have tunit : IsUnit T := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [←φ.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp bunit).map φ
  have weights (r : Nat.Partition d) : 0 < φ (w r) := by
    change (0 : ℝ) < (w r : ℝ)
    exact_mod_cast hw r
  have pd := (Matrix.PosDef.diagonal weights).mul_mul_conjTranspose_same
    (B := T) (Matrix.vecMul_injective_iff_isUnit.mpr tunit)
  have hs := (pd.submatrix hi).det_pos
  have hmat : φ.mapMatrix K = (T * Matrix.diagonal (fun r => φ (w r)) * T.conjTranspose).submatrix ι ι := by
    ext i j
    change φ (∑ r, B (ι i) r * B (ι j) r * w r) = (T * Matrix.diagonal (fun r => φ (w r)) * T.conjTranspose) (ι i) (ι j)
    rw [Matrix.mul_apply]
    simp only [map_sum,map_mul,Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial]
    exact Finset.sum_congr rfl fun r _ => mul_right_comm _ _ _
  rw [←hmat,←φ.map_det] at hs
  change (0:ℝ) < (K.det:ℝ) at hs
  exact_mod_cast hs

theorem jack_residual_leading_pos {d : ℕ} (l : Nat.Partition d) (w : Nat.Partition d → ℚ)
    (hw : ∀ r, 0 < w r) :
    let A := sampledMatrix d
    let m := A⁻¹
    let g i j := ∑ r, m i r * m j r * w r
    let K : Matrix {i // StrictlyDominated i l} {i // StrictlyDominated i l} ℚ := fun i j => g i.val j.val
    let u r := K.det * m l r - ∑ i : {i // StrictlyDominated i l}, K.cramer (fun j => g j.val l) i * m i.val r
    (∑ r, u r * A r l) = K.det ∧ 0 < K.det ∧ 0 < ∑ r, w r * (u r)^2 := by
  classical
  intro A m g K u
  have mass (i : Nat.Partition d) : ∑ r, m i r * A r l = if i=l then 1 else 0 := by
    have eq := congrArg (fun N : Matrix (Nat.Partition d) (Nat.Partition d) ℚ => N i l)
      (A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr (sampled_basis_det_ne_zero d)))
    simpa only [Matrix.mul_apply,Matrix.one_apply] using eq
  have off (i : {i // StrictlyDominated i l}) : i.val ≠ l := i.property.1
  have lead : ∑ r, u r * A r l = K.det := by
    simp only [u,sub_mul,Finset.sum_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,mass]
    simp [off]
  have pos : 0 < K.det := sampled_gram_det_pos d w hw (fun i : {i // StrictlyDominated i l} => i.val) Subtype.val_injective
  have nz : ∃ r, u r ≠ 0 := by
    by_contra! vanish
    simp [vanish] at lead
    exact pos.ne' lead.symm
  obtain ⟨r,hr⟩ := nz
  exact ⟨lead,pos,Finset.sum_pos' (fun t _ => mul_nonneg (hw t).le (sq_nonneg _))
    ⟨r,Finset.mem_univ _,mul_pos (hw r) (sq_pos_of_ne_zero hr)⟩⟩

private theorem powerset_weight (v : Multiset ℕ) :
    let Z (p : Multiset ℕ) := ∏ i ∈ p.toFinset, i^(p.count i)*(p.count i).factorial
    ∀ r s : Multiset ℕ, r+s=v → v.powerset.count r * Z r * Z s = Z v := by
  classical
  intro Z
  have insertZ (j : ℕ) (u : Multiset ℕ) : Z (j ::ₘ u) = j*(u.count j+1)*Z u := centralizer_insert u j
  induction v using Multiset.induction_on with
  | empty =>
    intro r s eq
    obtain ⟨rfl,rfl⟩ := (add_eq_zero.mp eq)
    simp [Z]
  | @cons a v ih =>
    intro r s split
    have total := congrArg (Multiset.count a) split
    simp only [Multiset.count_add,Multiset.count_cons_self] at total
    have no_mark : v.powerset.count r * Z r * Z s = a * s.count a * Z v := by
      by_cases hs : a∈s
      · have smaller : r+s.erase a = v := (Multiset.cons_inj_right a).mp (by
          rw [←Multiset.add_cons,Multiset.cons_erase hs,split])
        have old := ih r (s.erase a) smaller
        have z : Z s = a*s.count a*Z (s.erase a) := by
          conv_lhs => rw [←Multiset.cons_erase hs]
          rw [insertZ,Multiset.count_erase_self,Nat.sub_add_cancel (Multiset.count_pos.mpr hs)]
        rw [z]
        linear_combination (a*s.count a)*old
      · have hn : r ∉ v.powerset := by
          intro h
          have le := Multiset.le_iff_count.mp (Multiset.mem_powerset.mp h) a
          have count := Multiset.count_eq_zero.mpr hs
          omega
        simp [Multiset.count_eq_zero.mpr hn,Multiset.count_eq_zero.mpr hs]
    have with_mark : (v.powerset.map (Multiset.cons a)).count r * Z r * Z s = a*r.count a*Z v := by
      by_cases hr : a∈r
      · have smaller : r.erase a+s=v := (Multiset.cons_inj_right a).mp (by
          rw [←Multiset.cons_add,Multiset.cons_erase hr,split])
        have old := ih (r.erase a) s smaller
        have z : Z r = a*r.count a*Z (r.erase a) := by
          conv_lhs => rw [←Multiset.cons_erase hr]
          rw [insertZ,Multiset.count_erase_self,Nat.sub_add_cancel (Multiset.count_pos.mpr hr)]
        have incl : r.erase a ∈ v.powerset := Multiset.mem_powerset.mpr (by rw [←smaller]; exact le_self_add)
        have eq := Multiset.count_map_eq_count (Multiset.cons a) v.powerset
          (fun _ _ _ _ h => (Multiset.cons_inj_right a).mp h) (r.erase a) incl
        rw [Multiset.cons_erase hr] at eq
        rw [eq,z]
        linear_combination (a*r.count a)*old
      · have miss : r ∉ v.powerset.map (Multiset.cons a) := by
          rintro h
          obtain ⟨u,_,rfl⟩ := Multiset.mem_map.mp h
          exact hr (Multiset.mem_cons_self ..)
        simp [Multiset.count_eq_zero.mpr miss,Multiset.count_eq_zero.mpr hr]
    rw [Multiset.powerset_cons,Multiset.count_add,add_mul,add_mul,no_mark,with_mark,insertZ]
    rw [←total]
    ring

private theorem subset_coefficient_count (v : Multiset ℕ) (e : ℕ) :
    ((v.map (fun n => 1+X^n : ℕ → ℚ[X])).prod).coeff e =
      (v.powerset.countP (fun r : Multiset ℕ => r.sum=e) : ℚ) := by
  classical
  induction v using Multiset.induction_on generalizing e with
  | empty =>
    by_cases he : e=0
    · subst e; simp [←Multiset.cons_zero,Multiset.countP_cons]
    · simp [Polynomial.coeff_one,←Multiset.cons_zero,he,Ne.symm he]
  | cons a v ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,add_mul,one_mul,Polynomial.coeff_add,
      Polynomial.coeff_X_pow_mul',Multiset.powerset_cons,Multiset.countP_add,
      Multiset.countP_map,←Multiset.countP_eq_card_filter,Multiset.sum_cons,Nat.cast_add,ih]
    congr 1
    by_cases le : a≤e
    · rw [if_pos le]
      apply congrArg (Nat.cast : ℕ → ℚ)
      exact Multiset.countP_congr rfl fun r _ => propext (show r.sum=e-a ↔ a+r.sum=e by omega)
    · rw [if_neg le]
      have eq : v.powerset.countP (fun r : Multiset ℕ => a+r.sum=e) =
          v.powerset.countP (fun _ => False) := Multiset.countP_congr rfl (fun r _ => by
        apply propext
        exact iff_false_intro (show a+r.sum≠e by omega))
      simp [eq]

private theorem selected_partition_count (v : Multiset ℕ) (pos : ∀ a∈v, 0<a) (e : ℕ) :
    ∑ r : Nat.Partition e, v.powerset.count r.parts =
      v.powerset.countP (fun s : Multiset ℕ => s.sum=e) := by
  classical
  have all (u : Multiset (Multiset ℕ)) (hu : ∀ s∈u, ∀ a∈s, 0<a) :
      ∑ r : Nat.Partition e, u.count r.parts = u.countP (fun s : Multiset ℕ => s.sum=e) := by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons s u ih =>
      have old := ih (fun v hv => hu v (Multiset.mem_cons_of_mem hv))
      have point (r : Nat.Partition e) : (s ::ₘ u).count r.parts =
          u.count r.parts + if r.parts=s then 1 else 0 := by
        by_cases h : r.parts=s <;> simp [h,Multiset.count_cons_of_ne]
      simp_rw [point]
      rw [Finset.sum_add_distrib,old]
      by_cases h : s.sum=e
      · let p : Nat.Partition e := ⟨s,fun {a} ha => hu s (by simp) a ha,h⟩
        have iff (r : Nat.Partition e) : r.parts=s ↔ r=p :=
          ⟨fun hr => Nat.Partition.ext hr,fun hr => hr ▸ rfl⟩
        simp [iff,Multiset.countP_cons_of_pos,h]
      · have neq (r : Nat.Partition e) : r.parts≠s := fun hr => h (hr ▸ r.parts_sum)
        simp [neq,Multiset.countP_cons_of_neg,h]
  exact all _ fun s hs a ha => pos a (Multiset.mem_of_le (Multiset.mem_powerset.mp hs) ha)

private theorem grouped_row_product (e f : ℕ) {q : ℚ} (hq : 0<q) (y : Nat.Partition (e+f) → ℚ) :
    let W {d : ℕ} (p : Nat.Partition d) := (q^p.parts.card*(centralizerFactor p : ℚ))⁻¹
    let join (r : Nat.Partition e) (s : Nat.Partition f) : Nat.Partition (e+f) :=
      ⟨r.parts+s.parts,fun h => (Multiset.mem_add.mp h).elim r.parts_pos s.parts_pos,
        by simp [Nat.Partition.parts_sum]⟩
    (∑ r, ∑ s, y (join r s)*W r*W s) =
      ∑ p : Nat.Partition (e+f), y p*W p*((p.parts.map (fun n => 1+X^n : ℕ → ℚ[X])).prod).coeff e := by
  classical
  intro W join
  have weight {d : ℕ} (p : Nat.Partition d) : (centralizerFactor p : ℚ) ≠ 0 := by
    have h : 0 < centralizerFactor p := Finset.prod_pos fun j hj =>
      mul_pos (pow_pos (p.parts_pos (Multiset.mem_toFinset.mp hj)) _) (Nat.factorial_pos _)
    exact_mod_cast h.ne'
  have split (r : Nat.Partition e) (s : Nat.Partition f) :
      W r*W s = ((join r s).parts.powerset.count r.parts : ℚ)*W (join r s) := by
    have nat : (join r s).parts.powerset.count r.parts*centralizerFactor r*centralizerFactor s =
        centralizerFactor (join r s) := powerset_weight _ r.parts s.parts rfl
    have cast : ((join r s).parts.powerset.count r.parts : ℚ)*(centralizerFactor r : ℚ)*
        (centralizerFactor s : ℚ) = (centralizerFactor (join r s) : ℚ) := by exact_mod_cast nat
    have card : (join r s).parts.card = r.parts.card+s.parts.card := Multiset.card_add ..
    simp only [W,card,pow_add]
    field_simp [hq.ne',weight]
    linear_combination -cast
  let F (p : Nat.Partition (e+f)) (r : Nat.Partition e) := y p*W p*(p.parts.powerset.count r.parts : ℚ)
  have point (r : Nat.Partition e) (s : Nat.Partition f) :
      y (join r s)*W r*W s = ∑ p, if p=join r s then F p r else 0 := by
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [mul_assoc,split]
    dsimp [F]; ring
  have collapse (p : Nat.Partition (e+f)) (r : Nat.Partition e) :
      (∑ s, if p=join r s then F p r else 0) = F p r := by
    by_cases incl : r.parts ≤ p.parts
    · have comp : (p.parts-r.parts)+r.parts=p.parts := tsub_add_cancel_of_le incl
      let u : Nat.Partition f := ⟨p.parts-r.parts,fun h => p.parts_pos (Multiset.mem_of_le tsub_le_self h),by
        have total := congrArg Multiset.sum comp
        simp only [Multiset.sum_add,Nat.Partition.parts_sum] at total
        omega⟩
      have iff (s : Nat.Partition f) : p=join r s ↔ u=s := by
        constructor
        · intro h
          apply Nat.Partition.ext
          change p.parts-r.parts=s.parts
          rw [h]; simp [join]
        · rintro rfl
          apply Nat.Partition.ext
          exact comp.symm.trans (add_comm ..)
      simp only [iff,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    · have count : p.parts.powerset.count r.parts=0 :=
        Multiset.count_eq_zero.mpr (fun h => incl (Multiset.mem_powerset.mp h))
      simp [F,count]
  simp_rw [point]
  calc
    _ = ∑ r : Nat.Partition e, ∑ p : Nat.Partition (e+f), ∑ s : Nat.Partition f,
          if p=join r s then F p r else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p : Nat.Partition (e+f), ∑ r : Nat.Partition e, ∑ s : Nat.Partition f,
          if p=join r s then F p r else 0 := Finset.sum_comm
    _ = _ := by
      simp_rw [collapse]
      apply Finset.sum_congr rfl
      intro p _
      simp only [F,←Finset.mul_sum]
      rw [←Nat.cast_sum,selected_partition_count p.parts (fun _ h => p.parts_pos h),
        subset_coefficient_count]

private theorem two_part_ceiling {d : ℕ} (p l : Nat.Partition d) (hp : p.parts.card=2)
    (hl : 3≤l.parts.card) : p≠l ∧ ¬StrictlyDominated p l := by
  refine ⟨fun eq => by rw [eq] at hp; omega,?_⟩
  intro h
  have bound := h.2 2
  let u := p.parts.sort (·≥·)
  let v := l.parts.sort (·≥·)
  have up : u.length=2 := by simpa [u] using hp
  have vp : 3≤v.length := by simpa [v] using hl
  have u_sum : u.sum=d := by rw [←Multiset.sum_coe,Multiset.sort_eq,p.parts_sum]
  have v_sum : v.sum=d := by rw [←Multiset.sum_coe,Multiset.sort_eq,l.parts_sum]
  change (u.take 2).sum≤(v.take 2).sum at bound
  rw [List.take_of_length_le up.le,u_sum] at bound
  have split : (v.take 2 ++ v.drop 2).sum = _ := List.sum_append
  rw [List.take_append_drop,v_sum] at split
  have len := List.length_drop (l:=v) (i:=2)
  cases tail : v.drop 2 with
  | nil => rw [tail] at len; simp at len; omega
  | cons a t =>
    have am : a∈v := List.mem_of_mem_drop (by rw [tail]; simp : a∈v.drop 2)
    have ap := l.parts_pos ((Multiset.mem_sort _).mp am)
    rw [tail,List.sum_cons] at split
    omega

/-- A product of one-row inputs vanishes outside the dominance upper set of (f,e) and has a strictly positive coefficient at (f,e). -/
theorem single_row_product_support (e f : ℕ) (he : 0<e) (hef : e≤f) {q : ℚ} (hq : 0<q)
    (l κ : Nat.Partition (e+f)) (hk : κ.parts=f ::ₘ {e}) (hdom : ¬StrictlyDominated κ l) :
    let A (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=
      Matrix.of fun ρ v => (MvPolynomial.psumPart (Fin d) ℚ ρ).coeff
        (Finsupp.equivFunOnFinite.symm fun i : Fin d => ((v.parts.sort (· ≥ ·))[i.val]?).getD 0)
    let m (d : ℕ) := (A d)⁻¹
    let w {d : ℕ} (p : Nat.Partition d) := q^p.parts.card*(centralizerFactor p : ℚ)
    let g {d : ℕ} (i j : Nat.Partition d) := ∑ r, m d i r*m d j r*w r
    let M {d : ℕ} (v : Nat.Partition d) :
        Matrix {i // StrictlyDominated i v} {i // StrictlyDominated i v} ℚ := fun i j => g i.val j.val
    let u {d : ℕ} (v r : Nat.Partition d) := (M v).det*m d v r -
      ∑ i : {i // StrictlyDominated i v}, (M v).cramer (fun j => g j.val v) i*m d i.val r
    let join (r : Nat.Partition e) (s : Nat.Partition f) : Nat.Partition (e+f) :=
      ⟨r.parts+s.parts,fun h => (Multiset.mem_add.mp h).elim r.parts_pos s.parts_pos,
        by simp [Nat.Partition.parts_sum]⟩
    let Z := ∑ r, ∑ s, u (Nat.Partition.indiscrete e) r*u (Nat.Partition.indiscrete f) s*
      u l (join r s)*w (join r s)
    0≤Z ∧ (l≠κ → Z=0) ∧ (l=κ → 0<Z) := by
  classical
  intro A m w g M u join Z
  have single (d : ℕ) (hd : 0<d) :
      ∃ c : ℚ, 0<c ∧ ∀ r, u (Nat.Partition.indiscrete d) r=c*(w r)⁻¹ := by
    obtain ⟨_,_,c,hc,weighted⟩ := final_column (A d) (Nat.Partition.indiscrete d)
      (@StrictlyDominated d) w (fun r => jack_weight_positive r hq) (single_power_coefficient hd)
      (fun _ h => partition_below_single hd h) (single_not_below hd)
    have normal (r) : u (Nat.Partition.indiscrete d) r = c*(w r)⁻¹ := by
      rw [←weighted r,mul_assoc,mul_inv_cancel₀ (jack_weight_positive r hq).ne',mul_one]
    have square := (jack_residual_leading_pos (Nat.Partition.indiscrete d) w (fun r => jack_weight_positive r hq)).2.2
    change 0 < ∑ r, w r * u (Nat.Partition.indiscrete d) r ^ 2 at square
    have cnz : c≠0 := by
      intro zero
      simp [normal,zero] at square
    exact ⟨c,lt_of_le_of_ne hc cnz.symm,normal⟩
  obtain ⟨a,ha,left⟩ := single e he
  obtain ⟨b,hb,right⟩ := single f (by omega)
  let y (p : Nat.Partition (e+f)) := u l p*w p
  have entry (r : Nat.Partition e) (s : Nat.Partition f) :
      u (Nat.Partition.indiscrete e) r*u (Nat.Partition.indiscrete f) s*u l (join r s)*w (join r s) =
        (a*b)*(y (join r s)*(w r)⁻¹*(w s)⁻¹) := by rw [left,right]; dsimp only [y]; ring
  have sample (p : Nat.Partition (e+f)) : A (e+f) p κ =
      ((p.parts.map (fun n => 1+X^n : ℕ → ℚ[X])).prod).coeff e :=
    two_row_sample (by omega) (by omega) κ p (by simpa using hk)
  have fact : Z = (a*b)* ∑ p, u l p*A (e+f) p κ := by
    dsimp only [Z]
    simp_rw [entry,←Finset.mul_sum]
    rw [grouped_row_product e f hq y]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    rw [sample]
    change (u l p*w p)*(w p)⁻¹*_ = _
    rw [mul_assoc (u l p),mul_inv_cancel₀ (jack_weight_positive p hq).ne',mul_one]
  rw [fact]
  refine ⟨mul_nonneg (mul_nonneg ha.le hb.le) ?_,(fun ne => ?_), (fun eq => ?_)⟩
  · exact column_moment (A (e+f)) l κ (@StrictlyDominated (e+f)) w
      (fun p => (jack_weight_positive p hq).le) hdom
  · have zero := absent_column_zero (A (e+f)) l κ (@StrictlyDominated (e+f)) w ne hdom
    change (∑ p, u l p*A (e+f) p κ)=0 at zero
    rw [zero,mul_zero]
  · subst κ
    have lead := jack_residual_leading_pos l w (fun p => jack_weight_positive p hq)
    have total : 0 < ∑ p, u l p * A (e+f) p l := lt_of_lt_of_eq lead.2.1 lead.1.symm
    exact mul_pos (mul_pos ha hb) total

/-- The one-row output is strictly positive exactly for two one-row inputs. -/
theorem single_row_output_exact {e f : ℕ} (he : 0<e) (hf : 0<f) (μ : Nat.Partition e)
    (ν : Nat.Partition f) {q : ℚ} (hq : 0<q) :
    let A (d : ℕ) := sampledMatrix d
    let w {d : ℕ} (p : Nat.Partition d) := q^p.parts.card*(centralizerFactor p : ℚ)
    let g {d : ℕ} (i j : Nat.Partition d) := ∑ r, (A d)⁻¹ i r*(A d)⁻¹ j r*w r
    let M {d : ℕ} (v : Nat.Partition d) :
        Matrix {i // StrictlyDominated i v} {i // StrictlyDominated i v} ℚ := fun i j => g i.val j.val
    let u {d : ℕ} (v r : Nat.Partition d) := (M v).det*(A d)⁻¹ v r -
      ∑ i : {i // StrictlyDominated i v}, (M v).cramer (fun j => g j.val v) i*(A d)⁻¹ i.val r
    let join (r : Nat.Partition e) (s : Nat.Partition f) : Nat.Partition (e+f) :=
      ⟨r.parts+s.parts,fun h => (Multiset.mem_add.mp h).elim r.parts_pos s.parts_pos,
        by simp [Nat.Partition.parts_sum]⟩
    let Z := ∑ r, ∑ s, u μ r * u ν s * u (Nat.Partition.indiscrete (e+f)) (join r s) * w (join r s)
    (μ=Nat.Partition.indiscrete e ∧ ν=Nat.Partition.indiscrete f → 0<Z) ∧
    (μ≠Nat.Partition.indiscrete e ∨ ν≠Nat.Partition.indiscrete f → Z=0) := by
  classical
  intro A w g M u join Z
  have row (d : ℕ) (hd : 0<d) :=
    final_column (A d) (Nat.Partition.indiscrete d) (@StrictlyDominated d) w
      (fun r => jack_weight_positive r hq) (single_power_coefficient hd)
      (fun _ h => partition_below_single hd h) (single_not_below hd)
  have total (d : ℕ) (hd : 0<d) : 0 < ∑ r, u (Nat.Partition.indiscrete d) r := by
    have h := jack_residual_leading_pos (Nat.Partition.indiscrete d) w (fun r => jack_weight_positive r hq)
    have col (r) : A d r (Nat.Partition.indiscrete d)=1 := single_power_coefficient hd r
    have p : 0 < ∑ r, u (Nat.Partition.indiscrete d) r * A d r (Nat.Partition.indiscrete d) :=
      lt_of_lt_of_eq h.2.1 h.1.symm
    simpa only [col,mul_one] using p
  obtain ⟨_,_,c,hc,weight⟩ := row (e+f) (by omega)
  change ∀ r, u (Nat.Partition.indiscrete (e+f)) r*w r=c at weight
  have cpos : 0<c := by
    apply lt_of_le_of_ne hc
    intro eq
    have vanish (r) : u (Nat.Partition.indiscrete (e+f)) r=0 :=
      (mul_eq_zero.mp ((weight r).trans eq.symm)).resolve_right (jack_weight_positive r hq).ne'
    have positive := total (e+f) (by omega)
    simp [vanish] at positive
  have fact : Z = (∑ r, u μ r)*(∑ s, u ν s)*c := by
    dsimp only [Z]
    simp_rw [mul_assoc (u μ _ * u ν _), weight]
    simp only [←Finset.sum_mul,←Finset.mul_sum]
  rw [fact]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact mul_pos (mul_pos (total e he) (total f hf)) cpos
  · rintro (a|b)
    · have zero : ∑ r, u μ r = 0 := (row e he).2.1 μ a
      rw [zero,zero_mul,zero_mul]
    · have zero : ∑ s, u ν s = 0 := (row f hf).2.1 ν b
      rw [zero,mul_zero,zero_mul]

/-- The expected number of fixed points under the Ewens weights is strictly
subadditive for positive degrees. This supplies the sign of a hook projection
when both inputs are one-row shapes. -/
private theorem strict_fixed_point_gap {t : ℚ} (ht : 0<t) {e f : ℕ} (he : 0<e) (hf : 0<f) :
    let E (n : ℕ) := (n:ℚ)*t/(t+((n-1:ℕ):ℚ))
    E (e+f) < E e + E f := by
  intro E
  have bound (k d : ℕ) (hk : 0<k) (hkd : k<d) :
      (k:ℚ)*t/(t+((d-1:ℕ):ℚ)) < E k := by
    apply div_lt_div_of_pos_left (mul_pos (Nat.cast_pos.mpr hk) ht) (by positivity)
    exact add_lt_add_right (Nat.cast_lt.mpr (by omega : k-1<d-1)) t
  calc
    E (e+f) = (e:ℚ)*t/(t+((e+f-1:ℕ):ℚ)) + (f:ℚ)*t/(t+((e+f-1:ℕ):ℚ)) := by
      simp only [E,Nat.cast_add]; ring
    _ < E e + E f := add_lt_add (bound e _ he (by omega)) (bound f _ hf (by omega))


private theorem strict_affine_slope {I : Type*} [Fintype I] (u w k : I → ℚ)
    (a b : ℚ) (mass : ∑ i, u i = 0) (moment : 0 < ∑ i, u i * k i)
    (norm : 0 < ∑ i, w i * u i ^ 2) (affine : ∀ i, u i * w i = a + k i * b) : 0 < b := by
  have point (i) : w i * u i ^ 2 = u i * a + (u i * k i) * b := by
    calc
      _ = u i * (u i * w i) := by ring
      _ = _ := by rw [affine]; ring
  simp_rw [point] at norm
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,mass,zero_mul,zero_add] at norm
  exact pos_of_mul_pos_right norm moment.le


private abbrev wt (q : ℚ) {d : ℕ} (r : Nat.Partition d) := q^r.parts.card * (centralizerFactor r : ℚ)
private noncomputable abbrev gram (q : ℚ) {d : ℕ} (i j : Nat.Partition d) :=
  ∑ r, (sampledMatrix d)⁻¹ i r * (sampledMatrix d)⁻¹ j r * wt q r
private noncomputable abbrev minor (q : ℚ) {d : ℕ} (l : Nat.Partition d) :
    Matrix {i // StrictlyDominated i l} {i // StrictlyDominated i l} ℚ :=
  fun i j => gram q i.val j.val
private noncomputable abbrev residual (q : ℚ) {d : ℕ} (l r : Nat.Partition d) :=
  (minor q l).det * (sampledMatrix d)⁻¹ l r -
    ∑ i : {i // StrictlyDominated i l}, (minor q l).cramer (fun j => gram q j.val l) i * (sampledMatrix d)⁻¹ i.val r
private noncomputable abbrev fixMean (t : ℚ) (d : ℕ) := (d:ℚ)*t/(t+((d-1:ℕ):ℚ))
private abbrev hookParts {d : ℕ} (l : Nat.Partition d) := l.parts=(d-1) ::ₘ {1}
private noncomputable abbrev mass (q : ℚ) {d : ℕ} (l : Nat.Partition d) := ∑ r, residual q l r
private noncomputable abbrev momentOne (q : ℚ) {d : ℕ} (l : Nat.Partition d) := ∑ r, residual q l r * (r.parts.count 1 : ℚ)

private theorem top_statistics {q : ℚ} (hq : 0<q) {d : ℕ} (hd : 0<d) :
    0 < mass q (Nat.Partition.indiscrete d) ∧
    momentOne q (Nat.Partition.indiscrete d) = mass q (Nat.Partition.indiscrete d)*fixMean q⁻¹ d ∧
    ∀ i : Nat.Partition d, i ≠ Nat.Partition.indiscrete d → mass q i = 0 := by
  let z := Nat.Partition.indiscrete d
  have h := jack_residual_leading_pos z (wt q) (fun r => jack_weight_positive r hq)
  have pos : 0 < ∑ r, residual q z r*sampledMatrix d r z := lt_of_lt_of_eq h.2.1 h.1.symm
  have ones (r) : sampledMatrix d r z = 1 := single_power_coefficient hd r
  obtain ⟨_,zero,c,_,weights⟩ := final_column (sampledMatrix d) z (@StrictlyDominated d)
    (wt q) (fun r => jack_weight_positive r hq) ones (fun _ h => partition_below_single hd h) (single_not_below hd)
  refine ⟨by simpa only [ones,mul_one] using pos,?_,zero⟩
  exact constant_weighted_mean (residual q z) (wt q) (fun r => (r.parts.count 1 : ℚ)) (fixMean q⁻¹ d) c
    (fun r => (jack_weight_positive r hq).ne') weights ((fixed_part_mean hq).2.1 d hd)

private theorem hook_not_top {d : ℕ} (hd : 2≤d) (l : Nat.Partition d) (hl : hookParts l) :
    l ≠ Nat.Partition.indiscrete d := by
  intro eq
  have h := congrArg Multiset.card hl
  rw [eq,Nat.Partition.indiscrete_parts (by omega : d≠0)] at h
  simp at h

private theorem first_moment_pos {q : ℚ} (hq : 0<q) {d : ℕ} (hd : 2≤d)
    (l : Nat.Partition d) (hl : hookParts l) : 0 < momentOne q l := by
  have h := jack_residual_leading_pos l (wt q) (fun r => jack_weight_positive r hq)
  have pos : 0 < ∑ r, residual q l r*sampledMatrix d r l := lt_of_lt_of_eq h.2.1 h.1.symm
  have col (r) : sampledMatrix d r l = (r.parts.count 1 : ℚ) := second_power_coefficient hd l hl r
  simpa only [col] using pos

private theorem first_moment_zero {q : ℚ} {d : ℕ} (hd : 0<d) (l : Nat.Partition d)
    (nt : l≠Nat.Partition.indiscrete d) (nh : ¬hookParts l) : momentOne q l = 0 := by
  have h2 : 2≤d := by
    by_contra! small
    have eq : d=1 := by omega
    subst d
    exact nt (Subsingleton.elim _ _)
  let k : Nat.Partition d := ⟨(d-1) ::ₘ {1},fun h => by
    simp only [Multiset.mem_cons,Multiset.mem_singleton] at h; rcases h with rfl|rfl <;> omega,
    by simp; omega⟩
  have ne : l ≠ k := fun eq => nh (eq ▸ rfl)
  have zero := absent_column_zero (sampledMatrix d) l k (@StrictlyDominated d) (wt q) ne (second_not_below h2 k rfl l nt)
  have col (r) : sampledMatrix d r k = (r.parts.count 1 : ℚ) := second_power_coefficient h2 k rfl r
  change (∑ r, residual q l r*sampledMatrix d r k)=0 at zero
  simpa only [col] using zero

private theorem centered_hook {q : ℚ} (hq : 0<q) {d : ℕ} (hd : 2≤d)
    (l : Nat.Partition d) (hl : hookParts l) :
    ∃ a b : ℚ, 0<b ∧ a+fixMean q⁻¹ d*b=0 ∧ ∀ r, residual q l r*wt q r=a+(r.parts.count 1 : ℚ)*b := by
  have nt := hook_not_top hd l hl
  obtain ⟨a,b,exp⟩ := two_columns (sampledMatrix d) (Nat.Partition.indiscrete d) l nt
    (@StrictlyDominated d) (wt q) (below_second hd l hl)
  have affine (r : Nat.Partition d) : residual q l r*wt q r=a+(r.parts.count 1 : ℚ)*b := by
    have one : sampledMatrix d r (Nat.Partition.indiscrete d)=1 := single_power_coefficient (by omega) r
    have val : sampledMatrix d r l=(r.parts.count 1 : ℚ) := second_power_coefficient hd l hl r
    simpa only [one,val,one_mul] using exp r
  have zero := (top_statistics hq (by omega : 0<d)).2.2 l nt
  have norm := (jack_residual_leading_pos l (wt q) (fun r => jack_weight_positive r hq)).2.2
  have bpos := strict_affine_slope (residual q l) (wt q) (fun r => (r.parts.count 1 : ℚ)) a b zero
    (first_moment_pos hq hd l hl) norm affine
  have center := affine_zero_mean (residual q l) (wt q) (fun r => (r.parts.count 1 : ℚ)) (fixMean q⁻¹ d) a b
    (fun r => (jack_weight_positive r hq).ne') ((fixed_part_mean hq).1 d) affine zero ((fixed_part_mean hq).2.1 d (by omega))
  exact ⟨a,b,bpos,center,affine⟩


/-- For hook output the sign is strict precisely for a pair of one-row
inputs or for a one-row input paired with a hook. The other pairs vanish. -/
theorem hook_output_exact {q : ℚ} (hq : 0<q) {e f : ℕ} (he : 0<e) (hf : 0<f)
    (μ : Nat.Partition e) (ν : Nat.Partition f) (l : Nat.Partition (e+f)) (hl : hookParts l) :
    let join (r : Nat.Partition e) (s : Nat.Partition f) : Nat.Partition (e+f) :=
      ⟨r.parts+s.parts,fun h => (Multiset.mem_add.mp h).elim r.parts_pos s.parts_pos,by simp [Nat.Partition.parts_sum]⟩
    let Z := ∑ r, ∑ s, residual q μ r * residual q ν s * residual q l (join r s) * wt q (join r s)
    let good := (μ=Nat.Partition.indiscrete e ∧ ν=Nat.Partition.indiscrete f) ∨
      (μ=Nat.Partition.indiscrete e ∧ hookParts ν) ∨ (hookParts μ ∧ ν=Nat.Partition.indiscrete f)
    (good → 0<Z) ∧ (¬good → Z=0) := by
  classical
  intro join Z good
  obtain ⟨a,b,bpos,center,aff⟩ := centered_hook hq (by omega) l hl
  have expand : Z=mass q μ*mass q ν*a + (momentOne q μ*mass q ν + mass q μ*momentOne q ν)*b := by
    have point (r : Nat.Partition e) (s : Nat.Partition f) :
        residual q μ r * residual q ν s * residual q l (join r s) * wt q (join r s) =
        residual q μ r * residual q ν s * (a + ((r.parts.count 1 : ℚ)+(s.parts.count 1 : ℚ))*b) := by
      rw [mul_assoc (residual q μ r * residual q ν s),aff]
      simp only [join,Multiset.count_add,Nat.cast_add]
    dsimp only [Z]
    simp_rw [point]
    exact affine_convolution _ _ _ _ _ _
  rw [expand]
  by_cases mt : μ=Nat.Partition.indiscrete e <;> by_cases nt : ν=Nat.Partition.indiscrete f
  · subst μ; subst ν
    have m := top_statistics hq he
    have n := top_statistics hq hf
    have gap := strict_fixed_point_gap (inv_pos.mpr hq) he hf
    change fixMean q⁻¹ (e+f) < fixMean q⁻¹ e + fixMean q⁻¹ f at gap
    have scalar : 0 < a + (fixMean q⁻¹ e + fixMean q⁻¹ f)*b := by
      linarith only [center,mul_lt_mul_of_pos_right gap bpos]
    rw [m.2.1,n.2.1]
    constructor
    · intro _
      calc
        0 < mass q (Nat.Partition.indiscrete e)*mass q (Nat.Partition.indiscrete f)*
            (a+(fixMean q⁻¹ e+fixMean q⁻¹ f)*b) := mul_pos (mul_pos m.1 n.1) scalar
        _ = _ := by ring
    · intro no
      exact (no (Or.inl ⟨rfl,rfl⟩)).elim
  · subst μ
    have zero := (top_statistics hq hf).2.2 ν nt
    rw [zero,mul_zero,zero_mul,mul_zero,zero_add,zero_add]
    by_cases nh : hookParts ν
    · have h2 : 2≤f := by
        by_contra! small
        have eq : f=1 := by omega
        subst f
        exact nt (Subsingleton.elim _ _)
      exact ⟨fun _ => mul_pos (mul_pos (top_statistics hq he).1 (first_moment_pos hq h2 ν nh)) bpos,
        fun no => (no (Or.inr (Or.inl ⟨rfl,nh⟩))).elim⟩
    · rw [first_moment_zero hf ν nt nh,mul_zero,zero_mul]
      refine ⟨fun h => ?_,fun _ => rfl⟩
      rcases h with h|h|h <;> first | exact (nt h.2).elim | exact (nh h.2).elim
  · subst ν
    have zero := (top_statistics hq he).2.2 μ mt
    rw [zero,zero_mul,zero_mul,zero_mul,add_zero,zero_add]
    by_cases mh : hookParts μ
    · have h2 : 2≤e := by
        by_contra! small
        have eq : e=1 := by omega
        subst e
        exact mt (Subsingleton.elim _ _)
      exact ⟨fun _ => mul_pos (mul_pos (first_moment_pos hq h2 μ mh) (top_statistics hq hf).1) bpos,
        fun no => (no (Or.inr (Or.inr ⟨mh,rfl⟩))).elim⟩
    · rw [first_moment_zero he μ mt mh,zero_mul,zero_mul]
      refine ⟨fun h => ?_,fun _ => rfl⟩
      rcases h with h|h|h <;> first | exact (mt h.1).elim | exact (mh h.1).elim
  · rw [(top_statistics hq he).2.2 μ mt,(top_statistics hq hf).2.2 ν nt]
    simp only [mul_zero,zero_mul,add_zero]
    refine ⟨fun h => ?_,fun _ => trivial⟩
    rcases h with h|h|h <;> first | exact (mt h.1).elim | exact (nt h.2).elim

private theorem marked_polynomial {σ : Type*} [Fintype σ] (n j : ℕ) (hj : 0<j)
    (L : Multiset ℕ → MvPolynomial σ ℚ) :
    (∑ p : Nat.Partition (n+j), MvPolynomial.C (((j * p.parts.count j : ℕ) : ℚ) * (centralizerFactor p : ℚ)⁻¹) * L (p.parts.erase j)) =
      ∑ p : Nat.Partition n, MvPolynomial.C ((centralizerFactor p : ℚ)⁻¹) * L p.parts := by
  classical
  ext m
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul]
  have h := marked_weighted_sum (q:=1) (by norm_num) n j hj (fun s => (L s).coeff m)
  simpa only [one_pow,one_mul,inv_one] using h

private noncomputable abbrev cycleSeries {σ : Type*} [Fintype σ] (P : ℕ → MvPolynomial σ ℚ) (n : ℕ) :=
  ∑ p : Nat.Partition n, MvPolynomial.C ((centralizerFactor p : ℚ)⁻¹) * (p.parts.map P).prod

private theorem series_recurrence {σ : Type*} [Fintype σ] (P : ℕ → MvPolynomial σ ℚ) (d : ℕ) :
    (d : MvPolynomial σ ℚ)*cycleSeries P d = ∑ k ∈ Finset.range d, cycleSeries P k * P (d-k) := by
  classical
  let term (p : Nat.Partition d) := MvPolynomial.C ((centralizerFactor p : ℚ)⁻¹) * (p.parts.map P).prod
  have degree (p : Nat.Partition d) : (d : MvPolynomial σ ℚ) =
      ∑ k ∈ Finset.range d, (((d-k)*p.parts.count (d-k) : ℕ) : MvPolynomial σ ℚ) := by
    have hs := sum_size_counts d p.parts (fun a ha => ⟨p.parts_pos ha,(Multiset.le_sum_of_mem ha).trans_eq p.parts_sum⟩)
    rw [p.parts_sum] at hs
    exact_mod_cast hs.symm
  have step (k j : ℕ) (hj : 0<j) :
      (∑ p : Nat.Partition (k+j), (((j*p.parts.count j : ℕ) : MvPolynomial σ ℚ)) *
        (MvPolynomial.C ((centralizerFactor p : ℚ)⁻¹) * (p.parts.map P).prod)) = cycleSeries P k * P j := by
    rw [cycleSeries,Finset.sum_mul]
    let L (s : Multiset ℕ) := (s.map P).prod * P j
    have mark := marked_polynomial k j hj L
    calc
      _ = ∑ p : Nat.Partition (k+j), MvPolynomial.C (((j*p.parts.count j:ℕ):ℚ) * (centralizerFactor p:ℚ)⁻¹) * L (p.parts.erase j) := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases h : j∈p.parts
        · have cp := congrArg (fun a : Multiset ℕ => (a.map P).prod) (Multiset.cons_erase h)
          simp only [Multiset.map_cons,Multiset.prod_cons] at cp
          rw [←cp,map_mul]
          simp only [L,map_natCast]; ring
        · simp [Multiset.count_eq_zero.mpr h]
      _ = _ := mark.trans (Finset.sum_congr rfl fun _ _ => by dsimp [L]; ring)
  change (d : MvPolynomial σ ℚ)*(∑ p, term p)=_
  rw [Finset.mul_sum]
  calc
    _ = ∑ p, ∑ k ∈ Finset.range d, (((d-k)*p.parts.count (d-k):ℕ):MvPolynomial σ ℚ)*term p :=
      Finset.sum_congr rfl fun p _ => by rw [←Finset.sum_mul,←degree]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      have bound := Finset.mem_range.mp hk
      generalize hx : d-k = j
      have eq : d = k+j := by omega
      subst d
      exact step k j (by omega)


private theorem elementary_cycle_formula {σ : Type*} [Fintype σ] (d : ℕ) :
    cycleSeries (fun j => -MvPolynomial.psum σ ℚ j) d =
      (-1)^d * MvPolynomial.esymm σ ℚ d := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases Nat.eq_zero_or_pos d with rfl|pos
    · simp [cycleSeries,centralizerFactor,MvPolynomial.esymm_zero]
    · let E (k : ℕ) := MvPolynomial.esymm σ ℚ k
      let P (k : ℕ) := MvPolynomial.psum σ ℚ k
      have N := MvPolynomial.mul_esymm_eq_sum σ ℚ d
      rw [Finset.sum_filter,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ] at N
      simp only [lt_irrefl,if_false,add_zero] at N
      have sum : (∑ k ∈ Finset.range d, if k<d then (-1)^k * E k * P (d-k) else 0) =
          ∑ k ∈ Finset.range d, (-1)^k * E k * P (d-k) :=
        Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.mp hk)
      change (d : MvPolynomial σ ℚ) * E d = (-1)^(d+1) * ∑ k ∈ Finset.range d,
        (if k<d then (-1)^k * E k * P (d-k) else 0) at N
      rw [sum] at N
      have eq := series_recurrence (fun j => -P j) d
      have terms (k) (hk : k∈Finset.range d) :
          cycleSeries (fun j => -P j) k * -P (d-k) = -((-1)^k * E k * P (d-k)) := by
        rw [ih k (Finset.mem_range.mp hk),mul_neg]
      rw [Finset.sum_congr rfl terms,Finset.sum_neg_distrib] at eq
      have signs : (-1 : MvPolynomial σ ℚ)^d * (-1)^(d+1) = -1 := by
        rw [pow_succ,←mul_assoc,←mul_pow]
        simp
      apply mul_left_cancel₀ (show (d : MvPolynomial σ ℚ)≠0 by exact_mod_cast pos.ne')
      change (d : MvPolynomial σ ℚ)*cycleSeries (fun j => -P j) d = (d : MvPolynomial σ ℚ)*((-1)^d * E d)
      rw [eq,mul_left_comm (d : MvPolynomial σ ℚ),N,←mul_assoc,signs,neg_one_mul]

private abbrev allOnes (d : ℕ) : Nat.Partition d :=
  ⟨Multiset.replicate d 1,fun h => by
    have eq := Multiset.eq_of_mem_replicate h
    omega,by simp⟩

private theorem sorted_ones (d : ℕ) : (Multiset.replicate d 1).sort (·≥·) = List.replicate d 1 := by
  apply List.ext_getElem
  · simp
  · intro j hj _
    have mem := List.getElem_mem hj
    have eq := Multiset.eq_of_mem_replicate ((Multiset.mem_sort (·≥·)).mp mem)
    simpa using eq

private theorem column_below {d : ℕ} (l : Nat.Partition d) (ne : allOnes d ≠ l) :
    StrictlyDominated (allOnes d) l := by
  refine ⟨ne,fun k => ?_⟩
  let s := l.parts.sort (· ≥ ·)
  have sums : s.sum = d := by rw [←Multiset.sum_coe,Multiset.sort_eq,l.parts_sum]
  have pos (a) (ha : a∈s) : 0<a := l.parts_pos ((Multiset.mem_sort _).mp ha)
  have len (t : List ℕ) (ht : ∀ a∈t, 0<a) : t.length ≤ t.sum := by
    induction t with
    | nil => simp
    | cons a t ih =>
      have h1 := ht a (by simp)
      have h2 := ih (fun j hj => ht j (by simp [hj]))
      simp only [List.sum_cons,List.length_cons]; omega
  have left : (allOnes d).parts.sort (·≥·) = List.replicate d 1 := by
    exact sorted_ones d
  rw [left]
  change ((List.replicate d 1).take k).sum ≤ (s.take k).sum
  by_cases hk : s.length ≤ k
  · rw [List.take_of_length_le hk,sums]
    simp [List.take_replicate]
  · have le := len (s.take k) (fun a ha => pos a (List.mem_of_mem_take ha))
    simp only [List.length_take,Nat.min_eq_left (by omega : k ≤ s.length)] at le
    have long : s.length≤d := partition_length l
    have kd : k≤d := by omega
    rw [List.take_replicate,List.sum_replicate]
    simpa [Nat.min_eq_left kd,Nat.min_eq_right kd] using le

private theorem column_no_lower {d : ℕ} (i : Nat.Partition d) : ¬StrictlyDominated i (allOnes d) := by
  rintro ⟨ne,dom⟩
  obtain ⟨_,reverse⟩ := column_below i ne.symm
  have lengths (k : ℕ) := le_antisymm (dom k) (reverse k)
  let s := i.parts.sort (·≥·)
  have each (k) (hk : k<s.length) : s[k]=1 := by
    have pre := lengths k
    have post := lengths (k+1)
    have long : s.length≤d := partition_length i
    change (s.take k).sum = (((Multiset.replicate d 1).sort (·≥·)).take k).sum at pre
    change (s.take (k+1)).sum = (((Multiset.replicate d 1).sort (·≥·)).take (k+1)).sum at post
    rw [sorted_ones,List.take_replicate,List.sum_replicate] at pre
    simp [Nat.min_eq_left (by omega : k≤d)] at pre
    rw [sorted_ones,List.take_replicate,List.sum_replicate] at post
    simp [Nat.min_eq_left (by omega : k+1≤d)] at post
    rw [List.take_succ_eq_append_getElem hk,List.sum_append,List.sum_singleton,pre] at post
    omega
  have all : s=List.replicate s.length 1 := List.ext_getElem (by simp) (by intro k hk _; simpa using each k hk)
  have total : s.sum=d := by rw [←Multiset.sum_coe,Multiset.sort_eq,i.parts_sum]
  have length : s.length=d := by
    calc s.length = (List.replicate s.length 1).sum := by simp
         _ = s.sum := congrArg List.sum all.symm
         _ = d := total
  apply ne
  apply Nat.Partition.ext
  calc
    i.parts = (s : Multiset ℕ) := (Multiset.sort_eq _ _).symm
    _ = Multiset.replicate d 1 := by rw [all,length]; rfl


private theorem signed_cycles {σ : Type*} [Fintype σ] (s : Multiset ℕ) :
    (s.map (fun j => -MvPolynomial.psum σ ℚ j)).prod =
    (-1)^s.card * (s.map (MvPolynomial.psum σ ℚ)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,ih,pow_succ]
    ring

private noncomputable abbrev Eweight {d:ℕ} (p : Nat.Partition d) : ℚ :=
  (-1)^d * (-1)^p.parts.card * (centralizerFactor p : ℚ)⁻¹

private theorem elementary_row_expansion {σ : Type*} [Fintype σ] (d : ℕ) :
    ∑ p : Nat.Partition d, MvPolynomial.C (Eweight p) * MvPolynomial.psumPart σ ℚ p = MvPolynomial.esymm σ ℚ d := by
  have formula := elementary_cycle_formula (σ:=σ) d
  have point (p : Nat.Partition d) :
      MvPolynomial.C (Eweight p) * MvPolynomial.psumPart σ ℚ p =
        (-1)^d * (MvPolynomial.C ((centralizerFactor p:ℚ)⁻¹) * (p.parts.map (fun j => -MvPolynomial.psum σ ℚ j)).prod) := by
    simp only [Eweight,map_mul,map_pow,map_neg,map_one,signed_cycles,MvPolynomial.psumPart]; ring
  simp_rw [point]
  rw [←Finset.mul_sum]
  change (-1)^d * cycleSeries (fun j => -MvPolynomial.psum σ ℚ j) d = _
  rw [formula,←mul_assoc,←mul_pow]
  simp

private theorem esymm_full {d : ℕ} :
    MvPolynomial.esymm (Fin d) ℚ d = MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun _ : Fin d => 1) 1 := by
  rw [MvPolynomial.esymm_eq_sum_monomial]
  have pow : (Finset.univ : Finset (Fin d)).powersetCard d = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin d))
  rw [pow,Finset.sum_singleton]
  apply congrArg (fun s : Fin d →₀ ℕ => MvPolynomial.monomial s (1:ℚ))
  ext v
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single v]
  · simp
  · intro j _ ne
    exact Finsupp.single_eq_of_ne ne.symm
  · simp

private theorem esymm_sample {d : ℕ} (l : Nat.Partition d) :
    (MvPolynomial.esymm (Fin d) ℚ d).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin d => ((l.parts.sort (·≥·))[i.val]?).getD 0) =
      if l=allOnes d then 1 else 0 := by
  classical
  rw [esymm_full,MvPolynomial.coeff_monomial]
  let m := Finsupp.equivFunOnFinite.symm fun i : Fin d => ((l.parts.sort (·≥·))[i.val]?).getD 0
  let u := Finsupp.equivFunOnFinite.symm fun _ : Fin d => 1
  have eq : m=u ↔ l=allOnes d := by
    constructor
    · intro same
      have shape := (sample_shape (l.parts.sort (·≥·)) (partition_length l) (sorted_pos l)).2
      change m.support.val.map (fun v => m v) = _ at shape
      rw [same] at shape
      have support : u.support=Finset.univ := by ext i; simp [u]
      rw [support] at shape
      apply Nat.Partition.ext
      change l.parts = Multiset.replicate d 1
      simpa [u] using shape.symm
    · rintro rfl
      ext i
      change (((Multiset.replicate d 1).sort (·≥·))[i.val]?).getD 0 = 1
      simp [sorted_ones,i.isLt]
  change (if u=m then 1 else 0) = _
  by_cases same : l=allOnes d
  · simp [same,(eq.mpr same).symm]
  · have off : u≠m := fun h => same (eq.mp h.symm)
    simp [same,off]

private theorem inverse_column_row {d : ℕ} (p : Nat.Partition d) :
    (sampledMatrix d)⁻¹ (allOnes d) p = Eweight p := by
  classical
  let A := sampledMatrix d
  have values : Eweight ᵥ* A = Pi.single (allOnes d) 1 := by
    funext l
    have spec := congrArg (fun P : MvPolynomial (Fin d) ℚ => P.coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin d => ((l.parts.sort (·≥·))[i.val]?).getD 0))
      (elementary_row_expansion (σ:=Fin d) d)
    simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,esymm_sample] at spec
    change ∑ r, Eweight r * A r l = _
    change (∑ r, Eweight r * A r l) = (if l=allOnes d then 1 else 0) at spec
    refine spec.trans ?_
    by_cases h : l = allOnes d <;> simp [h]
  have inv := isUnit_iff_ne_zero.mpr (sampled_basis_det_ne_zero d)
  have back : (Eweight ᵥ* A) ᵥ* A⁻¹ = Eweight := by
    rw [Matrix.vecMul_vecMul,A.mul_nonsing_inv inv,Matrix.vecMul_one]
  rw [values,Matrix.single_vecMul] at back
  simp only [one_smul] at back
  exact congrFun back p

private theorem column_residual (q : ℚ) {d : ℕ} (r : Nat.Partition d) :
    residual q (allOnes d) r = Eweight r := by
  let _ : IsEmpty {i // StrictlyDominated i (allOnes d)} := ⟨fun i => column_no_lower i.val i.property⟩
  simpa only [residual,Matrix.det_isEmpty,one_mul,Finset.univ_eq_empty,Finset.sum_empty,sub_zero] using
    inverse_column_row r

private noncomputable abbrev char (q : ℚ) {d : ℕ} (r : Nat.Partition d) := (-1 : ℚ)^d * (-q)^r.parts.card
private theorem weighted_column {q : ℚ} {d : ℕ} (r : Nat.Partition d) :
    residual q (allOnes d) r * wt q r = char q r := by
  rw [column_residual]
  have nonzero : (centralizerFactor r : ℚ) ≠ 0 := by exact_mod_cast (centralizer_positive r).ne'
  simp only [Eweight,wt,char,neg_eq_neg_one_mul q,mul_pow]
  field_simp

private theorem column_functional {q : ℚ} (hq : 0<q) {d : ℕ} (l : Nat.Partition d) :
    (l=allOnes d → 0 < ∑ r, residual q l r * char q r) ∧
    (l≠allOnes d → (∑ r, residual q l r * char q r)=0) := by
  constructor
  · rintro rfl
    simp_rw [←weighted_column (q:=q)]
    have each (r : Nat.Partition d) : 0 < residual q (allOnes d) r * (residual q (allOnes d) r * wt q r) := by
      have zpos : (0:ℚ) < centralizerFactor r := by exact_mod_cast centralizer_positive r
      have nz : residual q (allOnes d) r≠0 := by rw [column_residual]; simp [Eweight,zpos.ne']
      rw [←mul_assoc,←sq]
      exact mul_pos (sq_pos_of_ne_zero nz) (mul_pos (pow_pos hq _) zpos)
    exact Finset.sum_pos (fun r _ => each r) Finset.univ_nonempty
  · intro ne
    have lower := column_below l ne.symm
    have orth := residual_orthogonal (sampledMatrix d)⁻¹ l
      (fun i : {i // StrictlyDominated i l} => i.val) (wt q) ⟨allOnes d,lower⟩
    change (∑ r, (sampledMatrix d)⁻¹ (allOnes d) r * (residual q l r * wt q r))=0 at orth
    calc
      _ = ∑ r, (sampledMatrix d)⁻¹ (allOnes d) r * (residual q l r * wt q r) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [←weighted_column (q:=q),column_residual,inverse_column_row]; ring
      _ = 0 := orth

/-- The all-ones output has a strictly positive coefficient exactly when both
input partitions are all ones, in every degree and for every positive parameter. -/
theorem all_ones_output {q : ℚ} (hq : 0<q) {e f : ℕ} (μ : Nat.Partition e) (ν : Nat.Partition f) :
    let join (r : Nat.Partition e) (s : Nat.Partition f) : Nat.Partition (e+f) :=
      ⟨r.parts+s.parts,fun h => (Multiset.mem_add.mp h).elim r.parts_pos s.parts_pos,by simp [Nat.Partition.parts_sum]⟩
    let Z := ∑ r, ∑ s, residual q μ r * residual q ν s * residual q (allOnes (e+f)) (join r s) * wt q (join r s)
    (μ=allOnes e ∧ ν=allOnes f → 0<Z) ∧ (μ≠allOnes e ∨ ν≠allOnes f → Z=0) := by
  intro join Z
  have split (r s) : char q (join r s) = char q r * char q s := by
    simp only [char,join,Multiset.card_add,pow_add]; ring
  have terms (r s) : residual q μ r * residual q ν s * residual q (allOnes (e+f)) (join r s) * wt q (join r s) =
      (residual q μ r * char q r) * (residual q ν s * char q s) := by
    rw [mul_assoc (residual q μ r * residual q ν s),weighted_column,split]; ring
  have fact : Z = (∑ r, residual q μ r * char q r) * (∑ s, residual q ν s * char q s) := by
    dsimp only [Z]
    simp_rw [terms,←Finset.mul_sum]
    rw [←Finset.sum_mul]
  rw [fact]
  constructor
  · rintro ⟨a,b⟩
    exact mul_pos ((column_functional hq μ).1 a) ((column_functional hq ν).1 b)
  · rintro (a|b)
    · rw [(column_functional hq μ).2 a,zero_mul]
    · rw [(column_functional hq ν).2 b,mul_zero]


private theorem marked_series {σ : Type*} [Fintype σ] (P : ℕ → MvPolynomial σ ℚ)
    (n j : ℕ) (hj : 0<j) :
      (∑ p : Nat.Partition (n+j), (((j*p.parts.count j : ℕ) : MvPolynomial σ ℚ)) *
        (MvPolynomial.C ((centralizerFactor p : ℚ)⁻¹) * (p.parts.map P).prod)) = cycleSeries P n * P j := by
  rw [cycleSeries,Finset.sum_mul]
  let L (s : Multiset ℕ) := (s.map P).prod * P j
  have mark := marked_polynomial n j hj L
  calc
    _ = ∑ p : Nat.Partition (n+j), MvPolynomial.C (((j*p.parts.count j:ℕ):ℚ) * (centralizerFactor p:ℚ)⁻¹) * L (p.parts.erase j) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : j∈p.parts
      · have cp := congrArg (fun a : Multiset ℕ => (a.map P).prod) (Multiset.cons_erase h)
        simp only [Multiset.map_cons,Multiset.prod_cons] at cp
        rw [←cp,map_mul]
        simp only [L,map_natCast]; ring
      · simp [Multiset.count_eq_zero.mpr h]
    _ = _ := mark.trans (Finset.sum_congr rfl fun _ _ => by dsimp [L]; ring)

/-- Marking a single part gives the power-sum expansion of e_n p_1. -/
theorem marked_column_expansion {σ : Type*} [Fintype σ] (n : ℕ) :
    (∑ p : Nat.Partition (n+1), MvPolynomial.C (Eweight p * (p.parts.count 1:ℚ)) * MvPolynomial.psumPart σ ℚ p) =
      MvPolynomial.esymm σ ℚ n * MvPolynomial.psum σ ℚ 1 := by
  let P (j : ℕ) := MvPolynomial.psum σ ℚ j
  have mark := marked_series (fun j => -P j) n 1 (by decide)
  simp only [one_mul] at mark
  dsimp only [P] at mark
  rw [elementary_cycle_formula] at mark
  have term (p : Nat.Partition (n+1)) :
      MvPolynomial.C (Eweight p*(p.parts.count 1:ℚ))*MvPolynomial.psumPart σ ℚ p =
      (-1)^(n+1) * ((p.parts.count 1 : MvPolynomial σ ℚ) *
        (MvPolynomial.C ((centralizerFactor p:ℚ)⁻¹) * (p.parts.map (fun j => -P j)).prod)) := by
    simp only [P,Eweight,map_mul,map_natCast,map_pow,map_neg,map_one,signed_cycles,MvPolynomial.psumPart]
    ring
  simp_rw [term]
  rw [←Finset.mul_sum,mark]
  have sign : (-1 : MvPolynomial σ ℚ)^(n+1) * (-1)^n = -1 := by
    rw [pow_succ,mul_right_comm,←mul_pow]; simp
  calc
    _ = ((-1 : MvPolynomial σ ℚ)^(n+1) * (-1)^n) * (MvPolynomial.esymm σ ℚ n * -P 1) := by ring
    _ = _ := by rw [sign]; ring


private noncomputable def onesOn {σ : Type*} [DecidableEq σ] (s : Finset σ) : σ →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single i 1

private theorem onesOn_apply {σ : Type*} [DecidableEq σ] (s : Finset σ) (i : σ) :
    onesOn s i = if i∈s then 1 else 0 := by
  simp only [onesOn,Finsupp.finsetSum_apply,Finsupp.single_apply]
  by_cases h : i∈s <;> simp [h,eq_comm]

private theorem onesOn_support {σ : Type*} [DecidableEq σ] (s : Finset σ) :
    (onesOn s).support=s := by
  ext i
  by_cases h : i∈s <;> simp [Finsupp.mem_support_iff,onesOn_apply,h]

private theorem elementary_coeff {σ : Type*} [Fintype σ] [DecidableEq σ] (n : ℕ) (m : σ →₀ ℕ) :
    (MvPolynomial.esymm σ ℚ n).coeff m =
      if m.support.card=n ∧ (∀ i, m i ≤ 1) then 1 else 0 := by
  classical
  rw [MvPolynomial.esymm_eq_sum_monomial,MvPolynomial.coeff_sum]
  change (∑ t ∈ Finset.univ.powersetCard n, (MvPolynomial.monomial (onesOn t) (1:ℚ)).coeff m) = _
  simp only [MvPolynomial.coeff_monomial]
  by_cases good : m.support.card=n ∧ ∀ i, m i ≤ 1
  · rw [if_pos good,Finset.sum_eq_single m.support]
    · have same : onesOn m.support=m := by
        ext i
        rw [onesOn_apply]
        by_cases h : i∈m.support
        · rw [if_pos h]
          have nz := Finsupp.mem_support_iff.mp h
          have := good.2 i
          omega
        · rw [if_neg h]
          exact (Finsupp.notMem_support_iff.mp h).symm
      simp [same]
    · intro b _ hne
      have off : onesOn b≠m := fun h => hne ((onesOn_support b).symm.trans (congrArg Finsupp.support h))
      simp [off]
    · intro h
      exact False.elim (h (Finset.mem_powersetCard_univ.mpr good.1))
  · rw [if_neg good]
    refine Finset.sum_eq_zero fun b hb => ?_
    have off : onesOn b≠m := by
      rintro rfl
      apply good
      refine ⟨by simpa [onesOn_support] using (Finset.mem_powersetCard_univ.mp hb),?_⟩
      intro i
      rw [onesOn_apply]; split <;> omega
    simp [off]

private theorem marked_coeff {σ : Type*} [Fintype σ] [DecidableEq σ] (n : ℕ) (m : σ →₀ ℕ) :
    (MvPolynomial.esymm σ ℚ n * MvPolynomial.psum σ ℚ 1).coeff m =
    ∑ j : σ, if j∈m.support ∧ (m-Finsupp.single j 1).support.card=n ∧
      (∀ i, (m - Finsupp.single j 1 : σ →₀ ℕ) i ≤ 1) then 1 else 0 := by
  simp only [MvPolynomial.psum,pow_one,Finset.mul_sum,MvPolynomial.coeff_sum,MvPolynomial.coeff_mul_X',elementary_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j∈m.support <;> simp [h]

private theorem marked_small_support {σ : Type*} [Fintype σ] [DecidableEq σ]
    (n : ℕ) (m : σ →₀ ℕ) (small : m.support.card<n) :
    (MvPolynomial.esymm σ ℚ n * MvPolynomial.psum σ ℚ 1).coeff m = 0 := by
  rw [marked_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  have sub : (m-Finsupp.single j 1).support ⊆ m.support := by
    intro i hi
    simp only [Finsupp.mem_support_iff,Finsupp.tsub_apply] at *
    omega
  have bd := Finset.card_le_card sub
  have off : (m-Finsupp.single j 1).support.card ≠ n := by omega
  simp [off]

private def nearColumn (n : ℕ) : Nat.Partition (n+2) :=
  ⟨2 ::ₘ Multiset.replicate n 1,fun h => by
    rcases Multiset.mem_cons.mp h with rfl|hh
    · decide
    · rw [Multiset.eq_of_mem_replicate hh]; decide,by simp; omega⟩

private theorem parts_excess (s : Multiset ℕ) (hp : ∀ a∈s, 0<a) :
    s.card ≤ s.sum ∧
    (s.sum=s.card → s=Multiset.replicate s.card 1) ∧
    (s.sum=s.card+1 → s=2 ::ₘ Multiset.replicate (s.card-1) 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    obtain ⟨bound,allone,near⟩ := ih (fun i hi => hp i (by simp [hi]))
    have apos := hp a (by simp)
    simp only [Multiset.sum_cons,Multiset.card_cons]
    refine ⟨by omega,?_,?_⟩
    · intro eq
      have one : a=1 := by omega
      rw [one,allone (by omega),Multiset.replicate_succ]
      simp
    · intro eq
      by_cases h : a=2
      · rw [h,allone (by omega)]
        simp
      · have one : a=1 := by omega
        have sc : s.sum=s.card+1 := by omega
        have pos : 0<s.card := by
          by_contra! z
          have empty := Multiset.card_eq_zero.mp (by omega : s.card=0)
          simp [empty] at sc
        conv_lhs => rw [one,near sc,Multiset.cons_swap]
        rw [Nat.add_sub_cancel]
        conv_rhs => rw [show s.card = (s.card-1)+1 by omega,Multiset.replicate_succ]

private theorem large_column_cases (n : ℕ) (l : Nat.Partition (n+2)) (large : n+1 ≤ l.parts.card) :
    l=allOnes (n+2) ∨ l=nearColumn n := by
  obtain ⟨bd,one,near⟩ := parts_excess l.parts (fun _ h => l.parts_pos h)
  rw [l.parts_sum] at bd one near
  by_cases h : l.parts.card=n+2
  · left
    apply Nat.Partition.ext
    simpa [allOnes,h] using one h.symm
  · right
    have c : l.parts.card=n+1 := by omega
    apply Nat.Partition.ext
    simpa [nearColumn,c] using near (by omega)


private theorem elementary_marked_full (n : ℕ) :
    (MvPolynomial.esymm (Fin (n+1)) ℚ n * MvPolynomial.psum (Fin (n+1)) ℚ 1).coeff
      (onesOn Finset.univ) = n+1 := by
  classical
  rw [marked_coeff]
  have term (j : Fin (n+1)) :
      onesOn (Finset.univ : Finset (Fin (n+1))) - Finsupp.single j 1 = onesOn (Finset.univ.erase j) := by
    ext i
    by_cases h : i=j <;> simp [onesOn_apply,h]
  simp_rw [term]
  have good (j : Fin (n+1)) : ∀ i, onesOn (Finset.univ.erase j) i ≤ 1 := by
    intro i
    rw [onesOn_apply]; split <;> omega
  simp [onesOn_support,good,Finset.card_erase_of_mem]

private theorem elementary_marked_double {σ : Type*} [Fintype σ] [DecidableEq σ]
    (s : Finset σ) (j : σ) (hj : j∈s) :
    (MvPolynomial.esymm σ ℚ s.card * MvPolynomial.psum σ ℚ 1).coeff (onesOn s + Finsupp.single j 1)=1 := by
  classical
  rw [marked_coeff,Finset.sum_eq_single j]
  · have present : j∈(onesOn s + Finsupp.single j 1).support := by
      simp [Finsupp.mem_support_iff,onesOn_apply,hj]
    have low (i : σ) : onesOn s i≤1 := by rw [onesOn_apply]; split <;> omega
    simp [present,onesOn_support,low]
  · intro i _ h
    have high : ¬∀ a, (onesOn s + Finsupp.single j 1 - Finsupp.single i 1 : σ →₀ ℕ) a ≤ 1 := by
      intro all
      have := all j
      simpa [Finsupp.single_apply,onesOn_apply,hj,h,Ne.symm h] using this
    exact if_neg (fun cond => high cond.2.2)
  · simp

private theorem sorted_near (n : ℕ) : (nearColumn n).parts.sort (·≥·)=2::List.replicate n 1 := by
  change (2 ::ₘ Multiset.replicate n 1).sort (·≥·)=_
  rw [Multiset.sort_cons,sorted_ones]
  intro b hb
  rw [Multiset.eq_of_mem_replicate hb]
  decide

private noncomputable abbrev exponents {d : ℕ} (l : Nat.Partition d) :=
  Finsupp.equivFunOnFinite.symm fun i : Fin d => ((l.parts.sort (·≥·))[i.val]?).getD 0

private theorem column_exponents (d : ℕ) : exponents (allOnes d) = onesOn Finset.univ := by
  ext i
  change (((Multiset.replicate d 1).sort (·≥·))[i.val]?).getD 0 = _
  simp [sorted_ones,onesOn_apply,i.isLt]

private theorem near_exponents (n : ℕ) :
    exponents (nearColumn n) = onesOn (Finset.univ.erase (Fin.last (n+1))) + Finsupp.single 0 1 := by
  ext i
  change (((nearColumn n).parts.sort (·≥·))[i.val]?).getD 0 = _
  rw [sorted_near]
  rcases i with ⟨i,hi⟩
  cases i with
  | zero => simp [onesOn_apply,Fin.ext_iff,Fin.last]
  | succ i =>
    simp only [List.getElem?_cons_succ,Finsupp.add_apply,onesOn_apply,Finsupp.single_apply,
      Finset.mem_erase,Finset.mem_univ,and_true,Fin.ext_iff,Fin.val_zero]
    by_cases h : i<n
    · simp [h,Fin.ext_iff,Fin.last,h.ne]
    · have eq : i=n := by omega
      simp [eq,Fin.last]

private theorem marked_sample (n : ℕ) (l : Nat.Partition (n+2)) :
    (MvPolynomial.esymm (Fin (n+2)) ℚ (n+1) * MvPolynomial.psum (Fin (n+2)) ℚ 1).coeff
      (exponents l) = (if l=allOnes (n+2) then ((n+2:ℕ):ℚ) else 0) +
        (if l=nearColumn n then 1 else 0) := by
  classical
  have ne : allOnes (n+2) ≠ nearColumn n := by
    intro h
    have same := congrArg (fun p : Nat.Partition (n+2) => p.parts.card) h
    simp [nearColumn] at same
  by_cases exactCol : l=allOnes (n+2)
  · subst l
    rw [column_exponents, elementary_marked_full (n+1)]
    simp [ne]
    ring
  by_cases exactNear : l=nearColumn n
  · subst l
    rw [near_exponents]
    let t := (Finset.univ : Finset (Fin (n+2))).erase (Fin.last (n+1))
    have c : t.card=n+1 := by simp [t,Finset.card_erase_of_mem]
    have first : (0:Fin (n+2))∈t := by simp [t,Fin.ext_iff]
    have special := elementary_marked_double t 0 first
    rw [c] at special
    simpa [exactCol,t] using special
  · have small : l.parts.card<n+1 := by
      by_contra! large
      exact (large_column_cases n l large).elim exactCol exactNear
    have supp := (sample_shape (l.parts.sort (·≥·)) (partition_length l) (sorted_pos l)).1
    change (exponents l).support.card = _ at supp
    rw [Multiset.length_sort] at supp
    rw [marked_small_support _ _ (supp.trans_lt small)]
    simp [exactCol,exactNear]


private theorem inverse_near_row (n : ℕ) (p : Nat.Partition (n+2)) :
    (sampledMatrix (n+2))⁻¹ (nearColumn n) p =
      Eweight p * ((p.parts.count 1:ℚ) - (n+2)) := by
  classical
  let A := sampledMatrix (n+2)
  let a : Nat.Partition (n+2) → ℚ := fun p => Eweight p * (p.parts.count 1:ℚ)
  have spec : a ᵥ* A = ((n+2:ℚ) • Pi.single (allOnes (n+2)) 1) + Pi.single (nearColumn n) 1 := by
    funext l
    have eq := congrArg (fun P : MvPolynomial (Fin (n+2)) ℚ => P.coeff (exponents l))
      (marked_column_expansion (σ:=Fin (n+2)) (n+1))
    simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,marked_sample] at eq
    change (∑ r, Eweight r*(r.parts.count 1:ℚ) * A r l) = _
    refine eq.trans ?_
    by_cases h : l=allOnes (n+2) <;> by_cases k : l=nearColumn n <;>
      simp [Pi.single_apply,h,k,Nat.cast_add]
  have inv := isUnit_iff_ne_zero.mpr (sampled_basis_det_ne_zero (n+2))
  have back : (a ᵥ* A) ᵥ* A⁻¹ = a := by
    rw [Matrix.vecMul_vecMul,A.mul_nonsing_inv inv,Matrix.vecMul_one]
  rw [spec,Matrix.add_vecMul,Matrix.smul_vecMul,Matrix.single_vecMul,Matrix.single_vecMul] at back
  simp only [one_smul] at back
  have v := congrFun back p
  change (n+2:ℚ) * (sampledMatrix (n+2))⁻¹ (allOnes (n+2)) p +
    (sampledMatrix (n+2))⁻¹ (nearColumn n) p = Eweight p*(p.parts.count 1:ℚ) at v
  rw [inverse_column_row] at v
  linarith only [v]

private theorem below_near_iff (n : ℕ) (l : Nat.Partition (n+2)) :
    StrictlyDominated l (nearColumn n) ↔ l=allOnes (n+2) := by
  constructor
  · intro h
    have lower := h.2 n
    rw [sorted_near] at lower
    have bound : ((2::List.replicate n 1).take n).sum < n+2 := by
      cases n with
      | zero => decide
      | succ n => simp [List.take_replicate]; omega
    have big : n+1≤l.parts.card := by
      by_contra! small
      have len : (l.parts.sort (·≥·)).length ≤ n := by simpa using (show l.parts.card ≤ n by omega)
      rw [List.take_of_length_le len,←Multiset.sum_coe,Multiset.sort_eq,l.parts_sum] at lower
      omega
    exact (large_column_cases _ _ big).resolve_right h.1
  · rintro rfl
    apply column_below
    intro h
    have same := congrArg (fun p : Nat.Partition (n+2) => p.parts.card) h
    simp [nearColumn] at same

private theorem near_below (n : ℕ) (l : Nat.Partition (n+2))
    (notCol : l≠allOnes (n+2)) (notNear : l≠nearColumn n) : StrictlyDominated (nearColumn n) l := by
  refine ⟨notNear.symm,fun k => ?_⟩
  rw [sorted_near]
  let s := l.parts.sort (·≥·)
  change ((2::List.replicate n 1).take k).sum ≤ (s.take k).sum
  have total : s.sum=n+2 := by rw [←Multiset.sum_coe,Multiset.sort_eq,l.parts_sum]
  have pos (i) (hi : i∈s) := l.parts_pos ((Multiset.mem_sort _).mp hi)
  have sorted : s.Pairwise (·≥·) := Multiset.pairwise_sort _ _
  have nonempty : s≠[] := by intro h; simp [h] at total
  obtain ⟨a,t,st⟩ := List.exists_cons_of_ne_nil nonempty
  have greater : 2≤a := by
    by_contra! small
    have below := (List.pairwise_cons.mp (st ▸ sorted)).1
    have all (i) (hi : i∈s) : i=1 := by
      have positive := pos i hi
      rw [st,List.mem_cons] at hi
      rcases hi with rfl|hi
      · omega
      · have := below i hi
        omega
    have rep := List.eq_replicate_of_mem all
    have len : s.length=n+2 := by
      calc s.length = (List.replicate s.length 1).sum := by simp
           _ = s.sum := congrArg List.sum rep.symm
           _ = _ := total
    apply notCol
    apply Nat.Partition.ext
    change l.parts = Multiset.replicate (n+2) 1
    have shape : (s : Multiset ℕ)=l.parts := Multiset.sort_eq _ _
    have lifted := congrArg (fun v : List ℕ => (v : Multiset ℕ)) rep
    rw [len,shape] at lifted
    exact lifted
  cases k with
  | zero => simp
  | succ k =>
    by_cases short : s.length ≤ k+1
    · rw [List.take_of_length_le short,total]
      simp [List.take_replicate]
      omega
    · have positive : ∀ i, i ∈ (t.take k) → 0 < i := by
        intro i hi
        apply pos
        rw [st]; exact List.mem_cons_of_mem _ (List.mem_of_mem_take hi)
      have bd := (parts_excess ((t.take k):Multiset ℕ) positive).1
      have kt : k ≤ t.length := by rw [st,List.length_cons] at short; omega
      simp only [Multiset.coe_card,Multiset.sum_coe,List.length_take,Nat.min_eq_left kt] at bd
      rw [st]
      simp only [List.take_succ_cons,List.sum_cons,List.take_replicate,List.sum_replicate,smul_eq_mul,mul_one]
      omega


private noncomputable abbrev Wcol (q : ℚ) {d : ℕ} (p : Nat.Partition d) :=
  Eweight p * Eweight p * wt q p
private noncomputable abbrev Dcol (q : ℚ) (d : ℕ) := ∑ p : Nat.Partition d, Wcol q p
private noncomputable abbrev Kone {d : ℕ} (p : Nat.Partition d) := (p.parts.count 1 : ℚ)
private noncomputable abbrev colA (q : ℚ) {d : ℕ} (l : Nat.Partition d) := ∑ r, residual q l r * char q r
private noncomputable abbrev colB (q : ℚ) {d : ℕ} (l : Nat.Partition d) := ∑ r, residual q l r * char q r * Kone r

private theorem column_times_char (q : ℚ) {d : ℕ} (p : Nat.Partition d) :
    Eweight p * char q p = Wcol q p := by
  rw [←weighted_column,column_residual]
  ring

private theorem column_residual_near (q : ℚ) (n : ℕ) (E : ℚ)
    (mean : (∑ p : Nat.Partition (n+2), Wcol q p*Kone p)=Dcol q (n+2)*E)
    (p : Nat.Partition (n+2)) :
    residual q (nearColumn n) p = Dcol q (n+2)*Eweight p*(Kone p-E) := by
  classical
  let b : {l : Nat.Partition (n+2) // StrictlyDominated l (nearColumn n)} :=
    ⟨allOnes (n+2),(below_near_iff _ _).2 rfl⟩
  let _ : Unique {l : Nat.Partition (n+2) // StrictlyDominated l (nearColumn n)} :=
    { default := b, uniq := fun l => Subtype.ext ((below_near_iff _ _).1 l.property) }
  have cc : gram q b.val b.val = Dcol q (n+2) := by simp only [gram,b,inverse_column_row,Dcol,Wcol]
  have ch : gram q b.val (nearColumn n) = Dcol q (n+2)*(E-(n+2)) := by
    simp only [gram,b,inverse_column_row,inverse_near_row]
    have eq (r : Nat.Partition (n+2)) :
      Eweight r * (Eweight r * ((r.parts.count 1:ℚ)-(n+2))) * wt q r =
      Wcol q r * Kone r - Wcol q r * (n+2) := by ring
    simp_rw [eq]
    rw [Finset.sum_sub_distrib,mean,←Finset.sum_mul]
    change _ - Dcol q (n+2) * _ = _
    ring
  unfold residual
  rw [Matrix.det_eq_elem_of_subsingleton _ b,Finset.univ_unique,Finset.sum_singleton,
      Matrix.cramer_subsingleton_apply]
  change gram q b.val b.val * (sampledMatrix (n+2))⁻¹ (nearColumn n) p -
    gram q b.val (nearColumn n) * (sampledMatrix (n+2))⁻¹ (allOnes (n+2)) p = _
  rw [cc,ch,inverse_near_row,inverse_column_row]
  ring

private theorem weighted_near (q : ℚ) (n : ℕ) (E : ℚ)
    (mean : (∑ p : Nat.Partition (n+2), Wcol q p*Kone p)=Dcol q (n+2)*E)
    (p : Nat.Partition (n+2)) :
    residual q (nearColumn n) p * wt q p = Dcol q (n+2)*char q p*(Kone p-E) := by
  rw [column_residual_near q n E mean,←weighted_column,column_residual]
  ring

private theorem col_mass_pos {q : ℚ} (hq : 0<q) (d : ℕ) : 0<Dcol q d := by
  have pos := (column_functional hq (allOnes d)).1 rfl
  simpa only [column_residual,column_times_char,Dcol] using pos

private noncomputable abbrev colDeviation (q : ℚ) {d : ℕ} (l : Nat.Partition d) (E : ℚ) :=
  colB q l - colA q l * E

private def isNear {d : ℕ} (l : Nat.Partition d) : Prop :=
  l.parts = 2 ::ₘ Multiset.replicate (d-2) 1

private theorem marked_input_sign {q : ℚ} (hq : 0<q) (d : ℕ) (l : Nat.Partition d) (E : ℚ)
    (mean : (∑ p : Nat.Partition d, Wcol q p*Kone p)=Dcol q d*E) :
    (isNear l → 0 < colDeviation q l E) ∧ (¬isNear l → colDeviation q l E=0) := by
  by_cases col : l=allOnes d
  · subst l
    have off : ¬ isNear (allOnes d) := by
      intro h
      have two : 2∈(allOnes d).parts := h ▸ Multiset.mem_cons_self _ _
      have bad := Multiset.eq_of_mem_replicate (show 2∈Multiset.replicate d 1 from two)
      omega
    constructor
    · exact fun h => (off h).elim
    · intro _
      simp only [colDeviation,colA,colB,column_residual,column_times_char,mean,Dcol,sub_self]
  have a : colA q l=0 := (column_functional hq l).2 col
  simp only [colDeviation,a,zero_mul,sub_zero]
  match d with
  | 0 => exact False.elim (col (Subsingleton.elim _ _))
  | 1 => exact False.elim (col (Subsingleton.elim _ _))
  | n+2 =>
    have iff : isNear l ↔ l=nearColumn n := by
      constructor
      · intro h
        exact Nat.Partition.ext (by simpa [isNear,nearColumn] using h)
      · rintro rfl
        simp [isNear,nearColumn]
    constructor
    · intro h
      obtain rfl := iff.mp h
      have norm := (jack_residual_leading_pos (nearColumn n) (wt q) (fun r => jack_weight_positive r hq)).2.2
      have term (r : Nat.Partition (n+2)) :
          wt q r * (residual q (nearColumn n) r)^2 =
          Dcol q (n+2) * (residual q (nearColumn n) r * char q r * Kone r -
            residual q (nearColumn n) r * char q r * E) := by
        calc
          _ = residual q (nearColumn n) r * (residual q (nearColumn n) r * wt q r) := by ring
          _ = _ := by rw [weighted_near q n E mean]; ring
      change 0 < ∑ r, wt q r * (residual q (nearColumn n) r)^2 at norm
      simp_rw [term] at norm
      rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_mul] at norm
      change 0 < Dcol q (n+2)*(colB q (nearColumn n) - colA q (nearColumn n)*E) at norm
      rw [a,zero_mul,sub_zero] at norm
      exact pos_of_mul_pos_right norm (col_mass_pos hq _).le
    · intro neither
      have low := near_below n l col (fun h => neither (iff.mpr h))
      have orth := residual_orthogonal (sampledMatrix (n+2))⁻¹ l
        (fun i : {i // StrictlyDominated i l} => i.val) (wt q) ⟨nearColumn n,low⟩
      change (∑ r, (sampledMatrix (n+2))⁻¹ (nearColumn n) r * (residual q l r * wt q r))=0 at orth
      have eq (r : Nat.Partition (n+2)) :
        (sampledMatrix (n+2))⁻¹ (nearColumn n) r * (residual q l r * wt q r) =
          residual q l r * char q r * Kone r - residual q l r * char q r * (n+2) := by
        rw [inverse_near_row,←weighted_column,column_residual]; ring
      simp_rw [eq] at orth
      rw [Finset.sum_sub_distrib,←Finset.sum_mul] at orth
      change colB q l - colA q l * (n+2)=0 at orth
      simpa only [a,zero_mul,sub_zero] using orth

private theorem near_output_of_means {q : ℚ} (hq : 0<q) {e f d : ℕ}
    (sumdeg : d=e+f) (two : 2≤d) (μ : Nat.Partition e) (ν : Nat.Partition f)
    (l : Nat.Partition d) (shape : l.parts=2 ::ₘ Multiset.replicate (d-2) 1)
    (join : Nat.Partition e → Nat.Partition f → Nat.Partition d)
    (parts : ∀ r s, (join r s).parts=r.parts+s.parts)
    (E : ℕ → ℚ) (mean : ∀ m, (∑ p : Nat.Partition m, Wcol q p*Kone p)=Dcol q m*E m)
    (gap : E d < E e + E f) :
    let Z := ∑ r, ∑ s, residual q μ r * residual q ν s * residual q l (join r s) * wt q (join r s)
    let good := (isNear μ ∧ ν=allOnes f) ∨ (μ=allOnes e ∧ isNear ν) ∨ (μ=allOnes e ∧ ν=allOnes f)
    (good → 0<Z) ∧ (¬good → Z=0) := by
  intro Z good
  obtain ⟨n,rfl⟩ : ∃ n, d=n+2 := ⟨d-2,by omega⟩
  have same : l=nearColumn n := Nat.Partition.ext (by simpa [nearColumn] using shape)
  subst l
  let x (r : Nat.Partition e) := residual q μ r*char q r
  let y (s : Nat.Partition f) := residual q ν s*char q s
  have split (r s) : char q (join r s)=char q r*char q s := by
    simp only [char,parts,Multiset.card_add,sumdeg,pow_add]; ring
  have entry (r s) : residual q μ r * residual q ν s * residual q (nearColumn n) (join r s) * wt q (join r s) =
      Dcol q (n+2) * ((x r*Kone r)*y s + x r*(y s*Kone s) - (x r*y s)*E (n+2)) := by
    rw [mul_assoc (residual q μ r * residual q ν s),weighted_near q n (E (n+2)) (mean (n+2)),split]
    have addK : Kone (join r s)=Kone r+Kone s := by simp [Kone,parts]
    rw [addK]; dsimp only [x,y]; ring
  have factor : Z = Dcol q (n+2) *
      (colDeviation q μ (E e)*colA q ν + colA q μ*colDeviation q ν (E f) +
        colA q μ*colA q ν*(E e+E f-E (n+2))) := by
    dsimp only [Z]
    simp_rw [entry,←Finset.mul_sum]
    congr 1
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
    change colB q μ*colA q ν + colA q μ*colB q ν - colA q μ*colA q ν*E (n+2)=_
    dsimp only [colDeviation]
    ring
  rw [factor]
  have input (m : ℕ) (k : Nat.Partition m) :
      (0≤colA q k ∧ (0<colA q k ↔ k=allOnes m)) ∧
      (0≤colDeviation q k (E m) ∧ (0<colDeviation q k (E m) ↔ isNear k)) := by
    obtain ⟨ca,cz⟩ := column_functional hq k
    obtain ⟨na,nz⟩ := marked_input_sign hq m k (E m) (mean m)
    constructor
    · by_cases h : k=allOnes m
      · exact ⟨(ca h).le,fun _ => h,ca⟩
      · have zero : colA q k=0 := cz h
        simp [zero,h]
    · by_cases h : isNear k
      · exact ⟨(na h).le,fun _ => h,na⟩
      · simp [nz h,h]
  obtain ⟨⟨x,hx⟩,u,hu⟩ := input e μ
  obtain ⟨⟨y,hy⟩,v,hv⟩ := input f ν
  have z := sub_pos.mpr gap
  have dpos := col_mass_pos hq (n+2)
  have ab := mul_nonneg u y
  have cd := mul_nonneg x v
  have ef := mul_nonneg (mul_nonneg x y) z.le
  constructor
  · rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩)
    · exact mul_pos dpos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (hu.mpr a) (hy.mpr b)) cd) ef)
    · exact mul_pos dpos (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos ab (mul_pos (hx.mpr a) (hv.mpr b))) ef)
    · exact mul_pos dpos (add_pos_of_nonneg_of_pos (add_nonneg ab cd) (mul_pos (mul_pos (hx.mpr a) (hy.mpr b)) z))
  · intro off
    have a0 : colDeviation q μ (E e)*colA q ν=0 := by
      by_cases a : isNear μ
      · have b : ¬ν=allOnes f := fun b => off (Or.inl ⟨a,b⟩)
        rw [le_antisymm (le_of_not_gt (fun pos => b (hy.mp pos))) y,mul_zero]
      · rw [le_antisymm (le_of_not_gt (fun pos => a (hu.mp pos))) u,zero_mul]
    have b0 : colA q μ*colDeviation q ν (E f)=0 := by
      by_cases a : μ=allOnes e
      · have b : ¬isNear ν := fun b => off (Or.inr (Or.inl ⟨a,b⟩))
        rw [le_antisymm (le_of_not_gt (fun pos => b (hv.mp pos))) v,mul_zero]
      · rw [le_antisymm (le_of_not_gt (fun pos => a (hx.mp pos))) x,zero_mul]
    have c0 : colA q μ*colA q ν=0 := by
      by_cases a : μ=allOnes e
      · have b : ¬ν=allOnes f := fun b => off (Or.inr (Or.inr ⟨a,b⟩))
        rw [le_antisymm (le_of_not_gt (fun pos => b (hy.mp pos))) y,mul_zero]
      · rw [le_antisymm (le_of_not_gt (fun pos => a (hx.mp pos))) x,zero_mul]
    rw [a0,b0,c0,zero_add,zero_mul,add_zero,mul_zero]

private theorem dual_weight {q : ℚ} {d : ℕ} (p : Nat.Partition d) :
    Wcol q p = ((q⁻¹)^p.parts.card * (centralizerFactor p:ℚ))⁻¹ := by
  have z : (centralizerFactor p : ℚ) ≠ 0 := by exact_mod_cast (centralizer_positive p).ne'
  have sign (n : ℕ) : (-1:ℚ)^n * (-1)^n=1 := by rw [←mul_pow]; simp
  simp only [Wcol,Eweight,wt,_root_.mul_inv_rev,inv_pow,inv_inv]
  calc
    _ = ((-1:ℚ)^d * (-1)^d) * ((-1:ℚ)^p.parts.card * (-1)^p.parts.card) *
        ((centralizerFactor p:ℚ)⁻¹ * (centralizerFactor p:ℚ)) *
        ((centralizerFactor p:ℚ)⁻¹ * q^p.parts.card) := by ring
    _ = _ := by simp [sign,z]


/-- For positive input degrees, the coefficient at the shape with one two and
all other parts one is positive precisely for two columns or for a column
and a shape with one two and all other parts one. It is zero otherwise. -/
theorem near_column_output {q : ℚ} (hq : 0 < q) {e f : ℕ} (he : 0 < e) (hf : 0 < f)
    (μ : Nat.Partition e) (ν : Nat.Partition f) (l : Nat.Partition (e+f))
    (shape : l.parts=2 ::ₘ Multiset.replicate (e+f-2) 1) :
    let join (r : Nat.Partition e) (s : Nat.Partition f) : Nat.Partition (e+f) :=
      ⟨r.parts+s.parts,fun h => (Multiset.mem_add.mp h).elim r.parts_pos s.parts_pos,by simp [Nat.Partition.parts_sum]⟩
    let Z := ∑ r, ∑ s, residual q μ r * residual q ν s * residual q l (join r s) * wt q (join r s)
    let good := (isNear μ ∧ ν=allOnes f) ∨ (μ=allOnes e ∧ isNear ν) ∨ (μ=allOnes e ∧ ν=allOnes f)
    (good → 0<Z) ∧ (¬good → Z=0) := by
  intro join
  let E (m : ℕ) := (m : ℚ) * q / (q + ((m-1:ℕ):ℚ))
  have data := fixed_part_mean (inv_pos.mpr hq)
  apply near_output_of_means hq rfl (by omega) μ ν l shape join (fun _ _ => rfl) E
  · intro m
    by_cases zero : m=0
    · subst m
      have empty (p : Nat.Partition 0) : Kone p=0 := by
        have pp := Subsingleton.elim p (allOnes 0)
        simp only [Kone,pp,allOnes,Multiset.replicate_zero,Multiset.count_zero,Nat.cast_zero]
      simp [empty,E]
    · simpa only [Dcol,dual_weight,Kone,E,inv_inv] using data.2.1 m (Nat.pos_of_ne_zero zero)
  · exact strict_fixed_point_gap hq he hf


/-- Multiplication of a column by the one-box partition tests the marked column
functional. Consequently its support is exactly the column and the shape
formed by adding a second box to the first row. -/
private theorem column_one_box {q : ℚ} (hq : 0<q) {f d : ℕ} (deg : d=f+1)
    (l : Nat.Partition d) (add : Nat.Partition f → Nat.Partition d)
    (parts : ∀ s, (add s).parts=1 ::ₘ s.parts) :
    (∑ s, residual q (allOnes f) s * residual q l (add s) * wt q (add s)) = colB q l := by
  classical
  subst d
  obtain ⟨E,he⟩ := erase_part_equiv f 1 (by decide)
  let F (p : Nat.Partition (f+1)) := residual q l p*char q p*Kone p
  have before : (∑ p, F p) = ∑ p : {p : Nat.Partition (f+1) // 1∈p.parts}, F p.val := by
    rw [←Fintype.sum_subtype_add_sum_subtype (fun p : Nat.Partition (f+1) => 1∈p.parts) F]
    have off (p : {p : Nat.Partition (f+1) // 1∉p.parts}) : F p.val=0 := by
      simp [F,Kone,Multiset.count_eq_zero.mpr p.property]
    simp [off]
  change _ = ∑ p, F p
  rw [before]
  apply Fintype.sum_equiv E
  intro p
  have same : (E p).val=add p := Nat.Partition.ext ((he p).trans (parts p).symm)
  rw [same,column_residual]
  have z : centralizerFactor (add p) = (p.parts.count 1+1) * centralizerFactor p := by
    unfold centralizerFactor
    rw [parts]
    simpa using centralizer_insert p.parts 1
  have cpos : (p.parts.count 1:ℚ)+1 ≠ 0 := by positivity
  have zpos : (centralizerFactor p:ℚ) ≠ 0 := by exact_mod_cast (centralizer_positive p).ne'
  change Eweight p * residual q l (add p) * wt q (add p) =
    residual q l (add p) * char q (add p) * Kone (add p)
  rw [←weighted_column,column_residual]
  simp only [Eweight,Kone,parts,z,Multiset.count_cons_self,Multiset.card_cons,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

private theorem column_one_box_off {q : ℚ} (hq : 0<q) (f : ℕ) (l : Nat.Partition (1+f))
    (notCol : l≠allOnes (1+f)) (notNear : ¬isNear l) :
    let join (r : Nat.Partition 1) (s : Nat.Partition f) : Nat.Partition (1+f) :=
      ⟨r.parts+s.parts,fun h => (Multiset.mem_add.mp h).elim r.parts_pos s.parts_pos,by simp [Nat.Partition.parts_sum]⟩
    (∑ r, ∑ s, residual q (allOnes 1) r * residual q (allOnes f) s * residual q l (join r s) * wt q (join r s))=0 := by
  classical
  intro join
  let one := allOnes 1
  have unit : residual q (allOnes 1) one=1 := by
    change residual q (allOnes 1) (allOnes 1)=1
    rw [column_residual]
    norm_num [Eweight,allOnes,centralizerFactor]
  have singleton : (Finset.univ : Finset (Nat.Partition 1))={one} := by
    ext r
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    exact Subsingleton.elim _ _
  rw [singleton,Finset.sum_singleton]
  · simp only [unit,one_mul]
    have parts (s) : (join one s).parts=1 ::ₘ s.parts := by simp [join,one,allOnes]
    rw [column_one_box hq (by omega) l (join one) parts]
    let E := (1+f:ℕ) * q / (q + (((1+f)-1:ℕ):ℚ))
    have mean : (∑ p : Nat.Partition (1+f), Wcol q p*Kone p)=Dcol q (1+f)*E := by
      simpa only [Dcol,dual_weight,Kone,E,inv_inv] using
        (fixed_part_mean (inv_pos.mpr hq)).2.1 (1+f) (by omega)
    have zero := (marked_input_sign hq _ l E mean).2 notNear
    have a : colA q l=0 := (column_functional hq l).2 notCol
    simpa only [colDeviation,a,zero_mul,sub_zero] using zero
 
/-- Outside the already proved cases, the leading coefficient controls the sign at infinity. -/
def H1 : Prop :=
  ∀ e f : ℕ, 0 < e → e ≤ f →
  ∀ (μ : Nat.Partition e) (ν : Nat.Partition f) (lam : Nat.Partition (e+f)),
  lam ≠ Nat.Partition.indiscrete (e+f) →
  lam ≠ allOnes (e+f) →
  lam.parts ≠ 2 ::ₘ Multiset.replicate (e+f-2) 1 →
  ¬ (e=1 ∧ ν=allOnes f) →
  lam.parts ≠ (e+f-1) ::ₘ {1} →
  ¬ (4 ≤ e+f ∧ lam.parts = (e+f-2) ::ₘ {2}) →
  ¬ (μ = Nat.Partition.indiscrete e ∧ ν = Nat.Partition.indiscrete f ∧
     ∃ κ : Nat.Partition (e+f), κ.parts = f ::ₘ {e} ∧ ¬StrictlyDominated κ lam) →
  let m (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=
    (Matrix.of fun ρ κ => (MvPolynomial.psumPart (Fin d) ℚ ρ).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin d =>
        ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0))⁻¹
  let w {d : ℕ} (ρ : Nat.Partition d) : ℚ[X] :=
    X ^ ρ.parts.card * C (centralizerFactor ρ : ℚ)
  let g {d : ℕ} (i j : Nat.Partition d) :=
    ∑ ρ, C (m d i ρ * m d j ρ) * w ρ
  let M {d : ℕ} (l : Nat.Partition d) :
      Matrix {i // StrictlyDominated i l} {i // StrictlyDominated i l} ℚ[X] :=
    fun i j => g i.val j.val
  let u {d : ℕ} (l ρ : Nat.Partition d) :=
    (M l).det * C (m d l ρ) - ∑ i : {i // StrictlyDominated i l},
      (M l).cramer (fun j => g j.val l) i * C (m d i.val ρ)
  let join {i j : ℕ} (ρ : Nat.Partition i) (σ : Nat.Partition j) : Nat.Partition (i+j) :=
    ⟨ρ.parts + σ.parts, fun h => (Multiset.mem_add.mp h).elim ρ.parts_pos σ.parts_pos,
      by simp [Nat.Partition.parts_sum]⟩
  let P : ℚ[X] := ∑ ρ, ∑ σ, u μ ρ * u ν σ * u lam (join ρ σ) * w (join ρ σ)
  0 ≤ P.leadingCoeff

/-- Outside the already proved cases, only positive real stationary points need a sign test.
For a nonconstant polynomial these form a finite set of algebraic numbers. -/
def H2 : Prop :=
  ∀ e f : ℕ, 0 < e → e ≤ f →
  ∀ (μ : Nat.Partition e) (ν : Nat.Partition f) (lam : Nat.Partition (e+f)),
  lam ≠ Nat.Partition.indiscrete (e+f) →
  lam ≠ allOnes (e+f) →
  lam.parts ≠ 2 ::ₘ Multiset.replicate (e+f-2) 1 →
  ¬ (e=1 ∧ ν=allOnes f) →
  lam.parts ≠ (e+f-1) ::ₘ {1} →
  ¬ (4 ≤ e+f ∧ lam.parts = (e+f-2) ::ₘ {2}) →
  ¬ (μ = Nat.Partition.indiscrete e ∧ ν = Nat.Partition.indiscrete f ∧
     ∃ κ : Nat.Partition (e+f), κ.parts = f ::ₘ {e} ∧ ¬StrictlyDominated κ lam) →
  let m (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=
    (Matrix.of fun ρ κ => (MvPolynomial.psumPart (Fin d) ℚ ρ).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin d =>
        ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0))⁻¹
  let w {d : ℕ} (ρ : Nat.Partition d) : ℚ[X] :=
    X ^ ρ.parts.card * C (centralizerFactor ρ : ℚ)
  let g {d : ℕ} (i j : Nat.Partition d) :=
    ∑ ρ, C (m d i ρ * m d j ρ) * w ρ
  let M {d : ℕ} (l : Nat.Partition d) :
      Matrix {i // StrictlyDominated i l} {i // StrictlyDominated i l} ℚ[X] :=
    fun i j => g i.val j.val
  let u {d : ℕ} (l ρ : Nat.Partition d) :=
    (M l).det * C (m d l ρ) - ∑ i : {i // StrictlyDominated i l},
      (M l).cramer (fun j => g j.val l) i * C (m d i.val ρ)
  let join {i j : ℕ} (ρ : Nat.Partition i) (σ : Nat.Partition j) : Nat.Partition (i+j) :=
    ⟨ρ.parts + σ.parts, fun h => (Multiset.mem_add.mp h).elim ρ.parts_pos σ.parts_pos,
      by simp [Nat.Partition.parts_sum]⟩
  let P : ℚ[X] := ∑ ρ, ∑ σ, u μ ρ * u ν σ * u lam (join ρ σ) * w (join ρ σ)
  let F := P.map (Rat.castHom ℝ)
  ∀ z : ℝ, 0 < z → F.derivative.eval z = 0 → 0 ≤ F.eval z

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_mo_169046_R1.H3 := by
  intro hlead hcrit q hq e f he hef μ ν lam
  let m (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=
    (Matrix.of fun ρ κ => (MvPolynomial.psumPart (Fin d) ℚ ρ).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin d =>
        ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0))⁻¹
  let w {d : ℕ} (ρ : Nat.Partition d) : ℚ[X] :=
    X ^ ρ.parts.card * C (centralizerFactor ρ : ℚ)
  let g {d : ℕ} (i j : Nat.Partition d) :=
    ∑ ρ, C (m d i ρ * m d j ρ) * w ρ
  let M {d : ℕ} (l : Nat.Partition d) :
      Matrix {i // StrictlyDominated i l} {i // StrictlyDominated i l} ℚ[X] :=
    fun i j => g i.val j.val
  let u {d : ℕ} (l ρ : Nat.Partition d) :=
    (M l).det * C (m d l ρ) - ∑ i : {i // StrictlyDominated i l},
      (M l).cramer (fun j => g j.val l) i * C (m d i.val ρ)
  let join {i j : ℕ} (ρ : Nat.Partition i) (σ : Nat.Partition j) : Nat.Partition (i+j) :=
    ⟨ρ.parts + σ.parts, fun h => (Multiset.mem_add.mp h).elim ρ.parts_pos σ.parts_pos,
      by simp [Nat.Partition.parts_sum]⟩
  let P : ℚ[X] := ∑ ρ, ∑ σ, u μ ρ * u ν σ * u lam (join ρ σ) * w (join ρ σ)
  let φ := evalRingHom q
  let wq {d : ℕ} (ρ : Nat.Partition d) := q ^ ρ.parts.card * (centralizerFactor ρ : ℚ)
  let gq {d : ℕ} (i j : Nat.Partition d) := ∑ ρ, m d i ρ * m d j ρ * wq ρ
  let Mq {d : ℕ} (l : Nat.Partition d) :
      Matrix {i // StrictlyDominated i l} {i // StrictlyDominated i l} ℚ :=
    fun i j => gq i.val j.val
  let uq {d : ℕ} (l ρ : Nat.Partition d) :=
    (Mq l).det * m d l ρ - ∑ i : {i // StrictlyDominated i l},
      (Mq l).cramer (fun j => gq j.val l) i * m d i.val ρ
  have rows (d : ℕ) (hd : 0 < d) :
      (∀ l : Nat.Partition d, 0 ≤ ∑ r, uq l r) ∧
      (∀ l : Nat.Partition d, l ≠ Nat.Partition.indiscrete d → ∑ r, uq l r = 0) ∧
      ∃ c : ℚ, 0 ≤ c ∧ ∀ r, uq (Nat.Partition.indiscrete d) r * wq r = c :=
    final_column
      (Matrix.of fun (ρ κ : Nat.Partition d) => (MvPolynomial.psumPart (Fin d) ℚ ρ).coeff
        (Finsupp.equivFunOnFinite.symm fun i : Fin d => ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0))
      (Nat.Partition.indiscrete d) (@StrictlyDominated d) wq
      (fun r => jack_weight_positive r hq) (single_power_coefficient hd)
      (fun _ h => partition_below_single hd h) (single_not_below hd)
  have moment {k : ℕ} (hk : 0<k) (i : Nat.Partition k) (hi : i ≠ Nat.Partition.indiscrete k) :
      0 ≤ ∑ r : Nat.Partition k, uq i r * (r.parts.count 1 : ℚ) := by
    have h2 : 2 ≤ k := by
      by_contra! small
      have eq : k=1 := by omega
      subst k
      exact hi (Subsingleton.elim _ _)
    let hook : Nat.Partition k :=
      ⟨(k-1) ::ₘ {1},fun {j} hj => by
        rcases Multiset.mem_cons.mp hj with rfl|hj
        · omega
        · have eq : j=1 := by simpa using hj
          omega,
        by simp; omega⟩
    let B : Matrix (Nat.Partition k) (Nat.Partition k) ℚ :=
      Matrix.of fun ρ κ => (MvPolynomial.psumPart (Fin k) ℚ ρ).coeff
        (Finsupp.equivFunOnFinite.symm fun n : Fin k => ((κ.parts.sort (· ≥ ·))[n.val]?).getD 0)
    have value (r : Nat.Partition k) : B r hook = (r.parts.count 1 : ℚ) :=
      second_power_coefficient h2 hook rfl r
    have nonneg := column_moment B i hook (@StrictlyDominated k) wq
      (fun r => (jack_weight_positive r hq).le) (second_not_below h2 hook rfl i hi)
    change 0 ≤ ∑ r, uq i r * B r hook at nonneg
    simpa only [value] using nonneg
  by_cases column : lam=allOnes (e+f)
  · subst lam
    have result := all_ones_output hq μ ν
    by_cases both : μ=allOnes e ∧ ν=allOnes f
    · exact (result.1 both).le
    · push Not at both
      have other : μ≠allOnes e ∨ ν≠allOnes f := by
        by_cases left : μ=allOnes e
        · exact Or.inr (both left)
        · exact Or.inl left
      exact le_of_eq (result.2 other).symm
  by_cases nearCol : lam.parts ≠ 2 ::ₘ Multiset.replicate (e+f-2) 1
  swap
  · have sign := near_column_output hq he (by omega) μ ν lam (not_ne_iff.mp nearCol)
    by_cases good : (isNear μ ∧ ν=allOnes f) ∨ (μ=allOnes e ∧ isNear ν) ∨ (μ=allOnes e ∧ ν=allOnes f)
    · exact (sign.1 good).le
    · exact le_of_eq (sign.2 good).symm
  by_cases smallColumn : e=1 ∧ ν=allOnes f
  · obtain ⟨rfl,rfl⟩ := smallColumn
    have unit : μ=allOnes 1 := Subsingleton.elim _ _
    subst μ
    exact le_of_eq (column_one_box_off hq f lam column nearCol).symm
  by_cases last : lam = Nat.Partition.indiscrete (e+f)
  · subst lam
    obtain ⟨c,hc,weighted⟩ := (rows (e+f) (by omega)).2.2
    change 0 ≤ ∑ ρ, ∑ σ, uq μ ρ * uq ν σ * uq (Nat.Partition.indiscrete (e+f)) (join ρ σ) *
      wq (join ρ σ)
    have entry (ρ : Nat.Partition e) (σ : Nat.Partition f) :
        uq μ ρ * uq ν σ * uq (Nat.Partition.indiscrete (e+f)) (join ρ σ) * wq (join ρ σ) =
        uq μ ρ * (uq ν σ * c) := by rw [←weighted (join ρ σ)]; ring
    simp_rw [entry,←Finset.mul_sum]
    rw [←Finset.sum_mul,←Finset.sum_mul]
    exact mul_nonneg ((rows e he).1 μ) (mul_nonneg ((rows f (by omega)).1 ν) hc)
  by_cases remaining : lam.parts ≠ (e+f-1) ::ₘ {1}
  swap
  · have result := hook_output_exact hq he (by omega : 0<f) μ ν lam (not_ne_iff.mp remaining)
    by_cases good : (μ=Nat.Partition.indiscrete e ∧ ν=Nat.Partition.indiscrete f) ∨
        (μ=Nat.Partition.indiscrete e ∧ hookParts ν) ∨ (hookParts μ ∧ ν=Nat.Partition.indiscrete f)
    · exact (result.1 good).le
    · exact le_of_eq (result.2 good).symm
  by_cases next : 4 ≤ e+f ∧ lam.parts = (e+f-2) ::ₘ {2}
  · obtain ⟨hdegree,shape⟩ := next
    have nontriv {k : ℕ} (hk : 0<k) (l : Nat.Partition k) (ne : l ≠ Nat.Partition.indiscrete k) :
        2 ≤ k := by
      by_contra! small
      have eq : k=1 := by omega
      subst k
      exact ne (Subsingleton.elim _ _)
    let d := e+f
    have hd : 4≤d := hdegree
    let z := Nat.Partition.indiscrete d
    let s : Nat.Partition d :=
      ⟨(d-1) ::ₘ {1},fun {j} hj => by
        rcases Multiset.mem_cons.mp hj with rfl|hj
        · omega
        · have eq : j=1 := by simpa using hj
          omega,
        by simp; omega⟩
    have zs : z≠s := by
      intro eq
      have count := congrArg (fun p : Nat.Partition d => p.parts.card) eq
      simp [z,s,Nat.Partition.indiscrete_parts (by omega : d≠0)] at count
    have ls : lam≠s := fun h => remaining (congrArg Nat.Partition.parts h)
    let A : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=
      Matrix.of fun ρ κ => (MvPolynomial.psumPart (Fin d) ℚ ρ).coeff
        (Finsupp.equivFunOnFinite.symm fun i : Fin d => ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0)
    let n {k : ℕ} (p : Nat.Partition k) : ℚ := (p.parts.count 1 : ℚ)
    let t {k : ℕ} (p : Nat.Partition k) : ℚ :=
      ((p.parts.map (fun i => 1+Polynomial.X^i : ℕ → ℚ[X])).prod).coeff 2
    have Az (p : Nat.Partition d) : A p z = 1 := single_power_coefficient (by omega) p
    have As (p : Nat.Partition d) : A p s = n p := second_power_coefficient (by omega) s rfl p
    have Al (p : Nat.Partition d) : A p lam = t p := two_row_sample (by omega) (by omega) lam p shape
    obtain ⟨v,off,ev⟩ := residual_expansion A lam (@StrictlyDominated d) wq
    let a := v z
    let b := v s
    let c := v lam
    have weighted (r : Nat.Partition d) : uq lam r*wq r = (a+n r*b)+t r*c := by
      change _ = (v z+n r*v s)+t r*v lam
      rw [ev r,three_term_sum (fun i => A r i*v i) z s lam zs (Ne.symm last) (Ne.symm ls)]
      · rw [Az,As,Al,one_mul]
      · intro i iz is il
        rw [off i (square_tail_below hd lam s i shape rfl iz is il),mul_zero]
    have first : (∑ r : Nat.Partition d, uq lam r * n r) = 0 := by
      have eq := absent_column_zero A lam s (@StrictlyDominated d) wq ls (second_not_below (by omega) s rfl lam last)
      change (∑ r, uq lam r * A r s) = 0 at eq
      simpa only [As] using eq
    have low : (∑ r : Nat.Partition d, uq lam r*(a+n r*b)) = 0 := by
      simp_rw [mul_add,←mul_assoc]
      rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,(rows d (by omega)).2.1 lam last,first]
      ring
    have high : 0 ≤ ∑ r : Nat.Partition d, uq lam r*t r := by
      have eq := column_moment A lam lam (@StrictlyDominated d) wq
        (fun p => (jack_weight_positive p hq).le) (fun h => h.1 rfl)
      change 0 ≤ ∑ r, uq lam r*A r lam at eq
      simpa only [Al] using eq
    have lower_moments {k : ℕ} (hk : 0<k) (i : Nat.Partition k) (hi : i≠Nat.Partition.indiscrete k)
        (hsecond : i.parts≠(k-1) ::ₘ {1}) :
        (∑ r, uq i r*n r) = 0 ∧ 0 ≤ ∑ r, uq i r*t r := by
      have h2 := nontriv hk i hi
      let B : Matrix (Nat.Partition k) (Nat.Partition k) ℚ := Matrix.of fun r v =>
        (MvPolynomial.psumPart (Fin k) ℚ r).coeff (Finsupp.equivFunOnFinite.symm fun j : Fin k =>
          ((v.parts.sort (· ≥ ·))[j.val]?).getD 0)
      let v : Nat.Partition k := ⟨(k-1) ::ₘ {1},fun {j} hj => by
        rcases Multiset.mem_cons.mp hj with rfl|hj
        · omega
        · have : j=1 := by simpa using hj
          omega,
        by simp; omega⟩
      have iv : i≠v := fun h => hsecond (congrArg Nat.Partition.parts h)
      have Bv (r : Nat.Partition k) : B r v=n r := second_power_coefficient h2 v rfl r
      have one := absent_column_zero B i v (@StrictlyDominated k) wq iv (second_not_below h2 v rfl i hi)
      change (∑ r, uq i r*B r v)=0 at one
      simp only [Bv] at one
      refine ⟨one,?_⟩
      by_cases h4 : 4≤k
      · let u : Nat.Partition k := ⟨(k-2) ::ₘ {2},fun {j} hj => by
          rcases Multiset.mem_cons.mp hj with rfl|hj
          · omega
          · have : j=2 := by simpa using hj
            omega,
          by simp; omega⟩
        have Bu (r : Nat.Partition k) : B r u=t r := two_row_sample h2 (by omega) u r rfl
        have two := column_moment B i u (@StrictlyDominated k) wq (fun r => (jack_weight_positive r hq).le)
          (square_tail_not_below h4 u v i rfl rfl hi iv)
        change 0 ≤ ∑ r, uq i r*B r u at two
        simpa only [Bu] using two
      · have small : k=2 ∨ k=3 := by omega
        rcases small with k2|k3
        · have eq (r : Nat.Partition k) : t r=1 := by
            have rev := subset_complement r.parts 2 (by rw [r.parts_sum]; omega)
            rw [r.parts_sum,show k-2=0 by omega] at rev
            exact rev.trans (subset_polynomial_coeffs r.parts (fun _ h => r.parts_pos h)).1
          simpa only [eq,mul_one] using (show 0 ≤ ∑ r, uq i r from (rows k hk).1 i)
        · have eq (r : Nat.Partition k) : t r=n r := by
            have rev := subset_complement r.parts 2 (by rw [r.parts_sum]; omega)
            rw [r.parts_sum,show k-2=1 by omega] at rev
            exact rev.trans (subset_polynomial_coeffs r.parts (fun _ h => r.parts_pos h)).2
          simp_rw [eq]
          exact one.ge
    change 0 ≤ ∑ ρ, ∑ σ, uq μ ρ*uq ν σ*uq lam (join ρ σ)*wq (join ρ σ)
    rcases nonnegative_last_term (uq lam) wq (fun r => a+n r*b) t c
      (fun p => jack_weight_positive p hq) low high weighted with hc|empty
    · have term (ρ : Nat.Partition e) (σ : Nat.Partition f) :
          uq μ ρ*uq ν σ*uq lam (join ρ σ)*wq (join ρ σ) =
            uq μ ρ*uq ν σ*(a+(n ρ+n σ)*b+(t ρ+n ρ*n σ+t σ)*c) := by
        have addn : n (join ρ σ) = n ρ + n σ := by simp [n,join]
        have addt : t (join ρ σ) = t ρ + n ρ*n σ + t σ :=
          subset_union_two _ _ (fun _ h => ρ.parts_pos h) (fun _ h => σ.parts_pos h)
        rw [mul_assoc,weighted,addn,addt]
      simp_rw [term]
      rw [quadratic_convolution (uq μ) (uq ν) n t n t a b c]
      by_cases inputs : (μ ≠ Nat.Partition.indiscrete e ∧ ν ≠ Nat.Partition.indiscrete f) ∨
          (μ ≠ Nat.Partition.indiscrete e ∧ μ.parts ≠ (e-1) ::ₘ {1}) ∨
          (ν ≠ Nat.Partition.indiscrete f ∧ ν.parts ≠ (f-1) ::ₘ {1})
      · rcases inputs with ⟨hm,hn⟩|⟨hm,hs⟩|⟨hn,hs⟩
        · rw [(rows e he).2.1 μ hm,(rows f (by omega)).2.1 ν hn]
          simpa using mul_nonneg (mul_nonneg (moment he μ hm) (moment (by omega) ν hn)) hc
        · obtain ⟨empty1,high2⟩ := lower_moments he μ hm hs
          rw [(rows e he).2.1 μ hm,empty1]
          simpa using mul_nonneg (mul_nonneg high2 ((rows f (by omega)).1 ν)) hc
        · obtain ⟨empty1,high2⟩ := lower_moments (by omega) ν hn hs
          rw [(rows f (by omega)).2.1 ν hn,empty1]
          simpa using mul_nonneg (mul_nonneg ((rows e he).1 μ) high2) hc
      let θ := q⁻¹
      let W {i : ℕ} (p : Nat.Partition i) := (wq p)⁻¹
      let U (i : ℕ) := θ*(i:ℚ)/(θ+(i:ℚ)-1)
      let V (i : ℕ) := θ*(θ+1)*(i:ℚ)*((i:ℚ)-1)/(2*(θ+(i:ℚ)-1)*(θ+(i:ℚ)-2))
      have ht : 0<θ := inv_pos.mpr hq
      obtain ⟨positive_mass,_,subadd⟩ := fixed_part_mean hq
      obtain ⟨mean1,mean2,reg⟩ := square_tail_expectations hq
      have normalize {i : ℕ} (v p : Nat.Partition i) : uq v p = W p*(uq v p*wq p) := by
        dsimp only [W]
        rw [mul_comm (uq v p),←mul_assoc,inv_mul_cancel₀ (jack_weight_positive p hq).ne',one_mul]
      have first_center : (∑ p : Nat.Partition d, uq lam p)=0 := (rows d (by omega)).2.1 lam last
      have ut : 0 < U d := by
        have dpos : 0 < (d:ℚ) := by exact_mod_cast (by omega : 0<d)
        have dst : 1 ≤ (d:ℚ) := by exact_mod_cast (by omega : 1≤d)
        exact div_pos (mul_pos ht dpos) (by linarith)
      have zval : n z=0 := by
        simp [n,z,Nat.Partition.indiscrete_parts (by omega : d≠0),show (1:ℕ)≠d by omega]
      have variance := regression_variance (W (i:=d)) n (U d) z
        (fun p => inv_pos.mpr (jack_weight_positive p hq)) (by rw [zval]; exact ut.ne) (mean1 d (by omega))
      have form (r : Nat.Partition d) : uq lam r=W r*(a+n r*b+t r*c) :=
        (normalize lam r).trans (by rw [weighted])
      obtain ⟨center,coef⟩ := two_centering_equations (uq lam) (W (i:=d)) n t
        (U d) (V d) (U (d-2)) a b c (positive_mass d) first_center first form
        (mean1 d (by omega)) (mean2 d (by omega)) (reg d (by omega)) variance
      let S {i : ℕ} (l : Nat.Partition i) := ∑ p, uq l p
      let K {i : ℕ} (l : Nat.Partition i) := ∑ p, uq l p*n p
      let T {i : ℕ} (l : Nat.Partition i) := ∑ p, uq l p*t p
      have row_means (i : ℕ) (hi : 0 < i) :
          K (Nat.Partition.indiscrete i)=S (Nat.Partition.indiscrete i)*U i ∧
          T (Nat.Partition.indiscrete i)=S (Nat.Partition.indiscrete i)*V i := by
        obtain ⟨v,_,formula⟩ := (rows i hi).2.2
        exact ⟨constant_weighted_mean _ wq n (U i) v (fun p => (jack_weight_positive p hq).ne')
          formula (mean1 i hi),constant_weighted_mean _ wq t (V i) v
          (fun p => (jack_weight_positive p hq).ne') formula (mean2 i hi)⟩
      have hook_means (i : ℕ) (hi : 0 < i) (l : Nat.Partition i) (ne : l≠Nat.Partition.indiscrete i)
          (shape' : l.parts=(i-1) ::ₘ {1}) : T l=U (i-2)*K l := by
        have hi2 := nontriv hi l ne
        let B : Matrix (Nat.Partition i) (Nat.Partition i) ℚ :=
          Matrix.of fun ρ κ => (MvPolynomial.psumPart (Fin i) ℚ ρ).coeff
            (Finsupp.equivFunOnFinite.symm fun j : Fin i => ((κ.parts.sort (· ≥ ·))[j.val]?).getD 0)
        obtain ⟨a',b',id⟩ := two_columns B (Nat.Partition.indiscrete i) l ne (@StrictlyDominated i) wq
          (below_second hi2 l shape')
        have affine (r : Nat.Partition i) : uq l r=W r*(a'+n r*b') := by
          have bz : B r (Nat.Partition.indiscrete i) = 1 := single_power_coefficient hi r
          have bl : B r l=n r := second_power_coefficient hi2 l shape' r
          rw [normalize l r]
          have eq : uq l r*wq r=a'+n r*b' := by simpa only [bz,bl,one_mul] using id r
          rw [eq]
        exact regression_affine_input (uq l) (W (i:=i)) n t (U i) (U (i-2)) a' b'
          (positive_mass i) ((rows i hi).2.1 l ne) affine (mean1 i hi) (reg i hi2)
      have mixed_sign (i j : ℕ) (hj : 2≤j) (sum : i+j=d) : 0 ≤ b+(U i+U (j-2))*c := by
        have same (k : ℕ) : (k:ℚ)*θ/(θ+((k-1:ℕ):ℚ)) = U k := by
          cases k with
          | zero => simp [U]
          | succ k => simp only [U,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]; ring_nf
        have le := subadd i (j-2)
        change ((i+(j-2):ℕ):ℚ)*θ/(θ+(((i+(j-2)-1):ℕ):ℚ)) ≤
          (i:ℚ)*θ/(θ+((i-1:ℕ):ℚ))+((j-2:ℕ):ℚ)*θ/(θ+((j-2-1:ℕ):ℚ)) at le
        simp only [same,show i+(j-2)=d-2 by omega] at le
        linarith only [coef,mul_le_mul_of_nonneg_right le hc]
      change 0 ≤ S μ*S ν*a + (K μ*S ν + S μ*K ν)*b +
        (T μ*S ν + K μ*K ν + S μ*T ν)*c
      by_cases left : μ=Nat.Partition.indiscrete e
      · subst μ
        obtain ⟨ke,te⟩ := row_means e he
        by_cases right : ν=Nat.Partition.indiscrete f
        · subst ν
          obtain ⟨kf,tf⟩ := row_means f (by omega)
          have one_or_two (i : ℕ) (hi : 0 < i) : (i:ℚ)=1 ∨ 2≤(i:ℚ) := by
            by_cases eq : i=1
            · left; exact_mod_cast eq
            · right; exact_mod_cast (by omega : 2 ≤ i)
          have bound : 0 ≤ V e+V f+U e*U f-V d-U (d-2)*(U e+U f-U d) := by
            have h := top_pair_square_tail θ (e:ℚ) (f:ℚ) ht (by exact_mod_cast he)
              (by exact_mod_cast (show 1≤f by omega)) (by exact_mod_cast hdegree)
              (one_or_two e he) (one_or_two f (by omega))
            simpa only [V,U,d,Nat.cast_add,Nat.cast_sub (by omega : 2≤e+f),Nat.cast_ofNat] using h
          have nonneg : 0 ≤ a+(U e+U f)*b+(V e+V f+U e*U f)*c := by
            calc
              0 ≤ (V e+V f+U e*U f-V d-U (d-2)*(U e+U f-U d))*c := mul_nonneg bound hc
              _ = _ := by linear_combination -center - (U e+U f-U d)*coef
          rw [ke,te,kf,tf]
          have pos := mul_nonneg (mul_nonneg ((rows e he).1 (Nat.Partition.indiscrete e)) ((rows f (by omega)).1 (Nat.Partition.indiscrete f))) nonneg
          change 0 ≤ S (Nat.Partition.indiscrete e)*S (Nat.Partition.indiscrete f)*_ at pos
          linarith only [pos]
        · have shapeν : ν.parts=(f-1) ::ₘ {1} := by by_contra bad; exact inputs (Or.inr (Or.inr ⟨right,bad⟩))
          have zero : S ν=0 := (rows f (by omega)).2.1 ν right
          have secondν := hook_means f (by omega) ν right shapeν
          rw [zero,ke,secondν]
          have sign := mixed_sign e f (nontriv (by omega) ν right) rfl
          have pos := mul_nonneg (mul_nonneg ((rows e he).1 (Nat.Partition.indiscrete e)) (moment (by omega) ν right)) sign
          change 0 ≤ S (Nat.Partition.indiscrete e)*K ν*_ at pos
          linarith only [pos]
      · have right : ν=Nat.Partition.indiscrete f := by by_contra bad; exact inputs (Or.inl ⟨left,bad⟩)
        have shapeμ : μ.parts=(e-1) ::ₘ {1} := by by_contra bad; exact inputs (Or.inr (Or.inl ⟨left,bad⟩))
        subst ν
        have zero : S μ=0 := (rows e he).2.1 μ left
        have secondμ := hook_means e he μ left shapeμ
        obtain ⟨kf,_⟩ := row_means f (by omega)
        rw [zero,kf,secondμ]
        have sign := mixed_sign f e (nontriv he μ left) (by dsimp [d]; omega)
        have pos := mul_nonneg (mul_nonneg (moment he μ left) ((rows f (by omega)).1 (Nat.Partition.indiscrete f))) sign
        change 0 ≤ K μ*S (Nat.Partition.indiscrete f)*_ at pos
        linarith only [pos]
    · simp [empty]
  by_cases outside : μ = Nat.Partition.indiscrete e ∧ ν = Nat.Partition.indiscrete f ∧
      ∃ κ : Nat.Partition (e+f), κ.parts = f ::ₘ {e} ∧ ¬StrictlyDominated κ lam
  · obtain ⟨rfl,rfl,κ,hκ,hd⟩ := outside
    exact (single_row_product_support e f he hef hq lam κ hκ hd).1
  have hc (v : ℚ) : φ (C v) = v := by simp [φ]
  have hw {d : ℕ} (ρ : Nat.Partition d) : φ (w ρ) = wq ρ := by simp [φ, w, wq]
  have hg {d : ℕ} (i j : Nat.Partition d) : φ (g i j) = gq i j := by
    simp only [g, gq, map_sum, map_mul, hc, hw]
  have hM {d : ℕ} (l : Nat.Partition d) : (M l).map φ = Mq l := by
    ext i j
    exact hg i.val j.val
  have hM' {d : ℕ} (l : Nat.Partition d) : φ.mapMatrix (M l) = Mq l := hM l
  have hu {d : ℕ} (l ρ : Nat.Partition d) : φ (u l ρ) = uq l ρ := by
    simp only [u, uq, map_sub, map_mul, map_sum, φ.map_det, map_cramer_entry, hM', hM, hg, hc]
  have specialized : φ P = ∑ ρ, ∑ σ, uq μ ρ * uq ν σ * uq lam (join ρ σ) * wq (join ρ σ) := by
    simp only [P, map_sum, map_mul, hu, hw]
  have wzero (ρ : Nat.Partition e) (σ : Nat.Partition f) : (evalRingHom (0 : ℚ)) (w (join ρ σ)) = 0 := by
    have hcard : (join ρ σ).parts.card ≠ 0 := by
      intro eq
      have hempty := Multiset.card_eq_zero.mp eq
      have total := (join ρ σ).parts_sum
      rw [hempty] at total
      simp only [Multiset.sum_zero] at total
      omega
    simp [w, hcard]
  have pzero : P.eval 0 = 0 := by
    change evalRingHom (0 : ℚ) P = 0
    simp only [P, map_sum, map_mul, wzero, mul_zero, Finset.sum_const_zero]
  let F := P.map (Rat.castHom ℝ)
  have hcast (s : ℚ) : F.eval ((Rat.castHom ℝ) s) = (Rat.castHom ℝ) (P.eval s) := by
    dsimp only [F]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hz : F.eval 0 = 0 := by simpa only [map_zero, pzero] using hcast 0
  have hl : 0 ≤ P.leadingCoeff := hlead e f he hef μ ν lam last column nearCol smallColumn remaining next outside
  have hFlead : 0 ≤ F.leadingCoeff := by
    change 0 ≤ (P.map (Rat.castHom ℝ)).leadingCoeff
    rw [leadingCoeff_map_of_injective (Rat.castHom ℝ).injective]
    change (0 : ℝ) ≤ ((P.leadingCoeff : ℚ) : ℝ)
    exact_mod_cast hl
  have hFcrit := hcrit e f he hef μ ν lam last column nearCol smallColumn remaining next outside
  have hF := critical_nonneg F hz.ge hFlead hFcrit (q : ℝ) (by exact_mod_cast hq.le)
  change 0 ≤ F.eval ((Rat.castHom ℝ) q) at hF
  rw [hcast] at hF
  change (0 : ℝ) ≤ ((P.eval q : ℚ) : ℝ) at hF
  have hp : 0 ≤ φ P := by change 0 ≤ P.eval q; exact_mod_cast hF
  rw [specialized] at hp
  exact hp

end OMA.R_mo_169046_R1_H3_R1
