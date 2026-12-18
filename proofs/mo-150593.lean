import OMAStatements.S_mo_150593

open Polynomial OMA.S_mo_150593
open scoped BigOperators
namespace FlagProof

noncomputable def tail {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) : Polynomial R :=
  1 + ∑ j, monomial (j.val + 1) (a j)
lemma tail_bound {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) : (tail a).natDegree ≤ d := by
  unfold tail
  have hs : (∑ j, monomial (j.val + 1) (a j)).natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ (fun j _ => (natDegree_monomial_le _).trans j.isLt)
  exact (natDegree_add_le _ _).trans (max_le (by simp) hs)
@[simp] lemma tail_zero {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) : (tail a).coeff 0 = 1 := by
  simp [tail, coeff_monomial]
@[simp] lemma tail_pos {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) (j : Fin d) : (tail a).coeff (j.val + 1) = a j := by
  rw [tail, coeff_add, coeff_one, if_neg (by omega), zero_add, finsetSum_coeff]
  simp only [coeff_monomial, Nat.add_right_cancel_iff, ← Fin.ext_iff]
  simp
@[simp] lemma tail_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ} (a : Fin d → R) :
    (tail a).map f = tail (f ∘ a) := by simp [tail, Polynomial.map_add, Polynomial.map_sum]
noncomputable def front {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) := reflect d (tail a)
lemma front_bound {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) : (front a).natDegree ≤ d :=
  natDegree_reflect_le.trans (max_le le_rfl (tail_bound a))
@[simp] lemma front_top {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) : (front a).coeff d = 1 := by simp [front, revAt_le]
lemma front_degree {R : Type} [CommRing R] [Nontrivial R] {d : ℕ} (a : Fin d → R) : (front a).natDegree = d :=
  le_antisymm (front_bound a) (le_natDegree_of_ne_zero (by simp))
lemma front_monic {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) : (front a).Monic := by
  nontriviality R
  rw [Monic, leadingCoeff, front_degree, front_top]
@[simp] lemma front_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ} (a : Fin d → R) :
    (front a).map f = front (f ∘ a) := by simp [front, ← reflect_map]
@[simp] lemma front_pos {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) (j : Fin d) : (front a).coeff (d - (j.val + 1)) = a j := by
  rw [front, coeff_reflect, revAt_le (Nat.sub_le ..), Nat.sub_sub_self j.isLt, tail_pos]
lemma front_eta {R : Type} [CommRing R] {d : ℕ} (p : Polynomial R) (h : p.natDegree ≤ d) (hc : p.coeff d = 1) :
    front (fun j : Fin d => p.coeff (d - (j.val + 1))) = p := by
  ext k
  rcases lt_trichotomy k d with hk | rfl | hk
  · let j : Fin d := ⟨d - k - 1, by omega⟩
    have hj : d - (j.val + 1) = k := by dsimp [j]; omega
    rw [← hj, front_pos]
  · simp [hc]
  · rw [coeff_eq_zero_of_natDegree_lt ((front_bound _).trans_lt hk), coeff_eq_zero_of_natDegree_lt (h.trans_lt hk)]

abbrev Box (d m : ℕ) := (i : Fin d) → Fin (m + i.val + 1)
abbrev Small (d m : ℕ) := {a : Fin d → ℕ // ∑ i, a i ≤ m}
def lastEquiv {r : ℕ} (B : Fin (r+1) → Type) : ((i : Fin (r+1)) → B i) ≃ B (Fin.last r) × ((i : Fin r) → B i.castSucc) where
  toFun a := (a (Fin.last r), fun i => a i.castSucc)
  invFun a := Fin.lastCases a.1 a.2
  left_inv a := by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv a := by ext <;> simp

structure Split (R : Type) [CommRing R] (m d : ℕ) (p : Polynomial R) where
  A : Type
  cr : CommRing A
  nt : Nontrivial A
  alg : Algebra R A
  roots : Fin d → A
  divides : (∏ i, (X - C (roots i))) ∣ p.map (algebraMap R A)
  lift : ∀ {S : Type} [CommRing S] (f : R →+* S) (x : Fin d → S), (∏ i, (X - C (x i))) ∣ p.map f → A →+* S
  lift_base : ∀ {S : Type} [CommRing S] (f : R →+* S) (x : Fin d → S) (h) (a : R), lift f x h (algebraMap R A a) = f a
  lift_root : ∀ {S : Type} [CommRing S] (f : R →+* S) (x : Fin d → S) (h) (i : Fin d), lift f x h (roots i) = x i
  uniq : ∀ {S : Type} [CommRing S] (f g : A →+* S),
    (∀ a : R, f (algebraMap R A a) = g (algebraMap R A a)) → (∀ i, f (roots i) = g (roots i)) → f = g
  basis : Module.Basis (Box d m) R A
  basis_eq : ∀ e, basis e = ∏ i, roots i ^ (e i).val
instance {R : Type} [CommRing R] {d m : ℕ} {p : Polynomial R} (s : Split R m d p) : CommRing s.A := s.cr
instance {R : Type} [CommRing R] {d m : ℕ} {p : Polynomial R} (s : Split R m d p) : Nontrivial s.A := s.nt
instance {R : Type} [CommRing R] {d m : ℕ} {p : Polynomial R} (s : Split R m d p) : Algebra R s.A := s.alg
lemma rootDiv {R : Type} [CommRing R] [Nontrivial R] (a : R) (p : Polynomial R) (hp : p.Monic) (h : p.eval a = 0) :
    (p /ₘ (X - C a)).Monic ∧ (p /ₘ (X - C a)).natDegree = p.natDegree - 1 ∧ p = (X - C a) * (p /ₘ (X - C a)) := by
  obtain ⟨q, hq⟩ := (dvd_iff_isRoot.mpr h : (X - C a) ∣ p)
  rw [hq, mul_divByMonic_cancel_left _ (monic_X_sub_C a)]
  have hmq := (monic_X_sub_C a).of_mul_monic_left (hq ▸ hp)
  simp [hmq, (monic_X_sub_C a).natDegree_mul hmq]
lemma mapLinear {A B : Type} [CommRing A] [CommRing B] {ι : Type} [Fintype ι] (f : A →+* B) (x : ι → A) :
    (∏ i, (X - C (x i))).map f = ∏ i, (X - C (f (x i))) := by rw [Polynomial.map_prod]; simp
lemma cancel_monic {R : Type} [CommRing R] {t a b : Polynomial R} (ht : t.Monic) (h : t * a = t * b) : a = b := by
  have he : (t * a) /ₘ t = (t * b) /ₘ t := congrArg (fun z => z /ₘ t) h
  rw [mul_divByMonic_cancel_left _ ht, mul_divByMonic_cancel_left _ ht] at he
  exact he

set_option maxHeartbeats 3000000 in
noncomputable def makeSplit (m d : ℕ) {R : Type} [CommRing R] [Nontrivial R]
    (p : Polynomial R) (hp : p.Monic) (hd : p.natDegree = m+d) : Split R m d p := by
  classical
  induction d generalizing R with
  | zero =>
    let b := Module.Basis.singleton Unit R
    let e : Unit ≃ Box 0 m := Equiv.ofUnique _ _
    refine ⟨R, inferInstance, inferInstance, inferInstance, Fin.elim0, by simp, fun f _ _ => f, ?_, ?_, ?_, b.reindex e, ?_⟩
    · intros; rfl
    · intro S _ f x h i; exact i.elim0
    · intro S _ f g h _; exact RingHom.ext h
    · intro a; simp [b]
  | succ d ih =>
    let B := AdjoinRoot p
    let z : B := AdjoinRoot.root p
    let u : R →+* B := AdjoinRoot.of p
    letI : Nontrivial B := by
      apply nontrivial_of_ne (1 : AdjoinRoot p) 0
      simpa only [map_one] using AdjoinRoot.mk_ne_zero_of_natDegree_lt hp one_ne_zero (by rw [natDegree_one, hd]; omega)
    let q := (p.map u) /ₘ (X - C z)
    obtain ⟨hq, hqd, hfac⟩ := rootDiv z (p.map u) (hp.map u) (by rw [eval_map]; exact AdjoinRoot.eval₂_root p)
    change q.Monic at hq
    change q.natDegree = _ at hqd
    change p.map u = (X - C z) * q at hfac
    rw [hp.natDegree_map, hd, ← Nat.add_assoc, Nat.add_sub_cancel] at hqd
    let T := ih q hq hqd
    let v := algebraMap B T.A
    letI : Algebra R T.A := (v.comp u).toAlgebra
    letI : IsScalarTower R B T.A := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let y : Fin (d+1) → T.A := Fin.snoc T.roots (v z)
    have hs : (∏ i, (X - C (y i))) ∣ p.map (v.comp u) := by
      rw [← Polynomial.map_map, hfac, Polynomial.map_mul, Fin.prod_univ_castSucc]
      simp only [y, Fin.snoc_last, Fin.snoc_castSucc, Polynomial.map_sub, map_X, map_C]
      rw [mul_comm (_ : Polynomial T.A) (X - C (v z))]
      exact mul_dvd_mul_left _ T.divides
    have aux {S : Type} [CommRing S] (f : R →+* S) (x : Fin (d+1) → S)
        (h : (∏ i, (X - C (x i))) ∣ p.map f) : p.eval₂ f (x (Fin.last d)) = 0 := by
      rw [← eval_map]
      apply dvd_iff_isRoot.mp
      apply dvd_trans _ h
      rw [Fin.prod_univ_castSucc]
      exact dvd_mul_left _ _
    let l {S : Type} [CommRing S] (f : R →+* S) (x : Fin (d+1) → S)
        (h : (∏ i, (X - C (x i))) ∣ p.map f) : B →+* S := AdjoinRoot.lift f _ (aux f x h)
    have lh {S : Type} [CommRing S] (f : R →+* S) (x : Fin (d+1) → S)
        (h : (∏ i, (X - C (x i))) ∣ p.map f) : (∏ i : Fin d, (X - C (x i.castSucc))) ∣ q.map (l f x h) := by
      have hc : (l f x h).comp u = f := RingHom.ext fun a => AdjoinRoot.lift_of (aux f x h)
      have hh := congrArg (Polynomial.map (l f x h)) hfac
      rw [Polynomial.map_map, hc, Polynomial.map_mul] at hh
      have hz : l f x h z = x (Fin.last d) := AdjoinRoot.lift_root (aux f x h)
      rw [Polynomial.map_sub, map_X, map_C, hz] at hh
      let s : Polynomial S := Exists.choose h
      have hh' : (X - C (x (Fin.last d))) * q.map (l f x h) = (∏ i, (X - C (x i))) * s := hh.symm.trans (Exists.choose_spec h)
      rw [Fin.prod_univ_castSucc, mul_comm (∏ i : Fin d, _), mul_assoc] at hh'
      exact ⟨s, cancel_monic (monic_X_sub_C (x (Fin.last d))) hh'⟩
    let L {S : Type} [CommRing S] (f : R →+* S) (x : Fin (d+1) → S)
        (h : (∏ i, (X - C (x i))) ∣ p.map f) : T.A →+* S := T.lift (l f x h) _ (lh f x h)
    let bp := (AdjoinRoot.powerBasis' hp).basis.reindex (finCongr hd)
    refine ⟨T.A, inferInstance, inferInstance, inferInstance, y, hs, @L, ?_, ?_, ?_,
      (bp.smulTower T.basis).reindex (lastEquiv (fun i : Fin (d+1) => Fin (m+i.val+1))).symm, ?_⟩
    · intro S _ f x h a; exact (T.lift_base ..).trans (AdjoinRoot.lift_of (aux f x h))
    · intro S _ f x h i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact (congrArg (L f x h) (Fin.snoc_last ..)).trans ((T.lift_base ..).trans (AdjoinRoot.lift_root (aux f x h)))
      · exact (congrArg (L f x h) (Fin.snoc_castSucc ..)).trans (T.lift_root ..)
    · intro S _ f g hb hr
      apply T.uniq _ _ _ (fun i => by simpa only [y, Fin.snoc_castSucc] using hr i.castSucc)
      intro a
      have hu : f.comp v = g.comp v := AdjoinRoot.ringHom_ext (RingHom.ext hb) (by
        change f (v z) = g (v z)
        simpa only [y, Fin.snoc_last] using hr (Fin.last d))
      exact DFunLike.congr_fun hu a
    · intro e
      rw [Module.Basis.reindex_apply, Module.Basis.smulTower_apply, Algebra.smul_def, T.basis_eq, Fin.prod_univ_castSucc, mul_comm]
      simp [bp, lastEquiv, y, v, z, finCongr] <;> rfl

section Independence
open MvPolynomial
lemma degree_esymm {R : Type} [CommRing R] [Nontrivial R] {d : ℕ} (i : Fin d) (j : ℕ) :
    (esymm (Fin d) R j).degreeOf i ≤ 1 := by
  classical
  unfold esymm
  apply (degreeOf_sum_le ..).trans
  apply Finset.sup_le
  intro t ht
  apply (degreeOf_prod_le ..).trans
  simp only [degreeOf_X]
  rw [Finset.sum_ite_eq]
  split <;> omega
noncomputable def elem {R : Type} [CommRing R] {d : ℕ} (j : Fin d) : MvPolynomial (Fin d) R :=
  MvPolynomial.C ((-1) ^ (j.val + 1)) * esymm (Fin d) R (j.val + 1)
lemma elem_inj (R : Type) [CommRing R] (d : ℕ) : Function.Injective (MvPolynomial.aeval (R := R) (elem (R := R) (d := d))) := by
  let s : MvPolynomial (Fin d) R →ₐ[R] MvPolynomial (Fin d) R :=
    MvPolynomial.aeval fun j => MvPolynomial.C ((-1) ^ (j.val + 1)) * MvPolynomial.X j
  have hs : s.comp s = AlgHom.id R _ := by ext j; simp [s, ← mul_assoc, ← mul_pow]
  let f : MvPolynomial (Fin d) R →ₐ[R] MvPolynomial (Fin d) R := (symmetricSubalgebra (Fin d) R).val.comp (esymmAlgHom (Fin d) R d)
  have hf : MvPolynomial.aeval (elem (R := R) (d := d)) = f.comp s := by ext j; simp [elem, f, s, esymmAlgHom]
  rw [hf]
  apply (Subtype.val_injective.comp (esymmAlgHom_fin_injective R le_rfl)).comp
  intro a b hab
  have h (q : MvPolynomial (Fin d) R) : s (s q) = q := DFunLike.congr_fun hs q
  exact (h a).symm.trans ((congrArg (fun z => s z) hab).trans (h b))
lemma independent_box {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (d m : ℕ)
    (x : Fin d → A) (b : Module.Basis (Box d m) R A) (hb : ∀ e, b e = ∏ i, x i ^ (e i).val)
    (p : MvPolynomial (Fin d) R) (hp : ∀ t ∈ p.support, ∀ i, t i ≤ m) (hz : MvPolynomial.aeval x p = 0) : p = 0 := by
  classical
  let e (t : { t // t ∈ p.support }) : Box d m := fun i => ⟨t.val i, by have := hp _ t.property i; omega⟩
  have he : Function.Injective e := by
    intro u v h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  have hh : ∑ t : { t // t ∈ p.support }, MvPolynomial.coeff t.val p • b (e t) = 0 := by
    rw [p.as_sum, map_sum, ← Finset.sum_attach] at hz
    convert hz using 1
    apply Finset.sum_congr rfl
    intro t ht
    rw [hb, MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod_fintype]
    simp
  apply MvPolynomial.ext
  intro t
  rw [MvPolynomial.coeff_zero]
  by_contra ht
  let s : { t // t ∈ p.support } := ⟨t, mem_support_iff.mpr ht⟩
  have hc := congrArg (fun v => b.coord (e s) v) hh
  simp only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, he.eq_iff,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_zero] at hc
  exact ht hc
lemma independent_elem {R A : Type} [CommRing R] [Nontrivial R] [CommRing A] [Algebra R A] (d m : ℕ)
    (x : Fin d → A) (b : Module.Basis (Box d m) R A) (hb : ∀ e, b e = ∏ i, x i ^ (e i).val) :
    LinearIndependent R (fun a : Small d m => ∏ j : Fin d, (MvPolynomial.aeval x (elem (R := R) j)) ^ a.val j) := by
  classical
  let h := MvPolynomial.aeval (R := R) (elem (R := R) (d := d))
  let dmap (a : Small d m) := Finsupp.equivFunOnFinite.symm a.val
  have hi : Function.Injective dmap := fun a b hab => Subtype.ext (Finsupp.equivFunOnFinite.symm.injective hab)
  let w (a : Small d m) : MvPolynomial (Fin d) R := MvPolynomial.monomial (dmap a) 1
  have hw : LinearIndependent R w := (basisMonomials (Fin d) R).linearIndependent.comp _ hi
  have hwm (a : Small d m) : w a = ∏ j, MvPolynomial.X j ^ a.val j := by
    change MvPolynomial.monomial (dmap a) 1 = _
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [linearIndependent_iff'] at hw ⊢
  intro s c hc a ha
  apply hw s c _ a ha
  apply elem_inj R d
  rw [map_zero]
  apply independent_box d m x b hb
  · suffices hh : ∀ i, (h (∑ j ∈ s, c j • w j)).degreeOf i ≤ m from fun t ht i => degreeOf_le_iff.mp (hh i) t ht
    intro i
    rw [map_sum]
    refine (degreeOf_sum_le ..).trans (Finset.sup_le fun j hj => ?_)
    rw [hwm, Algebra.smul_def, map_mul, AlgHom.commutes, map_prod]
    apply (degreeOf_C_mul_le ..).trans
    apply (degreeOf_prod_le ..).trans
    refine (Finset.sum_le_sum fun k _ => ?_).trans j.property
    rw [map_pow, show h (MvPolynomial.X k) = elem k from MvPolynomial.aeval_X _ _]
    apply (degreeOf_pow_le ..).trans
    simpa only [mul_one, elem] using Nat.mul_le_mul_left (j.val k) ((degreeOf_C_mul_le ..).trans (degree_esymm ..))
  · simpa only [map_sum, map_smul, hwm, map_prod, map_pow, MvPolynomial.aeval_X] using hc
end Independence

noncomputable def bars (d m : ℕ) : Small d m ≃ {a : Option (Fin d) → ℕ // ∑ i, a i = m} where
  toFun a := ⟨fun i => i.elim (m - ∑ j, a.val j) a.val, by rw [Fintype.sum_option]; exact Nat.sub_add_cancel a.property⟩
  invFun a := ⟨fun i => a.val (some i), by
    have ha := a.property
    rw [Fintype.sum_option] at ha
    change (∑ i, a.val (some i)) ≤ m
    omega⟩
  left_inv a := Subtype.ext rfl
  right_inv a := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      have ha := a.property
      rw [Fintype.sum_option] at ha
      change m - (∑ i : Fin d, a.val (some i)) = a.val none
      omega
    | some i => rfl
lemma cardSmall (d m : ℕ) : Nat.card (Small d m) = (m+d).choose m := by
  rw [Nat.card_congr ((bars d m).trans (Sym.equivNatSumOfFintype _ m).symm), Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]
  simp [Nat.add_comm]
lemma finiteSmall (d m : ℕ) : Finite (Small d m) :=
  Finite.of_equiv (Sym (Option (Fin d)) m) ((Sym.equivNatSumOfFintype _ m).trans (bars d m).symm)
lemma cardBox (d m : ℕ) : Nat.card (Box d m) = (m+d).choose m * d.factorial := by
  have he (k : ℕ) : (∏ i : Fin k, (m + i.val + 1)) * m.factorial = (m+k).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.prod_univ_castSucc]
      change (∏ i : Fin k, (m + i.val + 1)) * (m+k+1) * m.factorial = (m+(k+1)).factorial
      rw [mul_right_comm, ih, ← Nat.add_assoc, Nat.factorial_succ, mul_comm]
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_fin]
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m)
  rw [he, mul_right_comm]
  exact (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m d)).symm.trans (by simp)
lemma cardBasis {ι R A : Type} [Semiring R] [AddCommMonoid A] [Module R A] [Finite ι]
    (b : Module.Basis ι R A) : Nat.card A = Nat.card R ^ Nat.card ι := by
  classical
  letI := Fintype.ofFinite ι
  exact (Nat.card_congr b.equivFun.toEquiv).trans Nat.card_fun
lemma relativeBase {R Q A T : Type} [CommRing R] [Finite R] [CommRing Q] [Algebra R Q] [Finite Q]
    [CommRing A] [Algebra R A] [CommRing T] [Algebra Q T] (d m : ℕ) (e : A ≃ T)
    (b : Module.Basis (Box d m) R A) (c : Module.Basis (Box d 0) Q T) (f : Small d m → Q) (hf : LinearIndependent R f) :
    ∃ bq : Module.Basis (Small d m) R Q, ∀ a, bq a = f a := by
  classical
  letI := finiteSmall d m
  have h := (cardBasis c).symm.trans ((Nat.card_congr e).symm.trans (cardBasis b))
  rw [cardBox, cardBox, Nat.zero_add, Nat.choose_zero_right, one_mul, pow_mul] at h
  have hq : Nat.card Q = Nat.card R ^ Nat.card (Small d m) := by
    rw [cardSmall]
    exact pow_left_injective (Nat.factorial_pos d).ne' h
  refine ⟨Module.Basis.mk hf ?_, fun a => Module.Basis.mk_apply hf _ a⟩
  let l := Finsupp.linearCombination R f
  have hcard : Nat.card (Small d m →₀ R) = Nat.card Q := by
    rw [hq, Nat.card_congr Finsupp.equivFunOnFinite, Nat.card_fun]
  letI : Finite (Small d m →₀ R) := Finite.of_equiv (Small d m → R) Finsupp.equivFunOnFinite.symm
  letI := Fintype.ofFinite (Small d m →₀ R)
  letI := Fintype.ofFinite Q
  let E : (Small d m →₀ R) ≃ Q := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hcard)
  have hs : Function.Surjective (E.symm ∘ l) := Finite.injective_iff_surjective.mp (E.symm.injective.comp hf)
  have hl : Function.Surjective l := by
    intro x
    obtain ⟨y, hy⟩ := hs (E.symm x)
    exact ⟨y, E.symm.injective hy⟩
  rw [← Finsupp.range_linearCombination]
  exact top_le_iff.mpr (LinearMap.range_eq_top.mpr hl)

abbrev Vars (R : Type) [CommRing R] (d : ℕ) := MvPolynomial (Fin d) R
noncomputable def remn {R : Type} [CommRing R] {d : ℕ} (p : Polynomial R) : Polynomial (Vars R d) := p.map MvPolynomial.C %ₘ front MvPolynomial.X
noncomputable def factorIdeal {R : Type} [CommRing R] (d : ℕ) (p : Polynomial R) : Ideal (Vars R d) := Ideal.span (Set.range fun k : ℕ => (remn p).coeff k)
abbrev Q {R : Type} [CommRing R] (d : ℕ) (p : Polynomial R) := Vars R d ⧸ factorIdeal d p
noncomputable def gen {R : Type} [CommRing R] {d : ℕ} (p : Polynomial R) (i : Fin d) : Q d p := Ideal.Quotient.mk (factorIdeal d p) (MvPolynomial.X i)
lemma gen_dvd {R : Type} [CommRing R] {d : ℕ} (p : Polynomial R) : front (gen (d := d) p) ∣ p.map (algebraMap R (Q d p)) := by
  let f := Ideal.Quotient.mk (factorIdeal d p)
  have h : (remn (d := d) p).map f = 0 := by
    ext k
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨k, rfl⟩
  unfold remn at h
  rw [map_modByMonic f (front_monic _), Polynomial.map_map, front_map] at h
  exact (modByMonic_eq_zero_iff_dvd (front_monic _)).mp h
noncomputable def facLift {R S : Type} [CommRing R] [CommRing S] {d : ℕ} (p : Polynomial R)
    (f : R →+* S) (a : Fin d → S) (h : front a ∣ p.map f) : Q d p →+* S := by
  let g := MvPolynomial.eval₂Hom f a
  refine Ideal.Quotient.lift _ g ?_
  intro v hv
  apply (Ideal.span_le.mpr ?_ : factorIdeal d p ≤ RingHom.ker g) hv
  rintro _ ⟨k, rfl⟩
  change g ((remn p).coeff k) = 0
  rw [← coeff_map, remn, map_modByMonic g (front_monic _), Polynomial.map_map, front_map]
  have hh : g.comp MvPolynomial.C = f := RingHom.ext fun x => MvPolynomial.eval₂Hom_C _ _ _
  have hg : g ∘ MvPolynomial.X = a := funext fun j => MvPolynomial.eval₂Hom_X' _ _ _
  rw [hh, hg, (modByMonic_eq_zero_iff_dvd (front_monic _)).mpr h, coeff_zero]
@[simp] lemma facLift_gen {R S : Type} [CommRing R] [CommRing S] {d : ℕ} (p : Polynomial R)
    (f : R →+* S) (a : Fin d → S) (h : front a ∣ p.map f) (i : Fin d) : facLift p f a h (gen p i) = a i := by
  change MvPolynomial.eval₂Hom f a (MvPolynomial.X i) = a i
  exact MvPolynomial.eval₂Hom_X' _ _ _
@[simp] lemma facLift_base {R S : Type} [CommRing R] [CommRing S] {d : ℕ} (p : Polynomial R)
    (f : R →+* S) (a : Fin d → S) (h : front a ∣ p.map f) (u : R) : facLift p f a h (algebraMap R (Q d p) u) = f u := by
  change MvPolynomial.eval₂Hom f a (MvPolynomial.C u) = f u
  exact MvPolynomial.eval₂Hom_C _ _ _
lemma facUniq {R S : Type} [CommRing R] [CommRing S] {d : ℕ} (p : Polynomial R)
    (f g : Q d p →+* S) (hb : ∀ u : R, f (algebraMap R (Q d p) u) = g (algebraMap R (Q d p) u))
    (ha : ∀ i, f (gen p i) = g (gen p i)) : f = g := by
  have hh : f.comp (Ideal.Quotient.mk (factorIdeal d p)) = g.comp (Ideal.Quotient.mk (factorIdeal d p)) := by
    apply MvPolynomial.ringHom_ext
    · exact hb
    · exact ha
  apply RingHom.ext
  intro v
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
  exact DFunLike.congr_fun hh q
lemma elem_coeff {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {d : ℕ} (x : Fin d → A) (j : Fin d) :
    (∏ i, (X - C (x i))).coeff (d - (j.val+1)) = MvPolynomial.aeval x (elem (R := R) j) := by
  let l := (Finset.univ : Finset (Fin d)).val.map x
  have hl : l.card = d := by simp [l]
  have he := Multiset.prod_X_sub_C_coeff l (k := d-(j.val+1)) (by rw [hl]; exact Nat.sub_le ..)
  rw [hl, Nat.sub_sub_self j.isLt] at he
  simpa [l, elem, ← Finset.prod_def, Multiset.map_map, Function.comp_def, MvPolynomial.aeval_esymm_eq_multiset_esymm, Fin.prod_ofFn] using he
lemma linear_degree {R : Type} [CommRing R] [Nontrivial R] {d : ℕ} (x : Fin d → R) :
    (∏ i, (X - C (x i))).Monic ∧ (∏ i, (X - C (x i))).natDegree = d := by
  refine ⟨monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _), ?_⟩
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp
lemma same_degree {R : Type} [CommRing R] {p q : Polynomial R} (hp : p.Monic) (hq : q.Monic)
    (h : p.natDegree = q.natDegree) (hd : q ∣ p) : p = q := by
  obtain ⟨s, hs⟩ := hd
  have hm := hq.of_mul_monic_left (hs ▸ hp)
  have hg : p.natDegree = q.natDegree + s.natDegree := by rw [hs, hq.natDegree_mul hm]
  have h0 : s.natDegree = 0 := by omega
  simpa [hm.natDegree_eq_zero.mp h0] using hs
lemma coeff_top {R : Type} [CommRing R] (p : Polynomial R) {d : ℕ} (h : p.natDegree = d) (hp : p.Monic) : p.coeff d = 1 := by
  rw [← h]
  exact hp
structure One {R : Type} [CommRing R] (d m : ℕ) (p : Polynomial R) where
  nt : Nontrivial (Q d p)
  finite : Finite (Q d p)
  basis : Module.Basis (Small d m) R (Q d p)
  basis_eq : ∀ a, basis a = ∏ j, gen p j ^ a.val j

set_option maxHeartbeats 3000000 in
noncomputable def makeOne {R : Type} [CommRing R] [Finite R] [Nontrivial R] (d m : ℕ) (p : Polynomial R)
    (hp : p.Monic) (hd : p.natDegree = m+d) : One d m p := by
  classical
  let B := makeSplit m d p hp hd
  let u := algebraMap R (Q d p)
  let b := algebraMap R B.A
  let x := B.roots
  let a (j : Fin d) := (∏ i, (X - C (x i))).coeff (d-(j.val+1))
  have eq_a : front a = ∏ i, (X - C (x i)) := by
    have ⟨hm, he⟩ := linear_degree x
    exact front_eta _ he.le (coeff_top _ he hm)
  have h_a : front a ∣ p.map b := eq_a.symm ▸ B.divides
  let f := facLift p b a h_a
  have fu : f.comp u = b := RingHom.ext fun c => facLift_base p b a h_a c
  have fw : f ∘ gen p = a := funext fun j => facLift_gen p b a h_a j
  letI : Nontrivial (Q d p) := f.domain_nontrivial
  let T := makeSplit 0 d (front (gen (d := d) p)) (front_monic _) (by simp [front_degree])
  let v := algebraMap (Q d p) T.A
  have ht : (∏ i, (X - C (T.roots i))) = (front (gen p)).map v := by
    have ⟨hm, hdeg⟩ := linear_degree T.roots
    symm
    refine same_degree ((front_monic _).map v) hm ?_ T.divides
    rw [hdeg, (front_monic _).natDegree_map, front_degree]
  have hu : (∏ i, (X - C (T.roots i))) ∣ p.map (v.comp u) := by
    rw [ht, ← Polynomial.map_map]
    obtain ⟨z, hz⟩ := gen_dvd (d := d) p
    exact ⟨z.map v, by simpa only [Polynomial.map_mul] using congrArg (Polynomial.map v) hz⟩
  let G := B.lift (v.comp u) T.roots hu
  have hGx (i : Fin d) : G (x i) = T.roots i := B.lift_root ..
  have hGf : G.comp f = v := by
    apply facUniq p
    · intro c
      change G (f (u c)) = v (u c)
      rw [show f (u c) = b c from DFunLike.congr_fun fu c]
      exact B.lift_base ..
    · intro j
      change G (f (gen p j)) = v (gen p j)
      rw [show f (gen p j) = a j from congrFun fw j]
      change G ((∏ i, (X - C (x i))).coeff (d-(j.val+1))) = _
      rw [← coeff_map, mapLinear]
      simp_rw [hGx]
      rw [ht, front_map, front_pos] <;> rfl
  have hv : (∏ i, (X - C (x i))) ∣ (front (gen p)).map f := by rw [front_map, fw, eq_a]
  let H := T.lift f x hv
  have hgH : G.comp H = RingHom.id T.A := by
    apply T.uniq
    · intro c
      change G (H (v c)) = v c
      rw [show H (v c) = f c from T.lift_base ..]
      exact DFunLike.congr_fun hGf c
    · intro j
      change G (H (T.roots j)) = T.roots j
      rw [show H (T.roots j) = x j from T.lift_root .., hGx]
  have hhG : H.comp G = RingHom.id B.A := by
    apply B.uniq
    · intro c
      change H (G (b c)) = b c
      rw [show G (b c) = v (u c) from B.lift_base .., show H (v (u c)) = f (u c) from T.lift_base ..]
      exact DFunLike.congr_fun fu c
    · intro j
      change H (G (x j)) = x j
      rw [hGx]
      exact T.lift_root ..
  let e : B.A ≃ T.A := ⟨G, H, DFunLike.congr_fun hhG, DFunLike.congr_fun hgH⟩
  letI : Finite B.A := Finite.of_equiv (Box d m → R) B.basis.equivFun.toEquiv.symm
  letI : Finite T.A := Finite.of_equiv B.A e
  have vi : Function.Injective v := by
    intro a b h
    let i : Box d 0 := fun _ => 0
    have he : a • T.basis i = b • T.basis i := by simp only [Algebra.smul_def, show (algebraMap (Q d p) T.A) a = (algebraMap (Q d p) T.A) b from h]
    simpa using congrArg (T.basis.coord i) he
  letI : Finite (Q d p) := Finite.of_injective v vi
  let f' : Q d p →ₐ[R] B.A := {f with commutes' := DFunLike.congr_fun fu}
  let w (z : Small d m) := ∏ j, gen p j ^ z.val j
  have hInd : LinearIndependent R w := by
    apply LinearIndependent.of_comp f'.toLinearMap
    convert independent_elem d m x B.basis B.basis_eq using 1
    funext z
    change f (∏ j, gen p j ^ z.val j) = _
    simp only [map_prod, map_pow, show ∀ j, f (gen p j) = a j from congrFun fw, a, elem_coeff (R := R)]
  have hex := relativeBase d m e B.basis T.basis w hInd
  exact ⟨inferInstance, inferInstance, hex.choose, hex.choose_spec⟩

def pref {r : ℕ} (n : Fin r → ℕ) (m : ℕ) (i : Fin r) := m + ∑ j, if j < i then n j else 0
lemma pref_cast {r : ℕ} (n : Fin (r+1) → ℕ) (m : ℕ) (i : Fin r) : pref n m i.castSucc = pref (n ∘ Fin.castSucc) m i := by
  simp [pref, Fin.sum_univ_castSucc, not_lt_of_ge (Fin.castSucc_lt_last i).le]
lemma pref_last {r : ℕ} (n : Fin (r+1) → ℕ) (m : ℕ) : pref n m (Fin.last r) = m + ∑ i : Fin r, n i.castSucc := by
  simp [pref, Fin.sum_univ_castSucc, Fin.castSucc_lt_last]
def smallCongr {d m m' : ℕ} (h : m = m') : Small d m ≃ Small d m' where
  toFun a := ⟨a.val, h ▸ a.property⟩
  invFun a := ⟨a.val, h.symm ▸ a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
abbrev Exp {r : ℕ} (n : Fin r → ℕ) (m : ℕ) := (i : Fin r) → Small (n i) (pref n m i)
def expLast {r : ℕ} (n : Fin (r+1) → ℕ) (m : ℕ) : Exp n m ≃
    Small (n (Fin.last r)) (m + ∑ i : Fin r, n i.castSucc) × Exp (n ∘ Fin.castSucc) m :=
  (lastEquiv _).trans (Equiv.prodCongr (smallCongr (pref_last n m)) (Equiv.piCongrRight fun i => smallCongr (pref_cast n m i)))
structure Chain {R : Type} [CommRing R] {r : ℕ} (n : Fin r → ℕ) (m : ℕ) (p : Polynomial R) where
  A : Type
  cr : CommRing A
  alg : Algebra R A
  gen : (i : Fin r) → Fin (n i) → A
  rem : Polynomial A
  rem_degree : rem.natDegree ≤ m
  rem_coeff : rem.coeff m = 1
  fac : (∏ i, front (gen i)) * rem = p.map (algebraMap R A)
  lift : ∀ {S : Type} [CommRing S] (f : R →+* S) (x : (i : Fin r) → Fin (n i) → S)
    (q : Polynomial S), (∏ i, front (x i)) * q = p.map f → A →+* S
  lift_base : ∀ {S : Type} [CommRing S] (f : R →+* S) (x : (i : Fin r) → Fin (n i) → S)
    (q : Polynomial S) (h) (a : R), lift f x q h (algebraMap R A a) = f a
  lift_gen : ∀ {S : Type} [CommRing S] (f : R →+* S) (x : (i : Fin r) → Fin (n i) → S)
    (q : Polynomial S) (h) (i : Fin r) (j : Fin (n i)), lift f x q h (gen i j) = x i j
  uniq : ∀ {S : Type} [CommRing S] (f g : A →+* S),
    (∀ a : R, f (algebraMap R A a) = g (algebraMap R A a)) → (∀ i j, f (gen i j) = g (gen i j)) → f = g
  basis : Module.Basis (Exp n m) R A
  basis_eq : ∀ a, basis a = ∏ i, ∏ j, gen i j ^ (a i).val j
instance {R : Type} [CommRing R] {r : ℕ} {n : Fin r → ℕ} {m : ℕ} {p : Polynomial R} (s : Chain n m p) : CommRing s.A := s.cr
instance {R : Type} [CommRing R] {r : ℕ} {n : Fin r → ℕ} {m : ℕ} {p : Polynomial R} (s : Chain n m p) : Algebra R s.A := s.alg

set_option maxHeartbeats 3000000 in
noncomputable def makeChain {R : Type} [CommRing R] [Finite R] [Nontrivial R] {r : ℕ} (n : Fin r → ℕ) (m : ℕ)
    (p : Polynomial R) (hp : p.Monic) (hd : p.natDegree = m + ∑ i, n i) : Chain n m p := by
  classical
  induction r generalizing R with
  | zero =>
    have hd' : p.natDegree = m := by simpa using hd
    let B := (Module.Basis.singleton Unit R).reindex (Equiv.ofUnique Unit (Exp n m))
    refine ⟨R, inferInstance, inferInstance, (fun i => i.elim0), p, hd'.le, ?_, ?_, fun f _ _ _ => f, ?_, ?_, ?_, B, ?_⟩
    · rw [← hd']; exact hp
    · simp
    · intros; rfl
    · intro S _ f x q h i j; exact i.elim0
    · intro S _ f g h _; exact RingHom.ext h
    · intro a; simp [B]
  | succ r ih =>
    let M := m + ∑ i : Fin r, n i.castSucc
    let n' := n ∘ Fin.castSucc
    let k := Fin.last r
    have hd' : p.natDegree = M + n k := by rw [hd, Fin.sum_univ_castSucc, ← Nat.add_assoc]
    let T := makeOne (n k) M p hp hd'
    let B := Q (n k) p
    letI : Nontrivial B := T.nt
    letI : Finite B := T.finite
    let u := algebraMap R B
    let F := front (gen (d := n k) p)
    let q := (p.map u) /ₘ F
    have hfac : p.map u = F * q := by
      obtain ⟨s, hs⟩ := gen_dvd (d := n k) p
      change p.map u = F * s at hs
      dsimp only [q]
      rw [hs, mul_divByMonic_cancel_left _ (front_monic _)]
    have hq : q.Monic := (front_monic _).of_mul_monic_left (hfac ▸ hp.map u)
    have hqd : q.natDegree = M := by
      have he := congrArg Polynomial.natDegree hfac
      have hf : F.natDegree = n k := front_degree _
      rw [hp.natDegree_map, hd', (front_monic _).natDegree_mul hq, hf] at he
      omega
    let U := ih n' q hq hqd
    let v := algebraMap B U.A
    letI : Algebra R U.A := (v.comp u).toAlgebra
    letI : IsScalarTower R B U.A := IsScalarTower.of_algebraMap_eq (R := R) (S := B) (A := U.A) fun _ => rfl
    let g : (i : Fin (r+1)) → Fin (n i) → U.A := Fin.lastCases (v ∘ gen p) U.gen
    have hf : (∏ i, front (g i)) * U.rem = p.map (v.comp u) := by
      rw [← Polynomial.map_map, hfac, Polynomial.map_mul, Fin.prod_univ_castSucc]
      change _ = (front (gen p)).map v * q.map v
      rw [front_map]
      simp only [g, Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [mul_right_comm, U.fac, mul_comm]
    have l0 {S : Type} [CommRing S] (f : R →+* S) (x : (i : Fin (r+1)) → Fin (n i) → S)
        (s : Polynomial S) (h : (∏ i, front (x i)) * s = p.map f) : front (x k) ∣ p.map f := by
      use (∏ i : Fin r, front (x i.castSucc)) * s
      rw [← h, Fin.prod_univ_castSucc, mul_right_comm, mul_comm]
    let L {S : Type} [CommRing S] (f : R →+* S) (x : (i : Fin (r+1)) → Fin (n i) → S)
        (s : Polynomial S) (h : (∏ i, front (x i)) * s = p.map f) : B →+* S := facLift p f (x k) (l0 f x s h)
    have l1 {S : Type} [CommRing S] (f : R →+* S) (x : (i : Fin (r+1)) → Fin (n i) → S)
        (s : Polynomial S) (h : (∏ i, front (x i)) * s = p.map f) : (∏ i : Fin r, front (x i.castSucc)) * s = q.map (L f x s h) := by
      have e := congrArg (Polynomial.map (L f x s h)) hfac
      have eu : (L f x s h).comp u = f := RingHom.ext fun a => facLift_base p f (x k) (l0 f x s h) a
      have ex : L f x s h ∘ gen p = x k := funext fun j => facLift_gen p f (x k) (l0 f x s h) j
      rw [Polynomial.map_map, eu, Polynomial.map_mul, show F.map (L f x s h) = front (x k) by dsimp only [F]; rw [front_map, ex]] at e
      have e' := h.trans e
      rw [Fin.prod_univ_castSucc, mul_right_comm, mul_comm (_ * s)] at e'
      exact cancel_monic (front_monic (x k)) e'
    let lift {S : Type} [CommRing S] (f : R →+* S) (x : (i : Fin (r+1)) → Fin (n i) → S)
        (s : Polynomial S) (h : (∏ i, front (x i)) * s = p.map f) : U.A →+* S := U.lift (L f x s h) (fun i => x i.castSucc) s (l1 f x s h)
    refine ⟨U.A, inferInstance, inferInstance, g, U.rem, U.rem_degree, U.rem_coeff, hf, @lift, ?_, ?_, ?_,
      (T.basis.smulTower U.basis).reindex (expLast n m).symm, ?_⟩
    · intro S _ f x s h a; exact (U.lift_base ..).trans (facLift_base p f (x k) (l0 f x s h) a)
    · intro S _ f x s h i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro j
        have e := (U.lift_base (L f x s h) (fun i => x i.castSucc) s (l1 f x s h) (gen p j)).trans (facLift_gen p f (x k) (l0 f x s h) j)
        simpa only [g, Fin.lastCases_last, Function.comp_def] using e
      · intro l
        simpa only [g, Fin.lastCases_castSucc] using (U.lift_gen (L f x s h) (fun i => x i.castSucc) s (l1 f x s h) j l)
    · intro S _ f g' hb hg
      apply U.uniq _ _ _ (fun i j => by simpa only [g, Fin.lastCases_castSucc] using hg i.castSucc j)
      have hu : f.comp v = g'.comp v := facUniq p _ _ hb (fun j => by
        simpa only [g, Fin.lastCases_last, Function.comp_def, RingHom.comp_apply] using hg (Fin.last r) j)
      exact DFunLike.congr_fun hu
    · intro e
      rw [Module.Basis.reindex_apply, Module.Basis.smulTower_apply, Algebra.smul_def, T.basis_eq, U.basis_eq, map_prod, Fin.prod_univ_castSucc, mul_comm]
      simp [g, expLast, lastEquiv, smallCongr, v] <;> rfl

noncomputable def tot {r : ℕ} {n : Fin r → ℕ} {R : Type} [CommRing R] (a : (i : Fin r) → Fin (n i) → R) := ∏ i, tail (a i)
lemma tot_bound {r : ℕ} {n : Fin r → ℕ} {R : Type} [CommRing R] (a : (i : Fin r) → Fin (n i) → R) : (tot a).natDegree ≤ ∑ i, n i := by
  apply (natDegree_prod_le _ _).trans
  exact Finset.sum_le_sum fun i _ => tail_bound _
@[simp] lemma tot_zero {r : ℕ} {n : Fin r → ℕ} {R : Type} [CommRing R] (a : (i : Fin r) → Fin (n i) → R) : (tot a).coeff 0 = 1 := by
  change (constantCoeff : Polynomial R →+* R) (∏ i, tail (a i)) = 1
  simp
@[simp] lemma tot_map {r : ℕ} {n : Fin r → ℕ} {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (a : (i : Fin r) → Fin (n i) → R) : (tot a).map f = tot (fun i j => f (a i j)) := by
  simp [tot, Polynomial.map_prod, Function.comp_def]
lemma total_eq {r : ℕ} (n : Fin r → ℕ) : totalClass n = ((tot (flagVar n) : Polynomial (FlagPolynomial n)) : PowerSeries _) := by
  change _ = Polynomial.coeToPowerSeries.ringHom (∏ i, tail (flagVar n i))
  rw [totalClass, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [tail, map_add, map_one, map_sum]
  simp [Polynomial.coeToPowerSeries.ringHom_apply]
lemma reflect_total {r : ℕ} {n : Fin r → ℕ} {R : Type} [CommRing R] (a : (i : Fin r) → Fin (n i) → R) : reflect (∑ i, n i) (tot a) = ∏ i, front (a i) := by
  have aux (s : Finset (Fin r)) : reflect (∑ i ∈ s, n i) (∏ i ∈ s, tail (a i)) = ∏ i ∈ s, front (a i) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.prod_cons, Finset.prod_cons, reflect_mul _ _ (tail_bound _)
        ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => tail_bound _)), ih]
      rfl
  exact aux Finset.univ
lemma front_bridge {r : ℕ} {n : Fin r → ℕ} {R : Type} [CommRing R] (a : (i : Fin r) → Fin (n i) → R)
    {m : ℕ} (b : Fin m → R) : tot a * tail b = 1 ↔ (∏ i, front (a i)) * front b = X ^ (m + ∑ i, n i) := by
  have he := reflect_mul (tot a) (tail b) (tot_bound a) (tail_bound b)
  rw [reflect_total, Nat.add_comm (∑ i, n i) m] at he
  change _ = (∏ i, front (a i)) * front b at he
  rw [← he, ← reflect_one]
  exact ⟨congrArg _, fun h => by simpa only [reflect_reflect] using congrArg (reflect (m + ∑ i, n i)) h⟩
lemma all_vanish {R : Type} [CommRing R] {b : PowerSeries R} {p : Polynomial R} {m d : ℕ}
    (hp : p.natDegree ≤ d) (h0 : p.coeff 0 = 1) (h : (p : PowerSeries R) * b = 1)
    (hvan : ∀ k, m < k → k ≤ m+d → PowerSeries.coeff k b = 0) : ∀ k, m < k → PowerSeries.coeff k b = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hmk
    by_cases hk : k ≤ m+d
    · exact hvan k hmk hk
    · have hc := congrArg (PowerSeries.coeff k) h
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ', PowerSeries.coeff_one, if_neg (by omega)] at hc
      simp only [coeff_coe, Nat.sub_zero, h0, one_mul] at hc
      have hz : (∑ j ∈ Finset.range k, p.coeff (j+1) * PowerSeries.coeff (k-(j+1)) b) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        by_cases hd : j+1 ≤ d
        · rw [ih _ (by omega) (by omega), mul_zero]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      simpa [hz] using hc
lemma trunc_exists {R : Type} [CommRing R] {m : ℕ} {b : PowerSeries R}
    (h0 : PowerSeries.coeff 0 b = 1) (h : ∀ k, m < k → PowerSeries.coeff k b = 0) :
    (tail (fun j : Fin m => PowerSeries.coeff (j.val+1) b) : PowerSeries R) = b := by
  ext k
  rw [coeff_coe]
  cases k with
  | zero => simp [h0]
  | succ k =>
    by_cases hk : k < m
    · exact tail_pos _ (⟨k, hk⟩ : Fin m)
    · rw [coeff_eq_zero_of_natDegree_lt ((tail_bound _).trans_lt (by omega)), h _ (by omega)]
noncomputable def dual {r : ℕ} (n : Fin r → ℕ) := PowerSeries.invOfUnit (totalClass n) 1
lemma dual_mul {r : ℕ} (n : Fin r → ℕ) : totalClass n * dual n = 1 := by
  apply PowerSeries.mul_invOfUnit
  rw [total_eq, Polynomial.constantCoeff_coe, tot_zero]
  rfl
lemma map_dual_iff {r : ℕ} {n : Fin r → ℕ} {m : ℕ} {S : Type} [CommRing S] (f : FlagPolynomial n →+* S) :
    (∀ x ∈ borelIdeal n m, f x = 0) ↔ ∃ b : Fin m → S, tot (fun i j => f (flagVar n i j)) * tail b = 1 := by
  let P := tot (fun i j => f (flagVar n i j))
  let B := PowerSeries.map f (dual n)
  have hb : (P : PowerSeries S) * B = 1 := by
    have h := congrArg (PowerSeries.map f) (dual_mul n)
    rw [map_mul, map_one, total_eq, ← polynomial_map_coe, tot_map] at h
    exact h
  have hcoeff (k : ℕ) : PowerSeries.coeff k B = f (PowerSeries.coeff k (dual n)) := PowerSeries.coeff_map _ _ _
  constructor
  · intro h
    have hv : ∀ k, m < k → k ≤ m+∑ i, n i → PowerSeries.coeff k B = 0 := by
      intro k hk hkm
      rw [hcoeff]
      exact h _ (Ideal.subset_span ⟨k, hk, hkm, rfl⟩)
    have hfull := all_vanish (tot_bound _) (tot_zero _) hb hv
    have h0 : PowerSeries.coeff 0 B = 1 := by
      rw [hcoeff, PowerSeries.coeff_zero_eq_constantCoeff]
      simp [dual]
    refine ⟨fun j => PowerSeries.coeff (j.val+1) B, ?_⟩
    have ht := trunc_exists (m := m) h0 hfull
    have h' : ((P * tail (fun j : Fin m => PowerSeries.coeff (j.val+1) B) : Polynomial S) : PowerSeries S) = 1 := by rwa [Polynomial.coe_mul, ht]
    ext k
    simpa only [Polynomial.coeff_coe, ← Polynomial.coe_one] using congrArg (PowerSeries.coeff k) h'
  · rintro ⟨b, hh⟩
    have he : B = (tail b : PowerSeries S) := by
      have hh' := congrArg Polynomial.coeToPowerSeries.ringHom hh
      rw [map_mul, map_one] at hh'
      change (P : PowerSeries S) * (tail b : PowerSeries S) = 1 at hh'
      calc
        B = B * ((P : PowerSeries S) * (tail b : PowerSeries S)) := by rw [hh', mul_one]
        _ = (P * B) * (tail b : PowerSeries S) := by ac_rfl
        _ = (tail b : PowerSeries S) := by rw [hb, one_mul]
    intro x hx
    apply (Ideal.span_le.mpr ?_ : borelIdeal n m ≤ RingHom.ker f) hx
    rintro _ ⟨k, hk, hk', rfl⟩
    change f (PowerSeries.coeff k (dual n)) = 0
    rw [← hcoeff, he, coeff_coe, coeff_eq_zero_of_natDegree_lt ((tail_bound _).trans_lt hk)]
def finalExp {r : ℕ} (n : Fin r → ℕ) (m : ℕ) : Exp n m ≃ AdmissibleExponents n m where
  toFun a := ⟨fun i => (a i).val, fun i => (a i).property⟩
  invFun a := fun i => ⟨a.val i, a.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma commZ {D E : Type} [CommRing D] [CommRing E] [Algebra (ZMod 2) D] [Algebra (ZMod 2) E]
    (f : D →+* E) (a : ZMod 2) : f (algebraMap (ZMod 2) D a) = algebraMap (ZMod 2) E a :=
  DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap (ZMod 2) D)) (algebraMap (ZMod 2) E)) a
end FlagProof
open FlagProof

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_150593.main := by
  classical
  intro r n m _ _ _
  let N := m + ∑ i, n i
  let p : Polynomial (ZMod 2) := X ^ N
  let U := makeChain n m p (monic_X_pow _) (by simp [p, N])
  let I := borelIdeal n m
  let D := FlagPolynomial n ⧸ I
  let mk := Ideal.Quotient.mk I
  let ev := (MvPolynomial.aeval (R := ZMod 2) (fun a : Σ i : Fin r, Fin (n i) => U.gen a.1 a.2)).toRingHom
  have hev (i : Fin r) (j : Fin (n i)) : ev (flagVar n i j) = U.gen i j := MvPolynomial.aeval_X _ _
  let b (j : Fin m) := U.rem.coeff (m - (j.val+1))
  have hfac := U.fac
  change (∏ i, front (U.gen i)) * U.rem = p.map (algebraMap (ZMod 2) U.A) at hfac
  have hbu : tot U.gen * tail b = 1 := by
    apply (front_bridge U.gen b).mpr
    change (∏ i, front (U.gen i)) * front (fun j : Fin m => U.rem.coeff (m-(j.val+1))) = X ^ N
    rw [front_eta _ U.rem_degree U.rem_coeff]
    simpa [p, N, Polynomial.map_pow] using hfac
  have hk : ∀ x ∈ I, ev x = 0 := (map_dual_iff (m := m) ev).mpr ⟨b, by simpa only [hev] using hbu⟩
  let f : D →+* U.A := Ideal.Quotient.lift I ev hk
  have hf (i : Fin r) (j : Fin (n i)) : f (mk (flagVar n i j)) = U.gen i j := hev i j
  have hm : ∀ x ∈ I, mk x = 0 := fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx
  obtain ⟨c, hc⟩ := (map_dual_iff (m := m) mk).mp hm
  let x (i : Fin r) (j : Fin (n i)) := mk (flagVar n i j)
  have hx : (∏ i, front (x i)) * front c = p.map (algebraMap (ZMod 2) D) := by
    simpa [p, N, Polynomial.map_pow] using (front_bridge x c).mp hc
  let h := U.lift (algebraMap (ZMod 2) D) x (front c) hx
  have hh (i : Fin r) (j : Fin (n i)) : h (U.gen i j) = mk (flagVar n i j) := U.lift_gen ..
  have hfh : f.comp h = RingHom.id U.A := by
    apply U.uniq
    · intro a; exact commZ (f.comp h) a
    · intro i j; rw [RingHom.comp_apply, hh, hf]; rfl
  have hhf : h.comp f = RingHom.id D := by
    have he : (h.comp f).comp mk = mk := by
      apply MvPolynomial.ringHom_ext
      · intro a; exact commZ (f := h.comp f) a
      · rintro ⟨i, j⟩
        change h (f (mk (flagVar n i j))) = mk (flagVar n i j)
        rw [hf, hh]
    apply RingHom.ext
    intro a
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact DFunLike.congr_fun he z
  let e : U.A ≃+* D := { h with invFun := f, left_inv := DFunLike.congr_fun hfh, right_inv := DFunLike.congr_fun hhf }
  let e' : U.A ≃ₐ[ZMod 2] D := { e with commutes' := commZ h }
  refine ⟨(U.basis.map e'.toLinearEquiv).reindex (finalExp n m), ?_⟩
  intro a
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply, U.basis_eq]
  change h (∏ i, ∏ j, U.gen i j ^ a.val i j) = _
  simp [map_prod, hh, mk, I]
