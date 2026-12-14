import OMAStatements.S_mo_425350

open OMA.S_mo_425350 Polynomial IsDedekindDomain

namespace OMA.P_mo_425350

lemma degq : removed.natDegree = 2 := by
  unfold removed
  compute_degree!

lemma irq : Irreducible removed := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [degq]; decide
  · intro x
    have hx : x = 0 ∨ x = 1 := by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hx with rfl | rfl <;> simp only [removed, Polynomial.IsRoot, eval_add, eval_pow, eval_X, eval_one] <;> decide

lemma monq : removed.Monic := by
  unfold removed
  monicity <;> omega

noncomputable def primeQ : HeightOneSpectrum Base[X] :=
  ⟨Ideal.span {removed}, Ideal.isPrime_span_singleton_of_prime irq.prime,
    by simpa [Ideal.span_singleton_eq_bot] using irq.ne_zero⟩

noncomputable def valQ := primeQ.valuation Functions
noncomputable def n (a : Functionsˣ) : ℤ := (primeQ.valuationOfNeZero a).toAdd

lemma vn (a : Functionsˣ) : valQ a = WithZero.exp (n a) := by
  exact (primeQ.valuationOfNeZero_eq a).symm

@[simp] lemma n_mul (a b : Functionsˣ) : n (a*b) = n a + n b := by
  simp [n]

@[simp] lemma n_pow (a : Functionsˣ) (i : ℤ) : n (a^i) = i * n a := by
  simp [n, zsmul_eq_mul]

lemma nzero (a : Functionsˣ) : n a = 0 ↔ valQ a = 1 := by
  rw [vn, ← WithZero.exp_zero, WithZero.exp_inj]

noncomputable def A := valQ.valuationSubring

noncomputable def det (a b : Functionsˣ) : A.unitGroup :=
  ⟨a ^ n b / b ^ n a, by
    apply (valQ.mem_unitGroup_iff Functions _).mpr
    rw [← (nzero _)]
    simp [div_eq_mul_inv, n, map_mul, map_inv, map_zpow, zsmul_eq_mul, mul_comm]⟩

lemma det_left (a b c : Functionsˣ) : det (a*b) c = det a c * det b c := by
  apply Subtype.ext
  change (a*b)^n c / c^n (a*b) = (a^n c / c^n a) * (b^n c / c^n b)
  rw [n_mul, mul_zpow, zpow_add c, div_mul_div_comm]

lemma det_right (a b c : Functionsˣ) : det a (b*c) = det a b * det a c := by
  apply Subtype.ext
  change a^n (b*c) / (b*c)^n a = (a^n b / b^n a) * (a^n c / c^n a)
  rw [n_mul, mul_zpow, zpow_add a, div_mul_div_comm]

lemma resone (x : A.unitGroup) : A.unitGroupToResidueFieldUnits x = 1 ↔
    valQ ((x : Functionsˣ) - (1 : Functions)) < 1 := by
  rw [← MonoidHom.mem_ker, A.ker_unitGroupToResidueFieldUnits]
  change (x : Functionsˣ) ∈ A.principalUnitGroup ↔ _
  rw [A.mem_principalUnitGroup_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring valQ).lt_one_iff_lt_one.symm

lemma det_stein (a b : Functionsˣ) (h : (a : Functions) + (b : Functions) = 1) :
    A.unitGroupToResidueFieldUnits (det a b) = 1 := by
  have ha : (a : Functions) = 1 - b := by linear_combination h
  have hb : (b : Functions) = 1 - a := by linear_combination h
  have hbsub : (b : Functions) - 1 = -a := by linear_combination h
  have hasub : (a : Functions) - 1 = -b := by linear_combination h
  by_cases hlt : valQ a < 1
  · have hB : valQ b = 1 := by rw [hb, valQ.map_sub_eq_of_lt_left (by simpa using hlt), map_one]
    let u : A.unitGroup := ⟨b, (valQ.mem_unitGroup_iff Functions _).mpr hB⟩
    have hu : A.unitGroupToResidueFieldUnits u = 1 := by
      apply (resone u).mpr
      change valQ ((b : Functions) - 1) < 1
      simpa [hbsub] using hlt
    have hd : det a b = u ^ (-n a) := by
      apply Subtype.ext
      change a ^ n b / b ^ n a = b ^ (-n a)
      rw [(nzero b).mpr hB, zpow_zero, one_div, zpow_neg]
    simp [hd, hu]
  by_cases hblt : valQ b < 1
  · have hA : valQ a = 1 := by rw [ha, valQ.map_sub_eq_of_lt_left (by simpa using hblt), map_one]
    let u : A.unitGroup := ⟨a, (valQ.mem_unitGroup_iff Functions _).mpr hA⟩
    have hu : A.unitGroupToResidueFieldUnits u = 1 := by
      apply (resone u).mpr
      change valQ ((a : Functions) - 1) < 1
      simpa [hasub] using hblt
    have hd : det a b = u ^ n b := by
      apply Subtype.ext
      change a ^ n b / b ^ n a = a ^ n b
      rw [(nzero a).mpr hA, zpow_zero, div_one]
    simp [hd, hu]
  have he : valQ a = valQ b := by
    rcases lt_trichotomy (valQ a) (valQ b) with H|H|H
    · have := valQ.map_add_eq_of_lt_right H
      rw [h, map_one] at this
      exact False.elim (hlt (this ▸ H))
    · exact H
    · have := valQ.map_add_eq_of_lt_left H
      rw [h, map_one] at this
      exact False.elim (hblt (this ▸ H))
  have hn : n a = n b := by simpa only [vn, WithZero.exp_inj] using he
  by_cases heq : valQ a = 1
  · have hz : n a = 0 := (nzero a).mpr heq
    have hd : det a b = 1 := by
      apply Subtype.ext
      change a^n b / b^n a = 1
      simp [← hn, hz]
    simp [hd]
  have hgt : 1 < valQ b := by rw [← he]; exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
  let u : A.unitGroup := ⟨a/b, (valQ.mem_unitGroup_iff Functions _).mpr (by
    rw [Units.val_div_eq_div_val]
    rw [map_div₀, he, div_self (by simp)])⟩
  haveI : CharP Base[X] 2 := inferInstance
  haveI : CharP Functions 2 := charP_of_injective_algebraMap' Base[X] 2
  have hu : A.unitGroupToResidueFieldUnits u = 1 := by
    apply (resone u).mpr
    change valQ ((↑(a/b) : Functions) - 1) < 1
    rw [Units.val_div_eq_div_val]
    rw [div_sub_one b.ne_zero, CharTwo.sub_eq_add, h, map_div₀, map_one, one_div]
    exact inv_lt_one_of_one_lt₀ hgt
  have hd : det a b = u ^ n a := by
    apply Subtype.ext
    change a ^ n b / b ^ n a = (a/b)^n a
    rw [← hn, div_zpow]
  simp [hd, hu]

noncomputable def liftFree : FreeAbelianGroup (Functionsˣ × Functionsˣ) →+
    Additive (IsLocalRing.ResidueField A)ˣ :=
  FreeAbelianGroup.lift fun ab => Additive.ofMul (A.unitGroupToResidueFieldUnits (det ab.1 ab.2))

lemma relker : K2Rel Functions 0 ≤ liftFree.ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  change K2Gen Functions 0 x at hx
  cases hx with
  | mul_left a b c => simp [liftFree, det_left, sub_sub]
  | mul_right a b c => simp [liftFree, det_right, sub_sub]
  | tors a b => simp
  | steinberg a b h => simp [liftFree, det_stein a b h]

noncomputable def detect : K2 Functions 0 →+ Additive (IsLocalRing.ResidueField A)ˣ :=
  QuotientAddGroup.lift _ liftFree relker

lemma detect_sym (a b : Functionsˣ) :
    detect (sym Functions 0 a b) = Additive.ofMul (A.unitGroupToResidueFieldUnits (det a b)) := by
  simp [detect, sym, liftFree]

lemma no_global (f : Functionsˣ) : globalSymbols f ≤ detect.ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z ⟨i,j,rfl⟩
  change detect (sym Functions 0 (f^i) (f^j)) = 0
  rw [detect_sym]
  have hd : det (f^i) (f^j) = 1 := by
    apply Subtype.ext
    change (f^i)^n (f^j) / (f^j)^n (f^i) = 1
    simp only [n_pow, ← zpow_mul]
    rw [show i * (j * n f) = j * (i * n f) by ring, div_self']
  simp [hd]

lemma sym_right (a b c : Functionsˣ) :
    sym Functions 0 a (b*c) = sym Functions 0 a b + sym Functions 0 a c := by
  have H : FreeAbelianGroup.of (a,b*c) - FreeAbelianGroup.of (a,b) - FreeAbelianGroup.of (a,c) ∈ K2Rel Functions 0 :=
    AddSubgroup.subset_closure (K2Gen.mul_right a b c)
  have E := (QuotientAddGroup.eq_zero_iff _).mpr H
  change sym Functions 0 a (b*c) - sym Functions 0 a b - sym Functions 0 a c = 0 at E
  rw [sub_sub] at E
  exact sub_eq_zero.mp E

lemma sym_stein (a b : Functionsˣ) (h : (a : Functions)+(b : Functions)=1) :
    sym Functions 0 a b = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (K2Gen.steinberg a b h))

lemma loc (P f : Base[X]) (hf : f ≠ 0) (h : ¬ P ∣ f) (hp : ¬ IsUnit P) :
    LocalUnit P (polyUnit f hf) := by
  refine ⟨f,1,h,fun H => hp (isUnit_of_dvd_one H),?_⟩
  simp [polyUnit]

lemma qnotdvd (p : Base[X]) (h : p.natDegree < 2) (hp : p ≠ 0) : ¬ removed ∣ p := by
  intro D
  have := natDegree_le_of_dvd D hp
  rw [degq] at this
  omega

end OMA.P_mo_425350

open OMA.P_mo_425350 in
theorem OMA.solution : type_of% @OMA.S_mo_425350.main := by
  classical
  let f := polyUnit removed irq.ne_zero
  let t := polyUnit X X_ne_zero
  let w := polyUnit (X+1) (by
    have H : (X+1 : Base[X]).natDegree = 1 := by compute_degree!
    intro E; simp [E] at H)
  have hX : (X : Base[X]).natDegree = 1 := natDegree_X
  have hW : (X+1 : Base[X]).natDegree = 1 := by compute_degree!
  have hqX : ¬ removed ∣ (X : Base[X]) := qnotdvd _ (by omega) X_ne_zero
  have hqW : ¬ removed ∣ (X+1 : Base[X]) := qnotdvd _ (by omega) (by intro H; simp [H] at hW)
  have hS : sym Functions 0 f t + sym Functions 0 f w = 0 := by
    rw [← sym_right]
    apply sym_stein
    change algebraMap Base[X] Functions removed + algebraMap Base[X] Functions X *
      algebraMap Base[X] Functions (X+1) = 1
    rw [← map_mul, ← map_add, ← map_one (algebraMap Base[X] Functions)]
    congr 1
    haveI : CharP Base[X] 2 := inferInstance
    unfold removed
    calc
      X ^ 2 + X + 1 + X * (X + 1) = 1 + (2 : Base[X]) * (X ^ 2 + X) := by ring
      _ = 1 := by
        have H : (2 : Base[X]) = 0 := CharTwo.two_eq_zero
        rw [H, zero_mul, add_zero]
  refine ⟨irq, sym Functions 0 f t, ?_, ?_⟩
  · intro P hm hi hne
    have hPq : ¬ P ∣ removed := fun D => hne (eq_of_monic_of_associated hm monq (hi.associated_of_dvd irq D))
    have hLf : LocalUnit P f := loc _ _ _ hPq hi.not_isUnit
    by_cases hPt : P ∣ X
    · have hPw : ¬ P ∣ X+1 := by
        intro H
        have H' := dvd_sub H hPt
        simp at H'
        exact hi.not_isUnit (isUnit_of_dvd_one H')
      have hmem : sym Functions 0 f w ∈ localSymbols P :=
        AddSubgroup.subset_closure ⟨f,w,hLf,loc _ _ _ hPw hi.not_isUnit,rfl⟩
      have he : sym Functions 0 f t = -sym Functions 0 f w := eq_neg_of_add_eq_zero_left hS
      rw [he]
      exact (localSymbols P).neg_mem hmem
    · exact AddSubgroup.subset_closure ⟨f,t,hLf,loc _ _ _ hPt hi.not_isUnit,rfl⟩
  · intro H
    have hz := no_global f H
    rw [AddMonoidHom.mem_ker, detect_sym] at hz
    have hf : n f = -1 := by
      rw [← WithZero.exp_inj, ← vn]
      exact (primeQ.valuation_of_algebraMap removed).trans (primeQ.intValuation_singleton irq.ne_zero rfl)
    have ht : n t = 0 := (nzero t).mpr (by
      rw [show valQ t = primeQ.intValuation X from primeQ.valuation_of_algebraMap X, primeQ.intValuation_eq_one_iff]
      exact fun h => hqX (Ideal.mem_span_singleton.mp h))
    have hd : (det f t : Functionsˣ) = t := by
      change f ^ n t / t ^ n f = t
      simp [hf, ht]
    have hres : A.unitGroupToResidueFieldUnits (det f t) = 1 := hz
    have hh := (resone _).mp hres
    rw [hd] at hh
    have ht1 : valQ ((t : Functions) - 1) = 1 := by
      haveI : CharP Functions 2 := charP_of_injective_algebraMap' Base[X] 2
      rw [CharTwo.sub_eq_add]
      change valQ (algebraMap Base[X] Functions X + 1) = 1
      rw [← map_one (algebraMap Base[X] Functions), ← map_add]
      change primeQ.valuation Functions (algebraMap Base[X] Functions (X+1)) = 1
      rw [primeQ.valuation_of_algebraMap, primeQ.intValuation_eq_one_iff]
      exact fun h => hqW (Ideal.mem_span_singleton.mp h)
    rw [ht1] at hh
    exact (lt_irrefl _) hh
