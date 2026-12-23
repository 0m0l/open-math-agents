import OMAStatements.S_mo_512323
open OMA.S_mo_512323
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open Opposite TopologicalSpace Polynomial Filter
private noncomputable def mzi {A : Ab} (a : A) : AddCommGrpCat.of ℤ ⟶ A :=
  AddCommGrpCat.ofHom { toFun := fun n => n • a, map_zero' := zero_smul _ _, map_add' := fun _ _ => add_zsmul .. }

private lemma mzi_one {A : Ab} (a : A) : mzi a 1 = a := one_smul _ _

private lemma mzi_comp {A B : Ab} (a : A) (f : A ⟶ B) :
    mzi a ≫ f = mzi (f a) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro n
  change f.hom ((n : ℤ) • a) = (n : ℤ) • f.hom a
  exact map_zsmul f.hom (n : ℤ) a

private lemma mzi_zero {A : Ab} : mzi (0 : A) = 0 := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro n
  exact smul_zero n

private lemma msum {A B : Ab} {J : Type} (s : Finset J) (f : J → (A ⟶ B)) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]
    rfl

section
variable {T : Type} [TopologicalSpace T] (U : Fin 3 → Opens T)
variable (P : (Opens T)ᵒᵖ ⥤ Ab)

private noncomputable abbrev mc (n : ℕ) (t : Fin (n+1) → Fin 3) : Opens T := ∏ᶜ (U ∘ t)
private noncomputable abbrev mf (n : ℕ) (t : Fin (n+1) → Fin 3) : Ab :=
  P.obj (op (mc U n t))
private noncomputable abbrev mkC := (cechComplexFunctor U).obj P

private lemma mc_le (n : ℕ) (t : Fin (n+1) → Fin 3) (i : Fin (n+1)) :
    mc U n t ≤ U (t i) := leOfHom (Pi.π (U ∘ t) i)

private lemma le_mc {n : ℕ} (t : Fin (n+1) → Fin 3) {V : Opens T}
    (h : ∀ i, V ≤ U (t i)) : V ≤ mc U n t :=
  leOfHom (Pi.lift fun i => homOfLE (h i))

private lemma mc_face (n : ℕ) (t : Fin (n+2) → Fin 3) (i : Fin (n+2)) :
    mc U (n+1) t ≤ mc U n (t ∘ i.succAbove) :=
  le_mc U _ (fun j => mc_le U _ t (i.succAbove j))

private lemma mc_d (n : ℕ) (t : Fin (n+2) → Fin 3) (c : (mkC U P).X n) :
    Pi.π (mf U P (n+1)) t ((mkC U P).d n (n+1) c) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        P.map (homOfLE (mc_face U n t i)).op
          (Pi.π (mf U P n) (t ∘ i.succAbove) c) := by
  change (∏ᶜ mf U P n : Ab) at c
  let E := (FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj P
  change Pi.π (mf U P (n+1)) t
    (((AlgebraicTopology.AlternatingCofaceMapComplex.obj E).d n (n+1)) c) = _
  simp only [AlgebraicTopology.AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    AlgebraicTopology.AlternatingCofaceMapComplex.objD]
  change Pi.π (mf U P (n+1)) t
    ((∑ i : Fin (n+2), (-1 : ℤ)^i.val • (Pi.lift (fun t' =>
      Pi.π (mf U P n) (t' ∘ i.succAbove) ≫ P.map (homOfLE (mc_face U n t' i)).op))) c) = _
  let f (i : Fin (n+2)) : (∏ᶜ mf U P n) ⟶ (∏ᶜ mf U P (n+1)) :=
    Pi.lift (fun t' => Pi.π (mf U P n) (t' ∘ i.succAbove) ≫ P.map (homOfLE (mc_face U n t' i)).op)
  change Pi.π (mf U P (n+1)) t ((∑ i, (-1 : ℤ)^i.val • f i) c) = _
  rw [← AddCommGrpCat.comp_apply, Preadditive.sum_comp, msum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp]
  change (-1 : ℤ)^i.val • ((f i ≫ Pi.π (mf U P (n+1)) t) c) = _
  rw [show f i ≫ Pi.π (mf U P (n+1)) t = _ from Pi.lift_π _ _]
  rfl

end
private def msig (t : Fin 3 → Fin 3) : ℤ :=
  if t 0 = t 1 ∨ t 1 = t 2 ∨ t 0 = t 2 then 0
  else if (t 0 = 0 ∧ t 1 = 1) ∨ (t 0 = 1 ∧ t 1 = 2) ∨ (t 0 = 2 ∧ t 1 = 0)
    then 1 else -1

private lemma msig_surj : ∀ t : Fin 3 → Fin 3, msig t ≠ 0 → Function.Surjective t := by
  decide

private lemma msig_sum : ∀ t : Fin 4 → Fin 3,
    (∑ i : Fin 4, (-1 : ℤ)^i.val * msig (t ∘ i.succAbove)) = 0 := by
  decide

section
variable {T : Type} [TopologicalSpace T] (U : Fin 3 → Opens T)
variable (P : (Opens T)ᵒᵖ ⥤ Ab)

private noncomputable abbrev mV : Opens T := (U 0 ⊓ U 1) ⊓ U 2

private lemma msig_le {t : Fin 3 → Fin 3} (h : msig t ≠ 0) : mc U 2 t ≤ mV U := by
  have hh (i : Fin 3) : mc U 2 t ≤ U i := by
    obtain ⟨j,rfl⟩ := msig_surj t h i
    exact mc_le U 2 t j
  exact le_inf (le_inf (hh 0) (hh 1)) (hh 2)

private noncomputable def malt (s : P.obj (op (mV U))) (t : Fin 3 → Fin 3) :
    mf U P 2 t := by
  classical
  exact if h : msig t ≠ 0 then msig t • P.map (homOfLE (msig_le U h)).op s else 0

private lemma malt_face (s : P.obj (op (mV U))) (t : Fin 4 → Fin 3) (i : Fin 4)
    (h : mc U 3 t ≤ mV U) :
    P.map (homOfLE (mc_face U 2 t i)).op (malt U P s (t ∘ i.succAbove)) =
      msig (t ∘ i.succAbove) • P.map (homOfLE h).op s := by
  classical
  by_cases hh : msig (t ∘ i.succAbove) = 0
  · simp [malt, hh]
  · simp only [malt, dif_pos hh, map_zsmul]
    congr 1
    rw [← AddCommGrpCat.comp_apply, ← P.map_comp]
    rfl

private noncomputable def mcycle (s : P.obj (op (mV U))) : (mkC U P).X 2 :=
  (Pi.lift (fun t => mzi (malt U P s t)) :
    AddCommGrpCat.of ℤ ⟶ ∏ᶜ mf U P 2) 1

private lemma mcycle_apply (s : P.obj (op (mV U))) (t : Fin 3 → Fin 3) :
    Pi.π (mf U P 2) t (mcycle U P s) = malt U P s t := by
  unfold mcycle
  rw [← AddCommGrpCat.comp_apply, Pi.lift_π, mzi_one]

private lemma mcycle_zero (s : P.obj (op (mV U))) : (mkC U P).d 2 3 (mcycle U P s) = 0 := by
  classical
  let d : (∏ᶜ mf U P 2) ⟶ (∏ᶜ mf U P 3) := (mkC U P).d 2 3
  change d (mcycle U P s) = 0
  have eq : mzi (d (mcycle U P s)) = 0 := by
    apply Pi.hom_ext
    intro t
    rw [mzi_comp, Limits.zero_comp]
    have hh : Pi.π (mf U P 3) t (d (mcycle U P s)) = 0 := by
      change Pi.π (mf U P 3) t ((mkC U P).d 2 (2+1) (mcycle U P s)) = 0
      rw [mc_d]
      simp only [mcycle_apply]
      by_cases h : mc U 3 t ≤ mV U
      · simp only [malt_face U P s t _ h, smul_smul, ← Finset.sum_smul]
        rw [msig_sum t, zero_smul]
      · apply Finset.sum_eq_zero
        intro i hi
        have hn : msig (t ∘ i.succAbove) = 0 := by
          by_contra hn
          exact h ((mc_face U 2 t i).trans (msig_le U hn))
        simp [malt, hn]
    rw [hh, mzi_zero]
  have he := congrArg (fun f : AddCommGrpCat.of ℤ ⟶ ∏ᶜ mf U P 3 => f 1) eq
  rw [mzi_one] at he
  exact he

private lemma mcycle_boundary (s : P.obj (op (mV U))) (h : IsZero ((mkC U P).homology 2)) :
    ∃ c : (mkC U P).X 1, (mkC U P).d 1 2 c = mcycle U P s := by
  have he : (mkC U P).ExactAt 2 :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr h
  have ht : (ShortComplex.mk ((mkC U P).d 1 2) ((mkC U P).d 2 3)
      ((mkC U P).d_comp_d 1 2 3)).Exact := by
    exact (ShortComplex.exact_iff_of_iso ((mkC U P).isoSc' 1 2 3 (by simp) (by simp))).mp he
  exact (ShortComplex.ab_exact_iff_function_exact _).mp ht _ |>.mp (mcycle_zero U P s)

end
private lemma mpoly {a : ℤ} (ha : 1 < a) (k : ℕ) (P : Polynomial ℤ)
    (hP : ∀ᶠ n : ℕ in atTop, a ^ (n * k) ∣ P.eval (a ^ n)) :
    Polynomial.X ^ k ∣ P := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    obtain ⟨N, hN⟩ := eventually_atTop.mp hP
    have hc : P.eval 0 = 0 := by
      let n := N + (P.eval 0).natAbs
      have hd : a ^ n ∣ P.eval (a ^ n) :=
        (pow_dvd_pow a (by rw [Nat.mul_succ]; omega : n ≤ n * (k + 1))).trans
          (hN n (by dsimp [n]; omega))
      have hs : a ^ n ∣ P.eval (a ^ n) - P.eval 0 := by
        simpa using Polynomial.sub_dvd_eval_sub (a ^ n) 0 P
      have hc' : a ^ n ∣ P.eval 0 := by
        simpa using dvd_sub hd hs
      apply Int.eq_zero_of_abs_lt_dvd hc'
      have hva : 1 < a.natAbs := by omega
      have hlt : n < a.natAbs ^ n := Nat.lt_pow_self hva
      have hapos : (0 : ℤ) ≤ a := by omega
      rw [← Int.natCast_natAbs, ← Int.natAbs_of_nonneg hapos, ← Int.natCast_pow]
      have hh : (P.eval 0).natAbs < a.natAbs ^ n :=
        Nat.lt_of_le_of_lt (by dsimp [n]; omega) hlt
      exact_mod_cast hh
    have hX : Polynomial.X ∣ P :=
      Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hc)
    obtain ⟨Q, rfl⟩ := hX
    have hQ : ∀ᶠ n : ℕ in atTop, a ^ (n * k) ∣ Q.eval (a ^ n) := by
      filter_upwards [hP] with n hn
      rw [Nat.mul_succ, pow_add, Polynomial.eval_mul, Polynomial.eval_X,
        mul_comm (a ^ (n * k))] at hn
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by omega))).mp hn
    obtain ⟨S, hS⟩ := ih Q hQ
    exact ⟨S, by rw [hS, pow_succ']; simp [mul_assoc]⟩

private def ma (b : Bool) : ℤ := if b then 2 else 3
private def mq (b : Bool) : ℤ := if b then 3 else 2
private def mp (j : Bool × ℕ) : ℤ := ma j.1 ^ j.2

private def mr : Subring (Polynomial ℤ × ((Bool × ℕ) → ℤ)) where
  carrier := {u | ∀ b : Bool, ∀ᶠ n : ℕ in atTop, u.2 (b, n) = u.1.eval (mp (b, n))}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy b
    filter_upwards [hx b, hy b] with n hn hm
    simpa only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Polynomial.eval_add]
      using congrArg₂ (· + ·) hn hm
  mul_mem' := by
    intro x y hx hy b
    filter_upwards [hx b, hy b] with n hn hm
    simpa only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Polynomial.eval_mul]
      using congrArg₂ (· * ·) hn hm
  neg_mem' := by
    intro x hx b
    filter_upwards [hx b] with n hn
    simpa only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Polynomial.eval_neg]
      using congrArg Neg.neg hn

private noncomputable def mz : mr :=
  ⟨(Polynomial.X, mp), by simp [mr]⟩

private noncomputable def me (j : Bool × ℕ) : mr :=
  ⟨(0, fun i => if i = j then 1 else 0), by
    intro b
    refine eventually_atTop.mpr ⟨j.2 + 1, fun n hn => ?_⟩
    have hne : (b, n) ≠ j := by
      intro h
      have := congrArg Prod.snd h
      omega
    simp [hne]⟩

private noncomputable abbrev mD := @PrimeSpectrum.basicOpen mr _
private noncomputable def mW : Opens (PrimeSpectrum mr) := mD mz ⊔ ⨆ j, mD (me j)
private noncomputable abbrev mS := Spec (CommRingCat.of mr)
private noncomputable abbrev mG (V : Opens (PrimeSpectrum mr)) := (Spec.structureSheaf mr).obj.obj (op V)

private lemma mcover : mD 2 ⊔ mD 3 = ⊤ := by
  ext x
  change ((2 : mr) ∉ x.asIdeal ∨ (3 : mr) ∉ x.asIdeal) ↔ True
  simp only [iff_true]
  by_contra! h
  have he : (3 : mr) - 2 = 1 := by norm_num
  have hm := x.asIdeal.sub_mem h.2 h.1
  rw [he] at hm
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm isUnit_one)

private lemma mez (j : Bool × ℕ) : me j * mz = (mp j : mr) * me j := by
  apply Subtype.ext
  apply Prod.ext
  · rcases j with ⟨b, n⟩
    cases b <;> simp [me, mz]
  · funext i
    by_cases h : i = j
    · subst i
      rcases j with ⟨b, n⟩
      cases b <;> simp [me, mz, mp, ma] <;> rfl
    · rcases j with ⟨b, n⟩
      cases b <;> simp [me, mz, h]

private lemma mtriple : (mD 2 ⊓ mD 3) ⊓ mW = mD ((2 * 3) * mz) := by
  simp only [PrimeSpectrum.basicOpen_mul]
  ext x
  change ((_ ∧ _) ∧ (_ ∨ x ∈ (⨆ j, mD (me j)))) ↔ ((_ ∧ _) ∧ x ∈ mD mz)
  rw [TopologicalSpace.Opens.mem_iSup]
  constructor
  · rintro ⟨h, hz | ⟨j, hj⟩⟩
    · exact ⟨h, hz⟩
    refine ⟨h, ?_⟩
    change (2 : mr) ∉ x.asIdeal ∧ (3 : mr) ∉ x.asIdeal at h
    change me j ∉ x.asIdeal at hj
    change mz ∉ x.asIdeal
    intro hz
    have hh := x.asIdeal.mul_mem_left (me j) hz
    rw [mez] at hh
    rcases x.isPrime.mem_or_mem hh with hh | hh
    · rw [show (mp j : mr) = (ma j.1 : mr)^j.2 by simp [mp]] at hh
      have hhh := x.isPrime.mem_of_pow_mem _ hh
      cases hj' : j.1 <;> simp [ma, hj'] at hhh
      · exact h.2 hhh
      · exact h.1 hhh
    · exact hj hh
  · rintro ⟨h, hz⟩
    exact ⟨h, Or.inl hz⟩

private noncomputable instance mAlg (V : Opens (PrimeSpectrum mr)) : Algebra mr (mG V) :=
  StructureSheaf.openAlgebra mr (op V)

private instance mAway (x : mr) : IsLocalization.Away x (mG (mD x)) :=
  StructureSheaf.IsLocalization.to_basicOpen mr x

private noncomputable def mres {V W : Opens (PrimeSpectrum mr)} (h : V ≤ W) :
    mG W →+* mG V := ((Spec.structureSheaf mr).obj.map (homOfLE h).op).hom

@[simp] private lemma mres_alg {V W : Opens (PrimeSpectrum mr)} (h : V ≤ W) (x : mr) :
    mres h (algebraMap mr (mG W) x) = algebraMap mr (mG V) x := by
  rfl

private lemma mres_comp {V W Z : Opens (PrimeSpectrum mr)} (h : V ≤ W) (j : W ≤ Z)
    (x : mG Z) : mres h (mres j x) = mres (h.trans j) x := by
  change ((Spec.structureSheaf mr).obj.map _ : _ ⟶ _) (((Spec.structureSheaf mr).obj.map _ : _ ⟶ _) x) = _
  rw [← CommRingCat.comp_apply]
  exact congrArg (fun f : mG Z ⟶ mG V => f x)
    (((Spec.structureSheaf mr).obj.map_comp (homOfLE j).op (homOfLE h).op).symm)

private lemma msec (x : mr) (s : mG (mD x)) :
    ∃ (k : ℕ) (v : mr), s * (algebraMap mr (mG (mD x)) x)^k =
      algebraMap mr (mG (mD x)) v := by
  obtain ⟨⟨v,d⟩,hd⟩ := IsLocalization.surj (Submonoid.powers x) s
  obtain ⟨k,hk⟩ := d.property
  exact ⟨k,v,by simpa only [← map_pow, hk] using hd⟩

private noncomputable abbrev mF : mS.Modules := SheafOfModules.unit mS.ringCatSheaf

private lemma mqc : SheafOfModules.IsQuasicoherent mF := by
  let R := mS.ringCatSheaf
  let g : SheafOfModules.free (R := R) PUnit ⟶ SheafOfModules.unit R :=
    Sigma.desc fun _ => 𝟙 _
  let f : SheafOfModules.free (R := R) PEmpty ⟶ SheafOfModules.free (R := R) PUnit := 0
  have H : f ≫ g = 0 := Limits.zero_comp
  apply SheafOfModules.Presentation.isQuasicoherent
    (SheafOfModules.presentationOfIsCokernelFree f g H ?_)
  let j : SheafOfModules.unit R ⟶ SheafOfModules.free (R := R) PUnit :=
    SheafOfModules.ιFree PUnit.unit
  have hj : j ≫ g = 𝟙 _ := Sigma.ι_desc _ _
  refine Cofork.IsColimit.mk _ (fun s => j ≫ s.π) ?_ ?_
  · intro s
    change g ≫ j ≫ s.π = s.π
    apply Sigma.hom_ext
    intro i
    cases i
    change j ≫ g ≫ j ≫ s.π = j ≫ s.π
    rw [← Category.assoc, hj, Category.id_comp]
  · intro s m hm
    change g ≫ m = s.π at hm
    rw [← hm, ← Category.assoc, hj]
    exact (Category.id_comp m).symm
private noncomputable def mLift {K : Type} [Field K] (x : mr) (f : mr →+* K)
    (hf : f x ≠ 0) : mG (mD x) →+* K :=
  IsLocalization.Away.lift x (isUnit_iff_ne_zero.mpr hf)

@[simp] private lemma mLift_alg {K : Type} [Field K] (x : mr) (f : mr →+* K)
    (hf : f x ≠ 0) (v : mr) :
    mLift x f hf (algebraMap mr (mG (mD x)) v) = f v :=
  IsLocalization.Away.lift_eq x _ v

private noncomputable def mcoord (j : Bool × ℕ) : mr →+* ℤ where
  toFun r := r.val.2 j
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private noncomputable def mpolyMap : mr →+* Polynomial ℤ where
  toFun r := r.val.1
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] private lemma mcoord_z (j : Bool × ℕ) : mcoord j mz = mp j := rfl
@[simp] private lemma mcoord_e (j : Bool × ℕ) : mcoord j (me j) = 1 := by
  change (if j = j then (1 : ℤ) else 0) = 1
  simp

private lemma mdiv (b : Bool) (s : mG (mD (mq b : mr) ⊓ mW))
    (k : ℕ) (v : mr)
    (hv : mres (show mD ((mq b : mr) * mz) ≤ mD (mq b : mr) ⊓ mW by
        simp only [PrimeSpectrum.basicOpen_mul]; exact inf_le_inf_left _ le_sup_left) s *
      (algebraMap mr (mG (mD ((mq b : mr) * mz))) ((mq b : mr) * mz))^k =
      algebraMap mr (mG (mD ((mq b : mr) * mz))) v) :
    Polynomial.X^k ∣ mpolyMap v := by
  have ha : 1 < ma b := by cases b <;> decide
  apply mpoly ha
  have he : ∀ᶠ n in atTop, mcoord (b,n) v = (mpolyMap v).eval (ma b ^ n) := v.property b
  filter_upwards [he] with n hn
  let j := (b,n)
  let q : mr := mq b
  let y := q * mz * me j
  have h₁ : mD y ≤ mD (q * mz) := by
    simp only [y, PrimeSpectrum.basicOpen_mul]
    exact inf_le_left
  have h₂ : mD y ≤ mD (q * me j) := by
    simp only [show y = (q * me j) * mz by dsimp [y]; ac_rfl, PrimeSpectrum.basicOpen_mul]
    exact inf_le_left
  have h₃ : mD (q * me j) ≤ mD q ⊓ mW := by
    simp only [PrimeSpectrum.basicOpen_mul]
    exact inf_le_inf_left _ ((le_iSup (fun i => mD (me i)) j).trans le_sup_right)
  obtain ⟨l,w,hw⟩ := msec (q * me j) (mres h₃ s)
  let f : mr →+* ℚ := (Int.castRingHom ℚ).comp (mcoord j)
  have hc : f y ≠ 0 := by
    have hq : mq b ≠ 0 := by cases b <;> decide
    have hp : mp j ≠ 0 := pow_ne_zero _ (by change ma b ≠ 0; omega)
    simp [f,y,q,hq,hp]
  let g := mLift y f hc
  have H (r : mr) : g (algebraMap mr (mG (mD y)) r) = (mcoord j r : ℚ) := mLift_alg y f hc r
  have e₁ := congrArg (fun x => g (mres h₁ x)) hv
  have e₂ := congrArg (fun x => g (mres h₂ x)) hw
  have H₁ (r : mr) : g (mres h₁ (algebraMap mr (mG (mD (q * mz))) r)) =
      (mcoord j r : ℚ) := (congrArg g (mres_alg h₁ r)).trans (H r)
  have H₂ (r : mr) : g (mres h₂ (algebraMap mr (mG (mD (q * me j))) r)) =
      (mcoord j r : ℚ) := (congrArg g (mres_alg h₂ r)).trans (H r)
  change (g.comp (mres h₁)) (_ * _ ^ _) = (g.comp (mres h₁)) _ at e₁
  change (g.comp (mres h₂)) (_ * _ ^ _) = (g.comp (mres h₂)) _ at e₂
  rw [map_mul, map_pow] at e₁ e₂
  dsimp only [q] at H₁
  simp only [RingHom.comp_apply, H₁, H₂, mres_comp] at e₁ e₂
  have ee : (mcoord j (q * me j) : ℚ)^l * (mcoord j v : ℚ) =
      (mcoord j (q * mz) : ℚ)^k * (mcoord j w : ℚ) := by
    rw [← e₁, ← e₂]
    ring
  have ez : mq b ^ l * mcoord j v = (mq b * ma b^n)^k * mcoord j w := by
    have et : mcoord j (q * me j)^l * mcoord j v =
        mcoord j (q * mz)^k * mcoord j w := by exact_mod_cast ee
    simpa [q, j, mp] using et
  have hcop : IsCoprime (ma b) (mq b) := by
    cases b
    · exact ⟨1,-1,by decide⟩
    · exact ⟨-1,1,by decide⟩
  apply (hcop.pow_left.pow_right : IsCoprime (ma b^(n*k)) (mq b^l)).dvd_of_dvd_mul_left
  rw [← hn, ez, mul_pow, ← pow_mul]
  exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)

private noncomputable abbrev mK := FractionRing (Polynomial ℚ)
private noncomputable abbrev mi := algebraMap (Polynomial ℚ) mK
private noncomputable def mPr : mr →+* Polynomial ℚ :=
  (Polynomial.mapRingHom (Int.castRingHom ℚ)).comp mpolyMap
private noncomputable abbrev mFr := mi.comp mPr
private noncomputable abbrev md : mr := (2 * 3) * mz

@[simp] private lemma mPr_z : mPr mz = Polynomial.X := by
  change (Polynomial.X : Polynomial ℤ).map _ = _
  simp

private lemma mPr_int (n : ℤ) : mPr (n : mr) = C (n : ℚ) := by
  rw [map_intCast, map_intCast]

private lemma mPr_nat (n : ℕ) : mPr (n : mr) = C (n : ℚ) := by
  rw [map_natCast, map_natCast]

private lemma mi_inj : Function.Injective mi := IsFractionRing.injective _ _

private lemma mFr_d_ne : mFr md ≠ 0 := by
  intro h
  have h' := mi_inj (h.trans (map_zero mi).symm)
  have h6 : mPr (6 : mr) = C (6 : ℚ) := mPr_nat 6
  norm_num [md, h6] at h'

private noncomputable abbrev mProj := mLift md mFr mFr_d_ne

private lemma mrange {V : Opens (PrimeSpectrum mr)} (h : mD md ≤ V)
    (s : mG V) (x v : mr) (k : ℕ) (a : ℚ) (ha : a ≠ 0)
    (p P : Polynomial ℚ) (hx : mPr x = C a * p) (hv : mPr v = p^k * P)
    (hn : mFr x ≠ 0)
    (he : mProj (mres h s) * mFr x ^ k = mFr v) :
    mProj (mres h s) ∈ mi.range := by
  refine ⟨(C (a⁻¹))^k * P, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero k hn)
  rw [he, show mFr x = mi (mPr x) by rfl, show mFr v = mi (mPr v) by rfl,
    ← mi.map_pow, ← mi.map_mul, hx, hv]
  apply congrArg mi
  rw [mul_pow]
  calc
    (C (a⁻¹)) ^ k * P * ((C a) ^ k * p ^ k) = (C a⁻¹ * C a)^k * (p^k * P) := by
      rw [mul_pow]; ring
    _ = _ := by rw [← C.map_mul, inv_mul_cancel₀ ha, C.map_one, one_pow, one_mul]

private lemma mregular {V : Opens (PrimeSpectrum mr)} (h : mD md ≤ V) (s : mG V)
    (x : mr) (hx : mD x ≤ V) (hy : mD md ≤ mD x)
    (a : ℚ) (ha : a ≠ 0) (p : Polynomial ℚ) (hp : p ≠ 0)
    (hxp : mPr x = C a * p)
    (hnum : ∀ (k : ℕ) (v : mr),
      mres hx s * (algebraMap mr (mG (mD x)) x)^k =
        algebraMap mr (mG (mD x)) v → p^k ∣ mPr v) :
    mProj (mres h s) ∈ mi.range := by
  obtain ⟨k,v,hv⟩ := msec x (mres hx s)
  obtain ⟨P,hP⟩ := hnum k v hv
  have he := congrArg (fun t => mProj (mres hy t)) hv
  simp only [map_mul, map_pow, mres_comp, mres_alg, mLift_alg] at he
  refine mrange h s x v k a ha p P hxp hP ?_ he
  change mi (mPr x) ≠ 0
  rw [hxp, ← map_zero mi]
  exact fun H => (mul_ne_zero (C_ne_zero.mpr ha) hp) (mi_inj H)

private lemma mfromW (b : Bool) (h : mD md ≤ mD (mq b : mr) ⊓ mW)
    (s : mG (mD (mq b : mr) ⊓ mW)) : mProj (mres h s) ∈ mi.range := by
  have hv : mD ((mq b : mr) * mz) ≤ mD (mq b : mr) ⊓ mW := by
    simp only [PrimeSpectrum.basicOpen_mul]
    exact inf_le_inf_left _ le_sup_left
  have hw : mD md ≤ mD ((mq b : mr) * mz) := by
    simp only [md, PrimeSpectrum.basicOpen_mul]
    cases b <;> simp only [mq] <;> exact inf_le_inf_right _ (by first | exact inf_le_left | exact inf_le_right)
  apply mregular h s _ hv hw (mq b : ℚ) (by cases b <;> decide) X X_ne_zero
  · have hh : mPr (mq b : mr) = C (mq b : ℚ) := by
      exact mPr_int _
    rw [map_mul, hh, mPr_z]
  · intro k v hkv
    obtain ⟨Q,hQ⟩ := mdiv b s k v hkv
    refine ⟨Q.map (Int.castRingHom ℚ), ?_⟩
    change (mpolyMap v).map _ = _
    rw [hQ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

private lemma mfromBasic (h : mD md ≤ mD (2 * 3)) (s : mG (mD (2 * 3))) :
    mProj (mres h s) ∈ mi.range := by
  apply mregular h s (2*3) le_rfl h 6 (by norm_num) 1 one_ne_zero
  · have hh := mPr_nat 6
    convert hh using 1 <;> norm_num
  · simp
private noncomputable abbrev mU : Fin 3 → Opens (PrimeSpectrum mr) := ![mD 2, mD 3, mW]
private noncomputable abbrev mP : (Opens (PrimeSpectrum mr))ᵒᵖ ⥤ Ab :=
  (toPresheaf mS).obj mF

private lemma mU_cover : iSup mU = ⊤ := by
  apply top_unique
  rw [← mcover]
  exact sup_le (le_iSup mU 0) (le_iSup mU 1)

private lemma mV_eq : mV mU = mD md := mtriple

private lemma mV_le_all (i : Fin 3) : mV mU ≤ mU i := by
  fin_cases i
  · exact inf_le_left.trans inf_le_left
  · exact inf_le_left.trans inf_le_right
  · exact inf_le_right

private lemma mres_self {V : Opens (PrimeSpectrum mr)} (x : mG V) :
    mres (le_refl V) x = x := by
  rfl

private lemma mfromBasicInf (h : mD md ≤ mD 2 ⊓ mD 3) (s : mG (mD 2 ⊓ mD 3)) :
    mProj (mres h s) ∈ mi.range := by
  revert h s
  rw [show mD 2 ⊓ mD 3 = mD (2 * 3) from (PrimeSpectrum.basicOpen_mul _ _).symm]
  exact mfromBasic

private lemma mProj_nonregular (s : mG (mD md))
    (hs : s * algebraMap mr (mG (mD md)) mz = 1) :
    mProj s ∉ mi.range := by
  rintro ⟨Q,hQ⟩
  have ht := congrArg (fun x => mProj x) hs
  rw [map_mul, mLift_alg, map_one, ← hQ] at ht
  change mi Q * mi (mPr mz) = 1 at ht
  rw [mPr_z, ← mi.map_mul, ← mi.map_one] at ht
  have he := congrArg (Polynomial.eval (0 : ℚ)) (mi_inj ht)
  simpa using he

set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512323.main) := by
  classical
  intro H
  letI : SheafOfModules.IsQuasicoherent mF := mqc
  have hh : IsZero ((mkC mU mP).homology 2) := H mS mF mU mU_cover 2 (by decide)
  have hz : IsUnit (algebraMap mr (mG (mD md)) mz) :=
    IsLocalization.Away.isUnit_of_dvd md (dvd_mul_left _ _)
  obtain ⟨u, hu⟩ := hz
  let s₀ : mG (mD md) := ↑(u⁻¹)
  have hs₀ : s₀ * algebraMap mr (mG (mD md)) mz = 1 := by
    rw [← hu]
    exact Units.inv_mul u
  let s : mP.obj (op (mV mU)) := mres (le_of_eq mV_eq) s₀
  obtain ⟨c,hc⟩ := mcycle_boundary mU mP s hh
  change (∏ᶜ mf mU mP 1 : Ab) at c
  let t : Fin 3 → Fin 3 := id
  have ht : msig t = 1 := by decide
  have htn : msig t ≠ 0 := by rw [ht]; decide
  have hL : mD md ≤ mc mU 2 t := by
    rw [← mV_eq]
    exact le_mc mU t (fun i => mV_le_all (t i))
  have hd := congrArg (fun x : (mkC mU mP).X 2 => Pi.π (mf mU mP 2) t x) hc
  change Pi.π (mf mU mP 2) t ((mkC mU mP).d 1 (1+1) c) = _ at hd
  have hmalt : malt mU mP s t = mP.map (homOfLE (msig_le mU htn)).op s := by
    unfold malt
    rw [dif_pos htn, ht, one_zsmul]
  let g : mf mU mP 2 t →+ mK := (mProj.comp (mres hL)).toAddMonoidHom
  have he := congrArg g ((mc_d mU mP 1 t c).symm.trans
    (hd.trans ((mcycle_apply mU mP s t).trans hmalt)))
  change g (∑ i : Fin 3, _) = g _ at he
  rw [map_sum] at he
  have RHS : g (mP.map (homOfLE (msig_le mU htn)).op s) = mProj s₀ := by
    change mProj (mres hL (mres (msig_le mU htn) (mres (le_of_eq mV_eq) s₀))) = _
    rw [mres_comp, mres_comp]
    exact congrArg mProj (mres_self s₀)
  rw [RHS] at he
  apply mProj_nonregular s₀ hs₀
  rw [← he]
  apply Subring.sum_mem
  intro i hi
  rw [map_zsmul]
  apply Subring.zsmul_mem
  let f := t ∘ i.succAbove
  let V := mU (f 0) ⊓ mU (f 1)
  have hV : V ≤ mc mU 1 f := by
    apply le_mc mU f
    intro j
    fin_cases j
    · exact inf_le_left
    · exact inf_le_right
  have hW : mD md ≤ V := by
    rw [← mV_eq]
    exact le_inf (mV_le_all _) (mV_le_all _)
  let x : mG (mc mU 1 f) := Pi.π (mf mU mP 1) f c
  change mProj (mres hL (mres (mc_face mU 1 t i) x)) ∈ mi.range
  rw [mres_comp]
  rw [← mres_comp hW hV]
  let y := mres hV x
  change mProj (mres hW y) ∈ mi.range
  fin_cases i
  · exact mfromW true hW y
  · exact mfromW false hW y
  · exact mfromBasicInf hW y
