import OMAStatements.S_mo_461408

namespace Trial
open OMA.S_mo_461408
abbrev A := AlgebraicClosure ℚ
noncomputable abbrev K := cyclotomicSubfield
lemma root_iff (n : ℕ) [NeZero n] (x : A) : x ∈ (Polynomial.cyclotomic n ℚ).rootSet A ↔ IsPrimitiveRoot x n := by
  rw [Polynomial.mem_rootSet_of_ne (Polynomial.cyclotomic_ne_zero n ℚ), ← Polynomial.eval_map_algebraMap, Polynomial.map_cyclotomic]
  exact Polynomial.isRoot_cyclotomic_iff
instance cyc (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (K n) := by
  have hz := IsCyclotomicExtension.zeta_spec n A A
  apply (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin n ℚ A (K n) hz).2
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one ((root_iff n x).mp hx).pow_eq_one
    rw [← hi]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) _
  · exact IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin ℚ _ ((root_iff n _).mpr hz))
lemma incl {a b : ℕ} [NeZero a] [NeZero b] (h : a ∣ b) : K a ≤ K b := @IntermediateField.isCyclotomicExtension_le_of_dvd ℚ A _ _ _ a b _ _ (cyc a) (cyc b) _ h
instance nf (n : ℕ) [NeZero n] : NumberField (K n) := { to_charZero := inferInstance, to_finiteDimensional := IsCyclotomicExtension.finiteDimensional {n} ℚ (K n) }
instance ab (n : ℕ) [NeZero n] : IsAbelianGalois ℚ (K n) := IsCyclotomicExtension.isAbelianGalois {n} ℚ (K n)
noncomputable abbrev chars (n : ℕ) [NeZero n] := IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar n (K n) ℂ
lemma ga {E : Type*} [Field E] [Algebra ℚ E] {n : ℕ} (h : IsCyclotomicExtension {n} ℚ E) : IsGalois ℚ E := (@IsCyclotomicExtension.isAbelianGalois {n} ℚ E _ _ _ h).toIsGalois
lemma mem_chars {a n : ℕ} [NeZero a] [NeZero n] (h : a ∣ n) (χ : DirichletCharacter ℂ n) : χ ∈ chars n (IntermediateField.restrict (incl h)) ↔ χ.conductor ∣ a := by
  have he := IsCyclotomicExtension.equiv {a} ℚ (K a) (IntermediateField.restrictAlgEquiv (incl h))
  exact @IsCyclotomicExtension.Rat.mem_intermediateFieldEquivSubgroupChar_iff_conductor_dvd n _ (K n) _ _ _ ℂ _ _ _ (IntermediateField.restrict (incl h)) a _ (ga he) he h χ
lemma lower {a b : ℕ} [NeZero a] [NeZero b] {F : QSubfield} (ha : F ≤ K a) (hb : F ≤ K b) : F ≤ K (a.gcd b) := by
  have : NeZero (a.gcd b) := ⟨Nat.gcd_ne_zero_left (NeZero.ne a)⟩
  let n := a*b
  have : NeZero n := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  have h₁ : a ∣ n := dvd_mul_right _ _
  have h₂ : b ∣ n := dvd_mul_left _ _
  have h₃ := (Nat.gcd_dvd_left a b).trans h₁
  have hf := ha.trans (incl h₁)
  let Y := chars n (IntermediateField.restrict hf)
  have hY {d : ℕ} [NeZero d] (hd : d ∣ n) : F ≤ K d ↔ Y ≤ chars n (IntermediateField.restrict (incl hd)) := by
    refine Iff.trans ?_ (show chars n (IntermediateField.restrict hf) ≤ chars n (IntermediateField.restrict (incl hd)) ↔ _ from (chars n).le_iff_le).symm
    constructor
    · intro e x hx
      exact (IntermediateField.mem_restrict _ _).2 (e ((IntermediateField.mem_restrict hf _).1 hx))
    · intro e x hx
      exact (IntermediateField.mem_restrict (incl hd) _).1 (e ((IntermediateField.mem_restrict hf ⟨x,hf hx⟩).2 hx))
  exact (hY h₃).2 fun χ hχ => (mem_chars h₃ χ).2 (Nat.dvd_gcd ((mem_chars h₁ χ).1 ((hY h₁).1 ha hχ)) ((mem_chars h₂ χ).1 ((hY h₂).1 hb hχ)))
lemma cond_dvd {c n : ℕ} [NeZero n] {F : QSubfield} (hc : IsConductor F c) (h : F ≤ K n) : c ∣ n := by
  have : NeZero c := ⟨hc.1.1.ne'⟩
  have hg := lower hc.1.2 h
  have he : c ≤ c.gcd n := hc.2 (show 0 < c.gcd n ∧ F ≤ K (c.gcd n) from ⟨Nat.gcd_pos_of_pos_left _ hc.1.1, hg⟩)
  exact (le_antisymm (Nat.gcd_le_left n hc.1.1) he) ▸ Nat.gcd_dvd_right c n
lemma valuation {p k : ℕ} (hp : p.Prime) (F : QSubfield) :
    (∃ c, IsConductor F c ∧ padicValNat p c = k) ↔ ∃ m, 0 < m ∧ p.Coprime m ∧ F ≤ K (p^k*m) ∧ (0 < k → ¬ F ≤ K (p^(k-1)*m)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have pp := hp.pos
  constructor
  · rintro ⟨c,hc,hk⟩
    rw [← Nat.factorization_def c hp] at hk
    subst k
    let m := c / p ^ c.factorization p
    have he : p ^ c.factorization p * m = c := Nat.mul_div_cancel' (Nat.ordProj_dvd c p)
    have hm : 0 < m := Nat.pos_of_ne_zero (fun e => hc.1.1.ne' (by simpa only [e,mul_zero] using he.symm))
    refine ⟨m,hm,Nat.coprime_ordCompl hp hc.1.1.ne', by rw [he]; exact hc.1.2, ?_⟩
    intro hk hf
    have ha : c ≤ p^(c.factorization p - 1)*m := hc.2 (show 0 < p^(c.factorization p - 1)*m ∧ _ from ⟨by positivity,hf⟩)
    have hb := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (show c.factorization p - 1 < c.factorization p by omega)) hm
    omega
  · rintro ⟨m,hm,hpm,hf,hn⟩
    let S := {n : ℕ | 0 < n ∧ F ≤ K n}
    have hs : p^k*m ∈ S := ⟨by positivity,hf⟩
    let c := sInf S
    have hc : IsConductor F c := ⟨Nat.sInf_mem ⟨_,hs⟩, fun _ hx => Nat.sInf_le hx⟩
    have : NeZero m := ⟨hm.ne'⟩
    have hd : c ∣ p^k*m := cond_dvd hc hf
    have h0 : c ≠ 0 := hc.1.1.ne'
    have v : (p^k*m).factorization p = k := by simp [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm.ne', Nat.factorization_pow, hp.factorization, Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hpm)]
    have hle : c.factorization p ≤ k := v ▸ (Nat.factorization_le_iff_dvd h0 (by positivity : p^k*m ≠ 0)).mpr hd p
    refine ⟨c,hc,?_⟩
    rw [← Nat.factorization_def c hp]
    apply le_antisymm hle
    by_contra! hlt
    have hc' : c ∣ p^(k-1)*m := by
      apply (Nat.factorization_le_iff_dvd h0 (by positivity)).mp
      intro q
      have H := (Nat.factorization_le_iff_dvd h0 (by positivity : p^k*m ≠ 0)).mpr hd q
      by_cases h : q = p
      · subst q
        simp [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm.ne',Nat.factorization_pow,hp.factorization]; omega
      · simpa [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm.ne',Nat.factorization_pow,hp.factorization,h,Ne.symm h] using H
    have : NeZero c := ⟨h0⟩
    exact hn (by omega) (hc.1.2.trans (incl hc'))
noncomputable abbrev res (L X : QSubfield) := X.comap L.val
noncomputable abbrev up {L : QSubfield} (Y : IntermediateField ℚ L) := Y.map L.val
lemma liftres {L X : QSubfield} (h : X ≤ L) : up (res L X) = X := by
  ext x
  exact ⟨fun ⟨y,hy,e⟩ => e ▸ hy, fun hx => ⟨⟨x,h hx⟩,hx,rfl⟩⟩
lemma reslift {L : QSubfield} (Y : IntermediateField ℚ L) : res L (up Y) = Y := by
  ext x
  exact ⟨fun ⟨y,hy,e⟩ => L.val.injective e ▸ hy, fun hx => ⟨x,hx,rfl⟩⟩
lemma rsup {L X Y : QSubfield} (hx : X ≤ L) (hy : Y ≤ L) : res L (X ⊔ Y) = res L X ⊔ res L Y := by
  apply IntermediateField.map_injective L.val
  exact (liftres (sup_le hx hy)).trans ((congrArg₂ (· ⊔ ·) (liftres hx).symm (liftres hy).symm).trans (IntermediateField.map_sup _ _ L.val).symm)
def Desc (L F P B R U V : QSubfield) (t : Prop) := ∃ H : Subgroup (GalOf L), up (IntermediateField.fixedField H) = F ∧ fixingIn L U ≤ H ∧ (t → ¬ fixingIn L V ≤ H) ∧ (H ⊓ fixingIn L P) ⊔ fixingIn L B = fixingIn L R
lemma galois_form {L F P B R U V : QSubfield} [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hP : P ≤ L) (hB : B ≤ L) (hR : R ≤ L) (hU : U ≤ L) (t : Prop) :
    (F ≤ U ∧ (t → ¬ F ≤ V) ∧ B ⊓ (F ⊔ P) = R) ↔ Desc L F P B R U V t := by
  let E := IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := L)
  have hi {H : Subgroup (GalOf L)} {X : QSubfield} : up (IntermediateField.fixedField H) ≤ X ↔ fixingIn L X ≤ H := by
    refine IntermediateField.map_le_iff_le_comap.trans ?_
    exact (E.symm_apply_le).trans Iff.rfl
  have hi' (hF : F ≤ L) : (fixingIn L F ⊓ fixingIn L P) ⊔ fixingIn L B = fixingIn L R ↔ B ⊓ (F ⊔ P) = R := by
    have he : E (res L (B ⊓ (F ⊔ P))) = OrderDual.toDual ((fixingIn L F ⊓ fixingIn L P) ⊔ fixingIn L B) := by
      change E (res L B ⊓ res L (F ⊔ P)) = _
      rw [rsup hF hP,E.map_inf,E.map_sup, inf_comm]; rfl
    constructor
    · intro h
      have hr : res L (B ⊓ (F ⊔ P)) = res L R := E.injective (he.trans (congrArg OrderDual.toDual h))
      simpa only [liftres (inf_le_left.trans hB), liftres hR] using congrArg up hr
    · intro h
      rw [h] at he
      exact congrArg OrderDual.ofDual he.symm
  constructor
  · rintro ⟨hu,hv,he⟩
    have hF := hu.trans hU
    refine ⟨fixingIn L F, ?_⟩
    have e : up (IntermediateField.fixedField (fixingIn L F)) = F := (congrArg up (IsGalois.fixedField_fixingSubgroup (res L F))).trans (liftres hF)
    exact ⟨e,hi.mp (by rw [e]; exact hu), fun ht hh => hv ht (e ▸ hi.mpr hh), (hi' hF).2 he⟩
  · rintro ⟨H,e,hu,hv,he⟩
    subst F
    have eh : fixingIn L (up (IntermediateField.fixedField H)) = H := by
      change (res L _).fixingSubgroup = _
      rw [reslift,IntermediateField.fixingSubgroup_fixedField]
    have hh : up (IntermediateField.fixedField H) ≤ L := fun _ ⟨y,_,e⟩ => e ▸ y.2
    exact ⟨hi.mpr hu, fun ht h => hv ht (hi.mp h), (hi' hh).1 (by rw [eh]; exact he)⟩
lemma classify {p k r : ℕ} (hp : p.Prime) (hr : 0 < r) (F : QSubfield) : IsSolution p k r F ↔ HasSubgroupDescription p k r F := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h (m : ℕ) (hm : 0 < m) := by
    have : NeZero m := ⟨hm.ne'⟩
    let n := p^(max k r)*m
    have : NeZero n := inferInstanceAs (NeZero (p^(max k r)*m))
    have hr' : p^r ∣ n := (pow_dvd_pow p (le_max_right k r)).trans (dvd_mul_right _ _)
    have hk' : p^k ∣ p^(max k r) := pow_dvd_pow _ (le_max_left _ _)
    have hp' : p ∣ p^r := dvd_pow_self _ hr.ne'
    exact @galois_form (K n) F (K p) (K (p^k)) (K (p^r)) (K (p^k*m)) (K (p^(k-1)*m)) (nf n).to_finiteDimensional (ab n).toIsGalois (incl (hp'.trans hr')) (incl (hk'.trans (dvd_mul_right _ m))) (incl hr') (incl (mul_dvd_mul hk' dvd_rfl)) (0 < k)
  constructor
  · rintro ⟨_,hc,he⟩
    obtain ⟨m,hm,hpm,hf,hn⟩ := (valuation hp F).1 hc
    exact ⟨m,hm,hpm,(h m hm).1 ⟨hf,hn,he⟩⟩
  · rintro ⟨m,hm,hpm,hs⟩
    obtain ⟨hf,hn,he⟩ := (h m hm).2 hs
    have : NeZero m := ⟨hm.ne'⟩
    exact ⟨@IsAbelianGalois.of_algHom ℚ F (K (p^k*m)) _ _ _ _ _ (IntermediateField.inclusion hf) (ab _), (valuation hp F).2 ⟨m,hm,hpm,hf,hn⟩,he⟩
abbrev U (n : ℕ) := (ZMod n)ˣ
noncomputable abbrev red {a n : ℕ} (h : a ∣ n) := ZMod.unitsMap h
lemma red_self {n : ℕ} (x : U n) : red (dvd_refl n) x = x := DFunLike.congr_fun (ZMod.unitsMap_self n) x
abbrev GoodGal {n : ℕ} (e : GalOf (K n) ≃* U n) := ∀ {a : ℕ} [NeZero a] (h : a ∣ n) (s : GalOf (K n)), s ∈ fixingIn (K n) (K a) ↔ red h (e s) = 1
noncomputable abbrev gal (n : ℕ) [NeZero n] : GalOf (K n) ≃* U n := IsCyclotomicExtension.Rat.galEquivZMod n (K n)
lemma good (n : ℕ) [NeZero n] : GoodGal (gal n) := by
  intro d _ h s
  let E := IntermediateField.restrict (incl h)
  have he := IsCyclotomicExtension.equiv {d} ℚ (K d) (IntermediateField.restrictAlgEquiv (incl h))
  have hG : IsGalois ℚ E := ga he
  have norm {D : Type} [Field D] [Algebra ℚ D] (hh : IsGalois ℚ D) : Normal ℚ D := by infer_instance
  have hres : (K d).comap (K n).val = E := IntermediateField.ext fun x => (IntermediateField.mem_restrict (incl h) x).symm
  change s ∈ ((K d).comap (K n).val).fixingSubgroup ↔ _
  rw [hres]
  have eq := @IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply n _ (K n) _ _ _ d _ E _ _ he _ hG h s
  refine (IntermediateField.mem_fixingSubgroup_iff E s).trans ((@AlgEquiv.restrictNormal_eq_one_iff ℚ _ (K n) _ _ E (norm hG) s).symm.trans ?_)
  rw [← eq]
  exact EmbeddingLike.map_eq_one_iff.symm
lemma red_trans {a b c : ℕ} (h : a ∣ b) (g : b ∣ c) (x : U c) : red (h.trans g) x = red h (red g x) := DFunLike.congr_fun (ZMod.unitsMap_comp h g).symm x
noncomputable def crt {a b : ℕ} (h : a.Coprime b) : U (a*b) ≃* U a × U b := (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
lemma crt_apply {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (x : U (a*b)) : crt h x = (red (dvd_mul_right a b) x, red (dvd_mul_left b a) x) := by
  apply Prod.ext <;> apply Units.ext
  · change ((ZMod.chineseRemainder h) x.val).1 = _
    rw [← ZMod.natCast_zmod_val x.val, map_natCast]
    simp [red,ZMod.unitsMap_val,← ZMod.natCast_val]
  · change ((ZMod.chineseRemainder h) x.val).2 = _
    rw [← ZMod.natCast_zmod_val x.val,map_natCast]
    simp [red,ZMod.unitsMap_val,← ZMod.natCast_val]
lemma graph {p d r a q : ℕ} [NeZero p] [NeZero d] [NeZero r] [NeZero a] [NeZero q] (hpr : p ∣ r) (hrd : r ∣ d) (hda : d ∣ a) (haq : a.Coprime q) (hdq : d.Coprime q) (f : U a →* U q) {x : U a} (hx : red hda x = 1) (hf : f x ≠ 1) (g : GalOf (K (a*q)) ≃* U (a*q)) (hg : GoodGal g) :
    ∃ H : Subgroup (GalOf (K (a*q))), fixingIn (K (a*q)) (K (a*q)) ≤ H ∧ ¬ fixingIn (K (a*q)) (K (d*q)) ≤ H ∧ (H ⊓ fixingIn (K (a*q)) (K p)) ⊔ fixingIn (K (a*q)) (K a) = fixingIn (K (a*q)) (K r) := by
  let n := a*q
  let G := GalOf (K n)
  have ha : a ∣ n := dvd_mul_right _ _
  have hq : q ∣ n := dvd_mul_left _ _
  have hd := hda.trans ha
  have hr := hrd.trans hd
  have hp := hpr.trans hr
  have hd' : d*q ∣ n := mul_dvd_mul hda dvd_rfl
  let A : G →* U a := (red ha).comp g.toMonoidHom
  let B : G →* U q := (red hq).comp g.toMonoidHom
  let R : G →* U r := (red hr).comp g.toMonoidHom
  let H := R.ker ⊓ (B / (f.comp A)).ker
  have pair (u : U a) (v : U q) : ∃ s : G, A s = u ∧ B s = v := by
    obtain ⟨s,hs⟩ := (g.trans (crt haq)).surjective (u,v)
    change crt haq (g s) = _ at hs
    rw [crt_apply,Prod.mk.injEq] at hs
    exact ⟨s,hs⟩
  have mem (s : G) : s ∈ H ↔ R s = 1 ∧ B s = f (A s) := by simp [H, MonoidHom.mem_ker, div_eq_one]
  refine ⟨H, ?_, ?_, le_antisymm (sup_le (fun s hs => (hg hr _).2 ((mem s).1 hs.1).1) (fun s hs => (hg hr _).2 ?_)) ?_⟩
  · intro s hs
    have h := (hg (dvd_refl n) _).1 hs
    have h' := (red_self (g s)).symm.trans h
    exact (g.injective (h'.trans (map_one g).symm)) ▸ H.one_mem
  · intro bad
    obtain ⟨s,hs,hs'⟩ := pair x 1
    have e₁ : red hd (g s) = 1 := (red_trans hda ha _).trans ((congrArg (red hda) hs).trans hx)
    have es : s ∈ fixingIn (K n) (K (d*q)) := by
      apply (hg hd' s).2
      apply (crt hdq).injective
      rw [map_one,crt_apply,Prod.ext_iff]
      exact ⟨(red_trans (dvd_mul_right d q) hd' _).symm.trans e₁, (red_trans (dvd_mul_left q d) hd' _).symm.trans hs'⟩
    exact hf (hs ▸ ((mem s).1 (bad es)).2.symm.trans hs')
  · rw [red_trans (hrd.trans hda) ha, (hg ha s).1 hs, map_one]
  · intro s hs
    obtain ⟨u,hu,hu'⟩ := pair (A s) (f (A s))
    have hr' : R u = 1 := (red_trans (hrd.trans hda) ha _).trans ((congrArg (red (hrd.trans hda)) hu).trans ((red_trans (hrd.trans hda) ha _).symm.trans ((hg hr _).1 hs)))
    have huH : u ∈ H := (mem u).2 ⟨hr',hu'.trans (congrArg f hu.symm)⟩
    have hup := (hg hp u).2 ((red_trans hpr hr _).trans ((congrArg (red hpr) hr').trans (map_one _)))
    have hv : u⁻¹ * s ∈ fixingIn (K n) (K a) := (hg ha _).2 (show A (u⁻¹ * s) = 1 by simp [hu])
    have := Subgroup.mul_mem_sup (show u ∈ H ⊓ fixingIn (K n) (K p) from ⟨huH,hup⟩) hv
    simpa using this
lemma deep {p j : ℕ} (hp : p.Prime) (hpos : 0 < j) : ∃ x : U (p^(j+1)), x ≠ 1 ∧ red (pow_dvd_pow p (Nat.le_succ j)) x = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_contra! hn
  have hi : Function.Injective (red (pow_dvd_pow p (Nat.le_succ j))) := (injective_iff_map_eq_one _).2 fun x hx => by_contra fun he => hn x he hx
  have hh := Fintype.card_le_of_injective _ hi
  simp only [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hpos, Nat.totient_prime_pow_succ hp] at hh
  have hlt := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (show j-1 < j by omega)) (show 0 < p-1 by have := hp.one_lt; omega)
  omega
lemma detect {a : ℕ} [NeZero a] (p : ℕ) {x : U a} (hx : x ≠ 1) : ∃ q : ℕ, q.Prime ∧ p < q ∧ ∃ f : U a →* U q, f x ≠ 1 := by
  have h0 : Monoid.exponent (U a) ≠ 0 := Monoid.exponent_ne_zero_of_finite
  obtain ⟨q,hq,hpq,hm⟩ := Nat.exists_prime_gt_modEq_one p h0
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero (q-1) := ⟨by have := hq.one_lt; omega⟩
  have := HasEnoughRootsOfUnity.of_dvd (ZMod q) ((Nat.modEq_iff_dvd' hq.pos).1 hm.symm)
  exact ⟨q,hq,hpq, CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (U a) (ZMod q) hx⟩
lemma unbounded {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (N : ℕ) : ∃ k F, N ≤ k ∧ HasSubgroupDescription p k r F := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let j := N+r
  obtain ⟨x,hx,hx'⟩ := deep hp (show 0 < j by dsimp [j]; omega)
  obtain ⟨q,hq,hpq,f,hf⟩ := detect p hx
  have : NeZero q := ⟨hq.ne_zero⟩
  have cop := (Nat.coprime_primes hp hq).2 hpq.ne
  obtain ⟨H,hH,hn,he⟩ := graph (dvd_pow_self p hr.ne') (pow_dvd_pow p (show r ≤ j by dsimp [j]; omega)) (pow_dvd_pow p (Nat.le_succ j)) (cop.pow_left _) (cop.pow_left _) f hx' hf (gal _) (good _)
  let F := up (IntermediateField.fixedField H)
  refine ⟨j+1,F, by dsimp [j]; omega, q,hq.pos,cop,?_⟩
  change Desc (K (p^(max (j+1) r)*q)) F (K p) (K (p^(j+1))) (K (p^r)) (K (p^(j+1)*q)) (K (p^j*q)) (0 < j+1)
  rw [max_eq_left (show r ≤ j+1 by dsimp [j]; omega)]
  exact ⟨H,rfl,hH,fun _ => hn,he⟩
end Trial

theorem OMA.solution : type_of% @OMA.S_mo_461408.main := by
  intro p hp r hr
  have hr' : 0 < r := by omega
  refine ⟨fun k F => Trial.classify hp hr' F, fun N => ?_⟩
  obtain ⟨k,F,hk,hF⟩ := Trial.unbounded hp hr' N
  exact ⟨k,F,hk,(Trial.classify hp hr' F).2 hF⟩