import OMAStatements.S_mo_327550
import Mathlib

open CategoryTheory AlgebraicGeometry

namespace OMA.S_mo_327550

universe w

abbrev KK := ULift.{w} ℚ

abbrev JJ := {p : ℕ // p.Prime}

def Ap (p : JJ) : Subring KK.{w} where
  carrier := {x | ∃ (a : ℤ) (b : ℕ), ¬ p.1 ∣ b ∧ x.down = a / b}
  mul_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
    refine ⟨a * c, b * d, ?_, ?_⟩
    · intro h
      rcases (Nat.Prime.dvd_mul p.2).mp h with h | h
      · exact hb h
      · exact hd h
    · show x.down * y.down = _
      rw [hx, hy]; push_cast; ring
  one_mem' := ⟨1, 1, p.2.not_dvd_one, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
    have hb0 : (b : ℚ) ≠ 0 := by rintro h; exact hb (by simp [Nat.cast_eq_zero.mp h])
    have hd0 : (d : ℚ) ≠ 0 := by rintro h; exact hd (by simp [Nat.cast_eq_zero.mp h])
    refine ⟨a * d + c * b, b * d, ?_, ?_⟩
    · intro h
      rcases (Nat.Prime.dvd_mul p.2).mp h with h | h
      · exact hb h
      · exact hd h
    · show x.down + y.down = _
      rw [hx, hy]; push_cast; field_simp
  zero_mem' := ⟨0, 1, p.2.not_dvd_one, by simp⟩
  neg_mem' := by
    rintro x ⟨a, b, hb, hx⟩
    exact ⟨-a, b, hb, by show -x.down = _; rw [hx]; push_cast; ring⟩


def BB : Option JJ → Subring KK.{w}
  | none => ⊤
  | some p => Ap p

def Good (S : Subring KK.{w}) : Prop :=
  ∀ x : S, ∃ (a : ℤ) (b : ℕ), IsUnit (b : S) ∧ x * (b : S) = a

lemma good_top : Good (⊤ : Subring KK.{w}) := by
  intro x
  have hd : (x.1.down.den : ℚ) ≠ 0 := by exact_mod_cast x.1.down.den_nz
  refine ⟨x.1.down.num, x.1.down.den, ?_, ?_⟩
  · refine isUnit_iff_exists_inv.mpr ⟨⟨ULift.up ((x.1.down.den : ℚ)⁻¹), trivial⟩, ?_⟩
    apply Subtype.ext
    apply ULift.ext
    simp [hd]
  · apply Subtype.ext
    apply ULift.ext
    simp [Rat.mul_den_eq_num]

lemma good_Ap (p : JJ) : Good (Ap.{w} p) := by
  intro x
  obtain ⟨a, b, hb, hx⟩ := x.2
  have hb0 : (b : ℚ) ≠ 0 := by rintro h; exact hb (by simp [Nat.cast_eq_zero.mp h])
  refine ⟨a, b, ?_, ?_⟩
  · refine isUnit_iff_exists_inv.mpr ⟨⟨ULift.up ((b : ℚ)⁻¹), ⟨1, b, hb, by simp⟩⟩, ?_⟩
    apply Subtype.ext
    apply ULift.ext
    simp [hb0]
  · apply Subtype.ext
    apply ULift.ext
    simp only [Subring.coe_mul, ULift.mul_down, Subring.coe_natCast, Subring.coe_intCast]
    simp [hx, hb0]

lemma good_BB (o : Option JJ) : Good (BB.{w} o) := by
  cases o with
  | none => exact good_top
  | some p => exact good_Ap p

lemma homs_eq (S : Subring KK.{w}) (hS : Good S) {T : Type*} [CommRing T] (ψ1 ψ2 : S →+* T) :
    ψ1 = ψ2 := by
  ext x
  obtain ⟨a, b, hu, hx⟩ := hS x
  have h1 := congrArg ψ1 hx
  have h2 := congrArg ψ2 hx
  rw [map_mul, map_natCast, map_intCast] at h1 h2
  have hu' := hu.map ψ1
  rw [map_natCast] at hu'
  exact hu'.mul_right_cancel (h1.trans h2.symm)

def phi (S : Subring KK.{w}) : ULift.{w} ℤ →+* S :=
  (Int.castRingHom S).comp (ULift.ringEquiv (R := ℤ)).toRingHom

lemma mem_iff (S : Subring KK.{w}) (hS : Good S) (x : S) :
    ∃ a : ℤ, ∀ R : Ideal S, x ∈ R ↔ (ULift.up a : ULift.{w} ℤ) ∈ R.comap (phi S) := by
  obtain ⟨a, b, hu, hx⟩ := hS x
  refine ⟨a, fun R => ?_⟩
  rw [Ideal.mem_comap]
  have : phi S (ULift.up a) = (a : S) := by simp [phi]; rfl
  rw [this, ← hx]
  constructor
  · intro h; exact R.mul_mem_right _ h
  · intro h
    have := R.mul_mem_right (↑(hu.unit⁻¹) : S) h
    rwa [mul_assoc, hu.mul_val_inv, mul_one] at this

lemma comap_inj (S : Subring KK.{w}) (hS : Good S) :
    Function.Injective (PrimeSpectrum.comap (phi S)) := by
  intro P Q h
  have h' := congrArg PrimeSpectrum.asIdeal h
  simp only [PrimeSpectrum.comap_asIdeal] at h'
  ext x
  obtain ⟨a, ha⟩ := mem_iff S hS x
  rw [ha, ha, h']

def incl (p : JJ) : Ap.{w} p →+* (⊤ : Subring KK.{w}) := Subring.inclusion le_top

lemma away (p : JJ) :
    @IsLocalization.Away (Ap.{w} p) _ ((p.1 : ℕ) : Ap p) (⊤ : Subring KK.{w}) _ (incl p).toAlgebra := by
  let _ := (incl p).toAlgebra
  have hp0 : (p.1 : ℚ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨y, ⟨n, rfl⟩⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨ULift.up (((p.1 : ℚ) ^ n)⁻¹), trivial⟩, ?_⟩
    apply Subtype.ext
    apply ULift.ext
    simp [RingHom.algebraMap_toAlgebra, incl, hp0]
  · intro z
    obtain ⟨e, n', hn', hden⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.1.down.den_nz p.1 p.2.ne_one
    have hn0 : (n' : ℚ) ≠ 0 := by rintro h; exact hn' (by simp [Nat.cast_eq_zero.mp h])
    refine ⟨⟨⟨ULift.up ((z.1.down.num : ℚ) / n'), ⟨z.1.down.num, n', hn', rfl⟩⟩, ⟨(p.1 : Ap p) ^ e, ⟨e, rfl⟩⟩⟩, ?_⟩
    apply Subtype.ext
    apply ULift.ext
    simp only [RingHom.algebraMap_toAlgebra, incl]
    simp only [Subring.coe_mul, ULift.mul_down, SubmonoidClass.coe_pow, Subring.coe_natCast]
    simp
    rw [eq_div_iff hn0, mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul, ← hden, Rat.mul_den_eq_num]
  · intro x y h
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    have := congrArg (fun z : (⊤ : Subring KK.{w}) => z.1) h
    exact Subtype.ext this


open CategoryTheory.Limits

noncomputable def FF : WidePushoutShape JJ ⥤ Scheme.{w} :=
  WidePushoutShape.wideSpan (Spec (CommRingCat.of (⊤ : Subring KK.{w})))
    (fun p => Spec (CommRingCat.of (Ap.{w} p))) (fun p => Spec.map (CommRingCat.ofHom (incl p)))

lemma FF_init (p : JJ) : FF.{w}.map (WidePushoutShape.Hom.init p) = Spec.map (CommRingCat.ofHom (incl p)) := rfl

instance FF_open {i j : WidePushoutShape JJ} (f : i ⟶ j) : IsOpenImmersion (FF.{w}.map f) := by
  match i, j, f with
  | _, _, WidePushoutShape.Hom.id _ =>
    simp only [WidePushoutShape.hom_id, CategoryTheory.Functor.map_id]; infer_instance
  | _, _, WidePushoutShape.Hom.init p =>
    rw [FF_init]
    let _ := (incl.{w} p).toAlgebra
    have := away.{w} p
    exact IsOpenImmersion.of_isLocalization (S := (⊤ : Subring KK.{w})) ((p.1 : ℕ) : Ap p)

lemma ulift_homs_eq {T : Type*} [Ring T] (f1 f2 : ULift.{w} ℤ →+* T) : f1 = f2 := by
  have h : f1.comp (ULift.ringEquiv (R := ℤ)).symm.toRingHom =
      f2.comp (ULift.ringEquiv (R := ℤ)).symm.toRingHom := RingHom.ext_int _ _
  ext x
  have := congrArg (fun g => g x.down) h
  exact this

noncomputable abbrev XX : Scheme.{w} := colimit FF.{w}

lemma w_aux (p : JJ) : Spec.map (CommRingCat.ofHom (incl.{w} p)) ≫ Spec.map (CommRingCat.ofHom (phi (Ap p))) =
    Spec.map (CommRingCat.ofHom (phi.{w} ⊤)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2

noncomputable def ff : XX.{w} ⟶ Spec (CommRingCat.of (ULift.{w} ℤ)) :=
  colimit.desc FF.{w} (WidePushoutShape.mkCocone (Spec.map (CommRingCat.ofHom (phi.{w} ⊤)))
    (fun p => Spec.map (CommRingCat.ofHom (phi.{w} (Ap p)))) (fun p => w_aux p))

lemma ι_ff_some (p : JJ) : colimit.ι FF.{w} (some p) ≫ ff = Spec.map (CommRingCat.ofHom (phi (Ap p))) :=
  colimit.ι_desc _ _

lemma ι_ff_none : colimit.ι FF.{w} none ≫ ff = Spec.map (CommRingCat.ofHom (phi ⊤)) :=
  colimit.ι_desc _ _

lemma unit_Ap (p : JJ) (n : ℕ) (hn : ¬ p.1 ∣ n) : IsUnit ((n : Ap.{w} p)) := by
  have hn0 : (n : ℚ) ≠ 0 := by rintro h; exact hn (by simp [Nat.cast_eq_zero.mp h])
  refine isUnit_iff_exists_inv.mpr ⟨⟨ULift.up ((n : ℚ)⁻¹), ⟨1, n, hn, by simp⟩⟩, ?_⟩
  apply Subtype.ext
  apply ULift.ext
  simp [hn0]

lemma L1 (p : JJ) (P : Ideal (Ap.{w} p)) [hP : P.IsPrime] (n : ℤ) (hn : n ≠ 0)
    (h : (n : Ap p) ∈ P) : ((p.1 : ℕ) : Ap p) ∈ P := by
  obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) p.1 p.2.ne_one
  have h2 : ((n.natAbs : ℕ) : Ap p) ∈ P := by
    rcases Int.natAbs_eq n with h' | h'
    · rw [h', Int.cast_natCast] at h; exact h
    · rw [h', Int.cast_neg, Int.cast_natCast, P.neg_mem_iff] at h; exact h
  rw [he, Nat.cast_mul, Nat.cast_pow] at h2
  have h3 : ((p.1 : Ap p)) ^ e ∈ P := by
    have := P.mul_mem_right (↑((unit_Ap p m hm).unit⁻¹)) h2
    rwa [mul_assoc, IsUnit.mul_val_inv, mul_one] at this
  exact hP.mem_of_pow_mem e h3

lemma L2 (p q : JJ) (hpq : p ≠ q) (P : Ideal (Ap.{w} p)) [hP : P.IsPrime] :
    ((q.1 : ℕ) : Ap p) ∉ P := by
  intro h
  apply hP.ne_top
  refine P.eq_top_of_isUnit_mem h (unit_Ap p q.1 fun hd => hpq ?_)
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp hd)

lemma phi_up (S : Subring KK.{w}) (n : ℤ) : phi S (ULift.up n) = (n : S) := by simp [phi]; rfl

lemma G (p q : JJ) (hpq : p ≠ q) (a : PrimeSpectrum (Ap.{w} p)) (b : PrimeSpectrum (Ap.{w} q))
    (h : PrimeSpectrum.comap (phi (Ap p)) a = PrimeSpectrum.comap (phi (Ap q)) b) :
    (PrimeSpectrum.comap (phi (Ap p)) a).asIdeal = ⊥ := by
  by_contra hne
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hxp : ((x.down : ℤ) : Ap p) ∈ a.asIdeal := by
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hx
    rwa [← phi_up]
  have hn : x.down ≠ 0 := fun h0 => hx0 (ULift.ext _ _ h0)
  have hp := L1 p a.asIdeal x.down hn hxp
  have hmem : (ULift.up ((p.1 : ℕ) : ℤ) : ULift.{w} ℤ) ∈ (PrimeSpectrum.comap (phi (Ap p)) a).asIdeal := by
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, phi_up]
    exact_mod_cast hp
  rw [h, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, phi_up] at hmem
  exact L2 q p (Ne.symm hpq) b.asIdeal (by exact_mod_cast hmem)


lemma ff_apply (p : JJ) (a : FF.{w}.obj (some p)) :
    ff (colimit.ι FF.{w} (some p) a) = PrimeSpectrum.comap (phi (Ap p)) a := by
  rw [← Scheme.Hom.comp_apply, ι_ff_some]
  rfl

def p2 : JJ := ⟨2, Nat.prime_two⟩

lemma to_some (i : WidePushoutShape JJ) (a : FF.{w}.obj i) :
    ∃ (p : JJ) (a' : FF.{w}.obj (some p)), colimit.ι FF.{w} i a = colimit.ι FF.{w} (some p) a' := by
  cases i with
  | none =>
    refine ⟨p2, FF.map (WidePushoutShape.Hom.init p2) a, ?_⟩
    rw [← Scheme.Hom.comp_apply, colimit.w]
  | some p => exact ⟨p, a, rfl⟩

lemma ff_inj : Function.Injective ff.{w} := by
  intro x1 x2 h
  obtain ⟨i, a, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective FF.{w} x1
  obtain ⟨j, b, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective FF.{w} x2
  obtain ⟨p, a, ha⟩ := to_some i a
  obtain ⟨q, b, hb⟩ := to_some j b
  rw [ha, hb, ff_apply, ff_apply] at h
  rw [ha, hb]
  by_cases hpq : p = q
  · subst hpq
    rw [comap_inj _ (good_Ap p) h]
  · obtain ⟨c⟩ : Nonempty (FF.{w}.obj none) := inferInstanceAs (Nonempty (PrimeSpectrum _))
    have e1 : ∀ r : JJ, PrimeSpectrum.comap (phi (Ap r)) (FF.map (WidePushoutShape.Hom.init r) c) =
        PrimeSpectrum.comap (phi.{w} ⊤) c := by
      intro r
      rw [FF_init]
      apply PrimeSpectrum.ext
      change Ideal.comap (phi (Ap r)) (Ideal.comap (incl r)
        (PrimeSpectrum.asIdeal (R := ↥(⊤ : Subring KK.{w})) c)) =
        Ideal.comap (phi ⊤) (PrimeSpectrum.asIdeal (R := ↥(⊤ : Subring KK.{w})) c)
      rw [Ideal.comap_comap, ulift_homs_eq ((incl r).comp (phi (Ap r))) (phi ⊤)]
    have hc := G p q hpq _ _ ((e1 p).trans (e1 q).symm)
    have ha' := G p q hpq a b h
    have hb' := G q p (Ne.symm hpq) b a h.symm
    have k1 : a = FF.map (WidePushoutShape.Hom.init p) c :=
      comap_inj _ (good_Ap p) (PrimeSpectrum.ext (ha'.trans hc.symm))
    have hc' := G q p (Ne.symm hpq) _ _ ((e1 q).trans (e1 p).symm)
    have k2 : b = FF.map (WidePushoutShape.Hom.init q) c :=
      comap_inj _ (good_Ap q) (PrimeSpectrum.ext (hb'.trans hc'.symm))
    rw [k1, k2, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, colimit.w, colimit.w]


lemma to_Spec_eq (S : Subring KK.{w}) (hS : Good S) {T : Scheme.{w}}
    (g h : T ⟶ Spec (CommRingCat.of S)) : g = h :=
  ext_to_Spec (CommRingCat.hom_ext (homs_eq S hS _ _))

lemma maps_eq (i : WidePushoutShape JJ) {T : Scheme.{w}} (g h : T ⟶ FF.{w}.obj i) : g = h := by
  cases i with
  | none => exact to_Spec_eq ⊤ good_top g h
  | some p => exact to_Spec_eq (Ap p) (good_Ap p) g h

lemma ff_mono : Mono ff.{w} := by
  constructor
  intro T g h hgh
  have hpt : ∀ s, g s = h s := fun s => ff_inj (by
    rw [← Scheme.Hom.comp_apply, hgh, Scheme.Hom.comp_apply])
  apply Scheme.hom_ext_of_forall
  intro t
  obtain ⟨i, a, ha⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective FF.{w} (g t)
  refine ⟨g ⁻¹ᵁ (colimit.ι FF.{w} i).opensRange, ⟨a, ha⟩, ?_⟩
  have hmem : ∀ v : ↥(g ⁻¹ᵁ (colimit.ι FF.{w} i).opensRange),
      g ((g ⁻¹ᵁ (colimit.ι FF.{w} i).opensRange).ι v) ∈ Set.range (colimit.ι FF.{w} i) := by
    intro v
    have hv : (g ⁻¹ᵁ (colimit.ι FF.{w} i).opensRange).ι v ∈ (g ⁻¹ᵁ (colimit.ι FF.{w} i).opensRange) := by
      rw [Scheme.Opens.ι_apply]; exact v.2
    exact hv
  have hg : Set.range ((g ⁻¹ᵁ (colimit.ι FF.{w} i).opensRange).ι ≫ g) ⊆
      Set.range (colimit.ι FF.{w} i) := by
    rintro _ ⟨v, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hmem v
  have hh : Set.range ((g ⁻¹ᵁ (colimit.ι FF.{w} i).opensRange).ι ≫ h) ⊆
      Set.range (colimit.ι FF.{w} i) := by
    rintro _ ⟨v, rfl⟩
    rw [Scheme.Hom.comp_apply, ← hpt]
    exact hmem v
  rw [← IsOpenImmersion.lift_fac (colimit.ι FF.{w} i) _ hg,
    ← IsOpenImmersion.lift_fac (colimit.ι FF.{w} i) _ hh,
    maps_eq i (IsOpenImmersion.lift _ _ hg) (IsOpenImmersion.lift _ _ hh)]


instance : Nonempty JJ := ⟨p2⟩

lemma cover : (⋃ p : JJ, Set.range (colimit.ι FF.{w} (some p))) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨i, a, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective FF.{w} x
  obtain ⟨p, a', h⟩ := to_some i a
  exact ⟨p, a', h.symm⟩

lemma conn : ConnectedSpace XX.{w} := by
  have hU : ∀ p : JJ, _root_.IsConnected (Set.range (colimit.ι FF.{w} (some p))) := by
    intro p
    have : ConnectedSpace (FF.{w}.obj (some p)) :=
      inferInstanceAs (ConnectedSpace (PrimeSpectrum (Ap.{w} p)))
    exact isConnected_range (colimit.ι FF.{w} (some p)).continuous
  have hcommon : (⋂ p : JJ, Set.range (colimit.ι FF.{w} (some p))).Nonempty := by
    obtain ⟨c⟩ : Nonempty (FF.{w}.obj none) := inferInstanceAs (Nonempty (PrimeSpectrum _))
    refine ⟨colimit.ι FF.{w} none c, Set.mem_iInter.mpr fun p =>
      ⟨FF.map (WidePushoutShape.Hom.init p) c, ?_⟩⟩
    rw [← Scheme.Hom.comp_apply, colimit.w]
  rw [connectedSpace_iff_univ, ← cover]
  obtain ⟨z, hz⟩ := hcommon
  exact ⟨⟨z, Set.mem_iUnion.mpr ⟨p2, Set.mem_iInter.mp hz p2⟩⟩,
    isPreconnected_iUnion ⟨z, hz⟩ fun p => (hU p).isPreconnected⟩

lemma not_unit (Q : JJ) : ¬ IsUnit ((Q.1 : ℕ) : Ap.{w} Q) := by
  intro hu
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  obtain ⟨a, b, hb, hya⟩ := y.2
  have hb0 : (b : ℚ) ≠ 0 := by rintro h; exact hb (by simp [Nat.cast_eq_zero.mp h])
  have h1 := congrArg (fun z : Ap.{w} Q => z.1.down) hy
  simp only [Subring.coe_mul, ULift.mul_down, Subring.coe_natCast, Subring.coe_one] at h1
  have h1' : ((Q.1 : ℕ) : ℚ) * (a / b) = 1 := by simpa [hya] using h1
  have h2 : (((Q.1 : ℕ) : ℤ) * a : ℚ) = ((b : ℕ) : ℤ) := by
    field_simp at h1'; push_cast; linarith
  have h3 : ((Q.1 : ℕ) : ℤ) * a = ((b : ℕ) : ℤ) := by exact_mod_cast h2
  exact hb (Int.natCast_dvd_natCast.mp ⟨a, h3.symm⟩)

lemma not_aff : ¬ IsAffine XX.{w} := by
  intro hA
  have hc : CompactSpace XX.{w} := inferInstance
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : JJ => Set.range (colimit.ι FF.{w} (some p)))
    (fun p => (colimit.ι FF.{w} (some p)).isOpenEmbedding.isOpen_range) (cover.{w} ▸ subset_rfl)
  obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (t.sup (fun p => p.1) + 1)
  let Q : JJ := ⟨q, hq2⟩
  have hQt : Q ∉ t := fun h => by
    have := Finset.le_sup (f := fun p : JJ => p.1) h
    simp only [Q] at this
    omega
  obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal (Ideal.span {((q : ℕ) : Ap.{w} Q)})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact not_unit Q)
  let y : FF.{w}.obj (some Q) := (⟨m, hm.isPrime⟩ : PrimeSpectrum (Ap.{w} Q))
  have hy := ht (Set.mem_univ (colimit.ι FF.{w} (some Q) y))
  simp only [Set.mem_iUnion] at hy
  obtain ⟨p, hp, b, hb⟩ := hy
  have hpQ : p ≠ Q := fun h => hQt (h ▸ hp)
  have he := congrArg ff hb
  rw [ff_apply, ff_apply] at he
  have h0 := G Q p hpQ.symm y b he.symm
  have hmem : (ULift.up ((q : ℕ) : ℤ) : ULift.{w} ℤ) ∈ (PrimeSpectrum.comap (phi (Ap Q)) y).asIdeal := by
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, phi_up]
    exact_mod_cast hqm (Ideal.mem_span_singleton_self _)
  rw [h0] at hmem
  have h5 := congrArg ULift.down ((Submodule.mem_bot _).mp hmem)
  simp only [ULift.zero_down] at h5
  exact hq2.ne_zero (by exact_mod_cast h5)

lemma krull : ringKrullDim Γ(Spec (CommRingCat.of (ULift.{w} ℤ)), ⊤) = 1 := by
  rw [ringKrullDim_eq_of_ringEquiv (Scheme.ΓSpecIso (CommRingCat.of (ULift.{w} ℤ))).commRingCatIsoToRingEquiv,
    ringKrullDim_eq_of_ringEquiv (ULift.ringEquiv (R := ℤ))]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField


end OMA.S_mo_327550

open OMA.S_mo_327550

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327550.main) := by
  intro h
  exact not_aff (h ff inferInstance krull ff_mono conn)
