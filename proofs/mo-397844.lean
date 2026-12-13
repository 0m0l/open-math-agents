import OMAStatements.S_mo_397844
import Mathlib
open OMA.S_mo_397844 CategoryTheory AlgebraicGeometry MvPolynomial
universe u
private abbrev inc {T : Type u} [CommRing T] (s : T) := algebraMap T (Localization.Away s)
private lemma loc_ext {T B : Type u} [CommRing T] [CommRing B] (s : T) {v w : Localization.Away s →+* B} (h : v.comp (inc s) = w.comp (inc s)) : v = w := by exact IsLocalization.ringHom_ext (Submonoid.powers s) h
private lemma lift_comp {T B : Type u} [CommRing T] [CommRing B] (s : T) {p : T →+* B} (h : IsUnit (p s)) : (IsLocalization.Away.lift s h).comp (inc s) = p := by ext1 t; exact IsLocalization.Away.lift_eq s h t
private lemma funit {T B : Type u} [CommRing T] [CommRing B] (s : T) (v : Localization.Away s →+* B) : IsUnit ((v.comp (inc s)) s) := (IsLocalization.map_units (Localization.Away s) (⟨s,1,by simp⟩ : Submonoid.powers s)).map v
private lemma fzero {T B : Type u} [CommRing T] [CommRing B] (s a : T) (e : ℕ) (v : Localization.Away s →+* B) : v (frac s a e) = 0 ↔ (v.comp (inc s)) a = 0 := by
  have h := congrArg v (IsLocalization.mk'_spec (Localization.Away s) a (⟨s^e, ⟨e,rfl⟩⟩ : Submonoid.powers s))
  change v (frac s a e * inc s (s^e)) = v (inc s a) at h
  rw [map_mul, map_pow, map_pow] at h
  rw [← RingHom.comp_apply, ← RingHom.comp_apply] at h
  rw [← h, (funit s v |>.pow e).mul_left_eq_zero]
private lemma forward {R A : CommRingCat.{u}} {φ : R ⟶ A} {q : PrimeSpectrum A} {d : ℕ} (H : WG R A φ q d) : Bosch R A φ q d := by
  obtain ⟨m,p,s,a,hp,hs,ha,hJ,h⟩ := H
  let l : Localization.Away s →+* A := IsLocalization.Away.lift s hs
  have hl : l.comp (inc s) = p := lift_comp s hs
  refine ⟨m,s,l,a,fun _ => 0,?_,?_,?_,?_⟩
  · simpa only [← hl] using hp
  · intro i; rw [fzero,hl]; exact ha i
  · change LinearIndependent _ (fun i j => res q ((l.comp (inc s)) _) / res q ((l.comp (inc s)) _) ^ 2)
    simpa [hl] using hJ
  · intro B _ w hw
    obtain ⟨y,hy,hu⟩ := h B (w.comp (inc s)) (funit s w) (fun i => (fzero _ _ _ _).mp (hw i))
    refine ⟨y, loc_ext s ?_, ?_⟩
    · rw [RingHom.comp_assoc,hl,hy]
    · intro z hz; apply hu; rw [← hl, ← RingHom.comp_assoc,hz]
private lemma backward {R A : CommRingCat.{u}} {φ : R ⟶ A} {q : PrimeSpectrum A} {d : ℕ} (H : Bosch R A φ q d) : WG R A φ q d := by
  obtain ⟨m,s,l,a,e,hp,ha,hJ,h⟩ := H
  let p := l.comp (inc s)
  have h0 (i) : p (a i) = 0 := (fzero _ _ _ _).mp (ha i)
  refine ⟨m,p,s,a,hp,funit s l,h0,?_,?_⟩
  · let b (i : Fin m) := res q (p (s ^ e i))
    have hb (i) : b i ≠ 0 := by simpa only [b,p,map_pow] using ((funit s l |>.pow (e i)).map (res q)).ne_zero
    let row (i : Fin m) (j : Fin (m+d)) := res q (p (pderiv j (a i)))
    have hh : LinearIndependent q.asIdeal.ResidueField (fun i => (b i)⁻¹ • row i) := by
      convert hJ using 1
      funext i j
      change (b i)⁻¹ * row i j = res q (p _) / b i ^ 2
      simp only [map_sub,map_mul,h0,zero_mul,sub_zero]
      change (b i)⁻¹ * row i j = (b i * row i j) / b i ^ 2
      field_simp [hb i] <;> ring
    let u (i : Fin m) : q.asIdeal.ResidueFieldˣ := (isUnit_iff_ne_zero.mpr (hb i)).unit
    have hu (i) : (u i).val = b i := IsUnit.unit_spec _
    have h' := hh.units_smul u
    convert h' using 1
    funext i j
    change row i j = (u i).val * ((b i)⁻¹ * row i j)
    rw [hu, ← mul_assoc, mul_inv_cancel₀ (hb i), one_mul]
  · intro B _ v hv hv0
    let w : Localization.Away s →+* B := IsLocalization.Away.lift s hv
    have hw : w.comp (inc s) = v := lift_comp s hv
    obtain ⟨y,hy,hu⟩ := h B w (fun i => (fzero _ _ _ _).mpr (hw ▸ hv0 i))
    refine ⟨y,?_,?_⟩
    · change y.comp (l.comp _) = _; rw [← RingHom.comp_assoc,hy,hw]
    · intro z hz; apply hu; apply loc_ext s; rw [RingHom.comp_assoc,hw]; exact hz

theorem OMA.solution : type_of% @OMA.S_mo_397844.main := by
  intro X Y f d
  constructor <;> intro h x <;> obtain ⟨c,hc⟩ := h x
  · exact ⟨c,forward hc⟩
  · exact ⟨c,backward hc⟩
