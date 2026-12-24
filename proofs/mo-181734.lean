import OMAStatements.S_mo_181734
import Mathlib

-- Problem: mo-181734
-- Upstream: https://mathoverflow.net/questions/181734
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_181734
open OMA.S_mo_181734

variable {R : Type} [CommRing R]

lemma pid [IsDomain R] [IsPrincipalIdealRing R] (M : Type) [AddCommGroup M]
    [Module R M] [Module.Finite R M] : HasFiniteLocallyFreeResolution R M := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let F := Fin n →₀ R
  let f : F →ₗ[R] M := Finsupp.linearCombination R v
  have hf : Function.Surjective f := LinearMap.range_eq_top.mp
    ((Finsupp.range_linearCombination R).trans hv)
  let P : ℕ → Submodule R F
    | 0 => ⊤
    | 1 => LinearMap.ker f
    | _ + 2 => ⊥
  let aug := f.comp (P 0).subtype
  let d : ∀ i, P (i+1) →ₗ[R] P i
    | 0 => Submodule.inclusion (show P 1 ≤ P 0 from le_top)
    | _ + 1 => 0
  refine ⟨1, fun i => P i, inferInstance, inferInstance, fun i => ?_, fun i => ?_,
    aug, d, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · infer_instance
  · intro m
    obtain ⟨u, rfl⟩ := hf m
    exact ⟨⟨u, Submodule.mem_top⟩, rfl⟩
  · ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact u.property
    · intro hz
      exact ⟨⟨z.val, hz⟩, rfl⟩
  · intro i
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      change d i 0 = 0
      exact map_zero _
    · intro hz
      refine ⟨0, ?_⟩
      rw [map_zero]
      cases i with
      | zero => exact Subtype.ext (congrArg (fun u : P 0 => u.val) (LinearMap.mem_ker.mp hz).symm)
      | succ i => exact Subtype.ext (show (0 : F) = z.val from Eq.symm z.property)
  · rintro (_|_|i) hi
    · omega
    · omega
    exact ⟨fun u v => Subtype.ext ((show u.val = 0 from u.property).trans
      (show v.val = 0 from v.property).symm)⟩

def DividesOn (a b : R) {P M : Type} [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] (f : P →ₗ[R] M) :=
  ∀ z, a • f z = 0 → ∃ w, b • f w = f z

lemma onProj {a b : R} (h : ∀ r, a * r = 0 → b ∣ r)
    {P : Type} [AddCommGroup P] [Module R P] [Module.Projective R P]
    (z : P) (hz : a • z = 0) : ∃ w, b • w = z := by
  classical
  obtain ⟨s, hs⟩ := Module.Projective.out (R := R) (P := P)
  have hc : ∀ i, ∃ t, b * t = s z i ∧ (s z i = 0 → t = 0) := by
    intro i
    by_cases hi : s z i = 0
    · exact ⟨0, by simp [hi], fun _ => rfl⟩
    have hh : a • s z = 0 := by rw [← map_smul, hz, map_zero]
    obtain ⟨t, ht⟩ := h (s z i) (congrArg (fun u : P →₀ R => u i) hh)
    exact ⟨t, ht.symm, fun e => (hi e).elim⟩
  choose t ht using hc
  let w := Finsupp.onFinset (s z).support t (fun i hi =>
    Finsupp.mem_support_iff.mpr (mt (ht i).2 hi))
  have hw : b • w = s z := by
    ext i
    exact (ht i).1
  refine ⟨Finsupp.linearCombination R id w, ?_⟩
  rw [← map_smul, hw, hs z]

lemma descend {a b : R} (hab : b * a = 0) (h : ∀ r, a * r = 0 → b ∣ r)
    {P Q M : Type} [AddCommGroup P] [Module R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [AddCommGroup M] [Module R M]
    (f : P →ₗ[R] M) (g : Q →ₗ[R] P) (he : LinearMap.range g = LinearMap.ker f)
    (hg : DividesOn b a g) : DividesOn a b f := by
  intro z hz
  obtain ⟨u, hu⟩ : a • z ∈ LinearMap.range g := by
    rw [he, LinearMap.mem_ker, map_smul, hz]
  obtain ⟨v, hv⟩ := hg u (by rw [hu, smul_smul, hab, zero_smul])
  obtain ⟨w, hw⟩ := onProj h (z - g v) (by rw [smul_sub, hv, hu, sub_self])
  have h0 : f (g v) = 0 := LinearMap.mem_ker.mp (he ▸ (LinearMap.mem_range_self g v))
  exact ⟨w, by rw [← map_smul, hw, map_sub, h0, sub_zero]⟩

lemma obstruction (a b : R) (hab : a * b = 0)
    (ha : ∀ r, a * r = 0 → b ∣ r) (hb : ∀ r, b * r = 0 → a ∣ r)
    (I : Ideal R) (hi : I ≠ ⊤) (ia : a ∈ I) (ib : b ∈ I) :
    ¬ HasFiniteProjectiveResolution R (R ⧸ I) := by
  rintro ⟨n, P, adds, mods, projs, f, d, hf, he, hd, hn⟩
  have hba := (mul_comm b a).trans hab
  have aux : ∀ m i : ℕ, n ≤ i + m →
      DividesOn a b (d i) ∧ DividesOn b a (d i) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      have := hn (i+1) (by omega)
      have dz (z : P (i+1)) : d i z = 0 := by
        rw [Subsingleton.elim z 0, map_zero]
      constructor <;> intro z _ <;> exact ⟨0, by rw [map_zero, smul_zero, dz]⟩
    | succ m ih =>
      intro i hi
      obtain ⟨h₁, h₂⟩ := ih (i+1) (by omega)
      exact ⟨descend hba ha _ _ (hd i) h₂, descend hab hb _ _ (hd i) h₁⟩
  obtain ⟨z, hz⟩ := hf 1
  have kill (r : R) (hr : r ∈ I) (u : R ⧸ I) : r • u = 0 := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
  obtain ⟨w, hw⟩ := descend hba ha f _ he (aux n 0 (by omega)).2 z (kill a ia _)
  rw [kill b ib, hz] at hw
  exact hi ((Ideal.eq_top_iff_one I).mpr (Ideal.Quotient.eq_zero_iff_mem.mp
    ((map_one (Ideal.Quotient.mk I)).trans hw.symm)))

lemma branch (I : Ideal R) (x : R) (hx : Prime x) (h : I ≤ Ideal.span {x}) :
    ∃ p : Ideal (R ⧸ I), p.IsPrime ∧ ∀ r, Ideal.Quotient.mk I r ∈ p ↔ x ∣ r := by
  have := (Ideal.span_singleton_prime hx.ne_zero).mpr hx
  refine ⟨Ideal.comap (Ideal.Quotient.factor h) ⊥, Ideal.comap_isPrime _ _, ?_⟩
  intro r
  rw [Ideal.mem_comap, Ideal.Quotient.factor_mk, Ideal.mem_bot,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma reducedConnected (p q I : Ideal R) (hp : p.IsPrime) (hq : q.IsPrime)
    (he : p ⊓ q = ⊥) (pi : p ≤ I) (qi : q ≤ I) (hi : I ≠ ⊤) :
    IsReduced R ∧ ∀ e : R, e * e = e → e = 0 ∨ e = 1 := by
  have both {r : R} (u : r ∈ p) (v : r ∈ q) : r = 0 :=
    Ideal.mem_bot.mp (he.le (show r ∈ p ⊓ q from ⟨u,v⟩))
  have bad {r : R} (u : r ∈ I) (v : 1 - r ∈ I) : False :=
    hi ((Ideal.eq_top_iff_one I).mpr (by simpa using I.add_mem v u))
  constructor
  · constructor
    rintro r ⟨n, hn⟩
    have hz : r ^ (n+1) = 0 := by rw [pow_succ, hn, zero_mul]
    exact both ((hp.pow_mem_iff_mem _ n.succ_pos).mp (hz ▸ p.zero_mem))
      ((hq.pow_mem_iff_mem _ n.succ_pos).mp (hz ▸ q.zero_mem))
  · intro e h
    have hz : e * (1 - e) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    rcases hp.mem_or_mem (show e * (1-e) ∈ p by rw [hz]; exact p.zero_mem) with u|u <;>
      rcases hq.mem_or_mem (show e * (1-e) ∈ q by rw [hz]; exact q.zero_mem) with v|v
    · exact Or.inl (both u v)
    · exact (bad (pi u) (qi v)).elim
    · exact (bad (qi v) (pi u)).elim
    · exact Or.inr (sub_eq_zero.mp (both u v)).symm

end OMA.Aux_mo_181734

open OMA.S_mo_181734 OMA.Aux_mo_181734 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_181734.main := by
  constructor
  · intro R _ _ _ M _ _ _
    exact pid M
  intro k _
  let x : MvPolynomial (Fin 2) k := X 0
  let y : MvPolynomial (Fin 2) k := X 1
  let J := Ideal.span {x * y}
  let f := Ideal.Quotient.mk J
  let I := nodalMaximalIdeal k
  have px : Prime x := X_prime
  have py : Prime y := X_prime
  have nd : ¬ x ∣ y := fun h => (by decide : (0 : Fin 2) ≠ 1) (X_dvd_X.mp h)
  have dn : ¬ y ∣ x := fun h => (by decide : (1 : Fin 2) ≠ 0) (X_dvd_X.mp h)
  obtain ⟨p,hp,mp⟩ := branch J x px (Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right x y))))
  obtain ⟨q,hq,mq⟩ := branch J y py (Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_left y x))))
  have xp : f x ∈ p := (mp x).mpr dvd_rfl
  have xq : f x ∉ q := mt (mq x).mp dn
  have yp : f y ∉ p := mt (mp y).mp nd
  have eq : p ⊓ q = ⊥ := by
    apply bot_unique
    intro z hz
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨s,hs⟩ := (mp r).mp hz.1
    have h := (mq r).mp hz.2
    rw [hs] at h
    obtain ⟨t,ht⟩ := (py.dvd_or_dvd h).resolve_left dn
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨t, by rw [hs, ht, mul_assoc]⟩
  have xi : f x ∈ I := Ideal.subset_span (by left; rfl)
  have yi : f y ∈ I := Ideal.subset_span (by right; rfl)
  have hi : I ≠ ⊤ := by
    let c : MvPolynomial (Fin 2) k →+* k := constantCoeff
    have cx : c x = 0 := constantCoeff_X _ _
    have cy : c y = 0 := constantCoeff_X _ _
    let g := Ideal.Quotient.lift J c (by
      intro r hr
      obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp hr
      rw [map_mul, map_mul, cx, zero_mul, zero_mul])
    have le : I ≤ RingHom.ker g := by
      apply Ideal.span_le.mpr
      rintro r (rfl|hr)
      · exact cx
      · rw [Set.mem_singleton_iff.mp hr]
        exact cy
    intro h
    have hh : g 1 = 0 := le (h.symm ▸ (Submodule.mem_top : (1 : NodalCurveRing k) ∈ (⊤ : Ideal _)))
    exact one_ne_zero ((map_one g).symm.trans hh)
  have dp : ∀ z ∈ p, f x ∣ z := by
    intro z hz
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact map_dvd f ((mp r).mp hz)
  have dq : ∀ z ∈ q, f y ∣ z := by
    intro z hz
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact map_dvd f ((mq r).mp hz)
  obtain ⟨red, conn⟩ := reducedConnected p q I hp hq eq
    (fun z hz => I.mem_of_dvd (dp z hz) xi) (fun z hz => I.mem_of_dvd (dq z hz) yi) hi
  refine ⟨red, ⟨p,q,hp,hq,fun h => xq (h ▸ xp),eq⟩, conn, inferInstance,
    obstruction (f x) (f y) ?_ ?_ ?_ I hi xi yi⟩
  · rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  · intro r hr
    exact dq r ((hq.mem_or_mem (hr.symm ▸ q.zero_mem : f x * r ∈ q)).resolve_left xq)
  · intro r hr
    exact dp r ((hp.mem_or_mem (hr.symm ▸ p.zero_mem : f y * r ∈ p)).resolve_left yp)
