import OMAStatements.S_mo_483060

open OMA.S_mo_483060
open LinearMap Module

namespace OMA.P_mo_483060

universe u
variable {F : Type} [Field F]
variable {V W U : Type u} [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]

lemma extend_equiv [FiniteDimensional F V] [FiniteDimensional F W]
    (i : U →ₗ[F] V) (j : U →ₗ[F] W) (hi : Function.Injective i)
    (hj : Function.Injective j) (hd : finrank F V = finrank F W) :
    ∃ e : V ≃ₗ[F] W, ∀ x, e (i x) = j x := by
  classical
  let e := (LinearEquiv.ofInjective i hi).symm.trans (LinearEquiv.ofInjective j hj)
  obtain ⟨C, hC⟩ := (range i).exists_isCompl
  obtain ⟨D, hD⟩ := (range j).exists_isCompl
  let c := (range i).prodEquivOfIsCompl C hC
  let d := (range j).prodEquivOfIsCompl D hD
  have hc := c.finrank_eq
  have hd' := d.finrank_eq
  rw [Module.finrank_prod] at hc hd'
  have he := e.finrank_eq
  have hcd : finrank F C = finrank F D := by omega
  let q := (FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq.mpr hcd).some
  refine ⟨c.symm.trans ((LinearEquiv.prodCongr e q).trans d), ?_⟩
  intro x
  have h : c.symm (i x) = (LinearEquiv.ofInjective i hi x, 0) :=
    (range i).prodEquivOfIsCompl_symm_apply_left C hC (LinearEquiv.ofInjective i hi x)
  simp [h, d, e]

noncomputable def rest (f : End F V) : End F (range f) :=
  f.restrict (fun x _ => ⟨x, rfl⟩)

lemma rest_comm (f : End F V) (k : ℕ) (x : range f) :
    ((rest f ^ k) x : V) = (f ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    change f (((rest f ^ k) x : range f) : V) = _
    rw [ih]

lemma rest_rank (f : End F V) (k : ℕ) :
    finrank F (range (rest f ^ k)) = finrank F (range (f ^ (k+1))) := by
  let t := (range f).subtype.comp (rest f ^ k)
  have ht : t.comp f.rangeRestrict = f ^ (k+1) := by
    ext x
    change ((rest f ^ k) (f.rangeRestrict x) : V) = _
    rw [rest_comm, pow_succ, Module.End.mul_apply]
    rfl
  have h := LinearMap.range_comp_of_range_eq_top t f.range_rangeRestrict
  rw [ht] at h
  let j := (range f).subtype.comp (range (rest f ^ k)).subtype
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  have hrel : range j = range t := by
    dsimp [j, t]
    rw [range_comp, Submodule.range_subtype, range_comp]
  rw [h, ← hrel, LinearMap.finrank_range_of_inj hj]

lemma extend_comm [FiniteDimensional F V] [FiniteDimensional F W]
    (f : End F V) (g : End F W) (hd : finrank F V = finrank F W)
    (e : range f ≃ₗ[F] range g)
    (he : ∀ x, e (rest f x) = rest g (e x)) :
    ∃ E : V ≃ₗ[F] W, ∀ x, E (f x) = g (E x) := by
  classical
  obtain ⟨s, hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  let a := s.comp (e.toLinearMap.comp f.rangeRestrict)
  have ha (x : V) : g.rangeRestrict (a x) = e (f.rangeRestrict x) :=
    LinearMap.congr_fun hs _
  let p := (range g).subtype.comp e.toLinearMap
  let b := p - a.comp (range f).subtype
  have hb (x : range f) : b x ∈ ker g := by
    have h := congrArg Subtype.val (ha x)
    have h' := congrArg Subtype.val (he x)
    change g (a x) = (e (rest f x) : W) at h
    change (e (rest f x) : W) = g (p x) at h'
    change g (p x - a x) = 0
    rw [map_sub, h, h', sub_self]
  let H := (range f).comap (ker f).subtype
  let i : H →ₗ[F] ker f := H.subtype
  let j : H →ₗ[F] ker g :=
    LinearMap.codRestrict (ker g) (p.comp (LinearMap.codRestrict (range f) ((ker f).subtype.comp i) (fun x => x.2))) (by
        intro x
        have h := congrArg Subtype.val (he ⟨x.1.1, x.2⟩)
        have hz : rest f ⟨x.1.1, x.2⟩ = 0 := Subtype.ext x.1.2
        rw [hz, map_zero] at h
        exact h.symm)
  have hi : Function.Injective i := Subtype.val_injective
  have hj : Function.Injective j := by
    intro x y h
    have hh : (e ⟨x.1.1, x.2⟩ : W) = (e ⟨y.1.1, y.2⟩ : W) :=
      congrArg (fun z : ker g => (z : W)) h
    have h' : (⟨x.1.1, x.2⟩ : range f) = ⟨y.1.1, y.2⟩ :=
      e.injective (Subtype.ext hh)
    exact Subtype.ext (Subtype.ext (congrArg (fun z : range f => (z : V)) h'))
  have hk : finrank F (ker f) = finrank F (ker g) := by
    have h1 := f.finrank_range_add_finrank_ker
    have h2 := g.finrank_range_add_finrank_ker
    have h3 := e.finrank_eq
    omega
  obtain ⟨q, hq⟩ := extend_equiv i j hi hj hk
  let c := (ker g).subtype.comp q.toLinearMap - a.comp (ker f).subtype
  have hc (x : ker f) : c x ∈ ker g := by
    change g ((q x : W) - a x) = 0
    have h := congrArg Subtype.val (ha x)
    have hx : f.rangeRestrict x = 0 := Subtype.ext x.2
    rw [hx, map_zero] at h
    change g (a x) = 0 at h
    rw [map_sub, (q x).2, h, sub_self]
  let B : V →ₗ.[F] (ker g) := ⟨range f, LinearMap.codRestrict _ b hb⟩
  let C : V →ₗ.[F] (ker g) := ⟨ker f, LinearMap.codRestrict _ c hc⟩
  have hBC : ∀ (x : B.domain) (y : C.domain), (x : V) = y → B x = C y := by
    intro x y hxy
    have hx : (y : V) ∈ range f := by rw [← hxy]; exact x.2
    have hz : (y : ker f) ∈ H := hx
    have h := hq ⟨y, hz⟩
    apply Subtype.ext
    change p x - a x = (q y : W) - a y
    have hh : (q y : W) = p x := by
      have hh := congrArg Subtype.val h
      change (q y : W) = p ⟨y, hx⟩ at hh
      rw [hh]
      congr 1
      exact Subtype.ext hxy.symm
    rw [hh, hxy]
  let D := B.sup C hBC
  obtain ⟨l, hl⟩ := D.toFun.exists_extend
  let E := a + (ker g).subtype.comp l
  have hE1 (x : range f) : E x = p x := by
    have h := LinearMap.congr_fun hl (⟨x, Submodule.mem_sup_left x.2⟩ : D.domain)
    have h' := (B.left_le_sup C hBC).2 (x := x) (y := ⟨x, Submodule.mem_sup_left x.2⟩) rfl
    change l x = D ⟨x, Submodule.mem_sup_left x.2⟩ at h
    rw [← h'] at h
    change a x + (l x : W) = p x
    rw [h]
    change a x + (p x - a x) = p x
    abel
  have hE2 (x : ker f) : E x = q x := by
    have h := LinearMap.congr_fun hl (⟨x, Submodule.mem_sup_right x.2⟩ : D.domain)
    have h' := (B.right_le_sup C hBC).2 (x := x) (y := ⟨x, Submodule.mem_sup_right x.2⟩) rfl
    change l x = D ⟨x, Submodule.mem_sup_right x.2⟩ at h
    rw [← h'] at h
    change a x + (l x : W) = q x
    rw [h]
    change a x + ((q x : W) - a x) = q x
    abel
  have hcomm (x : V) : E (f x) = g (E x) := by
    change E (f.rangeRestrict x : range f) = _
    rw [hE1 (f.rangeRestrict x)]
    change p (f.rangeRestrict x) = g (a x + l x)
    rw [map_add, (l x).2, add_zero]
    exact (congrArg Subtype.val (ha x)).symm
  have hE : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : E x = 0 := hx
    have hfx := hcomm x
    rw [hx', map_zero] at hfx
    have h := hE1 (f.rangeRestrict x)
    change E (f x) = _ at h
    rw [hfx] at h
    have hz : f.rangeRestrict x = 0 := e.injective (Subtype.ext (by simpa [p] using h.symm))
    have hxk : x ∈ ker f := congrArg Subtype.val hz
    have h := hE2 ⟨x, hxk⟩
    change E x = _ at h
    rw [hx'] at h
    have hqz : q ⟨x, hxk⟩ = 0 := Subtype.ext h.symm
    have hzero : (⟨x, hxk⟩ : ker f) = 0 := q.injective (hqz.trans (q.map_zero).symm)
    exact congrArg (fun z : ker f => (z : V)) hzero
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq E hE hd, hcomm⟩

lemma classify (m : ℕ) : ∀ {V W : Type u} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F V] [FiniteDimensional F W]
    (f : End F V) (g : End F W), f ^ m = 0 →
    (∀ k : ℕ, finrank F (range (f ^ k)) = finrank F (range (g ^ k))) →
    ∃ E : V ≃ₗ[F] W, ∀ x, E (f x) = g (E x) := by
  induction m with
  | zero =>
    intro V W _ _ _ _ _ _ f g hf h
    have hd : finrank F V = finrank F W := by
      have h0 := h 0
      rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id, range_id, range_id, finrank_top, finrank_top] at h0
      exact h0
    have hzero : (1 : End F V) = 0 := by simpa using hf
    have hzero' : (1 : End F W) = 0 := by
      have hh := h 0
      rw [pow_zero, pow_zero, hzero, range_zero, finrank_bot] at hh
      exact range_eq_bot.mp (Submodule.finrank_eq_zero.mp hh.symm)
    have hf' : f = 0 := by calc f = f * 1 := by simp
                                _ = 0 := by rw [hzero, mul_zero]
    have hg' : g = 0 := by calc g = g * 1 := by simp
                                _ = 0 := by rw [hzero', mul_zero]
    exact ⟨(FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq.mpr hd).some, by simp [hf', hg']⟩
  | succ m ih =>
    intro V W _ _ _ _ _ _ f g hf h
    have hd : finrank F V = finrank F W := by
      have h0 := h 0
      rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id, range_id, range_id, finrank_top, finrank_top] at h0
      exact h0
    have hr : rest f ^ m = 0 := by
      ext x
      obtain ⟨y, hy⟩ := x.2
      rw [rest_comm, ← hy, ← Module.End.mul_apply, ← pow_succ, hf]
      rfl
    obtain ⟨e, he⟩ := ih (rest f) (rest g) hr (fun k => by rw [rest_rank, rest_rank]; exact h (k+1))
    exact extend_comm f g hd e he
end OMA.P_mo_483060

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_483060.main := by
  classical
  intro F _ n A B hA
  constructor
  · rintro ⟨P, rfl⟩ k
    rw [P.conj_pow]
    apply le_antisymm
    · have hh : (↑P⁻¹ : Matrix (Fin n) (Fin n) F) * (P.val * A ^ k * P.inv) * P.val = A ^ k := by
        simp [mul_assoc]
      calc
        (A ^ k).rank = _ := congrArg Matrix.rank hh.symm
        _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · intro h
    obtain ⟨m, hm⟩ := hA
    let f := A.toLin'
    let g := B.toLin'
    have hf : f ^ m = 0 := by rw [← Matrix.toLin'_pow, hm]; simp
    have hr (k : ℕ) : finrank F (range (f ^ k)) = finrank F (range (g ^ k)) := by
      rw [← Matrix.toLin'_pow, ← Matrix.toLin'_pow]
      exact h k
    obtain ⟨E, he⟩ := OMA.P_mo_483060.classify m f g hf hr
    let P : (Matrix (Fin n) (Fin n) F)ˣ :=
      ⟨E.toLinearMap.toMatrix', E.symm.toLinearMap.toMatrix',
        by rw [← LinearMap.toMatrix'_comp, E.comp_symm, LinearMap.toMatrix'_id],
        by rw [← LinearMap.toMatrix'_comp, E.symm_comp, LinearMap.toMatrix'_id]⟩
    have hh : E.toLinearMap * f = g * E.toLinearMap := LinearMap.ext he
    refine ⟨P, ?_⟩
    have hmul := congrArg LinearMap.toMatrix' hh
    dsimp [f, g] at hmul
    simp only [LinearMap.toMatrix'_mul, Matrix.toLin'_toMatrix', LinearMap.toMatrix'_toLin'] at hmul
    change P.val * A * P.inv = B
    change P.val * A = B * P.val at hmul
    rw [hmul, mul_assoc, P.val_inv, mul_one]
