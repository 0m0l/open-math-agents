import OMAStatements.S_mo_512328

open OMA.S_mo_512328
open LinearMap

namespace OMA.P_mo_512328

variable {A : Type} [Ring A]
variable {X Y Z W : Type}
variable [AddCommGroup X] [Module Aᵐᵒᵖ X]
variable [AddCommGroup Y] [Module Aᵐᵒᵖ Y]
variable [AddCommGroup Z] [Module Aᵐᵒᵖ Z]
variable [AddCommGroup W] [Module Aᵐᵒᵖ W]

lemma desc {f : X →ₗ[Aᵐᵒᵖ] Y} {g : Y →ₗ[Aᵐᵒᵖ] Z}
    (e : IsShortExact f g) (t : Y →ₗ[Aᵐᵒᵖ] W) (h : t.comp f = 0) :
    ∃ b : Z →ₗ[Aᵐᵒᵖ] W, b.comp g = t := by
  have le : ker g ≤ ker t := by
    rw [← e.2.2]
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun h x
  refine ⟨((ker g).liftQ t le).comp (g.quotKerEquivOfSurjective e.2.1).symm.toLinearMap, ?_⟩
  ext y
  simp

lemma asc {f : X →ₗ[Aᵐᵒᵖ] Y} {g : Y →ₗ[Aᵐᵒᵖ] Z}
    (e : IsShortExact f g) (t : W →ₗ[Aᵐᵒᵖ] Y) (h : g.comp t = 0) :
    ∃ b : W →ₗ[Aᵐᵒᵖ] X, f.comp b = t := by
  have ht : ∀ w, t w ∈ range f := by
    rw [e.2.2]
    exact fun w => DFunLike.congr_fun h w
  refine ⟨(LinearEquiv.ofInjective f e.1).symm.toLinearMap.comp (t.codRestrict (range f) ht), ?_⟩
  ext w
  simp

lemma vanish {f : X →ₗ[Aᵐᵒᵖ] Y} {g : Y →ₗ[Aᵐᵒᵖ] Z}
    (e : IsShortExact f g) (x : X) : g (f x) = 0 :=
  show f x ∈ ker g from e.2.2 ▸ mem_range_self f x

lemma split_equiv {f : X →ₗ[Aᵐᵒᵖ] Y} {g : Y →ₗ[Aᵐᵒᵖ] Z}
    (e : IsShortExact f g) : IsSplitMono f ↔ IsSplitEpi g := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨s, hs⟩ := desc e (LinearMap.id - f.comp r) (by ext x; simp [show r (f x) = x from DFunLike.congr_fun hr x])
    refine ⟨s, ?_⟩
    ext z
    obtain ⟨y, rfl⟩ := e.2.1 z
    have hh : s (g y) = y - f (r y) := DFunLike.congr_fun hs y
    simp [hh, vanish e]
  · rintro ⟨s, hs⟩
    obtain ⟨r, hr⟩ := asc e (LinearMap.id - s.comp g) (by ext y; simp [show g (s (g y)) = g y from DFunLike.congr_fun hs (g y)])
    refine ⟨r, ?_⟩
    ext x
    apply e.1
    have hh : f (r (f x)) = f x - s (g (f x)) := DFunLike.congr_fun hr (f x)
    simp [hh, vanish e]

lemma dichotomy [IsArtinian Aᵐᵒᵖ X] [IsNoetherian Aᵐᵒᵖ X]
    (hx : IsIndecomposable A X) (a : Module.End Aᵐᵒᵖ X) :
    Function.Bijective a ∨ Function.Bijective (1 - a : Module.End Aᵐᵒᵖ X) := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp a.eventually_isCompl_ker_pow_range_pow
  have hc := hn (n+1) (by omega)
  rcases hx.2 _ _ hc.codisjoint.eq_top hc.disjoint with h | h
  · have hi := LinearMap.ker_eq_bot.mp h
    have ha : Function.Injective a := by
      intro x y eq
      apply hi
      rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, eq]
    exact Or.inl ⟨ha, IsArtinian.surjective_of_injective_endomorphism a ha⟩
  · exact Or.inr ((Module.End.isUnit_iff _).mp (IsNilpotent.isUnit_one_sub ⟨n+1, LinearMap.range_eq_bot.mp h⟩))

lemma forward [IsNoetherianRing Aᵐᵒᵖ] [IsArtinianRing Aᵐᵒᵖ]
    [Module.Finite Aᵐᵒᵖ Y] [Module.Finite Aᵐᵒᵖ Z]
    {f : X →ₗ[Aᵐᵒᵖ] Y} {g : Y →ₗ[Aᵐᵒᵖ] Z}
    (e : IsShortExact f g) (ns : ¬ IsSplitEpi g) (hz : IsIndecomposable A Z)
    (ar : HasAR f) : HasARStar g := by
  intro W _ _ _ k nk
  let P := ker (g.coprod (-k))
  let i : X →ₗ[Aᵐᵒᵖ] P := (f.prod 0).codRestrict P (by intro x; simp [P, vanish e])
  let p : P →ₗ[Aᵐᵒᵖ] Y := (fst _ _ _).comp P.subtype
  let q : P →ₗ[Aᵐᵒᵖ] W := (snd _ _ _).comp P.subtype
  have hp (u : P) : g (p u) = k (q u) := by
    have hu := u.property
    change g u.val.1 + -(k u.val.2) = 0 at hu
    change g u.val.1 = k u.val.2
    exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hu)
  have ip (x : X) : p (i x) = f x := rfl
  have iq (x : X) : q (i x) = 0 := rfl
  have ep : IsShortExact i q := by
    refine ⟨fun x y h => e.1 (congrArg p h), ?_, ?_⟩
    · intro w
      obtain ⟨y, hy⟩ := e.2.1 (k w)
      exact ⟨⟨(y,w), by change g y + -(k w) = 0; simp [hy]⟩, rfl⟩
    · ext u
      constructor
      · rintro ⟨x, rfl⟩
        exact iq x
      · intro hu
        change q u = 0 at hu
        have hy : p u ∈ ker g := by simp [hp, hu]
        rw [← e.2.2] at hy
        obtain ⟨x, hx⟩ := hy
        exact ⟨x, Subtype.ext (Prod.ext hx hu.symm)⟩
  by_cases si : IsSplitMono i
  · obtain ⟨s, hs⟩ := (split_equiv ep).mp si
    exact ⟨p.comp s, by ext w; simpa [hp] using congrArg k (DFunLike.congr_fun hs w)⟩
  · obtain ⟨t, ht⟩ := ar P i si
    obtain ⟨a, ha⟩ := desc e (q.comp t) (by ext x; simp [show t (f x) = i x from DFunLike.congr_fun ht x, iq])
    obtain ⟨b, hb⟩ := desc e (LinearMap.id - p.comp t) (by ext x; simp [show t (f x) = i x from DFunLike.congr_fun ht x, ip])
    have hab (z : Z) : g (b z) = z - k (a z) := by
      obtain ⟨y, rfl⟩ := e.2.1 z
      have h1 : b (g y) = y - p (t y) := DFunLike.congr_fun hb y
      have h2 : a (g y) = q (t y) := DFunLike.congr_fun ha y
      simp [h1, h2, hp]
    rcases dichotomy hz (k.comp a) with h | h
    · exact (nk ⟨a.comp (LinearEquiv.ofBijective _ h).symm.toLinearMap, by ext z; exact (LinearEquiv.ofBijective _ h).apply_symm_apply z⟩).elim
    · exact (ns ⟨b.comp (LinearEquiv.ofBijective _ h).symm.toLinearMap, by
        ext z
        rw [comp_apply, comp_apply, hab]
        exact (LinearEquiv.ofBijective _ h).apply_symm_apply z⟩).elim

lemma backward [IsNoetherianRing Aᵐᵒᵖ] [IsArtinianRing Aᵐᵒᵖ]
    [Module.Finite Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ Y]
    {f : X →ₗ[Aᵐᵒᵖ] Y} {g : Y →ₗ[Aᵐᵒᵖ] Z}
    (e : IsShortExact f g) (ns : ¬ IsSplitEpi g) (hx : IsIndecomposable A X)
    (ar : HasARStar g) : HasAR f := by
  intro W _ _ _ h nh
  let P := range (f.prod (-h))
  let Q := (Y × W) ⧸ P
  let p : Y →ₗ[Aᵐᵒᵖ] Q := P.mkQ.comp (inl _ _ _)
  let j : W →ₗ[Aᵐᵒᵖ] Q := P.mkQ.comp (inr _ _ _)
  let q : Q →ₗ[Aᵐᵒᵖ] Z := P.liftQ (g.coprod 0) (by rintro _ ⟨x,rfl⟩; simp [vanish e])
  have qp (y : Y) : q (p y) = g y := by change g y + (0 : W →ₗ[Aᵐᵒᵖ] Z) 0 = g y; simp
  have qj (w : W) : q (j w) = 0 := by change g 0 + (0 : W →ₗ[Aᵐᵒᵖ] Z) w = 0; simp
  have pj (x : X) : p (f x) = j (h x) := by
    apply sub_eq_zero.mp
    change P.mkQ (f x, 0) - P.mkQ (0, h x) = 0
    rw [← map_sub]
    apply (Submodule.Quotient.mk_eq_zero P).mpr
    exact ⟨x, by simp⟩
  have ep : IsShortExact j q := by
    refine ⟨?_, ?_, ?_⟩
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro w hw
      have hm : (0,w) ∈ P := (Submodule.Quotient.mk_eq_zero P).mp hw
      obtain ⟨x,hxx⟩ := hm
      have h1 : f x = 0 := congrArg Prod.fst hxx
      have h2 : -h x = w := congrArg Prod.snd hxx
      have : x = 0 := e.1 (h1.trans (map_zero f).symm)
      simpa [this] using h2.symm
    · intro z
      obtain ⟨y,rfl⟩ := e.2.1 z
      exact ⟨p y, qp y⟩
    · ext u
      constructor
      · rintro ⟨w,rfl⟩
        exact qj w
      · intro hu
        obtain ⟨⟨y,w⟩,rfl⟩ := P.mkQ_surjective u
        have hy : g y = 0 := by
          change g y + (0 : W →ₗ[Aᵐᵒᵖ] Z) w = 0 at hu
          simpa using hu
        obtain ⟨x,rfl⟩ := e.2.2.symm ▸ (show y ∈ ker g from hy)
        refine ⟨h x + w, ?_⟩
        have hh : P.mkQ (f x,w) = p (f x) + j w := by
          change P.mkQ (f x,w) = P.mkQ (f x,0) + P.mkQ (0,w)
          rw [← map_add]; simp
        rw [hh, pj, map_add]
  by_cases sq : IsSplitEpi q
  · obtain ⟨r,hr⟩ := (split_equiv ep).mpr sq
    exact ⟨r.comp p, by ext x; simp [pj, show r (j (h x)) = h x from DFunLike.congr_fun hr (h x)]⟩
  · obtain ⟨t,ht⟩ := ar Q q sq
    obtain ⟨a,ha⟩ := asc e (t.comp j) (by ext w; simp [show g (t (j w)) = q (j w) from DFunLike.congr_fun ht (j w), qj])
    obtain ⟨b,hb⟩ := asc e (LinearMap.id - t.comp p) (by ext y; simp [show g (t (p y)) = q (p y) from DFunLike.congr_fun ht (p y), qp])
    have hab (x : X) : b (f x) = x - a (h x) := by
      apply e.1
      have h1 : f (b (f x)) = f x - t (p (f x)) := DFunLike.congr_fun hb (f x)
      have h2 : f (a (h x)) = t (j (h x)) := DFunLike.congr_fun ha (h x)
      simp [h1, h2, pj]
    rcases dichotomy hx (a.comp h) with hh | hh
    · exact (nh ⟨(LinearEquiv.ofBijective _ hh).symm.toLinearMap.comp a, by ext x; exact (LinearEquiv.ofBijective _ hh).symm_apply_apply x⟩).elim
    · exact (ns ((split_equiv e).mp ⟨(LinearEquiv.ofBijective _ hh).symm.toLinearMap.comp b, by
        ext x
        rw [comp_apply, comp_apply, hab]
        exact (LinearEquiv.ofBijective _ hh).symm_apply_apply x⟩)).elim

end OMA.P_mo_512328

open OMA.P_mo_512328

theorem OMA.solution : type_of% @OMA.S_mo_512328.main := by
  intro k A _ _ _ _ _ X Y Z _ _ _ _ _ _ _ _ _ f g e ns hx hz
  haveI : Module.Finite k Aᵐᵒᵖ := inferInstance
  haveI : IsArtinianRing Aᵐᵒᵖ := IsArtinianRing.of_finite k _
  haveI : IsNoetherianRing Aᵐᵒᵖ := isNoetherian_of_tower k (inferInstance : IsNoetherian k Aᵐᵒᵖ)
  exact ⟨forward e ns hz, backward e ns hx⟩
