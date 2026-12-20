import OMAStatements.S_mo_408935
import Mathlib

open OMA.S_mo_408935 MvPolynomial Filter
namespace OMA_Helpers
noncomputable section
variable {n d : ℕ} {P I J : Ideal (Coord n)} {x : Coord n}
abbrev G (n d : ℕ) := homogeneousSubmodule (Fin (n+1)) ℂ d
local instance gr (n : ℕ) : GradedAlgebra (G n) := MvPolynomial.gradedAlgebra

abbrev Hom (I : Ideal (Coord n)) := Ideal.IsHomogeneous (G n) I
lemma dc (x : Coord n) (k : ℕ) :
    (DirectSum.decompose (G n) x k : Coord n) = homogeneousComponent k x :=
  MvPolynomial.decomposition.decompose'_apply x k

lemma hom (h : ∀ f ∈ I, ∀ k : ℕ, homogeneousComponent k f ∈ I) : Hom I := by
  intro k f hf
  rw [dc]; exact h f hf k

lemma homS (hi : Hom I) (hx : x ∈ G n d) : Hom (I ⊔ Ideal.span {x}) :=
  hi.sup (Ideal.homogeneous_span (G n) _ (by rintro _ rfl; exact ⟨d,hx⟩))

abbrev K (I : Ideal (Coord n)) (x : Coord n) := I.colon {x}
lemma mkK {y : Coord n} : y ∈ K I x ↔ y*x ∈ I := Submodule.mem_colon_singleton

lemma projmul (hx : x ∈ G n d) (y : Coord n) (m : ℕ) :
    homogeneousComponent (m+d) (y*x) = homogeneousComponent m y * x := by
  rw [← dc, ← dc]
  exact DirectSum.coe_decompose_mul_add_of_right_mem (G n) (a := y) (i := m) hx

lemma chooseH (h : Hom J) (ne : ¬ J ≤ I) :
    ∃ d x, x ∈ G n d ∧ x ∈ J ∧ x ∉ I := by
  by_contra! e
  apply ne
  intro y hy
  rw [← sum_homogeneousComponent y]
  exact Ideal.sum_mem _ (fun k _ => e k _ (homogeneousComponent_mem _ _) (by rw [← dc]; exact h k hy))

abbrev pt (P : Ideal (Coord n)) (q : P.IsPrime) : PrimeSpectrum (Coord n) := ⟨P,q⟩
lemma co (h : IsVariety P d) : Order.coheight (pt P h.2.1) = ↑(d+1) := by
  apply WithBot.coe_injective
  rw [Order.coheight_eq_krullDim_Ici]
  have e := h.2.2
  rw [ringKrullDim, Order.krullDim_eq_of_orderIso P.primeSpectrumQuotientOrderIsoZeroLocus] at e
  exact e

local instance finiteG (n m : ℕ) : Module.Finite ℂ (G n m) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)

lemma homK (hi : Hom I) (hx : x ∈ G n d) : Hom (K I x) := by
  apply hom
  intro y hy k
  rw [mkK,← projmul hx,← dc]
  exact hi _ (mkK.mp hy)

-- A maximal annihilator of a nonzero homogeneous class in J/I is prime.
lemma primeStep (hi : Hom I) (hj : Hom J) (ne : ¬ J ≤ I) :
    ∃ d x, x ∈ G n d ∧ x ∈ J ∧ x ∉ I ∧ (K I x).IsPrime := by
  let s : Set (Ideal (Coord n)) := {Q | ∃ d x, x ∈ G n d ∧ x ∈ J ∧ x ∉ I ∧ K I x = Q}
  obtain ⟨d,x,hx,hj',hn⟩ := chooseH hj ne
  obtain ⟨Q,⟨k,y,hy,yj,yn,rfl⟩,max⟩ := wellFounded_gt.has_min s
    ⟨_,d,x,hx,hj',hn,rfl⟩
  refine ⟨k,y,hy,yj,yn,(homK hi hy).isPrime_iff.mpr ⟨?_,?_⟩⟩
  · intro e
    have t : 1 ∈ K I y := by rw [e]; trivial
    exact yn (by simpa using mkK.mp t)
  · rintro a b _ ⟨l,hb⟩ hab
    by_cases h : b ∈ K I y
    · exact Or.inr h
    left
    by_contra ha
    apply max (K I (b*y)) ⟨l+k,_,IsHomogeneous.mul hb hy,J.mul_mem_left _ yj,
      fun t => h (mkK.mpr t),rfl⟩
    refine lt_of_le_not_ge ?_ (fun u => ha (u (mkK.mpr ?_)))
    · intro r hr
      rw [mkK,mul_left_comm]
      exact I.mul_mem_left _ (mkK.mp hr)
    · rw [← mul_assoc]
      exact mkK.mp hab

open Module LinearMap
abbrev q (I : Ideal (Coord n)) (m : ℕ) :=
  (Ideal.Quotient.mkₐ ℂ I).toLinearMap.domRestrict (G n m)

lemma hrank (I : Ideal (Coord n)) (m : ℕ) :
    hilbert I m + (finrank ℂ (ker (q I m)) : ℤ) = finrank ℂ (G n m) := by
  have t := finrank_range_add_finrank_ker (q I m)
  unfold q at t
  rw [range_domRestrict] at t
  unfold hilbert q
  exact_mod_cast t

lemma memq {m : ℕ} {y : G n m} : y ∈ ker (q I m) ↔ y.val ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem

-- Compare the image of multiplication by x with the kernel of the quotient map.
set_option maxHeartbeats 1500000 in
lemma hstep (hi : Hom I) (hx : x ∈ G n d) (m : ℕ) :
    hilbert I (m+d) = hilbert (I ⊔ Ideal.span {x}) (m+d) + hilbert (K I x) m := by
  let J := I ⊔ Ideal.span {x}
  let U := ker (q J (m+d))
  let f := (q I (m+d)).domRestrict U
  let g : G n m →ₗ[ℂ] Coord n ⧸ I :=
    (Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp
      ((LinearMap.mul ℂ (Coord n) x).domRestrict (G n m))
  have gval (y : G n m) : g y = Ideal.Quotient.mk I (y.val*x) := by
    rw [mul_comm]; rfl
  have kg : ker g = ker (q (K I x) m) := by
    ext y
    rw [LinearMap.mem_ker,gval,Ideal.Quotient.eq_zero_iff_mem,memq,mkK]
  have kf : (ker f).map U.subtype = ker (q I (m+d)) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y,memq.mpr (Ideal.mem_sup_left (memq.mp hy))⟩,hy,rfl⟩
  have rf : range f = range g := by
    ext t
    constructor
    · rintro ⟨⟨y,hy⟩,rfl⟩
      obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (memq.mp hy)
      obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hb
      refine ⟨⟨_,homogeneousComponent_mem m c⟩,?_⟩
      rw [gval]
      change Ideal.Quotient.mk I (homogeneousComponent m c*x) = Ideal.Quotient.mk I y.val
      have ey : homogeneousComponent (m+d) y.val = y.val := by
        simpa using homogeneousComponent_of_mem (m := m+d) y.property
      rw [mul_comm x] at e
      rw [← e,map_add,projmul hx] at ey
      rw [← e,← ey,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr (show homogeneousComponent (m+d) a ∈ I by
        rw [← dc]; exact hi _ ha),zero_add]
    · rintro ⟨y,rfl⟩
      exact ⟨⟨⟨y.val*x,IsHomogeneous.mul y.property hx⟩,memq.mpr
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)))⟩,(gval y).symm⟩
  have r := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := ↥U) f
  rw [rf,← Submodule.finrank_map_subtype_eq U (ker f),kf] at r
  have s := finrank_range_add_finrank_ker g
  rw [kg] at s
  change hilbert I (m+d) = hilbert J (m+d) + _
  have a := hrank I (m+d)
  have b := hrank J (m+d)
  have c := hrank (K I x) m
  unfold U at r
  linarith only [r,s,a,b,c]

abbrev vertex (n : ℕ) : Ideal (Coord n) := RingHom.ker constantCoeff

lemma vm (n : ℕ) : (vertex n).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective constantCoeff (fun z => ⟨C z, by simp⟩)

lemma vars_le (h : ∀ i, X i ∈ P) : vertex n ≤ P := by
  intro f hf
  have l : idealOfVars (Fin (n+1)) ℂ ≤ P := Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  apply l
  rw [← pow_one (idealOfVars _ _),mem_pow_idealOfVars_iff']
  intro a ha
  have e : a = 0 := (Finsupp.degree_eq_zero_iff a).mp (by omega)
  subst a
  exact hf

lemma varOut (q : P.IsPrime) (ne : Order.coheight (pt P q) ≠ 0) : ∃ i, X i ∉ P := by
  by_contra! h
  apply ne
  rw [Order.coheight_eq_zero,PrimeSpectrum.isMax_iff]
  have e := (vm n).eq_of_le q.ne_top (vars_le h)
  exact e ▸ vm n

lemma posmem {m : ℕ} (hm : 0 < m) (hx : x ∈ G n m) : x ∈ vertex n := by
  change coeff 0 x = 0
  by_contra ne
  have a := (show x.IsHomogeneous m from hx) ne
  simp at a
  omega

lemma zeroH (l : vertex n ≤ I) (m : ℕ) (hm : 0 < m) : hilbert I m = 0 := by
  have t : q I m = 0 := LinearMap.ext (fun y => (memq (I := I) (y := y)).mpr (l (posmem hm y.property)))
  have a := hrank I m
  rw [t,LinearMap.ker_zero,finrank_top] at a
  linarith

lemma vertex_le (h : Hom P) (q : P.IsPrime) (hz : Order.coheight (pt P q) = 0) : vertex n ≤ P := by
  have l : P ≤ vertex n := by
    intro f hf
    have t := h 0 hf
    rw [dc,homogeneousComponent_zero] at t
    change coeff 0 f = 0
    by_contra hn
    exact q.ne_top (Ideal.eq_top_of_isUnit_mem P t ((isUnit_iff_ne_zero.mpr hn).map C))
  exact (Order.coheight_eq_zero.mp hz) (b := pt _ (vm n).isPrime) l

-- The flag b distinguishes eventual vanishing from eventual constancy.
def Ev (b : Prop) (f : ℕ → ℤ) := ∃ z, (b → z = 0) ∧ ∀ᶠ m in atTop, f m = z

-- Filter J/I by homogeneous cyclic modules with prime annihilators.
lemma reduce (b : Prop) (hi : Hom I) (hj : Hom J) (le : I ≤ J)
    (small : ∀ y ∈ J, ∀ Q : Ideal (Coord n), Hom Q → Q.IsPrime → K I y ≤ Q → Ev b (hilbert Q)) :
    Ev b (fun m => hilbert I m - hilbert J m) := by
  induction I using (wellFounded_gt (α := Ideal (Coord n))).induction with
  | h I ih =>
    by_cases h : J ≤ I
    · exact ⟨0,fun _ => rfl,by simp [le_antisymm le h]⟩
    obtain ⟨d,x,hx,xj,xn,p⟩ := primeStep hi hj h
    obtain ⟨z,hz,t⟩ := small x xj _ (homK hi hx) p le_rfl
    let B := I ⊔ Ideal.span {x}
    have l : I < B := lt_of_le_not_ge le_sup_left
      (fun e => xn (e (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
    obtain ⟨a,ha,u⟩ := ih B l (homS hi hx)
      (sup_le le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr xj)))
      (fun y hy Q hq q e => small y hy Q hq q
        (fun r hr => e (mkK.mpr (l.le (mkK.mp hr)))))
    obtain ⟨N,hN⟩ := eventually_atTop.mp t
    refine ⟨a+z,fun r => by rw [ha r,hz r,add_zero],?_⟩
    filter_upwards [u,eventually_ge_atTop (N+d)] with m hm mn
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ m by omega)
    have := hN r (by omega)
    dsimp only [B] at hm ⊢
    rw [hstep hi hx]
    omega

lemma slice (h : Hom P) (_q : P.IsPrime) {i : Fin (n+1)} (hi : X i ∉ P)
    (b : Prop) (s : ∀ Q : Ideal (Coord n), Hom Q → Q.IsPrime → P < Q → Ev b (hilbert Q)) :
    Ev b (hilbert (P ⊔ Ideal.span {X i})) := by
  let J := P ⊔ Ideal.span {X i}
  have hx : X i ∈ G n 1 := isHomogeneous_X _ _
  have t : Ev b (fun m => hilbert J m - hilbert (⊤ : Ideal (Coord n)) m) := by
    apply reduce b (homS h hx) (hom (by intros; trivial)) le_top
    intro y hy Q hq qq e
    have le : J ≤ Q := fun z hz => e (mkK.mpr (J.mul_mem_right _ hz))
    exact s Q hq qq (lt_of_le_not_ge (le_sup_left.trans le)
      (fun ll => hi (ll (le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))))
  obtain ⟨a,ha,ta⟩ := t
  refine ⟨a,ha,?_⟩
  filter_upwards [ta,eventually_gt_atTop 0] with m hm mn
  rwa [zeroH (n := n) le_top m mn,sub_zero] at hm

lemma stepX (h : Hom P) (q : P.IsPrime) {i : Fin (n+1)} (hi : X i ∉ P) (m : ℕ) :
    hilbert P (m+1) = hilbert (P ⊔ Ideal.span {X i}) (m+1) + hilbert P m := by
  have k : K P (X i) = P := le_antisymm (fun y hy => (q.mem_or_mem (mkK.mp hy)).resolve_right hi)
    (fun y hy => mkK.mpr (P.mul_mem_right _ hy))
  rw [hstep h (show X i ∈ G n 1 from isHomogeneous_X _ _),k]

lemma lower (h : IsVariety P 1) (hi : Hom I) (q : I.IsPrime) (l : P < I) :
    Ev False (hilbert I) := by
  by_cases hz : Order.coheight (pt I q) = 0
  · exact ⟨0,fun _ => rfl,(eventually_gt_atTop 0).mono fun m hm => zeroH (vertex_le hi q hz) m hm⟩
  obtain ⟨i,out⟩ := varOut q hz
  have t : Ev True (hilbert (I ⊔ Ideal.span {X i})) := by
    apply slice hi q out
    intro Q hQ qq lt
    have a := Order.coheight_add_one_le (show pt P h.2.1 < pt I q from l)
    have b := Order.coheight_add_one_le (show pt I q < pt Q qq from lt)
    have c := (add_le_add_left b 1).trans a
    rw [co h] at c
    have z : Order.coheight (pt Q qq) = 0 := by
      by_contra ne
      have u : 1 ≤ Order.coheight (pt Q qq) := Order.one_le_iff_ne_zero.mpr ne
      have v := (add_le_add_left (add_le_add_left u 1) 1).trans c
      norm_num at v
    exact ⟨0,fun _ => rfl,(eventually_gt_atTop 0).mono fun m hm => zeroH (vertex_le hQ qq z) m hm⟩
  obtain ⟨z,hz',t⟩ := t
  obtain ⟨N,hN⟩ := eventually_atTop.mp t
  refine ⟨hilbert I N,False.elim, eventually_atTop.mpr ⟨N,?_⟩⟩
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [stepX hi q out, hN _ (by omega),hz' trivial,zero_add,ih]

lemma diff (h : IsVariety P 1) (d : ℕ) :
    ∃ z, ∀ᶠ m in atTop, hilbert P (m+d) - hilbert P m = z := by
  obtain ⟨i,hi⟩ := varOut h.2.1 (by rw [co h]; simp)
  obtain ⟨a,_,ha⟩ := slice (hom h.1) h.2.1 hi False (fun _ => lower h)
  induction d with
  | zero => exact ⟨0,by simp⟩
  | succ d ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨N,hN⟩ := eventually_atTop.1 ha
    refine ⟨a+z,?_⟩
    filter_upwards [hz,eventually_ge_atTop N] with m hm mn
    have u := hN (m+d+1) (by omega)
    rw [← Nat.add_assoc,stepX (hom h.1) h.2.1 hi,u]
    omega

-- The class of x generates J/I at P. The remaining quotient lives over larger primes.
lemma finish (h : IsVariety P 1) (hi : Hom I) (hj : Hom J) (le : I ≤ J)
    (mul : P * J ≤ I) (hx : x ∈ G n d) (xj : x ∈ J) (k : K I x = P)
    (gen : ∀ y ∈ J, ∃ s ∉ P, s*y ∈ I ⊔ Ideal.span {x}) :
    ∃ z, ∀ᶠ m in atTop, hilbert J m + hilbert P m - hilbert I m = z := by
  have t : Ev False (fun m => hilbert (I ⊔ Ideal.span {x}) m - hilbert J m) := by
    apply reduce _ (homS hi hx) hj (sup_le le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr xj)))
    intro y hy Q hq qq e
    obtain ⟨s,hs,sy⟩ := gen y hy
    exact lower h hq qq (lt_of_le_not_ge
      (fun r hr => e (mkK.mpr (Ideal.mem_sup_left (mul (Ideal.mul_mem_mul hr hy)))))
      (fun ll => hs (ll (e (mkK.mpr sy)))))
  obtain ⟨a,_,ha⟩ := t
  obtain ⟨b,hb⟩ := diff h d
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  refine ⟨b-a,?_⟩
  filter_upwards [ha,eventually_ge_atTop (N+d)] with m hm mn
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ m by omega)
  have := hN r (by omega)
  rw [hstep hi hx,k]
  omega

lemma strict (h : IsVariety I d) (t : IsVariety J d) (l : I ≤ J) : J ≤ I := by
  by_contra ne
  have a := Order.coheight_add_one_le (show pt I h.2.1 < pt J t.2.1 from lt_of_le_not_ge l ne)
  rw [co h,co t] at a
  exact (lt_irrefl _) ((ENat.add_one_le_iff (by simp)).mp a)

lemma ht (hs : IsVariety I 2) (hp : IsVariety P 1) (le : I ≤ P) :
    (P.map (Ideal.Quotient.mk I)).height = 1 := by
  let f := Ideal.Quotient.mk I
  let T := P.map f
  have sur : Function.Surjective f := Ideal.Quotient.mk_surjective
  have ker : RingHom.ker f = I := Ideal.mk_ker
  have cp : T.comap f = P := by
    rw [show T = P.map f from rfl,Ideal.comap_map_of_surjective _ sur, show Ideal.comap f ⊥ = I from ker,sup_eq_left.mpr le]
  have lt : I < P := lt_of_le_of_ne le (by
    intro e
    have a := hs.2.2
    rw [e,hp.2.2] at a
    norm_num at a)
  have := hs.2.1
  have := hp.2.1
  have tp : T.IsPrime := Ideal.map_isPrime_of_surjective sur (by rw [ker]; exact le)
  change T.height = 1
  apply le_antisymm
  · rw [show (1 : ℕ∞) = ↑(1:ℕ) by simp, Ideal.height_le_iff]
    intro Q q u
    suffices Q = ⊥ by simp [this]
    by_contra hn
    have sm : StrictMono (Ideal.comap f) := by
      intro A B l
      refine lt_of_le_not_ge (Ideal.comap_mono l.le) fun v => l.not_ge ?_
      simpa only [Ideal.map_comap_of_surjective f sur] using Ideal.map_mono (f := f) v
    have a : I < Q.comap f := lt_of_eq_of_lt ker.symm (sm (bot_lt_iff_ne_bot.mpr hn))
    have b : Q.comap f < P := (sm u).trans_eq cp
    have qp := q.comap f
    have u1 := Order.coheight_add_one_le (show pt I hs.2.1 < pt _ qp from a)
    have u2 := Order.coheight_add_one_le (show pt _ qp < pt P hp.2.1 from b)
    have z := (add_le_add_left u2 1).trans u1
    rw [co hs,co hp] at z
    norm_num at z
  · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    intro ht
    rw [ht] at cp
    exact lt.ne (ker.symm.trans cp)

open IsLocalRing
lemma reg {R : Type} [CommRing R] (T : Ideal R) [tp : T.IsPrime] (r : R) (hr : r ∉ T)
    (h : IsRegularRing (Localization.Away r)) :
    IsRegularLocalRing (Localization.AtPrime T) := by
  let B := Localization.Away r
  let M := Submonoid.powers r
  have dis : Disjoint (M : Set R) T := by
    rw [Set.disjoint_left]
    rintro _ ⟨k,rfl⟩ hk
    exact hr (tp.mem_of_pow_mem k hk)
  let Q := T.map (algebraMap R B)
  have qp : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M B T tp dis
  have eq : Q.comap (algebraMap R B) = T := IsLocalization.under_map_of_isPrime_disjoint M B tp dis
  let L := Localization.AtPrime Q
  have a : IsLocalization.AtPrime L T := by
    have b : IsLocalization.AtPrime L (Q.comap (algebraMap R B)) := inferInstance
    have c : (Q.comap (algebraMap R B)).primeCompl = T.primeCompl := by
      ext x
      simp only [Ideal.mem_primeCompl_iff, eq]
    unfold IsLocalization.AtPrime at b ⊢
    rwa [← c]
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv T.primeCompl L (Localization.AtPrime T)).toRingEquiv

lemma localgen {R : Type} [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (hd : ringKrullDim R = 1) :
    ¬ maximalIdeal R ≤ maximalIdeal R * maximalIdeal R ∧
    ∀ x ∈ maximalIdeal R, x ∉ maximalIdeal R * maximalIdeal R →
    maximalIdeal R ≤ Ideal.span {x} := by
  let M := maximalIdeal R
  have t := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rw [hd] at t
  have e : M.spanFinrank = 1 := by exact_mod_cast t
  obtain ⟨⟨g,hg⟩,hne⟩ := (Submodule.spanFinrank_eq_one_iff M).mp e
  change M = Ideal.span {g} at hg
  have gm : g ∈ M := hg.symm ▸ Ideal.mem_span_singleton_self _
  have gn : g ≠ 0 := by
    rintro rfl
    simp at hg
    exact hne hg
  constructor
  · intro l
    have gg : g ∈ M * M := l gm
    rw [hg, Ideal.span_singleton_mul_span_singleton,Ideal.mem_span_singleton] at gg
    obtain ⟨b,hb⟩ := gg
    rw [mul_assoc] at hb
    have u : 1 = g*b := mul_left_cancel₀ gn (by rwa [mul_one])
    exact (Ideal.IsPrime.ne_top (inferInstance : M.IsPrime)) (Ideal.eq_top_of_isUnit_mem M (M.mul_mem_right b gm) (by rw [← u]; exact isUnit_one))
  · intro x xh xn
    have xx : x ∈ Ideal.span {g} := hg ▸ (show x ∈ M from xh)
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp xx
    have bu : IsUnit b := by
      by_contra hb
      exact xn (Ideal.mul_mem_mul gm hb)
    change M ≤ _
    rw [hg]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr (by
      obtain ⟨c,hc⟩ := bu.exists_right_inv
      exact ⟨c, by rw [mul_assoc,hc,mul_one]⟩)))

-- At the generic point of the curve, choose a homogeneous element outside the square
-- of the maximal ideal of the regular local ring of dimension one.
set_option maxHeartbeats 2000000 in
lemma same (hs : IsSmoothSurface I) (hp : IsVariety P 1) (le : I ≤ P) :
    ∃ z, ∀ᶠ m in atTop, hilbert P m + hilbert P m - hilbert (I ⊔ P * P) m = z := by
  let R := Coord n ⧸ I
  let f := Ideal.Quotient.mk I
  let T := P.map f
  have sur : Function.Surjective f := Ideal.Quotient.mk_surjective
  have ker : RingHom.ker f = I := Ideal.mk_ker
  have cp : T.comap f = P := by
    rw [show T = P.map f from rfl,Ideal.comap_map_of_surjective _ sur, show Ideal.comap f ⊥ = I from ker,sup_eq_left.mpr le]
  have ip := hs.1.2.1
  have pp := hp.2.1
  have tp : T.IsPrime := Ideal.map_isPrime_of_surjective sur (by rw [ker]; exact le)
  obtain ⟨i,hi⟩ := varOut hp.2.1 (by rw [co hp]; simp)
  have out : f (X i) ∉ T := fun h => hi (cp ▸ (show X i ∈ T.comap f from h))
  let L := Localization.AtPrime T
  have rg : IsRegularLocalRing L := reg T _ out (hs.2 i)
  have hd : ringKrullDim L = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height T L,show T.height = 1 from ht hs.1 hp le]
    simp
  obtain ⟨ne,gen⟩ := localgen (R := L) hd
  let g := algebraMap R L
  let a := g.comp f
  let M := maximalIdeal L
  have mp : P.map a = M := by
    rw [show a = g.comp f from rfl,← Ideal.map_map]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal T L
  have nl : ¬ P ≤ (M*M).comap a := by
    intro l
    apply ne
    have e : P.map a ≤ M*M := Ideal.map_le_iff_le_comap.mpr l
    rwa [mp] at e
  obtain ⟨d,x,hx,xp,xn⟩ := chooseH (hom hp.1) nl
  have xm : a x ∈ M := mp ▸ Ideal.mem_map_of_mem a xp
  have xg := gen _ xm xn
  let B := I ⊔ P*P
  have ib : I ≤ B := le_sup_left
  have pb : P*P ≤ B := le_sup_right
  have bl : B.map a ≤ M*M := by
    rw [show B = I ⊔ P*P from rfl,Ideal.map_sup,Ideal.map_mul,mp]
    refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) le_rfl
    intro y hy
    change g (Ideal.Quotient.mk I y) ∈ M*M
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy,map_zero]
    exact zero_mem _
  have kh : K B x = P := by
    refine le_antisymm ?_ (fun y hy => mkK.mpr (pb (Ideal.mul_mem_mul hy xp)))
    intro y hy
    by_contra yn
    have hfy : f y ∈ T.primeCompl := fun h => yn (cp ▸ (show y ∈ T.comap f from h))
    have unit : IsUnit (a y) := IsLocalization.map_units L (⟨f y,hfy⟩ : T.primeCompl)
    have hh := bl (Ideal.mem_map_of_mem a (mkK.mp hy))
    rw [map_mul] at hh
    obtain ⟨r,hr⟩ := unit.exists_left_inv
    have hh' := (M*M).mul_mem_left r hh
    rw [← mul_assoc,hr,one_mul] at hh'
    exact xn hh'
  apply finish hp ((hom hs.1.1).sup ((hom hp.1).mul (hom hp.1))) (hom hp.1)
    (sup_le le Ideal.mul_le_left) pb hx xp kh
  intro y hy
  let A := B ⊔ Ideal.span {x}
  have ya : a y ∈ A.map a := by
    rw [show A = B ⊔ Ideal.span {x} from rfl,Ideal.map_sup,Ideal.map_span,Set.image_singleton]
    exact Ideal.mem_sup_right (xg (show a y ∈ M from mp ▸ Ideal.mem_map_of_mem a hy))
  change g (f y) ∈ A.map (g.comp f) at ya
  rw [← Ideal.map_map] at ya
  obtain ⟨s,hs',hs''⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff T.primeCompl L (A.map f) (f y)).mp ya
  obtain ⟨r,rfl⟩ := sur s
  refine ⟨r,fun hr => hs' (Ideal.mem_map_of_mem f hr),?_⟩
  have ca : (A.map f).comap f = A := by
    rw [Ideal.comap_map_of_surjective _ sur,show Ideal.comap f ⊥ = I from ker,sup_eq_left.mpr (ib.trans le_sup_left)]
  change r*y ∈ A
  rw [← ca,Ideal.mem_comap,map_mul]
  exact hs''

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_408935.main := by
  intro n S C D hs hc hd sc sd
  let : GradedAlgebra (G n) := gr n
  by_cases e : C = D
  · subst D
    exact same hs hc sc
  have ne : ¬ C ≤ D := fun l => e (le_antisymm l (strict hc hd l))
  obtain ⟨d,x,hx,xc,xn⟩ := chooseH (hom hc.1) ne
  let B := S ⊔ C * D
  have mul : D * C ≤ B := by rw [mul_comm]; exact le_sup_right
  have le : B ≤ D := sup_le sd Ideal.mul_le_right
  have k : K B x = D := by
    refine le_antisymm ?_ (fun y hy => mkK.mpr (mul (Ideal.mul_mem_mul hy xc)))
    intro y hy
    exact (hd.2.1.mem_or_mem (le (mkK.mp hy))).resolve_right xn
  apply finish hd ((hom hs.1.1).sup ((hom hc.1).mul (hom hd.1))) (hom hc.1)
    (sup_le sc Ideal.mul_le_left) mul hx xc k
  intro y _
  exact ⟨x,xn,Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))⟩
