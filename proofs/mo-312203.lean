import OMAStatements.S_mo_312203
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #188680 by xor2k.
open OMA.S_mo_312203
open scoped Pointwise

namespace CMExample

abbrev A := PowerSeries (PowerSeries ℝ)
abbrev S := PowerSeries (PowerSeries ℂ)

noncomputable def x : A := PowerSeries.X
noncomputable def y : A := PowerSeries.C PowerSeries.X
noncomputable def cc : A →+* ℝ := PowerSeries.constantCoeff.comp PowerSeries.constantCoeff
noncomputable def emb : A →+* S := PowerSeries.map (PowerSeries.map Complex.ofRealHom)
noncomputable def ii : S := PowerSeries.C (PowerSeries.C Complex.I)

lemma ii_sq : ii * ii = -1 := by
  simp only [ii, ← map_mul, Complex.I_mul_I, map_neg, map_one]

noncomputable def ev (a b : A) : S := emb a + emb b * ii

lemma ev_add (a b c d : A) : ev (a+c) (b+d) = ev a b + ev c d := by
  simp only [ev, map_add]
  ring

lemma ev_mul (a b c d : A) : ev a b * ev c d = ev (a*c-b*d) (a*d+b*c) := by
  simp only [ev, map_add, map_sub, map_mul]
  linear_combination (emb b * emb d) * ii_sq

lemma ev_inj {a b c d : A} (h : ev a b = ev c d) : a = c ∧ b = d := by
  have hc (j k : ℕ) :
      ((PowerSeries.coeff k (PowerSeries.coeff j a) : ℝ) : ℂ) +
          ((PowerSeries.coeff k (PowerSeries.coeff j b) : ℝ) : ℂ) * Complex.I =
      ((PowerSeries.coeff k (PowerSeries.coeff j c) : ℝ) : ℂ) +
          ((PowerSeries.coeff k (PowerSeries.coeff j d) : ℝ) : ℂ) * Complex.I := by
    have hh := congrArg (fun z : S => PowerSeries.coeff k (PowerSeries.coeff j z)) h
    simpa [ev, emb, ii, PowerSeries.coeff_map, PowerSeries.coeff_mul_C] using hh
  constructor
  · apply PowerSeries.ext
    intro j
    apply PowerSeries.ext
    intro k
    simpa [Complex.mul_re, Complex.add_re] using congrArg Complex.re (hc j k)
  · apply PowerSeries.ext
    intro j
    apply PowerSeries.ext
    intro k
    simpa [Complex.mul_im, Complex.add_im] using congrArg Complex.im (hc j k)

lemma x_ne : x ≠ 0 := PowerSeries.X_ne_zero

lemma cc_x : cc x = 0 := by simp [cc, x]
lemma cc_y : cc y = 0 := by simp [cc, y]

lemma base_decomp {a : A} (ha : cc a = 0) : ∃ b c : A, a = x*b + y*c := by
  have h₁ : PowerSeries.X ∣ PowerSeries.constantCoeff a :=
    PowerSeries.X_dvd_iff.mpr ha
  obtain ⟨c, hc⟩ := h₁
  have h₂ : PowerSeries.X ∣ a - PowerSeries.C (PowerSeries.constantCoeff a) :=
    PowerSeries.X_dvd_iff.mpr (by simp)
  obtain ⟨b, hb⟩ := h₂
  refine ⟨b, PowerSeries.C c, ?_⟩
  change a - PowerSeries.C (PowerSeries.constantCoeff a) = x * b at hb
  rw [← hb, show y * PowerSeries.C c = PowerSeries.C (PowerSeries.constantCoeff a) by
    rw [y, ← map_mul, ← hc]]
  abel

noncomputable def coords (a b c d : A) : S × S :=
  (ev a (x*(x*c+y*d)), ev (a+x^2*b) (x*(x*c+(y+x)*d)))

lemma coords_inj {a b c d e f g h : A} (hh : coords a b c d = coords e f g h) :
    a = e ∧ b = f ∧ c = g ∧ d = h := by
  have H := ev_inj (congrArg Prod.fst hh)
  have J := ev_inj (congrArg Prod.snd hh)
  have K := mul_left_cancel₀ x_ne H.2
  have L := mul_left_cancel₀ x_ne J.2
  have hd : d = h := by
    apply mul_left_cancel₀ x_ne
    linear_combination L - K
  have hc : c = g := by
    apply mul_left_cancel₀ x_ne
    linear_combination K - y * hd
  refine ⟨H.1, ?_, hc, hd⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 x_ne)
  linear_combination J.1 - H.1

noncomputable instance : Algebra A (S × S) := (RingHom.prod emb emb).toAlgebra

noncomputable def R : Subalgebra A (S × S) where
  carrier := {z | ∃ a b c d, coords a b c d = z}
  zero_mem' := ⟨0,0,0,0, by simp [coords, ev]⟩
  one_mem' := ⟨1,0,0,0, by simp [coords, ev]⟩
  add_mem' := by
    rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨e,f,g,h,rfl⟩
    refine ⟨a+e,b+f,c+g,d+h, Prod.ext ?_ ?_⟩
    · change ev _ _ = ev _ _ + ev _ _
      rw [← ev_add]
      congr 1 <;> ring
    · change ev _ _ = ev _ _ + ev _ _
      rw [← ev_add]
      congr 1 <;> ring
  mul_mem' := by
    rintro _ _ ⟨a,b,c,d,rfl⟩ ⟨e,f,g,h,rfl⟩
    let u := x*c+y*d
    let v := x*g+y*h
    let U := x*c+(y+x)*d
    let V := x*g+(y+x)*h
    let w := b*V+f*U
    refine ⟨a*e-x^2*u*v, a*f+e*b+x^2*b*f+u*v-U*V,
      a*g+e*c-y*w, a*h+e*d+x*w, Prod.ext ?_ ?_⟩
    · change ev _ _ = ev _ _ * ev _ _
      rw [ev_mul]
      congr 1 <;> dsimp [u,v,w,U,V] <;> ring
    · change ev _ _ = ev _ _ * ev _ _
      rw [ev_mul]
      congr 1 <;> dsimp [u,v,w,U,V] <;> ring
  algebraMap_mem' a := by
    refine ⟨a,0,0,0,?_⟩
    change coords a 0 0 0 = (emb a, emb a)
    simp [coords,ev]

abbrev T := ↥R
abbrev V := A × A × A × A

noncomputable def pack (v : V) : T := ⟨coords v.1 v.2.1 v.2.2.1 v.2.2.2, ⟨_,_,_,_,rfl⟩⟩

lemma pack_add (u v : V) : pack (u+v) = pack u + pack v := by
  rcases u with ⟨a,b,c,d⟩
  rcases v with ⟨e,f,g,h⟩
  apply Subtype.ext
  apply Prod.ext
  · change ev _ _ = ev _ _ + ev _ _
    rw [← ev_add]
    congr 1 <;> (simp <;> ring)
  · change ev _ _ = ev _ _ + ev _ _
    rw [← ev_add]
    congr 1 <;> (simp <;> ring)

lemma pack_smul (k : A) (v : V) : pack (k • v) = algebraMap A T k * pack v := by
  rcases v with ⟨a,b,c,d⟩
  apply Subtype.ext
  apply Prod.ext
  · change ev _ _ = emb k * ev _ _
    rw [show emb k = ev k 0 by simp [ev], ev_mul]
    congr 1 <;> (simp <;> ring)
  · change ev _ _ = emb k * ev _ _
    rw [show emb k = ev k 0 by simp [ev], ev_mul]
    congr 1 <;> (simp <;> ring)

noncomputable def packing : V ≃ₗ[A] T :=
  LinearEquiv.ofBijective
    { toFun := pack
      map_add' := pack_add
      map_smul' := pack_smul }
    ⟨by
      rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ hh
      obtain ⟨rfl,rfl,rfl,rfl⟩ := coords_inj (congrArg Subtype.val hh)
      rfl,
    by rintro ⟨_,a,b,c,d,rfl⟩; exact ⟨(a,b,c,d),rfl⟩⟩

instance : Module.Finite A T := Module.Finite.of_surjective packing.toLinearMap packing.surjective
instance : IsNoetherianRing T := IsNoetherianRing.of_finite A T

noncomputable def X : T := algebraMap A T x
noncomputable def Y : T := algebraMap A T y
noncomputable def J : Ideal T := Ideal.span {X,Y}
noncomputable def baseJ : Ideal A := Ideal.span {x,y}

lemma baseJ_ker : baseJ = RingHom.ker cc := by
  ext a
  change (a ∈ Ideal.span {x,y}) ↔ cc a = 0
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨b,c,rfl⟩
    simp [cc_x,cc_y]
  · intro h
    obtain ⟨b,c,h⟩ := base_decomp h
    exact ⟨b,c,by simpa [mul_comm] using h.symm⟩

lemma cc_surj : Function.Surjective cc := by
  intro r
  exact ⟨PowerSeries.C (PowerSeries.C r), by simp [cc]⟩

lemma baseJ_max : baseJ = IsLocalRing.maximalIdeal A := by
  rw [baseJ_ker]
  exact IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective cc cc_surj)

noncomputable def fst : T →+* S := (RingHom.fst S S).comp R.val.toRingHom
noncomputable def snd : T →+* S := (RingHom.snd S S).comp R.val.toRingHom
noncomputable def residue : T →+* ℂ :=
  (PowerSeries.constantCoeff.comp PowerSeries.constantCoeff).comp fst
noncomputable def M : Ideal T := RingHom.ker residue

lemma residue_pack (a b c d : A) : residue (pack (a,b,c,d)) = (cc a : ℂ) := by
  change PowerSeries.constantCoeff (PowerSeries.constantCoeff (ev a (x*(x*c+y*d)))) = _
  have H (z : A) : PowerSeries.constantCoeff (PowerSeries.constantCoeff (emb z)) =
      (cc z : ℂ) := rfl
  simp only [ev, map_add, map_mul, H, cc_x, Complex.ofReal_zero, zero_mul, add_zero]

lemma pack_mem_J {a b c d : A} (ha : cc a = 0) (hb : cc b = 0)
    (hc : cc c = 0) (hd : cc d = 0) : pack (a,b,c,d) ∈ J := by
  obtain ⟨a₁,a₂,rfl⟩ := base_decomp ha
  obtain ⟨b₁,b₂,rfl⟩ := base_decomp hb
  obtain ⟨c₁,c₂,rfl⟩ := base_decomp hc
  obtain ⟨d₁,d₂,rfl⟩ := base_decomp hd
  change pack (x • (a₁,b₁,c₁,d₁) + y • (a₂,b₂,c₂,d₂)) ∈ J
  rw [pack_add, pack_smul, pack_smul]
  exact Ideal.mem_span_pair.mpr ⟨pack (a₁,b₁,c₁,d₁),pack (a₂,b₂,c₂,d₂),by simp [X,Y,mul_comm]⟩

lemma sq_mem_J {z : T} (hz : z ∈ M) : z^2 ∈ J := by
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := packing.surjective z
  change residue (pack (a,b,c,d)) = 0 at hz
  rw [residue_pack] at hz
  have ha : cc a = 0 := Complex.ofReal_eq_zero.mp hz
  let u := x*c+y*d
  let U := x*c+(y+x)*d
  let w := b*U+b*U
  have H : (pack (a,b,c,d))^2 = pack
      (a*a-x^2*u*u, a*b+a*b+x^2*b*b+u*u-U*U,
      a*c+a*c-y*w, a*d+a*d+x*w) := by
    rw [pow_two]
    apply Subtype.ext
    apply Prod.ext
    · change ev _ _ * ev _ _ = ev _ _
      rw [ev_mul]
      congr 1 <;> dsimp [u,U,w] <;> ring
    · change ev _ _ * ev _ _ = ev _ _
      rw [ev_mul]
      congr 1 <;> dsimp [u,U,w] <;> ring
  change (pack (a,b,c,d))^2 ∈ J
  rw [H]
  apply pack_mem_J <;> simp [u,U,w,ha,cc_x,cc_y]

lemma J_le_M : J ≤ M := by
  have hx : X = pack (x,0,0,0) := by
    apply Subtype.ext
    change (emb x, emb x) = _
    simp [pack, coords, ev]
  have hy : Y = pack (y,0,0,0) := by
    apply Subtype.ext
    change (emb y, emb y) = _
    simp [pack, coords, ev]
  apply Ideal.span_le.mpr
  rw [Set.insert_subset_iff, Set.singleton_subset_iff, hx, hy]
  change residue _ = 0 ∧ residue _ = 0
  simp [residue_pack,cc_x,cc_y]

lemma M_prime : M.IsPrime := RingHom.ker_isPrime residue

lemma max_eq (q : Ideal T) (hq : q.IsMaximal) : q = M := by
  letI := hq
  have hm := IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) q)
  have hJ : J ≤ q := by
    apply Ideal.span_le.mpr
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    change x ∈ Ideal.comap (algebraMap A T) q ∧ y ∈ Ideal.comap (algebraMap A T) q
    rw [hm, ← baseJ_max]
    exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩
  have hM : M ≤ q := by
    intro z hz
    exact hq.isPrime.mem_of_pow_mem 2 (hJ (sq_mem_J hz))
  have heq : q = M := by
    by_contra hn
    letI := M_prime
    have hh := Ideal.IsIntegral.comap_lt_comap (R := A)
      (lt_of_le_of_ne hM (Ne.symm hn))
    have hb : baseJ ≤ Ideal.comap (algebraMap A T) M := by
      apply Ideal.span_le.mpr
      rw [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨J_le_M (show X ∈ J from Ideal.subset_span (by simp)),
        J_le_M (show Y ∈ J from Ideal.subset_span (by simp))⟩
    rw [hm, ← baseJ_max] at hh
    exact (not_lt_of_ge hb) hh
  exact heq

instance : IsLocalRing T := by
  obtain ⟨q,hq,_⟩ := Ideal.exists_le_maximal M M_prime.ne_top
  exact IsLocalRing.of_unique_max_ideal ⟨M, max_eq q hq ▸ hq, fun p hp => max_eq p hp⟩

lemma max_M : IsLocalRing.maximalIdeal T = M := max_eq _ inferInstance

lemma dim_A_le : ringKrullDim A ≤ 2 := by
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← baseJ_max]
  have hp : baseJ ∈ baseJ.minimalPrimes := by
    rw [baseJ_ker]
    exact ⟨⟨RingHom.ker_isPrime cc, le_rfl⟩, fun _ h _ => h.2⟩
  have hh := Ideal.height_le_card_of_mem_minimalPrimes_span (Set.toFinite {x,y}) hp
  have hk : ({x,y} : Set A).ncard ≤ 2 := by
    exact (Set.ncard_insert_le x {y}).trans (by simp)
  have hk' : (↑({x,y} : Set A).ncard : ℕ∞) ≤ 2 := by exact_mod_cast hk
  exact WithBot.coe_le_coe.mpr (hh.trans hk')

lemma dim_T_le : ringKrullDim T ≤ 2 := by
  apply le_trans _ dim_A_le
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A T))
  intro p q hp
  exact Ideal.IsIntegral.comap_lt_comap hp

section RegularPair
open RingTheory.Sequence

variable {B : Type} [CommRing B]

lemma quot_regular {a b : B} :
    IsSMulRegular (QuotSMulTop a B) b ↔
      ∀ z, (∃ w, b*z = a*w) → ∃ w, z = a*w := by
  have E (z : B) : (Submodule.Quotient.mk z : QuotSMulTop a B) = 0 ↔
      ∃ w, z = a*w := by
    rw [Submodule.Quotient.mk_eq_zero]
    change z ∈ a • (⊤ : Submodule B B) ↔ _
    rw [← Submodule.ideal_span_singleton_smul]
    change z ∈ (Ideal.span {a} • (⊤ : Ideal B)) ↔ _
    rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]
    exact exists_congr fun w => by rw [mul_comm]
  constructor
  · intro h z hz
    apply (E z).mp
    apply h
    change b • (Submodule.Quotient.mk z : QuotSMulTop a B) = b • 0
    rw [smul_zero, ← Submodule.Quotient.mk_smul]
    exact (E _).mpr hz
  · intro h u v huv
    apply sub_eq_zero.mp
    change b • u = b • v at huv
    have hz : b • (u-v) = 0 := by rw [smul_sub, huv, sub_self]
    obtain ⟨z,hz'⟩ := Submodule.Quotient.mk_surjective _ (u-v)
    rw [← hz'] at hz ⊢
    rw [← Submodule.Quotient.mk_smul] at hz
    exact (E z).mpr (h z ((E _).mp hz))

lemma weak_pair {a b : B} (h : IsWeaklyRegular B [a,b]) :
    IsSMulRegular B a ∧ ∀ z, (∃ w, b*z = a*w) → ∃ w, z = a*w := by
  obtain ⟨ha,hb⟩ := (isWeaklyRegular_cons_iff B a [b]).mp h
  exact ⟨ha, quot_regular.mp ((isWeaklyRegular_cons_iff _ b []).mp hb).1⟩

lemma weak_pair_intro {a b : B} (ha : IsSMulRegular B a)
    (hb : ∀ z, (∃ w, b*z = a*w) → ∃ w, z = a*w) :
    IsWeaklyRegular B [a,b] := by
  apply (isWeaklyRegular_cons_iff B a [b]).mpr
  exact ⟨ha, (isWeaklyRegular_cons_iff _ b []).mpr ⟨quot_regular.mpr hb, by simp⟩⟩

lemma syzygy {a b p q : B} (ha : IsSMulRegular B a)
    (hb : ∀ z, (∃ w, b*z = a*w) → ∃ w, z = a*w)
    (n m : ℕ) (hpa : a^n ∈ Ideal.span {p,q}) (hpb : b^m ∈ Ideal.span {p,q})
    {u v : B} (h : p*u+q*v = 0) : ∃ w, u = q*w ∧ v = -(p*w) := by
  have H (k : ℕ) (z : B) (hz : ∃ w, b*z = a^k*w) : ∃ w, z = a^k*w := by
    induction k generalizing z with
    | zero => exact ⟨z,by simp⟩
    | succ k ih =>
      obtain ⟨w,hw⟩ := hz
      obtain ⟨t,rfl⟩ := hb z ⟨a^k*w,by rw [hw,pow_succ]; ring⟩
      have hh : b*t = a^k*w := ha (show a*(b*t) = a*(a^k*w) by
        linear_combination hw + w * (pow_succ a k))
      obtain ⟨f,rfl⟩ := ih t ⟨w,hh⟩
      exact ⟨f,by rw [pow_succ]; ring⟩
  have H' (k : ℕ) (z : B) (hz : ∃ w, b^k*z = a^n*w) : ∃ w, z = a^n*w := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      apply ih
      apply H n
      obtain ⟨w,hw⟩ := hz
      exact ⟨w,by rw [← hw,pow_succ]; ring⟩
  obtain ⟨c,d,hc⟩ := Ideal.mem_span_pair.mp hpa
  obtain ⟨e,f,he⟩ := Ideal.mem_span_pair.mp hpb
  let s := d*u-c*v
  let t := f*u-e*v
  have h₁ : a^n*u = q*s := by dsimp [s]; linear_combination -u*hc+c*h
  have h₂ : a^n*v = -(p*s) := by dsimp [s]; linear_combination -v*hc+d*h
  have h₃ : b^m*u = q*t := by dsimp [t]; linear_combination -u*he+e*h
  have h₄ : b^m*v = -(p*t) := by dsimp [t]; linear_combination -v*he+f*h
  have hz : b^m*s = a^n*t := by
    apply (ha.pow n)
    change a^n*(b^m*s) = a^n*(a^n*t)
    have hq : q*(b^m*s-a^n*t)=0 := by linear_combination a^n*h₃-b^m*h₁
    have hp : p*(b^m*s-a^n*t)=0 := by linear_combination b^m*h₂-a^n*h₄
    linear_combination c*hp+d*hq-(b^m*s-a^n*t)*hc
  obtain ⟨w,hw⟩ := H' m s ⟨t,hz⟩
  refine ⟨w, (ha.pow n) ?_, (ha.pow n) ?_⟩
  · change a^n*u = a^n*(q*w)
    linear_combination h₁ + q*hw
  · change a^n*v = a^n*(-(p*w))
    linear_combination h₂ - p*hw

end RegularPair

noncomputable def proj (j : Bool) : T →+* S := if j then snd else fst
noncomputable def P (j : Bool) : Ideal T := RingHom.ker (proj j)
lemma P_prime (j : Bool) : (P j).IsPrime := RingHom.ker_isPrime _

lemma minimal_branch {p : Ideal T} (hp : p ∈ minimalPrimes T) : ∃ j, p = P j := by
  haveI : p.IsPrime := hp.1.1
  have h : P false ≤ p ∨ P true ≤ p := by
    by_contra! hh
    obtain ⟨v,hv,hvp⟩ := Set.not_subset.mp hh.1
    obtain ⟨w,hw,hwp⟩ := Set.not_subset.mp hh.2
    have hz : v*w = 0 := by
      apply Subtype.ext
      apply Prod.ext
      · change fst v * fst w = 0
        change fst v = 0 at hv
        rw [hv,zero_mul]
      · change snd v * snd w = 0
        change snd w = 0 at hw
        rw [hw,mul_zero]
    exact (‹p.IsPrime›.mem_or_mem (show v*w ∈ p from hz ▸ p.zero_mem)).elim hvp hwp
  rcases h with h | h
  · exact ⟨false, le_antisymm (hp.2 ⟨P_prime _,bot_le⟩ h) h⟩
  · exact ⟨true, le_antisymm (hp.2 ⟨P_prime _,bot_le⟩ h) h⟩

lemma proj_alg (j : Bool) (a : A) : proj j (algebraMap A T a) = emb a := by
  cases j <;> rfl

lemma emb_ne {a : A} (h : a ≠ 0) : emb a ≠ 0 := by
  intro hh
  exact h (ev_inj (show ev a 0 = ev 0 0 by simp [ev,hh])).1

lemma dim_ge (I : Ideal T) (j : Bool) (hI : I ≤ P j) :
    (2 : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ I) := by
  let f := (proj j).rangeRestrict
  let B := (proj j).range
  let g : B →+* PowerSeries ℂ := PowerSeries.constantCoeff.comp B.subtype
  let C := g.range
  let k : C →+* ℂ := PowerSeries.constantCoeff.comp C.subtype
  let xx := f X
  let yy := g.rangeRestrict (f Y)
  have hx : xx ≠ 0 := by
    intro hz
    have H : proj j X = 0 := congrArg Subtype.val hz
    exact emb_ne x_ne (by simpa only [X,proj_alg] using H)
  have hy : yy ≠ 0 := by
    intro hz
    have H : PowerSeries.constantCoeff (proj j Y) = 0 := congrArg Subtype.val hz
    rw [Y,proj_alg] at H
    exact PowerSeries.X_ne_zero (R := ℂ) (by
      simpa [emb,y,PowerSeries.constantCoeff,PowerSeries.map,MvPowerSeries.constantCoeff_map,
        PowerSeries.C,PowerSeries.X] using H)
  have hx0 : g.rangeRestrict xx = 0 := by
    apply Subtype.ext
    change PowerSeries.constantCoeff (proj j X) = 0
    rw [X,proj_alg]
    have hx : PowerSeries.constantCoeff x = 0 := PowerSeries.constantCoeff_X
    change PowerSeries.map Complex.ofRealHom (PowerSeries.constantCoeff x) = 0
    rw [hx,map_zero]
  have hy0 : k.rangeRestrict yy = 0 := by
    apply Subtype.ext
    change PowerSeries.constantCoeff (PowerSeries.constantCoeff (proj j Y)) = 0
    rw [Y,proj_alg]
    exact congrArg Complex.ofReal (cc_y)
  have H := ringKrullDim_succ_le_of_surjective g.rangeRestrict g.rangeRestrict_surjective
    (mem_nonZeroDivisors_iff_ne_zero.mpr hx) hx0
  have K := ringKrullDim_succ_le_of_surjective k.rangeRestrict k.rangeRestrict_surjective
    (mem_nonZeroDivisors_iff_ne_zero.mpr hy) hy0
  have L : (1 : WithBot ℕ∞) ≤ ringKrullDim C :=
    (show (1 : WithBot ℕ∞) ≤ ringKrullDim k.range + 1 by
      simpa using add_le_add_left (ringKrullDim_nonneg_of_nontrivial (R := k.range)) 1).trans K
  have HH : (2 : WithBot ℕ∞) ≤ ringKrullDim B :=
    (show (1 : WithBot ℕ∞) + 1 ≤ ringKrullDim C + 1 by
      simpa [add_comm] using add_le_add_right L 1).trans H
  have Z : ∀ a ∈ I, f a = 0 := fun a ha => Subtype.ext (hI ha)
  exact HH.trans (ringKrullDim_le_of_surjective (Ideal.Quotient.lift I f Z)
    (Ideal.Quotient.lift_surjective_of_surjective I Z (proj j).rangeRestrict_surjective))

lemma regular_T : RingTheory.Sequence.IsRegular T [X,Y] := by
  apply (RingTheory.Sequence.isRegular_iff T [X,Y]).mpr
  refine ⟨weak_pair_intro ?_ ?_, ?_⟩
  · intro a b h
    obtain ⟨⟨a₁,a₂,a₃,a₄⟩,rfl⟩ := packing.surjective a
    obtain ⟨⟨b₁,b₂,b₃,b₄⟩,rfl⟩ := packing.surjective b
    change X * pack _ = X * pack _ at h
    rw [X, ← pack_smul, ← pack_smul] at h
    have H := packing.injective h
    change (x*a₁,x*a₂,x*a₃,x*a₄) = (x*b₁,x*b₂,x*b₃,x*b₄) at H
    simp only [Prod.mk.injEq, mul_right_inj' x_ne] at H
    obtain ⟨rfl,rfl,rfl,rfl⟩ := H
    rfl
  · intro z hz
    obtain ⟨w,hw⟩ := hz
    obtain ⟨v,rfl⟩ := packing.surjective z
    obtain ⟨u,rfl⟩ := packing.surjective w
    change Y * pack v = X * pack u at hw
    rw [Y,X, ← pack_smul, ← pack_smul] at hw
    have H := packing.injective hw
    have L (p q : A) (h : y*p=x*q) : ∃ r, p=x*r := by
      apply PowerSeries.X_dvd_iff.mpr
      have hh := congrArg PowerSeries.constantCoeff h
      simp [x,y] at hh
      exact hh
    rcases v with ⟨a,b,c,d⟩
    rcases u with ⟨e,f,g,h⟩
    change (y*a,y*b,y*c,y*d) = (x*e,x*f,x*g,x*h) at H
    simp only [Prod.mk.injEq] at H
    obtain ⟨a',rfl⟩ := L _ _ H.1
    obtain ⟨b',rfl⟩ := L _ _ H.2.1
    obtain ⟨c',rfl⟩ := L _ _ H.2.2.1
    obtain ⟨d',rfl⟩ := L _ _ H.2.2.2
    exact ⟨pack (a',b',c',d'), (pack_smul x (a',b',c',d'))⟩
  · have H : Ideal.ofList [X,Y] = J := by
      change Ideal.span {r | r ∈ [X,Y]} = Ideal.span {X,Y}
      congr 1
      ext z
      simp
    rw [H, Ideal.smul_eq_mul, Ideal.mul_top]
    exact fun h => M_prime.ne_top (top_unique (h ▸ J_le_M))

lemma sq_pair (I : Ideal T) [IsLocalRing (T ⧸ I)] {z : T ⧸ I}
    (hz : z ∈ IsLocalRing.maximalIdeal (T ⧸ I)) :
    z^2 ∈ Ideal.span {Ideal.Quotient.mk I X, Ideal.Quotient.mk I Y} := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hr : r ∈ M := by
    rw [← max_M]
    intro hu
    exact hz (hu.map (Ideal.Quotient.mk I))
  obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp (sq_mem_J hr)
  exact Ideal.mem_span_pair.mpr ⟨Ideal.Quotient.mk I a, Ideal.Quotient.mk I b,
    by simpa only [map_add,map_mul,map_pow] using congrArg (Ideal.Quotient.mk I) h⟩

lemma x_inj {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {p q : B}
    (hq : q ∈ IsLocalRing.maximalIdeal B)
    (H : ∀ u v, p*u+q*v = 0 → ∃ w, u=q*w ∧ v=-(p*w)) : IsSMulRegular B p := by
  let N : Submodule B B := LinearMap.ker (LinearMap.lsmul B B p)
  have he : N ≤ (⊥ : Submodule B B) ⊔ Ideal.span {q} • N := by
    intro u hu
    have hu' : p*u = 0 := hu
    obtain ⟨w,hw,hpw⟩ := H u 0 (by simpa using hu')
    have hw' : w ∈ N := by
      change p*w = 0
      simpa using hpw.symm
    have H' : q*w ∈ Ideal.span {q} • N :=
      Submodule.smul_mem_smul (Ideal.subset_span (by simp)) hw'
    simpa [hw] using H'
  have hj : Ideal.span {q} ≤ (⊥ : Ideal B).jacobson := by
    apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    simpa [IsLocalRing.jacobson_eq_maximalIdeal] using hq
  have hn : N ≤ (⊥ : Submodule B B) :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian N) hj he
  intro u v huv
  apply sub_eq_zero.mp
  apply hn
  change p * (u-v) = 0
  rw [mul_sub]
  exact sub_eq_zero.mpr huv

noncomputable def sep (j : Bool) : T :=
  if j then pack (x^2,-1,0,0) else pack (0,1,0,0)

lemma sep_mem (j : Bool) : sep j ∈ P j := by
  change proj j (sep j) = 0
  cases j
  · change ev 0 (x*(x*0+y*0)) = 0
    simp [ev]
  · change ev (x^2+x^2*(-1)) (x*(x*0+(y+x)*0)) = 0
    simp [ev]

lemma sep_mul (j : Bool) {z : T} (hz : z ∈ P j) : sep j*z = X^2*z := by
  cases j
  · have hh : fst z = 0 := hz
    apply Subtype.ext
    apply Prod.ext
    · change ev 0 (x*(x*0+y*0)) * fst z = (emb x)^2 * fst z
      simp [hh]
    · change ev (0+x^2*1) (x*(x*0+(y+x)*0)) * snd z = (emb x)^2 * snd z
      simp [ev]
  · have hh : snd z = 0 := hz
    apply Subtype.ext
    apply Prod.ext
    · change ev (x^2) (x*(x*0+y*0)) * fst z = (emb x)^2 * fst z
      simp [ev]
    · change ev (x^2+x^2*(-1)) (x*(x*0+(y+x)*0)) * snd z = (emb x)^2 * snd z
      simp [hh]

lemma eq_branch (I : Ideal T) (j : Bool) (hI : I.radical = P j)
    (hX : IsSMulRegular (T ⧸ I) (Ideal.Quotient.mk I X)) : I = P j := by
  apply le_antisymm (hI ▸ Ideal.le_radical)
  intro z hz
  have hm : sep j ∈ I.radical := hI.symm ▸ sep_mem j
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hm
  let f := Ideal.Quotient.mk I
  have he (k : ℕ) : (sep j)^k*z = (X^2)^k*z := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        sep j ^ (k+1)*z = sep j ^ k*(sep j*z) := by rw [pow_succ,mul_assoc]
        _ = X^2*(sep j ^ k*z) := by rw [sep_mul j hz]; ring
        _ = (X^2)^(k+1)*z := by rw [ih,pow_succ]; ring
  have hh : (X^2)^n*z ∈ I := he n ▸ (show (sep j)^n*z ∈ I by simpa [mul_comm] using I.mul_mem_left z hn)
  have hzero := (Ideal.Quotient.eq_zero_iff_mem).mpr hh
  change f ((X^2)^n*z) = 0 at hzero
  rw [map_mul,map_pow,map_pow] at hzero
  have hinj := (hX.pow 2).pow n
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj (show (f X ^ 2)^n * f z = (f X ^ 2)^n * 0 by
    rw [hzero,mul_zero]))

noncomputable def u : T := pack (0,0,1,0)
noncomputable def v (j : Bool) : T :=
  if j then pack (0,0,-1,1) else pack (0,0,0,1)

lemma proj_u (j : Bool) : proj j u = ev 0 (x*x) := by
  cases j <;> change ev _ _ = _ <;> simp
lemma proj_v (j : Bool) : proj j (v j) = ev 0 (x*y) := by
  cases j <;> change ev _ _ = _ <;> congr 1 <;> ring

lemma branch_bad (j : Bool)
    (H : ∀ a b : T ⧸ P j, Ideal.Quotient.mk (P j) X*a+Ideal.Quotient.mk (P j) Y*b = 0 →
      ∃ w, a=Ideal.Quotient.mk (P j) Y*w ∧ b=-(Ideal.Quotient.mk (P j) X*w)) : False := by
  let f := Ideal.Quotient.mk (P j)
  let g := Ideal.Quotient.lift (P j) (proj j) (fun _ h => h)
  have hz : X*v j+Y*(-u) ∈ P j := by
    change proj j (X*v j+Y*(-u)) = 0
    rw [map_add,map_mul,map_mul,map_neg,proj_u,proj_v,X,Y,proj_alg,proj_alg]
    simp only [ev,map_zero,zero_add,map_mul]
    ring
  obtain ⟨w,_,hw⟩ := H (f (v j)) (-(f u)) (by
    simpa only [map_add,map_mul,map_neg] using (Ideal.Quotient.eq_zero_iff_mem.mpr hz))
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective w
  have hh : proj j u = emb x * proj j z := by
    have h := congrArg g (neg_injective hw)
    change proj j u = g (f X * f z) at h
    rw [map_mul] at h
    change proj j u = proj j X * proj j z at h
    simpa only [X,proj_alg] using h
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := packing.surjective z
  rw [proj_u] at hh
  have no (a e : A) (he : cc e = 0) : ev 0 (x*x) ≠ emb x * ev a (x*e) := by
    intro H
    rw [show emb x = ev x 0 by simp [ev],ev_mul] at H
    have K := (ev_inj H).2
    have L : (1 : A) = e := by
      apply mul_left_cancel₀ (mul_ne_zero x_ne x_ne)
      linear_combination K
    have := congrArg cc L
    simp [he] at this
  cases j
  · exact no a (x*c+y*d) (by simp [cc_x,cc_y]) hh
  · exact no (a+x^2*b) (x*c+(y+x)*d) (by simp [cc_x,cc_y]) hh

lemma example_cm : IsCohenMacaulayLocalRing T := by
  refine ⟨inferInstance,inferInstance,[X,Y],regular_T,?_⟩
  have H := (dim_ge (⊥ : Ideal T) false bot_le).trans (ringKrullDim_quotient_le (⊥ : Ideal T))
  exact le_antisymm H dim_T_le

end CMExample

open CMExample RingTheory.Sequence

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_312203.main) := by
  intro h
  obtain ⟨I,hI,hQ⟩ := h T example_cm
  obtain ⟨j,hj⟩ := minimal_branch hI
  obtain ⟨hl,hn,l,hr,hd⟩ := hQ
  letI := hl
  letI := hn
  have hi : I ≤ P j := hj ▸ Ideal.le_radical
  have hdim : ringKrullDim (T ⧸ I) = 2 := le_antisymm
    ((ringKrullDim_quotient_le I).trans dim_T_le) (dim_ge I j hi)
  have hlen : l.length = 2 := by
    rw [hdim] at hd
    exact ENat.natCast_inj.mp (WithBot.coe_injective hd)
  obtain ⟨a,b,rfl⟩ : ∃ a b, l = [a,b] := by
    cases l with
    | nil => simp at hlen
    | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b t =>
        have : t.length = 0 := by change t.length + 1 + 1 = 2 at hlen; omega
        exact ⟨a,b,by simp [List.length_eq_zero_iff.mp this]⟩
  let f := Ideal.Quotient.mk I
  have hproper : Ideal.ofList [a,b] ≠ ⊤ := by
    intro H
    have hh := ((RingTheory.Sequence.isRegular_iff _ _).mp hr).2
    rw [H, Ideal.smul_eq_mul, Ideal.mul_top] at hh
    exact hh rfl
  have hmax := IsLocalRing.le_maximalIdeal hproper
  have ha : a ∈ IsLocalRing.maximalIdeal (T ⧸ I) := hmax (Ideal.subset_span (by simp))
  have hb : b ∈ IsLocalRing.maximalIdeal (T ⧸ I) := hmax (Ideal.subset_span (by simp))
  obtain ⟨ha',hb'⟩ := weak_pair hr.toIsWeaklyRegular
  have H (u v : T ⧸ I) (h : f X*u+f Y*v=0) :
      ∃ w, u=f Y*w ∧ v=-(f X*w) :=
    syzygy ha' hb' 2 2 (sq_pair I ha) (sq_pair I hb) h
  have hy : f Y ∈ IsLocalRing.maximalIdeal (T ⧸ I) := by
    have hIM : I ≤ M := by
      rw [← max_M]
      exact IsLocalRing.le_maximalIdeal (ne_top_of_le_ne_top (P_prime j).ne_top hi)
    let g := Ideal.Quotient.lift I residue (fun z hz => hIM hz)
    intro hu
    have hu' := hu.map g
    change IsUnit (residue Y) at hu'
    have hz : residue Y = 0 := J_le_M (show Y ∈ J from Ideal.subset_span (by simp))
    exact not_isUnit_zero (hz ▸ hu')
  have he := eq_branch I j hj (x_inj hy H)
  subst I
  exact branch_bad j H
