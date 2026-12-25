import OMAStatements.S_mo_264926
import Mathlib

open OMA.S_mo_264926 Polynomial Filter
open scoped TensorProduct Classical
namespace OMA_Helpers
noncomputable section

lemma frame : FrameTest := by
  have H : ∀ (R : Type) [CommRing R] (T : V R →ₗ[R] V R), FixesFrame T →
      ∃ u : R, ∀ v : V R, T v = u • v := by
    rintro R _ T ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, u, hu⟩
    have e (x y z w : R) : T (x,y,z,w) = (x*a,y*b,z*c,w*d) := by
      have ht : (x,y,z,w) = x • direction (0:R) + y • north R +
          z • point (0:R) 0 + w • outside R := by simp [direction, point, north, outside]
      rw [ht, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, ha, hb, hc, hd]
      simp [direction, point, north, outside]
    simp [fifth, e] at hu
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hu
    refine ⟨d, ?_⟩
    rintro ⟨x,y,z,w⟩
    simp [e, mul_comm]
  refine ⟨H, ?_⟩
  intro F _ T hinj h a b c he
  obtain ⟨u, hu⟩ := H F T h
  have hn : u ≠ 0 := by
    intro hz
    have := hinj (show T (fifth F) = T 0 by simp [hu, hz])
    simp [fifth] at this
  simp [hu, point] at he
  exact mul_left_cancel₀ hn (by rw [he.1, he.2])

lemma degs : MarkingDegrees := by
  intro n m c b
  have h : ∀ᶠ u : ℤ in atTop, ∀ i, -u < c i ∧ c i < u := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [eventually_gt_atTop (c i), eventually_gt_atTop (-c i)] with u h₁ h₂
    omega
  filter_upwards [h, eventually_gt_atTop 2] with u hu up
  have h' : ∀ᶠ d : ℤ in atTop, ∀ j : Fin m,
      -d < b u j ∧ b u j < d ∧ 2*((j.val:ℤ)+1)+1 < d := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [eventually_gt_atTop (b u j), eventually_gt_atTop (-b u j),
      eventually_gt_atTop (2*((j.val:ℤ)+1)+1)] with d h₁ h₂ h₃
    omega
  filter_upwards [h', eventually_gt_atTop 0,
    show ∀ᶠ d : ℤ in atTop, ∀ i, pointDeg u c i < d from
      eventually_all.mpr fun i => eventually_gt_atTop _] with d hd dp hi
  refine ⟨by omega, dp, ?_, ?_, fun i => ⟨?_, hi i⟩, ?_⟩
  · intro i j ij
    have hsq : ((i.val:ℤ)+1)^2 + 1 ≤ ((j.val:ℤ)+1)^2 := by
      nlinarith [show (i.val:ℤ)+1 ≤ j.val by omega]
    unfold pointDeg
    nlinarith [(hu i).2, (hu j).1, mul_le_mul_of_nonneg_left hsq (sq_nonneg u)]
  · intro i j ij
    unfold lineDeg
    nlinarith [(hd i).2.1, (hd j).1, mul_le_mul_of_nonneg_left
      (show (i.val:ℤ)+1 ≤ j.val by omega) dp.le]
  · unfold pointDeg
    nlinarith [(hu i).1, mul_le_mul_of_nonneg_left
      (show (1:ℤ) ≤ ((i.val:ℤ)+1)^2 by nlinarith [Int.natCast_nonneg i.val]) (sq_nonneg u)]
  · intro j
    unfold lineDeg
    constructor
    · nlinarith [(hd j).1]
    · nlinarith [(hd j).2.1, mul_lt_mul_of_pos_left (hd j).2.2 dp]

lemma intmap {R B : Type} [CommRing R] [CommRing B] (i : R →+* B) (x : R) (q : ℤ[X]) :
    aeval (i x) q = i (aeval x q) := aeval_algHom_apply i.toIntAlgHom x q

variable {E : Type} [Field E] {a : E} {S : Finset E}

lemma inc {R : Type} [CommRing R] (x y u v m : R) :
    incident x y u v m ↔ y + (u-x)*m = v := by
  unfold incident
  constructor <;> intro h <;> linear_combination h

def valid (p : ℤ[X]) : Prop :=
  ∃ T : Finset ℤ[X], p ∈ T ∧
    ∀ (R : Type) [CommRing R] (F : ℤ[X] → R), F 0 = 0 → F 1 = 1 →
    (∀ x ∈ T, ∀ y ∈ T, x+y ∈ T → F (x+y) = F x + F y) →
    (∀ x ∈ T, ∀ y ∈ T, x*y ∈ T → F (x*y) = F x * F y) →
    ∀ q ∈ T, F q = aeval (F X) q

lemma build (p : ℤ[X]) : valid p := by
  have one : valid 1 := ⟨{1}, by simp, by simp; grind⟩
  have xx : valid X := ⟨{X}, by simp, by simp⟩
  have op (x y : ℤ[X]) (hx : valid x) (hy : valid y) (z : ℤ[X])
      (hz : z = x + y ∨ z = x * y ∨ x = z + y) : valid z := by
    obtain ⟨s, hs, es⟩ := hx
    obtain ⟨t, ht, et⟩ := hy
    let T := insert z (s ∪ t)
    have h₁ : s ⊆ T := by intro i hi; simp [T, hi]
    have h₂ : t ⊆ T := by intro i hi; simp [T, hi]
    have h₃ : z ∈ T := Finset.mem_insert_self ..
    refine ⟨T, h₃, ?_⟩
    intro R _ F f0 f1 fa fm q hq
    have e₁ := es R F f0 f1 (fun i hi j hj h => fa i (h₁ hi) j (h₁ hj) (h₁ h))
      (fun i hi j hj h => fm i (h₁ hi) j (h₁ hj) (h₁ h))
    have e₂ := et R F f0 f1 (fun i hi j hj h => fa i (h₂ hi) j (h₂ hj) (h₂ h))
      (fun i hi j hj h => fm i (h₂ hi) j (h₂ hj) (h₂ h))
    simp only [T, Finset.mem_insert, Finset.mem_union] at hq
    rcases hq with rfl | h | h
    · rcases hz with rfl | rfl | rfl
      · rw [fa _ (h₁ hs) _ (h₂ ht) h₃, e₁ _ hs, e₂ _ ht, map_add]
      · rw [fm _ (h₁ hs) _ (h₂ ht) h₃, e₁ _ hs, e₂ _ ht, map_mul]
      · have he := e₁ _ hs
        rw [fa _ h₃ _ (h₂ ht) (h₁ hs), e₂ _ ht, map_add] at he
        exact add_right_cancel he
    · exact e₁ _ h
    · exact e₂ _ h
  have add (x y) (hx : valid x) (hy : valid y) := op x y hx hy _ (.inl rfl)
  induction p using Polynomial.induction_on with
  | C a =>
    have nat (n : ℕ) : valid (n : ℤ[X]) := by
      induction n with
      | zero => simpa using (show valid 0 from ⟨{0}, by simp, by simp; grind⟩)
      | succ n ih => simpa using add _ _ ih one
    cases a with
    | ofNat n => simpa using nat n
    | negSucc n =>
      apply op 0 (↑(n+1 : ℕ)) (by simpa using nat 0) (nat _)
      right; right
      simp
  | add x y hx hy => exact add _ _ hx hy
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    exact op _ _ ih xx _ (.inr (.inl rfl))

lemma coords {R : Type} [CommRing R] {f g d : E → R} (h : Grid S f g d)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) (y : E) (hy : y ∈ S) :
    g y = f y ∧ d y = f y := by
  have H := h.2.2.2.2
  have e (x) (hx : x ∈ S) := (inc ..).mp (H 0 h0 0 h0 1 h1 x hx x hx (by simp [inc]))
  simp [h.1, h.2.1, h.2.2.1] at e
  have w := (inc ..).mp (H 0 h0 0 h0 y hy y hy 1 h1 (by simp [inc]))
  simp [h.1, h.2.2.1, e 1 h1, h.2.2.2.1] at w
  exact ⟨w.symm, (e y hy).trans w.symm⟩

lemma rigid {p : ℤ[X]} (hp : aeval a p = 0) (hd : aeval a (derivative p) ≠ 0) :
    ∃ S, RigidGrid a p S := by
  obtain ⟨T, ht, H⟩ := build p
  let U := insert 0 (insert 1 (insert X T))
  let S := U.image (aeval a)
  have mem (q) (hq : q ∈ U) : aeval a q ∈ S := Finset.mem_image_of_mem _ hq
  have h0 : 0 ∈ S := by simpa using mem 0 (by simp [U])
  have h1 : 1 ∈ S := by simpa using mem 1 (by simp [U])
  have ha : a ∈ S := by simpa using mem X (by simp [U])
  have ev {R : Type} [CommRing R] {f g d : E → R} (h : Grid S f g d) :
      ∀ q ∈ U, f (aeval a q) = aeval (f a) q := by
    have B (q) (hq : q ∈ T) := mem q (by simp [U, hq])
    have e (y) (hy : y ∈ S) (u) (hu : u ∈ S) (m) (hm : m ∈ S) (hv : y+u*m ∈ S) :
        f (y+u*m) = f y + f u * f m := by
      have t := (inc ..).mp (h.2.2.2.2 0 h0 y hy u hu _ hv m hm (by simp [inc]))
      simp only [h.1, sub_zero, (coords h h0 h1 _ hy).1, (coords h h0 h1 _ hv).1,
        (coords h h0 h1 _ hm).2] at t
      exact t.symm
    intro q hq
    simp only [U, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | rfl | hq
    · simp [h.1]
    · simp [h.2.1]
    · simp
    have HH := H R (fun x => f (aeval a x)) (by simp [h.1]) (by simp [h.2.1])
    rw [show f a = f (aeval a (X : ℤ[X])) by simp]
    apply HH _ _ q hq
    · intro x hx y hy hz
      simpa [h.2.1] using e _ (B x hx) _ (B y hy) _ h1 (by simpa using B _ hz)
    · intro x hx y hy hz
      simpa [h.1] using e _ h0 _ (B x hx) _ (B y hy) (by simpa using B _ hz)
  have root {R : Type} [CommRing R] {f g d : E → R} (h : Grid S f g d) : aeval (f a) p = 0 := by
    rw [← ev h p (by simp [U, ht]), hp, h.1]
  refine ⟨S, h0, h1, ha, ⟨rfl,rfl,rfl,rfl, fun _ _ _ _ _ _ _ _ _ _ h => h⟩, ?_,
    fun _ _ _ _ _ h => root h, ?_⟩
  · intro y hy
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨q, rfl, fun _ _ _ _ _ h => ⟨ev h q hq, coords h h0 h1 _ hy⟩⟩
  · intro R _ i f g d h hs x hx
    have t := aeval_add_of_sq_eq_zero p (i a) _ hs
    rw [add_sub_cancel, root h, intmap, hp, map_zero, zero_add, intmap] at t
    have eq := sub_eq_zero.mp (((isUnit_iff_ne_zero.mpr hd).map i).mul_right_eq_zero.mp t.symm)
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hg,hd'⟩ := coords h h0 h1 _ hx
    rw [hg, hd', ev h _ hq, eq, intmap]
    simp

lemma marked {p : ℤ[X]} (h : RigidGrid a p S) : MarkedRigid S a := by
  constructor
  · refine ⟨rfl, rfl, ⟨-1, 1, ?_⟩, fun m _ => ⟨rfl, 1, m, ?_⟩,
      fun x _ y _ => ⟨rfl, ⟨1, y, ?_⟩, 1, x, ?_⟩, ?_⟩
    all_goals try simp [point, outside, direction, north, fifth]
    intro x _ y _ u _ v _ m _ hv
    refine ⟨1, u-x, ?_⟩
    simp [← (inc ..).mp hv]
  intro R _ i P D H hs
  obtain ⟨hP,hD,⟨w,z,hw⟩,hd,hp,hj⟩ := H
  let f x := (P x 0).1
  let g y := (P 0 y).2.1
  let d m := (D m).2.1
  have E₁ (m) (hm : m ∈ S) : D m = direction (d m) := by
    obtain ⟨e, u, v, t⟩ := hd m hm
    simp [d, t, direction, north] at e ⊢
    exact e
  have E₂ (x) (hx : x ∈ S) (y) (hy : y ∈ S) : P x y = point (f x) (g y) := by
    obtain ⟨e, ⟨u,v,t⟩, ⟨s,r,q⟩⟩ := hp x hx y hy
    obtain ⟨e₀, -, l,k,eq⟩ := hp x hx 0 h.1
    rw [hP] at eq
    have e₁ := (hp 0 h.1 y hy).1
    simp [north, e₀, t] at e
    have es := (hp x hx y hy).1
    simp [direction, q, e₁] at es
    subst u s
    have tt := t.symm.trans q
    simp [north,direction,Prod.ext_iff] at tt
    simp [Prod.ext_iff,t,point,north,f,g,e₀,tt.2.1, show (P x 0).2.2.2 = 0 by simp [eq,point,direction]]
  have one := E₂ 1 h.2.1 1 h.2.1
  rw [hw] at one
  simp [outside, fifth, point] at one
  have grid : Grid S f g d := by
    refine ⟨by simp [f,hP,point], ?_, by simp [g,hP,point], ?_, ?_⟩
    · grind
    · grind
    intro x hx y hy u hu v hv m hm he
    obtain ⟨b,c,hc⟩ := hj x hx y hy u hu v hv m hm he
    rw [E₂ _ hu _ hv, E₂ _ hx _ hy, E₁ _ hm] at hc
    simp [point,direction] at hc
    obtain ⟨e₁,e₂,rfl⟩ := hc
    rw [inc,e₁,e₂]
    ring
  have G := h.2.2.2.2.2.2 R i f g d grid hs
  constructor
  · intro x hx y hy
    rw [E₂ _ hx _ hy, (G x hx).1, (G y hy).2.1]
  · intro m hm
    rw [E₁ _ hm, (G m hm).2.2]

lemma constantRoot (k : Type) [Field k] [IsAlgClosed k] {B : Type} [CommRing B]
    [IsDomain B] [Algebra k B] {x : B} {p : ℤ[X]} (hp : aeval x p = 0)
    (hd : aeval x (derivative p) ≠ 0) : ∃ y : k, algebraMap k B y = x := by
  let q := p.map (algebraMap ℤ k)
  have hn : q ≠ 0 := by
    intro he
    apply hd
    rw [← aeval_map_algebraMap k, ← derivative_map, show p.map _ = 0 from he]
    simp
  have hm : x ∈ (q.map (algebraMap k B)).roots := by
    apply (mem_roots (map_ne_zero hn)).mpr
    rw [IsRoot, eval_map_algebraMap]
    exact (aeval_map_algebraMap k x p).trans hp
  rw [(IsAlgClosed.splits q).roots_map] at hm
  obtain ⟨y, -, hy⟩ := Multiset.mem_map.mp hm
  exact ⟨y, hy⟩

lemma scalarRoot (k : Type) [Field k] [IsAlgClosed k] {B : Type} [CommRing B]
    [Nontrivial B] [Algebra k B] [IrreducibleSpace (PrimeSpectrum B)]
    {x : B} {p : ℤ[X]} (hp : aeval x p = 0)
    (hd : IsUnit (aeval x (derivative p))) : ∃ y : k, algebraMap k B y = x := by
  let I := (⊥ : Ideal B).radical
  have : I.IsPrime := (PrimeSpectrum.isIrreducible_zeroLocus_iff ⊥).mp
    (by rw [PrimeSpectrum.zeroLocus_bot]; exact IrreducibleSpace.isIrreducible_univ _)
  let f := Ideal.Quotient.mk I
  obtain ⟨y,hy⟩ := constantRoot k (x := f x) (p := p) (by rw [intmap,hp,map_zero])
    (by rw [intmap]; exact (hd.map f).ne_zero)
  have he : f (algebraMap k B y) = f x := hy
  let t := x - algebraMap k B y
  have ht : t ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by change f t = 0; simp [t, he])
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ht
  change t^n = 0 at hn
  have ey : (p.map (algebraMap ℤ k)).IsRoot y := by
    rw [IsRoot, eval_map_algebraMap]
    apply (algebraMap k (B ⧸ I)).injective
    rw [← intmap, hy, intmap,hp,map_zero,map_zero]
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr ey
  rw [← aeval_map_algebraMap k, hq, map_mul, map_sub, aeval_X, aeval_C] at hp
  change t * aeval x q = 0 at hp
  rw [← aeval_map_algebraMap k, ← derivative_map, hq, derivative_mul] at hd
  simp only [map_add, map_mul, map_sub, derivative_X, derivative_C, sub_zero,
    one_mul, aeval_X, aeval_C] at hd
  change IsUnit (aeval x q + t * aeval x (derivative q)) at hd
  have kill (m : ℕ) (hm : t^(m+1) = 0) : t = 0 := by
    induction m with
    | zero => simpa using hm
    | succ m ih =>
      apply ih
      apply hd.mul_left_eq_zero.mp
      rw [mul_add, ← mul_assoc, ← pow_succ, hm, zero_mul, add_zero, pow_succ, mul_assoc, hp, mul_zero]
  exact ⟨y, (sub_eq_zero.mp (kill n (by rw [pow_succ,hn,zero_mul]))).symm⟩

lemma chart {K L : Type} [Field K] [Field L] [Algebra K L] (Ω : Type) [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω] {a : L} {p : ℤ[X]} (ha : a ∉ Set.range (algebraMap K L))
    (hp : aeval a p = 0) (hd : aeval a (derivative p) ≠ 0)
    {A : Type} [CommRing A] [IsDomain A] [Algebra K A] [Algebra L A] [IsScalarTower K L A] :
    ChartSplits K Ω A := by
  let B := Ω ⊗[K] A
  have hn : ¬ IrreducibleSpace (PrimeSpectrum B) := by
    intro hi
    let i : L →+* B := (Algebra.TensorProduct.includeRight (R := K) (A := Ω)).toRingHom.comp
      (algebraMap L A)
    obtain ⟨y,hy⟩ := scalarRoot Ω (x := i a) (p := p) (by rw [intmap, hp, map_zero])
      (by rw [intmap]; exact (isUnit_iff_ne_zero.mpr hd).map i)
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:Ω) ≠ 0)
    change y ⊗ₜ[K] (1:A) = (1:Ω) ⊗ₜ[K] algebraMap L A a at hy
    have e := congrArg (fun z => TensorProduct.lid K A (TensorProduct.map f
      (LinearMap.id (R := K) (M := A)) z)) hy
    simp [hf, Algebra.smul_def] at e
    apply ha
    refine ⟨f y, (algebraMap L A).injective ?_⟩
    rw [← IsScalarTower.algebraMap_apply K L A]
    exact e
  refine ⟨inferInstance, hn, ?_⟩
  intro X Y _ _ π u v hu hv he
  have h := (IrreducibleSpace.isIrreducible_univ _).image u hu.continuous.continuousOn
  rw [Set.image_univ] at h
  obtain ⟨C,hC,hs⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ h
  refine ⟨C,hC,fun hi => hn ?_⟩
  have hh (x) : v x ∈ π ⁻¹' C := Set.preimage_mono hs (by rw [he]; exact Set.mem_range_self x)
  refine { isPreirreducible_univ := ?_, toNonempty := inferInstance }
  rintro U V hU hV ⟨x,-,hx⟩ ⟨y,-,hy⟩
  obtain ⟨_, -, ⟨z,hz,rfl⟩, t,ht,et⟩ := hi.2 _ _ (hv.isOpenMap _ hU) (hv.isOpenMap _ hV)
    ⟨v x, hh x, x,hx,rfl⟩ ⟨v y, hh y, y,hy,rfl⟩
  exact ⟨z, trivial, hz, hv.injective et ▸ ht⟩

lemma orbit {K L : Type} [Field K] [Field L] [Algebra K L] (Ω : Type) [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω] {a : L} {p : ℤ[X]} (ha : a ∉ Set.range (algebraMap K L))
    (hi : IsIntegral K a) (hp : aeval a p = 0) (hd : aeval a (derivative p) ≠ 0) :
    OrbitCharts K L Ω a p := by
  obtain ⟨S,hS⟩ := rigid hp hd
  have H (σ : Type) (f : MvPolynomial σ L) (hf : f ≠ 0) :
      ChartSplits K Ω (Localization.Away f) := by
    have := IsLocalization.Away.isDomain (Localization.Away f) hf
    exact chart Ω ha hp hd
  refine ⟨ha, hi, hp, hd, ⟨S,hS,marked hS⟩, fun b => H _ _ ?_, fun _ _ _ _ => H _⟩
  exact Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero _

lemma specialize (k : Type) [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] {x : A} (hx : x ≠ 0) :
    ∃ f : A →ₐ[k] k, f x ≠ 0 := by
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType k A)
  obtain ⟨p,rfl⟩ := hf x
  let I := RingHom.ker f.toRingHom
  have : I.IsPrime := RingHom.ker_isPrime _
  have hn : p ∉ MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus k I) := by
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
    exact hx
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hn
  push Not at hn
  obtain ⟨z,hz,hp⟩ := hn
  have hh : I ≤ RingHom.ker (MvPolynomial.aeval (R := k) z).toRingHom :=
    fun q hq => hz q hq
  exact ⟨f.liftOfSurjective hf _ hh, by rw [AlgHom.liftOfSurjective_apply]; exact hp⟩

open Algebra.TensorProduct in
lemma tensorDomain (k K A : Type) [Field k] [Field K] [IsAlgClosed k] [Algebra k K]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] :
    IsDomain (K ⊗[k] A) := by
  let b := Module.Free.chooseBasis k K
  let e := TensorProduct.comm k K A
  let c := b.baseChange A
  let ev (f : A →ₐ[k] k) : K ⊗[k] A →ₐ[k] K :=
    Algebra.TensorProduct.lift (AlgHom.id k K) ((Algebra.ofId k K).comp f) (fun _ _ => Commute.all ..)
  have he (f : A →ₐ[k] k) (z : K ⊗[k] A) (i) :
      f (c.repr (e z) i) = b.repr (ev f z) i := by
    induction z with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | tmul x y =>
      simp [c, e, ev, Module.Basis.baseChange_repr_tmul, mul_comm]
      rw [mul_comm x, ← Algebra.smul_def, map_smul]
      rfl
  have det (z : K ⊗[k] A) (hz : z ≠ 0) : ∃ i, c.repr (e z) i ≠ 0 := by
    by_contra! h
    apply hz
    apply e.injective
    apply c.repr.injective
    ext i
    simp [h]
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨?_, inferInstance⟩
  constructor
  intro x y h
  by_contra! hn
  obtain ⟨i,hi⟩ := det x hn.1
  obtain ⟨j,hj⟩ := det y hn.2
  obtain ⟨f,hf⟩ := specialize k (mul_ne_zero hi hj)
  rw [map_mul, he, he] at hf
  have hxy := congrArg (ev f) h
  rw [map_mul,map_zero,mul_eq_zero] at hxy
  rcases hxy with hx | hy
  · simp [hx] at hf
  · simp [hy] at hf

open Algebra.TensorProduct in
lemma remain (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K] :
    AllRemain k K := by
  intro Ω _ _ _ _ A _ _ _ P hP
  have : P.IsPrime := hP.1.1
  let i : A →ₐ[k] K ⊗[k] A := includeRight
  let Q := P.comap i
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  let e := tensorQuotientEquiv (R := k) K A K Q
  have := tensorDomain k K (A ⧸ Q)
  have he : (Q.map i).IsPrime := by
    apply (Ideal.Quotient.isDomain_iff_prime _).mp
    exact e.symm.injective.isDomain e.symm
  have eq : P = Q.map i := by
    have le : Q.map i ≤ P := Ideal.map_le_iff_le_comap.mpr le_rfl
    exact le_antisymm (hP.2 ⟨he,bot_le⟩ le) le
  rw [eq]
  let g := (Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω) e.symm).trans
    (cancelBaseChange k K Ω Ω (A ⧸ Q))
  have := tensorDomain k Ω (A ⧸ Q)
  exact g.injective.isDomain g

lemma missingAux (K : Type) [Field K] (h : ¬ ClosedConstants K)
    (F : Type) [Field F] [PerfectField F] [Algebra F (AlgebraicClosure K)]
    (lift : ∀ q : F[X], ∃ (p : ℤ[X]) (c : ℤ), (c : F) ≠ 0 ∧
      p.map (algebraMap ℤ F) = c • q) : Missing K := by
  let i := algebraMap K (AlgebraicClosure K)
  let j : AlgebraicClosure F →ₐ[F] AlgebraicClosure K := IsAlgClosed.lift
  have hn : ∃ a, j a ∉ Set.range i := by
    by_contra! he
    let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun i.injective)
    exact h ⟨AlgebraicClosure F, inferInstance, inferInstance,
      ⟨e.symm.toRingHom.comp (j.toRingHom.codRestrict i.range he)⟩⟩
  obtain ⟨a,ha⟩ := hn
  let q := minpoly F a
  have hs : q.Separable := PerfectField.separable_of_irreducible
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral a))
  have hz : aeval (j a) q = 0 := by rw [aeval_algHom_apply]; simp [q]
  obtain ⟨p,c,hc,hp⟩ := lift q
  refine ⟨j a,p,ha,?_,?_⟩
  · rw [← aeval_map_algebraMap F, hp, map_zsmul, hz, smul_zero]
  · have hc' : (c : AlgebraicClosure K) ≠ 0 := by
      simpa using (map_ne_zero_iff (algebraMap F (AlgebraicClosure K))
        (algebraMap F (AlgebraicClosure K)).injective).mpr hc
    rw [← aeval_map_algebraMap F, ← derivative_map, hp, derivative_smul, map_zsmul, zsmul_eq_mul]
    exact mul_ne_zero hc' (hs.aeval_derivative_ne_zero hz)

lemma missing (K : Type) [Field K] (h : ¬ ClosedConstants K) : Missing K := by
  rcases CharP.exists' (AlgebraicClosure K) with h0 | ⟨l,hl,hc⟩
  · apply missingAux K h ℚ
    intro q
    obtain ⟨c,hcz,hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
    exact ⟨_,c,by exact_mod_cast nonZeroDivisors.ne_zero hcz,hc⟩
  · let := ZMod.algebra (AlgebraicClosure K) l
    apply missingAux K h (ZMod l)
    intro q
    obtain ⟨p,hp⟩ := Polynomial.map_surjective (algebraMap ℤ (ZMod l))
      (by simpa using (ZMod.intCast_surjective (n := l))) q
    exact ⟨p,1,by simp, by simpa using hp⟩

lemma criterion (K : Type) [Field K] : Constructed K ↔ ¬ ClosedConstants K := by
  constructor
  · rintro ⟨a,p,_,ha,_,hp,hd,_⟩ ⟨k,_,_,⟨f⟩⟩
    let L := IntermediateField.adjoin K ({a} : Set (AlgebraicClosure K))
    let := ((algebraMap K L).comp f).toAlgebra
    obtain ⟨y,hy⟩ := constantRoot k hp hd
    exact ha ⟨f y,hy⟩
  · intro h
    obtain ⟨a,p,ha,hp,hd⟩ := missing K h
    let L := IntermediateField.adjoin K ({a} : Set (AlgebraicClosure K))
    let g := IntermediateField.AdjoinSimple.gen K a
    let i := L.val.toRingHom
    have : Module.Finite K L := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral a)
    refine ⟨a,p,‹Module.Finite K L›,orbit _ ?_ (Algebra.IsIntegral.isIntegral g) ?_ ?_⟩
    · rintro ⟨y,hy⟩
      exact ha ⟨y,congrArg i hy⟩
    · apply i.injective
      rw [← intmap, map_zero]
      exact hp
    · intro he
      apply hd
      change aeval (i g) (derivative p) = 0
      exact (intmap i g _).trans ((congrArg i he).trans (map_zero i))

end
end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_264926.main := by
  refine ⟨frame, degs, criterion, remain, ?_, orbit ℂ ?_ ?_ ?_ ?_⟩
  · intro K _ _
    apply (criterion K).mpr
    rintro ⟨k,_,_,⟨i⟩⟩
    have : Finite k := Finite.of_injective i i.injective
    exact Set.infinite_univ (Set.finite_univ (α := k))
  · rintro ⟨x,hx⟩
    have he := congrArg Complex.im hx
    simp at he
  · exact Algebra.IsIntegral.isIntegral _
  · simp [Complex.I_sq]
  · simp [derivative_pow, Complex.I_ne_zero, map_ofNat]
