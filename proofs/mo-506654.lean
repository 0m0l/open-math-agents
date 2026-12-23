import OMAStatements.S_mo_506654

/-!
Source: https://mathoverflow.net/questions/506654
Credit: @Cameron-Lyons (Codex)

The Nullstellensatz detects each type of labeled edge. On a single
prime component, any two nonempty principal opens meeting the free
locus overlap there. Conversely a consistent coloring gives a regular
label by multiplying local equations of all components missing a
point. Constancy along scalar lines follows by polynomial evaluation.
For the final obstruction we prove the sumset assertion by studying
the stabilizer of an irreducible curve.
-/

namespace OMA.S_mo_506654
noncomputable section
open MvPolynomial Set
open scoped Classical

variable {k ι : Type} [Field k]
variable {A : Type} [AddCommGroup A] [TopologicalSpace A]

variable {e : ι → Bool} {x y : ι → k} {I P Q : Eqn k ι}
    {f : (ι → k) → Bool}

lemma twice (e : ι → Bool) (x : ι → k) : invol e (invol e x) = x := by
  ext i
  simp [invol]
  split <;> simp

lemma mixed_inv (hx : mixed e x) : mixed e (invol e x) := by
  obtain ⟨i,j,hij,hi,hj⟩ := hx
  refine ⟨i,j,hij,?_,?_⟩ <;> simp only [invol] <;> split <;> simp_all

lemma upstairs_inv (h : invariant e I) (hx : x ∈ upstairs e I) :
    invol e x ∈ upstairs e I := ⟨(h x hx.1).1,mixed_inv hx.2⟩

lemma upstairs_scale (h : invariant e I) (hx : x ∈ upstairs e I) {c : k} (hc : c ≠ 0) :
    c • x ∈ upstairs e I := by
  obtain ⟨i,j,hij,hi,hj⟩ := hx.2
  exact ⟨(h x hx.1).2 c hc,i,j,hij,mul_ne_zero hc hi,mul_ne_zero hc hj⟩

lemma twist_eval (e : ι → Bool) (x : ι → k) (p : MvPolynomial ι k) :
    aeval x (twist e p) = aeval (invol e x) p := by
  have he : (aeval x).comp (twist (k:=k) e) = aeval (invol e x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [twist,invol]
    split <;> simp
  exact DFunLike.congr_fun he p

def atPoint (x : ι → k) : Eqn k ι := RingHom.ker (aeval (R:=k) x)

lemma at_point : x ∈ zeroLocus k I ↔ I ≤ atPoint x := Iff.rfl

lemma sup_zero : x ∈ zeroLocus k (P ⊔ Q) ↔ x ∈ zeroLocus k P ∧ x ∈ zeroLocus k Q := by
  simp only [at_point,sup_le_iff]

lemma image_zero : x ∈ zeroLocus k (imageIdeal e P) ↔ invol e x ∈ zeroLocus k P := by
  rw [imageIdeal,at_point,Ideal.map_le_iff_le_comap]
  change (∀ ⦃p⦄, p ∈ P → aeval x (twist e p) = 0) ↔ _
  simp only [twist_eval,mem_zeroLocus_iff]

lemma component (hx : x ∈ zeroLocus k I) :
    ∃ P : I.minimalPrimes, x ∈ zeroLocus k P.val := by
  have : (atPoint x).IsPrime := RingHom.ker_isPrime _
  obtain ⟨P,hp,hl⟩ := Ideal.exists_minimalPrimes_le (at_point.mp hx)
  exact ⟨⟨P,hp⟩,hl⟩

variable [IsAlgClosed k] [Finite ι]

lemma hits_iff : hits e I ↔ ∃ x ∈ zeroLocus k I, mixed e x := by
  simp only [hits,← vanishingIdeal_zeroLocus_eq_radical (K:=k),mem_vanishingIdeal_iff,
    map_mul,aeval_X,mul_eq_zero]
  constructor
  · rintro ⟨i,j,hij,h⟩
    push Not at h
    obtain ⟨x,hx,hi,hj⟩ := h
    exact ⟨x,hx,i,j,hij,hi,hj⟩
  · rintro ⟨x,hx,i,j,hij,hi,hj⟩
    exact ⟨i,j,hij,fun hh => (hh x hx).elim hi hj⟩

/-- A regular two-valued function is constant on the part of
a prime component over the smooth Kummer locus. -/
lemma label_on_prime (h : regular (upstairs e I) f)
    (P : I.minimalPrimes) (hx : x ∈ zeroLocus k P.val) (mx : mixed e x)
    (hy : y ∈ zeroLocus k P.val) (my : mixed e y) : f x = f y := by
  have hs : zeroLocus k P.val ⊆ zeroLocus k I := zeroLocus_anti_mono P.property.1.2
  have hP : P.val.IsPrime := P.property.1.1
  obtain ⟨p,hp,hu⟩ := h x ⟨hs hx,mx⟩
  obtain ⟨q,hq,hv⟩ := h y ⟨hs hy,my⟩
  obtain ⟨i,j,hij,hi,hj⟩ := mx
  have hpn : p ∉ P.val := fun hm => hp (hx _ hm)
  have hqn : q ∉ P.val := fun hm => hq (hy _ hm)
  have hin : X i ∉ P.val := fun hm => hi (by simpa using hx _ hm)
  have hjn : X j ∉ P.val := fun hm => hj (by simpa using hx _ hm)
  have hn : (p*q) * (X i * X j) ∉ P.val := by
    intro he
    rcases hP.mem_or_mem he with h₁|h₂
    · exact (hP.mem_or_mem h₁).elim hpn hqn
    · exact (hP.mem_or_mem h₂).elim hin hjn
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=k) P.val,
    mem_vanishingIdeal_iff] at hn
  simp only [map_mul,aeval_X,mul_eq_zero] at hn
  push Not at hn
  obtain ⟨z,hz,⟨hpz,hqz⟩,hiz,hjz⟩ := hn
  have hz' : z ∈ upstairs e I := ⟨hs hz,i,j,hij,hiz,hjz⟩
  exact (hu z hz' hpz).symm.trans (hv z hz' hqz)

lemma necessity (ht : trivialCover e I) : colors e I := by
  obtain ⟨f,hf,hs⟩ := ht
  have he (P : I.minimalPrimes) :
      ∃ b : Bool, ∀ x ∈ zeroLocus k P.val, mixed e x → f x = b := by
    by_cases hp : ∃ x ∈ zeroLocus k P.val, mixed e x
    · obtain ⟨x,hx,mx⟩ := hp
      exact ⟨f x,fun y hy my => label_on_prime hf P hy my hx mx⟩
    exact ⟨false,fun x hx mx => (hp ⟨x,hx,mx⟩).elim⟩
  choose c hc using he
  refine ⟨c,fun P Q => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨x,hx,mx⟩ := hits_iff.mp h
    obtain ⟨hP,hQ⟩ := sup_zero.mp hx
    exact (hc P x hP mx).symm.trans (hc Q x hQ mx)
  · intro h
    obtain ⟨x,hx,mx⟩ := hits_iff.mp h
    obtain ⟨hP,hQ⟩ := sup_zero.mp hx
    have hu : x ∈ upstairs e I := ⟨zeroLocus_anti_mono P.property.1.2 hP,mx⟩
    have hv := hs x hu
    rw [← hc P _ hP mx,← hc Q _ (image_zero.mp hQ) (mixed_inv mx)]
    exact hv.1.symm

/- Descent from the punctured cone to projective points. -/
def lineEval (x : ι → k) : MvPolynomial ι k →ₐ[k] Polynomial k :=
  aeval (fun i => Polynomial.X * Polynomial.C (x i))

omit [Finite ι] [IsAlgClosed k] in
lemma line_eval (x : ι → k) (p : MvPolynomial ι k) (a : k) :
    Polynomial.eval a (lineEval x p) = aeval (a • x) p := by
  have he : (Polynomial.aeval a).comp (lineEval x) = aeval (a • x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [lineEval]
    exact mul_comm _ _
  simpa using DFunLike.congr_fun he p

omit [Finite ι] in
lemma descends (hi : invariant e I) (hf : regular (upstairs e I) f)
    (hx : x ∈ upstairs e I) {c : k} (hc : c ≠ 0) : f (c • x) = f x := by
  obtain ⟨p,hp,hp'⟩ := hf x hx
  obtain ⟨q,hq,hq'⟩ := hf _ (upstairs_scale hi hx hc)
  have hp₀ : lineEval x p ≠ 0 := by
    intro he
    have hh := line_eval x p 1
    rw [he,Polynomial.eval_zero,one_smul] at hh
    exact hp hh.symm
  have hq₀ : lineEval x q ≠ 0 := by
    intro he
    have hh := line_eval x q c
    rw [he,Polynomial.eval_zero] at hh
    exact hq hh.symm
  by_contra hn
  apply mul_ne_zero (mul_ne_zero (Polynomial.X_ne_zero (R:=k)) hp₀) hq₀
  apply Polynomial.funext
  intro b
  rw [Polynomial.eval_zero,Polynomial.eval_mul,Polynomial.eval_mul,
    Polynomial.eval_X,line_eval,line_eval]
  by_contra hh
  have hne := (mul_ne_zero_iff.mp hh)
  have hne' := mul_ne_zero_iff.mp hne.1
  have hb := upstairs_scale hi hx hne'.1
  exact hn ((hq' _ hb hne.2).symm.trans (hp' _ hb hne'.2))

omit [IsAlgClosed k] in
lemma neighborhood (I : Eqn k ι) (x : ι → k) :
    ∃ p : MvPolynomial ι k, aeval x p ≠ 0 ∧
      ∀ y : ι → k, aeval y p ≠ 0 → ∀ P : I.minimalPrimes,
        y ∈ zeroLocus k P.val → x ∈ zeroLocus k P.val := by
  let : Fintype I.minimalPrimes := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).fintype
  let T := Finset.univ.filter (fun P : I.minimalPrimes => x ∉ zeroLocus k P.val)
  have he (P : I.minimalPrimes) :
      ∃ p : MvPolynomial ι k, aeval x p ≠ 0 ∧ (P ∈ T → p ∈ P.val) := by
    by_cases hx : x ∈ zeroLocus k P.val
    · exact ⟨1,by simp,fun hp => ((Finset.mem_filter.mp hp).2 hx).elim⟩
    simp only [mem_zeroLocus_iff] at hx
    push Not at hx
    obtain ⟨p,hp,hne⟩ := hx
    exact ⟨p,hne,fun _ => hp⟩
  choose p hp hP using he
  refine ⟨∏ P ∈ T, p P,?_,?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  intro y hy P hpy
  by_contra hx
  have hpt : P ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  rw [map_prod] at hy
  exact hy (Finset.prod_eq_zero hpt (hpy _ (hP P hpt)))

lemma sufficiency (hi : invariant e I) (ht : colors e I) : trivialCover e I := by
  obtain ⟨c,hc⟩ := ht
  have he (x : ι → k) : ∃ b : Bool, ∀ P : I.minimalPrimes,
      x ∈ zeroLocus k P.val → mixed e x → b = c P := by
    by_cases hx : x ∈ upstairs e I
    · obtain ⟨Q,hQ⟩ := component hx.1
      exact ⟨c Q,fun P hP mx => (hc Q P).1 (hits_iff.mpr
        ⟨x,sup_zero.mpr ⟨hQ,hP⟩,mx⟩)⟩
    exact ⟨false,fun P hP mx => (hx ⟨zeroLocus_anti_mono P.property.1.2 hP,mx⟩).elim⟩
  choose f hf using he
  have hr : regular (upstairs e I) f := by
    intro x hx
    obtain ⟨p,hp,hu⟩ := neighborhood I x
    refine ⟨p,hp,?_⟩
    intro y hy hh
    obtain ⟨P,hP⟩ := component hy.1
    exact (hf y P hP hy.2).trans (hf x P (hu y hh P hP) hx.2).symm
  refine ⟨f,hr,?_⟩
  intro x hx
  refine ⟨?_,fun _ h => descends hi hr hx h⟩
  have ht := upstairs_inv hi hx
  obtain ⟨P,hP⟩ := component hx.1
  obtain ⟨Q,hQ⟩ := component ht.1
  rw [hf _ _ hQ ht.2,hf _ _ hP hx.2]
  exact ((hc P Q).2 (hits_iff.mpr ⟨x,sup_zero.mpr ⟨hP,image_zero.mpr hQ⟩,hx.2⟩)).symm

omit [IsAlgClosed k] in
lemma dominating (h : integralBase e I) : ∃ P : I.minimalPrimes, coversOrbit e I P.val := by
  let A := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  obtain ⟨P,hp,hc⟩ := h.2 A.toFinset (fun x hx => by
    obtain ⟨Q,hQ⟩ := component hx.1
    exact ⟨Q.val,A.mem_toFinset.mpr Q.property,Or.inl hQ⟩)
  exact ⟨⟨P,A.mem_toFinset.mp hp⟩,hc⟩

lemma one_test (hi : invariant e I) (P : I.minimalPrimes) (hc : coversOrbit e I P.val) :
    trivialCover e I ↔ ¬hits e (P.val ⊔ imageIdeal e P.val) := by
  constructor
  · intro ht hh
    obtain ⟨c,hc'⟩ := necessity ht
    exact ((hc' P P).2 hh) rfl
  intro hn
  have he (x) (hx : x ∈ upstairs e I) :
      x ∈ zeroLocus k P.val ↔ invol e x ∉ zeroLocus k P.val := by
    refine ⟨fun h₁ h₂ => hn (hits_iff.mpr
      ⟨x,sup_zero.mpr ⟨h₁,image_zero.mpr h₂⟩,hx.2⟩),?_⟩
    exact fun h₂ => (hc x hx).resolve_right h₂
  let f := fun x : ι → k => decide (x ∈ zeroLocus k P.val)
  have hr : regular (upstairs e I) f := by
    intro x hx
    by_cases hp : x ∈ zeroLocus k P.val
    · have hh := (he x hx).mp hp
      simp only [mem_zeroLocus_iff] at hh
      push Not at hh
      obtain ⟨p,hp',hn'⟩ := hh
      refine ⟨twist e p,by rwa [twist_eval],?_⟩
      intro y hy hv
      rw [twist_eval] at hv
      have hpy := (he y hy).mpr (fun h => hv (h _ hp'))
      simp [f,-mem_zeroLocus_iff,hp,hpy]
    · have hh := hp
      simp only [mem_zeroLocus_iff] at hh
      push Not at hh
      obtain ⟨p,hp',hn'⟩ := hh
      refine ⟨p,hn',?_⟩
      intro y _ hv
      have hpy : y ∉ zeroLocus k P.val := fun h => hv (h _ hp')
      simp [f,-mem_zeroLocus_iff,hp,hpy]
  refine ⟨f,hr,fun x hx => ⟨?_,fun _ h => descends hi hr hx h⟩⟩
  by_cases hp : x ∈ zeroLocus k P.val
  · simp [f,-mem_zeroLocus_iff,hp,(he x hx).mp hp]
  · simp [f,-mem_zeroLocus_iff,hp,(hc x hx).resolve_left hp]

variable {Z : Set A}

lemma SimpleSurface.sum_irred (h : SimpleSurface A) (hz : IsIrreducible Z) :
    IsIrreducible (sumset Z) := by
  obtain ⟨p,hp⟩ := hz.1
  refine ⟨⟨p+p,p,hp,p,hp,rfl⟩,isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
  intro U V hu hv hs
  by_cases hn : sumset Z ⊆ U
  · exact Or.inl hn
  right
  obtain ⟨_,⟨x,hx,y,hy,rfl⟩,ho⟩ := Set.not_subset.mp hn
  have line (t) (ht : t ∈ Z) :
      (∀ z ∈ Z, z+t ∈ U) ∨ (∀ z ∈ Z, z+t ∈ V) :=
    isPreirreducible_iff_isClosed_union_isClosed.mp hz.2 _ _
      (hu.preimage (h.shift t)) (hv.preimage (h.shift t))
      (fun z hzz => hs ⟨z,hzz,t,ht,rfl⟩)

  rintro _ ⟨z,hz',t,ht,rfl⟩
  have hX : Z ⊆ (fun u => u+y) ⁻¹' U ∪ (fun u => u+z) ⁻¹' V := by
    intro u hU
    rcases line u hU with h₁|h₂
    · exact Or.inl (show u+y ∈ U by rw [add_comm];exact h₁ y hy)
    · exact Or.inr (show u+z ∈ V by rw [add_comm];exact h₂ z hz')
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp hz.2 _ _
    (hu.preimage (h.shift y)) (hv.preimage (h.shift z)) hX with h₁|h₂
  · exact (ho (h₁ hx)).elim
  · rw [add_comm];exact h₂ ht

omit [TopologicalSpace A] in
def stabilizes (Z : Set A) : AddSubgroup A where
  carrier := {t | ∀ a, a ∈ Z ↔ a+t ∈ Z}
  zero_mem' := by intro a;simp
  add_mem' := by
    intro t u ht hu x
    rw [← add_assoc]
    exact (ht x).trans (hu (x+t))
  neg_mem' := by
    intro t ht x
    simpa using (ht (x + -t)).symm

lemma SimpleSurface.fills (h : SimpleSurface A) (hz : IsClosed Z)
    (hir : IsIrreducible Z) (hin : Z.Infinite) : sumset Z = Set.univ := by
  by_contra hn
  have ht (t) (htt : t ∈ Z) : (fun x => x+t) '' Z = sumset Z := by
    have hs : (fun x => x+t) '' Z ⊆ sumset Z := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,t,htt,rfl⟩
    have hc : IsClosed ((fun x => x+t) '' Z) := by
      have he : (fun x => x+t) '' Z = (fun x => x+ -t) ⁻¹' Z := by
        ext x
        constructor
        · rintro ⟨a,ha,rfl⟩
          simpa using ha
        · exact fun hx => ⟨_,hx,neg_add_cancel_right _ _⟩
      rw [he]
      exact hz.preimage (h.shift _)
    have hi := hir.image _ (h.shift t).continuousOn
    have hu : ((fun x => x+t) '' Z).Infinite := hin.image
      (show Function.Injective (fun x => x+t) from fun _ _ he => add_right_cancel he).injOn
    by_contra he
    exact hn (h.dimension _ _ hc hi hu ⟨hs,fun he₁ => he (Set.Subset.antisymm hs he₁)⟩
      (h.proper Z hz) (h.sum_irred hir))
  obtain ⟨p,hp⟩ := hir.1
  have hs : (fun x => x-p) '' Z ⊆ (stabilizes Z : Set A) := by
    rintro _ ⟨x,hx,rfl⟩ a
    have he (u) (hu : u ∈ Z) (v : A) : v ∈ Z ↔ v+u ∈ sumset Z := by
      rw [← ht u hu]
      exact ⟨fun hv => ⟨v,hv,rfl⟩,fun ⟨z,hz',he⟩ => add_right_cancel he ▸ hz'⟩
    rw [he x hx a,he p hp (a+(x-p)),show a+(x-p)+p=a+x by abel]
  have hh : (stabilizes Z : Set A).Infinite := Set.Infinite.mono hs
    (hin.image (show Function.Injective (fun x => x-p) from fun _ _ he => sub_left_inj.mp he).injOn)
  have hd := h.simple _ hh
  have he : (stabilizes Z : Set A) ⊆ (fun x => x+p) ⁻¹' Z := by
    intro x hx
    change x+p ∈ Z
    rw [add_comm]
    exact (hx p).mp hp
  have he' := closure_minimal he (hz.preimage (h.shift p))
  apply hn
  apply Set.eq_univ_of_forall
  intro a
  have hm : (a-p-p)+p ∈ Z := he' (hd (a-p-p))
  rw [sub_add_cancel] at hm
  exact ⟨a-p,hm,p,hp,sub_add_cancel _ _⟩

lemma no_free_curve (hi : invariant e I) (h : SimpleSurface A)
    (hz : IsClosed Z) (hir : IsIrreducible Z) (hin : Z.Infinite)
    (r : A → ι → k) (P : I.minimalPrimes)
    (hz' : ∀ a ∈ Z, r a ∈ zeroLocus k P.val ∧ mixed e (r a))
    (he : ∀ a : A, ∃ c : k, c ≠ 0 ∧ r (-a) = c • invol e (r a)) :
    ¬trivialCover e I := by
  rintro ⟨f,hf,ht⟩
  obtain ⟨a,ha,b,hb,hab⟩ := (show (0:A) ∈ sumset Z by rw [h.fills hz hir hin];trivial)
  have hh : b = -a := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  subst b
  obtain ⟨h₁,m₁⟩ := hz' a ha
  obtain ⟨h₂,m₂⟩ := hz' (-a) hb
  obtain ⟨c,hc,hc'⟩ := he a
  have hv : r a ∈ upstairs e I := ⟨zeroLocus_anti_mono P.property.1.2 h₁,m₁⟩
  have hl := label_on_prime hf P h₁ m₁ h₂ m₂
  rw [hc',(ht _ (upstairs_inv hi hv)).2 _ hc] at hl
  exact (ht _ hv).1 hl.symm

omit [Finite ι] [IsAlgClosed k] in
lemma mixed_free [CharZero k] (e : ι → Bool) (x : ι → k) :
    mixed e x ↔ ∀ c : k, c ≠ 0 → invol e x ≠ c • x := by
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩ c _ hc
    have hsign (l : ι) (hl : x l ≠ 0) :
        (if e l then (-1:k) else 1) = c := by
      apply mul_right_cancel₀ hl
      cases h : e l <;> simpa [invol,h] using congrFun hc l
    have he := (hsign i hi).trans (hsign j hj).symm
    cases a : e i <;> cases b : e j <;> simp [a,b] at hij he
    · norm_num at he
    · norm_num at he
  · intro h
    by_contra hn
    by_cases hx : ∃ i, e i = true ∧ x i ≠ 0
    · obtain ⟨i,hi,hi'⟩ := hx
      apply h (-1) (neg_ne_zero.mpr one_ne_zero)
      ext j
      by_cases hj : e j = true
      · simp [invol,hj]
      have hz : x j = 0 := by
        by_contra hne
        exact hn ⟨i,j,by rw [hi];exact Ne.symm hj,hi',hne⟩
      simp [invol,hz]
    · apply h 1 one_ne_zero
      ext i
      by_cases hi : e i = true
      · have hh : x i = 0 := by
          by_contra hne
          exact hx ⟨i,hi,hne⟩
        simp [invol,hh]
      · simp [invol,hi]

theorem criterion :
    ∀ (k ι : Type) [Field k] [CharZero k] [IsAlgClosed k] [Finite ι]
      (e : ι → Bool) (I : Eqn k ι), invariant e I →
    (∀ x : ι → k, mixed e x ↔ ∀ c : k, c ≠ 0 → invol e x ≠ c • x) ∧
    I.minimalPrimes.Finite ∧
    (trivialCover e I ↔ colors e I) ∧
    (integralBase e I →
      (∃ P : I.minimalPrimes, coversOrbit e I P.val) ∧
      ∀ P : I.minimalPrimes, coversOrbit e I P.val →
        (trivialCover e I ↔ ¬hits e (P.val ⊔ imageIdeal e P.val))) ∧
    ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A],
      SimpleSurface A →
      (∀ Z : Set A, IsClosed Z → IsIrreducible Z → Z.Infinite → sumset Z = Set.univ) ∧
      ∀ (Z : Set A), IsClosed Z → IsIrreducible Z → Z.Infinite →
        ∀ (r : A → ι → k) (P : I.minimalPrimes),
        (∀ a ∈ Z, r a ∈ zeroLocus k P.val ∧ mixed e (r a)) →
        (∀ a : A, ∃ c : k, c ≠ 0 ∧ r (-a) = c • invol e (r a)) →
        ¬trivialCover e I := by
  intro k ι _ _ _ _ e I h
  refine ⟨mixed_free e,Ideal.finite_minimalPrimes_of_isNoetherianRing _ I,
    ⟨necessity,sufficiency h⟩,fun hi => ⟨dominating hi,one_test h⟩,?_⟩
  intro A _ _ ha
  exact ⟨fun _ => ha.fills,fun _ => no_free_curve h ha⟩

end
end OMA.S_mo_506654

open OMA.S_mo_506654

theorem OMA.solution : type_of% @OMA.S_mo_506654.main := by
  exact criterion
