import OMAStatements.S_mo_306280

namespace OMA.S_mo_306280

open AlgebraicGeometry CategoryTheory

/-- Surjectivity on a basic open allows denominators to be cleared in the original rings. -/
private theorem clear_denominators {A B : CommRingCat} (f : A ⟶ B)
    [IsOpenImmersion (Spec.map f)] (p : PrimeSpectrum B) :
    ∃ s : A, f.hom s ∉ p.asIdeal ∧ ∀ t : B, ∃ a : A, ∃ n : ℕ, f.hom a = f.hom s ^ n * t := by
  let g := Spec.map f
  have hp : g p ∈ g.opensRange := ⟨p, rfl⟩
  obtain ⟨_, ⟨s, rfl⟩, hs, hle⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp g.opensRange.2
  have hres : IsIso (g ∣_ (PrimeSpectrum.basicOpen s)) :=
    (isIso_morphismRestrict_iff_isIso_app g (IsAffineOpen.Spec_basicOpen s)).2 (g.isIso_app _ hle)
  have hspec : IsIso (Spec.map (CommRingCat.ofHom (Localization.awayMap f.hom s))) :=
    (Arrow.isIso_iff_isIso_of_isIso (SpecMapRestrictBasicOpenIso f s).hom).mp hres
  exact ⟨s, (PrimeSpectrum.mem_basicOpen s (g p)).1 hs,
    (IsLocalization.Away.map_surjective_iff _ _ f.hom s).1 (isIso_SpecMap_iff.1 hspec).2⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {N : Submodule ℤ V} {C D : PointedCone ℝ V}

/-- On the monoid of forms nonnegative at z, the indicator of weight zero is multiplicative. -/
private noncomputable def zeroWeightCharacter (R : Type*) [CommRing R] {z : V} (hz : z ∈ D) :
    Multiplicative (dualMonoid N D) →* R := by
  classical
  let weight : dualMonoid N D → ℝ := fun m ↦ m.val.val z
  have hw (m : dualMonoid N D) : 0 ≤ weight m := m.property z hz
  exact
    { toFun := fun m ↦ if weight m.toAdd = 0 then 1 else 0
      map_one' := by simp [weight]
      map_mul' := fun a b ↦ by
        change (if weight (a.toAdd + b.toAdd) = 0 then (1 : R) else 0) = _
        have hab : weight (a.toAdd + b.toAdd) = weight a.toAdd + weight b.toAdd := by
          simp [weight]
        rw [hab]
        have heq : weight a.toAdd + weight b.toAdd = 0 ↔
            weight a.toAdd = 0 ∧ weight b.toAdd = 0 := by
          constructor
          · intro h
            exact ⟨by linarith [hw a.toAdd, hw b.toAdd], by linarith [hw a.toAdd, hw b.toAdd]⟩
          · rintro ⟨ha, hb⟩
            simp [ha, hb]
        by_cases ha : weight a.toAdd = 0 <;> by_cases hb : weight b.toAdd = 0 <;>
          simp [heq, ha, hb] }

/-- A nonzero evaluation at the weight-zero character detects a weight-zero coefficient. -/
private theorem coeff_at_zero_weight {R : Type*} [CommRing R] {z : V} (hz : z ∈ D)
    (t : AddMonoidAlgebra R (dualMonoid N D))
    (ht : AddMonoidAlgebra.lift R R _ (zeroWeightCharacter (N := N) R hz) t ≠ 0) :
    ∃ c : dualMonoid N D, c.val.val z = 0 ∧ t.coeff c ≠ 0 := by
  classical
  by_contra! h
  apply ht
  rw [AddMonoidAlgebra.lift_apply']
  apply Finset.sum_eq_zero
  intro c hc
  by_cases hcz : c.val.val z = 0
  · simp [h c hcz]
  · simp [zeroWeightCharacter, hcz]

/-- Near a point of weight zero, a lifted monomial can only shift by an exponent of weight zero. -/
private theorem monomial_shift {R : Type*} [CommRing R] [Nontrivial R] (h : D ≤ C)
    (hopen : IsOpenImmersion (toricMap R N h)) {z : V} (hz : z ∈ D)
    (b : dualMonoid N D) :
    ∃ c : dualMonoid N C, c.val.val z = 0 ∧
      ∃ a : dualMonoid N C, a.val = c.val + b.val := by
  classical
  let i := dualInclusion N h
  let f := AddMonoidAlgebra.mapDomainRingHom R i
  let F := CommRingCat.ofHom f
  let _ : IsOpenImmersion (Spec.map F) := hopen
  let eval := AddMonoidAlgebra.lift R R _ (zeroWeightCharacter (N := N) R hz)
  obtain ⟨p, hp⟩ := Ideal.exists_maximal (α := R)
  let _ : p.IsPrime := hp.isPrime
  let q := PrimeSpectrum.comap eval.toRingHom (⟨p, hp.isPrime⟩ : PrimeSpectrum R)
  obtain ⟨s, hs, hlift⟩ := clear_denominators F q
  have hse : eval (f s) ∉ p := hs
  obtain ⟨a, n, ha⟩ := hlift (AddMonoidAlgebra.single b 1)
  have hne : eval (f (s ^ n)) ≠ 0 := by
    rw [map_pow, map_pow]
    intro he
    exact hse ((hp.isPrime.mem_of_pow_mem _ (he ▸ p.zero_mem)))
  obtain ⟨c, hcz, hc⟩ := coeff_at_zero_weight hz (f (s ^ n)) hne
  have in_range (t : AddMonoidAlgebra R (dualMonoid N C)) (m : dualMonoid N D)
      (hm : (f t).coeff m ≠ 0) : m ∈ Set.range i := by
    by_contra h'
    exact hm (Finsupp.mapDomain_of_notMem_range t.coeff m h')
  obtain ⟨c', hc'⟩ := in_range (s ^ n) c hc
  have ham : (f a).coeff (c + b) ≠ 0 := by
    change f a = f s ^ n * AddMonoidAlgebra.single b 1 at ha
    rw [ha, ← map_pow, AddMonoidAlgebra.coeff_mul_single_add, mul_one]
    exact hc
  obtain ⟨a', ha'⟩ := in_range a (c + b) ham
  have hcval : c'.val = c.val := congrArg Subtype.val hc'
  have haval : a'.val = c.val + b.val := congrArg Subtype.val ha'
  exact ⟨c', by simpa only [hcval], a', by simpa only [hcval]⟩

end OMA.S_mo_306280

open OMA.S_mo_306280 AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_306280.main := by
  intro V _ _ N _ σ τ _ hτ _ _ h hopen
  obtain ⟨R, r, hnontrivial, hopen⟩ := hopen
  let _ : CommRing R := r
  let _ : Nontrivial R := hnontrivial
  obtain ⟨S, hS⟩ := hτ
  refine ⟨h, ?_⟩
  intro x y a hx hy ha hz
  apply (hS x).2
  intro m hm
  let b : dualMonoid N τ := ⟨m, fun z hz' ↦ (hS z).1 hz' m hm⟩
  obtain ⟨c, hc, d, hd⟩ := monomial_shift h hopen hz b
  have hcx : 0 ≤ c.val.val x := c.property x hx
  have hcy : 0 ≤ c.val.val y := c.property y hy
  have hc' : a * c.val.val x + c.val.val y = 0 := by
    simpa using hc
  have hzero : c.val.val x = 0 := by
    by_contra! hne
    have hpos := mul_pos ha (lt_of_le_of_ne hcx (Ne.symm hne))
    linarith
  have hd' : d.val.val x = c.val.val x + m.val x := by
    simpa [b] using congrArg (fun l : dualLattice N ↦ l.val x) hd
  have hdx : 0 ≤ d.val.val x := d.property x hx
  linarith
