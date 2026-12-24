import OMAStatements.S_mo_379742

namespace OMA.P_mo_379742

open CategoryTheory Limits Opposite AlgebraicGeometry OMA.S_mo_379742

noncomputable section

abbrev Base : Scheme.{0} := Spec (CommRingCat.of ℤ)

def primeOpen : Base.Opens := PrimeSpectrum.basicOpen (2 : ℤ)

def source : Over Base := Over.mk primeOpen.ι

def target : Over Base := Over.mk (Scheme.emptyTo Base)

abbrev F := relativeMorphisms source target

instance sectionsSubsingleton (T : Over Base) : Subsingleton (F.obj (op T)) := by
  constructor
  intro a b
  change ((_ : Over Base) ⟶ target) at a b
  apply Over.OverMorphism.ext
  have hEmpty : IsEmpty ↑(pullback T.hom source.hom) := ⟨fun x ↦ (a.left x).elim⟩
  exact (isInitialOfIsEmpty (X := pullback T.hom source.hom)).hom_ext _ _

lemma inOpen_iff {R : CommRingCat.{0}} (f : Spec R ⟶ Base) (x : Spec R) :
    f x ∈ Set.range source.hom ↔ (2 : R) ∉ x.asIdeal := by
  change f x ∈ Set.range primeOpen.ι ↔ _
  rw [Scheme.Opens.range_ι, ← Spec.map_preimage f, Spec.map_apply]
  change (Spec.preimage f).hom (2 : ℤ) ∉ x.asIdeal ↔ _
  simp

lemma sectionImpliesNilpotent {R : CommRingCat.{0}} (f : Spec R ⟶ Base)
    (t : F.obj (op (AffineOver Base R f))) : IsNilpotent (2 : R) := by
  have hEmpty : IsEmpty ↑(pullback f source.hom) := ⟨fun x ↦ (t.left x).elim⟩
  have hd := Scheme.isEmpty_pullback_iff.mp hEmpty
  apply (PrimeSpectrum.basicOpen_eq_bot_iff (2 : R)).mp
  apply le_antisymm _ bot_le
  intro x hx
  exact (Set.disjoint_left.mp hd ⟨x, rfl⟩ ((inOpen_iff f x).mpr hx)).elim

def sectionOfNilpotent {R : CommRingCat.{0}} (f : Spec R ⟶ Base)
    (hn : IsNilpotent (2 : R)) : F.obj (op (AffineOver Base R f)) := by
  have hd : Disjoint (Set.range f) (Set.range source.hom) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ hx
    obtain ⟨n, hn⟩ := hn
    apply (inOpen_iff f x).mp hx
    exact x.isPrime.mem_of_pow_mem n (hn.symm ▸ x.asIdeal.zero_mem)
  have hEmpty : IsEmpty ↑(pullback f source.hom) := Scheme.isEmpty_pullback_iff.mpr hd
  let emptyPullback : IsInitial (pullback f source.hom) := isInitialOfIsEmpty
  exact Over.homMk (emptyPullback.to target.left) (emptyPullback.hom_ext _ _)

abbrev testRing (n : ℕ) := ZMod (2 ^ (n + 1))

abbrev testAlgebra (n : ℕ) : CommRingCat.{0} := CommRingCat.of (testRing n)

def testMap (n : ℕ) : Spec (testAlgebra n) ⟶ Base :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (testRing n)))

abbrev test (n : ℕ) : Over Base := AffineOver Base (testAlgebra n) (testMap n)

lemma testPowZero (n : ℕ) : (2 : testRing n) ^ (n + 1) = 0 := by
  change ((2 : ℕ) : ZMod (2 ^ (n + 1))) ^ (n + 1) = 0
  simp only [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, dvd_refl]

lemma testPowNonzero (n : ℕ) : (2 : testRing n) ^ n ≠ 0 := by
  change ((2 : ℕ) : ZMod (2 ^ (n + 1))) ^ n ≠ 0
  rw [← Nat.cast_pow, ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right (by decide) n.lt_succ_self)

def testSection (n : ℕ) : F.obj (op (test n)) :=
  sectionOfNilpotent (testMap n) ⟨n + 1, testPowZero n⟩

lemma testMem (n : ℕ) (p : PrimeSpectrum (testRing n)) (a : testRing n) :
    a ∈ p.asIdeal ↔ 2 ∣ a.val := by
  let : NeZero (2 ^ (n + 1) : ℕ) := ⟨by positivity⟩
  constructor
  · intro ha
    by_contra h
    have hu : IsUnit (a.val : testRing n) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two n.zero_lt_succ).mpr h
    rw [ZMod.natCast_zmod_val] at hu
    exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem ha hu)
  · rintro ⟨k, hk⟩
    have hp : (2 : testRing n) ∈ p.asIdeal :=
      p.isPrime.mem_of_pow_mem (n + 1) (by rw [testPowZero]; exact p.asIdeal.zero_mem)
    rw [← ZMod.natCast_zmod_val a, hk, Nat.cast_mul, mul_comm]
    exact p.asIdeal.mul_mem_left _ hp

instance testSubsingleton (n : ℕ) : Subsingleton (test n).left := by
  change Subsingleton (PrimeSpectrum (testRing n))
  constructor
  intro p q
  apply PrimeSpectrum.ext
  exact Ideal.ext fun a ↦ (testMem n p a).trans (testMem n q a).symm

def firstToTest (n : ℕ) : test 0 ⟶ test n :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) (ZMod 2)))) (by
      change _ ≫ testMap n = testMap 0
      rw [testMap, testMap, ← Spec.map_comp]
      apply congrArg Spec.map
      ext k
      exact map_intCast _ k)

lemma impossibleAtlas : ¬ IsAlgebraic F := by
  rintro ⟨_, _, ι, R, f, u, h⟩
  obtain ⟨V₀, p₀, q₀, _, cover₀⟩ := h (test 0) (testSection 0)
  have x₀ : (test 0).left := (⊥ : PrimeSpectrum (ZMod 2))
  obtain ⟨i, y, _⟩ := cover₀ x₀
  obtain ⟨n, hn⟩ := sectionImpliesNilpotent (f i) (u i)
  obtain ⟨V, p, q, chart, _⟩ := h (test n) (testSection n)
  obtain ⟨k, _, _⟩ := (chart i).2.2 (V₀ i) (p₀ i) (q₀ i ≫ firstToTest n)
    (Subsingleton.elim _ _)
  let A := (V i).left.affineOpenCover
  let j := A.idx (k.left y)
  obtain ⟨z, _⟩ := A.covers (k.left y)
  let g : Spec (A.X j) ⟶ (test n).left := A.f j ≫ (q i).left
  have : Etale (q i).left := (chart i).1
  have hg : Flat g := by dsimp [g]; infer_instance
  have hs : Surjective g := ⟨fun x ↦ ⟨z, Subsingleton.elim _ _⟩⟩
  let φ := Spec.preimage g
  have hφ : φ.hom.FaithfullyFlat := by
    apply (flat_and_surjective_SpecMap_iff φ).mp
    have he : Spec.map φ = g := Spec.map_preimage g
    rw [he]
    exact ⟨hg, hs⟩
  let ψ := Spec.preimage (A.f j ≫ (p i).left)
  have hzero : (2 : A.X j) ^ n = 0 := by
    simpa only [map_pow, map_ofNat, map_zero] using congrArg ψ.hom hn
  apply testPowNonzero n
  apply hφ.injective
  simpa only [map_pow, map_ofNat, map_zero] using hzero

end

end OMA.P_mo_379742

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379742.main) := by
  intro h
  exact OMA.P_mo_379742.impossibleAtlas
    (h OMA.P_mo_379742.Base OMA.P_mo_379742.source OMA.P_mo_379742.target)
