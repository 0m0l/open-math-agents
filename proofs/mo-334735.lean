import OMAStatements.S_mo_334735

namespace OMA.P334735

open OMA.S_mo_334735 Polynomial AlgebraicGeometry CategoryTheory

noncomputable section

abbrev R₀ := MvPolynomial (Fin 2) ℚ
def X₀ : R₀ := MvPolynomial.X 0
def Y₀ : R₀ := MvPolynomial.X 1

def m₀ : Ideal R₀ := RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ))

lemma q1 : m₀.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun q => ⟨MvPolynomial.C q, by simp⟩

instance q2 : m₀.IsPrime := q1.isPrime

lemma q3 (f : R₀) :
    MvPolynomial.eval (0 : Fin 2 → ℚ) f = f.coeff 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [MvPolynomial.eval_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hd
    · subst hd; simp
    · obtain ⟨i, hi⟩ : ∃ i : Fin 2, d i ≠ 0 := by
        by_contra h
        push Not at h
        exact hd (Finsupp.ext h)
      have hprod : (d.prod fun n e => (0 : Fin 2 → ℚ) n ^ e) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (zero_pow hi)
      rw [hprod, mul_zero]
  | add f g hf hg => rw [map_add, hf, hg, ← MvPolynomial.coeff_add]

lemma q4 (f : R₀) : f ∈ m₀ ↔ f.coeff 0 = 0 := by
  rw [m₀, RingHom.mem_ker, q3]

lemma q5 : m₀ = Ideal.span {X₀, Y₀} := by
  apply le_antisymm
  · intro f hf
    rw [q4] at hf
    have himg : ({X₀, Y₀} : Set R₀) = MvPolynomial.X '' Set.univ := by
      ext p
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · left; rfl
        · right; rfl
    rw [himg, MvPolynomial.mem_ideal_span_X_image]
    intro d hd
    have hd0 : d ≠ 0 := fun h => MvPolynomial.mem_support_iff.mp hd (h ▸ hf)
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, d i ≠ 0 := by
      by_contra h
      push Not at h
      exact hd0 (Finsupp.ext h)
    exact ⟨i, Set.mem_univ i, hi⟩
  · refine Ideal.span_le.mpr ?_
    rintro p (rfl | rfl) <;> simp [m₀, X₀, Y₀]

abbrev A₀ := Localization.AtPrime m₀

lemma q6 : IsNoetherianRing A₀ :=
  IsLocalization.isNoetherianRing m₀.primeCompl A₀ inferInstance

lemma q7 : IsLocalRing A₀ :=
  Localization.AtPrime.isLocalRing m₀

lemma q8 : Function.Injective (algebraMap R₀ A₀) :=
  IsLocalization.injective (M := m₀.primeCompl) A₀ fun s (hs : s ∈ m₀.primeCompl) =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hs (h0 ▸ m₀.zero_mem)

def z₀ (j : Fin 2) : R₀ := MvPolynomial.X j
def zA (j : Fin 2) : A₀ := algebraMap R₀ A₀ (z₀ j)
def xA : A₀ := zA 0
def yA : A₀ := zA 1

def I₀ : Ideal A₀ := Ideal.span {xA, yA}
def J₀ : Ideal A₀ := Ideal.span {xA, yA ^ 2}

lemma q9 (j : Fin 2) : zA j ∈ I₀ := by
  fin_cases j
  · exact Ideal.subset_span (by simp [xA])
  · exact Ideal.subset_span (by simp [yA])

lemma q10 : I₀ ^ 2 ≤ J₀ := by
  rw [sq, I₀, Ideal.span_mul_span]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · exact Ideal.subset_span (by simp [sq])

lemma q11 : xA ∉ I₀ ^ 2 := by
  intro hx
  have hI : I₀ = Ideal.map (algebraMap R₀ A₀) m₀ := by
    calc I₀ = Ideal.map (algebraMap R₀ A₀) (Ideal.span {X₀, Y₀}) := by
          rw [Ideal.map_span, Set.image_pair]
          rfl
      _ = Ideal.map (algebraMap R₀ A₀) m₀ := congr_arg (Ideal.map _) q5.symm
  rw [hI, ← Ideal.map_pow, IsLocalization.mem_map_algebraMap_iff m₀.primeCompl A₀] at hx
  obtain ⟨⟨⟨p, hp⟩, ⟨s, hs⟩⟩, hsp⟩ := hx
  have hzero : p.coeff (Finsupp.single 0 1) = 0 := by
    rw [sq] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb
      rw [q4] at ha hb
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' : x.1 + x.2 = Finsupp.single 0 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h0 : x.1 = 0 ∨ x.2 = 0 := by
        have h00 : x.1 0 + x.2 0 = 1 := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hx'
          simpa using this
        have h01 : x.1 1 + x.2 1 = 0 := by
          have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hx'
          simpa using this
        have h1b : x.2 1 = 0 := by omega
        by_cases hc : x.1 0 = 0
        · left; ext i; fin_cases i
          · exact hc
          · change x.1 1 = 0; omega
        · right; ext i; fin_cases i
          · change x.2 0 = 0; omega
          · exact h1b
      rcases h0 with h | h
      · simp [h, ha]
      · simp [h, hb]
    · intro a b ha hb
      simp [ha, hb]
  have hcoeff : (s * X₀).coeff (Finsupp.single 0 1) = s.coeff 0 := by
    have : s * X₀ = s * MvPolynomial.monomial (Finsupp.single 0 1) 1 := by
      simp [X₀, MvPolynomial.monomial_eq]
    rw [← zero_add (Finsupp.single 0 1), this, MvPolynomial.coeff_mul_monomial]
    simp
  have hps : s * X₀ = p := q8 (by
    simpa [xA, zA, z₀, X₀, mul_comm] using hsp)
  exact hs ((q4 s).mpr (by rw [← hcoeff, hps, hzero]))

lemma q12 : I₀ ^ 2 < J₀ :=
  lt_of_le_of_ne q10 fun h =>
    q11 (h ▸ Ideal.subset_span (by simp))

lemma q13 : J₀ ≤ I₀ := by
  refine Ideal.span_le.mpr ?_
  rintro p (rfl | rfl)
  · exact Ideal.subset_span (by simp)
  · rw [sq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

lemma q14 : yA ∉ J₀ := by
  intro hy
  have hJ : J₀ = Ideal.map (algebraMap R₀ A₀) (Ideal.span {X₀, Y₀ ^ 2}) := by
    rw [Ideal.map_span, Set.image_pair]
    simp [J₀, xA, yA, zA, z₀, X₀, Y₀, map_pow]
  rw [hJ, IsLocalization.mem_map_algebraMap_iff m₀.primeCompl A₀] at hy
  obtain ⟨⟨⟨p, hp⟩, ⟨s, hs⟩⟩, hsp⟩ := hy
  have hzero : p.coeff 0 = 0 ∧ p.coeff (Finsupp.single 1 1) = 0 := by
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha.1, hb.1, ha.2, hb.2])
      (fun r a _ ha => ?_) hp
    · rintro q (rfl | rfl)
      · constructor
        · simp [X₀, MvPolynomial.coeff_X]
        · simp [X₀, MvPolynomial.coeff_X, Finsupp.ext_iff]
      · have hY2 : Y₀ ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : ℚ) := by
          simp [Y₀, sq, MvPolynomial.monomial_eq]
        constructor
        · rw [hY2, MvPolynomial.coeff_monomial]
          simp [Finsupp.ext_iff]
        · rw [hY2, MvPolynomial.coeff_monomial]
          simp [Finsupp.ext_iff]
    · rw [smul_eq_mul]
      constructor
      · rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx' : x.1 + x.2 = 0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hx2 : x.2 = 0 := (add_eq_zero.mp hx').2
        simp [hx2, ha.1]
      · rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx' : x.1 + x.2 = Finsupp.single 1 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have h2 : x.2 = 0 ∨ x.2 = Finsupp.single 1 1 := by
          have h0 : x.1 0 + x.2 0 = 0 := by
            have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hx'
            simpa using this
          have h1 : x.1 1 + x.2 1 = 1 := by
            have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hx'
            simpa using this
          by_cases hc : x.2 1 = 0
          · left; ext i; fin_cases i
            · change x.2 0 = 0; omega
            · exact hc
          · right; ext i; fin_cases i
            · change x.2 0 = (Finsupp.single (1 : Fin 2) 1) 0
              simp only [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
              omega
            · change x.2 1 = (Finsupp.single (1 : Fin 2) 1) 1
              simp only [Finsupp.single_eq_same]
              omega
        rcases h2 with h2 | h2
        · simp [h2, ha.1]
        · simp [h2, ha.2]
  have hcoeff : (s * Y₀).coeff (Finsupp.single 1 1) = s.coeff 0 := by
    have : s * Y₀ = s * MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
      simp [Y₀, MvPolynomial.monomial_eq]
    rw [← zero_add (Finsupp.single 1 1), this, MvPolynomial.coeff_mul_monomial]
    simp
  have hps : s * Y₀ = p := q8 (by
    simpa [yA, zA, z₀, Y₀, mul_comm] using hsp)
  exact hs ((q4 s).mpr (by rw [← hcoeff, hps, hzero.2]))

lemma q15 : J₀ < I₀ :=
  lt_of_le_of_ne q13 fun h =>
    q14 (h.symm ▸ Ideal.subset_span (by simp [yA]))

lemma q16 (j : Fin 2) : zA j ≠ 0 := by
  intro h
  have : z₀ j = 0 := q8 (by simpa [zA] using h)
  have hc := congr_arg (fun p : R₀ => p.coeff (Finsupp.single j 1)) this
  simp [z₀, MvPolynomial.coeff_X] at hc

def q17 {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (x : Submonoid A) :
    HomogeneousLocalization 𝒜 x →+* Localization x where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' _ _ := HomogeneousLocalization.val_mul _ _
  map_zero' := HomogeneousLocalization.val_zero
  map_add' _ _ := HomogeneousLocalization.val_add _ _

lemma q18 {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (x : Submonoid A) (n : ℕ)
    (a b d : 𝒜 n) (hd : (d : A) ∈ x) :
    HomogeneousLocalization.mk ⟨n, a + b, d, hd⟩ =
      HomogeneousLocalization.mk ⟨n, a, d, hd⟩ + HomogeneousLocalization.mk ⟨n, b, d, hd⟩ := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
    Localization.add_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq]
  congr 1
  change (d : A) * (d : A) * ((a : A) + (b : A)) = (d : A) * ((d : A) * (b : A) + (d : A) * (a : A))
  ring

lemma q19 {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (x : Submonoid A) (n m : ℕ)
    (a d₁ : 𝒜 n) (b d₂ : 𝒜 m) (hd₁ : (d₁ : A) ∈ x) (hd₂ : (d₂ : A) ∈ x) :
    HomogeneousLocalization.mk
        ⟨n + m, ⟨(a : A) * (b : A), SetLike.GradedMul.mul_mem a.2 b.2⟩,
          ⟨(d₁ : A) * (d₂ : A), SetLike.GradedMul.mul_mem d₁.2 d₂.2⟩, x.mul_mem hd₁ hd₂⟩ =
      HomogeneousLocalization.mk ⟨n, a, d₁, hd₁⟩ * HomogeneousLocalization.mk ⟨m, b, d₂, hd₂⟩ := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
    Localization.mk_mul]
  rfl

lemma q20 {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (x : Submonoid A) (n : ℕ) (d : 𝒜 n) (hd : (d : A) ∈ x) :
    (HomogeneousLocalization.mk ⟨n, 0, d, hd⟩ : HomogeneousLocalization 𝒜 x) = 0 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk']
  dsimp only
  exact IsLocalization.mk'_zero _

lemma q21 {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (n : ℕ) (f : A) (a b : 𝒜 n) (hb : (b : A) ∈ Submonoid.powers f)
    (hab : (a : A) = (b : A)) :
    (HomogeneousLocalization.mk ⟨n, a, b, hb⟩ : HomogeneousLocalization.Away 𝒜 f) = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one,
    ← map_one (algebraMap A (Localization (Submonoid.powers f))),
    Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul, map_one, one_mul]
  congr 1

def tzI (j : Fin 2) : reesAlgebra I₀ :=
  ⟨Polynomial.monomial 1 (zA j), reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact q9 j)⟩

lemma q22 (j : Fin 2) : tzI j ∈ reesPiece I₀ 1 := fun i hi => by
  simp [tzI, Polynomial.coeff_monomial, hi.symm]

def q23 {I : Ideal A₀} (a : A₀) : reesPiece I 0 :=
  ⟨⟨Polynomial.C a, (reesAlgebra I).algebraMap_mem a⟩, fun i hi => by
    simp [Polynomial.coeff_C, hi]⟩

def q24 {I : Ideal A₀} (f : reesAlgebra I) (a : A₀) :
    HomogeneousLocalization.Away (reesPiece I) f :=
  HomogeneousLocalization.mk ⟨0, q23 a, ⟨1, SetLike.GradedOne.one_mem⟩, ⟨0, pow_zero f⟩⟩

lemma q25 {I : Ideal A₀} (f : reesAlgebra I) (a : A₀) :
    (q24 f a).val =
      algebraMap (reesAlgebra I) (Localization (Submonoid.powers f)) (q23 a).1 := by
  unfold q24
  rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
  exact IsLocalization.mk'_one _ _

def q26 {I : Ideal A₀} (f : reesAlgebra I) :
    A₀ →+* HomogeneousLocalization.Away (reesPiece I) f where
  toFun := q24 f
  map_one' := by
    apply HomogeneousLocalization.val_injective
    rw [q25, HomogeneousLocalization.val_one]
    have h1 : (q23 (I := I) 1).1 = 1 := by apply Subtype.ext; exact Polynomial.C_1
    rw [h1, map_one]
  map_mul' a b := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, q25, q25, q25,
      ← map_mul]
    congr 1; apply Subtype.ext; exact Polynomial.C_mul
  map_zero' := by
    apply HomogeneousLocalization.val_injective
    rw [q25, HomogeneousLocalization.val_zero]
    have h0 : (q23 (I := I) 0).1 = 0 := by apply Subtype.ext; exact Polynomial.C_0
    rw [h0, map_zero]
  map_add' a b := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_add, q25, q25, q25,
      ← map_add]
    congr 1; apply Subtype.ext; exact Polynomial.C_add

def q27 {I : Ideal A₀} (f : reesAlgebra I) (n : ℕ) (a : A₀) (ha : a ∈ I ^ n)
    (hfn : (f ^ n : reesAlgebra I) ∈ reesPiece I n) :
    HomogeneousLocalization.Away (reesPiece I) f :=
  HomogeneousLocalization.mk
    ⟨n, ⟨⟨Polynomial.monomial n a, reesAlgebra.monomial_mem.mpr ha⟩,
        fun i hi => by rw [Polynomial.coeff_monomial]; exact if_neg hi.symm⟩,
      ⟨f ^ n, hfn⟩, ⟨n, rfl⟩⟩

lemma q28 {I : Ideal A₀} (f : reesAlgebra I) (n m : ℕ) (b c : A₀)
    (hb : b ∈ I ^ n) (hc : c ∈ I ^ m)
    (hfn : (f ^ n : reesAlgebra I) ∈ reesPiece I n)
    (hfm : (f ^ m : reesAlgebra I) ∈ reesPiece I m)
    (hfnm : (f ^ (n + m) : reesAlgebra I) ∈ reesPiece I (n + m)) :
    q27 f (n + m) (b * c) (by rw [pow_add]; exact Ideal.mul_mem_mul hb hc) hfnm =
      q27 f n b hb hfn * q27 f m c hc hfm := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, q27, q27, q27,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk, Localization.mk_mul]
  congr 1
  · apply Subtype.ext; exact (Polynomial.monomial_mul_monomial n m b c).symm
  · apply Subtype.ext; dsimp only; exact pow_add f n m

lemma q29 {I : Ideal A₀} (f : reesAlgebra I) (n : ℕ) (a₁ a₂ : A₀)
    (ha₁ : a₁ ∈ I ^ n) (ha₂ : a₂ ∈ I ^ n)
    (hfn : (f ^ n : reesAlgebra I) ∈ reesPiece I n) :
    q27 f n (a₁ + a₂) (Submodule.add_mem _ ha₁ ha₂) hfn =
      q27 f n a₁ ha₁ hfn + q27 f n a₂ ha₂ hfn := by
  let p₁ : reesPiece I n := ⟨⟨Polynomial.monomial n a₁, reesAlgebra.monomial_mem.mpr ha₁⟩,
    fun i hi => by rw [Polynomial.coeff_monomial]; exact if_neg hi.symm⟩
  let p₂ : reesPiece I n := ⟨⟨Polynomial.monomial n a₂, reesAlgebra.monomial_mem.mpr ha₂⟩,
    fun i hi => by rw [Polynomial.coeff_monomial]; exact if_neg hi.symm⟩
  rw [q27, q27, q27,
    ← q18 (reesPiece I) (Submonoid.powers f) n p₁ p₂ ⟨f ^ n, hfn⟩ ⟨n, rfl⟩]
  congr 2
  apply Subtype.ext; apply Subtype.ext
  exact map_add (Polynomial.monomial n) a₁ a₂

lemma q30 {I : Ideal A₀} (f : reesAlgebra I) (r c₁ : A₀) (hc₁ : c₁ ∈ I)
    (hf1 : (f ^ 1 : reesAlgebra I) ∈ reesPiece I 1) :
    q27 f 1 (r • c₁) (by rw [pow_one]; exact I.smul_mem r hc₁) hf1 =
      q26 f r * q27 f 1 c₁ (by rw [pow_one]; exact hc₁) hf1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, q26, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, q27, q27,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
  change Localization.mk _ (⟨f ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers f) =
    Localization.mk (q23 r).1 (1 : Submonoid.powers f) *
    Localization.mk _ (⟨f ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers f)
  rw [Localization.mk_mul, one_mul]
  congr 1
  apply Subtype.ext
  simp [q23, Polynomial.C_mul_monomial, smul_eq_mul]

lemma q31 {I : Ideal A₀} (f : reesAlgebra I) (n : ℕ)
    (hfn : (f ^ n : reesAlgebra I) ∈ reesPiece I n) :
    q27 f n 0 (I ^ n |>.zero_mem) hfn = 0 := by
  apply HomogeneousLocalization.val_injective
  rw [q27, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk',
    ← IsLocalization.mk'_zero (M := Submonoid.powers f)
      (S := Localization (Submonoid.powers f)) ⟨f ^ n, ⟨n, rfl⟩⟩]
  congr 1; apply Subtype.ext; exact Polynomial.monomial_zero_right n

lemma q32 {I : Ideal A₀} (f : reesAlgebra I) (a : A₀) (ha : a ∈ I ^ 1)
    (hf1 : (f ^ 1 : reesAlgebra I) ∈ reesPiece I 1)
    (hfa : (f : reesAlgebra I) = ⟨Polynomial.monomial 1 a, reesAlgebra.monomial_mem.mpr ha⟩) :
    q27 f 1 a ha hf1 = 1 := by
  apply q21 (reesPiece I) 1 f _ _ ⟨1, rfl⟩
  dsimp only
  rw [pow_one, hfa]

lemma q33 {I : Ideal A₀} (f : reesAlgebra I) (a : A₀) (ha : a ∈ I ^ 0)
    (hf0 : (f ^ 0 : reesAlgebra I) ∈ reesPiece I 0) :
    q27 f 0 a ha hf0 = q26 f a := by
  apply HomogeneousLocalization.val_injective
  rw [q27, HomogeneousLocalization.val_mk, q26, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, q25, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_iff_eq_mul]
  dsimp only
  have hpow0 : (f ^ 0 : reesAlgebra I) = 1 := pow_zero f
  rw [hpow0, map_one, mul_one]
  congr 1

lemma q34 (j : Fin 2) (d : ℕ) :
    ((tzI j ^ d : reesAlgebra I₀).val) = Polynomial.monomial d (zA j ^ d) := by
  induction d with
  | zero => simp [Polynomial.monomial_zero_left]
  | succ d hd =>
    rw [pow_succ, Subalgebra.coe_mul, hd, tzI, Polynomial.monomial_mul_monomial, pow_succ]

lemma q35 (j : Fin 2) (d : ℕ) : (tzI j ^ d : reesAlgebra I₀) ∈ reesPiece I₀ d :=
  fun i hi => by rw [q34, Polynomial.coeff_monomial]; exact if_neg hi.symm

lemma q36 {I : Ideal A₀} (f : reesAlgebra I) {a : A₀} (ha : IsUnit a) :
    IsUnit (q26 f a) :=
  ha.map (q26 f)

lemma q37 (j : Fin 2) (sub : Subring (HomogeneousLocalization.Away (reesPiece I₀) (tzI j)))
    (himg_A : ∀ a : A₀, q26 (tzI j) a ∈ sub)
    (himg_other : q27 (tzI j) 1 (zA (Equiv.swap (0 : Fin 2) 1 j))
      (by rw [pow_one]; exact q9 _) (q35 j 1) ∈ sub)
    (n : ℕ) (a : A₀) (ha : a ∈ I₀ ^ n) :
    q27 (tzI j) n a ha (q35 j n) ∈ sub := by
  induction n generalizing a with
  | zero =>
    rw [q33 (tzI j) a ha (q35 j 0)]
    exact himg_A a
  | succ n ih =>
    have hstep : ∀ x : A₀, x ∈ I₀ ^ n * I₀ →
        ∃ (hm : x ∈ I₀ ^ (n + 1)),
          q27 (tzI j) (n + 1) x hm (q35 j (n + 1)) ∈ sub := by
      intro x hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro b hb c hc
        refine ⟨by rw [pow_succ]; exact Ideal.mul_mem_mul hb hc, ?_⟩
        rw [q28 (tzI j) n 1 b c hb (by rw [pow_one]; exact hc)
          (q35 j n) (q35 j 1) (q35 j (n + 1))]
        refine sub.mul_mem (ih b hb) ?_
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
        · rintro q (rfl | rfl)
          · by_cases hq : j = 0
            · convert sub.one_mem using 1
              exact q32 (tzI j) xA
                (by rw [pow_one]; exact Ideal.subset_span (by simp))
                (q35 j 1) (by simp [tzI, hq, xA])
            · have hj1 : j = 1 := by omega
              convert himg_other using 2
              simp [hj1, xA]
          · by_cases hq : j = 1
            · convert sub.one_mem using 1
              exact q32 (tzI j) yA
                (by rw [pow_one]; exact Ideal.subset_span (by simp))
                (q35 j 1) (by simp [tzI, hq, yA])
            · have hj0 : j = 0 := by omega
              convert himg_other using 2
              simp [hj0, yA]
        · convert sub.zero_mem using 1
          exact q31 (tzI j) 1 (q35 j 1)
        · intro c₁ c₂ hc₁m hc₂m hc₁ hc₂
          rw [q29 (tzI j) 1 c₁ c₂ (by rw [pow_one]; exact hc₁m)
            (by rw [pow_one]; exact hc₂m) (q35 j 1)]
          exact sub.add_mem hc₁ hc₂
        · intro r c₁ hc₁m hc₁
          rw [q30 (tzI j) r c₁ hc₁m (q35 j 1)]
          exact sub.mul_mem (himg_A r) hc₁
      · rintro a₁ a₂ ⟨ha₁m, ha₁'⟩ ⟨ha₂m, ha₂'⟩
        refine ⟨Submodule.add_mem _ ha₁m ha₂m, ?_⟩
        rw [q29 (tzI j) (n + 1) a₁ a₂ ha₁m ha₂m (q35 j (n + 1))]
        exact sub.add_mem ha₁' ha₂'
    obtain ⟨_, hres⟩ := hstep a (by rw [← pow_succ]; exact ha)
    exact hres

def q38 : A₀ →+* FractionRing R₀ := IsLocalization.lift (M := m₀.primeCompl)
  (g := algebraMap R₀ (FractionRing R₀)) fun s =>
    IsUnit.mk0 _ (fun h => by
      have hs0 : s.1 = 0 := IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h)
      exact s.2 (hs0 ▸ m₀.zero_mem))

def q39 (j : Fin 2) : A₀[X] →+* FractionRing R₀ :=
  Polynomial.eval₂RingHom q38 ((algebraMap R₀ (FractionRing R₀) (z₀ j))⁻¹)

def q40 (j : Fin 2) : reesAlgebra I₀ →+* FractionRing R₀ :=
  (q39 j).comp (reesAlgebra I₀).val

lemma q41 (j : Fin 2) : q40 j (tzI j) = 1 := by
  change q39 j (Polynomial.monomial 1 (zA j)) = 1
  rw [q39, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, pow_one]
  simp only [zA, q38, IsLocalization.lift_eq]
  refine mul_inv_cancel₀ fun h => q16 j ?_
  have : z₀ j = 0 := IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h)
  simp [zA, this]

lemma q42 (j : Fin 2) (s : Submonoid.powers (tzI j)) : IsUnit (q40 j s.1) := by
  rcases s with ⟨_, n, rfl⟩
  rw [map_pow, q41 j, one_pow]
  exact isUnit_one

def q43 (j : Fin 2) : Localization (Submonoid.powers (tzI j)) →+* FractionRing R₀ :=
  IsLocalization.lift (q42 j)

def q44 (j : Fin 2) : HomogeneousLocalization.Away (reesPiece I₀) (tzI j) →+* FractionRing R₀ :=
  (q43 j).comp (q17 (reesPiece I₀) (Submonoid.powers (tzI j)))

lemma q45 (j : Fin 2) (a : A₀) : q44 j (q26 (tzI j) a) = q38 a := by
  rw [q44, RingHom.coe_comp, Function.comp_apply, q26, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk]
  change q43 j (HomogeneousLocalization.val (q24 (tzI j) a)) = q38 a
  rw [q25, q43, IsLocalization.lift_eq]
  change q39 j (Polynomial.C a) = q38 a
  exact Polynomial.eval₂_C _ _

def I_u (j : Fin 2) : HomogeneousLocalization.Away (reesPiece I₀) (tzI j) :=
  HomogeneousLocalization.mk ⟨1, ⟨tzI (Equiv.swap (0 : Fin 2) 1 j), q22 _⟩,
    ⟨tzI j, q22 j⟩, ⟨1, pow_one _⟩⟩

lemma q46 (j : Fin 2) :
    q44 j (I_u j) =
      algebraMap R₀ (FractionRing R₀) (z₀ (Equiv.swap (0 : Fin 2) 1 j)) /
        algebraMap R₀ (FractionRing R₀) (z₀ j) := by
  rw [q44, RingHom.coe_comp, Function.comp_apply]
  change q43 j (HomogeneousLocalization.val (I_u j)) = _
  rw [I_u, HomogeneousLocalization.val_mk, Localization.mk_eq_mk', q43,
    IsLocalization.lift_mk']
  change q39 j (tzI (Equiv.swap (0 : Fin 2) 1 j)).1 *
    (((q42 j ⟨tzI j, ⟨1, pow_one _⟩⟩).unit⁻¹ : _)) = _
  have htz_unit_1 : (q42 j ⟨tzI j, ⟨1, pow_one _⟩⟩).unit = 1 := by
    ext; exact q41 j
  rw [htz_unit_1, inv_one, Units.val_one, mul_one]
  change q39 j (Polynomial.monomial 1 (zA (Equiv.swap (0 : Fin 2) 1 j))) = _
  rw [q39, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, pow_one]
  simp only [zA, q38, IsLocalization.lift_eq, div_eq_mul_inv]

def q47 (j : Fin 2) : R₀ →+* R₀ := MvPolynomial.eval₂Hom (algebraMap ℚ R₀)
  (fun i => if i = j then MvPolynomial.X j else MvPolynomial.X j * MvPolynomial.X (Equiv.swap (0 : Fin 2) 1 j))

def q48 (j : Fin 2) : R₀ →+* FractionRing R₀ := MvPolynomial.eval₂Hom
  ((algebraMap R₀ (FractionRing R₀)).comp (algebraMap ℚ R₀))
  (fun i => if i = j then algebraMap R₀ (FractionRing R₀) (z₀ j)
    else algebraMap R₀ (FractionRing R₀) (z₀ (Equiv.swap (0 : Fin 2) 1 j)) /
      algebraMap R₀ (FractionRing R₀) (z₀ j))

lemma q49 (j : Fin 2) : algebraMap R₀ (FractionRing R₀) (z₀ j) ≠ 0 := by
  intro h
  have : z₀ j = 0 := IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h)
  exact q16 j (by simp [zA, this])

lemma q50 (j : Fin 2) : (q48 j).comp (q47 j) = algebraMap R₀ (FractionRing R₀) := by
  let k : Fin 2 := Equiv.swap (0 : Fin 2) 1 j
  have hkj : k ≠ j := by fin_cases j <;> decide
  have hjk : ∀ i : Fin 2, i = j ∨ i = k := by fin_cases j <;> intro i <;> fin_cases i <;> simp [k]
  apply MvPolynomial.ringHom_ext'
  · ext q; simp [q47, q48]
  · intro i
    simp only [RingHom.coe_comp, Function.comp_apply, q47, MvPolynomial.eval₂Hom_X']
    split_ifs with hij
    · simp [q48, hij, z₀]
    · have hik : i = k := (hjk i).resolve_left hij
      have hkj' : Equiv.swap (0 : Fin 2) 1 j ≠ j := hkj
      simp only [map_mul, q48, MvPolynomial.eval₂Hom_X', ite_true, if_neg hkj']
      rw [mul_div_cancel₀ _ (q49 j), z₀, hik]

lemma q51 (j : Fin 2) : Function.Injective (q47 j) := by
  have hcomp : Function.Injective ((q48 j).comp (q47 j)) :=
    q50 j ▸ IsFractionRing.injective R₀ (FractionRing R₀)
  exact Function.Injective.of_comp (f := q48 j) hcomp

def q52 (j : Fin 2) : FractionRing R₀ →+* FractionRing R₀ :=
  IsFractionRing.lift (g := (algebraMap R₀ (FractionRing R₀)).comp (q47 j))
    ((IsFractionRing.injective R₀ (FractionRing R₀)).comp (q51 j))

lemma q53 (j : Fin 2) : (q52 j).comp (q48 j) = algebraMap R₀ (FractionRing R₀) := by
  let k : Fin 2 := Equiv.swap (0 : Fin 2) 1 j
  have hkj : k ≠ j := by fin_cases j <;> decide
  have hjk : ∀ i : Fin 2, i = j ∨ i = k := by fin_cases j <;> intro i <;> fin_cases i <;> simp [k]
  apply MvPolynomial.ringHom_ext'
  · ext q; simp [q48, q52]
  · intro i
    simp only [RingHom.coe_comp, Function.comp_apply, q48, MvPolynomial.eval₂Hom_X']
    split_ifs with hij
    · simp [q52, q47, z₀, hij]
    · have hik : i = k := (hjk i).resolve_left hij
      have hkj' : Equiv.swap (0 : Fin 2) 1 j ≠ j := hkj
      simp only [map_div₀, q52, IsFractionRing.lift_algebraMap, RingHom.coe_comp,
        Function.comp_apply, q47, z₀, MvPolynomial.eval₂Hom_X', if_true, if_neg hkj', map_mul]
      have hzx : algebraMap R₀ (FractionRing R₀) (MvPolynomial.X j) ≠ 0 := q49 j
      rw [mul_div_cancel_left₀ _ hzx, hik]

lemma q54 (j : Fin 2) : Function.Injective (q48 j) := by
  have hcomp : Function.Injective ((q52 j).comp (q48 j)) :=
    q53 j ▸ IsFractionRing.injective R₀ (FractionRing R₀)
  exact Function.Injective.of_comp (f := q52 j) hcomp

def I_S (j : Fin 2) : Submonoid R₀ := Submonoid.map (q47 j) m₀.primeCompl

lemma q55 (j : Fin 2) : I_S j ≤ nonZeroDivisors R₀ := by
  rintro _ ⟨s, hs, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero fun h => ?_
  apply hs
  have hs0 : s = 0 := q51 j (h.trans (map_zero (q47 j)).symm)
  rw [hs0]
  exact m₀.zero_mem

lemma q56 (j : Fin 2) :
    IsDomain (HomogeneousLocalization.Away (reesPiece I₀) (tzI j)) ∧
      UniqueFactorizationMonoid (HomogeneousLocalization.Away (reesPiece I₀) (tzI j)) := by
  let k : Fin 2 := Equiv.swap (0 : Fin 2) 1 j
  have hkj : k ≠ j := by fin_cases j <;> decide
  have hjk : ∀ i : Fin 2, i = j ∨ i = k := by fin_cases j <;> intro i <;> fin_cases i <;> simp [k]
  let α := q47 j
  let γ := q48 j
  have hα_inj := q51 j
  have hγ_inj := q54 j
  let S := I_S j
  let u : HomogeneousLocalization.Away (reesPiece I₀) (tzI j) := I_u j
  let Φ₀ : R₀ →+* HomogeneousLocalization.Away (reesPiece I₀) (tzI j) :=
    MvPolynomial.eval₂Hom ((q26 (tzI j)).comp (algebraMap ℚ A₀))
      (fun i => if i = j then q26 (tzI j) (zA j) else u)
  have hΦ₀α : Φ₀.comp α = (q26 (tzI j)).comp (algebraMap R₀ A₀) := by
    apply MvPolynomial.ringHom_ext'
    · ext q
      simp only [RingHom.coe_comp, Function.comp_apply, Φ₀, α, q47, MvPolynomial.eval₂Hom_C,
        MvPolynomial.algebraMap_eq]
      rw [IsScalarTower.algebraMap_apply ℚ R₀ A₀ q]
      rfl
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, α, q47, MvPolynomial.eval₂Hom_X']
      split_ifs with hij
      · simp [Φ₀, hij, zA, z₀]
      · have hik : i = k := (hjk i).resolve_left hij
        have hkj' : Equiv.swap (0 : Fin 2) 1 j ≠ j := hkj
        simp only [map_mul, Φ₀, MvPolynomial.eval₂Hom_X', if_true, if_neg hkj']
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mul]
        change (q24 (tzI j) (zA j)).val * u.val = (q24 (tzI j) (zA i)).val
        have hu_mem : tzI j ∈ Submonoid.powers (tzI j) := ⟨1, pow_one _⟩
        have hu : u.val = IsLocalization.mk' (Localization (Submonoid.powers (tzI j)))
            (tzI k) ⟨tzI j, hu_mem⟩ := by
          dsimp only [u, I_u]
          rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
        obtain ⟨v, hv⟩ := IsLocalization.map_units (Localization (Submonoid.powers (tzI j)))
          ⟨tzI j, hu_mem⟩
        have hmul_eq : (q24 (tzI j) (zA j)).val * u.val * (v : _) =
            (q24 (tzI j) (zA i)).val * (v : _) := by
          rw [q25, q25, hu, hv, mul_assoc, IsLocalization.mk'_spec,
            ← map_mul, ← map_mul]
          congr 1; apply Subtype.ext
          change (q23 (zA j)).1.1 * (tzI k).1 = (q23 (zA i)).1.1 * (tzI j).1
          simp [q23, tzI, hik, Polynomial.C_mul_monomial, mul_comm]
        calc (q24 (tzI j) (zA j)).val * u.val
            = (q24 (tzI j) (zA j)).val * u.val * ↑v * ↑(v⁻¹) := by
              rw [mul_assoc, Units.mul_inv, mul_one]
          _ = (q24 (tzI j) (zA i)).val * ↑v * ↑(v⁻¹) := by
              rw [hmul_eq]
          _ = (q24 (tzI j) (zA i)).val := by
              rw [mul_assoc, Units.mul_inv, mul_one]
  have hS_unit : ∀ s : S, IsUnit (Φ₀ s.1) := by
    rintro ⟨_, s, hs, rfl⟩
    change IsUnit ((Φ₀.comp α) s)
    rw [hΦ₀α]
    exact q36 _ (IsLocalization.map_units A₀ ⟨s, hs⟩)
  let Φ : Localization S →+* HomogeneousLocalization.Away (reesPiece I₀) (tzI j) :=
    IsLocalization.lift hS_unit
  have hΦ_surj : Function.Surjective Φ := by
    have himg_A : ∀ a : A₀, q26 (tzI j) a ∈ Φ.range := by
      intro a
      obtain ⟨⟨r, ⟨s, hs⟩⟩, ha⟩ := IsLocalization.mk'_surjective m₀.primeCompl a
      refine ⟨IsLocalization.mk' (M := S) (Localization S) (α r) ⟨α s, s, hs, rfl⟩, ?_⟩
      obtain ⟨v, hv⟩ := q36 (tzI j) (IsLocalization.map_units A₀ ⟨s, hs⟩)
      have hs_eq : Φ (algebraMap R₀ (Localization S) (α s)) =
          q26 (tzI j) (algebraMap R₀ A₀ s) := by
        rw [IsLocalization.lift_eq]
        exact RingHom.congr_fun hΦ₀α s
      have hr_eq : Φ (algebraMap R₀ (Localization S) (α r)) =
          q26 (tzI j) (algebraMap R₀ A₀ r) := by
        rw [IsLocalization.lift_eq]
        exact RingHom.congr_fun hΦ₀α r
      have hmul_eq : Φ (IsLocalization.mk' (M := S) (Localization S) (α r) ⟨α s, s, hs, rfl⟩) * ↑v =
          q26 (tzI j) a * ↑v := by
        rw [← ha, hv, ← hs_eq, ← map_mul, IsLocalization.mk'_spec, hr_eq, hs_eq, ← map_mul,
          IsLocalization.mk'_spec]
      exact (Units.mul_inv_cancel_right (Φ _) v).symm.trans
        ((congr_arg (· * (↑(v⁻¹) : HomogeneousLocalization.Away (reesPiece I₀) (tzI j)))
          hmul_eq).trans (Units.mul_inv_cancel_right _ v))
    have hpow_ne : ∀ d : ℕ, (zA j) ^ d ≠ 0 := fun d => pow_ne_zero d (q16 j)
    have himg_other : q27 (tzI j) 1 (zA (Equiv.swap (0 : Fin 2) 1 j))
        (by rw [pow_one]; exact q9 _) (q35 j 1) ∈ Φ.range := by
      refine ⟨algebraMap R₀ (Localization S) (MvPolynomial.X k), ?_⟩
      rw [IsLocalization.lift_eq]
      simp only [Φ₀, MvPolynomial.eval₂Hom_X', hkj, ↓reduceIte]
      apply HomogeneousLocalization.val_injective
      simp [q27, HomogeneousLocalization.val_mk, u, I_u, tzI]
    intro z
    obtain ⟨⟨n, ⟨f, hf⟩, ⟨g, hg⟩, ⟨d, hd⟩⟩, hz⟩ := HomogeneousLocalization.mk_surjective z
    have hd_eq : d = n := by
      by_contra hdn
      have h0 : g.val.coeff d = 0 := hg d hdn
      have hgd : (g : reesAlgebra I₀) = tzI j ^ d := hd.symm
      rw [hgd, q34, Polynomial.coeff_monomial, if_pos rfl] at h0
      exact hpow_ne d h0
    have hf_eq : f = ⟨Polynomial.monomial n (f.val.coeff n),
        reesAlgebra.monomial_mem.mpr (f.2 n)⟩ := by
      apply Subtype.ext
      ext i
      rw [Polynomial.coeff_monomial]
      split_ifs with hin
      · subst hin; rfl
      · exact hf i (Ne.symm hin)
    have hg_eq : g = tzI j ^ n := hd_eq ▸ hd.symm
    have heq_mk : z = q27 (tzI j) n (f.val.coeff n) (f.2 n) (q35 j n) := by
      rw [← hz]
      apply HomogeneousLocalization.val_injective
      simp only [q27, HomogeneousLocalization.val_mk, Localization.mk_eq_mk',
        IsLocalization.mk'_eq_iff_eq]
      conv_lhs => rw [hf_eq]
      conv_rhs => rw [hg_eq]
    rw [heq_mk]
    exact q37 j Φ.range himg_A himg_other n (f.val.coeff n) (f.2 n)
  have hΦ_inj : Function.Injective Φ := by
    let ψ := q44 j
    have hcomp : (ψ.comp Φ).comp (algebraMap R₀ (Localization S)) = γ := by
      apply MvPolynomial.ringHom_ext'
      · ext q
        simp only [RingHom.coe_comp, Function.comp_apply, ψ, γ, q48, Φ, IsLocalization.lift_eq,
          Φ₀, MvPolynomial.eval₂Hom_C, MvPolynomial.algebraMap_eq]
        rw [q45, IsScalarTower.algebraMap_apply ℚ R₀ A₀ q, q38,
          IsLocalization.lift_eq]
        rfl
      · intro i
        simp only [RingHom.coe_comp, Function.comp_apply, ψ, γ, q48, MvPolynomial.eval₂Hom_X',
          Φ, IsLocalization.lift_eq, Φ₀]
        split_ifs with hij
        · rw [q45, zA, q38]
          exact IsLocalization.lift_eq _ _
        · dsimp only [u]
          rw [q46]
    intro x y hxy
    obtain ⟨⟨rx, ⟨sx, hsx⟩⟩, rfl⟩ := IsLocalization.mk'_surjective S x
    obtain ⟨⟨ry, ⟨sy, hsy⟩⟩, rfl⟩ := IsLocalization.mk'_surjective S y
    have hxy' : (ψ.comp Φ) (IsLocalization.mk' (Localization S) rx ⟨sx, hsx⟩) =
        (ψ.comp Φ) (IsLocalization.mk' (Localization S) ry ⟨sy, hsy⟩) :=
      congr_arg ψ hxy
    have hmul := congr_arg (· * (ψ.comp Φ) (algebraMap R₀ (Localization S) sx) *
        (ψ.comp Φ) (algebraMap R₀ (Localization S) sy)) hxy'
    have h1 : ∀ (r s : R₀) (hs : s ∈ S),
        (ψ.comp Φ) (IsLocalization.mk' (Localization S) r ⟨s, hs⟩) *
          (ψ.comp Φ) (algebraMap R₀ (Localization S) s) = γ r := by
      intro r s hs
      rw [← map_mul, IsLocalization.mk'_spec]
      exact RingHom.congr_fun hcomp r
    have hγx : (ψ.comp Φ) (algebraMap R₀ (Localization S) sx) = γ sx :=
      RingHom.congr_fun hcomp sx
    have hγy : (ψ.comp Φ) (algebraMap R₀ (Localization S) sy) = γ sy :=
      RingHom.congr_fun hcomp sy
    have heq_γ : γ (rx * sy) = γ (ry * sx) := by
      simp only [map_mul]
      calc γ rx * γ sy
          = (ψ.comp Φ) (IsLocalization.mk' (Localization S) rx ⟨sx, hsx⟩) *
              (ψ.comp Φ) (algebraMap R₀ (Localization S) sx) *
              (ψ.comp Φ) (algebraMap R₀ (Localization S) sy) := by
            rw [h1 rx sx hsx, hγy]
        _ = (ψ.comp Φ) (IsLocalization.mk' (Localization S) ry ⟨sy, hsy⟩) *
              (ψ.comp Φ) (algebraMap R₀ (Localization S) sy) *
              (ψ.comp Φ) (algebraMap R₀ (Localization S) sx) := by
            rw [hmul]; ring
        _ = γ ry * γ sx := by
            rw [h1 ry sy hsy, hγx]
    have heq_R : rx * sy = ry * sx := hγ_inj heq_γ
    rw [IsLocalization.mk'_eq_iff_eq]
    congr 1; dsimp only
    rw [mul_comm sy rx, heq_R, mul_comm ry sx]
  let e : Localization S ≃+* HomogeneousLocalization.Away (reesPiece I₀) (tzI j) :=
    RingEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  have : IsDomain (Localization S) := IsLocalization.isDomain_localization (q55 j)
  have hufm_S : UniqueFactorizationMonoid (Localization S) :=
    UniqueFactorizationMonoid.of_isLocalization S (Localization S)
  exact ⟨e.symm.injective.isDomain _, e.toMulEquiv.uniqueFactorizationMonoid hufm_S⟩

lemma q57 (p : AlgebraicGeometry.Proj (reesPiece I₀)) :
    UniqueFactorizationMonoid ((AlgebraicGeometry.Proj (reesPiece I₀)).presheaf.stalk p) := by
  have hex : ∃ j : Fin 2, (tzI j : reesAlgebra I₀) ∉ p.asHomogeneousIdeal := by
    by_contra h
    push Not at h
    refine p.not_irrelevant_le fun f hf => ?_
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hf
    have hf0 : f.val.coeff 0 = 0 := by
      have hf' : (GradedRing.proj (reesPiece I₀) 0 f).val.coeff 0 = 0 := by
        rw [hf]; rfl
      rw [GradedRing.proj_apply] at hf'
      change (DirectSum.decompose (reesPiece I₀) f 0 : reesAlgebra I₀).val.coeff 0 = 0 at hf'
      change ((∑ n ∈ f.val.support, DirectSum.of (fun i => ↥(reesPiece I₀ i)) n
        ⟨⟨Polynomial.monomial n (f.val.coeff n), reesAlgebra.monomial_mem.mpr (f.2 n)⟩,
          fun i hi => by simp [Polynomial.coeff_monomial, hi.symm]⟩) 0 : reesAlgebra I₀).val.coeff 0 = 0 at hf'
      rw [DFinsupp.finsetSum_apply] at hf'
      by_cases h0s : 0 ∈ f.val.support
      · rw [Finset.sum_eq_single 0 (fun m _ hm => by simp [DirectSum.of_eq_of_ne m 0 _ hm.symm])
          (fun h => absurd h0s h), DirectSum.of_eq_same] at hf'
        simpa [Polynomial.coeff_monomial] using hf'
      · exact Polynomial.notMem_support_iff.mp h0s
    have hf_sum : f = ∑ n ∈ f.val.support,
        ⟨Polynomial.monomial n (f.val.coeff n), reesAlgebra.monomial_mem.mpr (f.2 n)⟩ := by
      apply Subtype.ext
      push_cast
      exact f.val.as_sum_support
    rw [hf_sum]
    refine p.asHomogeneousIdeal.toIdeal.sum_mem fun n hn => ?_
    have hn0 : n ≠ 0 := fun h0 => Polynomial.mem_support_iff.mp hn (h0 ▸ hf0)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hdeg1 : ∀ (c : A₀) (hc : c ∈ I₀), (⟨Polynomial.monomial 1 c,
        reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact hc)⟩ :
        reesAlgebra I₀) ∈ p.asHomogeneousIdeal.toIdeal := by
      intro c hc
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
      · rintro q (rfl | rfl)
        · exact h 0
        · exact h 1
      · convert p.asHomogeneousIdeal.toIdeal.zero_mem
        simp
      · intro c₁ c₂ hc₁m hc₂m hc₁ hc₂
        have hadd : (⟨Polynomial.monomial 1 (c₁ + c₂),
            reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact I₀.add_mem hc₁m hc₂m)⟩ :
            reesAlgebra I₀) =
            ⟨Polynomial.monomial 1 c₁, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact hc₁m)⟩ +
            ⟨Polynomial.monomial 1 c₂, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact hc₂m)⟩ := by
          apply Subtype.ext
          change Polynomial.monomial 1 (c₁ + c₂) = Polynomial.monomial 1 c₁ + Polynomial.monomial 1 c₂
          simp [map_add]
        exact hadd ▸ p.asHomogeneousIdeal.toIdeal.add_mem hc₁ hc₂
      · intro r c₁ hc₁m hc₁
        have hmul : (⟨Polynomial.monomial 1 (r • c₁),
            reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact I₀.smul_mem r hc₁m)⟩ :
            reesAlgebra I₀) =
            algebraMap A₀ (reesAlgebra I₀) r *
            ⟨Polynomial.monomial 1 c₁, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact hc₁m)⟩ := by
          apply Subtype.ext
          simp [Polynomial.C_mul_monomial, smul_eq_mul]
        exact hmul ▸ Ideal.mul_mem_left _ _ hc₁
    have hmem_deg : ∀ a : A₀, a ∈ I₀ ^ m * I₀ →
        ∃ (hm : a ∈ I₀ ^ (m + 1)),
          (⟨Polynomial.monomial (m + 1) a, reesAlgebra.monomial_mem.mpr hm⟩ :
            reesAlgebra I₀) ∈ p.asHomogeneousIdeal.toIdeal := by
      intro a ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro b hb c hc
        refine ⟨by rw [pow_succ]; exact Ideal.mul_mem_mul hb hc, ?_⟩
        have heq : (⟨Polynomial.monomial (m + 1) (b * c),
            reesAlgebra.monomial_mem.mpr (by rw [pow_succ]; exact Ideal.mul_mem_mul hb hc)⟩ :
            reesAlgebra I₀) =
            ⟨Polynomial.monomial m b, reesAlgebra.monomial_mem.mpr hb⟩ *
            ⟨Polynomial.monomial 1 c, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact hc)⟩ := by
          apply Subtype.ext
          simp [Polynomial.monomial_mul_monomial]
        rw [heq]
        exact Ideal.mul_mem_left _ _ (hdeg1 c hc)
      · rintro a₁ a₂ ⟨ha₁m, ha₁'⟩ ⟨ha₂m, ha₂'⟩
        refine ⟨Submodule.add_mem _ ha₁m ha₂m, ?_⟩
        have hadd : (⟨Polynomial.monomial (m + 1) (a₁ + a₂),
            reesAlgebra.monomial_mem.mpr (Submodule.add_mem _ ha₁m ha₂m)⟩ :
            reesAlgebra I₀) =
            ⟨Polynomial.monomial (m + 1) a₁, reesAlgebra.monomial_mem.mpr ha₁m⟩ +
            ⟨Polynomial.monomial (m + 1) a₂, reesAlgebra.monomial_mem.mpr ha₂m⟩ := by
          apply Subtype.ext
          change Polynomial.monomial (m + 1) (a₁ + a₂) =
            Polynomial.monomial (m + 1) a₁ + Polynomial.monomial (m + 1) a₂
          simp [map_add]
        exact hadd ▸ p.asHomogeneousIdeal.toIdeal.add_mem ha₁' ha₂'
    obtain ⟨_, hres⟩ := hmem_deg (f.val.coeff (m + 1)) (by rw [← pow_succ]; exact f.2 (m + 1))
    exact hres
  obtain ⟨j, hj⟩ := hex
  have hp : p ∈ ProjectiveSpectrum.basicOpen (reesPiece I₀) (tzI j) :=
    (ProjectiveSpectrum.mem_basicOpen _ _ _).mpr hj
  have : (p : ProjectiveSpectrum (reesPiece I₀)).asHomogeneousIdeal.toIdeal.IsPrime :=
    ProjectiveSpectrum.isPrime p
  have hmem : (tzI j : reesAlgebra I₀) ∈ (p : ProjectiveSpectrum (reesPiece I₀)).asHomogeneousIdeal.toIdeal.primeCompl := hj
  have hufm_at : UniqueFactorizationMonoid
      (HomogeneousLocalization.AtPrime (reesPiece I₀) p.asHomogeneousIdeal.toIdeal) := by
    let : Algebra (HomogeneousLocalization.Away (reesPiece I₀) (tzI j))
        (HomogeneousLocalization.AtPrime (reesPiece I₀) p.asHomogeneousIdeal.toIdeal) :=
      (HomogeneousLocalization.mapId (reesPiece I₀) (Submonoid.powers_le.mpr hmem)).toAlgebra
    have hloc := ProjectiveSpectrum.Proj.isLocalization_atPrime (reesPiece I₀) (tzI j) ⟨p, hp⟩
      (q22 j) Nat.one_pos
    have : ((ProjectiveSpectrum.Proj.toSpec (reesPiece I₀) (tzI j)).base ⟨p, hp⟩).asIdeal.IsPrime :=
      PrimeSpectrum.isPrime _
    have : IsLocalization
        ((ProjectiveSpectrum.Proj.toSpec (reesPiece I₀) (tzI j)).base ⟨p, hp⟩).asIdeal.primeCompl
        (HomogeneousLocalization.AtPrime (reesPiece I₀) p.asHomogeneousIdeal.toIdeal) := hloc
    have : IsDomain (HomogeneousLocalization.Away (reesPiece I₀) (tzI j)) := (q56 j).1
    have : UniqueFactorizationMonoid (HomogeneousLocalization.Away (reesPiece I₀) (tzI j)) :=
      (q56 j).2
    exact UniqueFactorizationMonoid.of_isLocalization
      ((ProjectiveSpectrum.Proj.toSpec (reesPiece I₀) (tzI j)).base ⟨p, hp⟩).asIdeal.primeCompl
      (HomogeneousLocalization.AtPrime (reesPiece I₀) p.asHomogeneousIdeal.toIdeal)
  exact (Proj.stalkIso' (reesPiece I₀) p).symm.toMulEquiv.uniqueFactorizationMonoid hufm_at

def q58 : reesAlgebra J₀ :=
  ⟨Polynomial.monomial 1 xA, reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact Ideal.subset_span (by simp))⟩

def q59 : reesAlgebra J₀ :=
  ⟨Polynomial.monomial 1 (yA ^ 2), reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact Ideal.subset_span (by simp))⟩

lemma q60 : q58 ∈ reesPiece J₀ 1 := fun i hi => by
  simp [q58, Polynomial.coeff_monomial, hi.symm]

lemma q61 : q59 ∈ reesPiece J₀ 1 := fun i hi => by
  simp [q59, Polynomial.coeff_monomial, hi.symm]

def q62 : Subring R₀ where
  carrier := {f : R₀ | ∀ d ∈ f.support, Even (d 0 + d 1)}
  zero_mem' d hd := by simp at hd
  one_mem' d hd := by
    rw [MvPolynomial.support_one] at hd
    simp only [Finset.mem_singleton] at hd
    subst hd
    simp
  add_mem' {a b} ha hb d hd := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
    · exact ha d h
    · exact hb d h
  neg_mem' {a} ha d hd := by
    rw [MvPolynomial.support_neg] at hd
    exact ha d hd
  mul_mem' {a b} ha hb d hd := by
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hd)
    simpa [add_add_add_comm] using (ha d₁ hd₁).add (hb d₂ hd₂)

def q63 : R₀ →+* R₀ := MvPolynomial.eval₂Hom (algebraMap ℚ R₀) ![X₀ ^ 2, X₀ * Y₀]

lemma q64 : (MvPolynomial.eval (0 : Fin 2 → ℚ)).comp q63 = MvPolynomial.eval 0 := by
  apply MvPolynomial.ringHom_ext'
  · ext q; simp [q63]
  · intro i; fin_cases i <;> simp [q63, X₀, Y₀]

lemma q65 : ∀ s ∈ m₀.primeCompl, q63 s ∈ m₀.primeCompl := by
  intro s hs hmem
  apply hs
  change MvPolynomial.eval 0 s = 0
  rw [← RingHom.congr_fun q64 s]
  exact hmem

def q66 : A₀ →+* A₀ := IsLocalization.lift (M := m₀.primeCompl) (S := A₀)
  (g := (algebraMap R₀ A₀).comp q63) fun s =>
    IsLocalization.map_units A₀ ⟨q63 s.1, q65 s.1 s.2⟩

lemma q67 : ∀ s : m₀.primeCompl, IsUnit (algebraMap R₀ (FractionRing R₀) s.1) := fun s =>
  IsUnit.mk0 _ fun h =>
    s.2 ((IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h)) ▸ m₀.zero_mem)

def q68 : A₀ →+* FractionRing R₀ := IsLocalization.lift (M := m₀.primeCompl) (S := A₀)
  (g := algebraMap R₀ (FractionRing R₀)) q67

lemma q69 : Function.Injective q68 := by
  intro a b hab
  obtain ⟨⟨ra, ⟨sa, hsa⟩⟩, rfl⟩ := IsLocalization.mk'_surjective m₀.primeCompl a
  obtain ⟨⟨rb, ⟨sb, hsb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective m₀.primeCompl b
  have hmul : algebraMap R₀ (FractionRing R₀) (ra * sb) =
      algebraMap R₀ (FractionRing R₀) (rb * sa) := by
    have ha' := congr_arg (· * algebraMap R₀ (FractionRing R₀) sa *
      algebraMap R₀ (FractionRing R₀) sb) hab
    have h1 : ∀ (r s : R₀) (hs : s ∈ m₀.primeCompl),
        q68 (IsLocalization.mk' A₀ r ⟨s, hs⟩) * algebraMap R₀ (FractionRing R₀) s =
          algebraMap R₀ (FractionRing R₀) r := fun r s hs => by
      rw [q68, ← IsLocalization.lift_eq (M := m₀.primeCompl) (S := A₀)
        (g := algebraMap R₀ (FractionRing R₀)) q67 s,
        ← map_mul, IsLocalization.mk'_spec]
      exact IsLocalization.lift_eq _ _
    simp only [map_mul]
    calc algebraMap R₀ (FractionRing R₀) ra * algebraMap R₀ (FractionRing R₀) sb
        = q68 (IsLocalization.mk' A₀ ra ⟨sa, hsa⟩) *
            algebraMap R₀ (FractionRing R₀) sa * algebraMap R₀ (FractionRing R₀) sb := by
          rw [h1 ra sa hsa]
      _ = q68 (IsLocalization.mk' A₀ rb ⟨sb, hsb⟩) *
            algebraMap R₀ (FractionRing R₀) sb * algebraMap R₀ (FractionRing R₀) sa := by
          rw [ha']; ring
      _ = algebraMap R₀ (FractionRing R₀) rb * algebraMap R₀ (FractionRing R₀) sa := by
          rw [h1 rb sb hsb]
  have heq : ra * sb = rb * sa := IsFractionRing.injective R₀ (FractionRing R₀) hmul
  rw [IsLocalization.mk'_eq_iff_eq, mul_comm sb ra, heq, mul_comm rb sa]

lemma q70 : algebraMap R₀ (FractionRing R₀) X₀ ≠ 0 := by
  intro h
  have : X₀ = 0 := IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h)
  have hc := congr_arg (fun p : R₀ => p.coeff (Finsupp.single 0 1)) this
  simp [X₀, MvPolynomial.coeff_X] at hc

def q71 : A₀[X] →+* FractionRing R₀ :=
  Polynomial.eval₂RingHom (q68.comp q66) ((algebraMap R₀ (FractionRing R₀) X₀ ^ 2)⁻¹)

def q72 : reesAlgebra J₀ →+* FractionRing R₀ :=
  q71.comp (reesAlgebra J₀).val

lemma q73 : ∀ s : Submonoid.powers q58, IsUnit (q72 s.1) := by
  rintro ⟨_, n, rfl⟩
  have h1 : q72 q58 = 1 := by
    change q71 (Polynomial.monomial 1 xA) = 1
    rw [q71, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, pow_one]
    simp only [RingHom.coe_comp, Function.comp_apply, xA, zA, z₀, q66, IsLocalization.lift_eq,
      q68, q63, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, map_pow]
    exact mul_inv_cancel₀ (pow_ne_zero 2 q70)
  rw [map_pow, h1, one_pow]
  exact isUnit_one

def q74 : Localization (Submonoid.powers q58) →+* FractionRing R₀ :=
  IsLocalization.lift q73

def q75 : HomogeneousLocalization.Away (reesPiece J₀) q58 →+* FractionRing R₀ :=
  q74.comp (q17 (reesPiece J₀) (Submonoid.powers q58))

lemma q76 (d : ℕ) : (q58 ^ d : reesAlgebra J₀).val = Polynomial.monomial d (xA ^ d) := by
  induction d with
  | zero => simp [Polynomial.monomial_zero_left]
  | succ d hd =>
    rw [pow_succ, Subalgebra.coe_mul, hd, q58, Polynomial.monomial_mul_monomial, pow_succ]

lemma q77 (d : ℕ) : (q58 ^ d : reesAlgebra J₀) ∈ reesPiece J₀ d :=
  fun i hi => by rw [q76, Polynomial.coeff_monomial]; exact if_neg hi.symm

def q78 : HomogeneousLocalization.Away (reesPiece J₀) q58 :=
  HomogeneousLocalization.mk ⟨1, ⟨q59, q61⟩, ⟨q58, q60⟩, ⟨1, pow_one _⟩⟩

lemma q79 : q75 q78 = algebraMap R₀ (FractionRing R₀) (Y₀ ^ 2) := by
  rw [q75, RingHom.coe_comp, Function.comp_apply]
  change q74 (HomogeneousLocalization.val q78) = _
  rw [q78, HomogeneousLocalization.val_mk, Localization.mk_eq_mk', q74,
    IsLocalization.lift_mk']
  change q72 q59 * ((q73 ⟨q58, ⟨1, pow_one _⟩⟩).unit⁻¹ : _) = _
  have htzj0 : q72 q58 = 1 := by
    change q71 (q58 : A₀[X]) = 1
    rw [q58, q71, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, pow_one,
      RingHom.coe_comp, Function.comp_apply, xA, zA, z₀, q66, IsLocalization.lift_eq,
      RingHom.coe_comp, Function.comp_apply, q63, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, q68, IsLocalization.lift_eq, map_pow]
    exact mul_inv_cancel₀ (pow_ne_zero 2 q70)
  have hu1 : (q73 ⟨q58, ⟨1, pow_one _⟩⟩).unit = 1 := by ext; exact htzj0
  rw [hu1, inv_one, Units.val_one, mul_one]
  change q71 (q59 : A₀[X]) = _
  rw [q59, q71, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    pow_one, map_pow, RingHom.coe_comp, Function.comp_apply, yA, zA, z₀, q66,
    IsLocalization.lift_eq, RingHom.coe_comp, Function.comp_apply, q63,
    MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_zero, q68,
    IsLocalization.lift_eq, map_mul, mul_pow, mul_right_comm,
    mul_inv_cancel₀ (pow_ne_zero 2 q70), one_mul, map_pow]

lemma q80 :
    q75 (q27 q58 1 (yA ^ 2)
      (by rw [pow_one]; exact Ideal.subset_span (by simp)) (q77 1)) =
      algebraMap R₀ (FractionRing R₀) (Y₀ ^ 2) := by
  convert q79 using 2
  apply HomogeneousLocalization.val_injective
  simp [q27, q78, q59, HomogeneousLocalization.val_mk]

lemma q81 (r : A₀) : q75 (q26 q58 r) = q68 (q66 r) := by
  rw [q75, RingHom.coe_comp, Function.comp_apply, q26, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk]
  change q74 (HomogeneousLocalization.val (q24 q58 r)) = _
  rw [q25, q74, IsLocalization.lift_eq]
  change q71 (Polynomial.C r) = _
  exact Polynomial.eval₂_C _ _

lemma q82 (r : R₀) : q63 r ∈ q62 := by
  induction r using MvPolynomial.induction_on with
  | C q =>
    intro d hd
    by_cases hq : q = 0
    · simp [q63, hq] at hd
    · have hmem : d ∈ (MvPolynomial.C q : R₀).support := by simpa [q63] using hd
      have : d = 0 := by
        rw [MvPolynomial.support_C] at hmem
        split_ifs at hmem <;> simp_all
      subst this; simp
  | add a b ha hb =>
    rw [map_add]
    exact q62.add_mem ha hb
  | mul_X p i hp =>
    rw [map_mul]
    refine q62.mul_mem hp ?_
    fin_cases i
    · simp only [q63, MvPolynomial.eval₂Hom_X']
      intro d hd
      have h0 : (![X₀ ^ 2, X₀ * Y₀] : Fin 2 → R₀) ⟨0, by decide⟩ = X₀ ^ 2 := rfl
      rw [h0] at hd
      have hX2 : X₀ ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℚ) := by
        simp [X₀, sq, MvPolynomial.monomial_eq]
      rw [hX2, MvPolynomial.support_monomial] at hd
      simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hd
      subst hd; simp
    · simp only [q63, MvPolynomial.eval₂Hom_X']
      intro d hd
      have h1 : (![X₀ ^ 2, X₀ * Y₀] : Fin 2 → R₀) ⟨1, by decide⟩ = X₀ * Y₀ := rfl
      rw [h1] at hd
      have hXY : X₀ * Y₀ = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℚ) := by
        simp [X₀, Y₀, MvPolynomial.monomial_eq]
      rw [hXY, MvPolynomial.support_monomial] at hd
      simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hd
      subst hd; simp

lemma q83 (a : A₀) :
    ∃ f g : R₀, f ∈ q62 ∧ g ∈ q62 ∧ g ∉ m₀ ∧
      q68 (q66 a) =
        algebraMap R₀ (FractionRing R₀) f / algebraMap R₀ (FractionRing R₀) g := by
  obtain ⟨⟨r, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective m₀.primeCompl a
  refine ⟨q63 r, q63 s, q82 r, q82 s, q65 s hs, ?_⟩
  have h1 : q66 (IsLocalization.mk' A₀ r ⟨s, hs⟩) =
      IsLocalization.mk' A₀ (q63 r) ⟨q63 s, q65 s hs⟩ := by
    symm
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    have hmul : q66 (IsLocalization.mk' A₀ r ⟨s, hs⟩) * algebraMap R₀ A₀ (q63 s) =
        algebraMap R₀ A₀ (q63 r) := by
      change q66 (IsLocalization.mk' A₀ r ⟨s, hs⟩) * ((algebraMap R₀ A₀).comp q63) s = _
      rw [q66, ← IsLocalization.lift_eq (M := m₀.primeCompl) (S := A₀)
        (g := (algebraMap R₀ A₀).comp q63)
        (fun y => IsLocalization.map_units A₀ ⟨q63 y.1, q65 y.1 y.2⟩) s,
        ← map_mul, IsLocalization.mk'_spec, IsLocalization.lift_eq]
      rfl
    exact hmul.symm
  rw [h1]
  have h2 : q68 (IsLocalization.mk' A₀ (q63 r) ⟨q63 s, q65 s hs⟩) *
      algebraMap R₀ (FractionRing R₀) (q63 s) = algebraMap R₀ (FractionRing R₀) (q63 r) := by
    rw [q68, ← IsLocalization.lift_eq (M := m₀.primeCompl) (S := A₀)
      (g := algebraMap R₀ (FractionRing R₀)) q67 (q63 s),
      ← map_mul, IsLocalization.mk'_spec]
    exact IsLocalization.lift_eq _ _
  have hs0 : algebraMap R₀ (FractionRing R₀) (q63 s) ≠ 0 := fun h => by
    have : q63 s = 0 := IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h)
    exact q65 s hs (this ▸ m₀.zero_mem)
  exact eq_div_of_mul_eq hs0 h2

lemma q84 (n : ℕ) (a : A₀) (ha : a ∈ J₀ ^ n) :
    ∃ f g : R₀, f ∈ q62 ∧ g ∈ q62 ∧ g ∉ m₀ ∧
      q75 (q27 q58 n a ha (q77 n)) =
        algebraMap R₀ (FractionRing R₀) f / algebraMap R₀ (FractionRing R₀) g := by
  induction n generalizing a with
  | zero =>
    rw [q33 q58 a ha (q77 0), q81 a]
    exact q83 a
  | succ n ih =>
    have hstep : ∀ x : A₀, x ∈ J₀ ^ n * J₀ →
        ∃ (hm : x ∈ J₀ ^ (n + 1)), ∃ f g : R₀, f ∈ q62 ∧ g ∈ q62 ∧ g ∉ m₀ ∧
          q75 (q27 q58 (n + 1) x hm (q77 (n + 1))) =
            algebraMap R₀ (FractionRing R₀) f / algebraMap R₀ (FractionRing R₀) g := by
      intro x hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro b hb c hc
        refine ⟨by rw [pow_succ]; exact Ideal.mul_mem_mul hb hc, ?_⟩
        rw [q28 q58 n 1 b c hb (by rw [pow_one]; exact hc)
          (q77 n) (q77 1) (q77 (n + 1)), map_mul]
        obtain ⟨f₁, g₁, hf₁, hg₁, hg₁m, h1⟩ := ih b hb
        have h2 : ∃ f₂ g₂ : R₀, f₂ ∈ q62 ∧ g₂ ∈ q62 ∧ g₂ ∉ m₀ ∧
            q75 (q27 q58 1 c (by rw [pow_one]; exact hc) (q77 1)) =
              algebraMap R₀ (FractionRing R₀) f₂ / algebraMap R₀ (FractionRing R₀) g₂ := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
          · rintro q (rfl | rfl)
            · refine ⟨1, 1, q62.one_mem, q62.one_mem, fun h => q2.ne_top
                (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), ?_⟩
              rw [q32 q58 xA (by rw [pow_one]; exact Ideal.subset_span (by simp))
                (q77 1) rfl, map_one, map_one, div_one]
            · refine ⟨Y₀ ^ 2, 1, ?_, q62.one_mem, fun h => q2.ne_top
                (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), ?_⟩
              · intro d hd
                have hY2 : Y₀ ^ 2 = MvPolynomial.monomial (Finsupp.single 1 2) (1 : ℚ) := by
                  simp [Y₀, sq, MvPolynomial.monomial_eq]
                rw [hY2, MvPolynomial.support_monomial] at hd
                simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hd
                subst hd; simp
              · rw [map_one, div_one]
                exact q80
          · refine ⟨0, 1, q62.zero_mem, q62.one_mem, fun h => q2.ne_top
              (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), ?_⟩
            rw [q31, map_zero, map_zero, zero_div]
          · rintro c₁ c₂ hc₁m hc₂m ⟨fa, ga, hfa, hga, hgam, ha'⟩ ⟨fb, gb, hfb, hgb, hgbm, hb'⟩
            refine ⟨fa * gb + fb * ga, ga * gb,
              q62.add_mem (q62.mul_mem hfa hgb) (q62.mul_mem hfb hga),
              q62.mul_mem hga hgb, q2.mul_notMem hgam hgbm, ?_⟩
            rw [q29 q58 1 c₁ c₂ (by rw [pow_one]; exact hc₁m)
              (by rw [pow_one]; exact hc₂m) (q77 1), map_add, ha', hb']
            have hga0 : algebraMap R₀ (FractionRing R₀) ga ≠ 0 := fun h =>
              hgam (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
            have hgb0 : algebraMap R₀ (FractionRing R₀) gb ≠ 0 := fun h =>
              hgbm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
            rw [div_add_div _ _ hga0 hgb0, ← map_mul, ← map_mul, ← map_mul, ← map_add,
              mul_comm ga fb]
          · rintro r c₁ hc₁m ⟨fb, gb, hfb, hgb, hgbm, hb'⟩
            obtain ⟨fa, ga, hfa, hga, hgam, ha'⟩ := q83 r
            refine ⟨fa * fb, ga * gb, q62.mul_mem hfa hfb, q62.mul_mem hga hgb,
              q2.mul_notMem hgam hgbm, ?_⟩
            rw [q30 q58 r c₁ hc₁m (q77 1), map_mul, q81 r,
              ha', hb']
            simp only [map_mul]
            rw [div_mul_div_comm]
        obtain ⟨f₂, g₂, hf₂, hg₂, hg₂m, h2'⟩ := h2
        refine ⟨f₁ * f₂, g₁ * g₂, q62.mul_mem hf₁ hf₂, q62.mul_mem hg₁ hg₂,
          q2.mul_notMem hg₁m hg₂m, ?_⟩
        rw [h1, h2']
        simp only [map_mul]
        rw [div_mul_div_comm]
      · rintro a₁ a₂ ⟨ha₁m, f₁, g₁, hf₁, hg₁, hg₁m, h1⟩ ⟨ha₂m, f₂, g₂, hf₂, hg₂, hg₂m, h2⟩
        refine ⟨Submodule.add_mem _ ha₁m ha₂m, f₁ * g₂ + f₂ * g₁, g₁ * g₂,
          q62.add_mem (q62.mul_mem hf₁ hg₂) (q62.mul_mem hf₂ hg₁),
          q62.mul_mem hg₁ hg₂, q2.mul_notMem hg₁m hg₂m, ?_⟩
        rw [q29 q58 (n + 1) a₁ a₂ ha₁m ha₂m (q77 (n + 1)),
          map_add, h1, h2]
        have hg₁0 : algebraMap R₀ (FractionRing R₀) g₁ ≠ 0 := fun h =>
          hg₁m (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
        have hg₂0 : algebraMap R₀ (FractionRing R₀) g₂ ≠ 0 := fun h =>
          hg₂m (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
        rw [div_add_div _ _ hg₁0 hg₂0, ← map_mul, ← map_mul, ← map_mul, ← map_add,
          mul_comm g₁ f₂]
    obtain ⟨_, hres⟩ := hstep a (by rw [← pow_succ]; exact ha)
    exact hres

lemma q85 (z : HomogeneousLocalization.Away (reesPiece J₀) q58) :
    ∃ f g : R₀, f ∈ q62 ∧ g ∈ q62 ∧ g ∉ m₀ ∧
      q75 z = algebraMap R₀ (FractionRing R₀) f / algebraMap R₀ (FractionRing R₀) g := by
  have hpow_ne : ∀ d : ℕ, xA ^ d ≠ 0 := fun d => pow_ne_zero d (q16 0)
  obtain ⟨⟨deg, ⟨f, hf⟩, ⟨g, hg⟩, ⟨d, hd⟩⟩, hz⟩ := HomogeneousLocalization.mk_surjective z
  have hd_eq : d = deg := by
    by_contra hdn
    have h0 : g.val.coeff d = 0 := hg d hdn
    have hgd : (g : reesAlgebra J₀) = q58 ^ d := hd.symm
    rw [hgd, q76, Polynomial.coeff_monomial, if_pos rfl] at h0
    exact hpow_ne d h0
  have hf_eq : f = ⟨Polynomial.monomial deg (f.val.coeff deg),
      reesAlgebra.monomial_mem.mpr (f.2 deg)⟩ := by
    apply Subtype.ext
    ext i
    rw [Polynomial.coeff_monomial]
    split_ifs with hin
    · subst hin; rfl
    · exact hf i (Ne.symm hin)
  have hg_eq : g = q58 ^ deg := hd_eq ▸ hd.symm
  have heq_mk : z = q27 q58 deg (f.val.coeff deg) (f.2 deg) (q77 deg) := by
    rw [← hz]
    apply HomogeneousLocalization.val_injective
    simp only [q27, HomogeneousLocalization.val_mk, Localization.mk_eq_mk',
      IsLocalization.mk'_eq_iff_eq]
    conv_lhs => rw [hf_eq]
    conv_rhs => rw [hg_eq]
  rw [heq_mk]
  exact q84 deg (f.val.coeff deg) (f.2 deg)

lemma q86 (z : HomogeneousLocalization.Away (reesPiece J₀) q58) :
    ∃ b : A₀, q75 z = q68 b := by
  obtain ⟨f, g, _, _, hg, hz⟩ := q85 z
  refine ⟨IsLocalization.mk' (M := m₀.primeCompl) A₀ f (⟨g, hg⟩ : m₀.primeCompl), ?_⟩
  rw [hz]
  have h1 : q68 (IsLocalization.mk' (M := m₀.primeCompl) A₀ f (⟨g, hg⟩ : m₀.primeCompl)) *
      algebraMap R₀ (FractionRing R₀) g = algebraMap R₀ (FractionRing R₀) f := by
    rw [q68, ← IsLocalization.lift_eq (M := m₀.primeCompl) (S := A₀)
      (g := algebraMap R₀ (FractionRing R₀)) q67 g,
      ← map_mul, IsLocalization.mk'_spec]
    exact IsLocalization.lift_eq _ _
  have hg0 : algebraMap R₀ (FractionRing R₀) g ≠ 0 := fun h =>
    hg (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
  exact (eq_div_of_mul_eq hg0 h1).symm

def q87 : HomogeneousLocalization.Away (reesPiece J₀) q58 →+* A₀ where
  toFun z := Classical.choose (q86 z)
  map_one' := q69 (by
    have h1 := Classical.choose_spec (q86 1)
    rw [← h1, map_one, map_one])
  map_mul' x y := q69 (by
    have hxy := Classical.choose_spec (q86 (x * y))
    have hx := Classical.choose_spec (q86 x)
    have hy := Classical.choose_spec (q86 y)
    rw [← hxy, map_mul, map_mul, ← hx, ← hy])
  map_zero' := q69 (by
    have h0 := Classical.choose_spec (q86 0)
    rw [← h0, map_zero, map_zero])
  map_add' x y := q69 (by
    have hxy := Classical.choose_spec (q86 (x + y))
    have hx := Classical.choose_spec (q86 x)
    have hy := Classical.choose_spec (q86 y)
    rw [← hxy, map_add, map_add, ← hx, ← hy])

lemma q88 (z : HomogeneousLocalization.Away (reesPiece J₀) q58) :
    q68 (q87 z) = q75 z :=
  (Classical.choose_spec (q86 z)).symm

local instance : IsLocalRing A₀ := q7

def J_q : Ideal (HomogeneousLocalization.Away (reesPiece J₀) q58) :=
  Ideal.comap q87 (IsLocalRing.maximalIdeal A₀)

local instance : J_q.IsPrime := Ideal.IsPrime.comap q87

def q89 : PrimeSpectrum (HomogeneousLocalization.Away (reesPiece J₀) q58) :=
  ⟨J_q, inferInstance⟩

lemma q90 (AtP : Type) [CommRing AtP]
    [Algebra (HomogeneousLocalization.Away (reesPiece J₀) q58) AtP]
    [IsLocalization J_q.primeCompl AtP]
    (φ_stalk : AtP →+* A₀)
    (hφ_stalk : ∀ z, φ_stalk (algebraMap _ AtP z) = q87 z)
    (w : AtP) :
    ∃ f g : R₀, f ∈ q62 ∧ g ∈ q62 ∧ g ∉ m₀ ∧
      q68 (φ_stalk w) =
        algebraMap R₀ (FractionRing R₀) f / algebraMap R₀ (FractionRing R₀) g ∧
      (¬ IsUnit w → f ∈ m₀) := by
  obtain ⟨⟨nw, ⟨dw, hdw⟩⟩, hweq⟩ := IsLocalization.mk'_surjective J_q.primeCompl w
  obtain ⟨fn, gn, hfn, hgn, hgnm, hne⟩ := q85 nw
  obtain ⟨fd, gd, hfd, hgd, hgdm, hde⟩ := q85 dw
  have hfd_n0 : fd ∉ m₀ := by
    intro hfdm
    apply hdw
    change q87 dw ∈ IsLocalRing.maximalIdeal A₀
    have hι_fd : q68 (q87 dw) = algebraMap R₀ (FractionRing R₀) fd /
        algebraMap R₀ (FractionRing R₀) gd := by rw [q88]; exact hde
    have hgd0 : algebraMap R₀ (FractionRing R₀) gd ≠ 0 := fun h =>
      hgdm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
    have heq_A : q87 dw * algebraMap R₀ A₀ gd = algebraMap R₀ A₀ fd := by
      apply q69
      simp only [map_mul, q68, IsLocalization.lift_eq]
      rw [← q68, hι_fd, div_mul_cancel₀ _ hgd0]
    have hmem_m : algebraMap R₀ A₀ fd ∈ IsLocalRing.maximalIdeal A₀ := by
      rw [← IsLocalization.AtPrime.under_maximalIdeal A₀ m₀] at hfdm
      exact hfdm
    rw [← heq_A] at hmem_m
    rcases Ideal.IsPrime.mem_or_mem inferInstance hmem_m with h | h
    · exact h
    · exfalso
      have : gd ∈ m₀ := by
        rw [← IsLocalization.AtPrime.under_maximalIdeal A₀ m₀]
        exact h
      exact hgdm this
  have hfrac : q68 (φ_stalk w) =
      algebraMap R₀ (FractionRing R₀) (fn * gd) / algebraMap R₀ (FractionRing R₀) (gn * fd) := by
    have h1 : φ_stalk w * q87 dw = q87 nw := by
      rw [← hφ_stalk dw, ← hφ_stalk nw, ← map_mul, ← hweq, IsLocalization.mk'_spec]
    have h2 := congr_arg q68 h1
    rw [map_mul, q88, q88, hne, hde] at h2
    have hfd0 : algebraMap R₀ (FractionRing R₀) fd ≠ 0 := fun h =>
      hfd_n0 (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
    have hgd0 : algebraMap R₀ (FractionRing R₀) gd ≠ 0 := fun h =>
      hgdm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
    have hgn0 : algebraMap R₀ (FractionRing R₀) gn ≠ 0 := fun h =>
      hgnm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
    simp only [map_mul]
    apply eq_div_of_mul_eq (mul_ne_zero hgn0 hfd0)
    have hmul := congr_arg
      (· * algebraMap R₀ (FractionRing R₀) gd * algebraMap R₀ (FractionRing R₀) gn) h2
    rw [mul_assoc (q68 (φ_stalk w)), div_mul_cancel₀ _ hgd0,
      mul_assoc (algebraMap R₀ (FractionRing R₀) fn / algebraMap R₀ (FractionRing R₀) gn),
      mul_comm (algebraMap R₀ (FractionRing R₀) gd) (algebraMap R₀ (FractionRing R₀) gn),
      ← mul_assoc (algebraMap R₀ (FractionRing R₀) fn / algebraMap R₀ (FractionRing R₀) gn),
      div_mul_cancel₀ _ hgn0] at hmul
    calc q68 (φ_stalk w) * (algebraMap R₀ (FractionRing R₀) gn * algebraMap R₀ (FractionRing R₀) fd)
        = q68 (φ_stalk w) * algebraMap R₀ (FractionRing R₀) fd *
            algebraMap R₀ (FractionRing R₀) gn := by ring
      _ = algebraMap R₀ (FractionRing R₀) fn * algebraMap R₀ (FractionRing R₀) gd := hmul
  refine ⟨fn * gd, gn * fd, q62.mul_mem hfn hgd, q62.mul_mem hgn hfd,
    q2.mul_notMem hgnm hfd_n0, hfrac, fun hw => ?_⟩
  have hnw_q : nw ∈ J_q := by
    by_contra hnmem
    apply hw
    have hw_unit : IsUnit (w * algebraMap _ AtP dw) := by
      rw [← hweq, IsLocalization.mk'_spec]
      exact IsLocalization.map_units AtP (⟨nw, hnmem⟩ : J_q.primeCompl)
    exact isUnit_of_mul_isUnit_left hw_unit
  have hι_fn : q68 (q87 nw) = algebraMap R₀ (FractionRing R₀) fn /
      algebraMap R₀ (FractionRing R₀) gn := by rw [q88]; exact hne
  have hgn0 : algebraMap R₀ (FractionRing R₀) gn ≠ 0 := fun h =>
    hgnm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
  have heq_A : q87 nw * algebraMap R₀ A₀ gn = algebraMap R₀ A₀ fn := by
    apply q69
    simp only [map_mul, q68, IsLocalization.lift_eq]
    rw [← q68, hι_fn, div_mul_cancel₀ _ hgn0]
  have hmem_m : algebraMap R₀ A₀ fn ∈ IsLocalRing.maximalIdeal A₀ := by
    rw [← heq_A]
    exact Ideal.mul_mem_right _ _ hnw_q
  have hfn_m : fn ∈ m₀ := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal A₀ m₀]
    exact hmem_m
  exact Ideal.mul_mem_right _ _ hfn_m

lemma q91 (AtP : Type) [CommRing AtP]
    [Algebra (HomogeneousLocalization.Away (reesPiece J₀) q58) AtP]
    [IsLocalization J_q.primeCompl AtP]
    (φ_stalk : AtP →+* A₀)
    (hφ_stalk : ∀ z, φ_stalk (algebraMap _ AtP z) = q87 z) :
    ¬ UniqueFactorizationMonoid AtP := by
  let x_0 : HomogeneousLocalization.Away (reesPiece J₀) q58 := q26 q58 xA
  let y_0 : HomogeneousLocalization.Away (reesPiece J₀) q58 := q26 q58 yA
  let v_0 : HomogeneousLocalization.Away (reesPiece J₀) q58 := q78
  let x_P : AtP := algebraMap _ AtP x_0
  let y_P : AtP := algebraMap _ AtP y_0
  let v_P : AtP := algebraMap _ AtP v_0
  have hx_loc : q87 x_0 = algebraMap R₀ A₀ (X₀ ^ 2) := by
    apply q69
    rw [q88]
    dsimp only [x_0]
    rw [q81, xA, zA, z₀, q66, IsLocalization.lift_eq, RingHom.coe_comp,
      Function.comp_apply, q63, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, q68,
      IsLocalization.lift_eq, map_pow]
  have hy_loc : q87 y_0 = algebraMap R₀ A₀ (X₀ * Y₀) := by
    apply q69
    rw [q88]
    dsimp only [y_0]
    rw [q81, yA, zA, z₀, q66, IsLocalization.lift_eq, RingHom.coe_comp,
      Function.comp_apply, q63, MvPolynomial.eval₂Hom_X', Matrix.cons_val_one,
      Matrix.cons_val_zero, q68, IsLocalization.lift_eq, map_mul]
  have hv_loc : q87 v_0 = algebraMap R₀ A₀ (Y₀ ^ 2) := by
    apply q69
    rw [q88]
    dsimp only [v_0]
    rw [q79, q68, IsLocalization.lift_eq]
  have hx_stalk : φ_stalk x_P = algebraMap R₀ A₀ (X₀ ^ 2) := by
    simpa [x_P, hφ_stalk x_0] using hx_loc
  have hy_stalk : φ_stalk y_P = algebraMap R₀ A₀ (X₀ * Y₀) := by
    simpa [y_P, hφ_stalk y_0] using hy_loc
  have hv_stalk : φ_stalk v_P = algebraMap R₀ A₀ (Y₀ ^ 2) := by
    simpa [v_P, hφ_stalk v_0] using hv_loc
  have hx_nu : ¬ IsUnit x_P := by
    intro h
    have hu : IsUnit (algebraMap R₀ A₀ (X₀ ^ 2)) := hx_stalk ▸ h.map φ_stalk
    have hm : X₀ ^ 2 ∈ m₀ := by simp [m₀, X₀]
    rw [← IsLocalization.AtPrime.under_maximalIdeal A₀ m₀] at hm
    exact (IsLocalRing.notMem_maximalIdeal.mpr hu) hm
  have hx_irr : Irreducible x_P := by
    refine ⟨hx_nu, fun a b hab => ?_⟩
    by_contra hnu
    rw [not_or] at hnu
    obtain ⟨fa, ga, hfa_e, _, hga_nm, ha_eq, ha_m⟩ :=
      q90 AtP φ_stalk hφ_stalk a
    obtain ⟨fb, gb, hfb_e, _, hgb_nm, hb_eq, hb_m⟩ :=
      q90 AtP φ_stalk hφ_stalk b
    have hfa_m : fa ∈ m₀ := ha_m hnu.1
    have hfb_m : fb ∈ m₀ := hb_m hnu.2
    have hprod : algebraMap R₀ (FractionRing R₀) (X₀ ^ 2 * ga * gb) =
        algebraMap R₀ (FractionRing R₀) (fa * fb) := by
      have h0 : q68 (φ_stalk x_P) =
          q68 (φ_stalk a) * q68 (φ_stalk b) := by
        rw [hab, map_mul, map_mul]
      rw [hx_stalk, ha_eq, hb_eq] at h0
      simp only [q68, IsLocalization.lift_eq] at h0
      have hga0 : algebraMap R₀ (FractionRing R₀) ga ≠ 0 := fun h =>
        hga_nm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
      have hgb0 : algebraMap R₀ (FractionRing R₀) gb ≠ 0 := fun h =>
        hgb_nm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
      have hmul := congr_arg
        (· * algebraMap R₀ (FractionRing R₀) ga * algebraMap R₀ (FractionRing R₀) gb) h0
      simp only [map_mul, map_pow] at hmul ⊢
      calc algebraMap R₀ (FractionRing R₀) X₀ ^ 2 * algebraMap R₀ (FractionRing R₀) ga *
            algebraMap R₀ (FractionRing R₀) gb
          = (algebraMap R₀ (FractionRing R₀) fa / algebraMap R₀ (FractionRing R₀) ga *
              (algebraMap R₀ (FractionRing R₀) fb / algebraMap R₀ (FractionRing R₀) gb)) *
              algebraMap R₀ (FractionRing R₀) ga * algebraMap R₀ (FractionRing R₀) gb := hmul
        _ = (algebraMap R₀ (FractionRing R₀) fa / algebraMap R₀ (FractionRing R₀) ga *
              algebraMap R₀ (FractionRing R₀) ga) *
              (algebraMap R₀ (FractionRing R₀) fb / algebraMap R₀ (FractionRing R₀) gb *
              algebraMap R₀ (FractionRing R₀) gb) := by ring
        _ = algebraMap R₀ (FractionRing R₀) fa * algebraMap R₀ (FractionRing R₀) fb := by
              rw [div_mul_cancel₀ _ hga0, div_mul_cancel₀ _ hgb0]
    have hpoly : X₀ ^ 2 * ga * gb = fa * fb :=
      IsFractionRing.injective R₀ (FractionRing R₀) hprod
    have hc_lhs : (X₀ ^ 2 * ga * gb).coeff (Finsupp.single 0 2) = ga.coeff 0 * gb.coeff 0 := by
      have hX2 : X₀ ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℚ) := by
        simp [X₀, sq, MvPolynomial.monomial_eq]
      rw [← zero_add (Finsupp.single 0 2), mul_assoc, mul_comm (X₀ ^ 2), hX2,
        MvPolynomial.coeff_mul_monomial, mul_one, MvPolynomial.coeff_mul,
        Finset.sum_eq_single (0, 0)]
      · intro x hx hx0
        have hxe : x.1 + x.2 = 0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have h12 : x.1 = 0 ∧ x.2 = 0 := add_eq_zero.mp hxe
        exact absurd (Prod.ext h12.1 h12.2) hx0
      · intro h0
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add 0)) h0
    have hdeg_ge2 : ∀ f : R₀, f ∈ q62 → f ∈ m₀ →
        ∀ d ∈ f.support, 2 ≤ d 0 + d 1 := by
      intro f hfe hfm d hd
      have hd0 : d ≠ 0 := fun h => MvPolynomial.mem_support_iff.mp hd (h ▸ (q4 f).mp hfm)
      obtain ⟨k, hk⟩ := hfe d hd
      have hpos : 0 < d 0 + d 1 := by
        by_contra h0
        have h0' : d 0 = 0 ∧ d 1 = 0 := by omega
        exact hd0 (Finsupp.ext fun i => by fin_cases i <;> [exact h0'.1; exact h0'.2])
      omega
    have hc_rhs : (fa * fb).coeff (Finsupp.single 0 2) = 0 := by
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' : x.1 + x.2 = Finsupp.single 0 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases h1 : x.1 ∈ fa.support
      · by_cases h2 : x.2 ∈ fb.support
        · exfalso
          have ha2 := hdeg_ge2 fa hfa_e hfa_m x.1 h1
          have hb2 := hdeg_ge2 fb hfb_e hfb_m x.2 h2
          have hsum : (x.1 0 + x.1 1) + (x.2 0 + x.2 1) = 2 := by
            have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hx'
            have h1' := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) hx'
            simp at h0 h1'
            omega
          omega
        · simp [MvPolynomial.notMem_support_iff.mp h2]
      · simp [MvPolynomial.notMem_support_iff.mp h1]
    have hga0 : ga.coeff 0 ≠ 0 := fun h => hga_nm ((q4 ga).mpr h)
    have hgb0 : gb.coeff 0 ≠ 0 := fun h => hgb_nm ((q4 gb).mpr h)
    have heq0 : ga.coeff 0 * gb.coeff 0 = 0 := by rw [← hc_lhs, hpoly, hc_rhs]
    exact mul_ne_zero hga0 hgb0 heq0
  have hx_not_prime : ¬ Prime x_P := by
    intro hp
    have hdvd : x_P ∣ y_P * y_P := by
      refine ⟨v_P, ?_⟩
      have h0 : x_0 * v_0 = y_0 * y_0 := by
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mul]
        dsimp only [x_0, y_0, v_0, q26]
        rw [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, q25, q25]
        rw [q78, HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
        dsimp only
        have hmul_spec :
            (algebraMap (reesAlgebra J₀) (Localization (Submonoid.powers q58)) (q23 xA).1 *
              IsLocalization.mk' (Localization (Submonoid.powers q58))
                q59 (⟨q58, ⟨1, pow_one _⟩⟩ : Submonoid.powers q58)) *
              algebraMap (reesAlgebra J₀) (Localization (Submonoid.powers q58)) q58 =
            (algebraMap (reesAlgebra J₀) (Localization (Submonoid.powers q58)) (q23 yA).1 *
              algebraMap (reesAlgebra J₀) (Localization (Submonoid.powers q58)) (q23 yA).1) *
              algebraMap (reesAlgebra J₀) (Localization (Submonoid.powers q58)) q58 := by
          rw [mul_assoc, IsLocalization.mk'_spec, ← map_mul, ← map_mul, ← map_mul]
          congr 1; apply Subtype.ext
          change (q23 xA).1.1 * q59.1 = (q23 yA).1.1 * (q23 yA).1.1 * q58.1
          simp only [q23, q59, q58, sq, ← Polynomial.C_mul, Polynomial.C_mul_monomial]
          rw [mul_comm xA (yA * yA)]
        obtain ⟨u_tz, hu_tz⟩ := IsLocalization.map_units
          (Localization (Submonoid.powers q58)) (⟨q58, ⟨1, pow_one _⟩⟩ : Submonoid.powers q58)
        rw [← hu_tz] at hmul_spec
        exact (Units.mul_inv_cancel_right _ u_tz).symm.trans
          ((congr_arg (· * (u_tz⁻¹).val) hmul_spec).trans (Units.mul_inv_cancel_right _ u_tz))
      simpa [x_P, v_P, y_P, ← map_mul] using (congr_arg (algebraMap _ AtP) h0).symm
    have hxy_dvd : x_P ∣ y_P := (hp.dvd_or_dvd hdvd).elim id id
    obtain ⟨c, hc⟩ := hxy_dvd
    obtain ⟨fc, gc, _, _, hgc_nm, hc_frac, _⟩ := q90 AtP φ_stalk hφ_stalk c
    have hprod : algebraMap R₀ (FractionRing R₀) (X₀ * Y₀ * gc) =
        algebraMap R₀ (FractionRing R₀) (X₀ ^ 2 * fc) := by
      have h0 : q68 (φ_stalk y_P) =
          q68 (φ_stalk x_P) * q68 (φ_stalk c) := by
        rw [hc, map_mul, map_mul]
      rw [hy_stalk, hx_stalk, hc_frac] at h0
      simp only [q68, IsLocalization.lift_eq] at h0
      have hgc0 : algebraMap R₀ (FractionRing R₀) gc ≠ 0 := fun h =>
        hgc_nm (IsFractionRing.injective R₀ (FractionRing R₀) (by simpa using h) ▸ m₀.zero_mem)
      have hmul := congr_arg (· * algebraMap R₀ (FractionRing R₀) gc) h0
      simp only [map_mul, map_pow] at hmul ⊢
      calc algebraMap R₀ (FractionRing R₀) X₀ * algebraMap R₀ (FractionRing R₀) Y₀ *
            algebraMap R₀ (FractionRing R₀) gc
          = algebraMap R₀ (FractionRing R₀) X₀ ^ 2 *
              (algebraMap R₀ (FractionRing R₀) fc / algebraMap R₀ (FractionRing R₀) gc) *
              algebraMap R₀ (FractionRing R₀) gc := hmul
        _ = algebraMap R₀ (FractionRing R₀) X₀ ^ 2 * algebraMap R₀ (FractionRing R₀) fc := by
            rw [mul_assoc, div_mul_cancel₀ _ hgc0]
    have hpoly : X₀ * Y₀ * gc = X₀ ^ 2 * fc :=
      IsFractionRing.injective R₀ (FractionRing R₀) hprod
    have hc_lhs : (X₀ * Y₀ * gc).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = gc.coeff 0 := by
      have hXY : X₀ * Y₀ = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1 : ℚ) := by
        simp [X₀, Y₀, MvPolynomial.monomial_eq]
      rw [← zero_add (Finsupp.single 0 1 + Finsupp.single 1 1), mul_comm (X₀ * Y₀), hXY,
        MvPolynomial.coeff_mul_monomial]
      simp
    have hc_rhs : (X₀ ^ 2 * fc).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' : x.1 + x.2 = Finsupp.single 0 1 + Finsupp.single 1 1 :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hX2 : X₀ ^ 2 = MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℚ) := by
        simp [X₀, sq, MvPolynomial.monomial_eq]
      rw [hX2, MvPolynomial.coeff_monomial]
      split_ifs with h1
      · exfalso
        have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) hx'
        rw [← h1] at h0
        simp at h0
        omega
      · simp
    have hgc0 : gc.coeff 0 ≠ 0 := fun h => hgc_nm ((q4 gc).mpr h)
    have heq0 : gc.coeff 0 = 0 := by rw [← hc_lhs, hpoly, hc_rhs]
    exact hgc0 heq0
  intro _
  exact hx_not_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hx_irr)

lemma q92 :
    ∃ P : AlgebraicGeometry.Proj (reesPiece J₀),
      ¬ UniqueFactorizationMonoid ((AlgebraicGeometry.Proj (reesPiece J₀)).presheaf.stalk P) := by
  let P_sub : ProjectiveSpectrum.basicOpen (reesPiece J₀) q58 :=
    ProjIsoSpecTopComponent.FromSpec.toFun q60 Nat.one_pos q89
  let P : AlgebraicGeometry.Proj (reesPiece J₀) := P_sub.1
  refine ⟨P, ?_⟩
  have htoSpec : (ProjectiveSpectrum.Proj.toSpec (reesPiece J₀) q58).base P_sub = q89 := by
    rw [ProjectiveSpectrum.Proj.toSpec_base_apply_eq]
    exact ProjIsoSpecTopComponent.toSpec_fromSpec (reesPiece J₀) q60 Nat.one_pos q89
  let AtP := HomogeneousLocalization.AtPrime (reesPiece J₀) P.asHomogeneousIdeal.toIdeal
  let : Algebra (HomogeneousLocalization.Away (reesPiece J₀) q58) AtP :=
    (HomogeneousLocalization.mapId (reesPiece J₀) (Submonoid.powers_le.mpr P_sub.2)).toAlgebra
  have hloc := ProjectiveSpectrum.Proj.isLocalization_atPrime (reesPiece J₀) q58 P_sub
    q60 Nat.one_pos
  rw [htoSpec] at hloc
  have : IsLocalization J_q.primeCompl AtP := hloc
  let φ_stalk : AtP →+* A₀ := IsLocalization.lift (M := J_q.primeCompl) (S := AtP)
    (g := q87) fun s => by
      have hs : q87 s.1 ∉ IsLocalRing.maximalIdeal A₀ := s.2
      exact IsLocalRing.notMem_maximalIdeal.mp hs
  have hφ_stalk : ∀ z, φ_stalk (algebraMap _ AtP z) = q87 z := fun z =>
    IsLocalization.lift_eq _ z
  intro hufm
  exact q91 AtP φ_stalk hφ_stalk
    ((Proj.stalkIso' (reesPiece J₀) P).toMulEquiv.uniqueFactorizationMonoid hufm)

end

end OMA.P334735

open OMA.P334735 OMA.S_mo_334735 AlgebraicGeometry CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_334735.main := by
  intro h
  let _ : Algebra ℚ A₀ := Algebra.compHom A₀ (algebraMap ℚ R₀)
  have _ : IsNoetherianRing A₀ := q6
  have _ : IsLocalRing A₀ := q7
  obtain ⟨e⟩ := h ℚ A₀ I₀ J₀ q12 q15
  obtain ⟨P, hP⟩ := q92
  have hufmI : UniqueFactorizationMonoid ((Proj (reesPiece I₀)).presheaf.stalk (e.inv P)) :=
    q57 (e.inv P)
  have hufmJ : UniqueFactorizationMonoid ((Proj (reesPiece J₀)).presheaf.stalk P) :=
    (asIso (e.inv.stalkMap P)).commRingCatIsoToRingEquiv.toMulEquiv.uniqueFactorizationMonoid hufmI
  exact hP hufmJ

