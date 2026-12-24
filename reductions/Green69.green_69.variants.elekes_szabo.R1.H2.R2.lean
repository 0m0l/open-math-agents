import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1

-- Reduction Green69.green_69.variants.elekes_szabo.R1.H2.R2 of step Green69.green_69.variants.elekes_szabo.R1.H2
-- Credit: @Falcury

namespace OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R2

open Green69 Finset
open scoped Classical Pointwise

/- Inspired by Yi Yu, Zenodo 24803229, Lemma 1 and the fixed-parameter
argument. We allow two arbitrary subsets, two independently chosen
injective additive maps, and a target set anywhere in the plane. -/



private lemma cross_formula (s t D : Finset (ℝ × ℝ))
    (hs : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ D) :
    s.addEnergy t = ∑ v ∈ D,
      #{ab ∈ s ×ˢ s | ab.1 - ab.2 = v} * #{ab ∈ t ×ˢ t | ab.1 - ab.2 = v} := by
  let X := ((s ×ˢ s) ×ˢ (t ×ˢ t)).filter fun z =>
    z.1.1 - z.1.2 = z.2.1 - z.2.2
  have e : s.addEnergy t = #X := by
    unfold Finset.addEnergy
    apply Finset.card_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))
    rintro ⟨⟨a,b⟩,c,d⟩
    simp only [X, mem_filter, mem_product, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Equiv.prodComm_apply, Prod.swap, sub_eq_sub_iff_add_eq_add]
    constructor
    · rintro ⟨⟨hab,hc,hd⟩,he⟩
      exact ⟨⟨hab,hd,hc⟩,by simpa only [add_comm, add_left_comm, add_assoc] using he⟩
    · rintro ⟨⟨hab,hd,hc⟩,he⟩
      exact ⟨⟨hab,hc,hd⟩,by simpa only [add_comm, add_left_comm, add_assoc] using he⟩
  let f := fun z : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) × (ℝ × ℝ) => z.1.1 - z.1.2
  have cov : X.filter (fun z => f z ∈ D) = X := by
    apply filter_eq_self.mpr
    intro z hz
    obtain ⟨hz',_⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp hz').1
    exact hs _ ha _ hb
  rw [e, ← cov, ← sum_card_fiberwise_eq_card_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [← card_product]
  apply congrArg Finset.card
  ext z
  simp only [X, f, mem_filter, mem_product]
  grind

private lemma energy_cross (s t : Finset (ℝ × ℝ)) :
    (s.addEnergy t)^2 ≤ s.addEnergy s * t.addEnergy t := by
  let D := (s - s) ∪ (t - t)
  have hs : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ D :=
    fun _ ha _ hb => mem_union_left _ (sub_mem_sub ha hb)
  have ht : ∀ a ∈ t, ∀ b ∈ t, a - b ∈ D :=
    fun _ ha _ hb => mem_union_right _ (sub_mem_sub ha hb)
  rw [cross_formula s t D hs, cross_formula s s D hs, cross_formula t t D ht]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq D
    (fun v => #{ab ∈ s ×ˢ s | ab.1 - ab.2 = v})
    (fun v => #{ab ∈ t ×ˢ t | ab.1 - ab.2 = v})

private lemma bounded_image_energy {A B : Finset (ℝ × ℝ)} (hB : B ⊆ A)
    (h : ∀ z, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = z} ≤ 8)
    (f : (ℝ × ℝ) →+ (ℝ × ℝ)) (hf : Function.Injective f) :
    (B.image f).addEnergy (B.image f) ≤ 8 * #B ^ 2 := by
  let T := B.image f
  let R (z : (ℝ × ℝ)) := (T ×ˢ T).filter fun xy => xy.1 + xy.2 = z
  have bound (z : (ℝ × ℝ)) : #(R z) ≤ 8 := by
    by_cases hz : ∃ w, f w = z
    · obtain ⟨w,rfl⟩ := hz
      apply le_trans _ (h w)
      apply card_le_card_of_surjOn (fun xy => (f xy.1,f xy.2))
      rintro ⟨x,y⟩ hxy
      obtain ⟨hm,he⟩ := mem_filter.mp hxy
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨hB ha,hB hb⟩,
        hf ((map_add f a b).trans he)⟩, rfl⟩
    · have hzero : R z = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro ⟨x,y⟩ hxy
        obtain ⟨hm,he⟩ := mem_filter.mp hxy
        obtain ⟨hx,hy⟩ := mem_product.mp hm
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
        exact hz ⟨a+b,(map_add f a b).trans he⟩
      simp [hzero]
  have mass : (∑ z ∈ T + T, #(R z)) = #B^2 := by
    unfold R
    rw [sum_card_fiberwise_eq_card_filter (T ×ˢ T) (T + T) (fun xy => xy.1 + xy.2),
      filter_eq_self.mpr, card_product,
      show #T = #B from card_image_of_injective B hf, sq]
    intro xy hxy
    exact add_mem_add (mem_product.mp hxy).1 (mem_product.mp hxy).2
  rw [Finset.addEnergy_eq_sum_sq']
  calc
    _ ≤ ∑ z ∈ T + T, 8 * #(R z) := sum_le_sum fun z _ => by
      change #(R z) ^ 2 ≤ _
      rw [sq]
      exact Nat.mul_le_mul_right _ (bound z)
    _ = _ := by rw [← Finset.mul_sum,mass]

private lemma incidence_bound {A B C : Finset (ℝ × ℝ)} (hB : B ⊆ A) (hC : C ⊆ A)
    (h : ∀ z, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = z} ≤ 8)
    (f g : (ℝ × ℝ) →+ (ℝ × ℝ)) (hf : Function.Injective f) (hg : Function.Injective g)
    (U : Finset (ℝ × ℝ)) :
    #{xy ∈ B ×ˢ C | f xy.1 + g xy.2 ∈ U} ^ 2 ≤ 8 * #B * #C * #U := by
  have he : (B.image f).addEnergy (C.image g) ≤ 8 * #B * #C := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by omega)
    exact (energy_cross _ _).trans ((Nat.mul_le_mul (bounded_image_energy hB h f hf)
      (bounded_image_energy hC h g hg)).trans_eq (by ring))
  have hk : #{xy ∈ B ×ˢ C | f xy.1 + g xy.2 ∈ U} ≤
      #{xy ∈ B.image f ×ˢ C.image g | xy.1 + xy.2 ∈ U} := by
    apply card_le_card_of_injOn (fun xy => (f xy.1, g xy.2))
    · intro xy hxy
      obtain ⟨hm,hu⟩ := mem_filter.mp hxy
      obtain ⟨hb,hc⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem f hb,mem_image_of_mem g hc⟩,hu⟩
    · intro x _ y _ hxy
      exact Prod.ext (hf (congrArg Prod.fst hxy)) (hg (congrArg Prod.snd hxy))
  exact (Nat.pow_le_pow_left hk 2).trans ((card_sq_le_card_mul_addEnergy _ _ _).trans
    ((Nat.mul_le_mul_left _ he).trans_eq (by ring)))

/-- The geometric input about symmetric pairs about a common centre. -/
def H1 : Prop :=
  ∀ A : Finset (ℝ × ℝ), 10 ≤ #A → ∀ z : ℝ × ℝ,
    9 ≤ #{xy ∈ A ×ˢ A | xy.1 + xy.2 = z} → ∃ S ⊆ A, #S = 10 ∧ OnCubic S

/-- Only the case of sparse additive incidences, uniformly over all subsets,
all injective additive maps, and arbitrary finite targets. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ d : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∀ m : ℕ, ∃ n₀ : ℕ,
    ∀ A : Finset (ℝ × ℝ), n₀ < #A →
    AtMostOnLine 3 A →
    (∀ T ⊆ A, #T = 7 → ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 2 →
      ∃ a ∈ T, MvPolynomial.eval ![a.1, a.2] F ≠ 0) →
    (∀ T ⊆ A, #T = 9 → ∀ F G : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 3 → G.totalDegree ≤ 3 →
      (∀ a ∈ T, MvPolynomial.eval ![a.1, a.2] F = 0) →
      (∀ a ∈ T, MvPolynomial.eval ![a.1, a.2] G = 0) →
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • F + b • G = 0) →
    (∀ B ⊆ A, m ≤ #B →
      (∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] F = 0) →
      ((tripleLines B).ncard : ℝ) < c' * (#B : ℝ) ^ 2) →
    c * (#A : ℝ) ^ 2 ≤ (tripleLines A).ncard →
    (∀ p ∈ A, c * (#A : ℝ) ≤
      ({L ∈ tripleLines A | p ∈ L} : Set (AffineSubspace ℝ (ℝ × ℝ))).ncard) →
    (∀ B ⊆ A, ∀ C ⊆ A, ∀ f g : (ℝ × ℝ) →+ (ℝ × ℝ),
      Function.Injective f → Function.Injective g → ∀ U : Finset (ℝ × ℝ),
      #{xy ∈ B ×ˢ C | f xy.1 + g xy.2 ∈ U} ^ 2 ≤ 8 * #B * #C * #U) →
    ∃ S ⊆ A, #S = 10 ∧ OnCubic S

theorem main : H1 → H2 → OMA.R_Green69_green_69_variants_elekes_szabo_R1.H2 := by
  intro symm sparse c hc
  obtain ⟨d,r,hr,small⟩ := sparse c hc
  refine ⟨d,r,hr,fun m => ?_⟩
  obtain ⟨N,hN⟩ := small m
  refine ⟨max N 9, ?_⟩
  intro A hA h3 h7 h9 halg hlines hd
  by_cases h : ∀ z, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = z} ≤ 8
  · exact hN A (by omega) h3 h7 h9 halg hlines hd
      (fun B hB C hC => incidence_bound hB hC h)
  · push Not at h
    obtain ⟨z,hz⟩ := h
    exact symm A (by omega) z hz

end OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R2
