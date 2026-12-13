import OMAStatements.S_mo_327425
import Mathlib

namespace OMA.MO327425

open MvPolynomial

noncomputable section

variable (d : ℕ)

abbrev B := Fin d × Fin d
abbrev σ := Fin 4 × B d

def mono (e : B d) : Fin 2 →₀ ℕ := Finsupp.single 0 (e.1 : ℕ) + Finsupp.single 1 (e.2 : ℕ)

lemma mono_apply0 (e : B d) : mono d e 0 = e.1 := by simp [mono]
lemma mono_apply1 (e : B d) : mono d e 1 = e.2 := by simp [mono]

lemma mono_inj {e e' : B d} (h : mono d e = mono d e') : e = e' := by
  have h0 := congrArg (fun f => f 0) h
  have h1 := congrArg (fun f => f 1) h
  simp only [mono_apply0, mono_apply1] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

lemma mono_of (m : Fin 2 →₀ ℕ) (h0 : m 0 < d) (h1 : m 1 < d) :
    mono d (⟨m 0, h0⟩, ⟨m 1, h1⟩) = m := by
  ext i; fin_cases i <;> simp [mono]

lemma sum_eq (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

lemma le_deg {K : Type*} [CommRing K] {p : MvPolynomial (Fin 2) K} {m : Fin 2 →₀ ℕ}
    (h : m ∈ p.support) : m 0 + m 1 ≤ p.totalDegree := by
  have := le_totalDegree h
  rwa [sum_eq] at this

lemma deg_unit {K : Type*} [CommRing K] [IsDomain K] {p : MvPolynomial (Fin 2) K}
    (h : IsUnit p) : p.totalDegree = 0 := by
  obtain ⟨u, rfl⟩ := h
  have h1 : (↑u * ↑u⁻¹ : MvPolynomial (Fin 2) K) = 1 := u.mul_inv
  have := totalDegree_mul_of_isDomain u.ne_zero (u⁻¹).ne_zero
  rw [h1, totalDegree_one] at this
  omega

lemma coeff_sum_mono {K : Type*} [CommRing K] (a : B d → K) (m : Fin 2 →₀ ℕ) :
    coeff m (∑ e, monomial (mono d e) (a e)) =
      if h : m 0 < d ∧ m 1 < d then a (⟨m 0, h.1⟩, ⟨m 1, h.2⟩) else 0 := by
  rw [coeff_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨m 0, h.1⟩, ⟨m 1, h.2⟩)]
    · rw [if_pos (mono_of d m h.1 h.2)]
    · intro e _ he
      rw [if_neg]
      intro hm; apply he
      apply mono_inj d
      rw [hm, mono_of]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro e _
    rw [if_neg]
    intro hm; apply h
    have h0 := congrArg (fun f => f 0) hm
    have h1 := congrArg (fun f => f 1) hm
    simp only [mono_apply0, mono_apply1] at h0 h1
    exact ⟨h0 ▸ e.1.2, h1 ▸ e.2.2⟩

lemma coeff_mono {K : Type*} [CommRing K] (a : B d → K) (e : B d) :
    coeff (mono d e) (∑ e', monomial (mono d e') (a e')) = a e := by
  rw [coeff_sum, Finset.sum_eq_single e]
  · simp [coeff_monomial]
  · intro b _ hb; rw [coeff_monomial, if_neg]; exact fun h => hb (mono_inj d h)
  · simp

lemma sum_mono_eq {K : Type*} [CommRing K] (p : MvPolynomial (Fin 2) K)
    (hp : p.totalDegree < d) :
    ∑ e, monomial (mono d e) (coeff (mono d e) p) = p := by
  ext m
  rw [coeff_sum_mono]
  split_ifs with h
  · rw [mono_of]
  · by_contra hne
    have hm : m ∈ p.support := mem_support_iff.mpr (Ne.symm hne)
    have := le_deg hm
    omega

lemma exists_nc {K : Type*} [CommRing K] (p : MvPolynomial (Fin 2) K)
    (hp : p.totalDegree < d) (h1 : 0 < p.totalDegree) :
    ∃ e : B d, (e.1 : ℕ) + e.2 ≠ 0 ∧ coeff (mono d e) p ≠ 0 := by
  by_contra H
  push_neg at H
  have : p.totalDegree ≤ 0 := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro m hm
    show (m.sum fun _ e => e) ≤ 0
    rw [sum_eq]
    have hle := le_deg hm
    have h0 : m 0 < d := by omega
    have h1' : m 1 < d := by omega
    by_contra hpos
    have := H (⟨m 0, h0⟩, ⟨m 1, h1'⟩) (by simp; omega)
    rw [mono_of] at this
    exact (mem_support_iff.mp hm) this
  omega

def G (k : Fin 4) : MvPolynomial (Fin 2) (MvPolynomial (σ d) ℤ) :=
  ∑ e, monomial (mono d e) (X (k, e))

def E (f : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) (MvPolynomial (σ d) ℤ) :=
  G d 0 * G d 1 - map (Int.castRingHom _) f

def W (k k' : Fin 4) : MvPolynomial (σ d) ℤ :=
  (∑ e ∈ Finset.univ.filter (fun e : B d => (e.1 : ℕ) + e.2 ≠ 0), X (k, e) * X (k', e)) - 1

def S (f : MvPolynomial (Fin 2) ℤ) : Set (MvPolynomial (σ d) ℤ) :=
  Set.range (fun m => coeff m (E d f)) ∪ {W d 0 2, W d 1 3}

lemma map_G {K : Type*} [CommRing K] (v : σ d → K) (k : Fin 4) :
    map (eval₂Hom (Int.castRingHom K) v) (G d k) = ∑ e, monomial (mono d e) (v (k, e)) := by
  simp [G, map_sum, map_monomial]

lemma map_E {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) ℤ) (v : σ d → K) :
    map (eval₂Hom (Int.castRingHom K) v) (E d f) =
      (∑ e, monomial (mono d e) (v (0, e))) * (∑ e, monomial (mono d e) (v (1, e)))
        - map (Int.castRingHom K) f := by
  rw [E, map_sub, map_mul, map_G, map_G, map_map,
    RingHom.ext_int ((eval₂Hom (Int.castRingHom K) v).comp (Int.castRingHom _)) (Int.castRingHom K)]

lemma eval_W {K : Type*} [CommRing K] (v : σ d → K) (k k' : Fin 4) :
    eval₂Hom (Int.castRingHom K) v (W d k k') =
      (∑ e ∈ Finset.univ.filter (fun e : B d => (e.1 : ℕ) + e.2 ≠ 0), v (k, e) * v (k', e)) - 1 := by
  simp [W]

lemma nonunit_of_W {K : Type*} [Field K] (v : σ d → K) (k k' : Fin 4)
    (hW : eval₂Hom (Int.castRingHom K) v (W d k k') = 0) :
    ¬ IsUnit (∑ e, monomial (mono d e) (v (k, e))) := by
  intro hu
  have h0 := deg_unit hu
  rw [eval_W, sub_eq_zero] at hW
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hW ▸ one_ne_zero)
  rw [Finset.mem_filter] at he
  have hc := coeff_mono d (fun e => v (k, e)) e
  have hm : mono d e ∈ (∑ e, monomial (mono d e) (v (k, e))).support := by
    rw [mem_support_iff, hc]; exact left_ne_zero_of_mul hne
  have := le_deg hm
  rw [mono_apply0, mono_apply1] at this
  omega

lemma not_irr {K : Type*} [Field K] (f : MvPolynomial (Fin 2) ℤ) (v : σ d → K)
    (hS : ∀ s ∈ S d f, eval₂Hom (Int.castRingHom K) v s = 0)
    (hirr : Irreducible (map (Int.castRingHom K) f)) : False := by
  have hE : map (eval₂Hom (Int.castRingHom K) v) (E d f) = 0 := by
    ext m; rw [coeff_map, coeff_zero]; exact hS _ (Or.inl ⟨m, rfl⟩)
  rw [map_E] at hE
  rcases hirr.isUnit_or_isUnit (sub_eq_zero.mp hE).symm with h | h
  · exact nonunit_of_W d v 0 2 (hS _ (Set.mem_union_right _ (by simp))) h
  · exact nonunit_of_W d v 1 3 (hS _ (Set.mem_union_right _ (by simp))) h

lemma point_of_factor {K : Type*} [Field K] (f : MvPolynomial (Fin 2) ℤ)
    (hd : f.totalDegree = d) (a b : MvPolynomial (Fin 2) K)
    (hab : map (Int.castRingHom K) f = a * b) (ha : ¬ IsUnit a) (hb : ¬ IsUnit b)
    (hf0 : map (Int.castRingHom K) f ≠ 0) :
    ∃ v : σ d → K, ∀ s ∈ S d f, eval₂Hom (Int.castRingHom K) v s = 0 := by
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hf0 hab
  have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact hf0 hab
  have hpos : ∀ p : MvPolynomial (Fin 2) K, p ≠ 0 → ¬ IsUnit p → 0 < p.totalDegree := by
    intro p hp hu
    by_contra h0
    have hC := (totalDegree_eq_zero_iff_eq_C).mp (by omega : p.totalDegree = 0)
    apply hu; rw [hC]
    apply IsUnit.map C
    rw [isUnit_iff_ne_zero]; intro hc; apply hp; rw [hC, hc, C_0]
  have hmul : (a * b).totalDegree = a.totalDegree + b.totalDegree :=
    totalDegree_mul_of_isDomain ha0 hb0
  have hle : (map (Int.castRingHom K) f).totalDegree ≤ f.totalDegree := by
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (support_map_subset _ _)
  rw [hab, hmul] at hle
  have hpa := hpos a ha0 ha
  have hpb := hpos b hb0 hb
  have hda : a.totalDegree < d := by omega
  have hdb : b.totalDegree < d := by omega
  obtain ⟨ea, hea1, hea2⟩ := exists_nc d a hda hpa
  obtain ⟨eb, heb1, heb2⟩ := exists_nc d b hdb hpb
  let v : σ d → K := fun i =>
    if i.1 = 0 then coeff (mono d i.2) a
    else if i.1 = 1 then coeff (mono d i.2) b
    else if i.1 = 2 then (if i.2 = ea then (coeff (mono d ea) a)⁻¹ else 0)
    else (if i.2 = eb then (coeff (mono d eb) b)⁻¹ else 0)
  have hv0 : ∀ e, v (0, e) = coeff (mono d e) a := fun e => by simp [v]
  have hv1 : ∀ e, v (1, e) = coeff (mono d e) b := fun e => by simp [v]
  have hv2 : ∀ e, v (2, e) = if e = ea then (coeff (mono d ea) a)⁻¹ else 0 := fun e => by simp [v]
  have hv3 : ∀ e, v (3, e) = if e = eb then (coeff (mono d eb) b)⁻¹ else 0 := fun e => by simp [v]
  refine ⟨v, ?_⟩
  rintro s (⟨m, rfl⟩ | hs)
  · rw [← coeff_map, map_E]
    simp only [hv0, hv1, sum_mono_eq d a hda, sum_mono_eq d b hdb, ← hab, sub_self, coeff_zero]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · rw [eval_W, Finset.sum_eq_single ea]
      · rw [hv0, hv2, if_pos rfl, mul_inv_cancel₀ hea2, sub_self]
      · intro e _ he; rw [hv2, if_neg he, mul_zero]
      · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ ea, hea1⟩)).elim
    · rw [eval_W, Finset.sum_eq_single eb]
      · rw [hv1, hv3, if_pos rfl, mul_inv_cancel₀ heb2, sub_self]
      · intro e _ he; rw [hv3, if_neg he, mul_zero]
      · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ eb, heb1⟩)).elim

lemma rat_integral {τ : Type*} (c : MvPolynomial τ ℚ) :
    ∃ M : ℤ, M ≠ 0 ∧ ∃ c' : MvPolynomial τ ℤ,
      map (Int.castRingHom ℚ) c' = C (M : ℚ) * c := by
  induction c using MvPolynomial.induction_on
  next a =>
    refine ⟨a.den, by exact_mod_cast a.den_nz, C a.num, ?_⟩
    rw [map_C, ← C_mul]
    congr 1
    simp only [eq_intCast, Int.cast_natCast]
    rw [mul_comm, Rat.mul_den_eq_num]
  next p q ihp ihq =>
    obtain ⟨M1, hM1, p', hp⟩ := ihp
    obtain ⟨M2, hM2, q', hq⟩ := ihq
    refine ⟨M1 * M2, mul_ne_zero hM1 hM2, C M2 * p' + C M1 * q', ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, hp, hq, Int.cast_mul, C_mul]
    simp only [eq_intCast]
    ring
  next p i ihp =>
    obtain ⟨M, hM, p', hp⟩ := ihp
    refine ⟨M, hM, p' * X i, ?_⟩
    rw [map_mul, hp, map_X]
    ring

lemma key (f : MvPolynomial (Fin 2) ℤ)
    (hirr : Irreducible (map (Int.castRingHom (AlgebraicClosure ℚ)) f)) :
    ∃ N : ℤ, N ≠ 0 ∧ C N ∈ Ideal.span (S d f) := by
  set I := Ideal.span (S d f)
  have htop : Ideal.map (map (Int.castRingHom ℚ) : MvPolynomial (σ d) ℤ →+* MvPolynomial (σ d) ℚ) I = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ hne
    letI := Ideal.Quotient.field M
    haveI : Algebra.FiniteType ℚ (MvPolynomial (σ d) ℚ ⧸ M) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ M)
        (Ideal.Quotient.mkₐ_surjective ℚ M)
    haveI := finite_of_finite_type_of_isJacobsonRing ℚ (MvPolynomial (σ d) ℚ ⧸ M)
    haveI : Algebra.IsAlgebraic ℚ (MvPolynomial (σ d) ℚ ⧸ M) := Algebra.IsAlgebraic.of_finite _ _
    let L : (MvPolynomial (σ d) ℚ ⧸ M) →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
    let v : σ d → AlgebraicClosure ℚ := fun i => L (Ideal.Quotient.mk M (X i))
    have hφ : eval₂Hom (Int.castRingHom (AlgebraicClosure ℚ)) v =
        (L.toRingHom.comp ((Ideal.Quotient.mk M).comp (map (Int.castRingHom ℚ)))) := by
      apply MvPolynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · intro i; simp [v]
    have hS : ∀ s ∈ S d f, eval₂Hom (Int.castRingHom (AlgebraicClosure ℚ)) v s = 0 := by
      intro s hs
      rw [hφ, RingHom.comp_apply, RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.mem_map_of_mem _ (Ideal.subset_span hs))),
        map_zero]
    exact not_irr d f v hS hirr
  have h1 : (1 : MvPolynomial (σ d) ℚ) ∈
      Ideal.span ((map (Int.castRingHom ℚ) : MvPolynomial (σ d) ℤ →+* MvPolynomial (σ d) ℚ) '' S d f) := by
    rw [← Ideal.map_span, htop]; trivial
  have P : ∀ x ∈ Ideal.span ((map (Int.castRingHom ℚ) : MvPolynomial (σ d) ℤ →+* MvPolynomial (σ d) ℚ) '' S d f),
      ∃ N : ℤ, N ≠ 0 ∧ ∃ r ∈ I, map (Int.castRingHom ℚ) r = C (N : ℚ) * x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      exact ⟨1, one_ne_zero, s, Ideal.subset_span hs, by simp⟩
    | zero => exact ⟨1, one_ne_zero, 0, I.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨N1, hN1, r1, hr1, e1⟩ := hx
      obtain ⟨N2, hN2, r2, hr2, e2⟩ := hy
      refine ⟨N1 * N2, mul_ne_zero hN1 hN2, C N2 * r1 + C N1 * r2,
        I.add_mem (I.mul_mem_left _ hr1) (I.mul_mem_left _ hr2), ?_⟩
      rw [map_add, map_mul, map_mul, map_C, map_C, e1, e2, Int.cast_mul, C_mul]
      simp only [eq_intCast]
      ring
    | smul c x _ hx =>
      obtain ⟨N1, hN1, r1, hr1, e1⟩ := hx
      obtain ⟨M, hM, c', hc'⟩ := rat_integral c
      refine ⟨M * N1, mul_ne_zero hM hN1, c' * r1, I.mul_mem_left _ hr1, ?_⟩
      rw [map_mul, hc', e1, smul_eq_mul, Int.cast_mul, C_mul]
      ring
  obtain ⟨N, hN, r, hr, e⟩ := P 1 h1
  refine ⟨N, hN, ?_⟩
  have : r = C N := by
    apply MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int
    rw [e, mul_one, map_C, eq_intCast]
  rwa [← this]

end

end OMA.MO327425

open MvPolynomial OMA.MO327425 in
theorem OMA.solution : type_of% @OMA.S_mo_327425.main := by
  intro f hdeg hirr
  have hf : f ≠ 0 := by rintro rfl; simp at hdeg
  have hne : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, support_eq_empty])
  obtain ⟨m0, hm0, heq⟩ := Finset.exists_mem_eq_sup _ hne (fun s => s.sum fun _ e => e)
  have hm0d : f.totalDegree = m0 0 + m0 1 := by rw [← sum_eq]; exact heq
  obtain ⟨N, hN, hNI⟩ := key f.totalDegree f hirr
  have hne' : N * coeff m0 f ≠ 0 := mul_ne_zero hN (mem_support_iff.mp hm0)
  apply (Set.finite_Iic (N * coeff m0 f).natAbs).subset
  rintro p ⟨hp, hbad⟩
  change ¬ Irreducible _ at hbad
  simp only [Set.mem_Iic]
  have hdvd : (p : ℤ) ∣ N * coeff m0 f := by
    by_cases hc : (p : ℤ) ∣ coeff m0 f
    · exact dvd_mul_of_dvd_right hc _
    · apply dvd_mul_of_dvd_left
      haveI : CharP (AlgebraicClosure (ZMod p)) p :=
        charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
      have hcK : coeff m0 (map (Int.castRingHom (AlgebraicClosure (ZMod p))) f) ≠ 0 := by
        rw [coeff_map, eq_intCast, Ne, CharP.intCast_eq_zero_iff _ p]; exact hc
      have hf0 : map (Int.castRingHom (AlgebraicClosure (ZMod p))) f ≠ 0 :=
        fun h => hcK (by rw [h, coeff_zero])
      have hnu : ¬ IsUnit (map (Int.castRingHom (AlgebraicClosure (ZMod p))) f) := by
        intro hu
        have h1 := deg_unit hu
        have h2 := le_deg (mem_support_iff.mpr hcK)
        omega
      rw [irreducible_iff] at hbad
      push_neg at hbad
      obtain ⟨a, b, hab, ha, hb⟩ := hbad hnu
      obtain ⟨v, hv⟩ := point_of_factor f.totalDegree f rfl a b hab ha hb hf0
      have hker : Ideal.span (S f.totalDegree f) ≤
          RingHom.ker (eval₂Hom (Int.castRingHom (AlgebraicClosure (ZMod p))) v) :=
        Ideal.span_le.mpr (fun s hs => RingHom.mem_ker.mpr (hv s hs))
      have := RingHom.mem_ker.mp (hker hNI)
      rw [eval₂Hom_C, eq_intCast, CharP.intCast_eq_zero_iff _ p] at this
      exact this
  have := Int.natAbs_dvd_natAbs.mpr hdvd
  simp only [Int.natAbs_natCast] at this
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne') this
