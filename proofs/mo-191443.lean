import OMAStatements.S_mo_191443
import Mathlib

private lemma crt_maximal {R : Type} [CommRing R] (n : ℕ) (m : Fin n → Ideal R)
    (hmax : ∀ i : Fin n, (m i).IsMaximal)
    (hdist : ∀ i j : Fin n, i ≠ j → m i ≠ m j) :
    ∃ r : Fin n → R, ∀ i j : Fin n,
      (i = j → r i - 1 ∈ m j) ∧ (i ≠ j → r i ∈ m j) := by
  have hcop : ∀ i j : Fin n, i ≠ j → IsCoprime (m i) (m j) := fun i j hij ↦
    Ideal.isCoprime_iff_sup_eq.mpr ((hmax i).coprime_of_ne (hmax j) (hdist i j hij))
  have hex : ∀ i : Fin n, ∃ ri : R, ri - 1 ∈ m i ∧ ∀ j : Fin n, i ≠ j → ri ∈ m j := by
    intro i
    have hsup : m i ⊔ (⨅ j ∈ (Finset.univ.erase i), m j) = ⊤ := by
      have hcop_prod : ∀ s : Finset (Fin n), i ∉ s → IsCoprime (m i) (⨅ j ∈ s, m j) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨0, 1, by simp⟩
        | @insert a t ha ih =>
          intro hi
          have hia : i ≠ a := fun h ↦ hi (h ▸ Finset.mem_insert_self a t)
          have hit : i ∉ t := fun h ↦ hi (Finset.mem_insert_of_mem h)
          rw [Finset.iInf_insert]
          have h1 := hcop i a hia
          have h2 := ih hit
          have hsup_eq : m i ⊔ (m a ⊓ ⨅ j ∈ t, m j) = ⊤ := by
            have hmul : (m i ⊔ m a) * (m i ⊔ ⨅ j ∈ t, m j) ≤ m i ⊔ (m a ⊓ ⨅ j ∈ t, m j) := by
              rw [Ideal.mul_le]
              intro u hu v hv
              rw [Submodule.mem_sup] at hu hv
              obtain ⟨u1, hu1, u2, hu2, rfl⟩ := hu
              obtain ⟨v1, hv1, v2, hv2, rfl⟩ := hv
              have heq : (u1 + u2) * (v1 + v2) = (u1 * (v1 + v2) + u2 * v1) + u2 * v2 := by ring
              rw [heq]
              refine Submodule.add_mem_sup ?_ ?_
              · exact (m i).add_mem ((m i).mul_mem_right _ hu1) ((m i).mul_mem_left _ hv1)
              · exact ⟨(m a).mul_mem_right _ hu2, (⨅ j ∈ t, m j).mul_mem_left _ hv2⟩
            rw [Ideal.isCoprime_iff_sup_eq.mp h1, Ideal.isCoprime_iff_sup_eq.mp h2,
              show (⊤ : Ideal R) * ⊤ = ⊤ by rw [Ideal.mul_top]] at hmul
            exact top_unique hmul
          exact Ideal.isCoprime_iff_sup_eq.mpr hsup_eq
      exact Ideal.isCoprime_iff_sup_eq.mp (hcop_prod (Finset.univ.erase i) (Finset.notMem_erase i _))
    have h1 : (1 : R) ∈ m i ⊔ (⨅ j ∈ Finset.univ.erase i, m j) := by rw [hsup]; trivial
    rw [Submodule.mem_sup] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    refine ⟨b, ?_, fun j hij ↦ ?_⟩
    · have : b - 1 = -a := by linear_combination hab
      rw [this]; exact (m i).neg_mem ha
    · have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hb j) hj
  choose r hr1 hr2 using hex
  exact ⟨r, fun i j ↦ ⟨fun hij ↦ hij ▸ hr1 i, fun hij ↦ hr2 i j hij⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_191443.main := by
  refine ⟨?_, fun R _ n m hmax hdist ↦ crt_maximal n m hmax hdist⟩
  -- Main theorem: every invertible fractional ideal in a semi-local ring is principal
  intro R S _ _ _ _ I J hinj hIJ
  have : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  let e : Fin (Fintype.card (MaximalSpectrum R)) ≃ MaximalSpectrum R := (Fintype.equivFin _).symm
  let n := Fintype.card (MaximalSpectrum R)
  let m : Fin n → Ideal R := fun i ↦ (e i).asIdeal
  have hmax : ∀ i : Fin n, (m i).IsMaximal := fun i ↦ (e i).isMaximal
  have hdist : ∀ i j : Fin n, i ≠ j → m i ≠ m j := fun i j hij hEq ↦ by
    apply hij; apply e.injective; exact MaximalSpectrum.ext hEq
  obtain ⟨r, hr⟩ := crt_maximal n m hmax hdist
  have hmem_one : ∀ z : S, z ∈ (1 : Submodule R S) ↔ ∃ c : R, algebraMap R S c = z := fun z ↦ by
    simp [Submodule.one_eq_range, LinearMap.mem_range]
  have hprod_in_R : ∀ u ∈ I, ∀ v ∈ J, ∃ c : R, algebraMap R S c = u * v := fun u hu v hv ↦
    (hmem_one (u * v)).mp (hIJ ▸ Submodule.mul_mem_mul hu hv)
  have hpick : ∀ i : Fin n, ∃ (a : S) (b : S) (c : R),
      a ∈ I ∧ b ∈ J ∧ algebraMap R S c = a * b ∧ c ∉ m i := by
    intro i
    by_contra hall
    push Not at hall
    have hle : (1 : Submodule R S) ≤ Submodule.map (Algebra.linearMap R S) (m i) := by
      rw [← hIJ]
      refine Submodule.mul_le.mpr fun a ha b hb ↦ ?_
      obtain ⟨c, hc⟩ := hprod_in_R a ha b hb
      exact ⟨c, hall a b c ha hb hc, hc⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := hle ((hmem_one 1).mpr ⟨1, map_one _⟩)
    have hc1 : c = 1 := hinj (by simpa using hc_eq)
    rw [hc1] at hc_mem
    exact (hmax i).ne_top ((Ideal.eq_top_iff_one _).mpr hc_mem)
  choose a b c ha hb hc hc_not using hpick
  let x : S := ∑ i : Fin n, r i • a i
  let y : S := ∑ i : Fin n, r i • b i
  have hxI : x ∈ I := I.sum_mem fun i _ ↦ I.smul_mem (r i) (ha i)
  have hyJ : y ∈ J := J.sum_mem fun i _ ↦ J.smul_mem (r i) (hb i)
  have hc_pair : ∀ i j : Fin n, ∃ d : R, algebraMap R S d = a i * b j := fun i j ↦
    hprod_in_R (a i) (ha i) (b j) (hb j)
  choose d hd using hc_pair
  let w : R := ∑ i : Fin n, ∑ j : Fin n, r i * r j * d i j
  have hw_eq : algebraMap R S w = x * y := by
    dsimp only [w, x, y]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, hd, Algebra.smul_def]; ring
  have hw_unit : IsUnit w := by
    by_contra hnu
    obtain ⟨M, hMmax, hwM⟩ := Ideal.exists_le_maximal (Ideal.span {w}) (by
      rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
      rintro ⟨u, hu⟩; exact hnu (isUnit_iff_exists_inv.mpr ⟨u, hu.symm⟩))
    let ms : MaximalSpectrum R := ⟨M, hMmax⟩
    let k : Fin n := e.symm ms
    have hMk : m k = M := by simp [m, k, ms]
    have hwk : w ∈ m k := hMk ▸ hwM (Ideal.subset_span rfl)
    have hrest : w - r k * r k * d k k ∈ m k := by
      have hsub : w - r k * r k * d k k =
          ∑ i : Fin n, ∑ j : Fin n, (if i = k ∧ j = k then 0 else r i * r j * d i j) := by
        have hsing : ∑ i : Fin n, ∑ j : Fin n, (if i = k ∧ j = k then r i * r j * d i j else 0) =
            r k * r k * d k k := by
          simp_rw [ite_and]; simp
        rw [← hsing]; dsimp only [w]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : i = k ∧ j = k <;> simp [h]
      rw [hsub]
      refine (m k).sum_mem fun i _ ↦ (m k).sum_mem fun j _ ↦ ?_
      by_cases h : i = k ∧ j = k
      · simp [h]
      · simp only [h, ↓reduceIte]
        by_cases hi : i = k
        · have hj : j ≠ k := fun hj ↦ h ⟨hi, hj⟩
          exact (m k).mul_mem_right _ ((m k).mul_mem_left _ ((hr j k).2 hj))
        · exact (m k).mul_mem_right _ ((m k).mul_mem_right _ ((hr i k).2 hi))
    have hterm : r k * r k * d k k ∈ m k := by
      have : r k * r k * d k k = w - (w - r k * r k * d k k) := by ring
      rw [this]; exact (m k).sub_mem hwk hrest
    have hrk1 : r k - 1 ∈ m k := (hr k k).1 rfl
    have hdiff : d k k - r k * r k * d k k ∈ m k := by
      have : d k k - r k * r k * d k k = -((r k - 1) * (r k + 1) * d k k) := by ring
      rw [this]
      exact (m k).neg_mem ((m k).mul_mem_right _ ((m k).mul_mem_right _ hrk1))
    have hdkk_mem : d k k ∈ m k := by
      have : d k k = (d k k - r k * r k * d k k) + r k * r k * d k k := by ring
      rw [this]; exact (m k).add_mem hdiff hterm
    have hdkk_eq : d k k = c k := hinj ((hd k k).trans (hc k).symm)
    exact hc_not k (hdkk_eq ▸ hdkk_mem)
  obtain ⟨u, hu⟩ := hw_unit
  let x' : S := x
  let y' : S := ((u⁻¹ : Rˣ) : R) • y
  have hy'J : y' ∈ J := J.smul_mem ((u⁻¹ : Rˣ) : R) hyJ
  have hxy' : x' * y' = 1 := by
    simp only [x', y', Algebra.smul_def]
    rw [show x * (algebraMap R S ((u⁻¹ : Rˣ) : R) * y) = algebraMap R S ((u⁻¹ : Rˣ) : R) * (x * y) by ring,
      ← hw_eq, ← map_mul, ← hu]
    simp
  refine ⟨x', hxI, y', hy'J, hxy', ?_⟩
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxI))
  intro z hz
  obtain ⟨t, ht⟩ := hprod_in_R z hz y' hy'J
  have hz_eq : z = t • x' := by
    calc z = z * 1 := (mul_one z).symm
      _ = z * (x' * y') := by rw [hxy']
      _ = (z * y') * x' := by ring
      _ = algebraMap R S t * x' := by rw [← ht]
      _ = t • x' := (Algebra.smul_def t x').symm
  rw [hz_eq]
  exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton x'))
