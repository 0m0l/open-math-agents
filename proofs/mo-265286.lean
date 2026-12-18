import OMAStatements.S_mo_265286

open OMA.S_mo_265286

namespace OMA.P_mo_265286

section BaseCase

variable {K : Type*} [Field K]

noncomputable def zeroPrefixHom (K : Type*) [Field K] (n j : ℕ) :
    MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i.val < j then 0 else MvPolynomial.X i)

noncomputable def zeroPrefixIdeal (K : Type*) [Field K] (n j : ℕ) :
    Ideal (MvPolynomial (Fin n) K) :=
  RingHom.ker (zeroPrefixHom K n j)

lemma zeroPrefixIdeal_isPrime (n j : ℕ) : (zeroPrefixIdeal K n j).IsPrime :=
  RingHom.ker_isPrime (zeroPrefixHom K n j)

lemma zeroPrefixHom_comp_succ (n j : ℕ) :
    (zeroPrefixHom K n (j + 1)).comp (zeroPrefixHom K n j) = zeroPrefixHom K n (j + 1) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [zeroPrefixHom]
  · intro i
    simp only [RingHom.comp_apply, zeroPrefixHom, MvPolynomial.eval₂Hom_X']
    by_cases h1 : i.val < j
    · simp [h1, Nat.lt_succ_of_lt h1]
    · simp [h1]

lemma zeroPrefixIdeal_lt_succ {n j : ℕ} (hj : j < n) :
    zeroPrefixIdeal K n j < zeroPrefixIdeal K n (j + 1) := by
  refine lt_of_le_of_ne ?_ ?_
  · intro p hp
    simp only [zeroPrefixIdeal, RingHom.mem_ker] at hp ⊢
    have hcomp := RingHom.congr_fun (zeroPrefixHom_comp_succ (K := K) n j) p
    simp only [RingHom.comp_apply] at hcomp
    rw [← hcomp, hp, map_zero]
  · intro heq
    let idx : Fin n := ⟨j, hj⟩
    have hmem : MvPolynomial.X idx ∈ zeroPrefixIdeal K n (j + 1) := by
      simp [zeroPrefixIdeal, zeroPrefixHom, idx]
    rw [← heq] at hmem
    simp only [zeroPrefixIdeal, RingHom.mem_ker, zeroPrefixHom, MvPolynomial.eval₂Hom_X',
      idx, lt_self_iff_false, ↓reduceIte] at hmem
    exact MvPolynomial.X_ne_zero idx hmem

lemma le_height_zeroPrefixIdeal {n j : ℕ} (hj : j ≤ n) :
    (j : ℕ∞) ≤ (zeroPrefixIdeal K n j).height := by
  induction j with
  | zero => simp
  | succ j ih =>
    haveI : (zeroPrefixIdeal K n j).IsPrime := zeroPrefixIdeal_isPrime n j
    haveI : (zeroPrefixIdeal K n (j + 1)).IsPrime := zeroPrefixIdeal_isPrime n (j + 1)
    have hlt : zeroPrefixIdeal K n j < zeroPrefixIdeal K n (j + 1) :=
      zeroPrefixIdeal_lt_succ (Nat.lt_of_succ_le hj)
    have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have hih := ih (Nat.le_of_succ_le hj)
    calc ((j + 1 : ℕ) : ℕ∞) = (j : ℕ∞) + 1 := by norm_cast
      _ ≤ (zeroPrefixIdeal K n j).height + 1 := by gcongr
      _ ≤ (zeroPrefixIdeal K n (j + 1)).height := hstep

lemma zeroPrefixIdeal_eq_vanishingIdeal_zero (n : ℕ) :
    zeroPrefixIdeal K n n = MvPolynomial.vanishingIdeal K {(0 : Fin n → K)} := by
  ext p
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
  simp only [zeroPrefixIdeal, RingHom.mem_ker, zeroPrefixHom]
  have h2 : MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin n => if i.val < n then (0 : MvPolynomial (Fin n) K) else MvPolynomial.X i) =
      MvPolynomial.C.comp (MvPolynomial.aeval (0 : Fin n → K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp [i.isLt]
  rw [h2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.C_eq_zero]

lemma exists_nontrivial_zero_fin [IsAlgClosed K] {R U : ℕ}
    (g : Fin R → MvPolynomial (Fin U) K)
    (hconst : ∀ i, MvPolynomial.constantCoeff (g i) = 0)
    (hlt : R < U) :
    ∃ y : Fin U → K, y ≠ 0 ∧ ∀ i, MvPolynomial.eval y (g i) = 0 := by
  classical
  by_contra hno
  push_neg at hno
  let s : Finset (MvPolynomial (Fin U) K) := Finset.univ.image g
  let I : Ideal (MvPolynomial (Fin U) K) := Ideal.span (s : Set (MvPolynomial (Fin U) K))
  have hzero : MvPolynomial.zeroLocus K I = {(0 : Fin U → K)} := by
    ext y
    rw [MvPolynomial.zeroLocus_span]
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hy
      by_contra hne
      obtain ⟨i, hi⟩ := hno y hne
      have hmem : g i ∈ (s : Set (MvPolynomial (Fin U) K)) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      have := hy (g i) hmem
      exact hi (by simpa [MvPolynomial.aeval_eq_eval] using this)
    · rintro rfl p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      have : MvPolynomial.aeval (0 : Fin U → K) (g i) = MvPolynomial.constantCoeff (g i) := by
        rw [← MvPolynomial.eval_zero]
        rfl
      rw [this, hconst i]
  have hrad : I.radical = MvPolynomial.vanishingIdeal K {(0 : Fin U → K)} := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) I, hzero]
  let m0 : Ideal (MvPolynomial (Fin U) K) := MvPolynomial.vanishingIdeal K {(0 : Fin U → K)}
  have hm0_min : m0 ∈ I.minimalPrimes := by
    refine ⟨⟨inferInstance, ?_⟩, ?_⟩
    · dsimp only [m0]
      rw [← hrad]
      exact Ideal.le_radical
    · rintro P ⟨hP, hIP⟩ _
      dsimp only [m0]
      rw [← hrad]
      exact hP.isRadical.radical_le_iff.mpr hIP
  have hle : m0.height ≤ s.card :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm0_min
  have hcard : s.card ≤ R := by
    simpa [s] using Finset.card_image_le (f := g) (s := (Finset.univ : Finset (Fin R)))
  have hge : (U : ℕ∞) ≤ m0.height := by
    have := le_height_zeroPrefixIdeal (K := K) (n := U) (j := U) le_rfl
    rwa [zeroPrefixIdeal_eq_vanishingIdeal_zero] at this
  have hUR : (U : ℕ∞) ≤ (R : ℕ∞) := hge.trans (hle.trans (Nat.cast_le.mpr hcard))
  have hUR' : U ≤ R := Nat.cast_le.mp hUR
  omega

lemma exists_nontrivial_zero_fintype [IsAlgClosed K] {α β : Type} [Fintype α] [Fintype β]
    (g : α → MvPolynomial β K)
    (hconst : ∀ i, MvPolynomial.constantCoeff (g i) = 0)
    (hlt : Fintype.card α < Fintype.card β) :
    ∃ y : β → K, y ≠ 0 ∧ ∀ i, MvPolynomial.eval y (g i) = 0 := by
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eβ : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let g' : Fin (Fintype.card α) → MvPolynomial (Fin (Fintype.card β)) K :=
    fun i => MvPolynomial.rename eβ (g (eα.symm i))
  have hconst' : ∀ i, MvPolynomial.constantCoeff (g' i) = 0 := by
    intro i
    simp [g', MvPolynomial.constantCoeff_rename, hconst]
  obtain ⟨y', hy'ne, hy'zero⟩ := exists_nontrivial_zero_fin g' hconst' hlt
  refine ⟨y' ∘ eβ, ?_, ?_⟩
  · intro h0
    apply hy'ne
    funext j
    have := congr_fun h0 (eβ.symm j)
    simpa using this
  · intro i
    have := hy'zero (eα i)
    simp only [g', Equiv.symm_apply_apply, MvPolynomial.eval_rename] at this
    exact this

end BaseCase

section Asymptotic

lemma exists_nat_sum_pow_lt (k n r C : ℕ) (d : Fin r → ℕ)
    (hbound : (∑ i : Fin r, d i ^ k) < n) :
    ∃ N : ℕ, (∑ i : Fin r, (d i * N + C + 1) ^ k) < n * (N + 1) ^ k := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨0, ?_⟩
    simpa using hbound
  · have h_lhs : Filter.Tendsto
        (fun N : ℕ => ∑ i : Fin r, ((d i : ℝ) + ((C + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k)
        Filter.atTop (nhds (∑ i : Fin r, (d i : ℝ) ^ k)) := by
      apply tendsto_finset_sum
      intro i _
      have h1 : Filter.Tendsto (fun N : ℕ => ((C + 1 : ℕ) : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have h2 : Filter.Tendsto (fun N : ℕ => (d i : ℝ) + ((C + 1 : ℕ) : ℝ) / (N : ℝ))
          Filter.atTop (nhds ((d i : ℝ) + 0)) := tendsto_const_nhds.add h1
      rw [add_zero] at h2
      exact h2.pow k
    have h_rhs : Filter.Tendsto
        (fun N : ℕ => (n : ℝ) * (1 + (1 : ℝ) / (N : ℝ)) ^ k)
        Filter.atTop (nhds (n : ℝ)) := by
      have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have h2 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) + (1 : ℝ) / (N : ℝ))
          Filter.atTop (nhds (1 + 0)) := tendsto_const_nhds.add h1
      rw [add_zero] at h2
      have h3 := (tendsto_const_nhds (x := (n : ℝ))).mul (h2.pow k)
      simpa using h3
    have hlt_real : (∑ i : Fin r, (d i : ℝ) ^ k) < (n : ℝ) := by
      exact_mod_cast hbound
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        (∑ i : Fin r, ((d i : ℝ) + ((C + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k) <
          (n : ℝ) * (1 + (1 : ℝ) / (N : ℝ)) ^ k ∧ 1 ≤ N :=
      (h_lhs.eventually_lt h_rhs hlt_real).and (Filter.eventually_ge_atTop 1)
    obtain ⟨N, hltN, hN1⟩ := hev.exists
    refine ⟨N, ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hNkpos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos hNpos k
    have hmul : (∑ i : Fin r, ((d i : ℝ) + ((C + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k) * (N : ℝ) ^ k <
        ((n : ℝ) * (1 + (1 : ℝ) / (N : ℝ)) ^ k) * (N : ℝ) ^ k :=
      mul_lt_mul_of_pos_right hltN hNkpos
    have hlhs_eq : (∑ i : Fin r, ((d i : ℝ) + ((C + 1 : ℕ) : ℝ) / (N : ℝ)) ^ k) * (N : ℝ) ^ k =
        ((∑ i : Fin r, (d i * N + C + 1) ^ k : ℕ) : ℝ) := by
      rw [Finset.sum_mul, Nat.cast_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← mul_pow]
      have hinner : ((d i : ℝ) + ((C + 1 : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ) =
          ((d i * N + C + 1 : ℕ) : ℝ) := by
        rw [add_mul, div_mul_cancel₀ _ hNpos.ne']
        push_cast
        ring
      rw [hinner, Nat.cast_pow]
    have hrhs_eq : ((n : ℝ) * (1 + (1 : ℝ) / (N : ℝ)) ^ k) * (N : ℝ) ^ k =
        ((n * (N + 1) ^ k : ℕ) : ℝ) := by
      rw [mul_assoc, ← mul_pow]
      have hinner : (1 + (1 : ℝ) / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hNpos.ne']
        push_cast
        ring
      rw [hinner]
      push_cast
      rfl
    rw [hlhs_eq, hrhs_eq] at hmul
    exact_mod_cast hmul

end Asymptotic

section BoxDegree

def InBox {k : ℕ} {A : Type*} [CommSemiring A] (B : ℕ) (p : MvPolynomial (Fin k) A) : Prop :=
  ∀ s ∈ p.support, ∀ u : Fin k, s u ≤ B

lemma inBox_zero {k B : ℕ} {A : Type*} [CommSemiring A] :
    InBox B (0 : MvPolynomial (Fin k) A) := by
  intro s hs
  simp at hs

lemma inBox_mono {k B₁ B₂ : ℕ} {A : Type*} [CommSemiring A] {p : MvPolynomial (Fin k) A}
    (h : B₁ ≤ B₂) (hp : InBox B₁ p) : InBox B₂ p :=
  fun s hs u => (hp s hs u).trans h

lemma inBox_add {k B : ℕ} {A : Type*} [CommSemiring A] {p q : MvPolynomial (Fin k) A}
    (hp : InBox B p) (hq : InBox B q) : InBox B (p + q) := by
  intro s hs u
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
  · exact hp s h u
  · exact hq s h u

lemma inBox_sum {k B : ℕ} {A : Type*} [CommSemiring A] {ι : Type*} (t : Finset ι)
    (f : ι → MvPolynomial (Fin k) A) (h : ∀ x ∈ t, InBox B (f x)) :
    InBox B (∑ x ∈ t, f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using inBox_zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact inBox_add (h a (Finset.mem_insert_self a t))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

lemma inBox_mul {k B₁ B₂ : ℕ} {A : Type*} [CommSemiring A] {p q : MvPolynomial (Fin k) A}
    (hp : InBox B₁ p) (hq : InBox B₂ q) : InBox (B₁ + B₂) (p * q) := by
  intro s hs u
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hs)
  simp only [Finsupp.coe_add, Pi.add_apply]
  exact Nat.add_le_add (hp s₁ hs₁ u) (hq s₂ hs₂ u)

lemma inBox_map {k B : ℕ} {A B' : Type*} [CommSemiring A] [CommSemiring B']
    (f : A →+* B') {p : MvPolynomial (Fin k) A} (hp : InBox B p) :
    InBox B (MvPolynomial.map f p) := by
  intro s hs u
  exact hp s (MvPolynomial.support_map_subset f p hs) u

lemma inBox_monomial {k B : ℕ} {A : Type*} [CommSemiring A]
    (s : Fin k →₀ ℕ) (h : ∀ u, s u ≤ B) (c : A) :
    InBox B (MvPolynomial.monomial s c) := by
  intro s' hs' u
  have heq : s' = s := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs')
  subst heq
  exact h u

lemma inBox_coeff_eq_zero {k B : ℕ} {A : Type*} [CommSemiring A] {p : MvPolynomial (Fin k) A}
    (hp : InBox B p) (s : Fin k →₀ ℕ) (hs : ¬ ∀ u, s u ≤ B) : p.coeff s = 0 := by
  by_contra hne
  exact hs (hp s (MvPolynomial.mem_support_iff.mpr hne))

end BoxDegree

section ListOfFinsupp

def listOfFinsupp {n : ℕ} (s : Fin n →₀ ℕ) : List (Fin n) :=
  (List.finRange n).flatMap (fun j => List.replicate (s j) j)

lemma listOfFinsupp_length {n : ℕ} (s : Fin n →₀ ℕ) :
    (listOfFinsupp s).length = s.sum (fun _ k => k) := by
  simp only [listOfFinsupp, List.length_flatMap, List.length_replicate]
  rw [← Fin.sum_univ_def, Finsupp.sum_fintype _ _ (fun _ => rfl)]

lemma listOfFinsupp_ne_nil {n : ℕ} {s : Fin n →₀ ℕ} (hs : s ≠ 0) :
    listOfFinsupp s ≠ [] := by
  intro hnil
  have hlen : (listOfFinsupp s).length = 0 := by rw [hnil]; rfl
  rw [listOfFinsupp_length, Finsupp.sum_fintype _ _ (fun _ => rfl)] at hlen
  have h0 : ∀ j : Fin n, s j = 0 := by
    intro j
    exact Finset.sum_eq_zero_iff.mp hlen j (Finset.mem_univ j)
  exact hs (Finsupp.ext h0)

lemma list_prod_flatMap {α R : Type*} [CommMonoid R] (l : List α) (g : α → List R) :
    (l.flatMap g).prod = (l.map (fun a => (g a).prod)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

lemma listOfFinsupp_prod {n : ℕ} {R : Type*} [CommMonoid R] (x : Fin n → R) (s : Fin n →₀ ℕ) :
    ((listOfFinsupp s).map x).prod = s.prod (fun j e => x j ^ e) := by
  simp only [listOfFinsupp, List.map_flatMap, List.map_replicate]
  rw [list_prod_flatMap]
  simp only [List.prod_replicate, ← Fin.prod_univ_def]
  symm
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

end ListOfFinsupp

section FractionFieldOfPoly

noncomputable def ratFuncSubfield {K F : Type*} [Field K] [Field F] [Algebra K F]
    {k : ℕ} (t : Fin k → F) (ht : AlgebraicIndependent K t) : IntermediateField K F where
  carrier := { x : F | ∃ p q : MvPolynomial (Fin k) K, q ≠ 0 ∧
    x = MvPolynomial.aeval t p / MvPolynomial.aeval t q }
  add_mem' := by
    rintro x y ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    have h1 : MvPolynomial.aeval t q₁ ≠ 0 := by
      intro h; exact hq₁ (ht (by simpa using h))
    have h2 : MvPolynomial.aeval t q₂ ≠ 0 := by
      intro h; exact hq₂ (ht (by simpa using h))
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ h1 h2]
    ring
  mul_mem' := by
    rintro x y ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
    refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  inv_mem' := by
    rintro x ⟨p, q, hq, rfl⟩
    by_cases hp : p = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      simp [hp]
    · refine ⟨q, p, hp, ?_⟩
      rw [inv_div]
  algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, one_ne_zero, by simp⟩

lemma adjoin_le_ratFuncSubfield {K F : Type*} [Field K] [Field F] [Algebra K F]
    {k : ℕ} (t : Fin k → F) (ht : AlgebraicIndependent K t) :
    IntermediateField.adjoin K (Set.range t) ≤ ratFuncSubfield t ht := by
  rw [IntermediateField.adjoin_le_iff]
  rintro x ⟨i, rfl⟩
  exact ⟨MvPolynomial.X i, 1, one_ne_zero, by simp⟩

lemma aeval_mem_adjoin {K F : Type*} [Field K] [Field F] [Algebra K F]
    {k : ℕ} (t : Fin k → F) (p : MvPolynomial (Fin k) K) :
    MvPolynomial.aeval t p ∈ IntermediateField.adjoin K (Set.range t) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa using (IntermediateField.adjoin K (Set.range t)).algebraMap_mem c
  | add p q hp hq =>
    rw [map_add]
    exact (IntermediateField.adjoin K (Set.range t)).add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact (IntermediateField.adjoin K (Set.range t)).mul_mem hp
      (IntermediateField.subset_adjoin K (Set.range t) ⟨i, rfl⟩)

end FractionFieldOfPoly

def mulPowList {M : Type*} {n : ℕ} [Zero M] (mulM : M → M → M) (X_vec : Fin n → M) :
    List (Fin n) → M
  | [] => 0
  | [j] => X_vec j
  | j :: j' :: js => mulM (X_vec j) (mulPowList mulM X_vec (j' :: js))

end OMA.P_mo_265286

open OMA.P_mo_265286

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_265286.main := by
  classical
  intro K F _ _ _ _ _ k n r htrdeg f d hnonzero hdegree hconstant hbound
  -- Step 1: Extract a transcendence basis t : Fin k → F
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis K F
  have hscard : s.card = k := by
    have h1 : Cardinal.mk (↥s) = Algebra.trdeg K F := hs.cardinalMk_eq_trdeg
    rw [htrdeg, Cardinal.mk_fintype, Fintype.card_coe] at h1
    exact Nat.cast_injective h1
  let e_s : Fin k ≃ ↥s := (Fintype.equivFinOfCardEq (by simp [hscard])).symm
  let t : Fin k → F := fun i => (e_s i : F)
  have ht_indep : AlgebraicIndependent K t := hs.1.comp e_s e_s.injective
  have ht_range : Set.range t = (s : Set F) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (e_s i).2
    · intro hx; exact ⟨e_s.symm ⟨x, hx⟩, by simp [t]⟩
  let E : IntermediateField K F := IntermediateField.adjoin K (Set.range t)
  have hE_alg : Algebra.IsAlgebraic E F := by
    have hrange : Set.range ((↑) : ↥s → F) = Set.range t := by
      rw [ht_range, Subtype.range_coe]
    change Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range t)) F
    rw [← hrange]
    exact hs.isAlgebraic_field
  have hE_ess : Algebra.EssFiniteType E F := Algebra.EssFiniteType.of_comp K E F
  haveI : Module.Finite E F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  -- Step 2: Polynomial evaluation map φ : K[t_1, ..., t_k] →ₐ[K] F
  let φ : MvPolynomial (Fin k) K →ₐ[K] F := MvPolynomial.aeval t
  have hφ_inj : Function.Injective φ := ht_indep
  have hφ_ne_zero : ∀ {p : MvPolynomial (Fin k) K}, p ≠ 0 → φ p ≠ 0 := by
    intro p hp h0
    exact hp (hφ_inj (by simpa using h0))
  have hE_frac : ∀ a : E, ∃ p q : MvPolynomial (Fin k) K, q ≠ 0 ∧ (a : F) = φ p / φ q :=
    fun a => adjoin_le_ratFuncSubfield t ht_indep a.2
  -- Step 3: Finite E-basis of F and clearing denominators of structure constants
  let m : ℕ := Module.finrank E F
  have hm : 0 < m := Module.finrank_pos
  let b : Module.Basis (Fin m) E F := Module.finBasis E F
  have hstruct_ex : ∀ (a c l : Fin m), ∃ p q : MvPolynomial (Fin k) K,
      q ≠ 0 ∧ (b.repr (b a * b c) l : F) = φ p / φ q :=
    fun a c l => hE_frac (b.repr (b a * b c) l)
  choose P_s Q_s hQ_s_ne hstruct_eq using hstruct_ex
  let g : MvPolynomial (Fin k) K :=
    ∏ a : Fin m, ∏ c : Fin m, ∏ l : Fin m, Q_s a c l
  have hg_ne : g ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ =>
      Finset.prod_ne_zero_iff.mpr fun c _ =>
        Finset.prod_ne_zero_iff.mpr fun l _ => hQ_s_ne a c l
  have hQ_s_dvd : ∀ a c l : Fin m, Q_s a c l ∣ g := by
    intro a c l
    have h1 : Q_s a c l ∣ ∏ l' : Fin m, Q_s a c l' :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
    have h2 : (∏ l' : Fin m, Q_s a c l') ∣ ∏ c' : Fin m, ∏ l' : Fin m, Q_s a c' l' :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ c)
    have h3 : (∏ c' : Fin m, ∏ l' : Fin m, Q_s a c' l') ∣ g :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    exact h1.trans (h2.trans h3)
  choose Q_s_cof hQ_s_cof using hQ_s_dvd
  let γ : Fin m → Fin m → Fin m → MvPolynomial (Fin k) K :=
    fun a c l => Q_s_cof a c l * P_s a c l
  let e : Fin m → F := fun a => φ g * b a
  have he_mul : ∀ a c : Fin m, e a * e c = ∑ l : Fin m, φ (γ a c l) * e l := by
    intro a c
    have hrepr : b a * b c = ∑ l : Fin m, (b.repr (b a * b c) l : F) * b l := by
      have := (b.sum_repr (b a * b c)).symm
      simpa [Algebra.smul_def] using this
    calc e a * e c = φ g * (φ g * (b a * b c)) := by simp only [e]; ring
      _ = φ g * (φ g * ∑ l : Fin m, (b.repr (b a * b c) l : F) * b l) := by
          congr 2
      _ = ∑ l : Fin m, (φ g * (b.repr (b a * b c) l : F)) * (φ g * b l) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l : Fin m, φ (γ a c l) * e l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          congr 1
          rw [hstruct_eq a c l, hQ_s_cof a c l, map_mul]
          have hq : φ (Q_s a c l) ≠ 0 := hφ_ne_zero (hQ_s_ne a c l)
          simp only [γ, map_mul]
          field_simp [hq]
  have he_indep : ∀ p : Fin m → MvPolynomial (Fin k) K,
      (∑ a : Fin m, φ (p a) * e a) = 0 → ∀ a : Fin m, p a = 0 := by
    intro p hp a
    have h1 : φ g * (∑ a' : Fin m, φ (p a') * b a') = 0 := by
      rw [Finset.mul_sum, ← hp]
      refine Finset.sum_congr rfl fun a' _ => ?_
      dsimp only [e]
      ring
    have h2 : (∑ a' : Fin m, φ (p a') * b a') = 0 :=
      (mul_eq_zero.mp h1).resolve_left (hφ_ne_zero hg_ne)
    let pE : Fin m → E := fun a' => ⟨φ (p a'), aeval_mem_adjoin t (p a')⟩
    have h3 : (∑ a' : Fin m, pE a' • b a') = 0 := by
      simpa [pE, Algebra.smul_def] using h2
    have h4 := Fintype.linearIndependent_iff.mp b.linearIndependent pE h3 a
    have h5 : φ (p a) = 0 := congrArg Subtype.val h4
    exact hφ_inj (by simpa using h5)
  -- Step 4: Clear denominators of the coefficients of f i
  have hcoeff_ex : ∀ (i : Fin r) (s : Fin n →₀ ℕ) (a : Fin m),
      ∃ p q : MvPolynomial (Fin k) K, q ≠ 0 ∧ (b.repr ((f i).coeff s) a : F) = φ p / φ q :=
    fun i s a => hE_frac (b.repr ((f i).coeff s) a)
  choose P_c Q_c hQ_c_ne hcoeff_eq using hcoeff_ex
  let h_den : MvPolynomial (Fin k) K :=
    ∏ i : Fin r, ∏ s ∈ (f i).support, ∏ a : Fin m, Q_c i s a
  have hh_ne : h_den ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun s _ =>
        Finset.prod_ne_zero_iff.mpr fun a _ => hQ_c_ne i s a
  have hQ_c_dvd : ∀ (i : Fin r) (s : Fin n →₀ ℕ), s ∈ (f i).support →
      ∀ a : Fin m, Q_c i s a ∣ h_den := by
    intro i s hs a
    have h1 : Q_c i s a ∣ ∏ a' : Fin m, Q_c i s a' :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    have h2 : (∏ a' : Fin m, Q_c i s a') ∣ ∏ s' ∈ (f i).support, ∏ a' : Fin m, Q_c i s' a' :=
      Finset.dvd_prod_of_mem _ hs
    have h3 : (∏ s' ∈ (f i).support, ∏ a' : Fin m, Q_c i s' a') ∣ h_den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact h1.trans (h2.trans h3)
  let c_coeff : Fin r → (Fin n →₀ ℕ) → Fin m → MvPolynomial (Fin k) K :=
    fun i s a => if hs : s ∈ (f i).support then (hQ_c_dvd i s hs a).choose * P_c i s a else 0
  have hc_coeff_eq : ∀ (i : Fin r) (s : Fin n →₀ ℕ), s ∈ (f i).support →
      φ (g * h_den) * (f i).coeff s = ∑ a : Fin m, φ (c_coeff i s a) * e a := by
    intro i s hs
    have hrepr : (f i).coeff s = ∑ a : Fin m, (b.repr ((f i).coeff s) a : F) * b a := by
      have := (b.sum_repr ((f i).coeff s)).symm
      simpa [Algebra.smul_def] using this
    calc φ (g * h_den) * (f i).coeff s
        = φ g * (φ h_den * ∑ a : Fin m, (b.repr ((f i).coeff s) a : F) * b a) := by
            rw [map_mul, mul_assoc]
            congr 2
      _ = ∑ a : Fin m, (φ h_den * (b.repr ((f i).coeff s) a : F)) * (φ g * b a) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : Fin m, φ (c_coeff i s a) * e a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1
            have hspec : h_den = Q_c i s a * (hQ_c_dvd i s hs a).choose :=
              (hQ_c_dvd i s hs a).choose_spec
            have hφ_den : φ h_den = φ (Q_c i s a) * φ (hQ_c_dvd i s hs a).choose := by
              rw [← map_mul, ← hspec]
            rw [hcoeff_eq i s a]
            simp only [c_coeff, dif_pos hs, map_mul]
            rw [hφ_den]
            have hq : φ (Q_c i s a) ≠ 0 := hφ_ne_zero (hQ_c_ne i s a)
            field_simp [hq]
  -- Step 5: Compute degree bounds M₀, M₁, C and choose N
  let maxDeg : MvPolynomial (Fin k) K → ℕ :=
    fun p => p.support.sup (fun β => Finset.univ.sup (fun u : Fin k => β u))
  have hinBox_maxDeg : ∀ p : MvPolynomial (Fin k) K, InBox (maxDeg p) p := by
    intro p β hβ u
    exact (Finset.le_sup (f := fun u : Fin k => β u) (Finset.mem_univ u)).trans
      (Finset.le_sup (f := fun β => Finset.univ.sup (fun u : Fin k => β u)) hβ)
  let M₀ : ℕ :=
    Finset.univ.sup fun a : Fin m =>
      Finset.univ.sup fun c : Fin m =>
        Finset.univ.sup fun l : Fin m => maxDeg (γ a c l)
  have hγ_box : ∀ a c l : Fin m, InBox M₀ (γ a c l) := by
    intro a c l
    refine inBox_mono ?_ (hinBox_maxDeg (γ a c l))
    exact (Finset.le_sup (f := fun l => maxDeg (γ a c l)) (Finset.mem_univ l)).trans <|
      (Finset.le_sup (f := fun c => Finset.univ.sup fun l => maxDeg (γ a c l))
        (Finset.mem_univ c)).trans
      (Finset.le_sup (f := fun a => Finset.univ.sup fun c =>
        Finset.univ.sup fun l => maxDeg (γ a c l)) (Finset.mem_univ a))
  let M₁ : ℕ :=
    Finset.univ.sup fun i : Fin r =>
      (f i).support.sup fun s =>
        Finset.univ.sup fun a : Fin m => maxDeg (c_coeff i s a)
  have hc_box : ∀ (i : Fin r) (s : Fin n →₀ ℕ), s ∈ (f i).support →
      ∀ a : Fin m, InBox M₁ (c_coeff i s a) := by
    intro i s hs a
    refine inBox_mono ?_ (hinBox_maxDeg (c_coeff i s a))
    exact (Finset.le_sup (f := fun a => maxDeg (c_coeff i s a)) (Finset.mem_univ a)).trans <|
      (Finset.le_sup (f := fun s => Finset.univ.sup fun a => maxDeg (c_coeff i s a)) hs).trans
      (Finset.le_sup (f := fun i => (f i).support.sup fun s =>
        Finset.univ.sup fun a => maxDeg (c_coeff i s a)) (Finset.mem_univ i))
  let D : ℕ := Finset.univ.sup d
  let C : ℕ := D * M₀ + M₁
  obtain ⟨N, hN⟩ := exists_nat_sum_pow_lt k n r C d hbound
  -- Step 6: Build the polynomial system over K in U_idx unknowns
  let U_idx : Type := Fin n × Fin m × (Fin k → Fin (N + 1))
  let R_idx : Type := Σ i : Fin r, Fin m × (Fin k → Fin (d i * N + C + 1))
  let A := MvPolynomial U_idx K
  let M := Fin m → MvPolynomial (Fin k) A
  let mulM : M → M → M := fun u v l =>
    ∑ a : Fin m, ∑ c : Fin m, u a * v c * MvPolynomial.map MvPolynomial.C (γ a c l)
  let evalM : (U_idx → K) → M → F := fun y u =>
    ∑ a : Fin m, φ (MvPolynomial.map (MvPolynomial.eval y) (u a)) * e a
  have hevalM_add : ∀ y (u v : M), evalM y (u + v) = evalM y u + evalM y v := by
    intro y u v
    change ∑ a : Fin m, φ (MvPolynomial.map (MvPolynomial.eval y) (u a + v a)) * e a =
      (∑ a : Fin m, φ (MvPolynomial.map (MvPolynomial.eval y) (u a)) * e a) +
      (∑ a : Fin m, φ (MvPolynomial.map (MvPolynomial.eval y) (v a)) * e a)
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  have hevalM_zero : ∀ y, evalM y 0 = 0 := by
    intro y
    change ∑ a : Fin m, φ (MvPolynomial.map (MvPolynomial.eval y) (0 : MvPolynomial (Fin k) A)) * e a = 0
    simp only [map_zero, zero_mul, Finset.sum_const_zero]
  have hevalM_sum : ∀ y {ι : Type} (t' : Finset ι) (u : ι → M),
      evalM y (∑ x ∈ t', u x) = ∑ x ∈ t', evalM y (u x) := by
    intro y ι t' u
    induction t' using Finset.induction_on with
    | empty => simp [hevalM_zero]
    | @insert x t' hx ih =>
      rw [Finset.sum_insert hx, hevalM_add, ih, Finset.sum_insert hx]
  have hevalM_mul : ∀ y (u v : M), evalM y (mulM u v) = evalM y u * evalM y v := by
    intro y u v
    simp only [evalM, mulM, map_sum, map_mul, MvPolynomial.map_map]
    have hmap : ∀ a c l,
        MvPolynomial.map ((MvPolynomial.eval y).comp MvPolynomial.C) (γ a c l) = γ a c l := by
      intro a c l
      have hcomp : (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id K := by
        ext x; simp
      rw [hcomp, MvPolynomial.map_id]
    simp_rw [hmap]
    calc ∑ l : Fin m,
            (∑ a : Fin m, ∑ c : Fin m,
              φ (MvPolynomial.map (MvPolynomial.eval y) (u a)) *
              φ (MvPolynomial.map (MvPolynomial.eval y) (v c)) *
              φ (γ a c l)) * e l
        = ∑ l : Fin m, ∑ a : Fin m, ∑ c : Fin m,
            φ (MvPolynomial.map (MvPolynomial.eval y) (u a)) *
            φ (MvPolynomial.map (MvPolynomial.eval y) (v c)) *
            (φ (γ a c l) * e l) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ a : Fin m, ∑ c : Fin m,
            φ (MvPolynomial.map (MvPolynomial.eval y) (u a)) *
            φ (MvPolynomial.map (MvPolynomial.eval y) (v c)) *
            (∑ l : Fin m, φ (γ a c l) * e l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ a : Fin m, ∑ c : Fin m,
            (φ (MvPolynomial.map (MvPolynomial.eval y) (u a)) * e a) *
            (φ (MvPolynomial.map (MvPolynomial.eval y) (v c)) * e c) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          rw [← he_mul a c]
          ring
      _ = (∑ a : Fin m, φ (MvPolynomial.map (MvPolynomial.eval y) (u a)) * e a) *
          (∑ c : Fin m, φ (MvPolynomial.map (MvPolynomial.eval y) (v c)) * e c) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
  have hmulM_box : ∀ {B₁ B₂ : ℕ} {u v : M},
      (∀ a, InBox B₁ (u a)) → (∀ c, InBox B₂ (v c)) →
      ∀ l, InBox (B₁ + B₂ + M₀) (mulM u v l) := by
    intro B₁ B₂ u v hu hv l
    apply inBox_sum
    intro a _
    apply inBox_sum
    intro c _
    exact inBox_mul (inBox_mul (hu a) (hv c)) (inBox_map MvPolynomial.C (hγ_box a c l))
  have hmulM_eval0_right : ∀ {u v : M},
      (∀ c, MvPolynomial.map (MvPolynomial.eval (0 : U_idx → K)) (v c) = 0) →
      ∀ l, MvPolynomial.map (MvPolynomial.eval (0 : U_idx → K)) (mulM u v l) = 0 := by
    intro u v hv l
    simp only [mulM, map_sum, map_mul, hv, mul_zero, zero_mul, Finset.sum_const_zero]
  -- Generic vector X_vec : Fin n → M
  let finToFinsupp : {B : ℕ} → (Fin k → Fin (B + 1)) → (Fin k →₀ ℕ) :=
    fun α => Finsupp.equivFunOnFinite.symm (fun u => (α u : ℕ))
  let X_vec : Fin n → M := fun j a =>
    ∑ α : Fin k → Fin (N + 1),
      MvPolynomial.monomial (finToFinsupp α) (MvPolynomial.X (j, a, α))
  have hX_box : ∀ j a, InBox N (X_vec j a) := by
    intro j a
    apply inBox_sum
    intro α _
    apply inBox_monomial
    intro u
    exact Nat.lt_succ_iff.mp (α u).isLt
  have hX_eval0 : ∀ j a, MvPolynomial.map (MvPolynomial.eval (0 : U_idx → K)) (X_vec j a) = 0 := by
    intro j a
    simp [X_vec]
  -- Product over a list of variables
  have hmulPowList_eval : ∀ (y : U_idx → K) (L : List (Fin n)), L ≠ [] →
      evalM y (mulPowList mulM X_vec L) = (L.map (fun j => evalM y (X_vec j))).prod := by
    intro y L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons j rest ih =>
      cases rest with
      | nil =>
        intro _
        simp [mulPowList]
      | cons j' js =>
        intro _
        simp only [mulPowList, List.map_cons, List.prod_cons]
        rw [hevalM_mul, ih (List.cons_ne_nil j' js)]
        rfl
  have hmulPowList_box : ∀ (L : List (Fin n)), L ≠ [] →
      ∀ a, InBox (L.length * N + (L.length - 1) * M₀) (mulPowList mulM X_vec L a) := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons j rest ih =>
      cases rest with
      | nil =>
        intro _ a
        simpa [mulPowList] using hX_box j a
      | cons j' js =>
        intro _ a
        have hih := ih (List.cons_ne_nil j' js)
        have h1 := hmulM_box (hX_box j) hih a
        change InBox _ (mulM (X_vec j) (mulPowList mulM X_vec (j' :: js)) a)
        refine inBox_mono ?_ h1
        simp only [List.length_cons, Nat.add_sub_cancel]
        exact le_of_eq (by ring)
  have hmulPowList_eval0 : ∀ (L : List (Fin n)), L ≠ [] →
      ∀ a, MvPolynomial.map (MvPolynomial.eval (0 : U_idx → K)) (mulPowList mulM X_vec L a) = 0 := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons j rest ih =>
      cases rest with
      | nil =>
        intro _ a
        exact hX_eval0 j a
      | cons j' js =>
        intro _ a
        exact hmulM_eval0_right (ih (List.cons_ne_nil j' js)) a
  -- Now define F_vec i : M
  let c_vec : Fin r → (Fin n →₀ ℕ) → M :=
    fun i s a => MvPolynomial.map MvPolynomial.C (c_coeff i s a)
  let F_vec : Fin r → M := fun i =>
    ∑ s ∈ (f i).support, mulM (c_vec i s) (mulPowList mulM X_vec (listOfFinsupp s))
  have hs_ne_zero : ∀ (i : Fin r) (s : Fin n →₀ ℕ), s ∈ (f i).support → s ≠ 0 := by
    intro i s hs h0
    subst h0
    have hcoeff0 : (f i).coeff 0 = 0 := by
      simpa [MvPolynomial.constantCoeff_eq] using hconstant i
    exact MvPolynomial.mem_support_iff.mp hs hcoeff0
  have hF_eval : ∀ (y : U_idx → K) (i : Fin r),
      evalM y (F_vec i) = φ (g * h_den) * MvPolynomial.eval (fun j => evalM y (X_vec j)) (f i) := by
    intro y i
    simp only [F_vec]
    rw [hevalM_sum, MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hevalM_mul, hmulPowList_eval y _ (listOfFinsupp_ne_nil (hs_ne_zero i s hs)),
      listOfFinsupp_prod]
    have hc_ev : evalM y (c_vec i s) = φ (g * h_den) * (f i).coeff s := by
      rw [hc_coeff_eq i s hs]
      simp only [evalM, c_vec, MvPolynomial.map_map]
      have hcomp : (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id K := by
        ext x; simp
      simp [hcomp, MvPolynomial.map_id]
    rw [hc_ev, mul_assoc, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hF_box : ∀ (i : Fin r) (a : Fin m), InBox (d i * N + C) (F_vec i a) := by
    intro i a
    have hsum_apply : F_vec i a =
        ∑ s ∈ (f i).support, mulM (c_vec i s) (mulPowList mulM X_vec (listOfFinsupp s)) a :=
      Finset.sum_apply a (f i).support _
    rw [hsum_apply]
    apply inBox_sum
    intro s hs
    have hlen_le : (listOfFinsupp s).length ≤ d i := by
      rw [listOfFinsupp_length, ← hdegree i, MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hs
    have hdi_le_D : d i ≤ D := Finset.le_sup (f := d) (Finset.mem_univ i)
    have h1 : ∀ a', InBox M₁ (c_vec i s a') := fun a' =>
      inBox_map MvPolynomial.C (hc_box i s hs a')
    have h2 := hmulM_box h1 (hmulPowList_box (listOfFinsupp s)
      (listOfFinsupp_ne_nil (hs_ne_zero i s hs))) a
    refine inBox_mono ?_ h2
    have hlen_pos : 1 ≤ (listOfFinsupp s).length :=
      List.length_pos_of_ne_nil (listOfFinsupp_ne_nil (hs_ne_zero i s hs))
    have hmul1 : (listOfFinsupp s).length * N ≤ d i * N := Nat.mul_le_mul_right N hlen_le
    have hmul2 : ((listOfFinsupp s).length - 1) * M₀ + M₀ ≤ D * M₀ := by
      have hsub : (listOfFinsupp s).length - 1 + 1 = (listOfFinsupp s).length :=
        Nat.sub_add_cancel hlen_pos
      calc ((listOfFinsupp s).length - 1) * M₀ + M₀
          = ((listOfFinsupp s).length - 1 + 1) * M₀ := by ring
        _ = (listOfFinsupp s).length * M₀ := by rw [hsub]
        _ ≤ d i * M₀ := Nat.mul_le_mul_right M₀ hlen_le
        _ ≤ D * M₀ := Nat.mul_le_mul_right M₀ hdi_le_D
    dsimp only [C]
    omega
  have hF_eval0 : ∀ (i : Fin r) (a : Fin m),
      MvPolynomial.map (MvPolynomial.eval (0 : U_idx → K)) (F_vec i a) = 0 := by
    intro i a
    have hsum_apply : F_vec i a =
        ∑ s ∈ (f i).support, mulM (c_vec i s) (mulPowList mulM X_vec (listOfFinsupp s)) a :=
      Finset.sum_apply a (f i).support _
    rw [hsum_apply, map_sum]
    apply Finset.sum_eq_zero
    intro s hs
    exact hmulM_eval0_right (hmulPowList_eval0 (listOfFinsupp s)
      (listOfFinsupp_ne_nil (hs_ne_zero i s hs))) a
  -- Step 7: Extract the equations eqPoly : R_idx → MvPolynomial U_idx K
  let eqPoly : R_idx → MvPolynomial U_idx K :=
    fun ⟨i, a, β⟩ => (F_vec i a).coeff (finToFinsupp β)
  have heqPoly_const : ∀ idx : R_idx, MvPolynomial.constantCoeff (eqPoly idx) = 0 := by
    rintro ⟨i, a, β⟩
    rw [← MvPolynomial.eval_zero]
    have h := congrArg (fun p => p.coeff (finToFinsupp β)) (hF_eval0 i a)
    simpa [eqPoly, MvPolynomial.coeff_map] using h
  have hcard_lt : Fintype.card R_idx < Fintype.card U_idx := by
    have hR : Fintype.card R_idx = m * ∑ i : Fin r, (d i * N + C + 1) ^ k := by
      simp [R_idx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_pi, Finset.mul_sum]
    have hU : Fintype.card U_idx = m * (n * (N + 1) ^ k) := by
      simp [U_idx, Fintype.card_prod, Fintype.card_pi]
      ring
    rw [hR, hU]
    exact Nat.mul_lt_mul_of_pos_left hN hm
  -- Step 8: Solve over K using the base case and lift back to F
  obtain ⟨y, hy_ne, hy_zero⟩ := exists_nontrivial_zero_fintype eqPoly heqPoly_const hcard_lt
  let x : Fin n → F := fun j => evalM y (X_vec j)
  refine ⟨x, ?_, ?_⟩
  · -- x ≠ 0
    intro hx0
    apply hy_ne
    funext ⟨j, a, α⟩
    have hj0 : evalM y (X_vec j) = 0 := congr_fun hx0 j
    have ha0 : MvPolynomial.map (MvPolynomial.eval y) (X_vec j a) = 0 :=
      he_indep (fun a' => MvPolynomial.map (MvPolynomial.eval y) (X_vec j a')) hj0 a
    have hcoeff0 := congrArg (fun p => p.coeff (finToFinsupp α)) ha0
    simp only [MvPolynomial.coeff_zero, MvPolynomial.coeff_map, X_vec,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hcoeff0
    have hfin_inj : Function.Injective (finToFinsupp (B := N)) := by
      intro α₁ α₂ hα
      funext u
      have hu := congrArg (fun (s : Fin k →₀ ℕ) => Finsupp.equivFunOnFinite s u) hα
      simp only [finToFinsupp, Equiv.apply_symm_apply] at hu
      exact Fin.ext hu
    rw [Finset.sum_eq_single α] at hcoeff0
    · simpa using hcoeff0
    · intro α' _ hne
      rw [if_neg (fun heq => hne (hfin_inj heq))]
    · intro hnotmem
      exact absurd (Finset.mem_univ α) hnotmem
  · -- ∀ i, eval x (f i) = 0
    intro i
    have hF0 : ∀ a : Fin m, MvPolynomial.map (MvPolynomial.eval y) (F_vec i a) = 0 := by
      intro a
      ext β
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
      by_cases hβ : ∀ u : Fin k, β u ≤ d i * N + C
      · let β' : Fin k → Fin (d i * N + C + 1) := fun u => ⟨β u, Nat.lt_succ_of_le (hβ u)⟩
        have hβeq : finToFinsupp β' = β := by
          ext u
          simp [finToFinsupp, β']
        rw [← hβeq]
        exact hy_zero ⟨i, a, β'⟩
      · rw [inBox_coeff_eq_zero (hF_box i a) β hβ, map_zero]
    have hev0 : evalM y (F_vec i) = 0 := by
      simp [evalM, hF0]
    rw [hF_eval y i] at hev0
    exact (mul_eq_zero.mp hev0).resolve_left (hφ_ne_zero (mul_ne_zero hg_ne hh_ne))
