import OMAStatements.S_arxiv_2102_12383
import Mathlib

namespace OMA.P_arxiv_2102_12383

open Finset OMA.S_arxiv_2102_12383

lemma two_ne_zero_of_ringChar_ne_two (F : Type*) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro h2
  have h2' : ((2 : ℕ) : F) = 0 := by simpa using h2
  have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).1 h2'
  have hne0 : ringChar F ≠ 0 := by
    intro h0
    have hsub_eq : ∀ {a b : ℕ}, a ≤ b → ((a : F) = (b : F)) → a = b := by
      intro a b hle hab
      have hsub : ((b - a : ℕ) : F) = 0 := by
        rw [Nat.cast_sub hle, hab, sub_self]
      have hdvd' : ringChar F ∣ b - a := (ringChar.spec F (b - a)).1 hsub
      rw [h0, zero_dvd_iff] at hdvd'
      omega
    have hinj : Function.Injective (fun n : ℕ => (n : F)) := by
      intro a b hab
      rcases le_total a b with hle | hle
      · exact hsub_eq hle hab
      · exact (hsub_eq hle hab.symm).symm
    haveI : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  have hne1 : ringChar F ≠ 1 := by
    intro h1
    have h10 : (1 : F) = 0 := by
      have := (ringChar.spec F (1 : ℕ)).2 (by simp [h1])
      simpa using this
    exact one_ne_zero h10
  have hle2 : ringChar F ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

lemma one_ne_neg_one_of_two_ne_zero {F : Type*} [Ring F] (h2 : (2 : F) ≠ 0) :
    (1 : F) ≠ -1 := by
  intro h
  apply h2
  calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
    _ = 1 + (-1) := by nth_rw 2 [h]
    _ = 0 := add_neg_cancel 1

lemma exists_non_square {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) :
    ∃ c : F, ∀ x : F, x ^ 2 ≠ c := by
  have hnotinj : ¬ Function.Injective (fun x : F => x ^ 2) := by
    intro hinj
    apply one_ne_neg_one_of_two_ne_zero h2
    exact hinj (by simp)
  have hnotsurj : ¬ Function.Surjective (fun x : F => x ^ 2) :=
    fun hsurj => hnotinj (Finite.injective_iff_surjective.2 hsurj)
  rw [Function.Surjective] at hnotsurj
  push_neg at hnotsurj
  exact hnotsurj

lemma legendre_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    legendre F 0 = 0 := by
  unfold legendre
  have hfilt : univ.filter (fun x : F => x ^ 2 = 0) = {0} := by
    ext x
    simp [sq_eq_zero_iff]
  rw [hfilt, card_singleton]
  norm_num

lemma legendre_sq_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {u : F} (hu : u ≠ 0) (b : F) :
    legendre F (u ^ 2 * b) = legendre F b := by
  unfold legendre
  have hcard : (univ.filter fun x : F => x ^ 2 = u ^ 2 * b).card =
      (univ.filter fun x : F => x ^ 2 = b).card := by
    refine card_bij (fun x _ => u⁻¹ * x) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      calc (u⁻¹ * x) ^ 2 = u⁻¹ ^ 2 * x ^ 2 := mul_pow _ _ 2
        _ = u⁻¹ ^ 2 * (u ^ 2 * b) := by rw [hx]
        _ = (u⁻¹ * u) ^ 2 * b := by ring
        _ = b := by rw [inv_mul_cancel₀ hu, one_pow, one_mul]
    · intro x₁ _ x₂ _ h
      exact mul_left_cancel₀ (inv_ne_zero hu) h
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨u * y, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        rw [mul_pow, hy]
      · rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  rw [hcard]

lemma legendre_of_sq_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {a y : F} (ha : a ≠ 0) (hy : y ^ 2 = a) :
    legendre F a = 1 := by
  unfold legendre
  have hy0 : y ≠ 0 := by
    intro h0
    apply ha
    rw [← hy, h0, zero_pow (by norm_num)]
  have hyneg : y ≠ -y := by
    intro h
    apply h2
    have hmul : y * 2 = 0 := by
      calc y * 2 = y + y := by ring
        _ = y + (-y) := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel y
    exact (mul_eq_zero.1 hmul).resolve_left hy0
  have hfilt : univ.filter (fun x : F => x ^ 2 = a) = {y, -y} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [← hy, sq_eq_sq_iff_eq_or_eq_neg]
  rw [hfilt, card_pair hyneg]
  norm_num

lemma legendre_of_not_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : F} (hna : ∀ x : F, x ^ 2 ≠ a) :
    legendre F a = -1 := by
  unfold legendre
  have hfilt : univ.filter (fun x : F => x ^ 2 = a) = ∅ := by
    ext x
    simp [hna x]
  rw [hfilt, card_empty]
  norm_num

lemma mul_non_square_is_square {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {c a : F}
    (hc : ∀ x : F, x ^ 2 ≠ c) (ha : ∀ x : F, x ^ 2 ≠ a) :
    ∃ z : F, z ^ 2 = c * a := by
  have hc0 : c ≠ 0 := fun h => hc 0 (by simp [h])
  have ha0 : a ≠ 0 := fun h => ha 0 (by simp [h])
  let c' : Fˣ := Units.mk0 c hc0
  let a' : Fˣ := Units.mk0 a ha0
  let sqHom : Fˣ →* Fˣ :=
    { toFun := fun u => u ^ 2
      map_one' := one_pow 2
      map_mul' := fun x y => mul_pow x y 2 }
  let H : Subgroup Fˣ := sqHom.range
  have hker : (sqHom.ker : Set Fˣ) = {1, -1} := by
    ext u
    simp only [MonoidHom.mem_ker, Set.mem_insert_iff, Set.mem_singleton_iff, sqHom,
      MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · intro hu
      have hu' : (u : F) ^ 2 = (1 : F) ^ 2 := by
        simpa using congrArg (fun v : Fˣ => (v : F)) hu
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hu' with h | h
      · left; exact Units.ext h
      · right; exact Units.ext h
    · rintro (rfl | rfl) <;> simp
  have h1neg : (1 : Fˣ) ≠ -1 := by
    intro h
    apply one_ne_neg_one_of_two_ne_zero h2
    exact congrArg (fun v : Fˣ => (v : F)) h
  have hker_card : Fintype.card sqHom.ker = 2 := by
    have : (univ.filter (· ∈ sqHom.ker) : Finset Fˣ) = {1, -1} := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      exact Set.ext_iff.1 hker u
    have hcard : Fintype.card {u : Fˣ // u ∈ sqHom.ker} =
        (univ.filter (· ∈ sqHom.ker) : Finset Fˣ).card :=
      Fintype.card_of_subtype _ (fun _ => by simp)
    change Fintype.card {u : Fˣ // u ∈ sqHom.ker} = 2
    rw [hcard, this, card_pair h1neg]
  have hF_card : Fintype.card Fˣ = Fintype.card H * 2 := by
    have h1 := Subgroup.card_mul_index sqHom.ker
    have heq : sqHom.ker.index = Fintype.card H := by
      have e : (Fˣ ⧸ sqHom.ker) ≃* H := QuotientGroup.quotientKerEquivRange sqHom
      rw [Subgroup.index, Nat.card_eq_fintype_card, Fintype.card_congr e.toEquiv]
    simp only [Nat.card_eq_fintype_card] at h1
    rw [heq, hker_card] at h1
    linarith
  let Hfin : Finset Fˣ := univ.filter (· ∈ H)
  have hHfin_card : Hfin.card = Fintype.card H := by
    simpa [Hfin] using (Fintype.card_subtype (· ∈ H)).symm
  have hc'_not : c' ∉ H := by
    rintro ⟨u, hu⟩
    apply hc (u : F)
    have : (u ^ 2 : Fˣ) = c' := hu
    simpa [c', sqHom] using congrArg (fun v : Fˣ => (v : F)) this
  have ha'_not : a' ∉ H := by
    rintro ⟨u, hu⟩
    apply ha (u : F)
    have : (u ^ 2 : Fˣ) = a' := hu
    simpa [a', sqHom] using congrArg (fun v : Fˣ => (v : F)) this
  let cHfin : Finset Fˣ := Hfin.image (c' * ·)
  have hcHfin_card : cHfin.card = Hfin.card :=
    card_image_of_injective Hfin (mul_right_injective c')
  have hdisj : Disjoint Hfin cHfin := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [cHfin, mem_image, Hfin, mem_filter, mem_univ, true_and] at hx1 hx2
    rcases hx2 with ⟨y, hy, hxy⟩
    apply hc'_not
    have : c' = x * y⁻¹ := eq_mul_inv_of_mul_eq hxy
    rw [this]
    exact H.mul_mem hx1 (H.inv_mem hy)
  have huniv : Hfin ∪ cHfin = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_union_of_disjoint hdisj, hcHfin_card, hHfin_card, hF_card]
    ring
  have ha'_in : a' ∈ Hfin ∪ cHfin := by rw [huniv]; exact mem_univ a'
  rcases mem_union.1 ha'_in with ha_in | ha_cin
  · exact False.elim (ha'_not (by simpa [Hfin] using ha_in))
  · simp only [cHfin, mem_image, Hfin, mem_filter, mem_univ, true_and] at ha_cin
    rcases ha_cin with ⟨y, ⟨u, hu⟩, hca⟩
    refine ⟨(c' * u : Fˣ), ?_⟩
    have hmul : (c' * u : Fˣ) ^ 2 = c' * a' := by
      calc (c' * u) ^ 2 = c' ^ 2 * u ^ 2 := mul_pow c' u 2
        _ = c' * c' * u ^ 2 := by rw [sq]
        _ = c' * (c' * u ^ 2) := mul_assoc _ _ _
        _ = c' * (c' * y) := by rw [← hu]; rfl
        _ = c' * a' := by rw [hca]
    simpa [c', a'] using congrArg (fun v : Fˣ => (v : F)) hmul

lemma legendre_mul_non_square {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {c : F} (hc : ∀ x : F, x ^ 2 ≠ c) (a : F) :
    legendre F (c * a) = - legendre F a := by
  by_cases ha0 : a = 0
  · subst ha0
    simp [legendre_zero]
  · have hc0 : c ≠ 0 := fun h => hc 0 (by simp [h])
    by_cases hsq : ∃ y : F, y ^ 2 = a
    · rcases hsq with ⟨y, hy⟩
      rw [legendre_of_sq_ne_zero h2 ha0 hy]
      refine legendre_of_not_sq (fun z hz => ?_)
      have hy0 : y ≠ 0 := fun h => ha0 (by rw [← hy, h, zero_pow (by norm_num)])
      apply hc (z * y⁻¹)
      calc (z * y⁻¹) ^ 2 = z ^ 2 * (y ^ 2)⁻¹ := by rw [mul_pow, inv_pow]
        _ = (c * a) * a⁻¹ := by rw [hz, hy]
        _ = c := by rw [mul_assoc, mul_inv_cancel₀ ha0, mul_one]
    · push_neg at hsq
      rw [legendre_of_not_sq hsq]
      obtain ⟨z, hz⟩ := mul_non_square_is_square h2 hc hsq
      rw [legendre_of_sq_ne_zero h2 (mul_ne_zero hc0 ha0) hz]
      norm_num

lemma aeval_smul_of_isHomogeneous {F : Type*} [CommRing F] {N D : ℕ}
    {P : MvPolynomial (Fin N) ℤ} (hP : P.IsHomogeneous D) (c : F) (α : Fin N → F) :
    MvPolynomial.aeval (fun i => c * α i) P = c ^ D * MvPolynomial.aeval α P := by
  have hQ : (MvPolynomial.map (Int.castRingHom F) P).IsHomogeneous D := hP.map (Int.castRingHom F)
  have hev : ∀ β : Fin N → F,
      MvPolynomial.aeval β P = MvPolynomial.eval β (MvPolynomial.map (Int.castRingHom F) P) := by
    intro β
    rw [MvPolynomial.aeval_def, MvPolynomial.eval_map]
    congr 1
  rw [hev, hev]
  set Q := MvPolynomial.map (Int.castRingHom F) P
  simp only [MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdeg : (Finsupp.weight 1) d = D := hQ (MvPolynomial.mem_support_iff.1 hd)
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] at hdeg
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdeg]
  ring

end OMA.P_arxiv_2102_12383

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_12383.main := by
  intro F _ _ _ hchar N P D hP hD
  have h2 : (2 : F) ≠ 0 := OMA.P_arxiv_2102_12383.two_ne_zero_of_ringChar_ne_two F hchar
  obtain ⟨c, hc⟩ := OMA.P_arxiv_2102_12383.exists_non_square h2
  have hc0 : c ≠ 0 := fun h => hc 0 (by simp [h])
  rcases hD with ⟨k, rfl⟩
  have hsum_eq : OMA.S_arxiv_2102_12383.legendreSum F P =
      ∑ α : Fin N → F, OMA.S_arxiv_2102_12383.legendre F (MvPolynomial.aeval (fun i => c * α i) P) := by
    unfold OMA.S_arxiv_2102_12383.legendreSum
    refine (Fintype.sum_equiv (Equiv.piCongrRight (fun _ => Equiv.mulLeft₀ c hc0)) _ _ (fun α => ?_)).symm
    rfl
  have hsum_neg : OMA.S_arxiv_2102_12383.legendreSum F P =
      - OMA.S_arxiv_2102_12383.legendreSum F P := by
    calc OMA.S_arxiv_2102_12383.legendreSum F P
      _ = ∑ α : Fin N → F, OMA.S_arxiv_2102_12383.legendre F (MvPolynomial.aeval (fun i => c * α i) P) :=
        hsum_eq
      _ = ∑ α : Fin N → F, OMA.S_arxiv_2102_12383.legendre F (c ^ (2 * k + 1) * MvPolynomial.aeval α P) := by
        congr 1; ext α
        rw [OMA.P_arxiv_2102_12383.aeval_smul_of_isHomogeneous hP c α]
      _ = ∑ α : Fin N → F, OMA.S_arxiv_2102_12383.legendre F ((c ^ k) ^ 2 * (c * MvPolynomial.aeval α P)) := by
        congr 1; ext α; congr 1; ring
      _ = ∑ α : Fin N → F, OMA.S_arxiv_2102_12383.legendre F (c * MvPolynomial.aeval α P) := by
        congr 1; ext α
        exact OMA.P_arxiv_2102_12383.legendre_sq_mul (pow_ne_zero k hc0) _
      _ = ∑ α : Fin N → F, - OMA.S_arxiv_2102_12383.legendre F (MvPolynomial.aeval α P) := by
        congr 1; ext α
        exact OMA.P_arxiv_2102_12383.legendre_mul_non_square h2 hc _
      _ = - OMA.S_arxiv_2102_12383.legendreSum F P := by
        rw [Finset.sum_neg_distrib]
        rfl
  omega
