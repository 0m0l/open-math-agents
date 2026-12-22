import OMAStatements.S_mo_452828

open OMA.S_mo_452828
open Polynomial

namespace OMA.P_mo_452828

noncomputable abbrev RR := ↥(reesAlgebra Isq)

noncomputable abbrev c (p : RR) (n : ℕ) := (p : ℂ[X][X]).coeff n

lemma powmem (p : ℂ[X]) (n : ℕ) : p ∈ Isq ^ n ↔ X ^ (2*n) ∣ p := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_mul]

lemma cdvd (p : RR) (n : ℕ) : X ^ (2*n) ∣ c p n :=
  (powmem _ _).mp ((mem_reesAlgebra_iff Isq _).mp p.property n)

noncomputable def K : Ideal RR where
  carrier := {p | X ^ 2 ∣ c p 0 ∧ X ^ 3 ∣ c p 1}
  zero_mem' := by simp [c]
  add_mem' := by
    intro p q hp hq
    change X ^ 2 ∣ c p 0 + c q 0 ∧ X ^ 3 ∣ c p 1 + c q 1
    exact ⟨dvd_add hp.1 hq.1, dvd_add hp.2 hq.2⟩
  smul_mem' := by
    intro a p hp
    change X ^ 2 ∣ ((a : ℂ[X][X]) * p).coeff 0 ∧
      X ^ 3 ∣ ((a : ℂ[X][X]) * p).coeff 1
    rw [mul_coeff_zero, mul_coeff_one]
    refine ⟨dvd_mul_of_dvd_right hp.1 _, dvd_add (dvd_mul_of_dvd_right hp.2 _) ?_⟩
    have h : X ^ 2 * X ^ 2 ∣ c a 1 * c p 0 :=
      mul_dvd_mul (by simpa using cdvd a 1) hp.1
    exact (pow_dvd_pow X (by decide : 3 ≤ 4)).trans (by simpa only [← pow_add] using h)

lemma kmem (p : RR) : p ∈ K ↔ X ^ 2 ∣ c p 0 ∧ X ^ 3 ∣ c p 1 := Iff.rfl

lemma IRle : IR ≤ K := by
  change Ideal.map _ (Ideal.span {X ^ 2}) ≤ K
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  change X ^ 2 ∣ (C (X ^ 2 : ℂ[X])).coeff 0 ∧ X ^ 3 ∣ (C (X ^ 2 : ℂ[X])).coeff 1
  rw [coeff_C_zero, coeff_C_succ]
  exact ⟨dvd_rfl, dvd_zero _⟩

noncomputable abbrev J : Ideal Abar := K.map (Ideal.Quotient.mk IR)

lemma jmem (p : RR) : Ideal.Quotient.mk IR p ∈ J ↔ p ∈ K := by
  change p ∈ Ideal.comap (Ideal.Quotient.mk IR) J ↔ p ∈ K
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    sup_eq_left.mpr IRle]

lemma ddvd (δ : Derivation ℂ ℂ[X] ℂ[X]) (p : ℂ[X]) (m : ℕ)
    (h : X ^ (m+1) ∣ p) : X ^ m ∣ δ p := by
  have he : δ = Polynomial.mkDerivation ℂ (δ X) :=
    Polynomial.derivation_ext (by simp)
  rw [he, Polynomial.mkDerivation_apply, smul_eq_mul]
  apply dvd_mul_of_dvd_left
  rw [X_pow_dvd_iff] at h ⊢
  intro i hi
  rw [coeff_derivative, h (i+1) (by omega), zero_mul]

lemma shiftExists (p : RR) : ∃ q : RR, ∀ n, c q n = derivative (c p (n+1)) := by
  let f : ℂ[X][X] := ∑ i ∈ Finset.range (p.val.natDegree+1),
    monomial i (derivative (c p (i+1)))
  have hf (n : ℕ) : f.coeff n = derivative (c p (n+1)) := by
    classical
    simp only [f, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [show c p (n+1) = 0 from coeff_eq_zero_of_natDegree_lt (by omega), derivative_zero]
  refine ⟨⟨f, (mem_reesAlgebra_iff Isq f).2 ?_⟩, hf⟩
  intro n
  rw [hf, powmem]
  change X ^ (2*n) ∣ (Polynomial.derivative' : Derivation ℂ ℂ[X] ℂ[X]) (c p (n+1))
  exact ddvd _ _ _ ((pow_dvd_pow X (by omega)).trans (cdvd p (n+1)))

lemma zero2 (p : ℂ[X]) : X ^ 2 ∣ p ↔ p.coeff 0 = 0 ∧ p.coeff 1 = 0 := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide)⟩
  · intro h i hi
    interval_cases i <;> simp_all

lemma zero3 (p : RR) : X ^ 3 ∣ c p 1 ↔ (c p 1).coeff 2 = 0 := by
  have h := (zero2 _).mp (by simpa using cdvd p 1)
  rw [X_pow_dvd_iff]
  constructor
  · intro a
    exact a 2 (by decide)
  · intro a i hi
    interval_cases i <;> simp_all

noncomputable def F : RR →ₗ[ℂ] ℂ × ℂ × ℂ where
  toFun p := ((c p 0).coeff 0, (c p 0).coeff 1, (c p 1).coeff 2)
  map_add' p q := by ext <;> simp [c, coeff_add]
  map_smul' r p := by
    ext <;> simp [c, Subalgebra.coe_smul, coeff_smul, smul_eq_mul]

lemma kerF : LinearMap.ker F = K.restrictScalars ℂ := by
  ext p
  change F p = 0 ↔ p ∈ K
  rw [kmem, zero2, zero3]
  simp [F, and_assoc]

lemma surjF : Function.Surjective F := by
  rintro ⟨a,b,d⟩
  let f : ℂ[X][X] := C (C a + monomial 1 b) + monomial 1 (monomial 2 d)
  have hf : f ∈ reesAlgebra Isq := by
    apply add_mem
    · exact (reesAlgebra Isq).algebraMap_mem (C a + monomial 1 b)
    · apply reesAlgebra.monomial_mem.mpr
      rw [powmem]
      exact ⟨C d, by rw [← C_mul_X_pow_eq_monomial, mul_comm (C d)]⟩
  refine ⟨⟨f,hf⟩, ?_⟩
  ext <;> simp [F, c, f, coeff_monomial]

end OMA.P_mo_452828

open OMA.P_mo_452828

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_452828.main := by
  refine ⟨J, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    exact Ideal.mem_span_singleton.mpr ((kmem p).mp ((jmem p).mp hp)).1
  · intro δ p q h hp
    have hp' := (kmem p).mp ((jmem p).mp hp)
    apply (jmem q).mpr
    refine (kmem q).mpr ⟨?_, ?_⟩
    · rw [show c q 0 = δ (c p 1) from h 0]
      exact ddvd δ _ 2 hp'.2
    · rw [show c q 1 = δ (c p 2) from h 1]
      exact ddvd δ _ 3 (by simpa using cdvd p 2)
  · intro J' h z hz
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    apply (jmem p).mpr
    refine (kmem p).mpr ⟨Ideal.mem_span_singleton.mp (h.1 p hz), (zero3 p).mpr ?_⟩
    obtain ⟨q,hq⟩ := shiftExists p
    have hq' := h.2 Polynomial.derivative' p q hq hz
    have hh := (zero2 _).mp (Ideal.mem_span_singleton.mp (h.1 q hq'))
    have he := hh.2
    change (c q 0).coeff 1 = 0 at he
    rw [hq 0, coeff_derivative] at he
    exact (mul_eq_zero.mp he).resolve_right (by norm_num)
  · let G : RR →ₗ[ℂ] (Abar ⧸ J) :=
      (J.restrictScalars ℂ).mkQ.comp (IR.restrictScalars ℂ).mkQ
    have hG : Function.Surjective G :=
      (Ideal.Quotient.mk_surjective (I := J)).comp (Ideal.Quotient.mk_surjective (I := IR))
    have kG : LinearMap.ker G = K.restrictScalars ℂ := by
      ext p
      change Ideal.Quotient.mk J (Ideal.Quotient.mk IR p) = 0 ↔ p ∈ K
      rw [Ideal.Quotient.eq_zero_iff_mem, jmem]
    have e := G.quotKerEquivOfSurjective hG
    have e' := F.quotKerEquivOfSurjective surjF
    rw [kG] at e
    rw [kerF] at e'
    calc
      Module.finrank ℂ (Abar ⧸ J) = Module.finrank ℂ (RR ⧸ K.restrictScalars ℂ) := e.finrank_eq.symm
      _ = Module.finrank ℂ (ℂ × ℂ × ℂ) := e'.finrank_eq
      _ = 3 := by simp [Module.finrank_prod]
