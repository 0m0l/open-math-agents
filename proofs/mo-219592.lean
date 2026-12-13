import OMAStatements.S_mo_219592
import Mathlib

open scoped NumberField

theorem OMA.solution : type_of% @OMA.S_mo_219592.main := by
  intro p hp K _ _ P hP hcomap he L
  have := Fact.mk hp
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hζ := IsCyclotomicExtension.zeta_spec (p ^ 2) K L
  refine ⟨IsCyclotomicExtension.isGalois {p ^ 2} K L, fun a b => ?_, fun Q hQ hQP => ?_⟩
  · apply hζ.autToPow_injective K
    rw [map_mul, map_mul, mul_comm]
  have hQP' : Q.LiesOver P := ⟨hQP.symm⟩
  have t1 := Ideal.ramificationIdx_tower (R := ℤ) P Q
  rw [he, one_mul] at t1
  -- the cyclotomic subfield
  let F := IntermediateField.adjoin ℚ {IsCyclotomicExtension.zeta (p ^ 2) K L}
  have : IsCyclotomicExtension {p ^ (1 + 1)} ℚ F := by
    have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
    show IsCyclotomicExtension {p ^ 2} ℚ F
    convert this <;> first | rfl | exact Subsingleton.elim _ _
  have : NumberField F := IsCyclotomicExtension.numberField {p ^ (1 + 1)} ℚ F
  let q := Q.comap (algebraMap (𝓞 F) (𝓞 L))
  have : q.IsPrime := Ideal.comap_isPrime _ Q
  have : Q.LiesOver q := ⟨rfl⟩
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hcomap.symm⟩
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans Q P _
  have : q.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.tower_bot Q q _
  have h2 := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow p 1 F q
  have h3 := Ideal.ramificationIdx_below_dvd (R := ℤ) q Q
  have hG : IsGalois K L := IsCyclotomicExtension.isGalois {p ^ 2} K L
  have hfin : Module.finrank K L ≤ p * (p - 1) := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    calc Fintype.card (L ≃ₐ[K] L) ≤ Fintype.card (ZMod (p ^ 2))ˣ :=
          Fintype.card_le_of_injective _ (hζ.autToPow_injective K)
      _ = Nat.totient (p ^ 2) := ZMod.card_units_eq_totient _
      _ = p * (p - 1) := by rw [Nat.totient_prime_pow hp two_pos]; ring
  have hrank : Module.finrank (𝓞 K) (𝓞 L) = Module.finrank K L :=
    (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm
  have : Fintype (P.primesOver (𝓞 L)) := (Algebra.QuasiFinite.finite_primesOver P).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 L)
  have hle : Q.ramificationIdx (𝓞 K) ≤ Module.finrank (𝓞 K) (𝓞 L) := by
    rw [← hsum]
    have := Finset.single_le_sum
      (f := fun q : P.primesOver (𝓞 L) => q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨Q, hQ, hQP'⟩)
    have hf := Ideal.inertiaDeg_pos (q := Q) (R := 𝓞 K)
    exact (Nat.le_mul_of_pos_right _ hf).trans this
  have hpos := Ideal.ramificationIdx_pos Q (𝓞 K)
  rw [h2, t1, pow_one] at h3
  exact le_antisymm (hle.trans (hrank ▸ hfin)) (Nat.le_of_dvd hpos h3)
