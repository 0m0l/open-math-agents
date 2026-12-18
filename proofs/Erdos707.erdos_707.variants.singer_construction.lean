import FormalConjectures.ErdosProblems.«707»

/-!
Singer's difference set is the image of a plane in the quotient of the
cubic extension's unit group by the base-field units. The intersection
dimension argument and final count follow the existing formalization.
-/

open Module Submodule

theorem OMA.solution : type_of% @Erdos707.erdos_707.variants.singer_construction := by
  classical
  rintro _ ⟨r, k, hr, hk, rfl⟩
  let : Fact r.Prime := ⟨Nat.prime_iff.2 hr⟩
  let F := GaloisField r k
  let K := FiniteField.Extension F r 3
  have h3 : finrank F K = 3 := FiniteField.finrank_extension F r 3
  set q := r ^ k
  have hq : Nat.card F = q := GaloisField.card r k hk.ne'
  have hq2 : 2 ≤ q := hq ▸ Finite.one_lt_card
  set n := q ^ 2 + q + 1
  let : NeZero n := ⟨by positivity⟩
  let ι : Fˣ →* Kˣ := Units.map (algebraMap F K).toMonoidHom
  let H := ι.range
  have hH : Nat.card H = q - 1 := by
    have inj : Function.Injective ι := fun _ _ h =>
      Units.ext ((algebraMap F K).injective (congrArg Units.val h))
    change Nat.card (Set.range ι) = q - 1
    rw [Nat.card_congr (Equiv.ofInjective ι inj).symm, Nat.card_units, hq]
  have hK : Nat.card Kˣ = n * (q - 1) := by
    have hKcard : Nat.card K = q ^ 3 := by rw [← hq, ← h3]; exact natCard_eq_pow_finrank
    rw [Nat.card_units, hKcard]
    zify [show 1 ≤ q by omega, one_le_pow₀ (by omega : 1 ≤ q) (n := 3)]
    dsimp [n]
    ring
  have hquot : Nat.card (Kˣ ⧸ H) = n := by
    have h := H.card_eq_card_quotient_mul_card_subgroup
    rw [hK, hH] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega) h.symm
  let π := QuotientGroup.mk' H
  have cyclic : IsCyclic (Kˣ ⧸ H) := isCyclic_of_surjective π (QuotientGroup.mk'_surjective H)
  let e : Multiplicative (ZMod n) ≃* Kˣ ⧸ H := hquot ▸ zmodCyclicMulEquiv cyclic
  let φ := e.symm.toMonoidHom.comp π
  let χ (x : Kˣ) : ZMod n := (φ x).toAdd
  have mulχ (x y : Kˣ) : χ (x * y) = χ x + χ y := map_mul φ x y
  have divχ (x y : Kˣ) : χ (x / y) = χ x - χ y := map_div φ x y
  have surjχ : Function.Surjective χ := e.symm.surjective.comp (QuotientGroup.mk'_surjective H)
  have class_eq (x y : Kˣ) : χ x = χ y ↔ x / y ∈ H := by
    change e.symm (π x) = e.symm (π y) ↔ _
    rw [e.symm.injective.eq_iff]
    exact QuotientGroup.eq_iff_div_mem
  have nonscalar {x : Kˣ} (hx : χ x ≠ 0) : x ∉ H := by
    intro h
    exact hx (((class_eq x 1).2 (by simpa using h)).trans (map_one φ))

  let b := finBasisOfFinrankEq F K h3
  let W : Submodule F K := LinearMap.ker (b.coord 0)
  have hW : finrank F W = 2 := by
    have hsurj : LinearMap.range (b.coord 0) = ⊤ := eq_top_iff.2 fun a _ => ⟨a • b 0, by simp⟩
    have := LinearMap.finrank_range_add_finrank_ker (b.coord 0)
    rw [hsurj, finrank_top, finrank_self, h3] at this
    change finrank F ↥(LinearMap.ker (b.coord 0)) = 2; omega
  have hWc (c : Kˣ) (hc : c ∉ H) :
      finrank F ↥(W ⊓ W.comap (LinearMap.mulLeft F (c : K))) = 1 := by
    let M := LinearMap.mulLeft F (c : K)
    let E : K ≃ₗ[F] K := LinearEquiv.ofInjectiveEndo M (mul_right_injective₀ c.ne_zero)
    have hcomap : finrank F ↥(W.comap M) = 2 := by
      change finrank F ↥(W.comap (E : K →ₗ[F] K)) = 2
      rw [comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, hW]
    have hge1 : 1 ≤ finrank F ↥(W ⊓ W.comap M) := by
      have h1 := finrank_sup_add_finrank_inf_eq W (W.comap M)
      have h2 : finrank F ↥(W ⊔ W.comap M) ≤ 3 := (finrank_le _).trans_eq h3
      omega
    have hlt : W ⊓ W.comap M < W := by
      refine lt_of_le_of_ne inf_le_left fun heq => ?_
      have hst : ∀ w ∈ W, (c : K) * w ∈ W := fun w hw => by
        rw [← heq] at hw; exact (mem_inf.1 hw).2
      obtain ⟨⟨w, hwW⟩, hw0⟩ := finrank_pos_iff_exists_ne_zero.1 (by omega : 0 < finrank F W)
      have hdeg : (minpoly F (c : K)).natDegree = 3 := by
        have hdvd : (minpoly F (c : K)).natDegree ∣ 3 := by
          have := minpoly.degree_dvd (IsIntegral.of_finite F (c : K)); rwa [h3] at this
        rcases (Nat.dvd_prime Nat.prime_three).1 hdvd with h1 | h3'
        · obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.1 h1
          exact absurd ⟨Units.mk0 a (by rintro rfl; exact c.ne_zero (by simpa using ha.symm)),
            Units.ext ha⟩ hc
        · exact h3'
      have hli : LinearIndependent F fun i : Fin 3 => (c : K) ^ (i : ℕ) * w :=
        (hdeg ▸ linearIndependent_pow (K := F) (c : K)).map' (LinearMap.mulRight F w)
          (LinearMap.ker_eq_bot.2 (mul_left_injective₀ fun h => hw0 (Subtype.ext h)))
      have hspan : span F (Set.range fun i : Fin 3 => (c : K) ^ (i : ℕ) * w) ≤ W :=
        span_le.2 (by
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · simpa using hwW
          · simpa using hst _ hwW
          · simpa [sq, mul_assoc] using hst _ (hst _ hwW))
      have hle := finrank_mono hspan
      rw [finrank_span_eq_card hli, Fintype.card_fin, hW] at hle; omega
    have := finrank_lt_finrank_of_lt hlt
    change finrank F ↥(W ⊓ W.comap M) = 1; omega

  have mem_of_class {a b : Kˣ} (h : χ a = χ b) (hb : (b : K) ∈ W) : (a : K) ∈ W := by
    obtain ⟨u, hu⟩ := (class_eq a b).1 h
    rw [show a = ι u * b from ((eq_div_iff_mul_eq').1 hu).symm, Units.val_mul]
    exact W.smul_mem (u : F) hb
  have same_on_line {c a b : Kˣ} (hc : χ c ≠ 0)
      (ha : (a : K) ∈ W ⊓ W.comap (LinearMap.mulLeft F (c : K)))
      (hb : (b : K) ∈ W ⊓ W.comap (LinearMap.mulLeft F (c : K))) : χ a = χ b := by
    obtain ⟨v, hv⟩ := finrank_le_one_iff.1 (hWc c (nonscalar hc)).le
    obtain ⟨s, hs⟩ := hv ⟨_, ha⟩
    obtain ⟨t, ht⟩ := hv ⟨_, hb⟩
    have hs' : s • (v : K) = (a : K) := congrArg Subtype.val hs
    have ht' : t • (v : K) = (b : K) := congrArg Subtype.val ht
    have ht0 : t ≠ 0 := fun h => b.ne_zero (by simpa [h] using ht'.symm)
    have hab : (a : K) = (s * t⁻¹) • (b : K) := by
      rw [← hs', ← ht', smul_smul, inv_mul_cancel_right₀ ht0]
    let u := Units.mk0 (s * t⁻¹) (fun h => a.ne_zero (by simp [h] at hab))
    exact (class_eq a b).2 ⟨u, (eq_div_iff_mul_eq').2 (Units.ext hab.symm)⟩

  let B : Set ℕ := {i | ∃ a : Kˣ, (a : K) ∈ W ∧ i = (χ a).val}
  have hpds : IsPerfectDifferenceSet B n := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, _⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hab⟩
      have h : χ a ≠ χ b := fun eq => hab (congrArg ZMod.val eq)
      simpa using sub_ne_zero.mpr h
    · rintro ⟨_, _⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hab⟩
        ⟨_, _⟩ ⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩, _⟩ heq
      have hdiff : χ a - χ b = χ a' - χ b' := by simpa using heq
      let c := a / b
      have hc : χ c ≠ 0 := by
        rw [divχ]
        exact fun h => hab (congrArg ZMod.val (sub_eq_zero.mp h))
      have hbb : χ b = χ b' := same_on_line hc
        ⟨hb, by
          change (c : K) * (b : K) ∈ W
          rw [← Units.val_mul, div_mul_cancel]
          exact ha⟩
        ⟨hb', by
          change (c : K) * (b' : K) ∈ W
          rw [← Units.val_mul]
          apply mem_of_class _ ha'
          rw [mulχ, divχ]
          linear_combination hdiff⟩
      have haa : χ a = χ a' := by linear_combination hdiff + hbb
      exact Prod.ext (congrArg ZMod.val haa) (congrArg ZMod.val hbb)
    · intro x hx
      obtain ⟨c, hc⟩ := surjχ x
      have dim := hWc c (nonscalar (hc.symm ▸ hx))
      obtain ⟨⟨v, hv⟩, hv0⟩ := finrank_pos_iff_exists_ne_zero.1 (by omega :
        0 < finrank F ↥(W ⊓ W.comap (LinearMap.mulLeft F (c : K))))
      let b := Units.mk0 v (fun h => hv0 (Subtype.ext h))
      let a := c * b
      have hdiff : χ a - χ b = x := by simp [a, mulχ, hc]
      have hcast : (((χ a).val : ℕ) : ZMod n) - ((χ b).val : ZMod n) = x := by
        simpa using hdiff
      refine ⟨((χ a).val, (χ b).val), ?_, hcast⟩
      refine ⟨⟨a, hv.2, rfl⟩, ⟨b, hv.1, rfl⟩, ?_⟩
      intro h
      change (χ a).val = (χ b).val at h
      rw [h, sub_self] at hcast
      exact hx hcast.symm
  have hfin : B.Finite := (Set.finite_Iio n).subset (by
    rintro _ ⟨a, ha, rfl⟩
    exact (χ a).val_lt)
  refine ⟨B, hpds, ?_⟩
  let Bf := hfin.toFinset
  have hBf : (Bf : Set ℕ) = B := hfin.coe_toFinset
  have h1 := hpds.injOn.ncard_image
  rw [hpds.image_eq, show {x : ZMod n | x ≠ 0} = ({0} : Set (ZMod n))ᶜ by ext; simp,
    Set.ncard_compl, Set.ncard_singleton, Nat.card_zmod, ← hBf, ← Finset.coe_offDiag,
    Set.ncard_coe_finset, Finset.offDiag_card] at h1
  rw [← hBf, Set.ncard_coe_finset]
  have h2 : (Bf.card : ℤ) * Bf.card = q ^ 2 + q + Bf.card := by
    have := Nat.le_mul_self Bf.card; exact_mod_cast (by omega : Bf.card * Bf.card = q ^ 2 + q + Bf.card)
  have h3' : ((Bf.card : ℤ) - (q + 1)) * (Bf.card + q) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3' with h | h <;> omega
