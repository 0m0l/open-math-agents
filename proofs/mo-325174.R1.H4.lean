import OMAReductions.R_mo_325174_R1
import Mathlib

/-
When I is locally generated at m by r >= 2 elements s (with s.card <= r),
specializing the linear relation for u * a in span(s) either makes B/mB trivial
or solves for one generator t(g_0) in terms of the <= r - 1 remaining generators
over A/m, yielding a surjective ring homomorphism from MvPolynomial (Fin (r - 1)) (A/m).
-/

open OMA.S_mo_325174

private lemma exists_preimage_sum {R S α : Type*} [AddCommMonoid R] [AddCommMonoid S]
    (f : R → S) (hf0 : f 0 = 0) (hfadd : ∀ x y, f (x + y) = f x + f y)
    (u : Finset α) (F : α → S) (hF : ∀ i ∈ u, ∃ p, f p = F i) :
    ∃ p, f p = ∑ i ∈ u, F i := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨0, hf0⟩
  | @insert i u hi ih =>
    obtain ⟨pi, hpi⟩ := hF i (Finset.mem_insert_self i u)
    obtain ⟨pu, hpu⟩ := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
    exact ⟨pi + pu, by rw [Finset.sum_insert hi, hfadd, hpi, hpu]⟩

private lemma exists_mvPoly_surj {α K Q : Type*} [DecidableEq α] [Field K] [CommRing Q]
    (r : ℕ) (s : Finset α) (hs_card : s.card ≤ r)
    (φ : K →+* Q) (gen : α → Q) (d₀ : α → K)
    (h1_eq : (1 : Q) = ∑ g ∈ s.attach, φ (d₀ g.1) * gen g.1) :
    ∃ f : MvPolynomial (Fin (r - 1)) K →+* Q,
      (∀ w : K, ∃ p, f p = φ w) ∧ (∀ g ∈ s, ∃ p, f p = gen g) := by
  classical
  have hinv : ∀ w : K, w ≠ 0 → φ w⁻¹ * φ w = 1 := by
    intro w hw
    rw [← map_mul, inv_mul_cancel₀ hw, map_one]
  by_cases hzero : ∀ g ∈ s, d₀ g = 0
  · let f : MvPolynomial (Fin (r - 1)) K →+* Q := MvPolynomial.eval₂Hom φ (fun _ => (0 : Q))
    have h01 : (1 : Q) = 0 := by
      rw [h1_eq]
      refine Finset.sum_eq_zero fun g _ => ?_
      rw [hzero g.1 g.2, map_zero, zero_mul]
    refine ⟨f, fun w => ⟨MvPolynomial.C w, by simp [f]⟩, fun g _ => ⟨0, ?_⟩⟩
    rw [map_zero]
    calc (0 : Q) = 0 * gen g := (zero_mul _).symm
      _ = 1 * gen g := by rw [h01]
      _ = gen g := one_mul _
  · push Not at hzero
    obtain ⟨g₀, hg₀, hdg₀⟩ := hzero
    let s' := s.erase g₀
    have hs'_card : s'.card ≤ r - 1 := by
      have h1 : s'.card = s.card - 1 := Finset.card_erase_of_mem hg₀
      omega
    let e : s' ≃ Fin s'.card := s'.equivFin
    let ι : s' → Fin (r - 1) := fun g => Fin.castLE hs'_card (e g)
    have hι_inj : Function.Injective ι := by
      intro x y hxy
      exact e.injective (Fin.ext (by simpa [ι] using congrArg Fin.val hxy))
    let val : Fin (r - 1) → Q := fun i =>
      if h : ∃ g : s', ι g = i then gen (Classical.choose h).1 else 0
    let f : MvPolynomial (Fin (r - 1)) K →+* Q := MvPolynomial.eval₂Hom φ val
    have hmem_φ : ∀ w : K, ∃ p, f p = φ w := fun w => ⟨MvPolynomial.C w, by simp [f]⟩
    have hval_mem : ∀ g ∈ s, g ≠ g₀ → ∃ p, f p = gen g := by
      intro g hg hne
      let gs : s' := ⟨g, Finset.mem_erase.mpr ⟨hne, hg⟩⟩
      have hex : ∃ g' : s', ι g' = ι gs := ⟨gs, rfl⟩
      have hch : Classical.choose hex = gs := hι_inj (Classical.choose_spec hex)
      refine ⟨MvPolynomial.X (ι gs), ?_⟩
      change MvPolynomial.eval₂Hom φ val (MvPolynomial.X (ι gs)) = gen g
      rw [MvPolynomial.eval₂Hom_X']
      dsimp [val]
      rw [dif_pos hex, congrArg (fun x : s' => gen x.1) hch]
    have hg₀_mem : ∃ p, f p = gen g₀ := by
      let g₀s : s := ⟨g₀, hg₀⟩
      have hsplit : ∑ g ∈ s.attach, φ (d₀ g.1) * gen g.1 =
          φ (d₀ g₀) * gen g₀ + ∑ g ∈ (s.attach).erase g₀s, φ (d₀ g.1) * gen g.1 :=
        (Finset.add_sum_erase s.attach (fun g : s => φ (d₀ g.1) * gen g.1)
          (Finset.mem_attach s g₀s)).symm
      have h1' : φ (d₀ g₀) * gen g₀ = 1 - ∑ g ∈ (s.attach).erase g₀s, φ (d₀ g.1) * gen g.1 :=
        eq_sub_of_add_eq (hsplit.symm.trans h1_eq.symm)
      have hsum_mem : ∃ p, f p = ∑ g ∈ (s.attach).erase g₀s, φ (d₀ g.1) * gen g.1 := by
        refine exists_preimage_sum f (map_zero f) (map_add f) _ _ fun g hg => ?_
        have hg_ne : g.1 ≠ g₀ := fun he => (Finset.mem_erase.mp hg).1 (Subtype.ext he)
        obtain ⟨p₁, hp₁⟩ := hmem_φ (d₀ g.1)
        obtain ⟨p₂, hp₂⟩ := hval_mem g.1 g.2 hg_ne
        exact ⟨p₁ * p₂, by rw [map_mul, hp₁, hp₂]⟩
      obtain ⟨p_sum, hp_sum⟩ := hsum_mem
      obtain ⟨p_inv, hp_inv⟩ := hmem_φ (d₀ g₀)⁻¹
      have hmul : gen g₀ = φ (d₀ g₀)⁻¹ * (φ (d₀ g₀) * gen g₀) := by
        rw [← mul_assoc, hinv (d₀ g₀) hdg₀, one_mul]
      refine ⟨p_inv * (1 - p_sum), ?_⟩
      rw [hmul, h1', map_mul, map_sub, map_one, hp_inv, hp_sum]
    refine ⟨f, hmem_φ, fun g hg => ?_⟩
    by_cases heq : g = g₀
    · subst heq; exact hg₀_mem
    · exact hval_mem g hg heq

theorem OMA.solution : OMA.R_mo_325174_R1.H4 := by
  classical
  intro A _ _ I m hm r _ hlocal a ha ha0
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  obtain ⟨s, hcard, hsI, hspan⟩ := hlocal
  let S : Set (FractionRing A) :=
    { z | ∃ b ∈ I, z = algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a }
  let B := Algebra.adjoin A S
  let J := Ideal.map (algebraMap A B) m
  let q := Ideal.Quotient.mk J
  let φ : (A ⧸ m) →+* (B ⧸ J) := Ideal.quotientMap J (algebraMap A B) Ideal.le_comap_map
  let t (b : A) (hb : b ∈ I) : B :=
    ⟨_, Algebra.subset_adjoin (show _ ∈ S from ⟨b, hb, rfl⟩)⟩
  change ∃ f : MvPolynomial (Fin (r - 1)) (A ⧸ m) →+* (B ⧸ J), Function.Surjective f
  have hinv : ∀ w : A ⧸ m, w ≠ 0 → φ w⁻¹ * φ w = 1 := by
    intro w hw
    rw [← map_mul, inv_mul_cancel₀ hw, map_one]
  have hta : t a ha = 1 := by
    apply Subtype.ext
    change algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) a = 1
    exact div_self ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 ha0)
  have hφ_mk : ∀ x : A, φ (Ideal.Quotient.mk m x) = q (algebraMap A B x) := fun _ => rfl
  have hspan_rel : ∀ (b : A) (hb : b ∈ I),
      ∃ d : A → (A ⧸ m), q (t b hb) = ∑ g ∈ s.attach, φ (d g.1) * q (t g.1 (hsI g.2)) := by
    intro b hb
    obtain ⟨u, hu, hub⟩ := hspan b hb
    change u * b ∈ Ideal.span (s : Set A) at hub
    rw [Ideal.span, Submodule.mem_span_finset] at hub
    obtain ⟨c, -, hc⟩ := hub
    let U := Ideal.Quotient.mk m u
    have hU : U ≠ 0 := fun h => hu (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hB_eq : algebraMap A B u * t b hb =
        ∑ g ∈ s.attach, algebraMap A B (c g.1) * t g.1 (hsI g.2) := by
      apply Subtype.ext
      push_cast
      change algebraMap A (FractionRing A) u *
          (algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a) =
        ∑ g ∈ s.attach, algebraMap A (FractionRing A) (c g.1) *
          (algebraMap A (FractionRing A) g.1 / algebraMap A (FractionRing A) a)
      calc algebraMap A (FractionRing A) u *
              (algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a)
          = algebraMap A (FractionRing A) (u * b) / algebraMap A (FractionRing A) a := by
            rw [← mul_div_assoc, ← map_mul]
        _ = algebraMap A (FractionRing A) (∑ g ∈ s, c g * g) /
              algebraMap A (FractionRing A) a := by
            congr 2
            simpa only [smul_eq_mul] using hc.symm
        _ = (∑ g ∈ s, algebraMap A (FractionRing A) (c g) * algebraMap A (FractionRing A) g) /
              algebraMap A (FractionRing A) a := by
            rw [map_sum]
            congr 1
            refine Finset.sum_congr rfl fun g _ => ?_
            exact map_mul _ _ _
        _ = ∑ g ∈ s, algebraMap A (FractionRing A) (c g) *
              (algebraMap A (FractionRing A) g / algebraMap A (FractionRing A) a) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [← mul_div_assoc]
        _ = ∑ g ∈ s.attach, algebraMap A (FractionRing A) (c g.1) *
              (algebraMap A (FractionRing A) g.1 / algebraMap A (FractionRing A) a) := by
            exact (Finset.sum_attach s (fun g => algebraMap A (FractionRing A) (c g) *
              (algebraMap A (FractionRing A) g / algebraMap A (FractionRing A) a))).symm
    have hq_eq : φ U * q (t b hb) =
        ∑ g ∈ s.attach, φ (Ideal.Quotient.mk m (c g.1)) * q (t g.1 (hsI g.2)) := by
      have h1 := congrArg q hB_eq
      rw [map_mul, map_sum] at h1
      change φ (Ideal.Quotient.mk m u) * q (t b hb) = _
      rw [hφ_mk u, h1]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_mul, hφ_mk]
    refine ⟨fun g => U⁻¹ * Ideal.Quotient.mk m (c g), ?_⟩
    calc q (t b hb) = φ U⁻¹ * (φ U * q (t b hb)) := by rw [← mul_assoc, hinv U hU, one_mul]
      _ = φ U⁻¹ * ∑ g ∈ s.attach, φ (Ideal.Quotient.mk m (c g.1)) * q (t g.1 (hsI g.2)) := by
        rw [hq_eq]
      _ = ∑ g ∈ s.attach, φ (U⁻¹ * Ideal.Quotient.mk m (c g.1)) * q (t g.1 (hsI g.2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← mul_assoc, ← map_mul]
  obtain ⟨d₀, hd₀⟩ := hspan_rel a ha
  let gen : A → (B ⧸ J) := fun b => if hb : b ∈ I then q (t b hb) else 0
  have hgen_eq : ∀ (b : A) (hb : b ∈ I), gen b = q (t b hb) := fun b hb => dif_pos hb
  have h1_eq : (1 : B ⧸ J) = ∑ g ∈ s.attach, φ (d₀ g.1) * gen g.1 := by
    have h1 : (1 : B ⧸ J) = ∑ g ∈ s.attach, φ (d₀ g.1) * q (t g.1 (hsI g.2)) := by
      simpa only [hta, map_one] using hd₀
    rw [h1]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hgen_eq g.1 (hsI g.2)]
  obtain ⟨f, hfφ, hfs⟩ := exists_mvPoly_surj r s hcard φ gen d₀ h1_eq
  refine ⟨f, fun y => ?_⟩
  obtain ⟨⟨b, hb⟩, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) y
  change ∃ p, f p = q ⟨b, hb⟩
  refine Algebra.adjoin_induction (p := fun x hx => ∃ p, f p = q ⟨x, hx⟩) ?_ ?_ ?_ ?_ hb
  · intro x hx
    obtain ⟨b, hbI, rfl⟩ := hx
    obtain ⟨d, hd⟩ := hspan_rel b hbI
    change ∃ p, f p = q (t b hbI)
    rw [hd]
    refine exists_preimage_sum f (map_zero f) (map_add f) s.attach _ fun g _ => ?_
    obtain ⟨p₁, hp₁⟩ := hfφ (d g.1)
    obtain ⟨p₂, hp₂⟩ := hfs g.1 g.2
    rw [hgen_eq g.1 (hsI g.2)] at hp₂
    exact ⟨p₁ * p₂, by rw [map_mul, hp₁, hp₂]⟩
  · intro rA
    obtain ⟨p, hp⟩ := hfφ (Ideal.Quotient.mk m rA)
    exact ⟨p, by rw [hp, hφ_mk rA]; rfl⟩
  · intro x y hx hy hx' hy'
    obtain ⟨v, hv⟩ := hx'
    obtain ⟨w, hw⟩ := hy'
    exact ⟨v + w, by rw [RingHom.map_add f, hv, hw, ← RingHom.map_add q]; rfl⟩
  · intro x y hx hy hx' hy'
    obtain ⟨v, hv⟩ := hx'
    obtain ⟨w, hw⟩ := hy'
    exact ⟨v * w, by rw [RingHom.map_mul f, hv, hw, ← RingHom.map_mul q]; rfl⟩
