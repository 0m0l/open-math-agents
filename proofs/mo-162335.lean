import OMAStatements.S_mo_162335
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_162335.Helpers

private lemma d_delta {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (G : DGBVAlgebra R A) (a : A) : G.d (G.Δ a) = -G.Δ (G.d a) :=
  eq_neg_of_add_eq_zero_left (G.d_Δ_anticomm a)

private lemma delta_d {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (G : DGBVAlgebra R A) (a : A) : G.Δ (G.d a) = -G.d (G.Δ a) :=
  eq_neg_of_add_eq_zero_right (G.d_Δ_anticomm a)

private lemma d_parity {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (G : DGBVAlgebra R A) (a : A) : G.d (G.ε a) = -G.ε (G.d a) := by
  rw [G.ε_d, neg_neg]

private lemma delta_parity {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (G : DGBVAlgebra R A) (a : A) : G.Δ (G.ε a) = -G.ε (G.Δ a) := by
  rw [G.ε_Δ, neg_neg]

private lemma bracket_of_cycles {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (G : DGBVAlgebra R A) {a b : A} (ha : G.Δ a = 0) (hb : G.Δ b = 0) :
    dgbvBracket G a b = G.Δ (G.ε a * b) := by
  simp [dgbvBracket, delta_parity, ha, hb]

private lemma part1 {R A : Type} [CommRing R] [Ring A] [Algebra R A] (G : DGBVAlgebra R A) :
    (∀ a b : A, G.d (dgbvBracket G a b) =
      dgbvBracket G (G.d a) b - dgbvBracket G (G.ε a) (G.d b)) ∧
    (∀ a ∈ LinearMap.ker G.Δ, G.d a ∈ LinearMap.ker G.Δ ∧ G.ε a ∈ LinearMap.ker G.Δ) ∧
    (∀ a ∈ LinearMap.ker G.Δ, ∀ b ∈ LinearMap.ker G.Δ,
      dgbvBracket G a b = G.Δ (G.ε a * b) ∧ dgbvBracket G a b ∈ LinearMap.ker G.Δ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    simp only [dgbvBracket, map_sub, G.d_leibniz, d_delta, d_parity, delta_parity,
      G.ε_invol, neg_mul, mul_neg, map_neg, map_add]
    abel
  · intro a ha
    simp only [LinearMap.mem_ker] at ha ⊢
    simp [delta_d, delta_parity, ha]
  · intro a ha b hb
    have h := bracket_of_cycles G (LinearMap.mem_ker.mp ha) (LinearMap.mem_ker.mp hb)
    exact ⟨h, by rw [h, LinearMap.mem_ker, G.Δ_sq]⟩

private lemma quotient_equiv {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (B : Submodule R M) (f : M →ₗ[R] N)
    (hf : ∀ x, f x = 0 ↔ x ∈ B) (hs : Function.Surjective f) :
    ∃ e : (M ⧸ B) ≃ₗ[R] N, ∀ x, e (Submodule.Quotient.mk x) = f x := by
  let g := B.liftQ f (fun x hx => LinearMap.mem_ker.mpr ((hf x).2 hx))
  have hg : Function.Bijective g := by
    refine ⟨(injective_iff_map_eq_zero g).2 ?_, ?_⟩
    · intro z
      refine Submodule.Quotient.induction_on _ z (fun x hx => ?_)
      rw [Submodule.Quotient.mk_eq_zero]
      exact (hf x).1 hx
    · intro y
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  exact ⟨LinearEquiv.ofBijective g hg, fun _ => rfl⟩

private lemma part2 {R A : Type} [CommRing R] [Ring A] [Algebra R A] (G : DGBVAlgebra R A)
    (hDD : SatisfiesDDLambdaLemma G) :
    (∃ H_ι : dgbvKerΔCohomologyD G ≃ₗ[R] dgbvCohomologyD G,
      ∀ x : ↥(LinearMap.ker G.d ⊓ LinearMap.ker G.Δ),
        H_ι (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨x.1, x.2.1⟩) ∧
    (let q : LinearMap.ker G.Δ →ₗ[R] dgbvCohomologyΔ G :=
        Submodule.mkQ ((LinearMap.range G.Δ).comap (LinearMap.ker G.Δ).subtype);
     (∀ (x : LinearMap.ker G.Δ) (hx : G.d x.1 ∈ LinearMap.ker G.Δ),
        q ⟨G.d x.1, hx⟩ = 0) ∧
     (∀ (x y : LinearMap.ker G.Δ) (hxy : dgbvBracket G x.1 y.1 ∈ LinearMap.ker G.Δ),
        q ⟨dgbvBracket G x.1 y.1, hxy⟩ = 0) ∧
     ∃ H_q : dgbvKerΔCohomologyD G ≃ₗ[R] dgbvCohomologyΔ G,
       ∀ x : ↥(LinearMap.ker G.d ⊓ LinearMap.ker G.Δ),
        H_q (Submodule.Quotient.mk x) = q ⟨x.1, x.2.2⟩) := by
  obtain ⟨h₁, h₂⟩ := hDD
  let Z := LinearMap.ker G.d ⊓ LinearMap.ker G.Δ
  let B := (LinearMap.range (G.d.domRestrict (LinearMap.ker G.Δ))).comap Z.subtype
  let q := Submodule.mkQ ((LinearMap.range G.Δ).comap (LinearMap.ker G.Δ).subtype)
  have hb (x : Z) : x ∈ B ↔ x.1 ∈ LinearMap.range (G.d.comp G.Δ) := by
    change (∃ y : LinearMap.ker G.Δ, G.d y.1 = x.1) ↔ _
    constructor
    · rintro ⟨y, hy⟩
      rw [← h₁]
      exact ⟨⟨y.1, hy⟩, x.2.2⟩
    · rintro ⟨z, hz⟩
      exact ⟨⟨G.Δ z, G.Δ_sq z⟩, hz⟩
  refine ⟨?_, ?_⟩
  · let f : Z →ₗ[R] dgbvCohomologyD G :=
      (Submodule.mkQ ((LinearMap.range G.d).comap (LinearMap.ker G.d).subtype)).comp
        (Submodule.inclusion inf_le_left)
    apply quotient_equiv B f
    · intro x
      change Submodule.Quotient.mk (⟨x.1, x.2.1⟩ : LinearMap.ker G.d) = 0 ↔ _
      rw [Submodule.Quotient.mk_eq_zero, hb, ← h₁]
      change x.1 ∈ LinearMap.range G.d ↔
        x.1 ∈ LinearMap.range G.d ∧ x.1 ∈ LinearMap.ker G.Δ
      exact ⟨fun h => ⟨h, x.2.2⟩, And.left⟩
    · intro y
      refine Submodule.Quotient.induction_on _ y (fun a => ?_)
      have ha : G.Δ a.1 ∈ LinearMap.ker G.d ⊓ LinearMap.range G.Δ := by
        refine ⟨?_, ⟨a.1, rfl⟩⟩
        simp [LinearMap.mem_ker, d_delta, LinearMap.mem_ker.mp a.2]
      rw [h₂] at ha
      obtain ⟨b, hb⟩ := ha
      change G.d (G.Δ b) = G.Δ a.1 at hb
      have hd : a.1 + G.d b ∈ LinearMap.ker G.d := by
        simp [LinearMap.mem_ker, LinearMap.mem_ker.mp a.2, G.d_sq]
      have hΔ : a.1 + G.d b ∈ LinearMap.ker G.Δ := by
        simp [LinearMap.mem_ker, delta_d, hb]
      refine ⟨⟨a.1 + G.d b, hd, hΔ⟩, ?_⟩
      change Submodule.Quotient.mk (⟨a.1 + G.d b, hd⟩ : LinearMap.ker G.d) =
        Submodule.Quotient.mk a
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      exact ⟨b, by change G.d b = a.1 + G.d b - a.1; abel⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change q ⟨G.d x.1, hx⟩ = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      have h : G.d x.1 ∈ LinearMap.range G.d ⊓ LinearMap.ker G.Δ := ⟨⟨x.1, rfl⟩, hx⟩
      rw [h₁] at h
      obtain ⟨z, hz⟩ := h
      exact ⟨-G.d z, by simpa [delta_d] using hz⟩
    · intro x y hxy
      change q ⟨dgbvBracket G x.1 y.1, hxy⟩ = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact ⟨G.ε x.1 * y.1, (bracket_of_cycles G x.2 y.2).symm⟩
    · let f : Z →ₗ[R] dgbvCohomologyΔ G := q.comp (Submodule.inclusion inf_le_right)
      apply quotient_equiv B f
      · intro x
        change Submodule.Quotient.mk (⟨x.1, x.2.2⟩ : LinearMap.ker G.Δ) = 0 ↔ _
        rw [Submodule.Quotient.mk_eq_zero, hb, ← h₂]
        change x.1 ∈ LinearMap.range G.Δ ↔
          x.1 ∈ LinearMap.ker G.d ∧ x.1 ∈ LinearMap.range G.Δ
        exact ⟨fun h => ⟨x.2.1, h⟩, And.right⟩
      · intro y
        refine Submodule.Quotient.induction_on _ y (fun a => ?_)
        have ha : G.d a.1 ∈ LinearMap.range G.d ⊓ LinearMap.ker G.Δ := by
          refine ⟨⟨a.1, rfl⟩, ?_⟩
          simp [LinearMap.mem_ker, delta_d, LinearMap.mem_ker.mp a.2]
        rw [h₁] at ha
        obtain ⟨b, hb⟩ := ha
        change G.d (G.Δ b) = G.d a.1 at hb
        have hd : a.1 - G.Δ b ∈ LinearMap.ker G.d := by
          simp [LinearMap.mem_ker, hb]
        have hΔ : a.1 - G.Δ b ∈ LinearMap.ker G.Δ := by
          simp [LinearMap.mem_ker, LinearMap.mem_ker.mp a.2, G.Δ_sq]
        refine ⟨⟨a.1 - G.Δ b, hd, hΔ⟩, ?_⟩
        change Submodule.Quotient.mk (⟨a.1 - G.Δ b, hΔ⟩ : LinearMap.ker G.Δ) =
          Submodule.Quotient.mk a
        rw [Submodule.Quotient.eq, Submodule.mem_comap]
        refine ⟨-b, ?_⟩
        change G.Δ (-b) = a.1 - G.Δ b - a.1
        rw [map_neg]
        abel

private lemma omega_basis (K : Type*) [CommRing K] :
    ktOmega K = ktBasis K 9 + ktBasis K 6 := by
  funext m
  fin_cases m <;> norm_num [ktOmega, ktBasis, Fin.ext_iff]

private lemma wedge_add_left {K : Type*} [CommRing K] (u v w : Fin 16 → K) :
    ktWedge (u + v) w = ktWedge u w + ktWedge v w := by
  funext m
  simp only [ktWedge, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split <;> simp [add_mul, mul_add]

private lemma wedge_add_right {K : Type*} [CommRing K] (u v w : Fin 16 → K) :
    ktWedge u (v + w) = ktWedge u v + ktWedge u w := by
  funext m
  simp only [ktWedge, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split <;> simp [mul_add]

private lemma wedge_basis {K : Type*} [CommRing K] (a b m : Fin 16) :
    ktWedge (ktBasis K a) (ktBasis K b) m =
      if (a.val ||| b.val) = m.val then (ktWedgeSign a b : K) else 0 := by
  unfold ktWedge
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [ktBasis]
    · intro j _ hj
      simp [ktBasis, hj]
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [ktBasis, hi]
  · simp

private lemma part3 (K : Type) [CommRing K] (h2 : (2 : K) ≠ 0) :
    (∀ u : Fin 16 → K, ktD (ktD u) = 0 ∧ ktStar (ktStar u) = u ∧
      ktDelta (ktDelta u) = 0 ∧ ktD (ktDelta u) + ktDelta (ktD u) = 0 ∧
      ktD (ktDelta u) = 0) ∧
    (ktD (ktOmega K) = 0 ∧ ktWedge (ktOmega K) (ktOmega K) ≠ 0) ∧
    (ktD (ktBasis K ⟨2, by omega⟩) = 0 ∧
      (∀ u : Fin 16 → K, ktD u ≠ ktBasis K ⟨2, by omega⟩) ∧
      ktWedge (ktOmega K) (ktBasis K ⟨2, by omega⟩) = ktD (fun m => -ktBasis K ⟨12, by omega⟩ m)) ∧
    (ktBasis K ⟨3, by omega⟩ ≠ 0 ∧
      ktBasis K ⟨3, by omega⟩ = ktD (ktBasis K ⟨4, by omega⟩) ∧
      ktBasis K ⟨3, by omega⟩ = ktDelta (ktBasis K ⟨13, by omega⟩) ∧
      ktDelta (ktBasis K ⟨3, by omega⟩) = 0 ∧
      ∀ u : Fin 16 → K, ktD (ktDelta u) ≠ ktBasis K ⟨3, by omega⟩) := by
  have hone : (1 : K) ≠ 0 := fun h => h2 (by rw [← one_add_one_eq_two, h, add_zero])
  have hd_delta (u : Fin 16 → K) : ktD (ktDelta u) = 0 := by
    funext m
    fin_cases m <;> norm_num [ktD, ktDelta, ktStar, maskDeg]
  refine ⟨fun u => ⟨?_, ?_, ?_, ?_, hd_delta u⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · funext m
    fin_cases m <;> norm_num [ktD]
  · funext m
    fin_cases m <;> norm_num [ktStar]
  · funext m
    fin_cases m <;> norm_num [ktDelta, ktStar, ktD, maskDeg]
  · rw [hd_delta, zero_add]
    funext m
    fin_cases m <;> norm_num [ktDelta, ktStar, ktD, maskDeg]
  · funext m
    fin_cases m <;> norm_num [ktD, ktOmega]
  · intro h
    have hv := congrFun h (15 : Fin 16)
    apply h2
    simpa [omega_basis, wedge_add_left, wedge_add_right,
      wedge_basis, ktWedgeSign, one_add_one_eq_two] using hv
  · funext m
    fin_cases m <;> norm_num [ktD, ktBasis]
  · intro u h
    apply hone
    simpa [ktD, ktBasis] using (congrFun h (2 : Fin 16)).symm
  · have hor₁ : (9 : ℕ) ||| 2 = 11 := by decide
    have hor₂ : (6 : ℕ) ||| 2 = 6 := by decide
    have hsign₁ : ktWedgeSign 9 ⟨2, by omega⟩ = -1 := by decide
    have hsign₂ : ktWedgeSign 6 ⟨2, by omega⟩ = 0 := by decide
    funext m
    rw [omega_basis, wedge_add_left]
    fin_cases m <;>
      norm_num [wedge_basis, hor₁, hor₂, hsign₁, hsign₂, ktD, ktBasis]
  · intro h
    apply hone
    simpa [ktBasis] using congrFun h (⟨3, by omega⟩ : Fin 16)
  · funext m
    fin_cases m <;> norm_num [ktD, ktBasis]
  · funext m
    fin_cases m <;> norm_num [ktDelta, ktStar, ktD, maskDeg, ktBasis]
  · funext m
    fin_cases m <;> norm_num [ktDelta, ktStar, ktD, maskDeg, ktBasis]
  · intro u h
    rw [hd_delta] at h
    apply hone
    simpa [ktBasis] using (congrFun h (⟨3, by omega⟩ : Fin 16)).symm

end OMA.S_mo_162335.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_162335.main := by
  refine ⟨?_, ?_, OMA.S_mo_162335.Helpers.part3⟩
  · intro R A _ _ _ G
    exact OMA.S_mo_162335.Helpers.part1 G
  · intro R A _ _ _ G h
    exact OMA.S_mo_162335.Helpers.part2 G h
