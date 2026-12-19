import OMAStatements.S_mo_384989

open Module FiniteDimensional

namespace OMA.H384989

theorem polar {k V : Type} [Field k] [AddCommGroup V] [Module k V] (τ : k →+* k) (c0 : k)
    (hc0 : τ c0 ≠ c0) (B : V →ₗ[k] V →ₛₗ[τ] k) (hB : B ≠ 0) : ∃ x, B x x ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply hB
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have h1 := hcon (x + y)
  have h2 := hcon (x + c0 • y)
  simp only [map_add, LinearMap.add_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul, hcon x, hcon y] at h1 h2
  have h3 : (τ c0 - c0) * B x y = 0 := by linear_combination h2 - c0 * h1
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd (sub_eq_zero.1 h) hc0
  · simpa using h

theorem exists_ortho (k : Type) [Field k] (τ : k →+* k) (c0 : k) (hc0 : τ c0 ≠ c0) :
    ∀ (d : ℕ) (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      finrank k V = d → ∀ B : V →ₗ[k] V →ₛₗ[τ] k, (∀ x y, B y x = τ (B x y)) →
      ∃ v : Basis (Fin d) k V, B.IsOrthoᵢ v := by
  intro d
  induction d with
  | zero =>
    intro V _ _ _ hd B _
    exact ⟨basisOfFinrankZero hd, fun i _ _ => Fin.elim0 i⟩
  | succ d ih =>
    intro V _ _ _ hd B hB
    obtain rfl | hB0 := eq_or_ne B 0
    · exact ⟨Module.finBasisOfFinrankEq k V hd, fun _ _ _ => rfl⟩
    obtain ⟨x, hx⟩ := polar τ c0 hc0 B hB0
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hmemW : ∀ w, B w x = 0 → w ∈ (k ∙ x).orthogonalBilin B := by
      intro w hw
      rw [Submodule.mem_orthogonalBilin_iff]
      intro n hn
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hn
      rw [map_smul, LinearMap.smul_apply, hB w x, hw, map_zero, smul_zero]
    have hdecomp : ∀ z, z + (-(B z x / B x x)) • x ∈ (k ∙ x).orthogonalBilin B := by
      intro z
      apply hmemW
      rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, neg_mul,
        div_mul_cancel₀ _ hx, add_neg_cancel]
    have hcompl : IsCompl (k ∙ x) ((k ∙ x).orthogonalBilin B) := by
      constructor
      · exact disjoint_iff.2 (LinearMap.span_singleton_inf_orthogonal_eq_bot B x hx)
      · rw [codisjoint_iff, eq_top_iff]
        intro z _
        have hz := hdecomp z
        have hzz : z = (z + (-(B z x / B x x)) • x) + (B z x / B x x) • x := by
          rw [neg_smul]
          abel
        rw [hzz]
        exact Submodule.add_mem _ (Submodule.mem_sup_right hz)
          (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)))
    have hfin : finrank k ((k ∙ x).orthogonalBilin B) = d := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
      rw [finrank_span_singleton hx0, hd] at h1
      omega
    let B' := B.domRestrict₁₂ ((k ∙ x).orthogonalBilin B) ((k ∙ x).orthogonalBilin B)
    have hB' : ∀ a b, B' b a = τ (B' a b) := fun a b => hB a b
    obtain ⟨v', hv'⟩ := ih ((k ∙ x).orthogonalBilin B) hfin B' hB'
    have hli : ∀ (c : k), ∀ y ∈ (k ∙ x).orthogonalBilin B, c • x + y = 0 → c = 0 := by
      intro c y hy hc
      have hBxy : B x y = 0 :=
        (Submodule.mem_orthogonalBilin_iff.1 hy) x (Submodule.mem_span_singleton_self x)
      have hy2 : y = -(c • x) := eq_neg_of_add_eq_zero_right hc
      rw [hy2, map_neg, map_smulₛₗ, smul_eq_mul, neg_eq_zero, mul_eq_zero] at hBxy
      rcases hBxy with h | h
      · exact (map_eq_zero τ).1 h
      · exact absurd h hx
    have hsp : ∀ z : V, ∃ c : k, z + c • x ∈ (k ∙ x).orthogonalBilin B :=
      fun z => ⟨_, hdecomp z⟩
    refine ⟨Basis.mkFinCons x v' hli hsp, ?_⟩
    rw [Basis.coe_mkFinCons]
    intro j i
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij <;>
      simp only [Function.onFun, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
    · exact (hij rfl).elim
    · change B (v' j : V) x = 0
      rw [hB x (v' j), (v' j).prop x (Submodule.mem_span_singleton_self x), map_zero]
    · exact (v' i).prop _ (Submodule.mem_span_singleton_self x)
    · exact hv' (ne_of_apply_ne _ hij)

theorem field_facts (k₀ k : Type) [Field k₀] [Field k] [Algebra k₀ k]
    (h2 : finrank k₀ k = 2) (τ : k ≃ₐ[k₀] k) (hτ : τ ≠ AlgEquiv.refl) :
    (∃ c, τ c ≠ c) ∧ (∀ z, τ (τ z) = z) ∧ (∀ z, τ z = z → ∃ a, algebraMap k₀ k a = z) := by
  have hc : ∃ c, τ c ≠ c := by
    by_contra hcon
    push_neg at hcon
    exact hτ (AlgEquiv.ext fun z => by rw [hcon z]; rfl)
  obtain ⟨y, hy⟩ := hc
  have hyn : ∀ a : k₀, algebraMap k₀ k a ≠ y := by
    intro a ha
    apply hy
    rw [← ha, AlgEquiv.commutes]
  have hli : LinearIndependent k₀ ![(1 : k), y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
    by_cases ht : t = 0
    · subst ht
      rw [map_zero, zero_mul, add_zero, map_eq_zero] at hst
      exact ⟨hst, rfl⟩
    · exfalso
      apply hyn (-(s / t))
      have htk : algebraMap k₀ k t ≠ 0 := (map_ne_zero _).2 ht
      have key : algebraMap k₀ k (-(s / t)) * algebraMap k₀ k t = y * algebraMap k₀ k t := by
        rw [← map_mul, neg_mul, div_mul_cancel₀ s ht, map_neg]
        linear_combination -hst
      exact mul_right_cancel₀ htk key
  have : FiniteDimensional k₀ k := Module.finite_of_finrank_pos (by omega)
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by rw [h2]; rfl)
  rw [Matrix.range_cons_cons_empty] at hspan
  have hrep : ∀ z : k, ∃ a b : k₀, algebraMap k₀ k a + algebraMap k₀ k b * y = z := by
    intro z
    have hz : z ∈ Submodule.span k₀ ({1, y} : Set k) := by
      rw [hspan]
      trivial
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hz
    exact ⟨a, b, by rw [← hab, Algebra.smul_def, Algebra.smul_def, mul_one]⟩
  have hfix : ∀ z, τ z = z → ∃ a, algebraMap k₀ k a = z := by
    intro z hz
    obtain ⟨a, b, rfl⟩ := hrep z
    refine ⟨a, ?_⟩
    rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes] at hz
    have h3 : algebraMap k₀ k b * (τ y - y) = 0 := by linear_combination hz
    rcases mul_eq_zero.1 h3 with h | h
    · rw [h, zero_mul, add_zero]
    · exact absurd (sub_eq_zero.1 h) hy
  obtain ⟨p, q, hpq⟩ := hrep (y * y)
  have hty : τ y = algebraMap k₀ k q - y := by
    have h1 : τ y * τ y = algebraMap k₀ k p + algebraMap k₀ k q * τ y := by
      rw [← map_mul, ← hpq, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes]
    have h3 : (τ y - y) * (τ y - (algebraMap k₀ k q - y)) = 0 := by
      linear_combination h1 + hpq
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd (sub_eq_zero.1 h) hy
    · exact sub_eq_zero.1 h
  have hinv : ∀ z, τ (τ z) = z := by
    intro z
    obtain ⟨a, b, rfl⟩ := hrep z
    simp only [map_add, map_mul, AlgEquiv.commutes, hty, map_sub]
    ring
  exact ⟨⟨y, hy⟩, hinv, hfix⟩

end OMA.H384989

theorem OMA.solution : type_of% @OMA.S_mo_384989.main := by
  intro k₀ k _ _ _ _ h2 τ hτ h hh
  obtain ⟨⟨c0, hc0⟩, hinv, hfix⟩ := OMA.H384989.field_facts k₀ k h2 τ hτ
  obtain ⟨σ, hσ⟩ : ∃ σ : k →+* k, ∀ z, σ z = τ z := ⟨τ.toRingEquiv.toRingHom, fun _ => rfl⟩
  have hc0' : σ c0 ≠ c0 := by rw [hσ]; exact hc0
  have hinv' : ∀ z, σ (σ z) = z := fun z => by rw [hσ, hσ]; exact hinv z
  have hhij : ∀ i j, h j i = σ (h i j) := by
    intro i j
    have hji := congrFun (congrFun hh j) i
    rw [hσ, ← hji]
    rfl
  let B : (Fin 3 → k) →ₗ[k] (Fin 3 → k) →ₛₗ[σ] k :=
    LinearMap.mk₂'ₛₗ (RingHom.id k) σ (fun u v => ∑ i, ∑ j, u i * h i j * σ (v j))
      (by
        intro m₁ m₂ n
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (by
        intro c m n
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
      (by
        intro m n₁ n₂
        simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib])
      (by
        intro c m n
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have hBapp : ∀ u v, B u v = ∑ i, ∑ j, u i * h i j * σ (v j) := fun u v => rfl
  have hBherm : ∀ x y, B y x = σ (B x y) := by
    intro x y
    rw [hBapp, hBapp, map_sum]
    simp_rw [map_sum, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hinv', ← hhij]
    ring
  obtain ⟨b, hb⟩ :=
    OMA.H384989.exists_ortho k σ c0 hc0' 3 (Fin 3 → k) (Module.finrank_fin_fun k) B hBherm
  let g : Matrix (Fin 3) (Fin 3) k := Matrix.of fun a i => b a i
  have hg : IsUnit g := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact b.linearIndependent
  have hentry : ∀ a c, (g * h * (g.map τ).transpose) a c = B (b a) (b c) := by
    intro a c
    rw [hBapp]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, g, Matrix.of_apply,
      hσ, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hdiag : ∀ a, ∃ m : k₀, algebraMap k₀ k m = B (b a) (b a) := by
    intro a
    apply hfix
    rw [← hσ]
    exact (hBherm _ _).symm
  choose μ hμ using hdiag
  refine ⟨g, hg, μ, ?_⟩
  ext a c
  rw [hentry, Matrix.diagonal_apply]
  split_ifs with hac
  · subst hac
    exact (hμ a).symm
  · exact hb hac
