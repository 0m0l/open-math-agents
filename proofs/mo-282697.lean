import OMAStatements.S_mo_282697

/-!
# Disproof of MO 282697: Unbounded curve intersections in complex abelian varieties

We take `E : Y² Z = X³ - X Z² ⊆ ℙ²(ℂ)`, `A = E × E × E ⊆ ℙ²⁶(ℂ)` via the triple Segre embedding,
and the smooth projective irreducible generating curve `C = E ×_{ℙ¹} E ×_{ℙ¹} E ⊆ A` defined by
three Möbius-shifted double covers `π₁, π₂, π₃ : E → ℙ¹(ℂ)` with pairwise disjoint branch loci.
With `X = C`, the regular morphisms `f_k(P₁, P₂, P₃) = (P₁, P₂, (2^(k+2) + 1) • P₃)` satisfy
`f_k(C) ≠ C` (witnessed by a lift of an exact `2^(k+3)`-torsion point) while fixing at least
`2^(k+2)` torsion lifts in `f_k(C) ∩ C`, exceeding any prescribed bound `B`.
-/

namespace OMA.P_mo_282697

open OMA.S_mo_282697 MvPolynomial

/-! ### Section 1: Projective space, Zariski topology, regular morphisms, and IFT smoothness -/

lemma homog_eval_smul {N d : ℕ} {F : MvPolynomial (Fin (N + 1)) ℂ}
    (hF : F.IsHomogeneous d) (c : ℂ) (v : Fin (N + 1) → ℂ) :
    MvPolynomial.eval (c • v) F = c ^ d * MvPolynomial.eval v F := by
  rw [F.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hsdeg : ∑ i ∈ s.support, s i = d := by
    have hcoeff : MvPolynomial.coeff s F ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    simpa [Finsupp.weight_apply, Finsupp.sum] using hF hcoeff
  simp only [MvPolynomial.eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsdeg]
  ring

lemma rep_eq_smul_of_mk {N : ℕ} {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (Projectivization.mk ℂ v hv).rep = c • v := by
  have hmk : Projectivization.mk ℂ (Projectivization.mk ℂ v hv).rep
      (Projectivization.rep_nonzero _) = Projectivization.mk ℂ v hv :=
    Projectivization.mk_rep _
  rw [Projectivization.mk_eq_mk_iff] at hmk
  rcases hmk with ⟨a, ha⟩
  exact ⟨(a : ℂ), a.ne_zero, ha.symm⟩

lemma homogZeroAt_mk_iff {N d : ℕ} {F : MvPolynomial (Fin (N + 1)) ℂ}
    (hF : F.IsHomogeneous d) {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) :
    HomogZeroAt F (Projectivization.mk ℂ v hv) ↔ MvPolynomial.eval v F = 0 := by
  unfold HomogZeroAt
  rcases rep_eq_smul_of_mk hv with ⟨c, hc, hrep⟩
  rw [hrep, homog_eval_smul hF, mul_eq_zero]
  simp [pow_ne_zero d hc]

lemma homogZeroAt_of_eval_eq_zero {N d : ℕ} {F : MvPolynomial (Fin (N + 1)) ℂ}
    (hF : F.IsHomogeneous d) {p : ProjSpace N} {v : Fin (N + 1) → ℂ} (hv : v ≠ 0)
    (hp : p = Projectivization.mk ℂ v hv) :
    HomogZeroAt F p ↔ MvPolynomial.eval v F = 0 := by
  subst hp
  exact homogZeroAt_mk_iff hF hv

lemma mk_eq_mk_iff_exists_ne_zero {N : ℕ} {v w : Fin (N + 1) → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw ↔
      ∃ c : ℂ, c ≠ 0 ∧ c • w = v := by
  rw [Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(a : ℂ), a.ne_zero, ha⟩
  · rintro ⟨c, hc, hcw⟩
    exact ⟨Units.mk0 c hc, hcw⟩

lemma isZariskiClosed_univ {N : ℕ} : IsZariskiClosed (Set.univ : Set (ProjSpace N)) := by
  refine ⟨∅, by simp, ?_⟩
  ext p
  simp

lemma isZariskiClosed_empty {N : ℕ} : IsZariskiClosed (∅ : Set (ProjSpace N)) := by
  refine ⟨{MvPolynomial.C (1 : ℂ)}, ?_, ?_⟩
  · intro F hF
    rw [Set.mem_singleton_iff] at hF
    subst hF
    exact ⟨0, MvPolynomial.isHomogeneous_C _ _⟩
  · ext p
    simp [HomogZeroAt]

lemma isZariskiClosed_inter {N : ℕ} {S₁ S₂ : Set (ProjSpace N)}
    (h₁ : IsZariskiClosed S₁) (h₂ : IsZariskiClosed S₂) :
    IsZariskiClosed (S₁ ∩ S₂) := by
  rcases h₁ with ⟨I₁, hI₁, rfl⟩
  rcases h₂ with ⟨I₂, hI₂, rfl⟩
  refine ⟨I₁ ∪ I₂, ?_, ?_⟩
  · intro F hF
    rcases hF with hF | hF
    · exact hI₁ F hF
    · exact hI₂ F hF
  · ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun ⟨h1, h2⟩ F hF => hF.elim (h1 F) (h2 F),
      fun h => ⟨fun F hF => h F (Or.inl hF), fun F hF => h F (Or.inr hF)⟩⟩

lemma isZariskiClosed_union {N : ℕ} {S₁ S₂ : Set (ProjSpace N)}
    (h₁ : IsZariskiClosed S₁) (h₂ : IsZariskiClosed S₂) :
    IsZariskiClosed (S₁ ∪ S₂) := by
  rcases h₁ with ⟨I₁, hI₁, rfl⟩
  rcases h₂ with ⟨I₂, hI₂, rfl⟩
  refine ⟨{H | ∃ F₁ ∈ I₁, ∃ F₂ ∈ I₂, H = F₁ * F₂}, ?_, ?_⟩
  · rintro _ ⟨F₁, hF₁, F₂, hF₂, rfl⟩
    rcases hI₁ F₁ hF₁ with ⟨d₁, hd₁⟩
    rcases hI₂ F₂ hF₂ with ⟨d₂, hd₂⟩
    exact ⟨d₁ + d₂, hd₁.mul hd₂⟩
  · ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h) _ ⟨F₁, hF₁, F₂, hF₂, rfl⟩
      · have hz : MvPolynomial.eval p.rep F₁ = 0 := h F₁ hF₁
        simp only [HomogZeroAt, map_mul, hz, zero_mul]
      · have hz : MvPolynomial.eval p.rep F₂ = 0 := h F₂ hF₂
        simp only [HomogZeroAt, map_mul, hz, mul_zero]
    · intro h
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨⟨F₁, hF₁, hne1⟩, ⟨F₂, hF₂, hne2⟩⟩
      have hmul := h (F₁ * F₂) ⟨F₁, hF₁, F₂, hF₂, rfl⟩
      simp only [HomogZeroAt, map_mul, mul_eq_zero] at hmul
      exact hmul.elim hne1 hne2

lemma isZariskiClosed_sInter {N : ℕ} {ι : Type*} (S : ι → Set (ProjSpace N))
    (hS : ∀ i, IsZariskiClosed (S i)) :
    IsZariskiClosed (⋂ i, S i) := by
  choose I hI hEq using hS
  refine ⟨⋃ i, I i, ?_, ?_⟩
  · intro F hF
    rw [Set.mem_iUnion] at hF
    rcases hF with ⟨i, hi⟩
    exact hI i F hi
  · ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hp F ⟨i, hi⟩
      have hpi := hp i
      rw [hEq i] at hpi
      exact hpi F hi
    · intro hp i
      rw [hEq i]
      intro F hi
      exact hp F ⟨i, hi⟩

lemma isZariskiClosed_zeroLocus_single {N d : ℕ} (F : MvPolynomial (Fin (N + 1)) ℂ)
    (hF : F.IsHomogeneous d) :
    IsZariskiClosed {p : ProjSpace N | HomogZeroAt F p} :=
  ⟨{F}, by intro G hG; rw [Set.mem_singleton_iff] at hG; exact ⟨d, hG ▸ hF⟩,
    by ext p; simp⟩

lemma isZariskiClosed_zeroLocus_fin {N m : ℕ}
    (F : Fin m → MvPolynomial (Fin (N + 1)) ℂ)
    (hF : ∀ k, ∃ d, (F k).IsHomogeneous d) :
    IsZariskiClosed {p : ProjSpace N | ∀ k, HomogZeroAt (F k) p} := by
  refine ⟨Set.range F, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hF k
  · ext p
    simp

lemma isZariskiClosed_compl_nonvanishing_single {N d : ℕ}
    (F : MvPolynomial (Fin (N + 1)) ℂ) (hF : F.IsHomogeneous d) :
    IsZariskiClosed ({p : ProjSpace N | ¬ HomogZeroAt F p}ᶜ) := by
  have hEq : ({p : ProjSpace N | ¬ HomogZeroAt F p}ᶜ) = {p : ProjSpace N | HomogZeroAt F p} := by
    ext p; simp
  rw [hEq]
  exact isZariskiClosed_zeroLocus_single F hF

lemma isZariskiClosed_compl_nonvanishing_fin {N m : ℕ}
    (F : Fin m → MvPolynomial (Fin (N + 1)) ℂ)
    (hF : ∀ k, ∃ d, (F k).IsHomogeneous d) :
    IsZariskiClosed ({p : ProjSpace N | ∃ k, ¬ HomogZeroAt (F k) p}ᶜ) := by
  have hEq : ({p : ProjSpace N | ∃ k, ¬ HomogZeroAt (F k) p}ᶜ) =
      {p : ProjSpace N | ∀ k, HomogZeroAt (F k) p} := by
    ext p; simp
  rw [hEq]
  exact isZariskiClosed_zeroLocus_fin F hF

lemma isHomogeneous_bind₁ {M N d₁ d₂ : ℕ}
    (F : Fin (N + 1) → MvPolynomial (Fin (M + 1)) ℂ)
    (hF : ∀ j, (F j).IsHomogeneous d₁)
    (G : MvPolynomial (Fin (N + 1)) ℂ) (hG : G.IsHomogeneous d₂) :
    (MvPolynomial.bind₁ F G).IsHomogeneous (d₁ * d₂) := by
  rw [MvPolynomial.IsHomogeneous] at hG ⊢
  rw [G.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun s hs => ?_)
  have hsdeg : ∑ i ∈ s.support, s i = d₂ := by
    have hcoeff : MvPolynomial.coeff s G ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    simpa [Finsupp.weight_apply, Finsupp.sum] using hG hcoeff
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right,
    Finsupp.prod, map_prod]
  have hC : (MvPolynomial.C (MvPolynomial.coeff s G) :
      MvPolynomial (Fin (M + 1)) ℂ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have hprod : (∏ x ∈ s.support, MvPolynomial.bind₁ F (MvPolynomial.X x ^ s x)).IsHomogeneous
      (∑ x ∈ s.support, d₁ * s x) := by
    refine MvPolynomial.IsHomogeneous.prod _ _ _ (fun x _ => ?_)
    rw [map_pow, MvPolynomial.bind₁_X_right]
    exact (mul_comm (s x) d₁) ▸ (hF x).pow (s x)
  have hsum : ∑ x ∈ s.support, d₁ * s x = d₁ * d₂ := by
    rw [← Finset.mul_sum, hsdeg]
  rw [hsum] at hprod
  simpa using hC.mul hprod

lemma eval_bind₁_eq {α β : Type*}
    (F : β → MvPolynomial α ℂ) (G : MvPolynomial β ℂ) (v : α → ℂ) :
    MvPolynomial.eval v (MvPolynomial.bind₁ F G) =
      MvPolynomial.eval (fun j => MvPolynomial.eval v (F j)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f j hf => simp [map_mul, hf]

lemma isRegularMorphism_id {N : ℕ} {V : Set (ProjSpace N)} :
    IsRegularMorphism (id : V → V) := by
  intro p
  refine ⟨Set.univ, 1, fun j => MvPolynomial.X j,
    by rw [Set.compl_univ]; exact isZariskiClosed_empty, trivial,
    fun j => MvPolynomial.isHomogeneous_X ℂ j, ?_⟩
  intro q _
  have hq : (fun j => MvPolynomial.eval q.1.rep (MvPolynomial.X j)) ≠ 0 := by
    simpa using q.1.rep_nonzero
  refine ⟨hq, ?_⟩
  simp [Projectivization.mk_rep]

lemma isRegularMorphism_const {M N : ℕ} {V : Set (ProjSpace M)} {W : Set (ProjSpace N)}
    (w₀ : W) : IsRegularMorphism (fun _ : V => w₀) := by
  intro p
  refine ⟨Set.univ, 0, fun j => MvPolynomial.C (w₀.1.rep j),
    by rw [Set.compl_univ]; exact isZariskiClosed_empty, trivial,
    fun j => MvPolynomial.isHomogeneous_C _ _, ?_⟩
  intro q _
  have hq : (fun j => MvPolynomial.eval q.1.rep (MvPolynomial.C (w₀.1.rep j))) ≠ 0 := by
    simpa using w₀.1.rep_nonzero
  refine ⟨hq, ?_⟩
  simp [Projectivization.mk_rep]

lemma isRegularMorphism_sub_incl {N : ℕ} {V W : Set (ProjSpace N)} (hVW : V ⊆ W) :
    IsRegularMorphism (fun p : V => (⟨p.1, hVW p.2⟩ : W)) := by
  intro p
  refine ⟨Set.univ, 1, fun j => MvPolynomial.X j,
    by rw [Set.compl_univ]; exact isZariskiClosed_empty, trivial,
    fun j => MvPolynomial.isHomogeneous_X ℂ j, ?_⟩
  intro q _
  have hq : (fun j => MvPolynomial.eval q.1.rep (MvPolynomial.X j)) ≠ 0 := by
    simpa using q.1.rep_nonzero
  refine ⟨hq, ?_⟩
  simp [Projectivization.mk_rep]

lemma isRegularMorphism_comp {M N K : ℕ}
    {V : Set (ProjSpace M)} {W : Set (ProjSpace N)} {Z : Set (ProjSpace K)}
    {f : V → W} {g : W → Z} (hf : IsRegularMorphism f) (hg : IsRegularMorphism g) :
    IsRegularMorphism (g ∘ f) := by
  intro p
  rcases hf p with ⟨U₁, d₁, F, hU₁, hpU₁, hFhom, hfF⟩
  rcases hg (f p) with ⟨U₂, d₂, G, hU₂, hfpU₂, hGhom, hgG⟩
  rcases hU₂ with ⟨I₂, hI₂, hU₂eq⟩
  have hfp_not : (f p).1 ∉ U₂ᶜ := by simpa using hfpU₂
  rw [hU₂eq] at hfp_not
  simp only [Set.mem_ofPred_eq, not_forall] at hfp_not
  rcases hfp_not with ⟨P₀, hP₀I₂, hP₀ne⟩
  rcases hI₂ P₀ hP₀I₂ with ⟨dP, hdP⟩
  let Q₀ : MvPolynomial (Fin (M + 1)) ℂ := MvPolynomial.bind₁ F P₀
  have hQ₀hom : Q₀.IsHomogeneous (d₁ * dP) := isHomogeneous_bind₁ F hFhom P₀ hdP
  let U₃ : Set (ProjSpace M) := {r | ¬ HomogZeroAt Q₀ r}
  have hU₃ : IsZariskiClosed U₃ᶜ := isZariskiClosed_compl_nonvanishing_single Q₀ hQ₀hom
  have hpU₃ : p.1 ∈ U₃ := by
    change ¬ MvPolynomial.eval p.1.rep (MvPolynomial.bind₁ F P₀) = 0
    rw [eval_bind₁_eq]
    rcases hfF p hpU₁ with ⟨hpFne, hfpEq⟩
    intro hz
    apply hP₀ne
    rw [homogZeroAt_of_eval_eq_zero hdP hpFne hfpEq]
    exact hz
  let U : Set (ProjSpace M) := U₁ ∩ U₃
  have hU : IsZariskiClosed Uᶜ := by
    rw [Set.compl_inter]
    exact isZariskiClosed_union hU₁ hU₃
  let H : Fin (K + 1) → MvPolynomial (Fin (M + 1)) ℂ := fun k => MvPolynomial.bind₁ F (G k)
  refine ⟨U, d₁ * d₂, H, hU, ⟨hpU₁, hpU₃⟩,
    fun k => isHomogeneous_bind₁ F hFhom (G k) (hGhom k), ?_⟩
  intro q ⟨hqU₁, hqU₃⟩
  rcases hfF q hqU₁ with ⟨hqFne, hfqEq⟩
  have hfqU₂ : (f q).1 ∈ U₂ := by
    by_contra hnot
    have hmem : (f q).1 ∈ U₂ᶜ := hnot
    rw [hU₂eq] at hmem
    have hP₀zero := hmem P₀ hP₀I₂
    rw [homogZeroAt_of_eval_eq_zero hdP hqFne hfqEq] at hP₀zero
    apply hqU₃
    change MvPolynomial.eval q.1.rep (MvPolynomial.bind₁ F P₀) = 0
    rw [eval_bind₁_eq]
    exact hP₀zero
  rcases hgG (f q) hfqU₂ with ⟨hfqGne, hgfqEq⟩
  rcases rep_eq_smul_of_mk hqFne with ⟨c, hc, hrep⟩
  have hHval : (fun k => MvPolynomial.eval q.1.rep (H k)) =
      c⁻¹ ^ d₂ • (fun k => MvPolynomial.eval (f q).1.rep (G k)) := by
    ext k
    simp only [H, eval_bind₁_eq, Pi.smul_apply, smul_eq_mul, hfqEq, hrep,
      homog_eval_smul (hGhom k)]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul]
  have hqHne : (fun k => MvPolynomial.eval q.1.rep (H k)) ≠ 0 := by
    rw [hHval]
    exact smul_ne_zero (pow_ne_zero d₂ (inv_ne_zero hc)) hfqGne
  refine ⟨hqHne, ?_⟩
  rw [Function.comp_apply, hgfqEq, mk_eq_mk_iff_exists_ne_zero]
  refine ⟨c ^ d₂, pow_ne_zero d₂ hc, ?_⟩
  rw [hHval, smul_smul, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_smul]

lemma isRegularMorphism_segre_pair {M N₁ N₂ : ℕ}
    {V : Set (ProjSpace M)} {W₁ : Set (ProjSpace N₁)} {W₂ : Set (ProjSpace N₂)}
    {f₁ : V → W₁} {f₂ : V → W₂} (hf₁ : IsRegularMorphism f₁) (hf₂ : IsRegularMorphism f₂) :
    IsRegularMorphism (W := segreProd W₁ W₂)
      (fun p => ⟨segreMap (f₁ p).1 (f₂ p).1, ⟨f₁ p, f₂ p, rfl⟩⟩) := by
  intro p
  rcases hf₁ p with ⟨U₁, d₁, F₁, hU₁, hpU₁, hF₁hom, hf₁F⟩
  rcases hf₂ p with ⟨U₂, d₂, F₂, hU₂, hpU₂, hF₂hom, hf₂F⟩
  let H : Fin ((N₁ * N₂ + N₁ + N₂) + 1) → MvPolynomial (Fin (M + 1)) ℂ :=
    fun k => F₁ ((segreEquiv N₁ N₂).symm k).1 * F₂ ((segreEquiv N₁ N₂).symm k).2
  refine ⟨U₁ ∩ U₂, d₁ + d₂, H,
    by rw [Set.compl_inter]; exact isZariskiClosed_union hU₁ hU₂,
    ⟨hpU₁, hpU₂⟩,
    fun k => (hF₁hom _).mul (hF₂hom _), ?_⟩
  intro q ⟨hqU₁, hqU₂⟩
  rcases hf₁F q hqU₁ with ⟨hq₁ne, hfq₁⟩
  rcases hf₂F q hqU₂ with ⟨hq₂ne, hfq₂⟩
  rcases rep_eq_smul_of_mk hq₁ne with ⟨c₁, hc₁, hrep₁⟩
  rcases rep_eq_smul_of_mk hq₂ne with ⟨c₂, hc₂, hrep₂⟩
  have hval : (fun k => MvPolynomial.eval q.1.rep (H k)) =
      (c₁ * c₂)⁻¹ • segreVec (f₁ q).1.rep (f₂ q).1.rep := by
    ext k
    simp only [H, segreVec, map_mul, Pi.smul_apply, smul_eq_mul, hfq₁, hfq₂, hrep₁, hrep₂]
    field_simp [hc₁, hc₂]
  have hne : (fun k => MvPolynomial.eval q.1.rep (H k)) ≠ 0 := by
    rw [hval]
    have hsne : segreVec (f₁ q).1.rep (f₂ q).1.rep ≠ 0 := by
      rcases Function.ne_iff.mp (f₁ q).1.rep_nonzero with ⟨i, hi⟩
      rcases Function.ne_iff.mp (f₂ q).1.rep_nonzero with ⟨j, hj⟩
      intro h0
      have hij : (f₁ q).1.rep i * (f₂ q).1.rep j = 0 := by
        have := congrFun h0 (segreEquiv N₁ N₂ (i, j))
        simpa [segreVec] using this
      exact mul_ne_zero hi hj hij
    exact smul_ne_zero (inv_ne_zero (mul_ne_zero hc₁ hc₂)) hsne
  refine ⟨hne, ?_⟩
  change segreMap (f₁ q).1 (f₂ q).1 = _
  unfold segreMap
  rw [mk_eq_mk_iff_exists_ne_zero]
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
  rw [hval, smul_smul, mul_inv_cancel₀ (mul_ne_zero hc₁ hc₂), one_smul]

/-! #### Differentiability of `MvPolynomial.eval` and the Generic IFT Smoothness Lemma -/

lemma polyDiff_apply {N : ℕ} (x v : Fin N → ℂ) (g : MvPolynomial (Fin N) ℂ) :
    polyDiff x g v = ∑ j : Fin N, MvPolynomial.eval x (MvPolynomial.pderiv j g) * v j := by
  simp [polyDiff]

lemma polyDiff_C {N : ℕ} (x : Fin N → ℂ) (a : ℂ) :
    polyDiff x (MvPolynomial.C a) = 0 := by
  ext v
  simp [polyDiff_apply]

lemma polyDiff_X {N : ℕ} (x : Fin N → ℂ) (j : Fin N) :
    polyDiff x (MvPolynomial.X j) = LinearMap.proj j := by
  ext v
  simp [polyDiff_apply, MvPolynomial.pderiv_X, Pi.single_apply]

lemma polyDiff_add {N : ℕ} (x : Fin N → ℂ) (f g : MvPolynomial (Fin N) ℂ) :
    polyDiff x (f + g) = polyDiff x f + polyDiff x g := by
  ext v
  simp [polyDiff_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma polyDiff_sub {N : ℕ} (x : Fin N → ℂ) (f g : MvPolynomial (Fin N) ℂ) :
    polyDiff x (f - g) = polyDiff x f - polyDiff x g := by
  apply LinearMap.ext; intro v
  rw [LinearMap.sub_apply, polyDiff_apply, polyDiff_apply, polyDiff_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_sub, map_sub, sub_mul]

lemma polyDiff_mul {N : ℕ} (x : Fin N → ℂ) (f g : MvPolynomial (Fin N) ℂ) :
    polyDiff x (f * g) =
      MvPolynomial.eval x g • polyDiff x f + MvPolynomial.eval x f • polyDiff x g := by
  apply LinearMap.ext; intro v
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, polyDiff_apply, polyDiff_apply, polyDiff_apply,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
  ring

lemma hasStrictFDerivAt_mvPoly_eval {N : ℕ} (g : MvPolynomial (Fin N) ℂ) (x : Fin N → ℂ) :
    HasStrictFDerivAt (fun y : Fin N → ℂ => MvPolynomial.eval y g)
      (polyDiff x g).toContinuousLinearMap x := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    have h0 : (polyDiff x (MvPolynomial.C a)).toContinuousLinearMap = 0 := by
      rw [polyDiff_C]; rfl
    rw [h0]
    simpa using hasStrictFDerivAt_const a x
  | add f g hf hg =>
    have hadd : (polyDiff x (f + g)).toContinuousLinearMap =
        (polyDiff x f).toContinuousLinearMap + (polyDiff x g).toContinuousLinearMap := by
      rw [polyDiff_add]; rfl
    rw [hadd]
    simpa only [map_add] using hf.fun_add hg
  | mul_X f j hf =>
    have hX : HasStrictFDerivAt (fun y : Fin N → ℂ => y j)
        (polyDiff x (MvPolynomial.X j)).toContinuousLinearMap x := by
      have hproj : (polyDiff x (MvPolynomial.X j)).toContinuousLinearMap =
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j := by
        ext v; simp [polyDiff_X]
      rw [hproj]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j).hasStrictFDerivAt
    have hmul := hf.fun_mul hX
    have hder : (polyDiff x (f * MvPolynomial.X j)).toContinuousLinearMap =
        MvPolynomial.eval x f • (polyDiff x (MvPolynomial.X j)).toContinuousLinearMap +
        x j • (polyDiff x f).toContinuousLinearMap := by
      ext v
      simp [polyDiff_mul, add_comm]
    rw [hder]
    simpa only [map_mul, MvPolynomial.eval_X] using hmul

lemma continuous_mvPoly_eval {N : ℕ} (g : MvPolynomial (Fin N) ℂ) :
    Continuous (fun y : Fin N → ℂ => MvPolynomial.eval y g) :=
  continuous_iff_continuousAt.mpr (fun x => (hasStrictFDerivAt_mvPoly_eval g x).continuousAt)

lemma hasDerivAt_mvPoly_eval_comp {N : ℕ} (g : MvPolynomial (Fin N) ℂ)
    {γ : ℂ → (Fin N → ℂ)} {x v : Fin N → ℂ} {t₀ : ℂ}
    (hγ0 : γ t₀ = x) (hγ : HasDerivAt γ v t₀) :
    HasDerivAt (fun t => MvPolynomial.eval (γ t) g) (polyDiff x g v) t₀ := by
  have h1 := (hasStrictFDerivAt_mvPoly_eval g x).hasFDerivAt
  rw [← hγ0] at h1
  have h2 := h1.comp_hasDerivAt t₀ hγ
  rw [hγ0] at h2
  exact h2

/-- Dehomogenization of a homogeneous polynomial on `ℙ^N` in standard affine chart `i`. -/
noncomputable def dehomog {N : ℕ} (i : Fin (N + 1)) (H : MvPolynomial (Fin (N + 1)) ℂ) :
    MvPolynomial (Fin N) ℂ :=
  MvPolynomial.bind₁
    (Fin.insertNth (α := fun _ => MvPolynomial (Fin N) ℂ) i (1 : MvPolynomial (Fin N) ℂ)
      (fun j => MvPolynomial.X j)) H

lemma eval_dehomog {N : ℕ} (i : Fin (N + 1)) (H : MvPolynomial (Fin (N + 1)) ℂ)
    (y : Fin N → ℂ) :
    MvPolynomial.eval y (dehomog i H) =
      MvPolynomial.eval (Fin.insertNth (α := fun _ => ℂ) i (1 : ℂ) y) H := by
  unfold dehomog
  rw [eval_bind₁_eq]
  have hfun : (fun k : Fin (N + 1) =>
      MvPolynomial.eval y (Fin.insertNth (α := fun _ => MvPolynomial (Fin N) ℂ) i 1
        (fun j => MvPolynomial.X j) k)) =
      Fin.insertNth (α := fun _ => ℂ) i (1 : ℂ) y := by
    ext k
    refine Fin.succAboveCases i ?_ ?_ k
    · simp
    · intro j
      simp
  rw [hfun]

/-- Generic IFT smoothness theorem: if `V ∩ U` in chart `i` is locally cut out by `m` polynomials
`g` whose Jacobian at `x` is surjective, then `zariskiTangentSpace i V x = ker (polyJacobian x g)`
and hence its `ℂ`-dimension is `N - m`. -/
lemma finrank_zariskiTangentSpace_eq_of_local_equations {N m : ℕ}
    {V U : Set (ProjSpace N)} (i : Fin (N + 1)) (x : Fin N → ℂ)
    (g : Fin m → MvPolynomial (Fin N) ℂ)
    (hxV : affineChart i x ∈ V)
    (hU : IsZariskiClosed Uᶜ) (hxU : affineChart i x ∈ U)
    (hcut : ∀ y : Fin N → ℂ, affineChart i y ∈ U →
      (affineChart i y ∈ V ↔ ∀ k : Fin m, MvPolynomial.eval y (g k) = 0))
    (hsurj : Function.Surjective (polyJacobian x g)) :
    Module.finrank ℂ (zariskiTangentSpace i V x) = N - m := by
  rcases hU with ⟨I, hI, hUeq⟩
  have hxnot : affineChart i x ∉ Uᶜ := by simpa using hxU
  rw [hUeq] at hxnot
  simp only [Set.mem_ofPred_eq, not_forall] at hxnot
  rcases hxnot with ⟨H, hHI, hHne⟩
  rcases hI H hHI with ⟨dH, hdH⟩
  let h : MvPolynomial (Fin N) ℂ := dehomog i H
  have h_ne_x : MvPolynomial.eval x h ≠ 0 := by
    intro hz
    apply hHne
    unfold affineChart
    rw [homogZeroAt_mk_iff hdH, ← eval_dehomog i H x]
    exact hz
  have h_open : ∀ y : Fin N → ℂ, MvPolynomial.eval y h ≠ 0 → affineChart i y ∈ U := by
    intro y hy
    by_contra hnot
    have hmem : affineChart i y ∈ Uᶜ := hnot
    rw [hUeq] at hmem
    have hz := hmem H hHI
    unfold affineChart at hz
    rw [homogZeroAt_mk_iff hdH, ← eval_dehomog i H y] at hz
    exact hy hz
  have hg_x : ∀ k, MvPolynomial.eval x (g k) = 0 := (hcut x hxU).mp hxV
  have hker_eq : zariskiTangentSpace i V x = LinearMap.ker (polyJacobian x g) := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker]
      ext k
      have hmem : h * g k ∈ affineVanishingIdeal i V := by
        intro y hy
        simp only [map_mul]
        by_cases hy0 : MvPolynomial.eval y h = 0
        · simp [hy0]
        · rw [(hcut y (h_open y hy0)).mp hy k, mul_zero]
      have hdv : polyDiff x (h * g k) v = 0 := by
        unfold zariskiTangentSpace at hv
        rw [Submodule.mem_iInf] at hv
        exact LinearMap.mem_ker.mp (hv ⟨h * g k, hmem⟩)
      rw [polyDiff_mul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        hg_x k, zero_smul, zero_add, smul_eq_mul, mul_eq_zero] at hdv
      exact hdv.resolve_left h_ne_x
    · intro v hv
      unfold zariskiTangentSpace
      rw [Submodule.mem_iInf]
      rintro ⟨f, hf⟩
      rw [LinearMap.mem_ker]
      let J := polyJacobian x g
      let K := LinearMap.ker J
      obtain ⟨L, hKL⟩ := K.exists_isCompl
      let p : (Fin N → ℂ) →ₗ[ℂ] K := Submodule.projectionOnto K L hKL
      have hp : ∀ w : K, p w.1 = w := Submodule.projectionOnto_apply_left hKL
      let D : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ) × K := J.prod p
      have hD_inj : Function.Injective D := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro w hw
        rw [LinearMap.mem_ker] at hw
        have hJw : J w = 0 := congrArg Prod.fst hw
        have hpw : p w = 0 := congrArg Prod.snd hw
        have hwK : w ∈ K := LinearMap.mem_ker.mpr hJw
        have h1 : (⟨w, hwK⟩ : K) = 0 := by
          rw [← hp ⟨w, hwK⟩]; exact hpw
        exact congrArg Subtype.val h1
      have hD_surj : Function.Surjective D := by
        rintro ⟨u, w⟩
        rcases hsurj u with ⟨y, rfl⟩
        refine ⟨y + (w - p y).1, ?_⟩
        refine Prod.ext ?_ ?_
        · change J (y + (w - p y).1) = J y
          rw [map_add, LinearMap.mem_ker.mp (w - p y).2, add_zero]
        · change p (y + (w - p y).1) = w
          rw [map_add, hp (w - p y), add_sub_cancel]
      let Deq : (Fin N → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) × K :=
        LinearEquiv.ofBijective D ⟨hD_inj, hD_surj⟩
      let Dc : (Fin N → ℂ) ≃L[ℂ] (Fin m → ℂ) × K := Deq.toContinuousLinearEquiv
      let Φ : (Fin N → ℂ) → (Fin m → ℂ) × K :=
        fun y => (fun k => MvPolynomial.eval y (g k), p y)
      have hΦ_der : HasStrictFDerivAt Φ (Dc : (Fin N → ℂ) →L[ℂ] (Fin m → ℂ) × K) x := by
        have hJeq : J.toContinuousLinearMap =
            ContinuousLinearMap.pi (fun k => (polyDiff x (g k)).toContinuousLinearMap) := by
          ext w k
          simp [J, polyJacobian]
        have h1 : HasStrictFDerivAt (fun y : Fin N → ℂ => fun k => MvPolynomial.eval y (g k))
            J.toContinuousLinearMap x := by
          rw [hJeq, hasStrictFDerivAt_pi]
          intro k
          exact hasStrictFDerivAt_mvPoly_eval (g k) x
        have h2 : HasStrictFDerivAt (fun y : Fin N → ℂ => p y)
            p.toContinuousLinearMap x := p.toContinuousLinearMap.hasStrictFDerivAt
        have hprod := h1.prodMk h2
        have hDc : (Dc : (Fin N → ℂ) →L[ℂ] (Fin m → ℂ) × K) =
            J.toContinuousLinearMap.prod p.toContinuousLinearMap := by
          ext w <;> rfl
        rw [hDc]
        exact hprod
      let e := hΦ_der.toOpenPartialHomeomorph Φ
      have hx_src : x ∈ e.source := hΦ_der.mem_toOpenPartialHomeomorph_source
      have hΦx : Φ x = (0, p x) := by
        refine Prod.ext ?_ rfl
        ext k; exact hg_x k
      have hΦx_tgt : (0, p x) ∈ e.target := by
        rw [← hΦx]
        exact e.map_source hx_src
      have he_symm_0 : e.symm (0, p x) = x := by
        rw [← hΦx]
        exact e.left_inv hx_src
      have hsymm_der : HasStrictFDerivAt e.symm (Dc.symm : (Fin m → ℂ) × K →L[ℂ] (Fin N → ℂ))
          (0, p x) := by
        refine e.hasStrictFDerivAt_symm hΦx_tgt ?_
        rw [he_symm_0]
        exact hΦ_der
      let vK : K := ⟨v, hv⟩
      let line : ℂ → (Fin m → ℂ) × K := fun t => (0, p x + t • vK)
      have hline0 : line (0 : ℂ) = (0, p x) := by simp [line]
      have hline_der : HasDerivAt line (0, vK) (0 : ℂ) := by
        have h1 : HasDerivAt (fun _ : ℂ => (0 : Fin m → ℂ)) 0 (0 : ℂ) := hasDerivAt_const 0 0
        have h2 : HasDerivAt (fun t : ℂ => p x + t • vK) vK (0 : ℂ) := by
          have ht : HasDerivAt (fun t : ℂ => t • vK) vK (0 : ℂ) := by
            simpa using (hasDerivAt_id (0 : ℂ)).smul_const vK
          exact ht.const_add (p x)
        exact h1.prodMk h2
      let γ : ℂ → (Fin N → ℂ) := fun t => e.symm (line t)
      have hγ0 : γ (0 : ℂ) = x := by simp [γ, hline0, he_symm_0]
      have hDc_v : (Dc.symm : (Fin m → ℂ) × K →L[ℂ] (Fin N → ℂ)) (0, vK) = v := by
        change Dc.symm (0, vK) = v
        apply Dc.injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        symm
        change D v = (0, vK)
        refine Prod.ext (LinearMap.mem_ker.mp hv) (hp vK)
      have hsd : HasFDerivAt e.symm (Dc.symm : (Fin m → ℂ) × K →L[ℂ] (Fin N → ℂ)) (line 0) := by
        rw [hline0]; exact hsymm_der.hasFDerivAt
      have hγ_der := hsd.comp_hasDerivAt (0 : ℂ) hline_der
      rw [hDc_v] at hγ_der
      have hev_tgt : ∀ᶠ t in nhds (0 : ℂ), line t ∈ e.target := by
        have hmem : line (0 : ℂ) ∈ e.target := by rw [hline0]; exact hΦx_tgt
        exact hline_der.continuousAt.eventually_mem (e.open_target.mem_nhds hmem)
      have hev_h : ∀ᶠ t in nhds (0 : ℂ), MvPolynomial.eval (γ t) h ≠ 0 := by
        have hcont : ContinuousAt (fun t => MvPolynomial.eval (γ t) h) 0 :=
          (continuous_mvPoly_eval h).continuousAt.comp hγ_der.continuousAt
        exact hcont.eventually_ne (by rw [hγ0]; exact h_ne_x)
      have hev_zero : ∀ᶠ t in nhds (0 : ℂ), MvPolynomial.eval (γ t) f = 0 := by
        filter_upwards [hev_tgt, hev_h] with t ht_tgt ht_h
        have hΦγ : Φ (γ t) = line t := e.right_inv ht_tgt
        have hgγ : ∀ k, MvPolynomial.eval (γ t) (g k) = 0 := fun k =>
          congrFun (congrArg Prod.fst hΦγ) k
        have hmemV : affineChart i (γ t) ∈ V := (hcut (γ t) (h_open (γ t) ht_h)).mpr hgγ
        exact hf (γ t) hmemV
      have hf_der1 : HasDerivAt (fun t => MvPolynomial.eval (γ t) f) (polyDiff x f v) 0 := by
        have h1 := (hasStrictFDerivAt_mvPoly_eval f x).hasFDerivAt
        rw [← hγ0] at h1
        have h2 := h1.comp_hasDerivAt (0 : ℂ) hγ_der
        rw [hγ0] at h2
        exact h2
      have hf_der2 : HasDerivAt (fun t => MvPolynomial.eval (γ t) f) 0 0 :=
        (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hev_zero
      exact hf_der1.unique hf_der2
  rw [hker_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker (polyJacobian x g)
  have hrange : LinearMap.range (polyJacobian x g) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin, Fintype.card_fin] at hrn
  omega

lemma isSmoothOfDim_of_all_charts {N d : ℕ} {V : Set (ProjSpace N)} (hd : d ≤ N)
    (hall : ∀ (i : Fin (N + 1)) (x : Fin N → ℂ), affineChart i x ∈ V →
      ∃ (U : Set (ProjSpace N)) (g : Fin (N - d) → MvPolynomial (Fin N) ℂ),
        IsZariskiClosed Uᶜ ∧ affineChart i x ∈ U ∧
        (∀ y : Fin N → ℂ, affineChart i y ∈ U →
          (affineChart i y ∈ V ↔ ∀ k : Fin (N - d), MvPolynomial.eval y (g k) = 0)) ∧
        Function.Surjective (polyJacobian x g)) :
    IsSmoothOfDim V d := by
  refine ⟨hd, ?_, ?_⟩
  · intro i x hx
    rcases hall i x hx with ⟨U, g, hU, hxU, hcut, hsurj⟩
    have hfr := finrank_zariskiTangentSpace_eq_of_local_equations i x g hx hU hxU hcut hsurj
    omega
  · intro p hp
    rcases Function.ne_iff.mp p.rep_nonzero with ⟨i, hi⟩
    let x : Fin N → ℂ := fun j => (p.rep i)⁻¹ * p.rep (i.succAbove j)
    have hax : affineChart i x = p := by
      rw [← Projectivization.mk_rep p]
      unfold affineChart
      rw [mk_eq_mk_iff_exists_ne_zero]
      refine ⟨(p.rep i)⁻¹, inv_ne_zero hi, ?_⟩
      ext k
      refine Fin.succAboveCases i ?_ ?_ k
      · simp [inv_mul_cancel₀ hi]
      · intro j
        simp [x]
    rcases hall i x (hax.symm ▸ hp) with ⟨U, g, hU, hxU, hcut, hsurj⟩
    exact ⟨i, x, U, g, hax, hU, hax ▸ hxU, hcut, hsurj⟩

/-! ### Section 2: The Elliptic Curve `E : Y² Z = X³ - X Z²` over `ℂ` -/

/-- The Weierstrass curve `y² = x³ - x` over `ℂ`. -/
noncomputable def W0 : WeierstrassCurve.Affine ℂ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -1, a₆ := 0 }

lemma W0_Delta : W0.Δ = 64 := by
  simp [W0, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

lemma W0_Delta_ne_zero : W0.Δ ≠ 0 := by
  rw [W0_Delta]; norm_num

instance W0_isElliptic : WeierstrassCurve.IsElliptic W0 :=
  ⟨isUnit_iff_ne_zero.mpr W0_Delta_ne_zero⟩

lemma W0_equation_iff (x y : ℂ) : W0.Equation x y ↔ y ^ 2 = x ^ 3 - x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [W0, sub_eq_add_neg]

lemma W0_nonsingular_of_eq {x y : ℂ} (h : y ^ 2 = x ^ 3 - x) : W0.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨(W0_equation_iff x y).mpr h, ?_⟩
  simp only [W0, zero_mul, sub_zero]
  by_cases hy : y = 0
  · left
    subst hy
    have hfac : x * (x - 1) * (x + 1) = 0 := by linear_combination -h
    have hx : x = 0 ∨ x = 1 ∨ x = -1 := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rcases mul_eq_zero.mp h1 with h0 | h1'
        · exact Or.inl h0
        · exact Or.inr (Or.inl (sub_eq_zero.mp h1'))
      · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h2))
    rcases hx with rfl | rfl | rfl <;> norm_num
  · right
    intro heq
    apply hy
    linear_combination (1 / 2 : ℂ) * heq

/-- The defining homogeneous cubic `Y² Z - X³ + X Z²` of `E ⊆ ℙ²(ℂ)`. -/
noncomputable def F_E : MvPolynomial (Fin 3) ℂ :=
  X 1 ^ 2 * X 2 - X 0 ^ 3 + X 0 * X 2 ^ 2

lemma F_E_isHomogeneous : F_E.IsHomogeneous 3 := by
  unfold F_E
  have h0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ 0
  have h1 : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ 1
  have h2 : (X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ 2
  have ha : (X 1 ^ 2 * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 3 := by
    simpa using (h1.pow 2).mul h2
  have hb : (X 0 ^ 3 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 3 := by
    simpa using h0.pow 3
  have hc : (X 0 * X 2 ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 3 := by
    simpa using h0.mul (h2.pow 2)
  exact (ha.sub hb).add hc

lemma eval_F_E (v : Fin 3 → ℂ) :
    MvPolynomial.eval v F_E = v 1 ^ 2 * v 2 - v 0 ^ 3 + v 0 * v 2 ^ 2 := by
  simp [F_E]

/-- Carrier of `E ⊆ ℙ²(ℂ)`. -/
def ECarrier : Set (ProjSpace 2) := {p | HomogZeroAt F_E p}

lemma isZariskiClosed_E : IsZariskiClosed ECarrier :=
  isZariskiClosed_zeroLocus_single F_E F_E_isHomogeneous

lemma vecO_ne_zero : (![(0 : ℂ), 1, 0] : Fin 3 → ℂ) ≠ 0 := by
  intro h; exact one_ne_zero (congrFun h 1)

lemma vecAff_ne_zero (x y : ℂ) : (![x, y, (1 : ℂ)] : Fin 3 → ℂ) ≠ 0 := by
  intro h; exact one_ne_zero (congrFun h 2)

lemma vecO_mem_ECarrier : Projectivization.mk ℂ ![0, 1, 0] vecO_ne_zero ∈ ECarrier := by
  rw [ECarrier, Set.mem_ofPred_eq, homogZeroAt_mk_iff F_E_isHomogeneous, eval_F_E]
  simp

/-- The point at infinity `O = [0 : 1 : 0] ∈ E`. -/
noncomputable def ePointO : ECarrier :=
  ⟨Projectivization.mk ℂ ![0, 1, 0] vecO_ne_zero, vecO_mem_ECarrier⟩

lemma vecAff_mem_ECarrier (x y : ℂ) (h : y ^ 2 = x ^ 3 - x) :
    Projectivization.mk ℂ ![x, y, 1] (vecAff_ne_zero x y) ∈ ECarrier := by
  rw [ECarrier, Set.mem_ofPred_eq, homogZeroAt_mk_iff F_E_isHomogeneous, eval_F_E]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination h

/-- An affine point `[x : y : 1] ∈ E` with `y² = x³ - x`. -/
noncomputable def ePointAff (x y : ℂ) (h : y ^ 2 = x ^ 3 - x) : ECarrier :=
  ⟨Projectivization.mk ℂ ![x, y, 1] (vecAff_ne_zero x y), vecAff_mem_ECarrier x y h⟩

lemma ePointO_ne_ePointAff (x y : ℂ) (h : y ^ 2 = x ^ 3 - x) :
    ePointO ≠ ePointAff x y h := by
  intro heq
  have h1 := congrArg Subtype.val heq
  simp only [ePointO, ePointAff] at h1
  rw [mk_eq_mk_iff_exists_ne_zero] at h1
  rcases h1 with ⟨c, hc, hcw⟩
  have h2 := congrFun hcw 2
  simp at h2
  exact hc h2

lemma ePointAff_inj {x₁ y₁ x₂ y₂ : ℂ} {h₁ : y₁ ^ 2 = x₁ ^ 3 - x₁}
    {h₂ : y₂ ^ 2 = x₂ ^ 3 - x₂} (heq : ePointAff x₁ y₁ h₁ = ePointAff x₂ y₂ h₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h1 := congrArg Subtype.val heq
  simp only [ePointAff] at h1
  rw [mk_eq_mk_iff_exists_ne_zero] at h1
  rcases h1 with ⟨c, _, hcw⟩
  have hc : c = 1 := by simpa using congrFun hcw 2
  subst hc
  have hx : x₂ = x₁ := by simpa using congrFun hcw 0
  have hy : y₂ = y₁ := by simpa using congrFun hcw 1
  exact ⟨hx.symm, hy.symm⟩

lemma ePoint_cases (P : ECarrier) :
    P = ePointO ∨ ∃ (x y : ℂ) (h : y ^ 2 = x ^ 3 - x), P = ePointAff x y h := by
  have hF : MvPolynomial.eval P.1.rep F_E = 0 := P.2
  rw [eval_F_E] at hF
  by_cases hZ : P.1.rep 2 = 0
  · left
    have hX : P.1.rep 0 = 0 := by
      have : -(P.1.rep 0 ^ 3) = 0 := by simpa [hZ] using hF
      have h0 : P.1.rep 0 ^ 3 = 0 := neg_eq_zero.mp this
      exact (pow_eq_zero_iff (by norm_num)).mp h0
    have hY : P.1.rep 1 ≠ 0 := by
      intro hY0
      apply P.1.rep_nonzero
      ext k; fin_cases k <;> assumption
    apply Subtype.ext
    rw [← Projectivization.mk_rep P.1]
    simp only [ePointO]
    rw [mk_eq_mk_iff_exists_ne_zero]
    refine ⟨P.1.rep 1, hY, ?_⟩
    ext k; fin_cases k <;> simp [hX, hZ]
  · right
    let x := P.1.rep 0 / P.1.rep 2
    let y := P.1.rep 1 / P.1.rep 2
    have hxy : y ^ 2 = x ^ 3 - x := by
      dsimp [x, y]
      field_simp [hZ]
      linear_combination hF
    refine ⟨x, y, hxy, ?_⟩
    apply Subtype.ext
    rw [← Projectivization.mk_rep P.1]
    simp only [ePointAff]
    rw [mk_eq_mk_iff_exists_ne_zero]
    refine ⟨P.1.rep 2, hZ, ?_⟩
    ext k; fin_cases k <;> simp [x, y, mul_div_cancel₀ _ hZ]

/-- Explicit bijection `W0.Point ≃ ECarrier`. -/
noncomputable def w0ToE : W0.Point → ECarrier
  | WeierstrassCurve.Affine.Point.zero => ePointO
  | WeierstrassCurve.Affine.Point.some x y h =>
      ePointAff x y ((W0_equation_iff x y).mp h.1)

lemma w0ToE_bijective : Function.Bijective w0ToE := by
  constructor
  · intro P Q hPQ
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x y h => exact absurd hPQ (ePointO_ne_ePointAff x y ((W0_equation_iff x y).mp h.1))
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        exact absurd hPQ.symm (ePointO_ne_ePointAff x₁ y₁ ((W0_equation_iff x₁ y₁).mp h₁.1))
      | some x₂ y₂ h₂ =>
        have hxy := ePointAff_inj (h₁ := (W0_equation_iff x₁ y₁).mp h₁.1)
          (h₂ := (W0_equation_iff x₂ y₂).mp h₂.1) hPQ
        rcases hxy with ⟨rfl, rfl⟩
        rfl
  · intro P
    rcases ePoint_cases P with rfl | ⟨x, y, h, rfl⟩
    · exact ⟨WeierstrassCurve.Affine.Point.zero, rfl⟩
    · exact ⟨WeierstrassCurve.Affine.Point.some x y (W0_nonsingular_of_eq h), rfl⟩

noncomputable def eEquivW0 : ECarrier ≃ W0.Point :=
  (Equiv.ofBijective w0ToE w0ToE_bijective).symm

lemma eEquivW0_symm_zero : eEquivW0.symm 0 = ePointO := rfl

lemma eEquivW0_symm_some (x y : ℂ) (h : W0.Nonsingular x y) :
    eEquivW0.symm (WeierstrassCurve.Affine.Point.some x y h) =
      ePointAff x y ((W0_equation_iff x y).mp h.1) := rfl

lemma eEquivW0_O : eEquivW0 ePointO = 0 :=
  (Equiv.eq_symm_apply eEquivW0).mp rfl

lemma eEquivW0_aff (x y : ℂ) (h : y ^ 2 = x ^ 3 - x) :
    eEquivW0 (ePointAff x y h) =
      WeierstrassCurve.Affine.Point.some x y (W0_nonsingular_of_eq h) :=
  (Equiv.eq_symm_apply eEquivW0).mp rfl

/-- Transport `AddCommGroup` from Mathlib's `W0.Point` to `ECarrier`. -/
noncomputable instance eAddCommGroup : AddCommGroup ECarrier :=
  eEquivW0.addCommGroup

lemma eZero_eq : (0 : ECarrier) = ePointO := rfl

lemma eNeg_O : -(ePointO : ECarrier) = ePointO := neg_zero

lemma eNeg_aff (x y : ℂ) (h : y ^ 2 = x ^ 3 - x) :
    -(ePointAff x y h) = ePointAff x (-y) (by linear_combination h) := by
  change eEquivW0.symm (-eEquivW0 (ePointAff x y h)) = _
  rw [eEquivW0_aff, WeierstrassCurve.Affine.Point.neg_some, eEquivW0_symm_some]
  apply Subtype.ext
  simp [ePointAff, W0, WeierstrassCurve.Affine.negY]

lemma eAdd_of_x_ne {x₁ y₁ x₂ y₂ : ℂ} {h₁ : y₁ ^ 2 = x₁ ^ 3 - x₁}
    {h₂ : y₂ ^ 2 = x₂ ^ 3 - x₂} (hx : x₁ ≠ x₂) :
    let lam := (y₁ - y₂) / (x₁ - x₂)
    let x₃ := lam ^ 2 - x₁ - x₂
    let y₃ := -(lam * (x₃ - x₁) + y₁)
    ∃ h₃ : y₃ ^ 2 = x₃ ^ 3 - x₃,
      ePointAff x₁ y₁ h₁ + ePointAff x₂ y₂ h₂ = ePointAff x₃ y₃ h₃ := by
  intro lam x₃ y₃
  have hns := WeierstrassCurve.Affine.nonsingular_add (W0_nonsingular_of_eq h₁)
    (W0_nonsingular_of_eq h₂) (fun h => hx h.1)
  have hsum : ePointAff x₁ y₁ h₁ + ePointAff x₂ y₂ h₂ =
      eEquivW0.symm (WeierstrassCurve.Affine.Point.some
        (W0.addX x₁ x₂ (W0.slope x₁ x₂ y₁ y₂))
        (W0.addY x₁ x₂ y₁ (W0.slope x₁ x₂ y₁ y₂)) hns) := by
    change eEquivW0.symm (eEquivW0 (ePointAff x₁ y₁ h₁) + eEquivW0 (ePointAff x₂ y₂ h₂)) = _
    rw [eEquivW0_aff, eEquivW0_aff, WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have hsl : W0.slope x₁ x₂ y₁ y₂ = lam := WeierstrassCurve.Affine.slope_of_X_ne hx
  have hax : W0.addX x₁ x₂ (W0.slope x₁ x₂ y₁ y₂) = x₃ := by
    rw [hsl]; simp [W0, WeierstrassCurve.Affine.addX, x₃]
  have hay : W0.addY x₁ x₂ y₁ (W0.slope x₁ x₂ y₁ y₂) = y₃ := by
    rw [hsl]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, W0, y₃, x₃]
    ring
  have h₃ : y₃ ^ 2 = x₃ ^ 3 - x₃ := by
    have heq := (W0_equation_iff _ _).mp hns.1
    rwa [hax, hay] at heq
  refine ⟨h₃, ?_⟩
  rw [hsum, eEquivW0_symm_some]
  apply Subtype.ext
  simp only [ePointAff, hax, hay]

lemma eAdd_of_y_eq_neg {x₁ y₁ x₂ y₂ : ℂ} {h₁ : y₁ ^ 2 = x₁ ^ 3 - x₁}
    {h₂ : y₂ ^ 2 = x₂ ^ 3 - x₂} (hx : x₁ = x₂) (hy : y₁ = -y₂) :
    ePointAff x₁ y₁ h₁ + ePointAff x₂ y₂ h₂ = ePointO := by
  change eEquivW0.symm (eEquivW0 (ePointAff x₁ y₁ h₁) + eEquivW0 (ePointAff x₂ y₂ h₂)) = _
  rw [eEquivW0_aff, eEquivW0_aff,
    WeierstrassCurve.Affine.Point.add_of_Y_eq hx (by simp [W0, WeierstrassCurve.Affine.negY, hy]),
    eEquivW0_symm_zero]

lemma eAdd_self_of_y_ne_zero {x y : ℂ} {h : y ^ 2 = x ^ 3 - x} (hy : y ≠ 0) :
    let lam := (3 * x ^ 2 - 1) / (2 * y)
    let x₃ := lam ^ 2 - 2 * x
    let y₃ := -(lam * (x₃ - x) + y)
    ∃ h₃ : y₃ ^ 2 = x₃ ^ 3 - x₃,
      ePointAff x y h + ePointAff x y h = ePointAff x₃ y₃ h₃ := by
  intro lam x₃ y₃
  have hyn : y ≠ W0.negY x y := by
    simp only [W0, WeierstrassCurve.Affine.negY, zero_mul, sub_zero]
    intro heq; apply hy; linear_combination (1 / 2 : ℂ) * heq
  have hns := WeierstrassCurve.Affine.nonsingular_add (W0_nonsingular_of_eq h)
    (W0_nonsingular_of_eq h) (fun hh => hyn hh.2)
  have hsum : ePointAff x y h + ePointAff x y h =
      eEquivW0.symm (WeierstrassCurve.Affine.Point.some
        (W0.addX x x (W0.slope x x y y))
        (W0.addY x x y (W0.slope x x y y)) hns) := by
    change eEquivW0.symm (eEquivW0 (ePointAff x y h) + eEquivW0 (ePointAff x y h)) = _
    rw [eEquivW0_aff, WeierstrassCurve.Affine.Point.add_of_Y_ne hyn]
  have hsl : W0.slope x x y y = lam := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyn]
    simp only [W0, WeierstrassCurve.Affine.negY, lam]
    ring
  have hax : W0.addX x x (W0.slope x x y y) = x₃ := by
    rw [hsl]; simp [W0, WeierstrassCurve.Affine.addX, x₃]; ring
  have hay : W0.addY x x y (W0.slope x x y y) = y₃ := by
    rw [hsl]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, W0, y₃, x₃]
    ring
  have h₃ : y₃ ^ 2 = x₃ ^ 3 - x₃ := by
    have heq := (W0_equation_iff _ _).mp hns.1
    rwa [hax, hay] at heq
  refine ⟨h₃, ?_⟩
  rw [hsum, eEquivW0_symm_some]
  apply Subtype.ext
  simp only [ePointAff, hax, hay]

/-! #### Bosma-Lenstra Complete System of Two Degree-(2,2) Addition Laws on `E` -/

noncomputable def sVar (i j : Fin 3) : MvPolynomial (Fin 9) ℂ :=
  MvPolynomial.X (segreEquiv 2 2 (i, j))

lemma eval_sVar (v w : Fin 3 → ℂ) (i j : Fin 3) :
    MvPolynomial.eval (segreVec v w) (sVar i j) = v i * w j := by
  simp [sVar, segreVec]

noncomputable def sQuad (i₁ j₁ i₂ j₂ : Fin 3) : MvPolynomial (Fin 9) ℂ :=
  sVar i₁ j₁ * sVar i₂ j₂

lemma sQuad_isHomogeneous (i₁ j₁ i₂ j₂ : Fin 3) : (sQuad i₁ j₁ i₂ j₂).IsHomogeneous 2 := by
  simpa [sQuad, sVar] using
    (isHomogeneous_X ℂ (segreEquiv 2 2 (i₁, j₁))).mul
      (isHomogeneous_X ℂ (segreEquiv 2 2 (i₂, j₂)))

/-- Bosma-Lenstra Law 2 (never vanishes when `P = Q` on `E`). -/
noncomputable def blLaw2 : Fin 3 → MvPolynomial (Fin 9) ℂ
  | 0 => -(sQuad 0 1 0 2) - 2 • sQuad 0 0 1 2 - sQuad 0 1 1 1 - 2 • sQuad 0 0 2 1
         - sQuad 1 0 1 1 - sQuad 1 0 2 0 - sQuad 1 2 2 2 - sQuad 2 1 2 2
  | 1 => 3 • sQuad 0 0 0 0 + sQuad 0 2 0 2 + 4 • sQuad 0 0 2 2 - sQuad 1 1 1 1
         + sQuad 2 0 2 0 - sQuad 2 2 2 2
  | 2 => -(3 • sQuad 0 0 0 1) - 3 • sQuad 0 0 1 0 + sQuad 0 2 1 2 + 2 • sQuad 0 1 2 2
         - sQuad 1 1 1 2 + 2 • sQuad 1 0 2 2 - sQuad 1 1 2 1 + sQuad 2 0 2 1

/-- Bosma-Lenstra Law 3 (never vanishes when `P ≠ Q` on `E`). -/
noncomputable def blLaw3 : Fin 3 → MvPolynomial (Fin 9) ℂ
  | 0 => sQuad 0 2 0 2 + 2 • sQuad 0 1 1 2 + sQuad 0 1 2 1 - sQuad 1 0 1 2
         - 2 • sQuad 1 0 2 1 - sQuad 2 0 2 0
  | 1 => -(3 • sQuad 0 0 0 1) + 3 • sQuad 0 0 1 0 - sQuad 0 2 1 2 + 2 • sQuad 0 1 2 2
         - sQuad 1 1 1 2 - 2 • sQuad 1 0 2 2 + sQuad 1 1 2 1 + sQuad 2 0 2 1
  | 2 => 3 • sQuad 0 0 0 2 - 3 • sQuad 0 0 2 0 - sQuad 0 2 2 2 - sQuad 1 2 1 2
         + sQuad 2 0 2 2 + sQuad 2 1 2 1

lemma nsmul_sQuad_isHomogeneous (n : ℕ) (a b c d : Fin 3) :
    (n • sQuad a b c d).IsHomogeneous 2 := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← MvPolynomial.C_mul']
  simpa using (MvPolynomial.isHomogeneous_C (Fin 9) (n : ℂ)).mul (sQuad_isHomogeneous a b c d)

lemma blLaw2_isHomogeneous (k : Fin 3) : (blLaw2 k).IsHomogeneous 2 := by
  have hq := sQuad_isHomogeneous
  have hnq := nsmul_sQuad_isHomogeneous
  fin_cases k
  · simp only [blLaw2]
    exact (((((((hq 0 1 0 2).neg.sub (hnq 2 0 0 1 2)).sub (hq 0 1 1 1)).sub
      (hnq 2 0 0 2 1)).sub (hq 1 0 1 1)).sub (hq 1 0 2 0)).sub (hq 1 2 2 2)).sub (hq 2 1 2 2)
  · simp only [blLaw2]
    exact (((((hnq 3 0 0 0 0).add (hq 0 2 0 2)).add (hnq 4 0 0 2 2)).sub
      (hq 1 1 1 1)).add (hq 2 0 2 0)).sub (hq 2 2 2 2)
  · simp only [blLaw2]
    exact (((((((hnq 3 0 0 0 1).neg.sub (hnq 3 0 0 1 0)).add (hq 0 2 1 2)).add
      (hnq 2 0 1 2 2)).sub (hq 1 1 1 2)).add (hnq 2 1 0 2 2)).sub (hq 1 1 2 1)).add (hq 2 0 2 1)

lemma blLaw3_isHomogeneous (k : Fin 3) : (blLaw3 k).IsHomogeneous 2 := by
  have hq := sQuad_isHomogeneous
  have hnq := nsmul_sQuad_isHomogeneous
  fin_cases k
  · simp only [blLaw3]
    exact (((((hq 0 2 0 2).add (hnq 2 0 1 1 2)).add (hq 0 1 2 1)).sub
      (hq 1 0 1 2)).sub (hnq 2 1 0 2 1)).sub (hq 2 0 2 0)
  · simp only [blLaw3]
    exact (((((((hnq 3 0 0 0 1).neg.add (hnq 3 0 0 1 0)).sub (hq 0 2 1 2)).add
      (hnq 2 0 1 2 2)).sub (hq 1 1 1 2)).sub (hnq 2 1 0 2 2)).add (hq 1 1 2 1)).add (hq 2 0 2 1)
  · simp only [blLaw3]
    exact (((((hnq 3 0 0 0 2).sub (hnq 3 0 0 2 0)).sub (hq 0 2 2 2)).sub
      (hq 1 2 1 2)).add (hq 2 0 2 2)).add (hq 2 1 2 1)

lemma eval_blLaw2_vec (v w : Fin 3 → ℂ) :
    (fun k => MvPolynomial.eval (segreVec v w) (blLaw2 k)) =
    ![-(v 0 ^ 2 * w 1 * w 2) - 2 * (v 0 * v 1 * w 0 * w 2) - v 0 * v 1 * w 1 ^ 2
        - 2 * (v 0 * v 2 * w 0 * w 1) - v 1 ^ 2 * w 0 * w 1 - v 1 * v 2 * w 0 ^ 2
        - v 1 * v 2 * w 2 ^ 2 - v 2 ^ 2 * w 1 * w 2,
      3 * (v 0 ^ 2 * w 0 ^ 2) + v 0 ^ 2 * w 2 ^ 2 + 4 * (v 0 * v 2 * w 0 * w 2)
        - v 1 ^ 2 * w 1 ^ 2 + v 2 ^ 2 * w 0 ^ 2 - v 2 ^ 2 * w 2 ^ 2,
      -(3 * (v 0 ^ 2 * w 0 * w 1)) - 3 * (v 0 * v 1 * w 0 ^ 2) + v 0 * v 1 * w 2 ^ 2
        + 2 * (v 0 * v 2 * w 1 * w 2) - v 1 ^ 2 * w 1 * w 2 + 2 * (v 1 * v 2 * w 0 * w 2)
        - v 1 * v 2 * w 1 ^ 2 + v 2 ^ 2 * w 0 * w 1] := by
  ext k
  fin_cases k <;> simp [blLaw2, sQuad, eval_sVar] <;> ring

lemma eval_blLaw3_vec (v w : Fin 3 → ℂ) :
    (fun k => MvPolynomial.eval (segreVec v w) (blLaw3 k)) =
    ![v 0 ^ 2 * w 2 ^ 2 + 2 * (v 0 * v 1 * w 1 * w 2) + v 0 * v 2 * w 1 ^ 2
        - v 1 ^ 2 * w 0 * w 2 - 2 * (v 1 * v 2 * w 0 * w 1) - v 2 ^ 2 * w 0 ^ 2,
      -(3 * (v 0 ^ 2 * w 0 * w 1)) + 3 * (v 0 * v 1 * w 0 ^ 2) - v 0 * v 1 * w 2 ^ 2
        + 2 * (v 0 * v 2 * w 1 * w 2) - v 1 ^ 2 * w 1 * w 2 - 2 * (v 1 * v 2 * w 0 * w 2)
        + v 1 * v 2 * w 1 ^ 2 + v 2 ^ 2 * w 0 * w 1,
      3 * (v 0 ^ 2 * w 0 * w 2) - 3 * (v 0 * v 2 * w 0 ^ 2) - v 0 * v 2 * w 2 ^ 2
        - v 1 ^ 2 * w 2 ^ 2 + v 2 ^ 2 * w 0 * w 2 + v 2 ^ 2 * w 1 ^ 2] := by
  ext k
  fin_cases k <;> simp [blLaw3, sQuad, eval_sVar] <;> ring

lemma segreVec_smul_left {M N : ℕ} (c : ℂ) (v : Fin (M + 1) → ℂ) (w : Fin (N + 1) → ℂ) :
    segreVec (c • v) w = c • segreVec v w := by
  ext k; simp [segreVec, mul_assoc]

lemma segreVec_smul_right {M N : ℕ} (c : ℂ) (v : Fin (M + 1) → ℂ) (w : Fin (N + 1) → ℂ) :
    segreVec v (c • w) = c • segreVec v w := by
  ext k; simp [segreVec]; ring

lemma eval_homog_segreMap_eq_smul {M N d : ℕ}
    (H : Fin 3 → MvPolynomial (Fin ((M * N + M + N) + 1)) ℂ)
    (hH : ∀ k, (H k).IsHomogeneous d)
    {v : Fin (M + 1) → ℂ} {w : Fin (N + 1) → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      (fun k => MvPolynomial.eval
        (segreMap (Projectivization.mk ℂ v hv) (Projectivization.mk ℂ w hw)).rep (H k)) =
      c • (fun k => MvPolynomial.eval (segreVec v w) (H k)) := by
  rcases rep_eq_smul_of_mk hv with ⟨c₁, hc₁, hrep₁⟩
  rcases rep_eq_smul_of_mk hw with ⟨c₂, hc₂, hrep₂⟩
  have hsne : segreVec (Projectivization.mk ℂ v hv).rep (Projectivization.mk ℂ w hw).rep ≠ 0 := by
    rcases Function.ne_iff.mp (Projectivization.mk ℂ v hv).rep_nonzero with ⟨i, hi⟩
    rcases Function.ne_iff.mp (Projectivization.mk ℂ w hw).rep_nonzero with ⟨j, hj⟩
    intro h0
    have hij : (Projectivization.mk ℂ v hv).rep i * (Projectivization.mk ℂ w hw).rep j = 0 := by
      simpa [segreVec] using congrFun h0 (segreEquiv M N (i, j))
    exact mul_ne_zero hi hj hij
  unfold segreMap
  rcases rep_eq_smul_of_mk hsne with ⟨c₃, hc₃, hrep₃⟩
  refine ⟨(c₃ * c₁ * c₂) ^ d, pow_ne_zero d (mul_ne_zero (mul_ne_zero hc₃ hc₁) hc₂), ?_⟩
  ext k
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hrep₃, hrep₁, hrep₂, segreVec_smul_left, segreVec_smul_right,
    smul_smul, smul_smul, homog_eval_smul (hH k)]

lemma blLaw_correct_of_prop (H : Fin 3 → MvPolynomial (Fin 9) ℂ)
    (hH : ∀ k, (H k).IsHomogeneous 2) (P Q : ECarrier)
    (hne : (fun k => MvPolynomial.eval (segreMap P.1 Q.1).rep (H k)) ≠ 0)
    (hprop : ∀ (v w : Fin 3 → ℂ) (hv : v ≠ 0) (hw : w ≠ 0),
      P.1 = Projectivization.mk ℂ v hv → Q.1 = Projectivization.mk ℂ w hw →
      ∃ (r : Fin 3 → ℂ) (hr : r ≠ 0) (d : ℂ),
        (P + Q).1 = Projectivization.mk ℂ r hr ∧
        (fun k => MvPolynomial.eval (segreVec v w) (H k)) = d • r) :
    (P + Q).1 = Projectivization.mk ℂ
      (fun k => MvPolynomial.eval (segreMap P.1 Q.1).rep (H k)) hne := by
  have hP := (Projectivization.mk_rep P.1).symm
  have hQ := (Projectivization.mk_rep Q.1).symm
  rcases hprop P.1.rep Q.1.rep P.1.rep_nonzero Q.1.rep_nonzero hP hQ with ⟨r, hr, d, hPQ, hd⟩
  have hseg : segreMap P.1 Q.1 =
      segreMap (Projectivization.mk ℂ P.1.rep P.1.rep_nonzero)
               (Projectivization.mk ℂ Q.1.rep Q.1.rep_nonzero) := by
    rw [Projectivization.mk_rep, Projectivization.mk_rep]
  rcases eval_homog_segreMap_eq_smul H hH P.1.rep_nonzero Q.1.rep_nonzero with ⟨a, ha, haeq⟩
  rw [← hseg] at haeq
  have htot : (fun k => MvPolynomial.eval (segreMap P.1 Q.1).rep (H k)) = (a * d) • r := by
    rw [haeq, hd, smul_smul]
  have had : a * d ≠ 0 := by intro hz; apply hne; rw [htot, hz, zero_smul]
  rw [hPQ, mk_eq_mk_iff_exists_ne_zero]
  exact ⟨(a * d)⁻¹, inv_ne_zero had, by rw [htot, smul_smul, inv_mul_cancel₀ had, one_smul]⟩

lemma blLaw2_prop_canonical (P Q : ECarrier) (v w : Fin 3 → ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hPv : P.1 = Projectivization.mk ℂ v hv) (hQw : Q.1 = Projectivization.mk ℂ w hw) :
    ∃ (r : Fin 3 → ℂ) (hr : r ≠ 0) (d : ℂ),
      (P + Q).1 = Projectivization.mk ℂ r hr ∧
      (fun k => MvPolynomial.eval (segreVec v w) (blLaw2 k)) = d • r := by
  rcases ePoint_cases P with rfl | ⟨x₁, y₁, h₁, rfl⟩
  · rcases (mk_eq_mk_iff_exists_ne_zero vecO_ne_zero hv).mp hPv with ⟨s₁, hs₁, hvs⟩
    have hv1 : v = s₁⁻¹ • ![0, 1, 0] := by
      rw [← hvs, smul_smul, inv_mul_cancel₀ hs₁, one_smul]
    rw [hv1]
    rcases ePoint_cases Q with rfl | ⟨x₂, y₂, h₂, rfl⟩
    · rcases (mk_eq_mk_iff_exists_ne_zero vecO_ne_zero hw).mp hQw with ⟨s₂, hs₂, hws⟩
      have hw1 : w = s₂⁻¹ • ![0, 1, 0] := by
        rw [← hws, smul_smul, inv_mul_cancel₀ hs₂, one_smul]
      rw [hw1]
      refine ⟨![0, 1, 0], vecO_ne_zero, -(s₁⁻¹ ^ 2 * s₂⁻¹ ^ 2),
        by rw [← eZero_eq, add_zero]; rfl, ?_⟩
      rw [eval_blLaw2_vec]; ext k; fin_cases k <;> simp
    · rcases (mk_eq_mk_iff_exists_ne_zero (vecAff_ne_zero x₂ y₂) hw).mp hQw with ⟨s₂, hs₂, hws⟩
      have hw1 : w = s₂⁻¹ • ![x₂, y₂, 1] := by
        rw [← hws, smul_smul, inv_mul_cancel₀ hs₂, one_smul]
      rw [hw1]
      refine ⟨![x₂, y₂, 1], vecAff_ne_zero x₂ y₂, -(s₁⁻¹ ^ 2 * s₂⁻¹ ^ 2 * y₂),
        by rw [← eZero_eq, zero_add]; rfl, ?_⟩
      rw [eval_blLaw2_vec]; ext k; fin_cases k <;> simp <;> ring
  · rcases (mk_eq_mk_iff_exists_ne_zero (vecAff_ne_zero x₁ y₁) hv).mp hPv with ⟨s₁, hs₁, hvs⟩
    have hv1 : v = s₁⁻¹ • ![x₁, y₁, 1] := by
      rw [← hvs, smul_smul, inv_mul_cancel₀ hs₁, one_smul]
    rw [hv1]
    rcases ePoint_cases Q with rfl | ⟨x₂, y₂, h₂, rfl⟩
    · rcases (mk_eq_mk_iff_exists_ne_zero vecO_ne_zero hw).mp hQw with ⟨s₂, hs₂, hws⟩
      have hw1 : w = s₂⁻¹ • ![0, 1, 0] := by
        rw [← hws, smul_smul, inv_mul_cancel₀ hs₂, one_smul]
      rw [hw1]
      refine ⟨![x₁, y₁, 1], vecAff_ne_zero x₁ y₁, -(s₁⁻¹ ^ 2 * s₂⁻¹ ^ 2 * y₁),
        by rw [← eZero_eq, add_zero]; rfl, ?_⟩
      rw [eval_blLaw2_vec]; ext k; fin_cases k <;> simp <;> ring
    · rcases (mk_eq_mk_iff_exists_ne_zero (vecAff_ne_zero x₂ y₂) hw).mp hQw with ⟨s₂, hs₂, hws⟩
      have hw1 : w = s₂⁻¹ • ![x₂, y₂, 1] := by
        rw [← hws, smul_smul, inv_mul_cancel₀ hs₂, one_smul]
      rw [hw1]
      set a₁ := s₁⁻¹; set a₂ := s₂⁻¹
      by_cases hx : x₁ = x₂
      · subst hx
        have hy2 : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination h₁ - h₂
        rcases mul_eq_zero.mp hy2 with hy_eq | hy_neg
        · have hy12 : y₁ = y₂ := sub_eq_zero.mp hy_eq
          subst hy12
          by_cases hy0 : y₁ = 0
          · subst hy0
            refine ⟨![0, 1, 0], vecO_ne_zero, a₁ ^ 2 * a₂ ^ 2 * (3 * x₁ ^ 4 + 6 * x₁ ^ 2 - 1),
              by rw [eAdd_of_y_eq_neg rfl (by ring)]; rfl, ?_⟩
            rw [eval_blLaw2_vec]; ext k; fin_cases k <;> (simp; try ring)
          · rcases eAdd_self_of_y_ne_zero (h := h₁) hy0 with ⟨h₃, hsum⟩
            let lam := (3 * x₁ ^ 2 - 1) / (2 * y₁)
            let x₃ := lam ^ 2 - 2 * x₁
            let y₃ := -(lam * (x₃ - x₁) + y₁)
            refine ⟨![x₃, y₃, 1], vecAff_ne_zero x₃ y₃, -(8 * a₁ ^ 2 * a₂ ^ 2 * y₁ ^ 3),
              by rw [hsum]; rfl, ?_⟩
            have h2y : 2 * y₁ ≠ 0 := mul_ne_zero (by norm_num) hy0
            rw [eval_blLaw2_vec]; ext k
            fin_cases k <;> simp [x₃, y₃, lam]
            · field_simp [h2y]
              linear_combination a₁ ^ 2 * a₂ ^ 2 * (-72 * x₁) * h₁
            · field_simp [h2y]
              linear_combination a₁ ^ 2 * a₂ ^ 2 * 8 * (-9 * y₁ ^ 2 + 27 * x₁ ^ 3 - 3 * x₁) * h₁
            · linear_combination a₁ ^ 2 * a₂ ^ 2 * (6 * y₁) * h₁
        · have hy12 : y₁ = -y₂ := eq_neg_of_add_eq_zero_left hy_neg
          subst hy12
          refine ⟨![0, 1, 0], vecO_ne_zero,
            a₁ ^ 2 * a₂ ^ 2 * (3 * x₁ ^ 4 + 6 * x₁ ^ 2 - y₂ ^ 4 - 1),
            by rw [eAdd_of_y_eq_neg rfl rfl]; rfl, ?_⟩
          rw [eval_blLaw2_vec]; ext k; fin_cases k <;> simp <;> ring
      · rcases eAdd_of_x_ne (h₁ := h₁) (h₂ := h₂) hx with ⟨h₃, hsum⟩
        let lam := (y₁ - y₂) / (x₁ - x₂)
        let x₃ := lam ^ 2 - x₁ - x₂
        let y₃ := -(lam * (x₃ - x₁) + y₁)
        let zc := -(3 * x₁ ^ 2 * x₂ * y₂) - 3 * x₁ * y₁ * x₂ ^ 2 + x₁ * y₁ + 2 * x₁ * y₂
          - y₁ ^ 2 * y₂ + 2 * y₁ * x₂ - y₁ * y₂ ^ 2 + x₂ * y₂
        refine ⟨![x₃, y₃, 1], vecAff_ne_zero x₃ y₃, a₁ ^ 2 * a₂ ^ 2 * zc,
          by rw [hsum]; rfl, ?_⟩
        have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        rw [eval_blLaw2_vec]; ext k
        fin_cases k <;> simp [x₃, y₃, lam, zc]
        · field_simp [hdx]
          linear_combination a₁ ^ 2 * a₂ ^ 2 * (
            (-y₂ ^ 3 + 3 * x₂ * y₂ - 2 * x₂ ^ 3 * y₂ - y₁ * y₂ ^ 2 - 2 * y₁ * x₂ + y₁ ^ 2 * y₂
              - x₁ * y₂ - 3 * x₁ * x₂ ^ 2 * y₂ - x₁ * y₁ + 3 * x₁ * y₁ * x₂ ^ 2
              + 3 * x₁ ^ 2 * x₂ * y₂) * h₁ +
            (-x₂ * y₂ + y₁ * y₂ ^ 2 - y₁ * x₂ - x₁ * y₂ + 4 * x₁ * y₁
              + 3 * x₁ * y₁ * x₂ ^ 2 + 3 * x₁ ^ 2 * x₂ * y₂ - 3 * x₁ ^ 2 * y₁ * x₂
              - x₁ ^ 3 * y₂ - 3 * x₁ ^ 3 * y₁) * h₂)
        · field_simp [hdx]
          linear_combination a₁ ^ 2 * a₂ ^ 2 * (
            (-2 * y₂ ^ 4 + 3 * x₂ * y₂ ^ 2 + 2 * x₂ ^ 3 * y₂ ^ 2 - 4 * x₂ ^ 4
              - 5 * y₁ * x₂ * y₂ + 2 * y₁ * x₂ ^ 3 * y₂ + 2 * y₁ ^ 2 * y₂ ^ 2 + 2 * y₁ ^ 2 * x₂
              - y₁ ^ 3 * y₂ - 5 * x₁ * y₂ ^ 2 - 2 * x₁ * x₂ - 15 * x₁ * x₂ ^ 2 * y₂ ^ 2
              + 4 * x₁ * x₂ ^ 3 + 6 * x₁ * x₂ ^ 5 + 6 * x₁ * y₁ * x₂ ^ 2 * y₂ + x₁ * y₁ ^ 2
              - 3 * x₁ * y₁ ^ 2 * x₂ ^ 2 - x₁ ^ 2 + 15 * x₁ ^ 2 * x₂ * y₂ ^ 2
              + 6 * x₁ ^ 2 * x₂ ^ 2 - 9 * x₁ ^ 2 * x₂ ^ 4 - 3 * x₁ ^ 2 * y₁ * x₂ * y₂) * h₁ +
            (-x₂ * y₂ ^ 2 + x₂ ^ 2 + y₁ * y₂ ^ 3 - 3 * x₁ * x₂ + 5 * x₁ * y₁ * y₂
              + 3 * x₁ * y₁ * x₂ ^ 2 * y₂ + 5 * x₁ ^ 2 + 3 * x₁ ^ 2 * x₂ * y₂ ^ 2
              + 9 * x₁ ^ 2 * x₂ ^ 2 - 6 * x₁ ^ 2 * y₁ * x₂ * y₂ - 2 * x₁ ^ 3 * y₂ ^ 2
              - 14 * x₁ ^ 3 * x₂ - 2 * x₁ ^ 3 * y₁ * y₂ - x₁ ^ 4 - 6 * x₁ ^ 4 * x₂ ^ 2
              + 9 * x₁ ^ 5 * x₂) * h₂)
        · ring

lemma blLaw3_prop_canonical (P Q : ECarrier) (v w : Fin 3 → ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hPv : P.1 = Projectivization.mk ℂ v hv) (hQw : Q.1 = Projectivization.mk ℂ w hw) :
    ∃ (r : Fin 3 → ℂ) (hr : r ≠ 0) (d : ℂ),
      (P + Q).1 = Projectivization.mk ℂ r hr ∧
      (fun k => MvPolynomial.eval (segreVec v w) (blLaw3 k)) = d • r := by
  rcases ePoint_cases P with rfl | ⟨x₁, y₁, h₁, rfl⟩
  · rcases (mk_eq_mk_iff_exists_ne_zero vecO_ne_zero hv).mp hPv with ⟨s₁, hs₁, hvs⟩
    have hv1 : v = s₁⁻¹ • ![0, 1, 0] := by
      rw [← hvs, smul_smul, inv_mul_cancel₀ hs₁, one_smul]
    rw [hv1]
    rcases ePoint_cases Q with rfl | ⟨x₂, y₂, h₂, rfl⟩
    · rcases (mk_eq_mk_iff_exists_ne_zero vecO_ne_zero hw).mp hQw with ⟨s₂, hs₂, hws⟩
      have hw1 : w = s₂⁻¹ • ![0, 1, 0] := by
        rw [← hws, smul_smul, inv_mul_cancel₀ hs₂, one_smul]
      rw [hw1]
      refine ⟨![0, 1, 0], vecO_ne_zero, 0, by rw [← eZero_eq, add_zero]; rfl, ?_⟩
      rw [eval_blLaw3_vec]; ext k; fin_cases k <;> simp
    · rcases (mk_eq_mk_iff_exists_ne_zero (vecAff_ne_zero x₂ y₂) hw).mp hQw with ⟨s₂, hs₂, hws⟩
      have hw1 : w = s₂⁻¹ • ![x₂, y₂, 1] := by
        rw [← hws, smul_smul, inv_mul_cancel₀ hs₂, one_smul]
      rw [hw1]
      refine ⟨![x₂, y₂, 1], vecAff_ne_zero x₂ y₂, -(s₁⁻¹ ^ 2 * s₂⁻¹ ^ 2),
        by rw [← eZero_eq, zero_add]; rfl, ?_⟩
      rw [eval_blLaw3_vec]; ext k; fin_cases k <;> simp <;> ring
  · rcases (mk_eq_mk_iff_exists_ne_zero (vecAff_ne_zero x₁ y₁) hv).mp hPv with ⟨s₁, hs₁, hvs⟩
    have hv1 : v = s₁⁻¹ • ![x₁, y₁, 1] := by
      rw [← hvs, smul_smul, inv_mul_cancel₀ hs₁, one_smul]
    rw [hv1]
    rcases ePoint_cases Q with rfl | ⟨x₂, y₂, h₂, rfl⟩
    · rcases (mk_eq_mk_iff_exists_ne_zero vecO_ne_zero hw).mp hQw with ⟨s₂, hs₂, hws⟩
      have hw1 : w = s₂⁻¹ • ![0, 1, 0] := by
        rw [← hws, smul_smul, inv_mul_cancel₀ hs₂, one_smul]
      rw [hw1]
      refine ⟨![x₁, y₁, 1], vecAff_ne_zero x₁ y₁, s₁⁻¹ ^ 2 * s₂⁻¹ ^ 2,
        by rw [← eZero_eq, add_zero]; rfl, ?_⟩
      rw [eval_blLaw3_vec]; ext k; fin_cases k <;> simp <;> ring
    · rcases (mk_eq_mk_iff_exists_ne_zero (vecAff_ne_zero x₂ y₂) hw).mp hQw with ⟨s₂, hs₂, hws⟩
      have hw1 : w = s₂⁻¹ • ![x₂, y₂, 1] := by
        rw [← hws, smul_smul, inv_mul_cancel₀ hs₂, one_smul]
      rw [hw1]
      set a₁ := s₁⁻¹; set a₂ := s₂⁻¹
      by_cases hx : x₁ = x₂
      · subst hx
        have hy2 : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination h₁ - h₂
        rcases mul_eq_zero.mp hy2 with hy_eq | hy_neg
        · have hy12 : y₁ = y₂ := sub_eq_zero.mp hy_eq
          subst hy12
          refine ⟨(ePointAff x₁ y₁ h₁ + ePointAff x₁ y₁ h₁).1.rep,
            (ePointAff x₁ y₁ h₁ + ePointAff x₁ y₁ h₁).1.rep_nonzero, 0,
            (Projectivization.mk_rep _).symm, ?_⟩
          rw [eval_blLaw3_vec]; ext k; fin_cases k <;> simp <;> ring
        · have hy12 : y₁ = -y₂ := eq_neg_of_add_eq_zero_left hy_neg
          subst hy12
          refine ⟨![0, 1, 0], vecO_ne_zero, -(8 * a₁ ^ 2 * a₂ ^ 2 * y₂ ^ 3),
            by rw [eAdd_of_y_eq_neg rfl rfl]; rfl, ?_⟩
          rw [eval_blLaw3_vec]; ext k; fin_cases k <;> simp
          · ring
          · linear_combination 6 * a₁ ^ 2 * a₂ ^ 2 * y₂ * h₂
          · ring
      · rcases eAdd_of_x_ne (h₁ := h₁) (h₂ := h₂) hx with ⟨h₃, hsum⟩
        let lam := (y₁ - y₂) / (x₁ - x₂)
        let x₃ := lam ^ 2 - x₁ - x₂
        let y₃ := -(lam * (x₃ - x₁) + y₁)
        refine ⟨![x₃, y₃, 1], vecAff_ne_zero x₃ y₃, -(a₁ ^ 2 * a₂ ^ 2 * (x₁ - x₂) ^ 3),
          by rw [hsum]; rfl, ?_⟩
        have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        rw [eval_blLaw3_vec]; ext k
        fin_cases k <;> simp [x₃, y₃, lam]
        · field_simp [hdx]
          linear_combination a₁ ^ 2 * a₂ ^ 2 * ((-2 * x₂ + x₁) * h₁ + (-x₂ + 2 * x₁) * h₂)
        · field_simp [hdx]
          linear_combination a₁ ^ 2 * a₂ ^ 2 * ((2 * y₂ - y₁) * h₁ + (y₂ - 2 * y₁) * h₂)
        · linear_combination a₁ ^ 2 * a₂ ^ 2 * (-h₁ + h₂)

lemma blLaw2_ne_zero_of_eq (P : ECarrier) :
    (fun k => MvPolynomial.eval (segreMap P.1 P.1).rep (blLaw2 k)) ≠ 0 := by
  rcases ePoint_cases P with rfl | ⟨x, y, h, rfl⟩
  · rcases eval_homog_segreMap_eq_smul blLaw2 blLaw2_isHomogeneous
      vecO_ne_zero vecO_ne_zero with ⟨a, ha, haeq⟩
    intro hz
    have h1 := congrFun (haeq.symm.trans hz) 1
    rw [eval_blLaw2_vec] at h1
    simp at h1
    exact ha h1
  · rcases eval_homog_segreMap_eq_smul blLaw2 blLaw2_isHomogeneous
      (vecAff_ne_zero x y) (vecAff_ne_zero x y) with ⟨a, ha, haeq⟩
    intro hz
    have h0 := haeq.symm.trans hz
    rw [eval_blLaw2_vec] at h0
    by_cases hy : y = 0
    · subst hy
      have h1 := congrFun h0 1
      simp at h1
      have hfac : x * (x - 1) * (x + 1) = 0 := by linear_combination -h
      have hx : x = 0 ∨ x = 1 ∨ x = -1 := by
        rcases mul_eq_zero.mp hfac with ha' | hb'
        · rcases mul_eq_zero.mp ha' with h0' | h1'
          · exact Or.inl h0'
          · exact Or.inr (Or.inl (sub_eq_zero.mp h1'))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hb'))
      rcases hx with rfl | rfl | rfl
      · norm_num at h1; exact ha h1
      · norm_num at h1; exact ha h1
      · norm_num at h1; exact ha h1
    · have h2 := congrFun h0 2
      simp at h2
      have hval : -(3 * (x ^ 2 * x * y)) - 3 * (x * y * x ^ 2) + x * y
          + 2 * (x * y) - y ^ 2 * y + 2 * (y * x)
          - y * y ^ 2 + x * y = -(8 * y ^ 3) := by
        linear_combination 6 * y * h
      have h2' : a * (-(8 * y ^ 3)) = 0 := by
        rcases h2 with h2a | h2b
        · exact absurd h2a ha
        · rw [← hval, h2b, mul_zero]
      have hy3 : -(8 * y ^ 3) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 3 hy))
      exact (mul_ne_zero ha hy3) h2'

lemma blLaw3_ne_zero_of_ne (P Q : ECarrier) (hPQ : P ≠ Q) :
    (fun k => MvPolynomial.eval (segreMap P.1 Q.1).rep (blLaw3 k)) ≠ 0 := by
  rcases ePoint_cases P with rfl | ⟨x₁, y₁, h₁, rfl⟩
  · rcases ePoint_cases Q with rfl | ⟨x₂, y₂, h₂, rfl⟩
    · exact absurd rfl hPQ
    · rcases eval_homog_segreMap_eq_smul blLaw3 blLaw3_isHomogeneous
        vecO_ne_zero (vecAff_ne_zero x₂ y₂) with ⟨a, ha, haeq⟩
      intro hz
      have h2 := congrFun (haeq.symm.trans hz) 2
      rw [eval_blLaw3_vec] at h2
      simp at h2
      exact ha h2
  · rcases ePoint_cases Q with rfl | ⟨x₂, y₂, h₂, rfl⟩
    · rcases eval_homog_segreMap_eq_smul blLaw3 blLaw3_isHomogeneous
        (vecAff_ne_zero x₁ y₁) vecO_ne_zero with ⟨a, ha, haeq⟩
      intro hz
      have h2 := congrFun (haeq.symm.trans hz) 2
      rw [eval_blLaw3_vec] at h2
      simp at h2
      exact ha h2
    · rcases eval_homog_segreMap_eq_smul blLaw3 blLaw3_isHomogeneous
        (vecAff_ne_zero x₁ y₁) (vecAff_ne_zero x₂ y₂) with ⟨a, ha, haeq⟩
      intro hz
      have h0 := haeq.symm.trans hz
      rw [eval_blLaw3_vec] at h0
      by_cases hx : x₁ = x₂
      · subst hx
        have hy2 : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination h₁ - h₂
        have hy_ne : y₁ ≠ y₂ := fun heq => hPQ (by subst heq; rfl)
        have hy_neg : y₁ = -y₂ := eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.mp hy2).resolve_left (sub_ne_zero.mpr hy_ne))
        have hy2_ne : y₂ ≠ 0 := fun h0' => hy_ne (by rw [hy_neg, h0', neg_zero])
        subst hy_neg
        have h1' := congrFun h0 1
        simp at h1'
        have hval : -(3 * (x₁ ^ 2 * x₁ * y₂)) + 3 * (x₁ * (-y₂) * x₁ ^ 2) - x₁ * (-y₂)
            + 2 * (x₁ * y₂) - (-y₂) ^ 2 * y₂ - 2 * ((-y₂) * x₁)
            + (-y₂) * y₂ ^ 2 + x₁ * y₂ = -(8 * y₂ ^ 3) := by
          linear_combination 6 * y₂ * h₂
        have hy3 : -(8 * y₂ ^ 3) ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 3 hy2_ne))
        rcases h1' with h1a | h1b
        · exact ha h1a
        · exact hy3 (by linear_combination h1b - hval)
      · have h2' := congrFun h0 2
        simp at h2'
        have hval : 3 * (x₁ ^ 2 * x₂) - 3 * (x₁ * x₂ ^ 2) - x₁ - y₁ ^ 2 + x₂ + y₂ ^ 2 =
            -(x₁ - x₂) ^ 3 := by
          linear_combination -h₁ + h₂
        have hdx3 : -(x₁ - x₂) ^ 3 ≠ 0 :=
          neg_ne_zero.mpr (pow_ne_zero 3 (sub_ne_zero.mpr hx))
        rcases h2' with h2a | h2b
        · exact ha h2a
        · exact hdx3 (by linear_combination h2b - hval)

lemma segreMap_inj {M N : ℕ} {p₁ p₂ : ProjSpace M} {q₁ q₂ : ProjSpace N}
    (h : segreMap p₁ q₁ = segreMap p₂ q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  unfold segreMap at h
  rw [mk_eq_mk_iff_exists_ne_zero] at h
  rcases h with ⟨c, hc, hcw⟩
  rcases Function.ne_iff.mp p₁.rep_nonzero with ⟨i₀, hi₀⟩
  rcases Function.ne_iff.mp q₁.rep_nonzero with ⟨j₀, hj₀⟩
  have hij : c * (p₂.rep i₀ * q₂.rep j₀) = p₁.rep i₀ * q₁.rep j₀ := by
    simpa [segreVec] using congrFun hcw (segreEquiv M N (i₀, j₀))
  have hp2 : p₂.rep i₀ ≠ 0 := by
    intro hz; rw [hz, zero_mul, mul_zero] at hij; exact mul_ne_zero hi₀ hj₀ hij.symm
  have hq2 : q₂.rep j₀ ≠ 0 := by
    intro hz; rw [hz, mul_zero, mul_zero] at hij; exact mul_ne_zero hi₀ hj₀ hij.symm
  constructor
  · rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep p₂, mk_eq_mk_iff_exists_ne_zero]
    refine ⟨c * q₂.rep j₀ / q₁.rep j₀, div_ne_zero (mul_ne_zero hc hq2) hj₀, ?_⟩
    ext i
    have hi : c * (p₂.rep i * q₂.rep j₀) = p₁.rep i * q₁.rep j₀ := by
      simpa [segreVec] using congrFun hcw (segreEquiv M N (i, j₀))
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hj₀]
    linear_combination hi
  · rw [← Projectivization.mk_rep q₁, ← Projectivization.mk_rep q₂, mk_eq_mk_iff_exists_ne_zero]
    refine ⟨c * p₂.rep i₀ / p₁.rep i₀, div_ne_zero (mul_ne_zero hc hp2) hi₀, ?_⟩
    ext j
    have hj : c * (p₂.rep i₀ * q₂.rep j) = p₁.rep i₀ * q₁.rep j := by
      simpa [segreVec] using congrFun hcw (segreEquiv M N (i₀, j))
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hi₀]
    linear_combination hj

lemma eAdd_regular : IsRegularProdMorphism (fun P Q : ECarrier => P + Q) := by
  let g : segreProd ECarrier ECarrier → ECarrier := fun r =>
    (Classical.choose r.2) + (Classical.choose (Classical.choose_spec r.2))
  have hg_app : ∀ (P Q : ECarrier), g ⟨segreMap P.1 Q.1, ⟨P, Q, rfl⟩⟩ = P + Q := by
    intro P Q
    dsimp only [g]
    have heq : segreMap P.1 Q.1 =
        segreMap (Classical.choose (⟨P, Q, rfl⟩ : segreMap P.1 Q.1 ∈ segreProd ECarrier ECarrier)).1
          (Classical.choose (Classical.choose_spec
            (⟨P, Q, rfl⟩ : segreMap P.1 Q.1 ∈ segreProd ECarrier ECarrier))).1 :=
      Classical.choose_spec (Classical.choose_spec
        (⟨P, Q, rfl⟩ : segreMap P.1 Q.1 ∈ segreProd ECarrier ECarrier))
    rcases segreMap_inj heq with ⟨hP, hQ⟩
    have hP' :
        Classical.choose (⟨P, Q, rfl⟩ : segreMap P.1 Q.1 ∈ segreProd ECarrier ECarrier) = P :=
      Subtype.ext hP.symm
    have hQ' : Classical.choose (Classical.choose_spec
        (⟨P, Q, rfl⟩ : segreMap P.1 Q.1 ∈ segreProd ECarrier ECarrier)) = Q :=
      Subtype.ext hQ.symm
    exact congrArg₂ (· + ·) hP' hQ'
  refine ⟨g, ?_, hg_app⟩
  intro r
  rcases r.2 with ⟨P, Q, hr⟩
  by_cases hPQ : P = Q
  · subst hPQ
    let U₂ : Set (ProjSpace 8) := {s | ∃ k : Fin 3, ¬ HomogZeroAt (blLaw2 k) s}
    refine ⟨U₂, 2, blLaw2,
      isZariskiClosed_compl_nonvanishing_fin blLaw2 (fun k => ⟨2, blLaw2_isHomogeneous k⟩),
      ?_, blLaw2_isHomogeneous, ?_⟩
    · rw [hr]
      have hne := blLaw2_ne_zero_of_eq P
      rcases Function.ne_iff.mp hne with ⟨k, hk⟩
      exact ⟨k, hk⟩
    · intro s hsU
      rcases s.2 with ⟨P', Q', hs⟩
      have hne : (fun k => MvPolynomial.eval s.1.rep (blLaw2 k)) ≠ 0 := by
        rcases hsU with ⟨k, hk⟩
        intro hz; exact hk (congrFun hz k)
      refine ⟨hne, ?_⟩
      have hgs : g s = P' + Q' := by
        have : s = ⟨segreMap P'.1 Q'.1, ⟨P', Q', rfl⟩⟩ := Subtype.ext hs
        rw [this, hg_app]
      rw [hgs]
      have hne' : (fun k => MvPolynomial.eval (segreMap P'.1 Q'.1).rep (blLaw2 k)) ≠ 0 := by
        rwa [← hs]
      have hcorr := blLaw_correct_of_prop blLaw2 blLaw2_isHomogeneous P' Q' hne'
        (blLaw2_prop_canonical P' Q')
      rw [hcorr]
      congr 1
      ext k; rw [hs]
  · let U₃ : Set (ProjSpace 8) := {s | ∃ k : Fin 3, ¬ HomogZeroAt (blLaw3 k) s}
    refine ⟨U₃, 2, blLaw3,
      isZariskiClosed_compl_nonvanishing_fin blLaw3 (fun k => ⟨2, blLaw3_isHomogeneous k⟩),
      ?_, blLaw3_isHomogeneous, ?_⟩
    · rw [hr]
      have hne := blLaw3_ne_zero_of_ne P Q hPQ
      rcases Function.ne_iff.mp hne with ⟨k, hk⟩
      exact ⟨k, hk⟩
    · intro s hsU
      rcases s.2 with ⟨P', Q', hs⟩
      have hne : (fun k => MvPolynomial.eval s.1.rep (blLaw3 k)) ≠ 0 := by
        rcases hsU with ⟨k, hk⟩
        intro hz; exact hk (congrFun hz k)
      refine ⟨hne, ?_⟩
      have hgs : g s = P' + Q' := by
        have : s = ⟨segreMap P'.1 Q'.1, ⟨P', Q', rfl⟩⟩ := Subtype.ext hs
        rw [this, hg_app]
      rw [hgs]
      have hne' : (fun k => MvPolynomial.eval (segreMap P'.1 Q'.1).rep (blLaw3 k)) ≠ 0 := by
        rwa [← hs]
      have hcorr := blLaw_correct_of_prop blLaw3 blLaw3_isHomogeneous P' Q' hne'
        (blLaw3_prop_canonical P' Q')
      rw [hcorr]
      congr 1
      ext k; rw [hs]

lemma eNeg_regular : IsRegularMorphism (fun P : ECarrier => -P) := by
  let H : Fin 3 → MvPolynomial (Fin 3) ℂ := ![X 0, -(X 1), X 2]
  have hH : ∀ j : Fin 3, (H j).IsHomogeneous 1 := by
    intro j; fin_cases j
    · exact isHomogeneous_X ℂ 0
    · exact (isHomogeneous_X ℂ 1).neg
    · exact isHomogeneous_X ℂ 2
  intro P
  refine ⟨Set.univ, 1, H, by rw [Set.compl_univ]; exact isZariskiClosed_empty, trivial, hH, ?_⟩
  intro Q _
  have hne : (fun j => MvPolynomial.eval Q.1.rep (H j)) ≠ 0 := by
    intro hz
    apply Q.1.rep_nonzero
    ext k; fin_cases k
    · simpa [H] using congrFun hz 0
    · exact neg_eq_zero.mp (by simpa [H] using congrFun hz 1)
    · simpa [H] using congrFun hz 2
  refine ⟨hne, ?_⟩
  rcases ePoint_cases Q with rfl | ⟨x, y, h, rfl⟩
  · dsimp only
    rw [eNeg_O]
    rcases rep_eq_smul_of_mk vecO_ne_zero with ⟨c, hc, hrep⟩
    change Projectivization.mk ℂ ![0, 1, 0] vecO_ne_zero = _
    rw [mk_eq_mk_iff_exists_ne_zero]
    refine ⟨-c⁻¹, neg_ne_zero.mpr (inv_ne_zero hc), ?_⟩
    ext k; fin_cases k <;> simp [H, ePointO, hrep, inv_mul_cancel₀ hc]
  · dsimp only
    rw [eNeg_aff]
    rcases rep_eq_smul_of_mk (vecAff_ne_zero x y) with ⟨c, hc, hrep⟩
    change Projectivization.mk ℂ ![x, -y, 1] _ = _
    rw [mk_eq_mk_iff_exists_ne_zero]
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    ext k; fin_cases k <;> simp [H, ePointAff, hrep, ← mul_assoc, inv_mul_cancel₀ hc]

lemma eNsmul_regular (n : ℕ) : IsRegularMorphism (fun P : ECarrier => n • P) := by
  induction n with
  | zero =>
    simpa [zero_nsmul] using isRegularMorphism_const (V := ECarrier) (W := ECarrier) (0 : ECarrier)
  | succ m hm =>
    rcases eAdd_regular with ⟨g, hg_reg, hg_app⟩
    have hpair := isRegularMorphism_segre_pair hm isRegularMorphism_id
    have hcomp := isRegularMorphism_comp hpair hg_reg
    have heq : (g ∘ fun P : ECarrier =>
        ⟨segreMap (m • P).1 P.1, ⟨m • P, P, rfl⟩⟩) = fun P : ECarrier => (m + 1) • P := by
      ext P
      simp [Function.comp_apply, hg_app, succ_nsmul]
    rw [← heq]
    exact hcomp

/-! #### Surjectivity of `[2]` and Existence of Exact `2^(k+2)`-Torsion on `E` -/

lemma complex_exists_sq (w : ℂ) : ∃ z : ℂ, z ^ 2 = w := by
  let p : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C w
  have hdeg : p.degree = 2 := by
    have h1 : (Polynomial.X ^ 2 : Polynomial ℂ).degree = 2 := by simp
    have h2 : (Polynomial.C w : Polynomial ℂ).degree <
        (Polynomial.X ^ 2 : Polynomial ℂ).degree := by
      calc (Polynomial.C w : Polynomial ℂ).degree ≤ 0 := Polynomial.degree_C_le
        _ < 2 := by norm_num
        _ = (Polynomial.X ^ 2 : Polynomial ℂ).degree := h1.symm
    rw [Polynomial.degree_sub_eq_left_of_degree_lt h2, h1]
  rcases IsAlgClosed.exists_root p (by rw [hdeg]; norm_num) with ⟨z, hz⟩
  rw [Polynomial.IsRoot.def] at hz
  simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hz
  exact ⟨z, hz⟩

lemma two_smul_ePointI :
    ∃ hP : (1 - Complex.I) ^ 2 = Complex.I ^ 3 - Complex.I,
      (2 : ℕ) • ePointAff Complex.I (1 - Complex.I) hP = ePointAff 0 0 (by norm_num) := by
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hP : (1 - Complex.I) ^ 2 = Complex.I ^ 3 - Complex.I := by
    linear_combination (1 - Complex.I) * hi2
  refine ⟨hP, ?_⟩
  rw [two_nsmul]
  have hyne : (1 - Complex.I : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; norm_num at this
  rcases eAdd_self_of_y_ne_zero (h := hP) hyne with ⟨h₃, hsum⟩
  rw [hsum]
  apply Subtype.ext; simp only [ePointAff]
  have h2y : 2 * (1 - Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hyne
  have hx3 : ((3 * Complex.I ^ 2 - 1) / (2 * (1 - Complex.I))) ^ 2 - 2 * Complex.I = 0 := by
    rw [div_pow, sub_eq_zero, div_eq_iff (pow_ne_zero 2 h2y)]
    linear_combination (9 * Complex.I ^ 2 - 8 * Complex.I + 1) * hi2
  have hy3 : -(((3 * Complex.I ^ 2 - 1) / (2 * (1 - Complex.I))) *
      ((((3 * Complex.I ^ 2 - 1) / (2 * (1 - Complex.I))) ^ 2 - 2 * Complex.I) - Complex.I)
      + (1 - Complex.I)) = 0 := by
    rw [hx3, zero_sub, neg_eq_zero, mul_neg, neg_add_eq_zero, div_mul_eq_mul_div, div_eq_iff h2y]
    linear_combination (3 * Complex.I - 2) * hi2
  rw [hy3, hx3]

lemma two_smul_surjective : Function.Surjective (fun P : ECarrier => (2 : ℕ) • P) := by
  intro Q
  rcases ePoint_cases Q with rfl | ⟨u, v, huv, rfl⟩
  · exact ⟨ePointO, by dsimp only; rw [← eZero_eq, nsmul_zero]⟩
  · by_cases hv : v = 0
    · subst hv
      have hfac : u * (u - 1) * (u + 1) = 0 := by linear_combination -huv
      have hu : u = 0 ∨ u = 1 ∨ u = -1 := by
        rcases mul_eq_zero.mp hfac with ha | hb
        · rcases mul_eq_zero.mp ha with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hb))
      rcases hu with rfl | rfl | rfl
      · rcases two_smul_ePointI with ⟨hP, h2P⟩
        exact ⟨ePointAff Complex.I (1 - Complex.I) hP, h2P⟩
      · -- u = 1: x = 1 + √2, y² = x³ - x = 2(1 + √2)²
        rcases complex_exists_sq 2 with ⟨s, hs⟩
        have hP : (s * (1 + s)) ^ 2 = (1 + s) ^ 3 - (1 + s) := by
          linear_combination (s ^ 2 + s) * hs
        have hyne : s * (1 + s) ≠ 0 := by
          intro h0
          rcases mul_eq_zero.mp h0 with hs0 | hs1
          · rw [hs0] at hs; norm_num at hs
          · have : s = -1 := by linear_combination hs1
            rw [this] at hs; norm_num at hs
        refine ⟨ePointAff (1 + s) (s * (1 + s)) hP, ?_⟩
        dsimp only
        rw [two_nsmul]
        rcases eAdd_self_of_y_ne_zero (h := hP) hyne with ⟨h₃, hsum⟩
        rw [hsum]
        apply Subtype.ext; simp only [ePointAff]
        have h2y : 2 * (s * (1 + s)) ≠ 0 := mul_ne_zero (by norm_num) hyne
        have hx3 : ((3 * (1 + s) ^ 2 - 1) / (2 * (s * (1 + s)))) ^ 2 - 2 * (1 + s) = 1 := by
          rw [div_pow, sub_eq_iff_eq_add, div_eq_iff (pow_ne_zero 2 h2y)]
          linear_combination (-8 * s ^ 3 - 19 * s ^ 2 - 12 * s - 2) * hs
        have hy3 : -(((3 * (1 + s) ^ 2 - 1) / (2 * (s * (1 + s)))) *
            ((((3 * (1 + s) ^ 2 - 1) / (2 * (s * (1 + s)))) ^ 2 - 2 * (1 + s)) - (1 + s))
            + s * (1 + s)) = 0 := by
          rw [hx3]
          have hsub : (1 : ℂ) - (1 + s) = -s := by ring
          rw [hsub, neg_eq_zero, mul_neg, neg_add_eq_zero, div_mul_eq_mul_div, div_eq_iff h2y]
          linear_combination (-2 * s ^ 2 - s) * hs
        rw [hy3, hx3]
      · -- u = -1: s² = 2, t² = -2, x = -1 + s, y = t * (-1 + s)
        rcases complex_exists_sq 2 with ⟨s, hs⟩
        rcases complex_exists_sq (-2) with ⟨t, ht⟩
        have hP : (t * (-1 + s)) ^ 2 = (-1 + s) ^ 3 - (-1 + s) := by
          linear_combination (-1 + s) ^ 2 * ht - (-1 + s) * hs
        have hyne : t * (-1 + s) ≠ 0 := by
          intro h0
          rcases mul_eq_zero.mp h0 with ht0 | hs1
          · rw [ht0] at ht; norm_num at ht
          · have : s = 1 := by linear_combination hs1
            rw [this] at hs; norm_num at hs
        refine ⟨ePointAff (-1 + s) (t * (-1 + s)) hP, ?_⟩
        dsimp only
        rw [two_nsmul]
        rcases eAdd_self_of_y_ne_zero (h := hP) hyne with ⟨h₃, hsum⟩
        rw [hsum]
        apply Subtype.ext; simp only [ePointAff]
        have h2y : 2 * (t * (-1 + s)) ≠ 0 := mul_ne_zero (by norm_num) hyne
        have hx3 : ((3 * (-1 + s) ^ 2 - 1) / (2 * (t * (-1 + s)))) ^ 2 - 2 * (-1 + s) = -1 := by
          rw [div_pow, sub_eq_iff_eq_add, div_eq_iff (pow_ne_zero 2 h2y)]
          linear_combination -4 * (-1 + s) ^ 2 * (2 * (-1 + s) - 1) * ht +
            (9 * s ^ 2 - 20 * s + 10) * hs
        have hy3 : -(((3 * (-1 + s) ^ 2 - 1) / (2 * (t * (-1 + s)))) *
            ((((3 * (-1 + s) ^ 2 - 1) / (2 * (t * (-1 + s)))) ^ 2 - 2 * (-1 + s)) - (-1 + s))
            + t * (-1 + s)) = 0 := by
          rw [hx3]
          have hsub : (-1 : ℂ) - (-1 + s) = -s := by ring
          rw [hsub, neg_eq_zero, mul_neg, neg_add_eq_zero, div_mul_eq_mul_div, div_eq_iff h2y]
          linear_combination -2 * (-1 + s) ^ 2 * ht + (3 * s - 2) * hs
        rw [hy3, hx3]
    · -- General case v ≠ 0: solve quartic x⁴ - 4 u x³ + 2 x² + 4 u x + 1 = 0
      let q : Polynomial ℂ :=
        Polynomial.X ^ 4 - Polynomial.C (4 * u) * Polynomial.X ^ 3 +
          Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (4 * u) * Polynomial.X + 1
      have hdeg : q.degree = 4 := by
        have hlt : (-(Polynomial.C (4 * u) * Polynomial.X ^ 3) +
            Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (4 * u) * Polynomial.X + 1).degree <
            (Polynomial.X ^ 4 : Polynomial ℂ).degree := by
          have hd4 : (Polynomial.X ^ 4 : Polynomial ℂ).degree = 4 := by simp
          rw [hd4]
          refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
          rw [max_lt_iff]
          constructor
          · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
            rw [max_lt_iff]
            constructor
            · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
              rw [max_lt_iff]
              constructor
              · rw [Polynomial.degree_neg]
                calc (Polynomial.C (4 * u) * Polynomial.X ^ 3).degree
                    ≤ (Polynomial.C (4 * u)).degree + (Polynomial.X ^ 3).degree :=
                      Polynomial.degree_mul_le _ _
                  _ ≤ 0 + 3 := by
                      gcongr; exact Polynomial.degree_C_le; simp
                  _ < 4 := by norm_num
              · calc (Polynomial.C (2 : ℂ) * Polynomial.X ^ 2).degree
                    ≤ (Polynomial.C (2 : ℂ)).degree + (Polynomial.X ^ 2).degree :=
                      Polynomial.degree_mul_le _ _
                  _ ≤ 0 + 2 := by gcongr; exact Polynomial.degree_C_le; simp
                  _ < 4 := by norm_num
            · calc (Polynomial.C (4 * u) * Polynomial.X).degree
                  ≤ (Polynomial.C (4 * u)).degree + (Polynomial.X : Polynomial ℂ).degree :=
                    Polynomial.degree_mul_le _ _
                _ ≤ 0 + 1 := by gcongr; exact Polynomial.degree_C_le; simp
                _ < 4 := by norm_num
          · calc (1 : Polynomial ℂ).degree ≤ 0 := Polynomial.degree_one_le
              _ < 4 := by norm_num
        have hqeq : q = Polynomial.X ^ 4 + (-(Polynomial.C (4 * u) * Polynomial.X ^ 3) +
            Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (4 * u) * Polynomial.X + 1) := by
          simp only [q]; ring
        rw [hqeq, Polynomial.degree_add_eq_left_of_degree_lt hlt]
        simp
      rcases IsAlgClosed.exists_root q (by rw [hdeg]; norm_num) with ⟨x, hxq⟩
      rw [Polynomial.IsRoot.def] at hxq
      have hqval : (x ^ 2 + 1) ^ 2 = 4 * u * (x ^ 3 - x) := by
        simp only [q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at hxq
        linear_combination hxq
      have hxne : x ^ 3 - x ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hqval
        have hx2 : x ^ 2 = -1 := by
          have := pow_eq_zero_iff (by norm_num) |>.mp hqval
          linear_combination this
        have : x * (x ^ 2 - 1) = 0 := by linear_combination h0
        rw [hx2] at this
        have hx0 : x = 0 := by
          rcases mul_eq_zero.mp this with h1 | h2
          · exact h1
          · norm_num at h2
        rw [hx0] at hx2; norm_num at hx2
      rcases complex_exists_sq (x ^ 3 - x) with ⟨y, hy⟩
      have hyne : y ≠ 0 := fun h0 => hxne (by rw [← hy, h0]; norm_num)
      have h2y : 2 * y ≠ 0 := mul_ne_zero (by norm_num) hyne
      rcases eAdd_self_of_y_ne_zero (h := hy) hyne with ⟨h₃, hsum⟩
      have hx3 : ((3 * x ^ 2 - 1) / (2 * y)) ^ 2 - 2 * x = u := by
        field_simp [h2y]
        linear_combination hqval - (4 * u + 8 * x) * hy
      set y₃ := -(((3 * x ^ 2 - 1) / (2 * y)) *
        ((((3 * x ^ 2 - 1) / (2 * y)) ^ 2 - 2 * x) - x) + y)
      have hy3sq : y₃ ^ 2 = v ^ 2 := by
        have h3' : y₃ ^ 2 = u ^ 3 - u := by rwa [hx3] at h₃
        rw [h3', huv]
      have hpm : (y₃ - v) * (y₃ + v) = 0 := by linear_combination hy3sq
      rcases mul_eq_zero.mp hpm with hpos | hneg
      · refine ⟨ePointAff x y hy, ?_⟩
        dsimp only
        rw [two_nsmul, hsum]
        apply Subtype.ext
        have hy3eq : y₃ = v := sub_eq_zero.mp hpos
        simp only [ePointAff]
        rw [mk_eq_mk_iff_exists_ne_zero]
        refine ⟨1, one_ne_zero, ?_⟩
        rw [one_smul]
        change ![u, v, 1] = ![((3 * x ^ 2 - 1) / (2 * y)) ^ 2 - 2 * x, y₃, 1]
        rw [hy3eq, hx3]
      · refine ⟨-(ePointAff x y hy), ?_⟩
        dsimp only
        rw [smul_neg, two_nsmul, hsum, eNeg_aff]
        apply Subtype.ext
        have hy3eq : -y₃ = v := by linear_combination -hneg
        simp only [ePointAff]
        rw [mk_eq_mk_iff_exists_ne_zero]
        refine ⟨1, one_ne_zero, ?_⟩
        rw [one_smul]
        change ![u, v, 1] = ![((3 * x ^ 2 - 1) / (2 * y)) ^ 2 - 2 * x, -y₃, 1]
        rw [hy3eq, hx3]

lemma exists_exact_order_two_pow (k : ℕ) :
    ∃ P : ECarrier, (2 ^ (k + 2) : ℕ) • P = 0 ∧ (2 ^ (k + 1) : ℕ) • P ≠ 0 := by
  induction k with
  | zero =>
    rcases two_smul_ePointI with ⟨hP, h2P⟩
    refine ⟨ePointAff Complex.I (1 - Complex.I) hP, ?_, ?_⟩
    · show (4 : ℕ) • ePointAff Complex.I (1 - Complex.I) hP = 0
      rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_nsmul', h2P, two_nsmul,
        eAdd_of_y_eq_neg rfl (by ring), ← eZero_eq]
    · show (2 : ℕ) • ePointAff Complex.I (1 - Complex.I) hP ≠ 0
      rw [h2P, eZero_eq]
      exact (ePointO_ne_ePointAff 0 0 (by norm_num)).symm
  | succ m hm =>
    rcases hm with ⟨Q, hQ0, hQne⟩
    rcases two_smul_surjective Q with ⟨P, h2P⟩
    dsimp only at h2P
    refine ⟨P, ?_, ?_⟩
    · rw [show 2 ^ (m + 1 + 2) = 2 ^ (m + 2) * 2 by ring, mul_nsmul', h2P, hQ0]
    · rw [show 2 ^ (m + 1 + 1) = 2 ^ (m + 1) * 2 by ring, mul_nsmul', h2P]
      exact hQne

lemma exact_order_two_pow_inj {k : ℕ} {P : ECarrier}
    (h0 : (2 ^ (k + 2) : ℕ) • P = 0) (hne : (2 ^ (k + 1) : ℕ) • P ≠ 0) :
    Function.Injective (fun j : Fin (2 ^ (k + 2)) => j.1 • P) := by
  have hord : ∀ m : ℕ, 0 < m → m < 2 ^ (k + 2) → m • P ≠ 0 := by
    intro m hm0 hmlt hmP
    have hpow : ∀ r : ℕ, r ≤ k + 1 → (2 ^ r : ℕ) • P ≠ 0 := by
      intro r hr hrz
      apply hne
      rw [show 2 ^ (k + 1) = 2 ^ (k + 1 - r) * 2 ^ r by rw [← pow_add]; congr 1; omega,
        mul_nsmul', hrz, nsmul_zero]
    have hgcd : (Nat.gcd m (2 ^ (k + 2))) • P = 0 := by
      have hz : ((Nat.gcd m (2 ^ (k + 2)) : ℕ) : ℤ) • P = 0 := by
        rw [Nat.gcd_eq_gcd_ab m (2 ^ (k + 2)), add_zsmul, mul_comm (m : ℤ),
          mul_comm ((2 ^ (k + 2) : ℕ) : ℤ), mul_zsmul, mul_zsmul,
          natCast_zsmul, natCast_zsmul, hmP, h0, zsmul_zero, zsmul_zero, add_zero]
      rwa [natCast_zsmul] at hz
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right m (2 ^ (k + 2))) with
      ⟨r, hrle, hreq⟩
    have hgle : Nat.gcd m (2 ^ (k + 2)) ≤ m := Nat.le_of_dvd hm0 (Nat.gcd_dvd_left m _)
    have hrlt : r ≤ k + 1 := by
      by_contra hnot
      have hrek : r = k + 2 := by omega
      rw [hrek] at hreq
      omega
    exact hpow r hrlt (by rwa [← hreq])
  intro i j hij
  dsimp only at hij
  apply Fin.ext
  by_contra hne_ij
  rcases lt_or_gt_of_ne hne_ij with hlt | hgt
  · apply hord (j.1 - i.1) (by omega) (by omega)
    have : (j.1 - i.1) • P + i.1 • P = i.1 • P := by
      rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hlt), ← hij]
    exact add_eq_right.mp this
  · apply hord (i.1 - j.1) (by omega) (by omega)
    have : (i.1 - j.1) • P + j.1 • P = j.1 • P := by
      rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hgt), hij]
    exact add_eq_right.mp this

/-! #### Zariski-Irreducibility of `E` (Zero Nullstellensatz!) -/

/-- Normal form of a polynomial `g(x, y)` modulo `y² = x³ - x`: `g(x, y) = p(x) + q(x) * y`. -/
lemma poly_mod_cubic_normal_form (g : MvPolynomial (Fin 2) ℂ) :
    ∃ p q : Polynomial ℂ, ∀ x y : ℂ, y ^ 2 = x ^ 3 - x →
      MvPolynomial.eval ![x, y] g = p.eval x + q.eval x * y := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Polynomial.C a, 0, fun x y _ => by simp⟩
  | add f₁ f₂ h₁ h₂ =>
    rcases h₁ with ⟨p₁, q₁, h₁⟩
    rcases h₂ with ⟨p₂, q₂, h₂⟩
    refine ⟨p₁ + p₂, q₁ + q₂, fun x y hxy => ?_⟩
    simp only [map_add, h₁ x y hxy, h₂ x y hxy, Polynomial.eval_add]
    ring
  | mul_X f j hf =>
    rcases hf with ⟨p, q, hf⟩
    fin_cases j
    · refine ⟨p * Polynomial.X, q * Polynomial.X, fun x y hxy => ?_⟩
      simp [hf x y hxy]
      ring
    · refine ⟨q * (Polynomial.X ^ 3 - Polynomial.X), p, fun x y hxy => ?_⟩
      simp [hf x y hxy]
      linear_combination q.eval x * hxy

lemma cubic_not_sq_poly (a b : Polynomial ℂ) (hb : b ≠ 0) :
    a ^ 2 ≠ b ^ 2 * (Polynomial.X ^ 3 - Polynomial.X) := by
  intro heq
  have h1 := congrArg (Polynomial.rootMultiplicity 0) heq
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, zero_pow (by norm_num)] at heq
    have hcub : (Polynomial.X ^ 3 - Polynomial.X : Polynomial ℂ) ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval 2) h0
      norm_num at this
    exact mul_ne_zero (pow_ne_zero 2 hb) hcub heq.symm
  have hcub : (Polynomial.X ^ 3 - Polynomial.X : Polynomial ℂ) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval 2) h0; norm_num at this
  have hm_cub :
      Polynomial.rootMultiplicity 0 (Polynomial.X ^ 3 - Polynomial.X : Polynomial ℂ) = 1 := by
    have hfac : (Polynomial.X ^ 3 - Polynomial.X : Polynomial ℂ) =
        (Polynomial.X - Polynomial.C 0) * (Polynomial.X ^ 2 - 1) := by simp; ring
    rw [hfac, Polynomial.rootMultiplicity_mul (by
      rw [← hfac]; exact hcub),
      Polynomial.rootMultiplicity_X_sub_C]
    have hne : (Polynomial.X ^ 2 - 1 : Polynomial ℂ).eval 0 ≠ 0 := by norm_num
    rw [Polynomial.rootMultiplicity_eq_zero hne]
    simp
  rw [sq, Polynomial.rootMultiplicity_mul (mul_ne_zero ha0 ha0),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 hb) hcub),
    sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hb hb), hm_cub] at h1
  omega

lemma eval_poly_zero_on_E_aff_iff (p q : Polynomial ℂ) :
    (∀ x y : ℂ, y ^ 2 = x ^ 3 - x → p.eval x + q.eval x * y = 0) ↔ p = 0 ∧ q = 0 := by
  constructor
  · intro hall
    have hinf : ∀ x : ℂ, x ^ 3 - x ≠ 0 → p.eval x = 0 ∧ q.eval x = 0 := by
      intro x hx
      rcases complex_exists_sq (x ^ 3 - x) with ⟨y, hy⟩
      have hyne : y ≠ 0 := fun h0 => hx (by rw [← hy, h0]; norm_num)
      have hpos := hall x y hy
      have hneg := hall x (-y) (by linear_combination hy)
      have hp : p.eval x = 0 := by linear_combination (1 / 2 : ℂ) * (hpos + hneg)
      have hq : q.eval x * y = 0 := by linear_combination (1 / 2 : ℂ) * (hpos - hneg)
      exact ⟨hp, (mul_eq_zero.mp hq).resolve_right hyne⟩
    have hp0 : p = 0 := by
      by_contra hne
      have hsub : {x : ℂ | x ^ 3 - x ≠ 0} ⊆ (p.roots.toFinset : Set ℂ) := by
        intro x hx
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
          Polynomial.IsRoot.def]
        exact (hinf x hx).1
      have hfin : ({x : ℂ | x ^ 3 - x ≠ 0} : Set ℂ).Finite :=
        (p.roots.toFinset.finite_toSet).subset hsub
      have hcompl : ({x : ℂ | x ^ 3 - x = 0} : Set ℂ).Finite := by
        refine (({(0 : ℂ), 1, -1} : Finset ℂ).finite_toSet).subset (fun x hx => ?_)
        change x ^ 3 - x = 0 at hx
        have hfac : x * (x - 1) * (x + 1) = 0 := by linear_combination hx
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        rcases mul_eq_zero.mp hfac with ha | hb
        · rcases mul_eq_zero.mp ha with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hb))
      have huniv : (Set.univ : Set ℂ).Finite := by
        have : (Set.univ : Set ℂ) = {x | x ^ 3 - x = 0} ∪ {x | x ^ 3 - x ≠ 0} := by
          ext x; simp [em]
        rw [this]; exact hcompl.union hfin
      exact Set.infinite_univ huniv
    have hq0 : q = 0 := by
      by_contra hne
      have hsub : {x : ℂ | x ^ 3 - x ≠ 0} ⊆ (q.roots.toFinset : Set ℂ) := by
        intro x hx
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
          Polynomial.IsRoot.def]
        exact (hinf x hx).2
      have hfin : ({x : ℂ | x ^ 3 - x ≠ 0} : Set ℂ).Finite :=
        (q.roots.toFinset.finite_toSet).subset hsub
      have hcompl : ({x : ℂ | x ^ 3 - x = 0} : Set ℂ).Finite := by
        refine (({(0 : ℂ), 1, -1} : Finset ℂ).finite_toSet).subset (fun x hx => ?_)
        change x ^ 3 - x = 0 at hx
        have hfac : x * (x - 1) * (x + 1) = 0 := by linear_combination hx
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        rcases mul_eq_zero.mp hfac with ha | hb
        · rcases mul_eq_zero.mp ha with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hb))
      have huniv : (Set.univ : Set ℂ).Finite := by
        have : (Set.univ : Set ℂ) = {x | x ^ 3 - x = 0} ∪ {x | x ^ 3 - x ≠ 0} := by
          ext x; simp [em]
        rw [this]; exact hcompl.union hfin
      exact Set.infinite_univ huniv
    exact ⟨hp0, hq0⟩
  · rintro ⟨rfl, rfl⟩ x y _
    simp

lemma ePointO_in_closure_of_aff {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d)
    (haff : ∀ x y : ℂ, y ^ 2 = x ^ 3 - x → MvPolynomial.eval ![x, y, 1] F = 0) :
    HomogZeroAt F ePointO.1 := by
  rw [ePointO, homogZeroAt_mk_iff hF]
  -- Evaluate along real sequence `x_n = (n + 2 : ℝ)`, `y_n = √(x_n³ - x_n)`, normalized by `y_n`!
  let xseq : ℕ → ℂ := fun n => ((n + 2 : ℝ) : ℂ)
  let yseq : ℕ → ℂ := fun n => ((Real.sqrt ((n + 2 : ℝ) ^ 3 - (n + 2 : ℝ)) : ℝ) : ℂ)
  have hy_pos : ∀ n : ℕ, 0 < Real.sqrt ((n + 2 : ℝ) ^ 3 - (n + 2 : ℝ)) := by
    intro n
    apply Real.sqrt_pos.mpr
    have hn : (2 : ℝ) ≤ (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfac : (n + 2 : ℝ) ^ 3 - (n + 2 : ℝ) = (n + 2 : ℝ) * ((n + 2 : ℝ) ^ 2 - 1) := by ring
    rw [hfac]
    nlinarith
  have hy_ne : ∀ n : ℕ, yseq n ≠ 0 := fun n =>
    Complex.ofReal_ne_zero.mpr (ne_of_gt (hy_pos n))
  have hy_sq : ∀ n : ℕ, yseq n ^ 2 = xseq n ^ 3 - xseq n := by
    intro n
    dsimp [xseq, yseq]
    have hnn : (0 : ℝ) ≤ (n + 2 : ℝ) ^ 3 - (n + 2 : ℝ) := by
      have hn : (2 : ℝ) ≤ (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hfac : (n + 2 : ℝ) ^ 3 - (n + 2 : ℝ) = (n + 2 : ℝ) * ((n + 2 : ℝ) ^ 2 - 1) := by ring
      rw [hfac]; nlinarith
    have hreal : (Real.sqrt ((n + 2 : ℝ) ^ 3 - (n + 2 : ℝ))) ^ 2 =
        (n + 2 : ℝ) ^ 3 - (n + 2 : ℝ) := Real.sq_sqrt hnn
    exact_mod_cast hreal
  let vseq : ℕ → (Fin 3 → ℂ) := fun n => (yseq n)⁻¹ • ![xseq n, yseq n, 1]
  have hv_zero : ∀ n : ℕ, MvPolynomial.eval (vseq n) F = 0 := by
    intro n
    rw [homog_eval_smul hF, haff (xseq n) (yseq n) (hy_sq n), mul_zero]
  have htend : Filter.Tendsto vseq Filter.atTop (nhds ![0, 1, 0]) := by
    rw [tendsto_pi_nhds]
    intro k
    fin_cases k
    · -- x_n / y_n → 0 since y_n ≥ √((x_n^3)/2) ⇒ |x_n/y_n| ≤ 2 / √x_n → 0
      have hnorm : Filter.Tendsto (fun n : ℕ => ‖vseq n 0‖) Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun _ => norm_nonneg _)
          (g := fun n : ℕ => (2 : ℝ) / Real.sqrt (n + 2)) ?_ ?_
        · intro n
          simp only [vseq, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, norm_mul, norm_inv,
            xseq, yseq, Complex.norm_real, Real.norm_eq_abs]
          have hn2 : (2 : ℝ) ≤ (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hsq : Real.sqrt (n + 2) > 0 := Real.sqrt_pos.mpr (by linarith)
          have hlow : (n + 2 : ℝ) ^ 3 - (n + 2 : ℝ) ≥ ((n + 2 : ℝ) ^ 3) / 4 := by
            have hcub : (n + 2 : ℝ) ^ 3 = (n + 2 : ℝ) * (n + 2 : ℝ) ^ 2 := by ring
            nlinarith
          have hyl : Real.sqrt ((n + 2 : ℝ) ^ 3 - (n + 2 : ℝ)) ≥
              ((n + 2 : ℝ) * Real.sqrt (n + 2)) / 2 := by
            have h1 : (((n + 2 : ℝ) * Real.sqrt (n + 2)) / 2) ^ 2 = ((n + 2 : ℝ) ^ 3) / 4 := by
              rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
            rw [← Real.sqrt_sq (by positivity : 0 ≤ ((n + 2 : ℝ) * Real.sqrt (n + 2)) / 2), h1]
            exact Real.sqrt_le_sqrt hlow
          rw [abs_of_pos (hy_pos n), abs_of_pos (by linarith : (0 : ℝ) < (n + 2 : ℝ))]
          rw [inv_mul_eq_div, div_le_div_iff₀ (hy_pos n) hsq]
          nlinarith
        · have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)) Filter.atTop Filter.atTop :=
            Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
          have h2 : Filter.Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 2))
              Filter.atTop Filter.atTop := Real.tendsto_sqrt_atTop.comp h1
          simpa using tendsto_const_nhds.div_atTop h2
      simpa using tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    · -- y_n⁻¹ * y_n = 1
      have hconst : (fun n : ℕ => vseq n 1) = fun _ => (1 : ℂ) := by
        ext n; simp [vseq, inv_mul_cancel₀ (hy_ne n)]
      change Filter.Tendsto (fun i => vseq i 1) Filter.atTop (nhds 1)
      rw [hconst]; exact tendsto_const_nhds
    · -- y_n⁻¹ → 0
      have hnorm : Filter.Tendsto (fun n : ℕ => ‖vseq n 2‖) Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun _ => norm_nonneg _)
          (g := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) ?_ ?_
        · intro n
          simp only [vseq, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, mul_one, norm_inv, yseq, Complex.norm_real, Real.norm_eq_abs]
          have hn2 : (2 : ℝ) ≤ (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hyl : (n + 2 : ℝ) ≤ Real.sqrt ((n + 2 : ℝ) ^ 3 - (n + 2 : ℝ)) := by
            have hsq : (n + 2 : ℝ) ^ 2 ≤ (n + 2 : ℝ) ^ 3 - (n + 2 : ℝ) := by
              have hcub : (n + 2 : ℝ) ^ 3 = (n + 2 : ℝ) * (n + 2 : ℝ) ^ 2 := by ring
              nlinarith
            calc (n + 2 : ℝ) = Real.sqrt ((n + 2 : ℝ) ^ 2) := (Real.sqrt_sq (by linarith)).symm
              _ ≤ Real.sqrt ((n + 2 : ℝ) ^ 3 - (n + 2 : ℝ)) := Real.sqrt_le_sqrt hsq
          rw [abs_of_pos (hy_pos n), one_div]
          exact inv_anti₀ (by linarith) hyl
        · have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)) Filter.atTop Filter.atTop :=
            Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
          simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
      simpa using tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hcont := (continuous_mvPoly_eval F).continuousAt.tendsto.comp htend
  have hzero : Filter.Tendsto (fun n => MvPolynomial.eval (vseq n) F) Filter.atTop (nhds 0) := by
    simp only [hv_zero]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hcont hzero

lemma isZariskiIrreducible_E : IsZariskiIrreducible ECarrier := by
  refine ⟨⟨ePointO.1, ePointO.2⟩, ?_⟩
  rintro Z₁ Z₂ ⟨I₁, hI₁, rfl⟩ ⟨I₂, hI₂, rfl⟩ hsub
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  -- Pick F₁ ∈ I₁ not vanishing on E and F₂ ∈ I₂ not vanishing on E
  have hpick : ∀ (I : Set (MvPolynomial (Fin 3) ℂ)),
      (∀ F ∈ I, ∃ d, F.IsHomogeneous d) →
      ¬ ECarrier ⊆ {p | ∀ F ∈ I, HomogZeroAt F p} →
      ∃ F ∈ I, ∃ d, F.IsHomogeneous d ∧
        ∃ x y : ℂ, y ^ 2 = x ^ 3 - x ∧ MvPolynomial.eval ![x, y, 1] F ≠ 0 := by
    intro I hI hnsub
    rw [Set.not_subset] at hnsub
    rcases hnsub with ⟨p, hpE, hpI⟩
    simp only [Set.mem_ofPred_eq, not_forall] at hpI
    rcases hpI with ⟨F, hFI, hFp⟩
    rcases hI F hFI with ⟨d, hd⟩
    refine ⟨F, hFI, d, hd, ?_⟩
    by_contra hall
    push Not at hall
    rcases ePoint_cases ⟨p, hpE⟩ with hO | ⟨x, y, hxy, haff⟩
    · have hpO : p = ePointO.1 := congrArg Subtype.val hO
      rw [hpO] at hFp
      exact hFp (ePointO_in_closure_of_aff hd hall)
    · have hpA : p = (ePointAff x y hxy).1 := congrArg Subtype.val haff
      rw [hpA, ePointAff, homogZeroAt_mk_iff hd] at hFp
      exact hFp (hall x y hxy)
  rcases hpick I₁ hI₁ h1 with ⟨F₁, hF₁, d₁, hd₁, x₁, y₁, hxy₁, hne₁⟩
  rcases hpick I₂ hI₂ h2 with ⟨F₂, hF₂, d₂, hd₂, x₂, y₂, hxy₂, hne₂⟩
  -- Dehomogenize F₁, F₂ on chart Z = 1 (index 2)
  rcases poly_mod_cubic_normal_form (dehomog 2 F₁) with ⟨p₁, q₁, hnf₁⟩
  rcases poly_mod_cubic_normal_form (dehomog 2 F₂) with ⟨p₂, q₂, hnf₂⟩
  have hdehom : ∀ (F : MvPolynomial (Fin 3) ℂ) (x y : ℂ),
      MvPolynomial.eval ![x, y] (dehomog 2 F) = MvPolynomial.eval ![x, y, 1] F := by
    intro F x y
    have hv : Fin.insertNth (α := fun _ => ℂ) (2 : Fin 3) (1 : ℂ) ![x, y] = ![x, y, 1] := by
      ext k; fin_cases k <;> simp [Fin.insertNth, Fin.succAboveCases]
    rw [eval_dehomog, hv]
  have hprod0 : ∀ x y : ℂ, y ^ 2 = x ^ 3 - x →
      (p₁ * p₂ + q₁ * q₂ * (Polynomial.X ^ 3 - Polynomial.X)).eval x +
      (p₁ * q₂ + q₁ * p₂).eval x * y = 0 := by
    intro x y hxy
    have hmem := hsub (ePointAff x y hxy).2
    have hmul : MvPolynomial.eval ![x, y, 1] F₁ * MvPolynomial.eval ![x, y, 1] F₂ = 0 := by
      rcases hmem with hm₁ | hm₂
      · have := hm₁ F₁ hF₁
        rw [ePointAff, homogZeroAt_mk_iff hd₁] at this
        simp [this]
      · have := hm₂ F₂ hF₂
        rw [ePointAff, homogZeroAt_mk_iff hd₂] at this
        simp [this]
    rw [← hdehom F₁, ← hdehom F₂, hnf₁ x y hxy, hnf₂ x y hxy] at hmul
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination hmul - (q₁.eval x * q₂.eval x) * hxy
  rcases (eval_poly_zero_on_E_aff_iff _ _).mp hprod0 with ⟨hA, hB⟩
  -- Deduce (p₁ = 0 ∧ q₁ = 0) ∨ (p₂ = 0 ∧ q₂ = 0) using cubic_not_sq_poly!
  have hcases : (p₁ = 0 ∧ q₁ = 0) ∨ (p₂ = 0 ∧ q₂ = 0) := by
    by_cases hq₁ : q₁ = 0
    · simp only [hq₁, zero_mul, add_zero] at hA hB
      by_cases hp₁ : p₁ = 0
      · exact Or.inl ⟨hp₁, hq₁⟩
      · exact Or.inr ⟨(mul_eq_zero.mp hA).resolve_left hp₁, (mul_eq_zero.mp hB).resolve_left hp₁⟩
    · by_cases hq₂ : q₂ = 0
      · simp only [hq₂, mul_zero, zero_mul, add_zero, zero_add] at hA hB
        by_cases hp₂ : p₂ = 0
        · exact Or.inr ⟨hp₂, hq₂⟩
        · exact Or.inl ⟨(mul_eq_zero.mp hA).resolve_right hp₂,
            (mul_eq_zero.mp hB).resolve_right hp₂⟩
      · -- Both q₁, q₂ ≠ 0: from hB, p₁ q₂ = -q₁ p₂; multiply hA by q₂:
        -- (p₁ q₂) p₂ + q₁ q₂² (X³ - X) = 0 ⇒ q₁ (-p₂² + q₂² (X³ - X)) = 0
        exfalso
        have hsq : p₂ ^ 2 = q₂ ^ 2 * (Polynomial.X ^ 3 - Polynomial.X) := by
          have h1 : q₁ * (q₂ ^ 2 * (Polynomial.X ^ 3 - Polynomial.X) - p₂ ^ 2) = 0 := by
            linear_combination q₂ * hA - p₂ * hB
          have h2 := (mul_eq_zero.mp h1).resolve_left hq₁
          exact (sub_eq_zero.mp h2).symm
        exact cubic_not_sq_poly p₂ q₂ hq₂ hsq
  rcases hcases with ⟨hp₁, hq₁⟩ | ⟨hp₂, hq₂⟩
  · apply hne₁
    rw [← hdehom F₁, hnf₁ x₁ y₁ hxy₁, hp₁, hq₁]
    simp
  · apply hne₂
    rw [← hdehom F₂, hnf₂ x₂ y₂ hxy₂, hp₂, hq₂]
    simp

/-! ### Section 3: The Abelian Threefold `A = E × E × E ⊆ ℙ²⁶(ℂ)` -/

def triIdxToFun (t : Fin 3 × Fin 3 × Fin 3) : Fin 27 :=
  ⟨9 * t.1.1 + 3 * t.2.1.1 + t.2.2.1,
    Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left t.2.2.2 _)
      (Nat.add_le_add_right
        (Nat.add_le_add
          (Nat.mul_le_mul_left 9 (Nat.le_of_lt_succ t.1.2))
          (Nat.mul_le_mul_left 3 (Nat.le_of_lt_succ t.2.1.2))) 3)⟩

def triIdxInvFun (m : Fin 27) : Fin 3 × Fin 3 × Fin 3 :=
  (⟨m.1 / 9, Nat.div_lt_of_lt_mul m.2⟩,
   ⟨(m.1 % 9) / 3, Nat.div_lt_of_lt_mul (Nat.mod_lt m.1 (Nat.zero_lt_succ 8))⟩,
   ⟨m.1 % 3, Nat.mod_lt m.1 (Nat.zero_lt_succ 2)⟩)

lemma triIdx_left_inv (t : Fin 3 × Fin 3 × Fin 3) : triIdxInvFun (triIdxToFun t) = t := by
  rcases t with ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
  apply Prod.ext
  · apply Fin.ext; dsimp [triIdxToFun, triIdxInvFun]; omega
  · apply Prod.ext <;> (apply Fin.ext; dsimp [triIdxToFun, triIdxInvFun]; omega)

lemma triIdx_right_inv (m : Fin 27) : triIdxToFun (triIdxInvFun m) = m := by
  rcases m with ⟨n, hn⟩
  apply Fin.ext; dsimp [triIdxToFun, triIdxInvFun]; omega

/-- Explicit index bijection `Fin 3 × Fin 3 × Fin 3 ≃ Fin 27` for the triple Segre embedding. -/
def triIdx : Fin 3 × Fin 3 × Fin 3 ≃ Fin 27 :=
  ⟨triIdxToFun, triIdxInvFun, triIdx_left_inv, triIdx_right_inv⟩

/-- Raw triple Segre tensor vector in `ℂ²⁷`. -/
def tripleSegreVec (u v w : Fin 3 → ℂ) : Fin 27 → ℂ :=
  fun m => u (triIdx.symm m).1 * v (triIdx.symm m).2.1 * w (triIdx.symm m).2.2

lemma tripleSegreVec_apply (u v w : Fin 3 → ℂ) (i j k : Fin 3) :
    tripleSegreVec u v w (triIdx (i, j, k)) = u i * v j * w k := by
  simp [tripleSegreVec]

lemma tripleSegreVec_ne_zero {u v w : Fin 3 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    tripleSegreVec u v w ≠ 0 := by
  rcases Function.ne_iff.mp hu with ⟨i, hi⟩
  rcases Function.ne_iff.mp hv with ⟨j, hj⟩
  rcases Function.ne_iff.mp hw with ⟨k, hk⟩
  intro h0
  have hijk := congrFun h0 (triIdx (i, j, k))
  rw [tripleSegreVec_apply] at hijk
  exact mul_ne_zero (mul_ne_zero hi hj) hk hijk

lemma tripleSegreVec_smul (a b c : ℂ) (u v w : Fin 3 → ℂ) :
    tripleSegreVec (a • u) (b • v) (c • w) = (a * b * c) • tripleSegreVec u v w := by
  ext m
  simp only [tripleSegreVec, Pi.smul_apply, smul_eq_mul]
  ring

/-- The triple Segre embedding `ℙ²(ℂ) × ℙ²(ℂ) × ℙ²(ℂ) → ℙ²⁶(ℂ)`. -/
noncomputable def tripleSegre (p q r : ProjSpace 2) : ProjSpace 26 :=
  Projectivization.mk ℂ (tripleSegreVec p.rep q.rep r.rep)
    (tripleSegreVec_ne_zero p.rep_nonzero q.rep_nonzero r.rep_nonzero)

lemma tripleSegre_mk {u v w : Fin 3 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    tripleSegre (Projectivization.mk ℂ u hu) (Projectivization.mk ℂ v hv)
      (Projectivization.mk ℂ w hw) =
    Projectivization.mk ℂ (tripleSegreVec u v w) (tripleSegreVec_ne_zero hu hv hw) := by
  unfold tripleSegre
  rcases rep_eq_smul_of_mk hu with ⟨a, ha, hru⟩
  rcases rep_eq_smul_of_mk hv with ⟨b, hb, hrv⟩
  rcases rep_eq_smul_of_mk hw with ⟨c, hc, hrw⟩
  rw [mk_eq_mk_iff_exists_ne_zero]
  refine ⟨a * b * c, mul_ne_zero (mul_ne_zero ha hb) hc, ?_⟩
  rw [hru, hrv, hrw, tripleSegreVec_smul]

lemma tripleSegre_inj {p₁ p₂ q₁ q₂ r₁ r₂ : ProjSpace 2}
    (h : tripleSegre p₁ q₁ r₁ = tripleSegre p₂ q₂ r₂) :
    p₁ = p₂ ∧ q₁ = q₂ ∧ r₁ = r₂ := by
  unfold tripleSegre at h
  rw [mk_eq_mk_iff_exists_ne_zero] at h
  rcases h with ⟨c, hc, hcw⟩
  rcases Function.ne_iff.mp p₁.rep_nonzero with ⟨i₀, hi₀⟩
  rcases Function.ne_iff.mp q₁.rep_nonzero with ⟨j₀, hj₀⟩
  rcases Function.ne_iff.mp r₁.rep_nonzero with ⟨k₀, hk₀⟩
  have h0 : c * (p₂.rep i₀ * q₂.rep j₀ * r₂.rep k₀) = p₁.rep i₀ * q₁.rep j₀ * r₁.rep k₀ := by
    simpa [tripleSegreVec_apply] using congrFun hcw (triIdx (i₀, j₀, k₀))
  have hne0 : p₁.rep i₀ * q₁.rep j₀ * r₁.rep k₀ ≠ 0 := mul_ne_zero (mul_ne_zero hi₀ hj₀) hk₀
  have hp2 : p₂.rep i₀ ≠ 0 := fun hz => hne0 (by rw [← h0, hz, zero_mul, zero_mul, mul_zero])
  have hq2 : q₂.rep j₀ ≠ 0 := fun hz => hne0 (by rw [← h0, hz, mul_zero, zero_mul, mul_zero])
  have hr2 : r₂.rep k₀ ≠ 0 := fun hz => hne0 (by rw [← h0, hz, mul_zero, mul_zero])
  refine ⟨?_, ?_, ?_⟩
  · rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep p₂, mk_eq_mk_iff_exists_ne_zero]
    refine ⟨c * (q₂.rep j₀ * r₂.rep k₀) / (q₁.rep j₀ * r₁.rep k₀),
      div_ne_zero (mul_ne_zero hc (mul_ne_zero hq2 hr2)) (mul_ne_zero hj₀ hk₀), ?_⟩
    ext i
    have hi : c * (p₂.rep i * q₂.rep j₀ * r₂.rep k₀) = p₁.rep i * q₁.rep j₀ * r₁.rep k₀ := by
      simpa [tripleSegreVec_apply] using congrFun hcw (triIdx (i, j₀, k₀))
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hj₀ hk₀)]
    linear_combination hi
  · rw [← Projectivization.mk_rep q₁, ← Projectivization.mk_rep q₂, mk_eq_mk_iff_exists_ne_zero]
    refine ⟨c * (p₂.rep i₀ * r₂.rep k₀) / (p₁.rep i₀ * r₁.rep k₀),
      div_ne_zero (mul_ne_zero hc (mul_ne_zero hp2 hr2)) (mul_ne_zero hi₀ hk₀), ?_⟩
    ext j
    have hj : c * (p₂.rep i₀ * q₂.rep j * r₂.rep k₀) = p₁.rep i₀ * q₁.rep j * r₁.rep k₀ := by
      simpa [tripleSegreVec_apply] using congrFun hcw (triIdx (i₀, j, k₀))
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hi₀ hk₀)]
    linear_combination hj
  · rw [← Projectivization.mk_rep r₁, ← Projectivization.mk_rep r₂, mk_eq_mk_iff_exists_ne_zero]
    refine ⟨c * (p₂.rep i₀ * q₂.rep j₀) / (p₁.rep i₀ * q₁.rep j₀),
      div_ne_zero (mul_ne_zero hc (mul_ne_zero hp2 hq2)) (mul_ne_zero hi₀ hj₀), ?_⟩
    ext k
    have hk : c * (p₂.rep i₀ * q₂.rep j₀ * r₂.rep k) = p₁.rep i₀ * q₁.rep j₀ * r₁.rep k := by
      simpa [tripleSegreVec_apply] using congrFun hcw (triIdx (i₀, j₀, k))
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hi₀ hj₀)]
    linear_combination hk

/-- Carrier of the abelian threefold `A = E × E × E ⊆ ℙ²⁶(ℂ)`. -/
def ACarrier : Set (ProjSpace 26) :=
  {s | ∃ P Q R : ECarrier, s = tripleSegre P.1 Q.1 R.1}

/-- Degree-2 Segre minor swapping the first factor. -/
noncomputable def segreMinor1 (t₁ t₂ : Fin 3 × Fin 3 × Fin 3) : MvPolynomial (Fin 27) ℂ :=
  X (triIdx t₁) * X (triIdx t₂) -
    X (triIdx (t₂.1, t₁.2.1, t₁.2.2)) * X (triIdx (t₁.1, t₂.2.1, t₂.2.2))

/-- Degree-2 Segre minor swapping the second factor. -/
noncomputable def segreMinor2 (t₁ t₂ : Fin 3 × Fin 3 × Fin 3) : MvPolynomial (Fin 27) ℂ :=
  X (triIdx t₁) * X (triIdx t₂) -
    X (triIdx (t₁.1, t₂.2.1, t₁.2.2)) * X (triIdx (t₂.1, t₁.2.1, t₂.2.2))

/-- Degree-3 elliptic cubic `F_E` along a first-factor fiber. -/
noncomputable def sliceF1 (j k : Fin 3) : MvPolynomial (Fin 27) ℂ :=
  MvPolynomial.bind₁ (fun i => X (triIdx (i, j, k))) F_E

/-- Degree-3 elliptic cubic `F_E` along a second-factor fiber. -/
noncomputable def sliceF2 (i k : Fin 3) : MvPolynomial (Fin 27) ℂ :=
  MvPolynomial.bind₁ (fun j => X (triIdx (i, j, k))) F_E

/-- Degree-3 elliptic cubic `F_E` along a third-factor fiber. -/
noncomputable def sliceF3 (i j : Fin 3) : MvPolynomial (Fin 27) ℂ :=
  MvPolynomial.bind₁ (fun k => X (triIdx (i, j, k))) F_E

lemma segreMinor1_isHomogeneous (t₁ t₂ : Fin 3 × Fin 3 × Fin 3) :
    (segreMinor1 t₁ t₂).IsHomogeneous 2 :=
  ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
    ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))

lemma segreMinor2_isHomogeneous (t₁ t₂ : Fin 3 × Fin 3 × Fin 3) :
    (segreMinor2 t₁ t₂).IsHomogeneous 2 :=
  ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
    ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))

lemma sliceF1_isHomogeneous (j k : Fin 3) : (sliceF1 j k).IsHomogeneous 3 := by
  unfold sliceF1
  have h := isHomogeneous_bind₁ (fun i => X (triIdx (i, j, k)))
    (fun i => isHomogeneous_X ℂ _) F_E F_E_isHomogeneous
  rwa [one_mul] at h

lemma sliceF2_isHomogeneous (i k : Fin 3) : (sliceF2 i k).IsHomogeneous 3 := by
  unfold sliceF2
  have h := isHomogeneous_bind₁ (fun j => X (triIdx (i, j, k)))
    (fun j => isHomogeneous_X ℂ _) F_E F_E_isHomogeneous
  rwa [one_mul] at h

lemma sliceF3_isHomogeneous (i j : Fin 3) : (sliceF3 i j).IsHomogeneous 3 := by
  unfold sliceF3
  have h := isHomogeneous_bind₁ (fun k => X (triIdx (i, j, k)))
    (fun k => isHomogeneous_X ℂ _) F_E F_E_isHomogeneous
  rwa [one_mul] at h

lemma isZariskiClosed_A : IsZariskiClosed ACarrier := by
  let I : Set (MvPolynomial (Fin 27) ℂ) :=
    Set.range (fun p : (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) => segreMinor1 p.1 p.2) ∪
    Set.range (fun p : (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) => segreMinor2 p.1 p.2) ∪
    Set.range (fun p : Fin 3 × Fin 3 => sliceF1 p.1 p.2) ∪
    Set.range (fun p : Fin 3 × Fin 3 => sliceF2 p.1 p.2) ∪
    Set.range (fun p : Fin 3 × Fin 3 => sliceF3 p.1 p.2)
  refine ⟨I, ?_, ?_⟩
  · intro F hF
    rcases hF with (((⟨⟨t₁, t₂⟩, rfl⟩ | ⟨⟨t₁, t₂⟩, rfl⟩) | ⟨⟨j, k⟩, rfl⟩) | ⟨⟨i, k⟩, rfl⟩) |
      ⟨⟨i, j⟩, rfl⟩
    · exact ⟨2, segreMinor1_isHomogeneous t₁ t₂⟩
    · exact ⟨2, segreMinor2_isHomogeneous t₁ t₂⟩
    · exact ⟨3, sliceF1_isHomogeneous j k⟩
    · exact ⟨3, sliceF2_isHomogeneous i k⟩
    · exact ⟨3, sliceF3_isHomogeneous i j⟩
  · ext s
    simp only [ACarrier, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨P, Q, R, rfl⟩ F hF
      unfold tripleSegre
      rcases hF with (((⟨⟨t₁, t₂⟩, rfl⟩ | ⟨⟨t₁, t₂⟩, rfl⟩) | ⟨⟨j, k⟩, rfl⟩) | ⟨⟨i, k⟩, rfl⟩) |
        ⟨⟨i, j⟩, rfl⟩
      · rw [homogZeroAt_mk_iff (segreMinor1_isHomogeneous t₁ t₂)]
        simp only [segreMinor1, map_sub, map_mul, eval_X, tripleSegreVec, Equiv.symm_apply_apply]
        ring
      · rw [homogZeroAt_mk_iff (segreMinor2_isHomogeneous t₁ t₂)]
        simp only [segreMinor2, map_sub, map_mul, eval_X, tripleSegreVec, Equiv.symm_apply_apply]
        ring
      · rw [homogZeroAt_mk_iff (sliceF1_isHomogeneous j k), sliceF1, eval_bind₁_eq]
        have hv : (fun i => eval (tripleSegreVec P.1.rep Q.1.rep R.1.rep) (X (triIdx (i, j, k)))) =
            (Q.1.rep j * R.1.rep k) • P.1.rep := by
          ext i; simp only [eval_X, tripleSegreVec_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hv, homog_eval_smul F_E_isHomogeneous, P.2, mul_zero]
      · rw [homogZeroAt_mk_iff (sliceF2_isHomogeneous i k), sliceF2, eval_bind₁_eq]
        have hv : (fun j => eval (tripleSegreVec P.1.rep Q.1.rep R.1.rep) (X (triIdx (i, j, k)))) =
            (P.1.rep i * R.1.rep k) • Q.1.rep := by
          ext j; simp only [eval_X, tripleSegreVec_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hv, homog_eval_smul F_E_isHomogeneous, Q.2, mul_zero]
      · rw [homogZeroAt_mk_iff (sliceF3_isHomogeneous i j), sliceF3, eval_bind₁_eq]
        have hv : (fun k => eval (tripleSegreVec P.1.rep Q.1.rep R.1.rep) (X (triIdx (i, j, k)))) =
            (P.1.rep i * Q.1.rep j) • R.1.rep := by
          ext k; simp only [eval_X, tripleSegreVec_apply, Pi.smul_apply, smul_eq_mul]
        rw [hv, homog_eval_smul F_E_isHomogeneous, R.2, mul_zero]
    · intro hs
      rcases Function.ne_iff.mp s.rep_nonzero with ⟨m₀, hm₀⟩
      set t₀ := triIdx.symm m₀
      set a := t₀.1; set b := t₀.2.1; set c := t₀.2.2
      have htabc : s.rep (triIdx (a, b, c)) ≠ 0 := by simpa [a, b, c, t₀] using hm₀
      let u : Fin 3 → ℂ := fun i => s.rep (triIdx (i, b, c)) / s.rep (triIdx (a, b, c))
      let v : Fin 3 → ℂ := fun j => s.rep (triIdx (a, j, c)) / s.rep (triIdx (a, b, c))
      let w : Fin 3 → ℂ := fun k => s.rep (triIdx (a, b, k)) / s.rep (triIdx (a, b, c))
      have hu_ne : u ≠ 0 := fun hz =>
        one_ne_zero (α := ℂ) (by simpa [u, div_self htabc] using congrFun hz a)
      have hv_ne : v ≠ 0 := fun hz =>
        one_ne_zero (α := ℂ) (by simpa [v, div_self htabc] using congrFun hz b)
      have hw_ne : w ≠ 0 := fun hz =>
        one_ne_zero (α := ℂ) (by simpa [w, div_self htabc] using congrFun hz c)
      have hP_mem : Projectivization.mk ℂ u hu_ne ∈ ECarrier := by
        rw [ECarrier, Set.mem_ofPred_eq, homogZeroAt_mk_iff F_E_isHomogeneous]
        have hslice := hs (sliceF1 b c) (Or.inl (Or.inl (Or.inr ⟨(b, c), rfl⟩)))
        rw [HomogZeroAt, sliceF1, eval_bind₁_eq] at hslice
        have hsmul : u = (s.rep (triIdx (a, b, c)))⁻¹ •
            (fun i => eval s.rep (X (triIdx (i, b, c)))) := by
          ext i; simp [u, div_eq_inv_mul]
        rw [hsmul, homog_eval_smul F_E_isHomogeneous, hslice, mul_zero]
      have hQ_mem : Projectivization.mk ℂ v hv_ne ∈ ECarrier := by
        rw [ECarrier, Set.mem_ofPred_eq, homogZeroAt_mk_iff F_E_isHomogeneous]
        have hslice := hs (sliceF2 a c) (Or.inl (Or.inr ⟨(a, c), rfl⟩))
        rw [HomogZeroAt, sliceF2, eval_bind₁_eq] at hslice
        have hsmul : v = (s.rep (triIdx (a, b, c)))⁻¹ •
            (fun j => eval s.rep (X (triIdx (a, j, c)))) := by
          ext j; simp [v, div_eq_inv_mul]
        rw [hsmul, homog_eval_smul F_E_isHomogeneous, hslice, mul_zero]
      have hR_mem : Projectivization.mk ℂ w hw_ne ∈ ECarrier := by
        rw [ECarrier, Set.mem_ofPred_eq, homogZeroAt_mk_iff F_E_isHomogeneous]
        have hslice := hs (sliceF3 a b) (Or.inr ⟨(a, b), rfl⟩)
        rw [HomogZeroAt, sliceF3, eval_bind₁_eq] at hslice
        have hsmul : w = (s.rep (triIdx (a, b, c)))⁻¹ •
            (fun k => eval s.rep (X (triIdx (a, b, k)))) := by
          ext k; simp [w, div_eq_inv_mul]
        rw [hsmul, homog_eval_smul F_E_isHomogeneous, hslice, mul_zero]
      refine ⟨⟨_, hP_mem⟩, ⟨_, hQ_mem⟩, ⟨_, hR_mem⟩, ?_⟩
      rw [tripleSegre_mk, ← Projectivization.mk_rep s, mk_eq_mk_iff_exists_ne_zero]
      refine ⟨s.rep (triIdx (a, b, c)), htabc, ?_⟩
      ext m
      obtain ⟨⟨i, j, k⟩, rfl⟩ := triIdx.surjective m
      simp only [Pi.smul_apply, smul_eq_mul, tripleSegreVec_apply]
      have hm1 := hs (segreMinor1 (i, j, k) (a, b, c))
        (Or.inl (Or.inl (Or.inl (Or.inl ⟨((i, j, k), (a, b, c)), rfl⟩))))
      have hm2 := hs (segreMinor2 (a, j, k) (a, b, c))
        (Or.inl (Or.inl (Or.inl (Or.inr ⟨((a, j, k), (a, b, c)), rfl⟩))))
      simp only [HomogZeroAt, segreMinor1, segreMinor2, map_sub, map_mul, eval_X] at hm1 hm2
      dsimp only [u, v, w]
      have h1 : s.rep (triIdx (i, j, k)) * s.rep (triIdx (a, b, c)) =
          s.rep (triIdx (a, j, k)) * s.rep (triIdx (i, b, c)) := sub_eq_zero.mp hm1
      have h2 : s.rep (triIdx (a, j, k)) * s.rep (triIdx (a, b, c)) =
          s.rep (triIdx (a, b, k)) * s.rep (triIdx (a, j, c)) := sub_eq_zero.mp hm2
      have hmul : s.rep (triIdx (i, j, k)) * s.rep (triIdx (a, b, c)) ^ 2 =
          s.rep (triIdx (i, b, c)) * s.rep (triIdx (a, j, c)) * s.rep (triIdx (a, b, k)) := by
        linear_combination s.rep (triIdx (a, b, c)) * h1 + s.rep (triIdx (i, b, c)) * h2
      field_simp [htabc]
      linear_combination -hmul

/-! #### Zariski-Irreducibility of `A = E × E × E` via 1D Slicing -/

lemma isZariskiClosed_preimage_tripleSegre1 (q r : ProjSpace 2) {Z : Set (ProjSpace 26)}
    (hZ : IsZariskiClosed Z) :
    IsZariskiClosed {p : ProjSpace 2 | tripleSegre p q r ∈ Z} := by
  rcases hZ with ⟨I, hI, rfl⟩
  let φ : Fin 27 → MvPolynomial (Fin 3) ℂ := fun m =>
    C (q.rep (triIdx.symm m).2.1 * r.rep (triIdx.symm m).2.2) * X (triIdx.symm m).1
  have hφ : ∀ m, (φ m).IsHomogeneous 1 := fun m => by
    have h := (isHomogeneous_C (Fin 3) (q.rep (triIdx.symm m).2.1 * r.rep (triIdx.symm m).2.2)).mul
      (isHomogeneous_X ℂ (triIdx.symm m).1)
    rwa [zero_add] at h
  refine ⟨MvPolynomial.bind₁ φ '' I, ?_, ?_⟩
  · rintro _ ⟨F, hFI, rfl⟩
    rcases hI F hFI with ⟨d, hd⟩
    exact ⟨d, by have h := isHomogeneous_bind₁ φ hφ F hd; rwa [one_mul] at h⟩
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine forall₂_congr (fun F hFI => ?_)
    rcases hI F hFI with ⟨d, hd⟩
    unfold tripleSegre
    rw [homogZeroAt_mk_iff hd, HomogZeroAt, eval_bind₁_eq]
    have hfun : (fun m => eval p.rep (φ m)) = tripleSegreVec p.rep q.rep r.rep := by
      ext m; simp [φ, tripleSegreVec]; ring
    rw [hfun]

lemma isZariskiClosed_preimage_tripleSegre2 (p r : ProjSpace 2) {Z : Set (ProjSpace 26)}
    (hZ : IsZariskiClosed Z) :
    IsZariskiClosed {q : ProjSpace 2 | tripleSegre p q r ∈ Z} := by
  rcases hZ with ⟨I, hI, rfl⟩
  let φ : Fin 27 → MvPolynomial (Fin 3) ℂ := fun m =>
    C (p.rep (triIdx.symm m).1 * r.rep (triIdx.symm m).2.2) * X (triIdx.symm m).2.1
  have hφ : ∀ m, (φ m).IsHomogeneous 1 := fun m => by
    have h := (isHomogeneous_C (Fin 3) (p.rep (triIdx.symm m).1 * r.rep (triIdx.symm m).2.2)).mul
      (isHomogeneous_X ℂ (triIdx.symm m).2.1)
    rwa [zero_add] at h
  refine ⟨MvPolynomial.bind₁ φ '' I, ?_, ?_⟩
  · rintro _ ⟨F, hFI, rfl⟩
    rcases hI F hFI with ⟨d, hd⟩
    exact ⟨d, by have h := isHomogeneous_bind₁ φ hφ F hd; rwa [one_mul] at h⟩
  · ext q
    simp only [Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine forall₂_congr (fun F hFI => ?_)
    rcases hI F hFI with ⟨d, hd⟩
    unfold tripleSegre
    rw [homogZeroAt_mk_iff hd, HomogZeroAt, eval_bind₁_eq]
    have hfun : (fun m => eval q.rep (φ m)) = tripleSegreVec p.rep q.rep r.rep := by
      ext m; simp [φ, tripleSegreVec]; ring
    rw [hfun]

lemma isZariskiClosed_preimage_tripleSegre3 (p q : ProjSpace 2) {Z : Set (ProjSpace 26)}
    (hZ : IsZariskiClosed Z) :
    IsZariskiClosed {r : ProjSpace 2 | tripleSegre p q r ∈ Z} := by
  rcases hZ with ⟨I, hI, rfl⟩
  let φ : Fin 27 → MvPolynomial (Fin 3) ℂ := fun m =>
    C (p.rep (triIdx.symm m).1 * q.rep (triIdx.symm m).2.1) * X (triIdx.symm m).2.2
  have hφ : ∀ m, (φ m).IsHomogeneous 1 := fun m => by
    have h := (isHomogeneous_C (Fin 3) (p.rep (triIdx.symm m).1 * q.rep (triIdx.symm m).2.1)).mul
      (isHomogeneous_X ℂ (triIdx.symm m).2.2)
    rwa [zero_add] at h
  refine ⟨MvPolynomial.bind₁ φ '' I, ?_, ?_⟩
  · rintro _ ⟨F, hFI, rfl⟩
    rcases hI F hFI with ⟨d, hd⟩
    exact ⟨d, by have h := isHomogeneous_bind₁ φ hφ F hd; rwa [one_mul] at h⟩
  · ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine forall₂_congr (fun F hFI => ?_)
    rcases hI F hFI with ⟨d, hd⟩
    unfold tripleSegre
    rw [homogZeroAt_mk_iff hd, HomogZeroAt, eval_bind₁_eq]
    have hfun : (fun m => eval r.rep (φ m)) = tripleSegreVec p.rep q.rep r.rep := by
      ext m; simp [φ, tripleSegreVec]
    rw [hfun]

lemma isZariskiIrreducible_A : IsZariskiIrreducible ACarrier := by
  refine ⟨⟨tripleSegre ePointO.1 ePointO.1 ePointO.1, ePointO, ePointO, ePointO, rfl⟩, ?_⟩
  intro Z₁ Z₂ hZ₁ hZ₂ hsub
  have hstep3 : ∀ (P Q : ECarrier),
      (∀ R : ECarrier, tripleSegre P.1 Q.1 R.1 ∈ Z₁) ∨
      (∀ R : ECarrier, tripleSegre P.1 Q.1 R.1 ∈ Z₂) := by
    intro P Q
    have hE := isZariskiIrreducible_E.2
      {r | tripleSegre P.1 Q.1 r ∈ Z₁}
      {r | tripleSegre P.1 Q.1 r ∈ Z₂}
      (isZariskiClosed_preimage_tripleSegre3 P.1 Q.1 hZ₁)
      (isZariskiClosed_preimage_tripleSegre3 P.1 Q.1 hZ₂)
      (fun r hr => hsub ⟨P, Q, ⟨r, hr⟩, rfl⟩)
    exact hE.imp (fun h R => h R.2) (fun h R => h R.2)
  have hstep2 : ∀ (P : ECarrier),
      (∀ Q R : ECarrier, tripleSegre P.1 Q.1 R.1 ∈ Z₁) ∨
      (∀ Q R : ECarrier, tripleSegre P.1 Q.1 R.1 ∈ Z₂) := by
    intro P
    let W₁ : Set (ProjSpace 2) := ⋂ R : ECarrier, {q | tripleSegre P.1 q R.1 ∈ Z₁}
    let W₂ : Set (ProjSpace 2) := ⋂ R : ECarrier, {q | tripleSegre P.1 q R.1 ∈ Z₂}
    have hW₁ : IsZariskiClosed W₁ :=
      isZariskiClosed_sInter _ (fun R => isZariskiClosed_preimage_tripleSegre2 P.1 R.1 hZ₁)
    have hW₂ : IsZariskiClosed W₂ :=
      isZariskiClosed_sInter _ (fun R => isZariskiClosed_preimage_tripleSegre2 P.1 R.1 hZ₂)
    have hE := isZariskiIrreducible_E.2 W₁ W₂ hW₁ hW₂ (fun q hq => by
      rcases hstep3 P ⟨q, hq⟩ with h1 | h2
      · exact Or.inl (Set.mem_iInter.mpr h1)
      · exact Or.inr (Set.mem_iInter.mpr h2))
    exact hE.imp (fun h Q R => Set.mem_iInter.mp (h Q.2) R)
      (fun h Q R => Set.mem_iInter.mp (h Q.2) R)
  let V₁ : Set (ProjSpace 2) := ⋂ p : ECarrier × ECarrier, {x | tripleSegre x p.1.1 p.2.1 ∈ Z₁}
  let V₂ : Set (ProjSpace 2) := ⋂ p : ECarrier × ECarrier, {x | tripleSegre x p.1.1 p.2.1 ∈ Z₂}
  have hV₁ : IsZariskiClosed V₁ :=
    isZariskiClosed_sInter _ (fun p => isZariskiClosed_preimage_tripleSegre1 p.1.1 p.2.1 hZ₁)
  have hV₂ : IsZariskiClosed V₂ :=
    isZariskiClosed_sInter _ (fun p => isZariskiClosed_preimage_tripleSegre1 p.1.1 p.2.1 hZ₂)
  have hE := isZariskiIrreducible_E.2 V₁ V₂ hV₁ hV₂ (fun x hx => by
    rcases hstep2 ⟨x, hx⟩ with h1 | h2
    · exact Or.inl (Set.mem_iInter.mpr (fun p => h1 p.1 p.2))
    · exact Or.inr (Set.mem_iInter.mpr (fun p => h2 p.1 p.2)))
  rcases hE with h1 | h2
  · left; rintro _ ⟨P, Q, R, rfl⟩; exact Set.mem_iInter.mp (h1 P.2) (Q, R)
  · right; rintro _ ⟨P, Q, R, rfl⟩; exact Set.mem_iInter.mp (h2 P.2) (Q, R)

/-! #### Chart Coordinate Infrastructure & Smoothness of `A` (reused for `C`!) -/

/-- Inverse of `m.succAbove` on `t ≠ m` in `Fin 27`. -/
def unsucc27 (m t : Fin 27) : Fin 26 :=
  if h : t.1 < m.1 then ⟨t.1, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ m.2)⟩
  else ⟨t.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.le_of_lt_succ t.2) 1)
    (Nat.lt_succ_self 25)⟩

lemma succAbove_unsucc27 {m t : Fin 27} (htm : t ≠ m) : m.succAbove (unsucc27 m t) = t := by
  unfold unsucc27
  split_ifs with h
  · apply Fin.ext
    have hlt : (⟨t.1, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ m.2)⟩ : Fin 26).castSucc < m := h
    rw [Fin.succAbove_of_castSucc_lt m _ hlt]
    rfl
  · have hmt : m.1 < t.1 := lt_of_le_of_ne (not_lt.mp h) (fun heq => htm (Fin.ext heq.symm))
    apply Fin.ext
    have hle : m ≤ (⟨t.1 - 1, Nat.lt_of_le_of_lt
        (Nat.sub_le_sub_right (Nat.le_of_lt_succ t.2) 1)
          (Nat.lt_succ_self 25)⟩ : Fin 26).castSucc := by
      change m.1 ≤ t.1 - 1; omega
    rw [Fin.succAbove_of_le_castSucc m _ hle]
    dsimp; omega

lemma unsucc27_inj {m t₁ t₂ : Fin 27} (h₁ : t₁ ≠ m) (h₂ : t₂ ≠ m)
    (heq : unsucc27 m t₁ = unsucc27 m t₂) : t₁ = t₂ := by
  rw [← succAbove_unsucc27 h₁, ← succAbove_unsucc27 h₂, heq]

lemma insertNth_eq_unsucc27 (m : Fin 27) (y : Fin 26 → ℂ) (t : Fin 27) :
    Fin.insertNth (α := fun _ => ℂ) m (1 : ℂ) y t =
      if t = m then 1 else y (unsucc27 m t) := by
  split_ifs with h
  · rw [h]; exact Fin.insertNth_apply_same (α := fun _ => ℂ) m (1 : ℂ) y
  · conv_lhs => rw [← succAbove_unsucc27 h]
    exact Fin.insertNth_apply_succAbove (α := fun _ => ℂ) m (1 : ℂ) y (unsucc27 m t)

/-- Pullback of a polynomial `f` along a variable map `φ : Fin k → Fin N`. -/
noncomputable def renamePoly {k N : ℕ} (φ : Fin k → Fin N) (f : MvPolynomial (Fin k) ℂ) :
    MvPolynomial (Fin N) ℂ :=
  MvPolynomial.bind₁ (fun r => MvPolynomial.X (φ r)) f

lemma eval_renamePoly {k N : ℕ} (φ : Fin k → Fin N) (f : MvPolynomial (Fin k) ℂ)
    (y : Fin N → ℂ) :
    MvPolynomial.eval y (renamePoly φ f) = MvPolynomial.eval (fun r => y (φ r)) f := by
  unfold renamePoly
  rw [eval_bind₁_eq]
  simp

lemma polyDiff_renamePoly {k N : ℕ} (φ : Fin k → Fin N) (f : MvPolynomial (Fin k) ℂ)
    (x v : Fin N → ℂ) :
    polyDiff x (renamePoly φ f) v = polyDiff (fun r => x (φ r)) f (fun r => v (φ r)) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [renamePoly, polyDiff_C]
  | add f₁ f₂ h₁ h₂ =>
    simp only [renamePoly, map_add, polyDiff_add, LinearMap.add_apply]
    rw [← renamePoly, ← renamePoly, h₁, h₂]
  | mul_X f₁ r h₁ =>
    have hmul : renamePoly φ (f₁ * X r) = renamePoly φ f₁ * X (φ r) := by
      simp [renamePoly]
    rw [hmul, polyDiff_mul, polyDiff_mul, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      polyDiff_X, polyDiff_X, LinearMap.proj_apply, LinearMap.proj_apply,
      eval_renamePoly, eval_X, eval_X, h₁]

/-- General block-triangular Jacobian surjectivity lemma: 20 graph equations
`X (depIdx k) - p_k(axis)`
plus `r` axis equations `q_s(axis)` have surjective Jacobian whenever `q` has surjective Jacobian
on the 6 axis coordinates! -/
lemma polyJacobian_surj_of_block_triangular {r : ℕ}
    (axIdx : Fin 6 → Fin 26) (depIdx : Fin 20 → Fin 26)
    (hax_inj : Function.Injective axIdx) (hdep_inj : Function.Injective depIdx)
    (hdisj : ∀ i j, axIdx i ≠ depIdx j)
    (p : Fin 20 → MvPolynomial (Fin 6) ℂ) (q : Fin r → MvPolynomial (Fin 6) ℂ)
    (x : Fin 26 → ℂ) (hq_surj : Function.Surjective (polyJacobian (fun i => x (axIdx i)) q)) :
    Function.Surjective (polyJacobian x (fun k : Fin (20 + r) =>
      if h : k.1 < 20 then X (depIdx ⟨k.1, h⟩) - renamePoly axIdx (p ⟨k.1, h⟩)
      else renamePoly axIdx (q ⟨k.1 - 20, Nat.sub_lt_left_of_lt_add (not_lt.mp h) k.2⟩))) := by
  classical
  intro b
  rcases hq_surj (fun s => b ⟨20 + s.1, Nat.add_lt_add_left s.2 20⟩) with ⟨w, hw⟩
  let v : Fin 26 → ℂ := fun idx =>
    if h1 : ∃ i : Fin 6, axIdx i = idx then w (Classical.choose h1)
    else if h2 : ∃ k : Fin 20, depIdx k = idx then
      b ⟨(Classical.choose h2).1, lt_of_lt_of_le (Classical.choose h2).2 (Nat.le_add_right 20 r)⟩ +
        polyDiff (fun i => x (axIdx i)) (p (Classical.choose h2)) w
    else 0
  have hv_ax : ∀ i : Fin 6, v (axIdx i) = w i := by
    intro i
    have hex : ∃ i' : Fin 6, axIdx i' = axIdx i := ⟨i, rfl⟩
    simp only [v, dif_pos hex]
    exact congrArg w (hax_inj (Classical.choose_spec hex))
  have hv_dep : ∀ k : Fin 20, v (depIdx k) =
      b ⟨k.1, lt_of_lt_of_le k.2 (Nat.le_add_right 20 r)⟩ +
        polyDiff (fun i => x (axIdx i)) (p k) w := by
    intro k
    have hno : ¬ ∃ i : Fin 6, axIdx i = depIdx k := fun ⟨i, hi⟩ => hdisj i k hi
    have hex : ∃ k' : Fin 20, depIdx k' = depIdx k := ⟨k, rfl⟩
    simp only [v, dif_neg hno, dif_pos hex]
    have hck : Classical.choose hex = k := hdep_inj (Classical.choose_spec hex)
    rw [hck]
  refine ⟨v, ?_⟩
  ext j
  simp only [polyJacobian, LinearMap.pi_apply]
  split_ifs with hj
  · rw [polyDiff_sub, LinearMap.sub_apply, polyDiff_X, LinearMap.proj_apply, polyDiff_renamePoly,
      hv_dep ⟨j.1, hj⟩]
    have hvw : (fun i => v (axIdx i)) = w := funext hv_ax
    rw [hvw]
    ring
  · rw [polyDiff_renamePoly]
    have hvw : (fun i => v (axIdx i)) = w := funext hv_ax
    rw [hvw]
    have hws := congrFun hw ⟨j.1 - 20, Nat.sub_lt_left_of_lt_add (not_lt.mp hj) j.2⟩
    simp only [polyJacobian, LinearMap.pi_apply] at hws
    rw [hws]
    congr 1; apply Fin.ext; dsimp; omega

/-- Smoothness of `E` in every standard affine chart `a : Fin 3`. -/
lemma smooth_E_chart (a : Fin 3) (u : Fin 2 → ℂ)
    (hu : MvPolynomial.eval u (dehomog a F_E) = 0) :
    ∃ du : Fin 2 → ℂ, polyDiff u (dehomog a F_E) du = 1 := by
  have hex : ∃ j : Fin 2, MvPolynomial.eval u (MvPolynomial.pderiv j (dehomog a F_E)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    fin_cases a
    · -- Chart X = 1: dehomog 0 F_E = X 0 ^ 2 * X 1 - 1 + X 1 ^ 2
      have hde : dehomog (0 : Fin 3) F_E = X 0 ^ 2 * X 1 - 1 + X 1 ^ 2 := by
        simp [dehomog, F_E, Fin.cons]; rfl
      change eval u (dehomog (0 : Fin 3) F_E) = 0 at hu
      change eval u (pderiv 0 (dehomog (0 : Fin 3) F_E)) = 0 at h0
      change eval u (pderiv 1 (dehomog (0 : Fin 3) F_E)) = 0 at h1
      rw [hde] at hu h0 h1
      simp only [map_add, map_sub, map_mul, map_pow, map_one, eval_X,
        pderiv_mul, pderiv_pow, pderiv_one, pderiv_X_self] at hu h0 h1
      norm_num at h0 h1
      have hdz : u 0 ^ 2 + 2 * u 1 = 0 := by linear_combination h1
      rcases h0 with hu0 | hu1
      · rw [hu0] at hdz hu
        have hu1' : u 1 = 0 := by linear_combination (1 / 2 : ℂ) * hdz
        rw [hu1'] at hu; norm_num at hu
      · rw [hu1] at hu; norm_num at hu
    · -- Chart Y = 1: dehomog 1 F_E = X 1 - X 0 ^ 3 + X 0 * X 1 ^ 2
      have hde : dehomog (1 : Fin 3) F_E = X 1 - X 0 ^ 3 + X 0 * X 1 ^ 2 := by
        simp [dehomog, F_E, Fin.insertNth, Fin.succAboveCases]
      change eval u (dehomog (1 : Fin 3) F_E) = 0 at hu
      change eval u (pderiv 0 (dehomog (1 : Fin 3) F_E)) = 0 at h0
      change eval u (pderiv 1 (dehomog (1 : Fin 3) F_E)) = 0 at h1
      rw [hde] at hu h0 h1
      simp only [map_add, map_sub, map_mul, map_pow, eval_X,
        pderiv_mul, pderiv_pow, pderiv_X_self] at hu h0 h1
      norm_num at h0 h1
      have hdx : -3 * u 0 ^ 2 + u 1 ^ 2 = 0 := by linear_combination h0
      have hdz : 1 + 2 * u 0 * u 1 = 0 := by linear_combination h1
      have h12 : 12 * u 0 ^ 4 = 1 := by
        linear_combination -4 * u 0 ^ 2 * hdx - (1 - 2 * u 0 * u 1) * hdz
      have h34 : 4 * u 0 ^ 6 = 3 * u 0 ^ 2 := by
        have hstep : 2 * u 0 ^ 3 - u 1 = 0 := by
          linear_combination -2 * hu + u 1 * hdz
        linear_combination (2 * u 0 ^ 3 + u 1) * hstep + hdx
      have hcontr : u 0 ^ 2 = 0 := by
        linear_combination (1 / 8 : ℂ) * u 0 ^ 2 * h12 - (3 / 8 : ℂ) * h34
      have hu0 : u 0 = 0 := (pow_eq_zero_iff (by norm_num)).mp hcontr
      rw [hu0] at h12; norm_num at h12
    · -- Chart Z = 1: dehomog 2 F_E = X 1 ^ 2 - X 0 ^ 3 + X 0
      have hde : dehomog (2 : Fin 3) F_E = X 1 ^ 2 - X 0 ^ 3 + X 0 := by
        simp [dehomog, F_E, Fin.insertNth, Fin.succAboveCases]
      change eval u (dehomog (2 : Fin 3) F_E) = 0 at hu
      change eval u (pderiv 0 (dehomog (2 : Fin 3) F_E)) = 0 at h0
      change eval u (pderiv 1 (dehomog (2 : Fin 3) F_E)) = 0 at h1
      rw [hde] at hu h0 h1
      simp only [map_add, map_sub, map_pow, eval_X, pderiv_pow, pderiv_X_self] at hu h0 h1
      norm_num at h0 h1
      have hdx : -3 * u 0 ^ 2 + 1 = 0 := by linear_combination h0
      rw [h1] at hu
      have hfac : u 0 * (u 0 ^ 2 - 1) = 0 := by linear_combination -hu
      rcases mul_eq_zero.mp hfac with hu0 | hu2
      · rw [hu0] at hdx; norm_num at hdx
      · have : (2 : ℂ) = 0 := by linear_combination -hdx - 3 * hu2
        norm_num at this
  rcases hex with ⟨j, hj⟩
  refine ⟨fun k => if k = j then (eval u (pderiv j (dehomog a F_E)))⁻¹ else 0, ?_⟩
  fin_cases j <;> (simp [polyDiff]; exact mul_inv_cancel₀ hj)

/-- The 6 axis coordinate indices in chart `m = triIdx (a, b, c)`:
`0, 1` for factor 1 (`u`), `2, 3` for factor 2 (`v`), `4, 5` for factor 3 (`w`). -/
def axisTriple (a b c : Fin 3) : Fin 6 → Fin 3 × Fin 3 × Fin 3
  | 0 => (a.succAbove 0, b, c)
  | 1 => (a.succAbove 1, b, c)
  | 2 => (a, b.succAbove 0, c)
  | 3 => (a, b.succAbove 1, c)
  | 4 => (a, b, c.succAbove 0)
  | 5 => (a, b, c.succAbove 1)

def axisIdx (a b c : Fin 3) (i : Fin 6) : Fin 26 :=
  unsucc27 (triIdx (a, b, c)) (triIdx (axisTriple a b c i))

/-- The 20 dependent coordinate triples in chart `m = triIdx (a, b, c)` (at least 2 coords differ
from `(a, b, c)`). -/
def depTriple (a b c : Fin 3) (n : Fin 20) : Fin 3 × Fin 3 × Fin 3 :=
  if h1 : n.1 < 4 then
    (a.succAbove ⟨n.1 / 2, Nat.div_lt_of_lt_mul h1⟩,
     b.succAbove ⟨n.1 % 2, Nat.mod_lt n.1 (Nat.zero_lt_succ 1)⟩, c)
  else if h2 : n.1 < 8 then
    (a.succAbove ⟨(n.1 - 4) / 2,
      Nat.div_lt_of_lt_mul (Nat.sub_lt_left_of_lt_add (not_lt.mp h1) h2)⟩,
     b, c.succAbove ⟨(n.1 - 4) % 2, Nat.mod_lt _ (Nat.zero_lt_succ 1)⟩)
  else if h3 : n.1 < 12 then
    (a,
     b.succAbove ⟨(n.1 - 8) / 2,
      Nat.div_lt_of_lt_mul (Nat.sub_lt_left_of_lt_add (not_lt.mp h2) h3)⟩,
     c.succAbove ⟨(n.1 - 8) % 2, Nat.mod_lt _ (Nat.zero_lt_succ 1)⟩)
  else
    (a.succAbove ⟨(n.1 - 12) / 4,
       Nat.div_lt_of_lt_mul (Nat.sub_lt_left_of_lt_add (not_lt.mp h3) n.2)⟩,
     b.succAbove ⟨((n.1 - 12) % 4) / 2,
       Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.zero_lt_succ 3))⟩,
     c.succAbove ⟨(n.1 - 12) % 2, Nat.mod_lt _ (Nat.zero_lt_succ 1)⟩)

def depIdx (a b c : Fin 3) (k : Fin 20) : Fin 26 :=
  unsucc27 (triIdx (a, b, c)) (triIdx (depTriple a b c k))

lemma axisTriple_ne (a b c : Fin 3) (i : Fin 6) : axisTriple a b c i ≠ (a, b, c) := by
  fin_cases i <;> intro h
  · exact Fin.succAbove_ne a 0 (congrArg Prod.fst h)
  · exact Fin.succAbove_ne a 1 (congrArg Prod.fst h)
  · exact Fin.succAbove_ne b 0 (congrArg (fun t => t.2.1) h)
  · exact Fin.succAbove_ne b 1 (congrArg (fun t => t.2.1) h)
  · exact Fin.succAbove_ne c 0 (congrArg (fun t => t.2.2) h)
  · exact Fin.succAbove_ne c 1 (congrArg (fun t => t.2.2) h)

lemma depTriple_ne (a b c : Fin 3) (k : Fin 20) : depTriple a b c k ≠ (a, b, c) := by
  unfold depTriple
  split_ifs <;> intro h
  · exact Fin.succAbove_ne a _ (congrArg Prod.fst h)
  · exact Fin.succAbove_ne a _ (congrArg Prod.fst h)
  · exact Fin.succAbove_ne b _ (congrArg (fun t => t.2.1) h)
  · exact Fin.succAbove_ne a _ (congrArg Prod.fst h)

lemma axisTriple_ne_depTriple (a b c : Fin 3) (i : Fin 6) (k : Fin 20) :
    axisTriple a b c i ≠ depTriple a b c k := by
  unfold depTriple
  split_ifs <;> fin_cases i <;> intro h
  · exact Fin.succAbove_ne b _ (congrArg (fun t => t.2.1) h).symm
  · exact Fin.succAbove_ne b _ (congrArg (fun t => t.2.1) h).symm
  · exact Fin.succAbove_ne a _ (congrArg Prod.fst h).symm
  · exact Fin.succAbove_ne a _ (congrArg Prod.fst h).symm
  · exact Fin.succAbove_ne a _ (congrArg Prod.fst h).symm
  · exact Fin.succAbove_ne a _ (congrArg Prod.fst h).symm
  · exact Fin.succAbove_ne c _ (congrArg (fun t => t.2.2) h).symm
  · exact Fin.succAbove_ne c _ (congrArg (fun t => t.2.2) h).symm
  · exact Fin.succAbove_ne a _ (congrArg Prod.fst h).symm
  · exact Fin.succAbove_ne a _ (congrArg Prod.fst h).symm
  · exact Fin.succAbove_ne a _ (congrArg Prod.fst h).symm
  · exact Fin.succAbove_ne a _ (congrArg Prod.fst h).symm
  · exact Fin.succAbove_ne b _ (congrArg (fun t => t.2.1) h).symm
  · exact Fin.succAbove_ne b _ (congrArg (fun t => t.2.1) h).symm
  · exact Fin.succAbove_ne c _ (congrArg (fun t => t.2.2) h).symm
  · exact Fin.succAbove_ne c _ (congrArg (fun t => t.2.2) h).symm
  · exact Fin.succAbove_ne b _ (congrArg (fun t => t.2.1) h).symm
  · exact Fin.succAbove_ne b _ (congrArg (fun t => t.2.1) h).symm
  · exact Fin.succAbove_ne b _ (congrArg (fun t => t.2.1) h).symm
  · exact Fin.succAbove_ne b _ (congrArg (fun t => t.2.1) h).symm
  · exact Fin.succAbove_ne a _ (congrArg Prod.fst h).symm
  · exact Fin.succAbove_ne a _ (congrArg Prod.fst h).symm
  · exact Fin.succAbove_ne a _ (congrArg Prod.fst h).symm
  · exact Fin.succAbove_ne a _ (congrArg Prod.fst h).symm

lemma axisIdx_inj (a b c : Fin 3) : Function.Injective (axisIdx a b c) := by
  intro i₁ i₂ heq
  have ht := triIdx.injective (unsucc27_inj
    (fun h => axisTriple_ne a b c i₁ (triIdx.injective h))
    (fun h => axisTriple_ne a b c i₂ (triIdx.injective h)) heq)
  fin_cases i₁ <;> fin_cases i₂ <;> simp only [axisTriple] at ht <;> try rfl
  all_goals first
    | exact absurd (congrArg Prod.fst ht) (Fin.succAbove_ne a _)
    | exact absurd (congrArg Prod.fst ht).symm (Fin.succAbove_ne a _)
    | exact absurd (congrArg (fun t => t.2.1) ht) (Fin.succAbove_ne b _)
    | exact absurd (congrArg (fun t => t.2.1) ht).symm (Fin.succAbove_ne b _)
    | exact absurd (congrArg (fun t => t.2.2) ht) (Fin.succAbove_ne c _)
    | exact absurd (congrArg (fun t => t.2.2) ht).symm (Fin.succAbove_ne c _)
    | exact absurd (Fin.succAbove_right_injective (congrArg Prod.fst ht)) (by decide)
    | exact absurd (Fin.succAbove_right_injective (congrArg (fun t => t.2.1) ht)) (by decide)
    | exact absurd (Fin.succAbove_right_injective (congrArg (fun t => t.2.2) ht)) (by decide)

lemma depIdx_inj (a b c : Fin 3) : Function.Injective (depIdx a b c) := by
  intro k₁ k₂ heq
  have ht := triIdx.injective (unsucc27_inj
    (fun h => depTriple_ne a b c k₁ (triIdx.injective h))
    (fun h => depTriple_ne a b c k₂ (triIdx.injective h)) heq)
  unfold depTriple at ht
  split_ifs at ht with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  · have ha := Fin.succAbove_right_injective (congrArg Prod.fst ht)
    have hb := Fin.succAbove_right_injective (congrArg (fun t => t.2.1) ht)
    have ha' := congrArg Fin.val ha; have hb' := congrArg Fin.val hb
    apply Fin.ext; dsimp at ha' hb'; omega
  · exact absurd (congrArg (fun t => t.2.1) ht) (Fin.succAbove_ne b _)
  · exact absurd (congrArg Prod.fst ht) (Fin.succAbove_ne a _)
  · exact absurd (congrArg (fun t => t.2.2) ht).symm (Fin.succAbove_ne c _)
  · exact absurd (congrArg (fun t => t.2.1) ht).symm (Fin.succAbove_ne b _)
  · have ha := Fin.succAbove_right_injective (congrArg Prod.fst ht)
    have hc := Fin.succAbove_right_injective (congrArg (fun t => t.2.2) ht)
    have ha' := congrArg Fin.val ha; have hc' := congrArg Fin.val hc
    apply Fin.ext; dsimp at ha' hc'; omega
  · exact absurd (congrArg Prod.fst ht) (Fin.succAbove_ne a _)
  · exact absurd (congrArg (fun t => t.2.1) ht).symm (Fin.succAbove_ne b _)
  · exact absurd (congrArg Prod.fst ht).symm (Fin.succAbove_ne a _)
  · exact absurd (congrArg Prod.fst ht).symm (Fin.succAbove_ne a _)
  · have hb := Fin.succAbove_right_injective (congrArg (fun t => t.2.1) ht)
    have hc := Fin.succAbove_right_injective (congrArg (fun t => t.2.2) ht)
    have hb' := congrArg Fin.val hb; have hc' := congrArg Fin.val hc
    apply Fin.ext; dsimp at hb' hc'; omega
  · exact absurd (congrArg Prod.fst ht).symm (Fin.succAbove_ne a _)
  · exact absurd (congrArg (fun t => t.2.2) ht) (Fin.succAbove_ne c _)
  · exact absurd (congrArg (fun t => t.2.1) ht) (Fin.succAbove_ne b _)
  · exact absurd (congrArg Prod.fst ht) (Fin.succAbove_ne a _)
  · have ha := Fin.succAbove_right_injective (congrArg Prod.fst ht)
    have hb := Fin.succAbove_right_injective (congrArg (fun t => t.2.1) ht)
    have hc := Fin.succAbove_right_injective (congrArg (fun t => t.2.2) ht)
    have ha' := congrArg Fin.val ha
    have hb' := congrArg Fin.val hb
    have hc' := congrArg Fin.val hc
    apply Fin.ext; dsimp at ha' hb' hc'; omega

lemma axisIdx_ne_depIdx (a b c : Fin 3) (i : Fin 6) (k : Fin 20) :
    axisIdx a b c i ≠ depIdx a b c k := fun heq =>
  axisTriple_ne_depTriple a b c i k (triIdx.injective (unsucc27_inj
    (fun h => axisTriple_ne a b c i (triIdx.injective h))
    (fun h => depTriple_ne a b c k (triIdx.injective h)) heq))

/-- Axis polynomial in `Fin 6` for a single coordinate `i` of factor `s` (`0, 1, 2`). -/
noncomputable def factorCoordPoly (base : Fin 3) (offset : ℕ) (h4 : offset + 2 ≤ 6)
    (i : Fin 3) : MvPolynomial (Fin 6) ℂ :=
  if i = base then 1
  else if hlt : i.1 < base.1 then
    X ⟨offset + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left
      (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ base.2)) offset) h4⟩
  else
    X ⟨offset + (i.1 - 1), Nat.lt_of_lt_of_le (Nat.add_lt_add_left
      (Nat.lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.le_of_lt_succ i.2) 1) (Nat.lt_succ_self 1))
      offset) h4⟩

lemma eval_factorCoordPoly_u (a b c : Fin 3) (y : Fin 26 → ℂ) (i : Fin 3) :
    MvPolynomial.eval (fun r => y (axisIdx a b c r)) (factorCoordPoly a 0 (by decide) i) =
      Fin.insertNth (α := fun _ => ℂ) (triIdx (a, b, c)) (1 : ℂ) y (triIdx (i, b, c)) := by
  rw [insertNth_eq_unsucc27]
  unfold factorCoordPoly
  fin_cases a <;> fin_cases i <;> simp [axisIdx, axisTriple, Fin.succAbove]

lemma eval_factorCoordPoly_v (a b c : Fin 3) (y : Fin 26 → ℂ) (j : Fin 3) :
    MvPolynomial.eval (fun r => y (axisIdx a b c r)) (factorCoordPoly b 2 (by decide) j) =
      Fin.insertNth (α := fun _ => ℂ) (triIdx (a, b, c)) (1 : ℂ) y (triIdx (a, j, c)) := by
  rw [insertNth_eq_unsucc27]
  unfold factorCoordPoly
  fin_cases b <;> fin_cases j <;> simp [axisIdx, axisTriple, Fin.succAbove]

lemma eval_factorCoordPoly_w (a b c : Fin 3) (y : Fin 26 → ℂ) (k : Fin 3) :
    MvPolynomial.eval (fun r => y (axisIdx a b c r)) (factorCoordPoly c 4 (by decide) k) =
      Fin.insertNth (α := fun _ => ℂ) (triIdx (a, b, c)) (1 : ℂ) y (triIdx (a, b, k)) := by
  rw [insertNth_eq_unsucc27]
  unfold factorCoordPoly
  fin_cases c <;> fin_cases k <;> simp [axisIdx, axisTriple, Fin.succAbove]

/-- The 20 Segre graph polynomials `p_k(axis)` with `X (depIdx k) = p_k(axis)` on `ℙ²×ℙ²×ℙ²`. -/
noncomputable def segreGraphPoly (a b c : Fin 3) (k : Fin 20) : MvPolynomial (Fin 6) ℂ :=
  let t := depTriple a b c k
  factorCoordPoly a 0
    (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 2)))) t.1 *
    factorCoordPoly b 2 (Nat.le_succ_of_le (Nat.le_succ 4)) t.2.1 *
    factorCoordPoly c 4 (Nat.le_refl 6) t.2.2

/-- Every triple `(i, j, k)` with at least two coordinates differing from `(a, b, c)` is a
`depTriple a b c n`. -/
lemma exists_depTriple_of_two_ne (a b c i j k : Fin 3)
    (h : (i ≠ a ∧ j ≠ b) ∨ (i ≠ a ∧ k ≠ c) ∨ (j ≠ b ∧ k ≠ c)) :
    ∃ n : Fin 20, depTriple a b c n = (i, j, k) := by
  have hsu : ∀ (base idx : Fin 3), idx ≠ base → ∃ r : Fin 2, base.succAbove r = idx := by
    intro base idx hne
    fin_cases base <;> fin_cases idx
    all_goals first | exact absurd rfl hne | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
  by_cases hi : i = a
  · subst hi
    have hjb : j ≠ b := by tauto
    have hkc : k ≠ c := by tauto
    rcases hsu b j hjb with ⟨r₁, hr₁⟩
    rcases hsu c k hkc with ⟨r₂, hr₂⟩
    refine ⟨⟨8 + 2 * r₁.1 + r₂.1, by omega⟩, ?_⟩
    simp only [depTriple, show ¬ 8 + 2 * r₁.1 + r₂.1 < 4 by omega,
      show ¬ 8 + 2 * r₁.1 + r₂.1 < 8 by omega,
      show 8 + 2 * r₁.1 + r₂.1 < 12 by omega, ↓reduceDIte]
    have hq : (⟨(8 + 2 * r₁.1 + r₂.1 - 8) / 2, by omega⟩ : Fin 2) = r₁ := by
      apply Fin.ext; dsimp; omega
    have hr : (⟨(8 + 2 * r₁.1 + r₂.1 - 8) % 2, by omega⟩ : Fin 2) = r₂ := by
      apply Fin.ext; dsimp; omega
    rw [hq, hr, hr₁, hr₂]
  · by_cases hj : j = b
    · subst hj
      have hkc : k ≠ c := by tauto
      rcases hsu a i hi with ⟨r₁, hr₁⟩
      rcases hsu c k hkc with ⟨r₂, hr₂⟩
      refine ⟨⟨4 + 2 * r₁.1 + r₂.1, by omega⟩, ?_⟩
      simp only [depTriple, show ¬ 4 + 2 * r₁.1 + r₂.1 < 4 by omega,
        show 4 + 2 * r₁.1 + r₂.1 < 8 by omega, ↓reduceDIte]
      have hq : (⟨(4 + 2 * r₁.1 + r₂.1 - 4) / 2, by omega⟩ : Fin 2) = r₁ := by
        apply Fin.ext; dsimp; omega
      have hr : (⟨(4 + 2 * r₁.1 + r₂.1 - 4) % 2, by omega⟩ : Fin 2) = r₂ := by
        apply Fin.ext; dsimp; omega
      rw [hq, hr, hr₁, hr₂]
    · by_cases hk : k = c
      · subst hk
        rcases hsu a i hi with ⟨r₁, hr₁⟩
        rcases hsu b j hj with ⟨r₂, hr₂⟩
        refine ⟨⟨2 * r₁.1 + r₂.1, by omega⟩, ?_⟩
        simp only [depTriple, show 2 * r₁.1 + r₂.1 < 4 by omega, ↓reduceDIte]
        have hq : (⟨(2 * r₁.1 + r₂.1) / 2, by omega⟩ : Fin 2) = r₁ := by
          apply Fin.ext; dsimp; omega
        have hr : (⟨(2 * r₁.1 + r₂.1) % 2, by omega⟩ : Fin 2) = r₂ := by
          apply Fin.ext; dsimp; omega
        rw [hq, hr, hr₁, hr₂]
      · rcases hsu a i hi with ⟨r₁, hr₁⟩
        rcases hsu b j hj with ⟨r₂, hr₂⟩
        rcases hsu c k hk with ⟨r₃, hr₃⟩
        refine ⟨⟨12 + 4 * r₁.1 + 2 * r₂.1 + r₃.1, by omega⟩, ?_⟩
        simp only [depTriple, show ¬ 12 + 4 * r₁.1 + 2 * r₂.1 + r₃.1 < 4 by omega,
          show ¬ 12 + 4 * r₁.1 + 2 * r₂.1 + r₃.1 < 8 by omega,
          show ¬ 12 + 4 * r₁.1 + 2 * r₂.1 + r₃.1 < 12 by omega, ↓reduceDIte]
        have hq1 : (⟨(12 + 4 * r₁.1 + 2 * r₂.1 + r₃.1 - 12) / 4, by omega⟩ : Fin 2) = r₁ := by
          apply Fin.ext; dsimp; omega
        have hq2 : (⟨((12 + 4 * r₁.1 + 2 * r₂.1 + r₃.1 - 12) % 4) / 2, by omega⟩ : Fin 2) = r₂ := by
          apply Fin.ext; dsimp; omega
        have hq3 : (⟨(12 + 4 * r₁.1 + 2 * r₂.1 + r₃.1 - 12) % 2, by omega⟩ : Fin 2) = r₃ := by
          apply Fin.ext; dsimp; omega
        rw [hq1, hq2, hq3, hr₁, hr₂, hr₃]

/-- The 3 elliptic-curve axis equations on `Fin 6` in chart `(a, b, c)`. -/
noncomputable def aAxisEqs (a b c : Fin 3) : Fin 3 → MvPolynomial (Fin 6) ℂ
  | 0 => renamePoly (fun r : Fin 2 =>
      (⟨r.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt
        (Nat.lt_succ_of_lt r.2)))⟩ : Fin 6))
      (dehomog a F_E)
  | 1 => renamePoly (fun r : Fin 2 =>
      (⟨2 + r.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.add_lt_add_left r.2 2))⟩ : Fin 6))
      (dehomog b F_E)
  | 2 => renamePoly (fun r : Fin 2 => (⟨4 + r.1, Nat.add_lt_add_left r.2 4⟩ : Fin 6))
      (dehomog c F_E)

/-- Characterization of `affineChart (triIdx (a, b, c)) y ∈ ACarrier` via the 20 Segre graph
equations + 3 elliptic axis equations (reusable for `C ⊆ A`!). -/
lemma affineChart_mem_A_iff (a b c : Fin 3) (y : Fin 26 → ℂ) :
    affineChart (triIdx (a, b, c)) y ∈ ACarrier ↔
      (∀ k : Fin 20, eval y (X (depIdx a b c k) -
        renamePoly (axisIdx a b c) (segreGraphPoly a b c k)) = 0) ∧
      (∀ s : Fin 3, eval y (renamePoly (axisIdx a b c) (aAxisEqs a b c s)) = 0) := by
  set m := triIdx (a, b, c)
  set T := Fin.insertNth (α := fun _ => ℂ) m (1 : ℂ) y
  have hT_abc : T (triIdx (a, b, c)) = 1 :=
    Fin.insertNth_apply_same (α := fun _ => ℂ) m (1 : ℂ) y
  have hu_eq : (fun i => eval (fun r => y (axisIdx a b c r))
      (factorCoordPoly a 0 (by decide) i)) = fun i => T (triIdx (i, b, c)) :=
    funext (eval_factorCoordPoly_u a b c y)
  have hv_eq : (fun j => eval (fun r => y (axisIdx a b c r))
      (factorCoordPoly b 2 (by decide) j)) = fun j => T (triIdx (a, j, c)) :=
    funext (eval_factorCoordPoly_v a b c y)
  have hw_eq : (fun k => eval (fun r => y (axisIdx a b c r))
      (factorCoordPoly c 4 (by decide) k)) = fun k => T (triIdx (a, b, k)) :=
    funext (eval_factorCoordPoly_w a b c y)
  have hF_u : eval y (renamePoly (axisIdx a b c) (aAxisEqs a b c 0)) =
      eval (fun i => T (triIdx (i, b, c))) F_E := by
    simp only [aAxisEqs, eval_renamePoly, eval_dehomog]
    refine congrArg (fun v => eval v F_E) (funext fun i => ?_)
    refine Fin.succAboveCases a ?_ ?_ i
    · rw [Fin.insertNth_apply_same (α := fun _ => ℂ), hT_abc]
    · intro r
      rw [Fin.insertNth_apply_succAbove]
      have hne : triIdx (a.succAbove r, b, c) ≠ m :=
        fun h => Fin.succAbove_ne a r (congrArg Prod.fst (triIdx.injective h))
      change y (axisIdx a b c ⟨r.1, _⟩) = T (triIdx (a.succAbove r, b, c))
      rw [show T (triIdx (a.succAbove r, b, c)) = y (unsucc27 m (triIdx (a.succAbove r, b, c))) by
        simp [T, insertNth_eq_unsucc27, hne]]
      fin_cases r <;> rfl
  have hF_v : eval y (renamePoly (axisIdx a b c) (aAxisEqs a b c 1)) =
      eval (fun j => T (triIdx (a, j, c))) F_E := by
    simp only [aAxisEqs, eval_renamePoly, eval_dehomog]
    refine congrArg (fun v => eval v F_E) (funext fun j => ?_)
    refine Fin.succAboveCases b ?_ ?_ j
    · rw [Fin.insertNth_apply_same (α := fun _ => ℂ), hT_abc]
    · intro r
      rw [Fin.insertNth_apply_succAbove]
      have hne : triIdx (a, b.succAbove r, c) ≠ m :=
        fun h => Fin.succAbove_ne b r (congrArg (fun t => t.2.1) (triIdx.injective h))
      change y (axisIdx a b c ⟨2 + r.1, _⟩) = T (triIdx (a, b.succAbove r, c))
      rw [show T (triIdx (a, b.succAbove r, c)) = y (unsucc27 m (triIdx (a, b.succAbove r, c))) by
        simp [T, insertNth_eq_unsucc27, hne]]
      fin_cases r <;> rfl
  have hF_w : eval y (renamePoly (axisIdx a b c) (aAxisEqs a b c 2)) =
      eval (fun k => T (triIdx (a, b, k))) F_E := by
    simp only [aAxisEqs, eval_renamePoly, eval_dehomog]
    refine congrArg (fun v => eval v F_E) (funext fun k => ?_)
    refine Fin.succAboveCases c ?_ ?_ k
    · rw [Fin.insertNth_apply_same (α := fun _ => ℂ), hT_abc]
    · intro r
      rw [Fin.insertNth_apply_succAbove]
      have hne : triIdx (a, b, c.succAbove r) ≠ m :=
        fun h => Fin.succAbove_ne c r (congrArg (fun t => t.2.2) (triIdx.injective h))
      change y (axisIdx a b c ⟨4 + r.1, _⟩) = T (triIdx (a, b, c.succAbove r))
      rw [show T (triIdx (a, b, c.succAbove r)) = y (unsucc27 m (triIdx (a, b, c.succAbove r))) by
        simp [T, insertNth_eq_unsucc27, hne]]
      fin_cases r <;> rfl
  constructor
  · rintro ⟨P, Q, R, hEq⟩
    unfold affineChart tripleSegre at hEq
    rw [mk_eq_mk_iff_exists_ne_zero] at hEq
    rcases hEq with ⟨s, hs, hsw⟩
    have hT_val : ∀ i j k, T (triIdx (i, j, k)) = s * (P.1.rep i * Q.1.rep j * R.1.rep k) := by
      intro i j k
      simpa [T, tripleSegreVec_apply] using (congrFun hsw (triIdx (i, j, k))).symm
    have h1 : s * (P.1.rep a * Q.1.rep b * R.1.rep c) = 1 := by
      rw [← hT_val a b c, hT_abc]
    have hPa : P.1.rep a ≠ 0 :=
      fun hz => one_ne_zero (by rw [← h1, hz, zero_mul, zero_mul, mul_zero])
    have hQb : Q.1.rep b ≠ 0 :=
      fun hz => one_ne_zero (by rw [← h1, hz, mul_zero, zero_mul, mul_zero])
    have hRc : R.1.rep c ≠ 0 := fun hz => one_ne_zero (by rw [← h1, hz, mul_zero, mul_zero])
    constructor
    · intro k
      simp only [map_sub, eval_X, eval_renamePoly, segreGraphPoly, map_mul,
        eval_factorCoordPoly_u, eval_factorCoordPoly_v, eval_factorCoordPoly_w]
      have hne : triIdx (depTriple a b c k) ≠ m :=
        fun h => depTriple_ne a b c k (triIdx.injective h)
      have hdep : y (depIdx a b c k) = T (triIdx (depTriple a b c k)) := by
        simp only [T, depIdx, insertNth_eq_unsucc27, hne, ↓reduceIte]; rfl
      change y (depIdx a b c k) - T (triIdx ((depTriple a b c k).1, b, c)) *
        T (triIdx (a, (depTriple a b c k).2.1, c)) *
        T (triIdx (a, b, (depTriple a b c k).2.2)) = 0
      rw [hdep, hT_val, hT_val, hT_val, hT_val]
      have hprod : s * (P.1.rep a * Q.1.rep b * R.1.rep c) = 1 := h1
      set t := depTriple a b c k
      have hcalc : s * (P.1.rep t.1 * Q.1.rep t.2.1 * R.1.rep t.2.2) -
          s * (P.1.rep t.1 * Q.1.rep b * R.1.rep c) *
          (s * (P.1.rep a * Q.1.rep t.2.1 * R.1.rep c)) *
          (s * (P.1.rep a * Q.1.rep b * R.1.rep t.2.2)) =
          s * (P.1.rep t.1 * Q.1.rep t.2.1 * R.1.rep t.2.2) *
            (1 - (s * (P.1.rep a * Q.1.rep b * R.1.rep c)) ^ 2) := by ring
      rw [hcalc, hprod]; ring
    · intro s₀
      fin_cases s₀
      · change eval y (renamePoly (axisIdx a b c) (aAxisEqs a b c 0)) = 0
        rw [hF_u]
        have hu' : (fun i => T (triIdx (i, b, c))) = (s * Q.1.rep b * R.1.rep c) • P.1.rep := by
          ext i; simp [hT_val]; ring
        rw [hu', homog_eval_smul F_E_isHomogeneous, P.2, mul_zero]
      · change eval y (renamePoly (axisIdx a b c) (aAxisEqs a b c 1)) = 0
        rw [hF_v]
        have hv' : (fun j => T (triIdx (a, j, c))) = (s * P.1.rep a * R.1.rep c) • Q.1.rep := by
          ext j; simp [hT_val]; ring
        rw [hv', homog_eval_smul F_E_isHomogeneous, Q.2, mul_zero]
      · change eval y (renamePoly (axisIdx a b c) (aAxisEqs a b c 2)) = 0
        rw [hF_w]
        have hw' : (fun k => T (triIdx (a, b, k))) = (s * P.1.rep a * Q.1.rep b) • R.1.rep := by
          ext k; simp [hT_val]; ring
        rw [hw', homog_eval_smul F_E_isHomogeneous, R.2, mul_zero]
  · rintro ⟨hdep, hax⟩
    let u : Fin 3 → ℂ := fun i => T (triIdx (i, b, c))
    let v : Fin 3 → ℂ := fun j => T (triIdx (a, j, c))
    let w : Fin 3 → ℂ := fun k => T (triIdx (a, b, k))
    have hu_ne : u ≠ 0 := fun hz => one_ne_zero (α := ℂ) (by simpa [u, hT_abc] using congrFun hz a)
    have hv_ne : v ≠ 0 := fun hz => one_ne_zero (α := ℂ) (by simpa [v, hT_abc] using congrFun hz b)
    have hw_ne : w ≠ 0 := fun hz => one_ne_zero (α := ℂ) (by simpa [w, hT_abc] using congrFun hz c)
    have hP_mem : Projectivization.mk ℂ u hu_ne ∈ ECarrier := by
      rw [ECarrier, Set.mem_ofPred_eq, homogZeroAt_mk_iff F_E_isHomogeneous]
      rw [← hF_u]; exact hax 0
    have hQ_mem : Projectivization.mk ℂ v hv_ne ∈ ECarrier := by
      rw [ECarrier, Set.mem_ofPred_eq, homogZeroAt_mk_iff F_E_isHomogeneous]
      rw [← hF_v]; exact hax 1
    have hR_mem : Projectivization.mk ℂ w hw_ne ∈ ECarrier := by
      rw [ECarrier, Set.mem_ofPred_eq, homogZeroAt_mk_iff F_E_isHomogeneous]
      rw [← hF_w]; exact hax 2
    refine ⟨⟨_, hP_mem⟩, ⟨_, hQ_mem⟩, ⟨_, hR_mem⟩, ?_⟩
    rw [tripleSegre_mk]
    unfold affineChart
    rw [mk_eq_mk_iff_exists_ne_zero]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    ext idx
    obtain ⟨⟨i, j, k⟩, rfl⟩ := triIdx.surjective idx
    rw [tripleSegreVec_apply]
    change u i * v j * w k = T (triIdx (i, j, k))
    by_cases hi : i = a
    · subst i
      by_cases hj : j = b
      · subst j; simp [u, v, w, hT_abc]
      · by_cases hk : k = c
        · subst k; simp [u, v, w, hT_abc]
        · rcases exists_depTriple_of_two_ne a b c a j k (Or.inr (Or.inr ⟨hj, hk⟩)) with ⟨n, hn⟩
          have hdn := hdep n
          simp only [map_sub, eval_X, eval_renamePoly, segreGraphPoly, map_mul,
            eval_factorCoordPoly_u, eval_factorCoordPoly_v, eval_factorCoordPoly_w] at hdn
          have hne : triIdx (depTriple a b c n) ≠ m :=
            fun h => depTriple_ne a b c n (triIdx.injective h)
          have hyd : y (depIdx a b c n) = T (triIdx (depTriple a b c n)) := by
            simp only [T, depIdx, insertNth_eq_unsucc27, hne, ↓reduceIte]; rfl
          rw [hyd, hn] at hdn
          exact (sub_eq_zero.mp hdn).symm
    · by_cases hj : j = b
      · subst j
        by_cases hk : k = c
        · subst k; simp [u, v, w, hT_abc]
        · rcases exists_depTriple_of_two_ne a b c i b k (Or.inr (Or.inl ⟨hi, hk⟩)) with ⟨n, hn⟩
          have hdn := hdep n
          simp only [map_sub, eval_X, eval_renamePoly, segreGraphPoly, map_mul,
            eval_factorCoordPoly_u, eval_factorCoordPoly_v, eval_factorCoordPoly_w] at hdn
          have hne : triIdx (depTriple a b c n) ≠ m :=
            fun h => depTriple_ne a b c n (triIdx.injective h)
          have hyd : y (depIdx a b c n) = T (triIdx (depTriple a b c n)) := by
            simp only [T, depIdx, insertNth_eq_unsucc27, hne, ↓reduceIte]; rfl
          rw [hyd, hn] at hdn
          exact (sub_eq_zero.mp hdn).symm
      · rcases exists_depTriple_of_two_ne a b c i j k (Or.inl ⟨hi, hj⟩) with ⟨n, hn⟩
        have hdn := hdep n
        simp only [map_sub, eval_X, eval_renamePoly, segreGraphPoly, map_mul,
          eval_factorCoordPoly_u, eval_factorCoordPoly_v, eval_factorCoordPoly_w] at hdn
        have hne : triIdx (depTriple a b c n) ≠ m :=
          fun h => depTriple_ne a b c n (triIdx.injective h)
        have hyd : y (depIdx a b c n) = T (triIdx (depTriple a b c n)) := by
          simp only [T, depIdx, insertNth_eq_unsucc27, hne, ↓reduceIte]; rfl
        rw [hyd, hn] at hdn
        exact (sub_eq_zero.mp hdn).symm

lemma isSmoothOfDim_A : IsSmoothOfDim ACarrier 3 := by
  refine isSmoothOfDim_of_all_charts (by norm_num) (fun m x hx => ?_)
  set t := triIdx.symm m
  set a := t.1; set b := t.2.1; set c := t.2.2
  have hm : m = triIdx (a, b, c) := (triIdx.apply_symm_apply m).symm
  rw [hm] at hx ⊢
  let g : Fin (26 - 3) → MvPolynomial (Fin 26) ℂ := fun k =>
    if h : k.1 < 20 then
      X (depIdx a b c ⟨k.1, h⟩) - renamePoly (axisIdx a b c) (segreGraphPoly a b c ⟨k.1, h⟩)
    else
      renamePoly (axisIdx a b c)
        (aAxisEqs a b c ⟨k.1 - 20, Nat.sub_lt_left_of_lt_add (not_lt.mp h) k.2⟩)
  refine ⟨Set.univ, g, by rw [Set.compl_univ]; exact isZariskiClosed_empty, trivial, ?_, ?_⟩
  · intro y _
    rw [affineChart_mem_A_iff]
    constructor
    · rintro ⟨h1, h2⟩ k
      dsimp only [g]
      split_ifs with hk
      · exact h1 ⟨k.1, hk⟩
      · exact h2 ⟨k.1 - 20, by omega⟩
    · intro hall
      refine ⟨fun k => ?_, fun s => ?_⟩
      · have := hall ⟨k.1, by omega⟩
        simp only [g, k.2, ↓reduceDIte] at this
        exact this
      · have := hall ⟨20 + s.1, by omega⟩
        simp only [g, show ¬ 20 + s.1 < 20 by omega, ↓reduceDIte] at this
        have hs : (⟨20 + s.1 - 20, by omega⟩ : Fin 3) = s := by apply Fin.ext; dsimp; omega
        rwa [hs] at this
  · rcases (affineChart_mem_A_iff a b c x).mp hx with ⟨_, hax⟩
    let xax : Fin 6 → ℂ := fun r => x (axisIdx a b c r)
    have hu0 : eval (fun r : Fin 2 => xax ⟨r.1, by omega⟩) (dehomog a F_E) = 0 := by
      have := hax 0; simpa [aAxisEqs, eval_renamePoly, xax] using this
    have hv0 : eval (fun r : Fin 2 => xax ⟨2 + r.1, by omega⟩) (dehomog b F_E) = 0 := by
      have := hax 1; simpa [aAxisEqs, eval_renamePoly, xax] using this
    have hw0 : eval (fun r : Fin 2 => xax ⟨4 + r.1, by omega⟩) (dehomog c F_E) = 0 := by
      have := hax 2; simpa [aAxisEqs, eval_renamePoly, xax] using this
    rcases smooth_E_chart a _ hu0 with ⟨du, hdu⟩
    rcases smooth_E_chart b _ hv0 with ⟨dv, hdv⟩
    rcases smooth_E_chart c _ hw0 with ⟨dw, hdw⟩
    have hq_surj : Function.Surjective (polyJacobian xax (aAxisEqs a b c)) := by
      intro rhs
      let w : Fin 6 → ℂ := ![rhs 0 * du 0, rhs 0 * du 1,
        rhs 1 * dv 0, rhs 1 * dv 1, rhs 2 * dw 0, rhs 2 * dw 1]
      refine ⟨w, ?_⟩
      ext s; fin_cases s
      · simp only [polyJacobian, LinearMap.pi_apply, aAxisEqs, polyDiff_renamePoly]
        have hw0' : (fun r : Fin 2 => w ⟨r.1, by omega⟩) = rhs 0 • du := by
          ext r; fin_cases r <;> simp [w]
        rw [hw0', map_smul, hdu, smul_eq_mul, mul_one]; rfl
      · simp only [polyJacobian, LinearMap.pi_apply, aAxisEqs, polyDiff_renamePoly]
        have hw1' : (fun r : Fin 2 => w ⟨2 + r.1, by omega⟩) = rhs 1 • dv := by
          ext r; fin_cases r <;> simp [w]
        rw [hw1', map_smul, hdv, smul_eq_mul, mul_one]; rfl
      · simp only [polyJacobian, LinearMap.pi_apply, aAxisEqs, polyDiff_renamePoly]
        have hw2' : (fun r : Fin 2 => w ⟨4 + r.1, by omega⟩) = rhs 2 • dw := by
          ext r; fin_cases r <;> simp [w]
        rw [hw2', map_smul, hdw, smul_eq_mul, mul_one]; rfl
    exact polyJacobian_surj_of_block_triangular (r := 3)
      (axisIdx a b c) (depIdx a b c) (axisIdx_inj a b c) (depIdx_inj a b c)
      (axisIdx_ne_depIdx a b c) (segreGraphPoly a b c) (aAxisEqs a b c) x hq_surj

/-! #### Group Structure and Regularity of `neg` and `add` on `A = E × E × E` -/

/-- Constructor for points of `A = E × E × E`. -/
noncomputable def aPoint (P Q R : ECarrier) : ACarrier :=
  ⟨tripleSegre P.1 Q.1 R.1, ⟨P, Q, R, rfl⟩⟩

lemma aPoint_inj {P₁ P₂ Q₁ Q₂ R₁ R₂ : ECarrier}
    (h : aPoint P₁ Q₁ R₁ = aPoint P₂ Q₂ R₂) : P₁ = P₂ ∧ Q₁ = Q₂ ∧ R₁ = R₂ := by
  rcases tripleSegre_inj (congrArg Subtype.val h) with ⟨hP, hQ, hR⟩
  exact ⟨Subtype.ext hP, Subtype.ext hQ, Subtype.ext hR⟩

lemma aPoint_bijective :
    Function.Bijective (fun t : ECarrier × ECarrier × ECarrier => aPoint t.1 t.2.1 t.2.2) :=
  ⟨fun _ _ h => by
      rcases aPoint_inj h with ⟨h1, h2, h3⟩
      exact Prod.ext h1 (Prod.ext h2 h3),
   fun s => by
      rcases s.2 with ⟨P, Q, R, hs⟩
      exact ⟨(P, Q, R), Subtype.ext hs.symm⟩⟩

/-- Bijection `ACarrier ≃ ECarrier × ECarrier × ECarrier`. -/
noncomputable def aEquiv : ACarrier ≃ ECarrier × ECarrier × ECarrier :=
  (Equiv.ofBijective _ aPoint_bijective).symm

lemma aEquiv_aPoint (P Q R : ECarrier) : aEquiv (aPoint P Q R) = (P, Q, R) := by
  exact Equiv.symm_apply_apply _ (P, Q, R)

lemma aEquiv_symm_apply (P Q R : ECarrier) : aEquiv.symm (P, Q, R) = aPoint P Q R := rfl

noncomputable instance aAddCommGroup : AddCommGroup ACarrier :=
  aEquiv.addCommGroup

lemma aPoint_add (P₁ Q₁ R₁ P₂ Q₂ R₂ : ECarrier) :
    aPoint P₁ Q₁ R₁ + aPoint P₂ Q₂ R₂ = aPoint (P₁ + P₂) (Q₁ + Q₂) (R₁ + R₂) := by
  apply aEquiv.injective
  change aEquiv (aEquiv.symm (aEquiv (aPoint P₁ Q₁ R₁) + aEquiv (aPoint P₂ Q₂ R₂))) = _
  rw [Equiv.apply_symm_apply, aEquiv_aPoint, aEquiv_aPoint, aEquiv_aPoint]
  rfl

lemma aPoint_neg (P Q R : ECarrier) :
    -(aPoint P Q R) = aPoint (-P) (-Q) (-R) := by
  apply aEquiv.injective
  change aEquiv (aEquiv.symm (-(aEquiv (aPoint P Q R)))) = _
  rw [Equiv.apply_symm_apply, aEquiv_aPoint, aEquiv_aPoint]
  rfl

lemma aPoint_zero : (0 : ACarrier) = aPoint 0 0 0 := by
  apply aEquiv.injective
  change aEquiv (aEquiv.symm 0) = _
  rw [Equiv.apply_symm_apply, aEquiv_aPoint]
  rfl

lemma aPoint_sub (P₁ Q₁ R₁ P₂ Q₂ R₂ : ECarrier) :
    aPoint P₁ Q₁ R₁ - aPoint P₂ Q₂ R₂ = aPoint (P₁ - P₂) (Q₁ - Q₂) (R₁ - R₂) := by
  rw [sub_eq_add_neg, aPoint_neg, aPoint_add, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]

/-- Sign factor `(-1)` on index `1` and `1` on indices `0, 2` for negation on `E`. -/
def negSign (i : Fin 3) : ℂ := if i = 1 then -1 else 1

lemma negSign_eNeg_rep (P : ECarrier) :
    ∃ c : ℂ, c ≠ 0 ∧ (fun i => negSign i * P.1.rep i) = c • (-P).1.rep := by
  rcases ePoint_cases P with rfl | ⟨x, y, h, rfl⟩
  · rw [eNeg_O]
    rcases rep_eq_smul_of_mk vecO_ne_zero with ⟨c, hc, hrep⟩
    refine ⟨-1, by norm_num, ?_⟩
    ext i; fin_cases i <;> simp [negSign, ePointO, hrep]
  · rw [eNeg_aff]
    rcases rep_eq_smul_of_mk (vecAff_ne_zero x y) with ⟨c₁, hc₁, hrep₁⟩
    rcases rep_eq_smul_of_mk (vecAff_ne_zero x (-y)) with ⟨c₂, hc₂, hrep₂⟩
    refine ⟨c₁ * c₂⁻¹, mul_ne_zero hc₁ (inv_ne_zero hc₂), ?_⟩
    ext i; fin_cases i <;> (simp [negSign, ePointAff, hrep₁, hrep₂]; field_simp [hc₂])

lemma aNeg_regular : IsRegularMorphism (fun s : ACarrier => -s) := by
  let H : Fin 27 → MvPolynomial (Fin 27) ℂ := fun m =>
    let t := triIdx.symm m
    C (negSign t.1 * negSign t.2.1 * negSign t.2.2) * X m
  have hH : ∀ m, (H m).IsHomogeneous 1 := fun m => by
    have h := (isHomogeneous_C (Fin 27)
      (negSign (triIdx.symm m).1 * negSign (triIdx.symm m).2.1 * negSign (triIdx.symm m).2.2)).mul
      (isHomogeneous_X ℂ m)
    rwa [zero_add] at h
  intro _
  refine ⟨Set.univ, 1, H, by rw [Set.compl_univ]; exact isZariskiClosed_empty, trivial, hH, ?_⟩
  intro q _
  rcases q.2 with ⟨P, Q, R, hq⟩
  have hqA : q = aPoint P Q R := Subtype.ext hq
  subst hqA
  rcases rep_eq_smul_of_mk (tripleSegreVec_ne_zero P.1.rep_nonzero Q.1.rep_nonzero R.1.rep_nonzero)
    with ⟨c₀, hc₀, hrep₀⟩
  rcases negSign_eNeg_rep P with ⟨c₁, hc₁, hP⟩
  rcases negSign_eNeg_rep Q with ⟨c₂, hc₂, hQ⟩
  rcases negSign_eNeg_rep R with ⟨c₃, hc₃, hR⟩
  have hval : (fun m => eval (aPoint P Q R).1.rep (H m)) =
      (c₀ * c₁ * c₂ * c₃) • tripleSegreVec (-P).1.rep (-Q).1.rep (-R).1.rep := by
    ext m
    simp only [H, aPoint, tripleSegre, map_mul, eval_C, eval_X, hrep₀, Pi.smul_apply, smul_eq_mul,
      tripleSegreVec]
    have hp := congrFun hP (triIdx.symm m).1
    have hq' := congrFun hQ (triIdx.symm m).2.1
    have hr := congrFun hR (triIdx.symm m).2.2
    simp only [Pi.smul_apply, smul_eq_mul] at hp hq' hr
    calc negSign (triIdx.symm m).1 * negSign (triIdx.symm m).2.1 * negSign (triIdx.symm m).2.2 *
          (c₀ * (P.1.rep (triIdx.symm m).1 * Q.1.rep (triIdx.symm m).2.1 *
            R.1.rep (triIdx.symm m).2.2))
        = c₀ * ((negSign (triIdx.symm m).1 * P.1.rep (triIdx.symm m).1) *
            (negSign (triIdx.symm m).2.1 * Q.1.rep (triIdx.symm m).2.1) *
            (negSign (triIdx.symm m).2.2 * R.1.rep (triIdx.symm m).2.2)) := by ring
      _ = c₀ * ((c₁ * (-P).1.rep (triIdx.symm m).1) *
            (c₂ * (-Q).1.rep (triIdx.symm m).2.1) *
            (c₃ * (-R).1.rep (triIdx.symm m).2.2)) := by rw [hp, hq', hr]
      _ = c₀ * c₁ * c₂ * c₃ * ((-P).1.rep (triIdx.symm m).1 * (-Q).1.rep (triIdx.symm m).2.1 *
            (-R).1.rep (triIdx.symm m).2.2) := by ring
  have hne : (fun m => eval (aPoint P Q R).1.rep (H m)) ≠ 0 := by
    rw [hval]
    exact smul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc₀ hc₁) hc₂) hc₃)
      (tripleSegreVec_ne_zero (-P).1.rep_nonzero (-Q).1.rep_nonzero (-R).1.rep_nonzero)
  refine ⟨hne, ?_⟩
  dsimp only
  rw [aPoint_neg]
  change tripleSegre (-P).1 (-Q).1 (-R).1 = _
  unfold tripleSegre
  rw [mk_eq_mk_iff_exists_ne_zero]
  refine ⟨(c₀ * c₁ * c₂ * c₃)⁻¹,
    inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc₀ hc₁) hc₂) hc₃), ?_⟩
  rw [hval, smul_smul, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hc₀ hc₁) hc₂) hc₃),
    one_smul]

/-- Factor-wise Bosma-Lenstra pullback from `ℙ⁸` to `ℙ⁷²⁸ = Segre(ℙ²⁶, ℙ²⁶)`! -/
noncomputable def blFactor1 (a₂ a₃ b₂ b₃ : Fin 3) (L : Fin 3 → MvPolynomial (Fin 9) ℂ) :
    Fin 3 → MvPolynomial (Fin 729) ℂ := fun k =>
  MvPolynomial.bind₁
    (fun s => X (segreEquiv 26 26
      (triIdx (((segreEquiv 2 2).symm s).1, a₂, a₃),
       triIdx (((segreEquiv 2 2).symm s).2, b₂, b₃))))
    (L k)

noncomputable def blFactor2 (a₁ a₃ b₁ b₃ : Fin 3) (L : Fin 3 → MvPolynomial (Fin 9) ℂ) :
    Fin 3 → MvPolynomial (Fin 729) ℂ := fun k =>
  MvPolynomial.bind₁
    (fun s => X (segreEquiv 26 26
      (triIdx (a₁, ((segreEquiv 2 2).symm s).1, a₃),
       triIdx (b₁, ((segreEquiv 2 2).symm s).2, b₃))))
    (L k)

noncomputable def blFactor3 (a₁ a₂ b₁ b₂ : Fin 3) (L : Fin 3 → MvPolynomial (Fin 9) ℂ) :
    Fin 3 → MvPolynomial (Fin 729) ℂ := fun k =>
  MvPolynomial.bind₁
    (fun s => X (segreEquiv 26 26
      (triIdx (a₁, a₂, ((segreEquiv 2 2).symm s).1),
       triIdx (b₁, b₂, ((segreEquiv 2 2).symm s).2))))
    (L k)

lemma blFactor1_isHomogeneous (a₂ a₃ b₂ b₃ : Fin 3) (L : Fin 3 → MvPolynomial (Fin 9) ℂ)
    (hL : ∀ k, (L k).IsHomogeneous 2) (k : Fin 3) :
    (blFactor1 a₂ a₃ b₂ b₃ L k).IsHomogeneous 2 := by
  unfold blFactor1
  have h := isHomogeneous_bind₁ (M := 728) (N := 8)
    (fun s => X (segreEquiv 26 26 (triIdx (((segreEquiv 2 2).symm s).1, a₂, a₃),
      triIdx (((segreEquiv 2 2).symm s).2, b₂, b₃))))
    (fun _ => isHomogeneous_X ℂ _) (L k) (hL k)
  rwa [one_mul] at h

lemma blFactor2_isHomogeneous (a₁ a₃ b₁ b₃ : Fin 3) (L : Fin 3 → MvPolynomial (Fin 9) ℂ)
    (hL : ∀ k, (L k).IsHomogeneous 2) (k : Fin 3) :
    (blFactor2 a₁ a₃ b₁ b₃ L k).IsHomogeneous 2 := by
  unfold blFactor2
  have h := isHomogeneous_bind₁ (M := 728) (N := 8)
    (fun s => X (segreEquiv 26 26 (triIdx (a₁, ((segreEquiv 2 2).symm s).1, a₃),
      triIdx (b₁, ((segreEquiv 2 2).symm s).2, b₃))))
    (fun _ => isHomogeneous_X ℂ _) (L k) (hL k)
  rwa [one_mul] at h

lemma blFactor3_isHomogeneous (a₁ a₂ b₁ b₂ : Fin 3) (L : Fin 3 → MvPolynomial (Fin 9) ℂ)
    (hL : ∀ k, (L k).IsHomogeneous 2) (k : Fin 3) :
    (blFactor3 a₁ a₂ b₁ b₂ L k).IsHomogeneous 2 := by
  unfold blFactor3
  have h := isHomogeneous_bind₁ (M := 728) (N := 8)
    (fun s => X (segreEquiv 26 26 (triIdx (a₁, a₂, ((segreEquiv 2 2).symm s).1),
      triIdx (b₁, b₂, ((segreEquiv 2 2).symm s).2))))
    (fun _ => isHomogeneous_X ℂ _) (L k) (hL k)
  rwa [one_mul] at h

lemma eval_blFactor1 (a₂ a₃ b₂ b₃ : Fin 3) (L : Fin 3 → MvPolynomial (Fin 9) ℂ)
    (hL : ∀ k, (L k).IsHomogeneous 2) (u₁ u₂ u₃ v₁ v₂ v₃ : Fin 3 → ℂ) (k : Fin 3) :
    eval (segreVec (tripleSegreVec u₁ u₂ u₃) (tripleSegreVec v₁ v₂ v₃))
      (blFactor1 a₂ a₃ b₂ b₃ L k) =
    (u₂ a₂ * u₃ a₃ * v₂ b₂ * v₃ b₃) ^ 2 * eval (segreVec u₁ v₁) (L k) := by
  unfold blFactor1
  rw [eval_bind₁_eq]
  have hv : (fun s => eval (segreVec (tripleSegreVec u₁ u₂ u₃) (tripleSegreVec v₁ v₂ v₃))
      (X (segreEquiv 26 26 (triIdx (((segreEquiv 2 2).symm s).1, a₂, a₃),
        triIdx (((segreEquiv 2 2).symm s).2, b₂, b₃))))) =
      (u₂ a₂ * u₃ a₃ * v₂ b₂ * v₃ b₃) • segreVec u₁ v₁ := by
    ext s
    simp only [eval_X, segreVec, Equiv.symm_apply_apply, tripleSegreVec_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hv, homog_eval_smul (hL k)]

lemma eval_blFactor2 (a₁ a₃ b₁ b₃ : Fin 3) (L : Fin 3 → MvPolynomial (Fin 9) ℂ)
    (hL : ∀ k, (L k).IsHomogeneous 2) (u₁ u₂ u₃ v₁ v₂ v₃ : Fin 3 → ℂ) (k : Fin 3) :
    eval (segreVec (tripleSegreVec u₁ u₂ u₃) (tripleSegreVec v₁ v₂ v₃))
      (blFactor2 a₁ a₃ b₁ b₃ L k) =
    (u₁ a₁ * u₃ a₃ * v₁ b₁ * v₃ b₃) ^ 2 * eval (segreVec u₂ v₂) (L k) := by
  unfold blFactor2
  rw [eval_bind₁_eq]
  have hv : (fun s => eval (segreVec (tripleSegreVec u₁ u₂ u₃) (tripleSegreVec v₁ v₂ v₃))
      (X (segreEquiv 26 26 (triIdx (a₁, ((segreEquiv 2 2).symm s).1, a₃),
        triIdx (b₁, ((segreEquiv 2 2).symm s).2, b₃))))) =
      (u₁ a₁ * u₃ a₃ * v₁ b₁ * v₃ b₃) • segreVec u₂ v₂ := by
    ext s
    simp only [eval_X, segreVec, Equiv.symm_apply_apply, tripleSegreVec_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hv, homog_eval_smul (hL k)]

lemma eval_blFactor3 (a₁ a₂ b₁ b₂ : Fin 3) (L : Fin 3 → MvPolynomial (Fin 9) ℂ)
    (hL : ∀ k, (L k).IsHomogeneous 2) (u₁ u₂ u₃ v₁ v₂ v₃ : Fin 3 → ℂ) (k : Fin 3) :
    eval (segreVec (tripleSegreVec u₁ u₂ u₃) (tripleSegreVec v₁ v₂ v₃))
      (blFactor3 a₁ a₂ b₁ b₂ L k) =
    (u₁ a₁ * u₂ a₂ * v₁ b₁ * v₂ b₂) ^ 2 * eval (segreVec u₃ v₃) (L k) := by
  unfold blFactor3
  rw [eval_bind₁_eq]
  have hv : (fun s => eval (segreVec (tripleSegreVec u₁ u₂ u₃) (tripleSegreVec v₁ v₂ v₃))
      (X (segreEquiv 26 26 (triIdx (a₁, a₂, ((segreEquiv 2 2).symm s).1),
        triIdx (b₁, b₂, ((segreEquiv 2 2).symm s).2))))) =
      (u₁ a₁ * u₂ a₂ * v₁ b₁ * v₂ b₂) • segreVec u₃ v₃ := by
    ext s
    simp only [eval_X, segreVec, Equiv.symm_apply_apply, tripleSegreVec_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hv, homog_eval_smul (hL k)]

/-- Pick a Bosma-Lenstra law that does not vanish at `(P, Q)`. -/
lemma exists_blLaw_ne_zero (P Q : ECarrier) :
    ∃ L : Fin 3 → MvPolynomial (Fin 9) ℂ,
      (∀ k, (L k).IsHomogeneous 2) ∧
      (∀ (P' Q' : ECarrier), ∃ d : ℂ,
        (fun k => eval (segreVec P'.1.rep Q'.1.rep) (L k)) = d • (P' + Q').1.rep) ∧
      (fun k => eval (segreVec P.1.rep Q.1.rep) (L k)) ≠ 0 := by
  have hfrom : ∀ (L : Fin 3 → MvPolynomial (Fin 9) ℂ),
      (∀ (P' Q' : ECarrier) (v w : Fin 3 → ℂ) (hv : v ≠ 0) (hw : w ≠ 0),
        P'.1 = Projectivization.mk ℂ v hv → Q'.1 = Projectivization.mk ℂ w hw →
        ∃ (r : Fin 3 → ℂ) (hr : r ≠ 0) (d : ℂ), (P' + Q').1 = Projectivization.mk ℂ r hr ∧
          (fun k => eval (segreVec v w) (L k)) = d • r) →
      ∀ P' Q' : ECarrier, ∃ d : ℂ,
        (fun k => eval (segreVec P'.1.rep Q'.1.rep) (L k)) = d • (P' + Q').1.rep := by
    intro L hprop P' Q'
    rcases hprop P' Q' P'.1.rep Q'.1.rep P'.1.rep_nonzero Q'.1.rep_nonzero
      (Projectivization.mk_rep _).symm (Projectivization.mk_rep _).symm with
      ⟨r, hr, d, hsum, hval⟩
    rcases rep_eq_smul_of_mk hr with ⟨c, hc, hrep⟩
    refine ⟨d * c⁻¹, ?_⟩
    rw [hval, hsum, hrep, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  by_cases hPQ : P = Q
  · subst hPQ
    refine ⟨blLaw2, blLaw2_isHomogeneous, hfrom blLaw2 blLaw2_prop_canonical, ?_⟩
    rcases eval_homog_segreMap_eq_smul blLaw2 blLaw2_isHomogeneous
      P.1.rep_nonzero P.1.rep_nonzero with ⟨c, hc, hce⟩
    intro hz
    apply blLaw2_ne_zero_of_eq P
    rw [← Projectivization.mk_rep P.1, hce, hz, smul_zero]
  · refine ⟨blLaw3, blLaw3_isHomogeneous, hfrom blLaw3 blLaw3_prop_canonical, ?_⟩
    rcases eval_homog_segreMap_eq_smul blLaw3 blLaw3_isHomogeneous
      P.1.rep_nonzero Q.1.rep_nonzero with ⟨c, hc, hce⟩
    intro hz
    apply blLaw3_ne_zero_of_ne P Q hPQ
    rw [← Projectivization.mk_rep P.1, ← Projectivization.mk_rep Q.1, hce, hz, smul_zero]

lemma aAdd_regular : IsRegularProdMorphism (fun P Q : ACarrier => P + Q) := by
  let g : segreProd ACarrier ACarrier → ACarrier := fun r =>
    (Classical.choose r.2) + (Classical.choose (Classical.choose_spec r.2))
  have hg_app : ∀ (P Q : ACarrier), g ⟨segreMap P.1 Q.1, ⟨P, Q, rfl⟩⟩ = P + Q := by
    intro P Q
    dsimp only [g]
    have heq : segreMap P.1 Q.1 =
        segreMap (Classical.choose (⟨P, Q, rfl⟩ : segreMap P.1 Q.1 ∈ segreProd ACarrier ACarrier)).1
          (Classical.choose (Classical.choose_spec
            (⟨P, Q, rfl⟩ : segreMap P.1 Q.1 ∈ segreProd ACarrier ACarrier))).1 :=
      Classical.choose_spec (Classical.choose_spec
        (⟨P, Q, rfl⟩ : segreMap P.1 Q.1 ∈ segreProd ACarrier ACarrier))
    rcases segreMap_inj heq with ⟨hP, hQ⟩
    exact congrArg₂ (· + ·) (Subtype.ext hP.symm) (Subtype.ext hQ.symm)
  refine ⟨g, ?_, hg_app⟩
  intro r
  rcases r.2 with ⟨A₁, A₂, hr⟩
  rcases A₁.2 with ⟨P₁, P₂, P₃, hA₁⟩
  rcases A₂.2 with ⟨Q₁, Q₂, Q₃, hA₂⟩
  have hA₁' : A₁ = aPoint P₁ P₂ P₃ := Subtype.ext hA₁
  have hA₂' : A₂ = aPoint Q₁ Q₂ Q₃ := Subtype.ext hA₂
  subst hA₁'; subst hA₂'
  rcases Function.ne_iff.mp P₁.1.rep_nonzero with ⟨a₁, ha₁⟩
  rcases Function.ne_iff.mp P₂.1.rep_nonzero with ⟨a₂, ha₂⟩
  rcases Function.ne_iff.mp P₃.1.rep_nonzero with ⟨a₃, ha₃⟩
  rcases Function.ne_iff.mp Q₁.1.rep_nonzero with ⟨b₁, hb₁⟩
  rcases Function.ne_iff.mp Q₂.1.rep_nonzero with ⟨b₂, hb₂⟩
  rcases Function.ne_iff.mp Q₃.1.rep_nonzero with ⟨b₃, hb₃⟩
  rcases exists_blLaw_ne_zero P₁ Q₁ with ⟨L₁, hL₁hom, hL₁prop, hL₁ne⟩
  rcases exists_blLaw_ne_zero P₂ Q₂ with ⟨L₂, hL₂hom, hL₂prop, hL₂ne⟩
  rcases exists_blLaw_ne_zero P₃ Q₃ with ⟨L₃, hL₃hom, hL₃prop, hL₃ne⟩
  let M₁ := blFactor1 a₂ a₃ b₂ b₃ L₁
  let M₂ := blFactor2 a₁ a₃ b₁ b₃ L₂
  let M₃ := blFactor3 a₁ a₂ b₁ b₂ L₃
  let H : Fin 27 → MvPolynomial (Fin 729) ℂ := fun m =>
    M₁ (triIdx.symm m).1 * M₂ (triIdx.symm m).2.1 * M₃ (triIdx.symm m).2.2
  have hHhom : ∀ m, (H m).IsHomogeneous 6 := fun m => by
    have h1 := blFactor1_isHomogeneous a₂ a₃ b₂ b₃ L₁ hL₁hom (triIdx.symm m).1
    have h2 := blFactor2_isHomogeneous a₁ a₃ b₁ b₃ L₂ hL₂hom (triIdx.symm m).2.1
    have h3 := blFactor3_isHomogeneous a₁ a₂ b₁ b₂ L₃ hL₃hom (triIdx.symm m).2.2
    exact (h1.mul h2).mul h3
  have hEvalH : ∀ (X₁ X₂ X₃ Y₁ Y₂ Y₃ : ECarrier), ∃ (c : ℂ), c ≠ 0 ∧
      ∃ (d : ℂ),
        (fun m => eval (segreMap (aPoint X₁ X₂ X₃).1 (aPoint Y₁ Y₂ Y₃).1).rep (H m)) =
        (c * d) • tripleSegreVec (X₁ + Y₁).1.rep (X₂ + Y₂).1.rep (X₃ + Y₃).1.rep := by
    intro X₁ X₂ X₃ Y₁ Y₂ Y₃
    have hXne := tripleSegreVec_ne_zero X₁.1.rep_nonzero X₂.1.rep_nonzero X₃.1.rep_nonzero
    have hYne := tripleSegreVec_ne_zero Y₁.1.rep_nonzero Y₂.1.rep_nonzero Y₃.1.rep_nonzero
    rcases rep_eq_smul_of_mk hXne with ⟨cX, hcX, hrepX⟩
    rcases rep_eq_smul_of_mk hYne with ⟨cY, hcY, hrepY⟩
    have hsne : segreVec (aPoint X₁ X₂ X₃).1.rep (aPoint Y₁ Y₂ Y₃).1.rep ≠ 0 := by
      rcases Function.ne_iff.mp (aPoint X₁ X₂ X₃).1.rep_nonzero with ⟨i, hi⟩
      rcases Function.ne_iff.mp (aPoint Y₁ Y₂ Y₃).1.rep_nonzero with ⟨j, hj⟩
      intro hz
      exact mul_ne_zero hi hj (by simpa [segreVec] using congrFun hz (segreEquiv 26 26 (i, j)))
    rcases rep_eq_smul_of_mk hsne with ⟨cS, hcS, hrepS⟩
    rcases hL₁prop X₁ Y₁ with ⟨d₁, hd₁⟩
    rcases hL₂prop X₂ Y₂ with ⟨d₂, hd₂⟩
    rcases hL₃prop X₃ Y₃ with ⟨d₃, hd₃⟩
    refine ⟨(cS * cX * cY) ^ 6, pow_ne_zero 6 (mul_ne_zero (mul_ne_zero hcS hcX) hcY),
      (X₂.1.rep a₂ * X₃.1.rep a₃ * Y₂.1.rep b₂ * Y₃.1.rep b₃) ^ 2 *
      (X₁.1.rep a₁ * X₃.1.rep a₃ * Y₁.1.rep b₁ * Y₃.1.rep b₃) ^ 2 *
      (X₁.1.rep a₁ * X₂.1.rep a₂ * Y₁.1.rep b₁ * Y₂.1.rep b₂) ^ 2 * (d₁ * d₂ * d₃), ?_⟩
    ext m
    simp only [H, segreMap, Pi.smul_apply, smul_eq_mul]
    have hrepA : (aPoint X₁ X₂ X₃).1.rep =
        cX • tripleSegreVec X₁.1.rep X₂.1.rep X₃.1.rep := hrepX
    have hrepB : (aPoint Y₁ Y₂ Y₃).1.rep =
        cY • tripleSegreVec Y₁.1.rep Y₂.1.rep Y₃.1.rep := hrepY
    rw [hrepS, hrepA, hrepB, segreVec_smul_left, segreVec_smul_right,
      smul_smul, smul_smul, homog_eval_smul (hHhom m)]
    simp only [H, map_mul, M₁, M₂, M₃, eval_blFactor1 _ _ _ _ L₁ hL₁hom,
      eval_blFactor2 _ _ _ _ L₂ hL₂hom, eval_blFactor3 _ _ _ _ L₃ hL₃hom]
    have h1 := congrFun hd₁ (triIdx.symm m).1
    have h2 := congrFun hd₂ (triIdx.symm m).2.1
    have h3 := congrFun hd₃ (triIdx.symm m).2.2
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    rw [h1, h2, h3, tripleSegreVec]
    ring
  let U : Set (ProjSpace 728) := {s | ∃ m : Fin 27, ¬ HomogZeroAt (H m) s}
  refine ⟨U, 6, H,
    isZariskiClosed_compl_nonvanishing_fin H (fun m => ⟨6, hHhom m⟩), ?_, hHhom, ?_⟩
  · -- r.1 ∈ U: at (P, Q) all three factor laws and prefactors are nonzero!
    rw [hr]
    rcases Function.ne_iff.mp hL₁ne with ⟨i₁, hi₁⟩
    rcases Function.ne_iff.mp hL₂ne with ⟨i₂, hi₂⟩
    rcases Function.ne_iff.mp hL₃ne with ⟨i₃, hi₃⟩
    refine ⟨triIdx (i₁, i₂, i₃), ?_⟩
    have hXne := tripleSegreVec_ne_zero P₁.1.rep_nonzero P₂.1.rep_nonzero P₃.1.rep_nonzero
    have hYne := tripleSegreVec_ne_zero Q₁.1.rep_nonzero Q₂.1.rep_nonzero Q₃.1.rep_nonzero
    rcases rep_eq_smul_of_mk hXne with ⟨cX, hcX, hrepX⟩
    rcases rep_eq_smul_of_mk hYne with ⟨cY, hcY, hrepY⟩
    have hsne : segreVec (aPoint P₁ P₂ P₃).1.rep (aPoint Q₁ Q₂ Q₃).1.rep ≠ 0 := by
      intro hz
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha₁ ha₂) ha₃)
        (mul_ne_zero (mul_ne_zero hb₁ hb₂) hb₃) (by
      have h0 := congrFun hz (segreEquiv 26 26 (triIdx (a₁, a₂, a₃), triIdx (b₁, b₂, b₃)))
      simp only [segreVec, Equiv.symm_apply_apply, aPoint, tripleSegre, hrepX, hrepY,
        Pi.smul_apply, smul_eq_mul, tripleSegreVec_apply, Pi.zero_apply] at h0
      have hcx : cX * cY ≠ 0 := mul_ne_zero hcX hcY
      have hfac : (cX * cY) * ((P₁.1.rep a₁ * P₂.1.rep a₂ * P₃.1.rep a₃) *
          (Q₁.1.rep b₁ * Q₂.1.rep b₂ * Q₃.1.rep b₃)) = 0 := by linear_combination h0
      exact (mul_eq_zero.mp hfac).resolve_left hcx)
    rcases rep_eq_smul_of_mk hsne with ⟨cS, hcS, hrepS⟩
    have hrepA : (aPoint P₁ P₂ P₃).1.rep =
        cX • tripleSegreVec P₁.1.rep P₂.1.rep P₃.1.rep := hrepX
    have hrepB : (aPoint Q₁ Q₂ Q₃).1.rep =
        cY • tripleSegreVec Q₁.1.rep Q₂.1.rep Q₃.1.rep := hrepY
    rw [HomogZeroAt, segreMap, hrepS, hrepA, hrepB,
      segreVec_smul_left, segreVec_smul_right, smul_smul, smul_smul,
      homog_eval_smul (hHhom (triIdx (i₁, i₂, i₃)))]
    simp only [H, Equiv.symm_apply_apply, map_mul, M₁, M₂, M₃,
      eval_blFactor1 _ _ _ _ L₁ hL₁hom, eval_blFactor2 _ _ _ _ L₂ hL₂hom,
      eval_blFactor3 _ _ _ _ L₃ hL₃hom]
    have hpre1 : (P₂.1.rep a₂ * P₃.1.rep a₃ * Q₂.1.rep b₂ * Q₃.1.rep b₃) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero ha₂ ha₃) hb₂) hb₃)
    have hpre2 : (P₁.1.rep a₁ * P₃.1.rep a₃ * Q₁.1.rep b₁ * Q₃.1.rep b₃) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero ha₁ ha₃) hb₁) hb₃)
    have hpre3 : (P₁.1.rep a₁ * P₂.1.rep a₂ * Q₁.1.rep b₁ * Q₂.1.rep b₂) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero ha₁ ha₂) hb₁) hb₂)
    exact mul_ne_zero (pow_ne_zero 6 (mul_ne_zero (mul_ne_zero hcS hcX) hcY))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hpre1 hi₁) (mul_ne_zero hpre2 hi₂))
        (mul_ne_zero hpre3 hi₃))
  · -- On any q ∈ U, H evaluates to a nonzero scalar multiple of g(q)!
    intro q hqU
    rcases q.2 with ⟨B₁, B₂, hq⟩
    rcases B₁.2 with ⟨X₁, X₂, X₃, hB₁⟩
    rcases B₂.2 with ⟨Y₁, Y₂, Y₃, hB₂⟩
    have hB₁' : B₁ = aPoint X₁ X₂ X₃ := Subtype.ext hB₁
    have hB₂' : B₂ = aPoint Y₁ Y₂ Y₃ := Subtype.ext hB₂
    subst hB₁'; subst hB₂'
    have hqsub : q = ⟨segreMap (aPoint X₁ X₂ X₃).1 (aPoint Y₁ Y₂ Y₃).1,
        ⟨aPoint X₁ X₂ X₃, aPoint Y₁ Y₂ Y₃, rfl⟩⟩ := Subtype.ext hq
    subst hqsub
    rcases hqU with ⟨m₀, hm₀⟩
    have hqne : (fun m => eval (segreMap (aPoint X₁ X₂ X₃).1 (aPoint Y₁ Y₂ Y₃).1).rep (H m)) ≠ 0 :=
      fun hz => hm₀ (congrFun hz m₀)
    refine ⟨hqne, ?_⟩
    rw [hg_app, aPoint_add]
    rcases hEvalH X₁ X₂ X₃ Y₁ Y₂ Y₃ with ⟨c, hc, d, hval⟩
    have hcd : c * d ≠ 0 := by
      intro h0
      apply hqne
      simpa [h0] using hval
    change tripleSegre (X₁ + Y₁).1 (X₂ + Y₂).1 (X₃ + Y₃).1 = _
    unfold tripleSegre
    rw [mk_eq_mk_iff_exists_ne_zero]
    refine ⟨(c * d)⁻¹, inv_ne_zero hcd, ?_⟩
    rw [hval, smul_smul, inv_mul_cancel₀ hcd, one_smul]

/-- The complex projective abelian threefold `A = E × E × E ⊆ ℙ²⁶(ℂ)`. -/
noncomputable def A_var : AbelianVariety where
  ambDim := 26
  dim := 3
  carrier := ACarrier
  closed := isZariskiClosed_A
  irreducible := isZariskiIrreducible_A
  smooth := isSmoothOfDim_A
  groupInst := aAddCommGroup
  add_regular := aAdd_regular
  neg_regular := aNeg_regular

/-! ### Section 4A: Double Covers `π₁, π₂, π₃ : E → ℙ¹`, Curve `C ⊆ A`, Closedness & Smoothness -/

lemma vec10_ne_zero : (![(1 : ℂ), 0] : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)

lemma vecX1_ne_zero (x : ℂ) : (![x, (1 : ℂ)] : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 1)

/-- Degree-1 and degree-2 homogeneous pairs representing `x : E → ℙ¹(ℂ)`:
pair `0` is `(X, Z)` (nonzero on `E \ {O}`), pair `1` is `(Y², X² - Z²)` (nonzero on `O`). -/
def ePair (p : Fin 2) (v : Fin 3 → ℂ) : Fin 2 → ℂ :=
  if p = 0 then ![v 0, v 2] else ![v 1 ^ 2, v 0 ^ 2 - v 2 ^ 2]

lemma ePair_smul (p : Fin 2) (c : ℂ) (v : Fin 3 → ℂ) :
    ePair p (c • v) = (if p = 0 then c else c ^ 2) • ePair p v := by
  ext j
  fin_cases p <;> fin_cases j <;> simp [ePair] <;> ring

lemma ePair_cross_zero {v : Fin 3 → ℂ} (hE : eval v F_E = 0) (p q : Fin 2) :
    ePair p v 0 * ePair q v 1 - ePair p v 1 * ePair q v 0 = 0 := by
  rw [eval_F_E] at hE
  fin_cases p <;> fin_cases q <;> simp [ePair]
  · ring
  · linear_combination -hE
  · linear_combination hE
  · ring

lemma ePair0_ne_zero_of_ne_O {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (hO : Projectivization.mk ℂ v hv ≠ ePointO.1) : ePair 0 v ≠ 0 := by
  intro hz
  have hv0 : v 0 = 0 := by simpa [ePair] using congrFun hz 0
  have hv2 : v 2 = 0 := by simpa [ePair] using congrFun hz 1
  have hv1 : v 1 ≠ 0 := by
    intro h1
    apply hv; ext k; fin_cases k <;> simp [hv0, h1, hv2]
  apply hO
  change Projectivization.mk ℂ v hv = Projectivization.mk ℂ ![0, 1, 0] vecO_ne_zero
  rw [mk_eq_mk_iff_exists_ne_zero]
  refine ⟨v 1, hv1, ?_⟩
  ext k; fin_cases k <;> simp [hv0, hv2]

lemma ePair1_ne_zero_of_eq_O {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (hO : Projectivization.mk ℂ v hv = ePointO.1) : ePair 1 v ≠ 0 := by
  change Projectivization.mk ℂ v hv = Projectivization.mk ℂ ![0, 1, 0] vecO_ne_zero at hO
  rw [mk_eq_mk_iff_exists_ne_zero] at hO
  rcases hO with ⟨c, hc, hcw⟩
  have hv1 : v 1 = c := by simpa using (congrFun hcw 1).symm
  intro hz
  have h1 : v 1 ^ 2 = 0 := by simpa [ePair] using congrFun hz 0
  rw [hv1] at h1
  exact hc ((pow_eq_zero_iff (by norm_num)).mp h1)

lemma exists_ePair_ne_zero (P : ECarrier) : ∃ p : Fin 2, ePair p P.1.rep ≠ 0 := by
  by_cases hO : P = ePointO
  · refine ⟨1, ePair1_ne_zero_of_eq_O P.1.rep_nonzero ?_⟩
    rw [Projectivization.mk_rep, hO]
  · refine ⟨0, ePair0_ne_zero_of_ne_O P.1.rep_nonzero ?_⟩
    rw [Projectivization.mk_rep]
    exact fun h => hO (Subtype.ext h)

lemma ePair1_ne_zero_of_not_ePair0 (P : ECarrier) (h : ¬ ePair 0 P.1.rep ≠ 0) :
    ePair 1 P.1.rep ≠ 0 :=
  ePair1_ne_zero_of_eq_O P.1.rep_nonzero (by
    by_contra hne
    exact h (ePair0_ne_zero_of_ne_O P.1.rep_nonzero hne))

/-- Canonical `x`-coordinate map `E → ℙ¹(ℂ)`. -/
noncomputable def xProj (P : ECarrier) : ProjSpace 1 :=
  if h : ePair 0 P.1.rep ≠ 0 then Projectivization.mk ℂ (ePair 0 P.1.rep) h
  else Projectivization.mk ℂ (ePair 1 P.1.rep) (ePair1_ne_zero_of_not_ePair0 P h)

lemma xProj_eq_mk_ePair {P : ECarrier} {p : Fin 2} {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (hPv : P.1 = Projectivization.mk ℂ v hv) (hp : ePair p v ≠ 0) :
    xProj P = Projectivization.mk ℂ (ePair p v) hp := by
  rcases rep_eq_smul_of_mk hv with ⟨c, hc, hrep⟩
  have hrepP : P.1.rep = c • v := by rw [hPv, hrep]
  have hEv : eval v F_E = 0 := by
    have hP2 : eval P.1.rep F_E = 0 := P.2
    rw [hrepP, homog_eval_smul F_E_isHomogeneous, mul_eq_zero] at hP2
    exact hP2.resolve_left (pow_ne_zero 3 hc)
  have hmk_eq : ∀ {q : Fin 2} (hq : ePair q P.1.rep ≠ 0),
      Projectivization.mk ℂ (ePair q P.1.rep) hq = Projectivization.mk ℂ (ePair p v) hp := by
    intro q hq
    have hcr := ePair_cross_zero hEv q p
    have hqv : ePair q P.1.rep = (if q = 0 then c else c ^ 2) • ePair q v := by
      rw [hrepP, ePair_smul]
    have hsc : (if q = 0 then c else c ^ 2) ≠ 0 := by
      split_ifs <;> [exact hc; exact pow_ne_zero 2 hc]
    have hqv_ne : ePair q v ≠ 0 := fun h0 => hq (by rw [hqv, h0, smul_zero])
    rw [mk_eq_mk_iff_exists_ne_zero]
    by_cases hp0 : ePair p v 0 ≠ 0
    · have hq0 : ePair q v 0 ≠ 0 := by
        intro hz
        rw [hz, zero_mul, zero_sub, neg_eq_zero] at hcr
        have hq1 : ePair q v 1 = 0 := (mul_eq_zero.mp hcr).resolve_right hp0
        apply hqv_ne; ext j; fin_cases j <;> simp [hz, hq1]
      refine ⟨(if q = 0 then c else c ^ 2) * (ePair q v 0 / ePair p v 0),
        mul_ne_zero hsc (div_ne_zero hq0 hp0), ?_⟩
      rw [hqv]; ext j; fin_cases j
      · change (if q = 0 then c else c ^ 2) * (ePair q v 0 / ePair p v 0) * ePair p v 0 =
          (if q = 0 then c else c ^ 2) * ePair q v 0
        field_simp [hp0]
      · change (if q = 0 then c else c ^ 2) * (ePair q v 0 / ePair p v 0) * ePair p v 1 =
          (if q = 0 then c else c ^ 2) * ePair q v 1
        field_simp [hp0]; linear_combination hcr
    · push Not at hp0
      have hp1 : ePair p v 1 ≠ 0 := fun hz => hp (by ext j; fin_cases j <;> simp [hp0, hz])
      have hq0 : ePair q v 0 = 0 := by
        rw [hp0, mul_zero, sub_zero] at hcr
        exact (mul_eq_zero.mp hcr).resolve_right hp1
      have hq1 : ePair q v 1 ≠ 0 := fun hz =>
        hqv_ne (by ext j; fin_cases j <;> simp [hq0, hz])
      refine ⟨(if q = 0 then c else c ^ 2) * (ePair q v 1 / ePair p v 1),
        mul_ne_zero hsc (div_ne_zero hq1 hp1), ?_⟩
      rw [hqv]; ext j; fin_cases j
      · simp [hp0, hq0]
      · change (if q = 0 then c else c ^ 2) * (ePair q v 1 / ePair p v 1) * ePair p v 1 =
          (if q = 0 then c else c ^ 2) * ePair q v 1
        field_simp [hp1]
  unfold xProj
  split_ifs with h0
  · exact hmk_eq h0
  · exact hmk_eq _

lemma xProj_O : xProj ePointO = Projectivization.mk ℂ ![1, 0] vec10_ne_zero := by
  have h1 : ePair 1 ![0, 1, 0] ≠ 0 := by
    intro hz; exact one_ne_zero (α := ℂ) (by simpa [ePair] using congrFun hz 0)
  rw [xProj_eq_mk_ePair vecO_ne_zero rfl h1, mk_eq_mk_iff_exists_ne_zero]
  refine ⟨1, one_ne_zero, ?_⟩
  ext j; fin_cases j <;> simp [ePair]

lemma xProj_aff (x y : ℂ) (h : y ^ 2 = x ^ 3 - x) :
    xProj (ePointAff x y h) = Projectivization.mk ℂ ![x, 1] (vecX1_ne_zero x) := by
  have h0 : ePair 0 ![x, y, 1] ≠ 0 := by
    intro hz; exact one_ne_zero (α := ℂ) (by simpa [ePair] using congrFun hz 1)
  rw [xProj_eq_mk_ePair (vecAff_ne_zero x y) rfl h0, mk_eq_mk_iff_exists_ne_zero]
  refine ⟨1, one_ne_zero, ?_⟩
  ext j; fin_cases j <;> simp [ePair]

lemma xProj_neg (P : ECarrier) : xProj (-P) = xProj P := by
  rcases ePoint_cases P with rfl | ⟨x, y, h, rfl⟩
  · rw [eNeg_O]
  · rw [eNeg_aff, xProj_aff, xProj_aff]

lemma xProj_eq_iff (P Q : ECarrier) : xProj P = xProj Q ↔ P = Q ∨ P = -Q := by
  constructor
  · intro hEq
    rcases ePoint_cases P with rfl | ⟨x₁, y₁, h₁, rfl⟩
    · rcases ePoint_cases Q with rfl | ⟨x₂, y₂, h₂, rfl⟩
      · exact Or.inl rfl
      · rw [xProj_O, xProj_aff, mk_eq_mk_iff_exists_ne_zero] at hEq
        rcases hEq with ⟨c, hc, hcw⟩
        exact absurd (by simpa using congrFun hcw 1) hc
    · rcases ePoint_cases Q with rfl | ⟨x₂, y₂, h₂, rfl⟩
      · rw [xProj_aff, xProj_O, mk_eq_mk_iff_exists_ne_zero] at hEq
        rcases hEq with ⟨c, hc, hcw⟩
        exact absurd (by simpa using congrFun hcw 1) (one_ne_zero (α := ℂ))
      · rw [xProj_aff, xProj_aff, mk_eq_mk_iff_exists_ne_zero] at hEq
        rcases hEq with ⟨c, _, hcw⟩
        have hc1 : c = 1 := by simpa using congrFun hcw 1
        subst hc1
        have hx : x₂ = x₁ := by simpa using congrFun hcw 0
        subst hx
        have hy2 : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination h₁ - h₂
        rcases mul_eq_zero.mp hy2 with hy_eq | hy_neg
        · left; have : y₁ = y₂ := sub_eq_zero.mp hy_eq; subst this; rfl
        · right; rw [eNeg_aff]
          have : y₁ = -y₂ := eq_neg_of_add_eq_zero_left hy_neg; subst this; rfl
  · rintro (rfl | rfl)
    · rfl
    · exact xProj_neg Q

lemma xProj_surjective : Function.Surjective xProj := by
  intro t
  by_cases ht1 : t.rep 1 = 0
  · refine ⟨ePointO, ?_⟩
    rw [xProj_O, ← Projectivization.mk_rep t, mk_eq_mk_iff_exists_ne_zero]
    have ht0 : t.rep 0 ≠ 0 := fun h0 => t.rep_nonzero (by ext j; fin_cases j <;> simp [h0, ht1])
    refine ⟨(t.rep 0)⁻¹, inv_ne_zero ht0, ?_⟩
    ext j; fin_cases j <;> simp [ht1, inv_mul_cancel₀ ht0]
  · let x := t.rep 0 / t.rep 1
    rcases complex_exists_sq (x ^ 3 - x) with ⟨y, hy⟩
    refine ⟨ePointAff x y hy, ?_⟩
    rw [xProj_aff, ← Projectivization.mk_rep t, mk_eq_mk_iff_exists_ne_zero]
    refine ⟨(t.rep 1)⁻¹, inv_ne_zero ht1, ?_⟩
    ext j; fin_cases j <;> simp [x, div_eq_inv_mul, inv_mul_cancel₀ ht1]

/-- Möbius transformation `[A : B] ↦ [a A + b B : c A + d B]` on `ℙ¹(ℂ)` for `a d - b c ≠ 0`. -/
def mobiusVec (a b c d : ℂ) (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![a * v 0 + b * v 1, c * v 0 + d * v 1]

lemma mobiusVec_ne_zero {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    mobiusVec a b c d v ≠ 0 := by
  intro hz
  have h0 : a * v 0 + b * v 1 = 0 := by simpa [mobiusVec] using congrFun hz 0
  have h1 : c * v 0 + d * v 1 = 0 := by simpa [mobiusVec] using congrFun hz 1
  have hv0 : (a * d - b * c) * v 0 = 0 := by linear_combination d * h0 - b * h1
  have hv1 : (a * d - b * c) * v 1 = 0 := by linear_combination -c * h0 + a * h1
  apply hv; ext j; fin_cases j
  · exact (mul_eq_zero.mp hv0).resolve_left hdet
  · exact (mul_eq_zero.mp hv1).resolve_left hdet

noncomputable def mobius (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) (p : ProjSpace 1) : ProjSpace 1 :=
  Projectivization.mk ℂ (mobiusVec a b c d p.rep) (mobiusVec_ne_zero hdet p.rep_nonzero)

lemma mobius_mk {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    mobius a b c d hdet (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (mobiusVec a b c d v) (mobiusVec_ne_zero hdet hv) := by
  unfold mobius
  rcases rep_eq_smul_of_mk hv with ⟨s, hs, hrep⟩
  rw [mk_eq_mk_iff_exists_ne_zero]
  refine ⟨s, hs, ?_⟩
  rw [hrep]
  ext j; fin_cases j <;> simp [mobiusVec] <;> ring

lemma mobius_bijective {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    Function.Bijective (mobius a b c d hdet) := by
  have hdet' : d * a - (-b) * (-c) ≠ 0 := by
    intro hz; apply hdet; linear_combination hz
  have hL : ∀ p, mobius d (-b) (-c) a hdet' (mobius a b c d hdet p) = p := by
    intro p
    rw [show mobius a b c d hdet p = Projectivization.mk ℂ (mobiusVec a b c d p.rep)
        (mobiusVec_ne_zero hdet p.rep_nonzero) from rfl,
      mobius_mk, ← Projectivization.mk_rep p, mk_eq_mk_iff_exists_ne_zero]
    refine ⟨a * d - b * c, hdet, ?_⟩
    ext j; fin_cases j <;> simp [mobiusVec] <;> ring
  have hR : ∀ p, mobius a b c d hdet (mobius d (-b) (-c) a hdet' p) = p := by
    intro p
    rw [show mobius d (-b) (-c) a hdet' p = Projectivization.mk ℂ (mobiusVec d (-b) (-c) a p.rep)
        (mobiusVec_ne_zero hdet' p.rep_nonzero) from rfl,
      mobius_mk, ← Projectivization.mk_rep p, mk_eq_mk_iff_exists_ne_zero]
    refine ⟨a * d - b * c, hdet, ?_⟩
    ext j; fin_cases j <;> simp [mobiusVec] <;> ring
  exact ⟨Function.LeftInverse.injective hL, Function.RightInverse.surjective hR⟩

lemma det_pi2 : (3 : ℂ) * (-2) - (-5) * 1 ≠ 0 := by norm_num
lemma det_pi3 : (6 : ℂ) * (-2) - (-11) * 1 ≠ 0 := by norm_num

/-- The three Möbius-shifted double covers `π₁, π₂, π₃ : E → ℙ¹(ℂ)` with pairwise disjoint branch
loci `B₁ = {-1, 0, 1, ∞}`, `B₂ = {2, 5/2, 8/3, 3}`, `B₃ = {5, 11/2, 17/3, 6}`. -/
noncomputable def pi1 (P : ECarrier) : ProjSpace 1 := xProj P
noncomputable def pi2 (P : ECarrier) : ProjSpace 1 := mobius 3 (-5) 1 (-2) det_pi2 (xProj P)
noncomputable def pi3 (P : ECarrier) : ProjSpace 1 := mobius 6 (-11) 1 (-2) det_pi3 (xProj P)

lemma pi1_surjective : Function.Surjective pi1 := xProj_surjective
lemma pi2_surjective : Function.Surjective pi2 := (mobius_bijective det_pi2).2.comp xProj_surjective
lemma pi3_surjective : Function.Surjective pi3 := (mobius_bijective det_pi3).2.comp xProj_surjective

lemma pi1_neg (P : ECarrier) : pi1 (-P) = pi1 P := xProj_neg P
lemma pi2_neg (P : ECarrier) : pi2 (-P) = pi2 P := by simp [pi2, xProj_neg]
lemma pi3_neg (P : ECarrier) : pi3 (-P) = pi3 P := by simp [pi3, xProj_neg]

/-- Cross-product criterion for `π₁(P) = π₂(Q)` via nonvanishing pairs `ePair p₁, p₂`. -/
lemma pi1_eq_pi2_iff_cross {P Q : ECarrier} {p₁ p₂ : Fin 2}
    {u v : Fin 3 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hPu : P.1 = Projectivization.mk ℂ u hu) (hQv : Q.1 = Projectivization.mk ℂ v hv)
    (hp₁ : ePair p₁ u ≠ 0) (hp₂ : ePair p₂ v ≠ 0) :
    pi1 P = pi2 Q ↔
      ePair p₁ u 0 * (ePair p₂ v 0 - 2 * ePair p₂ v 1) -
        ePair p₁ u 1 * (3 * ePair p₂ v 0 - 5 * ePair p₂ v 1) = 0 := by
  rw [pi1, pi2, xProj_eq_mk_ePair hu hPu hp₁, xProj_eq_mk_ePair hv hQv hp₂,
    mobius_mk det_pi2 hp₂, mk_eq_mk_iff_exists_ne_zero]
  set A₁ := ePair p₁ u 0; set B₁ := ePair p₁ u 1
  set A₂ := 3 * ePair p₂ v 0 - 5 * ePair p₂ v 1
  set B₂ := ePair p₂ v 0 - 2 * ePair p₂ v 1
  have hmv : mobiusVec 3 (-5) 1 (-2) (ePair p₂ v) = ![A₂, B₂] := by
    ext j; fin_cases j <;> simp [mobiusVec, A₂, B₂] <;> ring
  have hne₂ : (![A₂, B₂] : Fin 2 → ℂ) ≠ 0 := by
    rw [← hmv]; exact mobiusVec_ne_zero det_pi2 hp₂
  rw [hmv]
  constructor
  · rintro ⟨c, _, hcw⟩
    have h0 : c * A₂ = A₁ := by simpa using congrFun hcw 0
    have h1 : c * B₂ = B₁ := by simpa using congrFun hcw 1
    linear_combination -B₂ * h0 + A₂ * h1
  · intro hcr
    by_cases hA₂ : A₂ ≠ 0
    · have hA₁ : A₁ ≠ 0 := by
        intro hz; rw [hz, zero_mul, zero_sub, neg_eq_zero] at hcr
        have hB₁ : B₁ = 0 := (mul_eq_zero.mp hcr).resolve_right hA₂
        exact hp₁ (by ext j; fin_cases j <;> simp [A₁, B₁, hz, hB₁])
      refine ⟨A₁ / A₂, div_ne_zero hA₁ hA₂, ?_⟩
      ext j; fin_cases j
      · change (A₁ / A₂) * A₂ = A₁; field_simp [hA₂]
      · change (A₁ / A₂) * B₂ = B₁; field_simp [hA₂]; linear_combination hcr
    · push Not at hA₂
      have hB₂ : B₂ ≠ 0 := fun hz => hne₂ (by ext j; fin_cases j <;> simp [hA₂, hz])
      have hA₁ : A₁ = 0 := by
        rw [hA₂, mul_zero, sub_zero] at hcr
        exact (mul_eq_zero.mp hcr).resolve_right hB₂
      have hB₁ : B₁ ≠ 0 := fun hz => hp₁ (by ext j; fin_cases j <;> simp [A₁, B₁, hA₁, hz])
      refine ⟨B₁ / B₂, div_ne_zero hB₁ hB₂, ?_⟩
      ext j; fin_cases j
      · change (B₁ / B₂) * A₂ = A₁; simp [hA₁, hA₂]
      · change (B₁ / B₂) * B₂ = B₁; field_simp [hB₂]

/-- Cross-product criterion for `π₁(P) = π₃(R)` via nonvanishing pairs `ePair p₁, p₃`. -/
lemma pi1_eq_pi3_iff_cross {P R : ECarrier} {p₁ p₃ : Fin 2}
    {u w : Fin 3 → ℂ} (hu : u ≠ 0) (hw : w ≠ 0)
    (hPu : P.1 = Projectivization.mk ℂ u hu) (hRw : R.1 = Projectivization.mk ℂ w hw)
    (hp₁ : ePair p₁ u ≠ 0) (hp₃ : ePair p₃ w ≠ 0) :
    pi1 P = pi3 R ↔
      ePair p₁ u 0 * (ePair p₃ w 0 - 2 * ePair p₃ w 1) -
        ePair p₁ u 1 * (6 * ePair p₃ w 0 - 11 * ePair p₃ w 1) = 0 := by
  rw [pi1, pi3, xProj_eq_mk_ePair hu hPu hp₁, xProj_eq_mk_ePair hw hRw hp₃,
    mobius_mk det_pi3 hp₃, mk_eq_mk_iff_exists_ne_zero]
  set A₁ := ePair p₁ u 0; set B₁ := ePair p₁ u 1
  set A₃ := 6 * ePair p₃ w 0 - 11 * ePair p₃ w 1
  set B₃ := ePair p₃ w 0 - 2 * ePair p₃ w 1
  have hmv : mobiusVec 6 (-11) 1 (-2) (ePair p₃ w) = ![A₃, B₃] := by
    ext j; fin_cases j <;> simp [mobiusVec, A₃, B₃] <;> ring
  have hne₃ : (![A₃, B₃] : Fin 2 → ℂ) ≠ 0 := by
    rw [← hmv]; exact mobiusVec_ne_zero det_pi3 hp₃
  rw [hmv]
  constructor
  · rintro ⟨c, _, hcw⟩
    have h0 : c * A₃ = A₁ := by simpa using congrFun hcw 0
    have h1 : c * B₃ = B₁ := by simpa using congrFun hcw 1
    linear_combination -B₃ * h0 + A₃ * h1
  · intro hcr
    by_cases hA₃ : A₃ ≠ 0
    · have hA₁ : A₁ ≠ 0 := by
        intro hz; rw [hz, zero_mul, zero_sub, neg_eq_zero] at hcr
        have hB₁ : B₁ = 0 := (mul_eq_zero.mp hcr).resolve_right hA₃
        exact hp₁ (by ext j; fin_cases j <;> simp [A₁, B₁, hz, hB₁])
      refine ⟨A₁ / A₃, div_ne_zero hA₁ hA₃, ?_⟩
      ext j; fin_cases j
      · change (A₁ / A₃) * A₃ = A₁; field_simp [hA₃]
      · change (A₁ / A₃) * B₃ = B₁; field_simp [hA₃]; linear_combination hcr
    · push Not at hA₃
      have hB₃ : B₃ ≠ 0 := fun hz => hne₃ (by ext j; fin_cases j <;> simp [hA₃, hz])
      have hA₁ : A₁ = 0 := by
        rw [hA₃, mul_zero, sub_zero] at hcr
        exact (mul_eq_zero.mp hcr).resolve_right hB₃
      have hB₁ : B₁ ≠ 0 := fun hz => hp₁ (by ext j; fin_cases j <;> simp [A₁, B₁, hA₁, hz])
      refine ⟨B₁ / B₃, div_ne_zero hB₁ hB₃, ?_⟩
      ext j; fin_cases j
      · change (B₁ / B₃) * A₃ = A₁; simp [hA₁, hA₃]
      · change (B₁ / B₃) * B₃ = B₁; field_simp [hB₃]

lemma pi1_eq_pi2_implies_all_cross {P Q : ECarrier} (h : pi1 P = pi2 Q) (p₁ p₂ : Fin 2) :
    ePair p₁ P.1.rep 0 * (ePair p₂ Q.1.rep 0 - 2 * ePair p₂ Q.1.rep 1) -
      ePair p₁ P.1.rep 1 * (3 * ePair p₂ Q.1.rep 0 - 5 * ePair p₂ Q.1.rep 1) = 0 := by
  by_cases hp₁ : ePair p₁ P.1.rep = 0
  · simp [hp₁]
  · by_cases hp₂ : ePair p₂ Q.1.rep = 0
    · simp [hp₂]
    · exact (pi1_eq_pi2_iff_cross P.1.rep_nonzero Q.1.rep_nonzero
        (Projectivization.mk_rep _).symm (Projectivization.mk_rep _).symm hp₁ hp₂).mp h

lemma pi1_eq_pi3_implies_all_cross {P R : ECarrier} (h : pi1 P = pi3 R) (p₁ p₃ : Fin 2) :
    ePair p₁ P.1.rep 0 * (ePair p₃ R.1.rep 0 - 2 * ePair p₃ R.1.rep 1) -
      ePair p₁ P.1.rep 1 * (6 * ePair p₃ R.1.rep 0 - 11 * ePair p₃ R.1.rep 1) = 0 := by
  by_cases hp₁ : ePair p₁ P.1.rep = 0
  · simp [hp₁]
  · by_cases hp₃ : ePair p₃ R.1.rep = 0
    · simp [hp₃]
    · exact (pi1_eq_pi3_iff_cross P.1.rep_nonzero R.1.rep_nonzero
        (Projectivization.mk_rep _).symm (Projectivization.mk_rep _).symm hp₁ hp₃).mp h

/-- Carrier of the fiber-product curve `C = E ×_{ℙ¹} E ×_{ℙ¹} E ⊆ A ⊆ ℙ²⁶(ℂ)`. -/
def CCarrier : Set (ProjSpace 26) :=
  {s | ∃ P Q R : ECarrier, s = tripleSegre P.1 Q.1 R.1 ∧ pi1 P = pi2 Q ∧ pi1 P = pi3 R}

lemma CCarrier_subset_ACarrier : CCarrier ⊆ ACarrier := by
  rintro s ⟨P, Q, R, rfl, _, _⟩
  exact ⟨P, Q, R, rfl⟩

lemma aPoint_mem_C_iff (P Q R : ECarrier) :
    (aPoint P Q R).1 ∈ CCarrier ↔ pi1 P = pi2 Q ∧ pi1 P = pi3 R := by
  constructor
  · rintro ⟨P', Q', R', heq, h12, h13⟩
    rcases tripleSegre_inj heq with ⟨hP, hQ, hR⟩
    have : P = P' := Subtype.ext hP
    have : Q = Q' := Subtype.ext hQ
    have : R = R' := Subtype.ext hR
    subst_vars
    exact ⟨h12, h13⟩
  · rintro ⟨h12, h13⟩
    exact ⟨P, Q, R, rfl, h12, h13⟩

/-! #### Zariski-Closedness of `C` via Degree-1 & Degree-2 Homogeneous Equations in `ℙ²⁶` -/

/-- Homogeneous matching polynomials on `ℙ²⁶` for `π₁(P) = mobius(α, β, 1, -2)(x(Q))` across all
4 pair choices `(p₁, p₂) ∈ {0, 1}²`, all of degree 1 or 2! -/
noncomputable def match12Homog (α β : ℂ) (p₁ p₂ : Fin 2) (i j k : Fin 3) :
    MvPolynomial (Fin 27) ℂ :=
  if p₁ = 0 ∧ p₂ = 0 then
    X (triIdx (0, 0, k)) - C 2 * X (triIdx (0, 2, k)) -
      C α * X (triIdx (2, 0, k)) - C β * X (triIdx (2, 2, k))
  else if p₁ = 1 ∧ p₂ = 0 then
    (X (triIdx (1, 0, k)) - C 2 * X (triIdx (1, 2, k))) * X (triIdx (1, j, k)) -
      (C α * X (triIdx (0, 0, k)) + C β * X (triIdx (0, 2, k))) * X (triIdx (0, j, k)) +
      (C α * X (triIdx (2, 0, k)) + C β * X (triIdx (2, 2, k))) * X (triIdx (2, j, k))
  else if p₁ = 0 ∧ p₂ = 1 then
    X (triIdx (0, 1, k)) * X (triIdx (i, 1, k)) -
      C 2 * (X (triIdx (0, 0, k)) * X (triIdx (i, 0, k)) -
        X (triIdx (0, 2, k)) * X (triIdx (i, 2, k))) -
      C α * (X (triIdx (2, 1, k)) * X (triIdx (i, 1, k))) -
      C β * (X (triIdx (2, 0, k)) * X (triIdx (i, 0, k)) -
        X (triIdx (2, 2, k)) * X (triIdx (i, 2, k)))
  else
    X (triIdx (1, 1, k)) ^ 2 - C 2 * (X (triIdx (1, 0, k)) ^ 2 - X (triIdx (1, 2, k)) ^ 2) -
      C α * (X (triIdx (0, 1, k)) ^ 2 - X (triIdx (2, 1, k)) ^ 2) -
      C β * ((X (triIdx (0, 0, k)) ^ 2 - X (triIdx (0, 2, k)) ^ 2) -
        (X (triIdx (2, 0, k)) ^ 2 - X (triIdx (2, 2, k)) ^ 2))

noncomputable def match13Homog (α β : ℂ) (p₁ p₃ : Fin 2) (i j k : Fin 3) :
    MvPolynomial (Fin 27) ℂ :=
  if p₁ = 0 ∧ p₃ = 0 then
    X (triIdx (0, j, 0)) - C 2 * X (triIdx (0, j, 2)) -
      C α * X (triIdx (2, j, 0)) - C β * X (triIdx (2, j, 2))
  else if p₁ = 1 ∧ p₃ = 0 then
    (X (triIdx (1, j, 0)) - C 2 * X (triIdx (1, j, 2))) * X (triIdx (1, j, k)) -
      (C α * X (triIdx (0, j, 0)) + C β * X (triIdx (0, j, 2))) * X (triIdx (0, j, k)) +
      (C α * X (triIdx (2, j, 0)) + C β * X (triIdx (2, j, 2))) * X (triIdx (2, j, k))
  else if p₁ = 0 ∧ p₃ = 1 then
    X (triIdx (0, j, 1)) * X (triIdx (i, j, 1)) -
      C 2 * (X (triIdx (0, j, 0)) * X (triIdx (i, j, 0)) -
        X (triIdx (0, j, 2)) * X (triIdx (i, j, 2))) -
      C α * (X (triIdx (2, j, 1)) * X (triIdx (i, j, 1))) -
      C β * (X (triIdx (2, j, 0)) * X (triIdx (i, j, 0)) -
        X (triIdx (2, j, 2)) * X (triIdx (i, j, 2)))
  else
    X (triIdx (1, j, 1)) ^ 2 - C 2 * (X (triIdx (1, j, 0)) ^ 2 - X (triIdx (1, j, 2)) ^ 2) -
      C α * (X (triIdx (0, j, 1)) ^ 2 - X (triIdx (2, j, 1)) ^ 2) -
      C β * ((X (triIdx (0, j, 0)) ^ 2 - X (triIdx (0, j, 2)) ^ 2) -
        (X (triIdx (2, j, 0)) ^ 2 - X (triIdx (2, j, 2)) ^ 2))

lemma cMul_isHomogeneous {N d : ℕ} (c : ℂ) {p : MvPolynomial (Fin (N + 1)) ℂ}
    (hp : p.IsHomogeneous d) : (C c * p).IsHomogeneous d := by
  have h := (isHomogeneous_C (Fin (N + 1)) c).mul hp
  rwa [zero_add] at h

lemma match12Homog_isHomogeneous (α β : ℂ) (p₁ p₂ : Fin 2) (i j k : Fin 3) :
    ∃ d, (match12Homog α β p₁ p₂ i j k).IsHomogeneous d := by
  have hX : ∀ m : Fin 27, (X m : MvPolynomial (Fin 27) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ
  have hXX : ∀ m₁ m₂ : Fin 27, (X m₁ * X m₂ : MvPolynomial (Fin 27) ℂ).IsHomogeneous 2 :=
    fun m₁ m₂ => (hX m₁).mul (hX m₂)
  have hX2 : ∀ m : Fin 27, (X m ^ 2 : MvPolynomial (Fin 27) ℂ).IsHomogeneous 2 := fun m => by
    have h := (hX m).pow 2; rwa [one_mul] at h
  unfold match12Homog
  split_ifs
  · exact ⟨1, (((hX _).sub (cMul_isHomogeneous _ (hX _))).sub
      (cMul_isHomogeneous _ (hX _))).sub (cMul_isHomogeneous _ (hX _))⟩
  · exact ⟨2, ((((hX _).sub (cMul_isHomogeneous _ (hX _))).mul (hX _)).sub
      (((cMul_isHomogeneous _ (hX _)).add (cMul_isHomogeneous _ (hX _))).mul (hX _))).add
      (((cMul_isHomogeneous _ (hX _)).add (cMul_isHomogeneous _ (hX _))).mul (hX _))⟩
  · exact ⟨2, (((hXX _ _).sub (cMul_isHomogeneous _ ((hXX _ _).sub (hXX _ _)))).sub
      (cMul_isHomogeneous _ (hXX _ _))).sub (cMul_isHomogeneous _ ((hXX _ _).sub (hXX _ _)))⟩
  · exact ⟨2, (((hX2 _).sub (cMul_isHomogeneous _ ((hX2 _).sub (hX2 _)))).sub
      (cMul_isHomogeneous _ ((hX2 _).sub (hX2 _)))).sub
      (cMul_isHomogeneous _ (((hX2 _).sub (hX2 _)).sub ((hX2 _).sub (hX2 _))))⟩

lemma match13Homog_isHomogeneous (α β : ℂ) (p₁ p₃ : Fin 2) (i j k : Fin 3) :
    ∃ d, (match13Homog α β p₁ p₃ i j k).IsHomogeneous d := by
  have hX : ∀ m : Fin 27, (X m : MvPolynomial (Fin 27) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ
  have hXX : ∀ m₁ m₂ : Fin 27, (X m₁ * X m₂ : MvPolynomial (Fin 27) ℂ).IsHomogeneous 2 :=
    fun m₁ m₂ => (hX m₁).mul (hX m₂)
  have hX2 : ∀ m : Fin 27, (X m ^ 2 : MvPolynomial (Fin 27) ℂ).IsHomogeneous 2 := fun m => by
    have h := (hX m).pow 2; rwa [one_mul] at h
  unfold match13Homog
  split_ifs
  · exact ⟨1, (((hX _).sub (cMul_isHomogeneous _ (hX _))).sub
      (cMul_isHomogeneous _ (hX _))).sub (cMul_isHomogeneous _ (hX _))⟩
  · exact ⟨2, ((((hX _).sub (cMul_isHomogeneous _ (hX _))).mul (hX _)).sub
      (((cMul_isHomogeneous _ (hX _)).add (cMul_isHomogeneous _ (hX _))).mul (hX _))).add
      (((cMul_isHomogeneous _ (hX _)).add (cMul_isHomogeneous _ (hX _))).mul (hX _))⟩
  · exact ⟨2, (((hXX _ _).sub (cMul_isHomogeneous _ ((hXX _ _).sub (hXX _ _)))).sub
      (cMul_isHomogeneous _ (hXX _ _))).sub (cMul_isHomogeneous _ ((hXX _ _).sub (hXX _ _)))⟩
  · exact ⟨2, (((hX2 _).sub (cMul_isHomogeneous _ ((hX2 _).sub (hX2 _)))).sub
      (cMul_isHomogeneous _ ((hX2 _).sub (hX2 _)))).sub
      (cMul_isHomogeneous _ (((hX2 _).sub (hX2 _)).sub ((hX2 _).sub (hX2 _))))⟩

lemma eval_match12Homog (α β : ℂ) (p₁ p₂ : Fin 2) (i j k : Fin 3) (u v w : Fin 3 → ℂ) :
    eval (tripleSegreVec u v w) (match12Homog α β p₁ p₂ i j k) =
      (if p₁ = 0 ∧ p₂ = 0 then w k
       else if p₁ = 1 ∧ p₂ = 0 then v j * w k ^ 2
       else if p₁ = 0 ∧ p₂ = 1 then u i * w k ^ 2
       else w k ^ 2) *
      (ePair p₁ u 0 * (ePair p₂ v 0 - 2 * ePair p₂ v 1) -
        ePair p₁ u 1 * (α * ePair p₂ v 0 + β * ePair p₂ v 1)) := by
  fin_cases p₁ <;> fin_cases p₂ <;>
    simp [match12Homog, ePair, tripleSegreVec_apply] <;> ring

lemma eval_match13Homog (α β : ℂ) (p₁ p₃ : Fin 2) (i j k : Fin 3) (u v w : Fin 3 → ℂ) :
    eval (tripleSegreVec u v w) (match13Homog α β p₁ p₃ i j k) =
      (if p₁ = 0 ∧ p₃ = 0 then v j
       else if p₁ = 1 ∧ p₃ = 0 then w k * v j ^ 2
       else if p₁ = 0 ∧ p₃ = 1 then u i * v j ^ 2
       else v j ^ 2) *
      (ePair p₁ u 0 * (ePair p₃ w 0 - 2 * ePair p₃ w 1) -
        ePair p₁ u 1 * (α * ePair p₃ w 0 + β * ePair p₃ w 1)) := by
  fin_cases p₁ <;> fin_cases p₃ <;>
    simp [match13Homog, ePair, tripleSegreVec_apply] <;> ring

lemma isZariskiClosed_C : IsZariskiClosed CCarrier := by
  let S₁₂ : Set (ProjSpace 26) :=
    {s | ∀ (p₁ p₂ : Fin 2) (i j k : Fin 3), HomogZeroAt (match12Homog 3 (-5) p₁ p₂ i j k) s}
  let S₁₃ : Set (ProjSpace 26) :=
    {s | ∀ (p₁ p₃ : Fin 2) (i j k : Fin 3), HomogZeroAt (match13Homog 6 (-11) p₁ p₃ i j k) s}
  have hS₁₂ : IsZariskiClosed S₁₂ := by
    refine ⟨Set.range (fun t : (Fin 2 × Fin 2) × (Fin 3 × Fin 3 × Fin 3) =>
        match12Homog 3 (-5) t.1.1 t.1.2 t.2.1 t.2.2.1 t.2.2.2), ?_, ?_⟩
    · rintro _ ⟨⟨⟨p₁, p₂⟩, ⟨i, j, k⟩⟩, rfl⟩
      exact match12Homog_isHomogeneous 3 (-5) p₁ p₂ i j k
    · ext s
      simp only [S₁₂, Set.mem_ofPred_eq, Set.mem_range, forall_exists_index,
        forall_apply_eq_imp_iff]
      exact ⟨fun h ⟨⟨p₁, p₂⟩, ⟨i, j, k⟩⟩ => h p₁ p₂ i j k,
        fun h p₁ p₂ i j k => h ((p₁, p₂), (i, j, k))⟩
  have hS₁₃ : IsZariskiClosed S₁₃ := by
    refine ⟨Set.range (fun t : (Fin 2 × Fin 2) × (Fin 3 × Fin 3 × Fin 3) =>
        match13Homog 6 (-11) t.1.1 t.1.2 t.2.1 t.2.2.1 t.2.2.2), ?_, ?_⟩
    · rintro _ ⟨⟨⟨p₁, p₃⟩, ⟨i, j, k⟩⟩, rfl⟩
      exact match13Homog_isHomogeneous 6 (-11) p₁ p₃ i j k
    · ext s
      simp only [S₁₃, Set.mem_ofPred_eq, Set.mem_range, forall_exists_index,
        forall_apply_eq_imp_iff]
      exact ⟨fun h ⟨⟨p₁, p₃⟩, ⟨i, j, k⟩⟩ => h p₁ p₃ i j k,
        fun h p₁ p₃ i j k => h ((p₁, p₃), (i, j, k))⟩
  have hEq : CCarrier = ACarrier ∩ (S₁₂ ∩ S₁₃) := by
    ext s
    constructor
    · rintro ⟨P, Q, R, rfl, h12, h13⟩
      refine ⟨⟨P, Q, R, rfl⟩, ?_, ?_⟩
      · intro p₁ p₂ i j k
        rcases match12Homog_isHomogeneous 3 (-5) p₁ p₂ i j k with ⟨d, hd⟩
        unfold tripleSegre
        rw [homogZeroAt_mk_iff hd, eval_match12Homog]
        have hcr := pi1_eq_pi2_implies_all_cross h12 p₁ p₂
        have hcr' : ePair p₁ P.1.rep 0 * (ePair p₂ Q.1.rep 0 - 2 * ePair p₂ Q.1.rep 1) -
            ePair p₁ P.1.rep 1 * (3 * ePair p₂ Q.1.rep 0 + -5 * ePair p₂ Q.1.rep 1) = 0 := by
          linear_combination hcr
        rw [hcr', mul_zero]
      · intro p₁ p₃ i j k
        rcases match13Homog_isHomogeneous 6 (-11) p₁ p₃ i j k with ⟨d, hd⟩
        unfold tripleSegre
        rw [homogZeroAt_mk_iff hd, eval_match13Homog]
        have hcr := pi1_eq_pi3_implies_all_cross h13 p₁ p₃
        have hcr' : ePair p₁ P.1.rep 0 * (ePair p₃ R.1.rep 0 - 2 * ePair p₃ R.1.rep 1) -
            ePair p₁ P.1.rep 1 * (6 * ePair p₃ R.1.rep 0 + -11 * ePair p₃ R.1.rep 1) = 0 := by
          linear_combination hcr
        rw [hcr', mul_zero]
    · rintro ⟨⟨P, Q, R, rfl⟩, hs12, hs13⟩
      rcases Function.ne_iff.mp P.1.rep_nonzero with ⟨i₀, hi₀⟩
      rcases Function.ne_iff.mp Q.1.rep_nonzero with ⟨j₀, hj₀⟩
      rcases Function.ne_iff.mp R.1.rep_nonzero with ⟨k₀, hk₀⟩
      rcases exists_ePair_ne_zero P with ⟨p₁, hp₁⟩
      rcases exists_ePair_ne_zero Q with ⟨p₂, hp₂⟩
      rcases exists_ePair_ne_zero R with ⟨p₃, hp₃⟩
      refine ⟨P, Q, R, rfl, ?_, ?_⟩
      · rw [pi1_eq_pi2_iff_cross P.1.rep_nonzero Q.1.rep_nonzero
          (Projectivization.mk_rep _).symm (Projectivization.mk_rep _).symm hp₁ hp₂]
        have h0 := hs12 p₁ p₂ i₀ j₀ k₀
        rcases match12Homog_isHomogeneous 3 (-5) p₁ p₂ i₀ j₀ k₀ with ⟨d, hd⟩
        unfold tripleSegre at h0
        rw [homogZeroAt_mk_iff hd, eval_match12Homog, mul_eq_zero] at h0
        have hpre : (if p₁ = 0 ∧ p₂ = 0 then R.1.rep k₀
            else if p₁ = 1 ∧ p₂ = 0 then Q.1.rep j₀ * R.1.rep k₀ ^ 2
            else if p₁ = 0 ∧ p₂ = 1 then P.1.rep i₀ * R.1.rep k₀ ^ 2
            else R.1.rep k₀ ^ 2) ≠ 0 := by
          split_ifs
          · exact hk₀
          · exact mul_ne_zero hj₀ (pow_ne_zero 2 hk₀)
          · exact mul_ne_zero hi₀ (pow_ne_zero 2 hk₀)
          · exact pow_ne_zero 2 hk₀
        linear_combination h0.resolve_left hpre
      · rw [pi1_eq_pi3_iff_cross P.1.rep_nonzero R.1.rep_nonzero
          (Projectivization.mk_rep _).symm (Projectivization.mk_rep _).symm hp₁ hp₃]
        have h0 := hs13 p₁ p₃ i₀ j₀ k₀
        rcases match13Homog_isHomogeneous 6 (-11) p₁ p₃ i₀ j₀ k₀ with ⟨d, hd⟩
        unfold tripleSegre at h0
        rw [homogZeroAt_mk_iff hd, eval_match13Homog, mul_eq_zero] at h0
        have hpre : (if p₁ = 0 ∧ p₃ = 0 then Q.1.rep j₀
            else if p₁ = 1 ∧ p₃ = 0 then R.1.rep k₀ * Q.1.rep j₀ ^ 2
            else if p₁ = 0 ∧ p₃ = 1 then P.1.rep i₀ * Q.1.rep j₀ ^ 2
            else Q.1.rep j₀ ^ 2) ≠ 0 := by
          split_ifs
          · exact hj₀
          · exact mul_ne_zero hk₀ (pow_ne_zero 2 hj₀)
          · exact mul_ne_zero hi₀ (pow_ne_zero 2 hj₀)
          · exact pow_ne_zero 2 hj₀
        linear_combination h0.resolve_left hpre
  rw [hEq]
  exact isZariskiClosed_inter isZariskiClosed_A (isZariskiClosed_inter hS₁₂ hS₁₃)

/-! #### Smoothness of `C` of Dimension 1 (in All 27 Charts via Disjoint Branch Loci) -/

/-- The 2D polynomial pair `ePair p` dehomogenized in chart `a : Fin 3`. -/
noncomputable def ePairDehom (a : Fin 3) (p : Fin 2) (j : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  if p = 0 then
    if j = 0 then dehomog a (X 0) else dehomog a (X 2)
  else
    if j = 0 then dehomog a (X 1 ^ 2) else dehomog a (X 0 ^ 2 - X 2 ^ 2)

lemma eval_ePairDehom (a : Fin 3) (p j : Fin 2) (u : Fin 2 → ℂ) :
    eval u (ePairDehom a p j) = ePair p (Fin.insertNth (α := fun _ => ℂ) a (1 : ℂ) u) j := by
  fin_cases p <;> fin_cases j <;> simp [ePairDehom, ePair, eval_dehomog]

/-- Ramification predicate on `E`: `P` is a branch point of `xProj : E → ℙ¹` iff `P = O` or
`y = 0`. -/
def IsRamifiedOnE (P : ECarrier) : Prop :=
  P = ePointO ∨ ∃ x : ℂ, ∃ h : (0 : ℂ) ^ 2 = x ^ 3 - x, P = ePointAff x 0 h

/-- Branch values of `π₁, π₂, π₃` are pairwise disjoint in `ℙ¹(ℂ)`! -/
lemma branch_disjoint_12 {P₁ P₂ : ECarrier} (h12 : pi1 P₁ = pi2 P₂) :
    ¬ IsRamifiedOnE P₁ ∨ ¬ IsRamifiedOnE P₂ := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hR1, hR2⟩
  have hval1 : ∃ x₁ : ℂ, (x₁ = 0 ∨ x₁ = 1 ∨ x₁ = -1) ∧
      pi1 P₁ = Projectivization.mk ℂ ![x₁, 1] (vecX1_ne_zero x₁) ∨
      pi1 P₁ = Projectivization.mk ℂ ![1, 0] vec10_ne_zero := by
    rcases hR1 with rfl | ⟨x₁, h₁, rfl⟩
    · exact ⟨0, Or.inr (by rw [pi1, xProj_O])⟩
    · have hfac : x₁ * (x₁ - 1) * (x₁ + 1) = 0 := by linear_combination -h₁
      have hx : x₁ = 0 ∨ x₁ = 1 ∨ x₁ = -1 := by
        rcases mul_eq_zero.mp hfac with ha | hb
        · rcases mul_eq_zero.mp ha with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hb))
      exact ⟨x₁, Or.inl ⟨hx, by rw [pi1, xProj_aff]⟩⟩
  have hval2 : ∃ t₂ : ℂ, (t₂ = 2 ∨ t₂ = 5 / 2 ∨ t₂ = 8 / 3 ∨ t₂ = 3) ∧
      pi2 P₂ = Projectivization.mk ℂ ![t₂, 1] (vecX1_ne_zero t₂) := by
    rcases hR2 with rfl | ⟨x₂, h₂, rfl⟩
    · refine ⟨3, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      rw [pi2, xProj_O, mobius_mk det_pi2, mk_eq_mk_iff_exists_ne_zero]
      exact ⟨1, one_ne_zero, by ext j; fin_cases j <;> simp [mobiusVec]⟩
    · have hfac : x₂ * (x₂ - 1) * (x₂ + 1) = 0 := by linear_combination -h₂
      have hx : x₂ = 0 ∨ x₂ = 1 ∨ x₂ = -1 := by
        rcases mul_eq_zero.mp hfac with ha | hb
        · rcases mul_eq_zero.mp ha with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hb))
      rcases hx with rfl | rfl | rfl
      · refine ⟨5 / 2, Or.inr (Or.inl rfl), ?_⟩
        rw [pi2, xProj_aff, mobius_mk det_pi2, mk_eq_mk_iff_exists_ne_zero]
        exact ⟨-2, by norm_num, by ext j; fin_cases j <;> (simp [mobiusVec]; try norm_num)⟩
      · refine ⟨2, Or.inl rfl, ?_⟩
        rw [pi2, xProj_aff, mobius_mk det_pi2, mk_eq_mk_iff_exists_ne_zero]
        exact ⟨-1, by norm_num, by ext j; fin_cases j <;> (simp [mobiusVec]; try norm_num)⟩
      · refine ⟨8 / 3, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        rw [pi2, xProj_aff, mobius_mk det_pi2, mk_eq_mk_iff_exists_ne_zero]
        exact ⟨-3, by norm_num, by ext j; fin_cases j <;> (simp [mobiusVec]; try norm_num)⟩
  rcases hval2 with ⟨t₂, ht₂, hpi2⟩
  rcases hval1 with ⟨x₁, ⟨hx₁, hpi1⟩ | hpi1⟩
  · rw [hpi1, hpi2, mk_eq_mk_iff_exists_ne_zero] at h12
    rcases h12 with ⟨c, _, hcw⟩
    have hc : c = 1 := by simpa using congrFun hcw 1
    subst hc
    have hxt : t₂ = x₁ := by simpa using congrFun hcw 0
    rcases hx₁ with rfl | rfl | rfl <;> rcases ht₂ with rfl | rfl | rfl | rfl <;> norm_num at hxt
  · rw [hpi1, hpi2, mk_eq_mk_iff_exists_ne_zero] at h12
    rcases h12 with ⟨c, hc, hcw⟩
    exact hc (by simpa using congrFun hcw 1)

lemma branch_disjoint_13 {P₁ P₃ : ECarrier} (h13 : pi1 P₁ = pi3 P₃) :
    ¬ IsRamifiedOnE P₁ ∨ ¬ IsRamifiedOnE P₃ := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hR1, hR3⟩
  have hval1 : ∃ x₁ : ℂ, (x₁ = 0 ∨ x₁ = 1 ∨ x₁ = -1) ∧
      pi1 P₁ = Projectivization.mk ℂ ![x₁, 1] (vecX1_ne_zero x₁) ∨
      pi1 P₁ = Projectivization.mk ℂ ![1, 0] vec10_ne_zero := by
    rcases hR1 with rfl | ⟨x₁, h₁, rfl⟩
    · exact ⟨0, Or.inr (by rw [pi1, xProj_O])⟩
    · have hfac : x₁ * (x₁ - 1) * (x₁ + 1) = 0 := by linear_combination -h₁
      have hx : x₁ = 0 ∨ x₁ = 1 ∨ x₁ = -1 := by
        rcases mul_eq_zero.mp hfac with ha | hb
        · rcases mul_eq_zero.mp ha with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hb))
      exact ⟨x₁, Or.inl ⟨hx, by rw [pi1, xProj_aff]⟩⟩
  have hval3 : ∃ t₃ : ℂ, (t₃ = 5 ∨ t₃ = 11 / 2 ∨ t₃ = 17 / 3 ∨ t₃ = 6) ∧
      pi3 P₃ = Projectivization.mk ℂ ![t₃, 1] (vecX1_ne_zero t₃) := by
    rcases hR3 with rfl | ⟨x₃, h₃, rfl⟩
    · refine ⟨6, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      rw [pi3, xProj_O, mobius_mk det_pi3, mk_eq_mk_iff_exists_ne_zero]
      exact ⟨1, one_ne_zero, by ext j; fin_cases j <;> simp [mobiusVec]⟩
    · have hfac : x₃ * (x₃ - 1) * (x₃ + 1) = 0 := by linear_combination -h₃
      have hx : x₃ = 0 ∨ x₃ = 1 ∨ x₃ = -1 := by
        rcases mul_eq_zero.mp hfac with ha | hb
        · rcases mul_eq_zero.mp ha with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hb))
      rcases hx with rfl | rfl | rfl
      · refine ⟨11 / 2, Or.inr (Or.inl rfl), ?_⟩
        rw [pi3, xProj_aff, mobius_mk det_pi3, mk_eq_mk_iff_exists_ne_zero]
        exact ⟨-2, by norm_num, by ext j; fin_cases j <;> (simp [mobiusVec]; try norm_num)⟩
      · refine ⟨5, Or.inl rfl, ?_⟩
        rw [pi3, xProj_aff, mobius_mk det_pi3, mk_eq_mk_iff_exists_ne_zero]
        exact ⟨-1, by norm_num, by ext j; fin_cases j <;> (simp [mobiusVec]; try norm_num)⟩
      · refine ⟨17 / 3, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        rw [pi3, xProj_aff, mobius_mk det_pi3, mk_eq_mk_iff_exists_ne_zero]
        exact ⟨-3, by norm_num, by ext j; fin_cases j <;> (simp [mobiusVec]; try norm_num)⟩
  rcases hval3 with ⟨t₃, ht₃, hpi3⟩
  rcases hval1 with ⟨x₁, ⟨hx₁, hpi1⟩ | hpi1⟩
  · rw [hpi1, hpi3, mk_eq_mk_iff_exists_ne_zero] at h13
    rcases h13 with ⟨c, _, hcw⟩
    have hc : c = 1 := by simpa using congrFun hcw 1
    subst hc
    have hxt : t₃ = x₁ := by simpa using congrFun hcw 0
    rcases hx₁ with rfl | rfl | rfl <;> rcases ht₃ with rfl | rfl | rfl | rfl <;> norm_num at hxt
  · rw [hpi1, hpi3, mk_eq_mk_iff_exists_ne_zero] at h13
    rcases h13 with ⟨c, hc, hcw⟩
    exact hc (by simpa using congrFun hcw 1)

lemma branch_disjoint_23 {P₂ P₃ : ECarrier} (h23 : pi2 P₂ = pi3 P₃) :
    ¬ IsRamifiedOnE P₂ ∨ ¬ IsRamifiedOnE P₃ := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hR2, hR3⟩
  have hval2 : ∃ t₂ : ℂ, (t₂ = 2 ∨ t₂ = 5 / 2 ∨ t₂ = 8 / 3 ∨ t₂ = 3) ∧
      pi2 P₂ = Projectivization.mk ℂ ![t₂, 1] (vecX1_ne_zero t₂) := by
    rcases hR2 with rfl | ⟨x₂, h₂, rfl⟩
    · refine ⟨3, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      rw [pi2, xProj_O, mobius_mk det_pi2, mk_eq_mk_iff_exists_ne_zero]
      exact ⟨1, one_ne_zero, by ext j; fin_cases j <;> simp [mobiusVec]⟩
    · have hfac : x₂ * (x₂ - 1) * (x₂ + 1) = 0 := by linear_combination -h₂
      have hx : x₂ = 0 ∨ x₂ = 1 ∨ x₂ = -1 := by
        rcases mul_eq_zero.mp hfac with ha | hb
        · rcases mul_eq_zero.mp ha with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hb))
      rcases hx with rfl | rfl | rfl
      · refine ⟨5 / 2, Or.inr (Or.inl rfl), ?_⟩
        rw [pi2, xProj_aff, mobius_mk det_pi2, mk_eq_mk_iff_exists_ne_zero]
        exact ⟨-2, by norm_num, by ext j; fin_cases j <;> (simp [mobiusVec]; try norm_num)⟩
      · refine ⟨2, Or.inl rfl, ?_⟩
        rw [pi2, xProj_aff, mobius_mk det_pi2, mk_eq_mk_iff_exists_ne_zero]
        exact ⟨-1, by norm_num, by ext j; fin_cases j <;> (simp [mobiusVec]; try norm_num)⟩
      · refine ⟨8 / 3, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        rw [pi2, xProj_aff, mobius_mk det_pi2, mk_eq_mk_iff_exists_ne_zero]
        exact ⟨-3, by norm_num, by ext j; fin_cases j <;> (simp [mobiusVec]; try norm_num)⟩
  have hval3 : ∃ t₃ : ℂ, (t₃ = 5 ∨ t₃ = 11 / 2 ∨ t₃ = 17 / 3 ∨ t₃ = 6) ∧
      pi3 P₃ = Projectivization.mk ℂ ![t₃, 1] (vecX1_ne_zero t₃) := by
    rcases hR3 with rfl | ⟨x₃, h₃, rfl⟩
    · refine ⟨6, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      rw [pi3, xProj_O, mobius_mk det_pi3, mk_eq_mk_iff_exists_ne_zero]
      exact ⟨1, one_ne_zero, by ext j; fin_cases j <;> simp [mobiusVec]⟩
    · have hfac : x₃ * (x₃ - 1) * (x₃ + 1) = 0 := by linear_combination -h₃
      have hx : x₃ = 0 ∨ x₃ = 1 ∨ x₃ = -1 := by
        rcases mul_eq_zero.mp hfac with ha | hb
        · rcases mul_eq_zero.mp ha with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hb))
      rcases hx with rfl | rfl | rfl
      · refine ⟨11 / 2, Or.inr (Or.inl rfl), ?_⟩
        rw [pi3, xProj_aff, mobius_mk det_pi3, mk_eq_mk_iff_exists_ne_zero]
        exact ⟨-2, by norm_num, by ext j; fin_cases j <;> (simp [mobiusVec]; try norm_num)⟩
      · refine ⟨5, Or.inl rfl, ?_⟩
        rw [pi3, xProj_aff, mobius_mk det_pi3, mk_eq_mk_iff_exists_ne_zero]
        exact ⟨-1, by norm_num, by ext j; fin_cases j <;> (simp [mobiusVec]; try norm_num)⟩
      · refine ⟨17 / 3, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
        rw [pi3, xProj_aff, mobius_mk det_pi3, mk_eq_mk_iff_exists_ne_zero]
        exact ⟨-3, by norm_num, by ext j; fin_cases j <;> (simp [mobiusVec]; try norm_num)⟩
  rcases hval2 with ⟨t₂, ht₂, hpi2⟩
  rcases hval3 with ⟨t₃, ht₃, hpi3⟩
  rw [hpi2, hpi3, mk_eq_mk_iff_exists_ne_zero] at h23
  rcases h23 with ⟨c, _, hcw⟩
  have hc : c = 1 := by simpa using congrFun hcw 1
  subst hc
  have hxt : t₃ = t₂ := by simpa using congrFun hcw 0
  rcases ht₂ with rfl | rfl | rfl | rfl <;>
    rcases ht₃ with rfl | rfl | rfl | rfl <;> norm_num at hxt

/-- At any unramified point `P ∈ E` in chart `a : Fin 3` with `p = 0` (`ePair 0 = (X, Z)`), there
is a tangent vector `du ∈ ker(dF_E)` where `dπ(du) = β * dA(du) - α * dB(du) = 1`! -/
lemma unramified_xProj_chart (a : Fin 3) (u : Fin 2 → ℂ) (P : ECarrier)
    (hPu : P.1 = affineChart a u) (hUnram : ¬ IsRamifiedOnE P) :
    ∃ du : Fin 2 → ℂ,
      polyDiff u (dehomog a F_E) du = 0 ∧
      eval u (ePairDehom a 0 1) * polyDiff u (ePairDehom a 0 0) du -
        eval u (ePairDehom a 0 0) * polyDiff u (ePairDehom a 0 1) du = 1 := by
  have hPaff : ∃ x y : ℂ, ∃ h : y ^ 2 = x ^ 3 - x, P = ePointAff x y h ∧ y ≠ 0 := by
    rcases ePoint_cases P with hO | ⟨x, y, h, haff⟩
    · exact absurd hO (fun h0 => hUnram (Or.inl h0))
    · refine ⟨x, y, h, haff, fun hy0 => hUnram (Or.inr ⟨x, hy0 ▸ h, ?_⟩)⟩
      rw [haff]; subst hy0; rfl
  rcases hPaff with ⟨x, y, hxy, hPeq, hyne⟩
  have hEq : Projectivization.mk ℂ ![x, y, 1] (vecAff_ne_zero x y) = affineChart a u := by
    rw [← hPu, hPeq]; rfl
  unfold affineChart at hEq
  rw [mk_eq_mk_iff_exists_ne_zero] at hEq
  rcases hEq with ⟨c, hc, hcw⟩
  fin_cases a
  · -- Chart X = 1: insertNth 0 1 u = ![1, u 0, u 1], so c = x, u 0 = y/x, u 1 = 1/x
    have hde : dehomog (0 : Fin 3) F_E = X 0 ^ 2 * X 1 - 1 + X 1 ^ 2 := by
      simp [dehomog, F_E, Fin.cons]; rfl
    have hA : ePairDehom 0 0 0 = 1 := by simp [ePairDehom, dehomog]
    have hB : ePairDehom 0 0 1 = X 1 := by simp [ePairDehom, dehomog, Fin.cons]; rfl
    have hu0 : c * u 0 = y := by
      have h1 := congrFun hcw 1
      change c * (Fin.insertNth (α := fun _ => ℂ) (0 : Fin 3) (1 : ℂ) u 1) = y at h1
      exact h1
    have hu1 : c * u 1 = 1 := by
      have h2 := congrFun hcw 2
      change c * (Fin.insertNth (α := fun _ => ℂ) (0 : Fin 3) (1 : ℂ) u 2) = 1 at h2
      exact h2
    have hu0_ne : u 0 ≠ 0 := fun hz => hyne (by rw [← hu0, hz, mul_zero])
    have hu1_ne : u 1 ≠ 0 := fun hz => one_ne_zero (by rw [← hu1, hz, mul_zero])
    have hden : (2 : ℂ) * u 0 * u 1 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hu0_ne) hu1_ne
    refine ⟨![(u 0 ^ 2 + 2 * u 1) / (2 * u 0 * u 1), -1], ?_, ?_⟩
    · change polyDiff u (dehomog (0 : Fin 3) F_E) _ = 0
      rw [hde]
      simp [polyDiff]
      field_simp [hden]; ring
    · change eval u (ePairDehom 0 0 1) * polyDiff u (ePairDehom 0 0 0) _ -
        eval u (ePairDehom 0 0 0) * polyDiff u (ePairDehom 0 0 1) _ = 1
      rw [hA, hB]
      simp [polyDiff]
  · -- Chart Y = 1: insertNth 1 1 u = ![u 0, 1, u 1], so c = y, u 0 = x/y, u 1 = 1/y
    have hde : dehomog (1 : Fin 3) F_E = X 1 - X 0 ^ 3 + X 0 * X 1 ^ 2 := by
      simp [dehomog, F_E, Fin.insertNth, Fin.succAboveCases]
    have hA : ePairDehom 1 0 0 = X 0 := by
      simp [ePairDehom, dehomog, Fin.insertNth, Fin.succAboveCases]
    have hB : ePairDehom 1 0 1 = X 1 := by
      simp [ePairDehom, dehomog, Fin.insertNth, Fin.succAboveCases]
    have hu1 : c * u 1 = 1 := by
      simpa [Fin.insertNth, Fin.succAboveCases] using congrFun hcw 2
    have hu1_ne : u 1 ≠ 0 := fun hz => one_ne_zero (by rw [← hu1, hz, mul_zero])
    have hEqF : u 1 - u 0 ^ 3 + u 0 * u 1 ^ 2 = 0 := by
      have h0 : eval u (dehomog (1 : Fin 3) F_E) = 0 := by
        rw [eval_dehomog]
        have hP2 : P.1 ∈ ECarrier := P.2
        have hmk : P.1 = affineChart 1 u := hPu
        rw [hmk, affineChart, ECarrier, Set.mem_ofPred_eq,
          homogZeroAt_mk_iff F_E_isHomogeneous] at hP2
        exact hP2
      rw [hde] at h0; simpa using h0
    have h2u1 : (2 : ℂ) * u 1 ≠ 0 := mul_ne_zero (by norm_num) hu1_ne
    refine ⟨![-(1 + 2 * u 0 * u 1) / (2 * u 1), -(3 * u 0 ^ 2 - u 1 ^ 2) / (2 * u 1)], ?_, ?_⟩
    · change polyDiff u (dehomog (1 : Fin 3) F_E) _ = 0
      rw [hde]
      simp [polyDiff]
      field_simp [h2u1]; ring
    · change eval u (ePairDehom 1 0 1) * polyDiff u (ePairDehom 1 0 0) _ -
        eval u (ePairDehom 1 0 0) * polyDiff u (ePairDehom 1 0 1) _ = 1
      rw [hA, hB]
      simp [polyDiff_X]
      field_simp [h2u1]
      linear_combination -3 * hEqF
  · -- Chart Z = 1: insertNth 2 1 u = ![u 0, u 1, 1], so c = 1, u 0 = x, u 1 = y
    have hde : dehomog (2 : Fin 3) F_E = X 1 ^ 2 - X 0 ^ 3 + X 0 := by
      simp [dehomog, F_E, Fin.insertNth, Fin.succAboveCases]
    have hA : ePairDehom 2 0 0 = X 0 := by
      simp [ePairDehom, dehomog, Fin.insertNth, Fin.succAboveCases]
    have hB : ePairDehom 2 0 1 = 1 := by
      simp [ePairDehom, dehomog, Fin.insertNth, Fin.succAboveCases]
    have hc1 : c = 1 := by simpa [Fin.insertNth, Fin.succAboveCases] using congrFun hcw 2
    have hu1 : u 1 = y := by
      have := congrFun hcw 1
      simp [Fin.insertNth, Fin.succAboveCases, hc1] at this
      exact this
    have hu1_ne : u 1 ≠ 0 := hu1.symm ▸ hyne
    refine ⟨![1, (3 * u 0 ^ 2 - 1) / (2 * u 1)], ?_, ?_⟩
    · change polyDiff u (dehomog (2 : Fin 3) F_E) _ = 0
      rw [hde]
      simp [polyDiff]
      field_simp [hu1_ne]; ring
    · change eval u (ePairDehom 2 0 1) * polyDiff u (ePairDehom 2 0 0) _ -
        eval u (ePairDehom 2 0 0) * polyDiff u (ePairDehom 2 0 1) _ = 1
      rw [hA, hB]
      simp [polyDiff]

/-- Axis index embeddings `Fin 2 → Fin 6` for the three factors `u, v, w`. -/
def axEmb1 (r : Fin 2) : Fin 6 :=
  ⟨r.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt r.2)))⟩

def axEmb2 (r : Fin 2) : Fin 6 :=
  ⟨2 + r.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.add_lt_add_left r.2 2))⟩

def axEmb3 (r : Fin 2) : Fin 6 :=
  ⟨4 + r.1, Nat.add_lt_add_left r.2 4⟩

/-- The 5 axis equations for `C` in chart `(a, b, c)` with nonvanishing pairs `p₁, p₂, p₃`. -/
noncomputable def cAxisEqs (a b c : Fin 3) (p₁ p₂ p₃ : Fin 2) : Fin 5 → MvPolynomial (Fin 6) ℂ
  | 0 => aAxisEqs a b c 0
  | 1 => aAxisEqs a b c 1
  | 2 => aAxisEqs a b c 2
  | 3 =>
    let A₁ := renamePoly axEmb1 (ePairDehom a p₁ 0)
    let B₁ := renamePoly axEmb1 (ePairDehom a p₁ 1)
    let A₂ := renamePoly axEmb2 (ePairDehom b p₂ 0)
    let B₂ := renamePoly axEmb2 (ePairDehom b p₂ 1)
    A₁ * (A₂ - C 2 * B₂) - B₁ * (C 3 * A₂ - C 5 * B₂)
  | 4 =>
    let A₁ := renamePoly axEmb1 (ePairDehom a p₁ 0)
    let B₁ := renamePoly axEmb1 (ePairDehom a p₁ 1)
    let A₃ := renamePoly axEmb3 (ePairDehom c p₃ 0)
    let B₃ := renamePoly axEmb3 (ePairDehom c p₃ 1)
    A₁ * (A₃ - C 2 * B₃) - B₁ * (C 6 * A₃ - C 11 * B₃)

/-- Homogeneous slice polynomials on `ℙ²⁶` testing nonvanishing of `ePair p` along an axis slice. -/
noncomputable def slicePairHomog1 (b c : Fin 3) (p : Fin 2) : Fin 2 → MvPolynomial (Fin 27) ℂ :=
  if p = 0 then ![X (triIdx (0, b, c)), X (triIdx (2, b, c))]
  else ![X (triIdx (1, b, c)) ^ 2, X (triIdx (0, b, c)) ^ 2 - X (triIdx (2, b, c)) ^ 2]

noncomputable def slicePairHomog2 (a c : Fin 3) (p : Fin 2) : Fin 2 → MvPolynomial (Fin 27) ℂ :=
  if p = 0 then ![X (triIdx (a, 0, c)), X (triIdx (a, 2, c))]
  else ![X (triIdx (a, 1, c)) ^ 2, X (triIdx (a, 0, c)) ^ 2 - X (triIdx (a, 2, c)) ^ 2]

noncomputable def slicePairHomog3 (a b : Fin 3) (p : Fin 2) : Fin 2 → MvPolynomial (Fin 27) ℂ :=
  if p = 0 then ![X (triIdx (a, b, 0)), X (triIdx (a, b, 2))]
  else ![X (triIdx (a, b, 1)) ^ 2, X (triIdx (a, b, 0)) ^ 2 - X (triIdx (a, b, 2)) ^ 2]

lemma slicePairHomog1_isHomog (b c : Fin 3) (p j : Fin 2) :
    ∃ d, (slicePairHomog1 b c p j).IsHomogeneous d := by
  unfold slicePairHomog1
  split_ifs
  · fin_cases j <;> exact ⟨1, isHomogeneous_X ℂ _⟩
  · fin_cases j
    · exact ⟨2, by have h := (isHomogeneous_X ℂ (triIdx (1, b, c))).pow 2; rwa [one_mul] at h⟩
    · exact ⟨2, by
        have h1 := (isHomogeneous_X ℂ (triIdx (0, b, c))).pow 2
        have h2 := (isHomogeneous_X ℂ (triIdx (2, b, c))).pow 2
        rw [one_mul] at h1 h2; exact h1.sub h2⟩

lemma slicePairHomog2_isHomog (a c : Fin 3) (p j : Fin 2) :
    ∃ d, (slicePairHomog2 a c p j).IsHomogeneous d := by
  unfold slicePairHomog2
  split_ifs
  · fin_cases j <;> exact ⟨1, isHomogeneous_X ℂ _⟩
  · fin_cases j
    · exact ⟨2, by have h := (isHomogeneous_X ℂ (triIdx (a, 1, c))).pow 2; rwa [one_mul] at h⟩
    · exact ⟨2, by
        have h1 := (isHomogeneous_X ℂ (triIdx (a, 0, c))).pow 2
        have h2 := (isHomogeneous_X ℂ (triIdx (a, 2, c))).pow 2
        rw [one_mul] at h1 h2; exact h1.sub h2⟩

lemma slicePairHomog3_isHomog (a b : Fin 3) (p j : Fin 2) :
    ∃ d, (slicePairHomog3 a b p j).IsHomogeneous d := by
  unfold slicePairHomog3
  split_ifs
  · fin_cases j <;> exact ⟨1, isHomogeneous_X ℂ _⟩
  · fin_cases j
    · exact ⟨2, by have h := (isHomogeneous_X ℂ (triIdx (a, b, 1))).pow 2; rwa [one_mul] at h⟩
    · exact ⟨2, by
        have h1 := (isHomogeneous_X ℂ (triIdx (a, b, 0))).pow 2
        have h2 := (isHomogeneous_X ℂ (triIdx (a, b, 2))).pow 2
        rw [one_mul] at h1 h2; exact h1.sub h2⟩

lemma isSmoothOfDim_C : IsSmoothOfDim CCarrier 1 := by
  classical
  refine isSmoothOfDim_of_all_charts (by norm_num) (fun m x hx => ?_)
  set t := triIdx.symm m
  set a := t.1; set b := t.2.1; set c := t.2.2
  have hm : m = triIdx (a, b, c) := (triIdx.apply_symm_apply m).symm
  rw [hm] at hx ⊢
  rcases hx with ⟨P₁, P₂, P₃, hEqC, h12, h13⟩
  have hxA : affineChart (triIdx (a, b, c)) x ∈ ACarrier := ⟨P₁, P₂, P₃, hEqC⟩
  -- Pick p_s = 0 if P_s ≠ O, else p_s = 1
  let p₁ : Fin 2 := if P₁ = ePointO then 1 else 0
  let p₂ : Fin 2 := if P₂ = ePointO then 1 else 0
  let p₃ : Fin 2 := if P₃ = ePointO then 1 else 0
  -- Zariski-open neighborhood U where all three axis pairs do not vanish!
  let U₁ : Set (ProjSpace 26) := {s | ∃ j : Fin 2, ¬ HomogZeroAt (slicePairHomog1 b c p₁ j) s}
  let U₂ : Set (ProjSpace 26) := {s | ∃ j : Fin 2, ¬ HomogZeroAt (slicePairHomog2 a c p₂ j) s}
  let U₃ : Set (ProjSpace 26) := {s | ∃ j : Fin 2, ¬ HomogZeroAt (slicePairHomog3 a b p₃ j) s}
  let U : Set (ProjSpace 26) := U₁ ∩ (U₂ ∩ U₃)
  have hU_closed : IsZariskiClosed Uᶜ := by
    rw [Set.compl_inter, Set.compl_inter]
    exact isZariskiClosed_union
      (isZariskiClosed_compl_nonvanishing_fin _ (slicePairHomog1_isHomog b c p₁))
      (isZariskiClosed_union
        (isZariskiClosed_compl_nonvanishing_fin _ (slicePairHomog2_isHomog a c p₂))
        (isZariskiClosed_compl_nonvanishing_fin _ (slicePairHomog3_isHomog a b p₃)))
  -- Helper relating chart y's axis vectors to u_y, v_y, w_y and slicePairHomog
  have hSlices : ∀ (y : Fin 26 → ℂ),
      let T := Fin.insertNth (α := fun _ => ℂ) (triIdx (a, b, c)) (1 : ℂ) y
      let u_y : Fin 2 → ℂ := fun r => y (axisIdx a b c (axEmb1 r))
      let v_y : Fin 2 → ℂ := fun r => y (axisIdx a b c (axEmb2 r))
      let w_y : Fin 2 → ℂ := fun r => y (axisIdx a b c (axEmb3 r))
      (Fin.insertNth (α := fun _ => ℂ) a (1 : ℂ) u_y = fun i => T (triIdx (i, b, c))) ∧
      (Fin.insertNth (α := fun _ => ℂ) b (1 : ℂ) v_y = fun j => T (triIdx (a, j, c))) ∧
      (Fin.insertNth (α := fun _ => ℂ) c (1 : ℂ) w_y = fun k => T (triIdx (a, b, k))) := by
    intro y T u_y v_y w_y
    have hTabc : T (triIdx (a, b, c)) = 1 :=
      Fin.insertNth_apply_same (α := fun _ => ℂ) (triIdx (a, b, c)) (1 : ℂ) y
    refine ⟨funext fun i => ?_, funext fun j => ?_, funext fun k => ?_⟩
    · refine Fin.succAboveCases a ?_ ?_ i
      · rw [Fin.insertNth_apply_same (α := fun _ => ℂ), hTabc]
      · intro r
        rw [Fin.insertNth_apply_succAbove]
        have hne : triIdx (a.succAbove r, b, c) ≠ triIdx (a, b, c) :=
          fun h => Fin.succAbove_ne a r (congrArg Prod.fst (triIdx.injective h))
        rw [show T (triIdx (a.succAbove r, b, c)) =
          y (unsucc27 (triIdx (a, b, c)) (triIdx (a.succAbove r, b, c))) by
            simp [T, insertNth_eq_unsucc27, hne]]
        fin_cases r <;> rfl
    · refine Fin.succAboveCases b ?_ ?_ j
      · rw [Fin.insertNth_apply_same (α := fun _ => ℂ), hTabc]
      · intro r
        rw [Fin.insertNth_apply_succAbove]
        have hne : triIdx (a, b.succAbove r, c) ≠ triIdx (a, b, c) :=
          fun h => Fin.succAbove_ne b r (congrArg (fun z => z.2.1) (triIdx.injective h))
        rw [show T (triIdx (a, b.succAbove r, c)) =
          y (unsucc27 (triIdx (a, b, c)) (triIdx (a, b.succAbove r, c))) by
            simp [T, insertNth_eq_unsucc27, hne]]
        fin_cases r <;> rfl
    · refine Fin.succAboveCases c ?_ ?_ k
      · rw [Fin.insertNth_apply_same (α := fun _ => ℂ), hTabc]
      · intro r
        rw [Fin.insertNth_apply_succAbove]
        have hne : triIdx (a, b, c.succAbove r) ≠ triIdx (a, b, c) :=
          fun h => Fin.succAbove_ne c r (congrArg (fun z => z.2.2) (triIdx.injective h))
        rw [show T (triIdx (a, b, c.succAbove r)) =
          y (unsucc27 (triIdx (a, b, c)) (triIdx (a, b, c.succAbove r))) by
            simp [T, insertNth_eq_unsucc27, hne]]
        fin_cases r <;> rfl
  have hU_iff : ∀ (y : Fin 26 → ℂ),
      let u_y : Fin 2 → ℂ := fun r => y (axisIdx a b c (axEmb1 r))
      let v_y : Fin 2 → ℂ := fun r => y (axisIdx a b c (axEmb2 r))
      let w_y : Fin 2 → ℂ := fun r => y (axisIdx a b c (axEmb3 r))
      affineChart (triIdx (a, b, c)) y ∈ U ↔
        ePair p₁ (Fin.insertNth (α := fun _ => ℂ) a (1 : ℂ) u_y) ≠ 0 ∧
        ePair p₂ (Fin.insertNth (α := fun _ => ℂ) b (1 : ℂ) v_y) ≠ 0 ∧
        ePair p₃ (Fin.insertNth (α := fun _ => ℂ) c (1 : ℂ) w_y) ≠ 0 := by
    intro y u_y v_y w_y
    rcases hSlices y with ⟨hsu, hsv, hsw⟩
    have h1 : affineChart (triIdx (a, b, c)) y ∈ U₁ ↔
        ePair p₁ (Fin.insertNth (α := fun _ => ℂ) a (1 : ℂ) u_y) ≠ 0 := by
      simp only [U₁, Set.mem_ofPred_eq, Function.ne_iff]
      refine exists_congr (fun j => ?_)
      rcases slicePairHomog1_isHomog b c p₁ j with ⟨d, hd⟩
      rw [affineChart, homogZeroAt_mk_iff hd, hsu]
      by_cases hp : p₁ = 0 <;> fin_cases j <;> simp [slicePairHomog1, ePair, hp]
    have h2 : affineChart (triIdx (a, b, c)) y ∈ U₂ ↔
        ePair p₂ (Fin.insertNth (α := fun _ => ℂ) b (1 : ℂ) v_y) ≠ 0 := by
      simp only [U₂, Set.mem_ofPred_eq, Function.ne_iff]
      refine exists_congr (fun j => ?_)
      rcases slicePairHomog2_isHomog a c p₂ j with ⟨d, hd⟩
      rw [affineChart, homogZeroAt_mk_iff hd, hsv]
      by_cases hp : p₂ = 0 <;> fin_cases j <;> simp [slicePairHomog2, ePair, hp]
    have h3 : affineChart (triIdx (a, b, c)) y ∈ U₃ ↔
        ePair p₃ (Fin.insertNth (α := fun _ => ℂ) c (1 : ℂ) w_y) ≠ 0 := by
      simp only [U₃, Set.mem_ofPred_eq, Function.ne_iff]
      refine exists_congr (fun j => ?_)
      rcases slicePairHomog3_isHomog a b p₃ j with ⟨d, hd⟩
      rw [affineChart, homogZeroAt_mk_iff hd, hsw]
      by_cases hp : p₃ = 0 <;> fin_cases j <;> simp [slicePairHomog3, ePair, hp]
    simp only [U, Set.mem_inter_iff, h1, h2, h3]
  -- Extract factor affine charts at x
  let u_x : Fin 2 → ℂ := fun r => x (axisIdx a b c (axEmb1 r))
  let v_x : Fin 2 → ℂ := fun r => x (axisIdx a b c (axEmb2 r))
  let w_x : Fin 2 → ℂ := fun r => x (axisIdx a b c (axEmb3 r))
  have hP_charts :
      P₁.1 = affineChart a u_x ∧ P₂.1 = affineChart b v_x ∧ P₃.1 = affineChart c w_x := by
    have hA_eq : ∀ (y : Fin 26 → ℂ) (Q₁ Q₂ Q₃ : ECarrier),
        affineChart (triIdx (a, b, c)) y = tripleSegre Q₁.1 Q₂.1 Q₃.1 →
        Q₁.1 = affineChart a (fun r => y (axisIdx a b c (axEmb1 r))) ∧
        Q₂.1 = affineChart b (fun r => y (axisIdx a b c (axEmb2 r))) ∧
        Q₃.1 = affineChart c (fun r => y (axisIdx a b c (axEmb3 r))) := by
      intro y Q₁ Q₂ Q₃ hEq
      rcases hSlices y with ⟨hsu, hsv, hsw⟩
      unfold affineChart tripleSegre at hEq
      rw [mk_eq_mk_iff_exists_ne_zero] at hEq
      rcases hEq with ⟨s, hs, hsw'⟩
      have hTv : ∀ i j k,
          Fin.insertNth (α := fun _ => ℂ) (triIdx (a, b, c)) (1 : ℂ) y (triIdx (i, j, k)) =
          s * (Q₁.1.rep i * Q₂.1.rep j * Q₃.1.rep k) := fun i j k => by
        simpa [tripleSegreVec_apply] using (congrFun hsw' (triIdx (i, j, k))).symm
      have h1 : s * (Q₁.1.rep a * Q₂.1.rep b * Q₃.1.rep c) = 1 := by
        rw [← hTv a b c, Fin.insertNth_apply_same (α := fun _ => ℂ)]
      have hQ₁a : Q₁.1.rep a ≠ 0 :=
        fun hz => one_ne_zero (by rw [← h1, hz, zero_mul, zero_mul, mul_zero])
      have hQ₂b : Q₂.1.rep b ≠ 0 :=
        fun hz => one_ne_zero (by rw [← h1, hz, mul_zero, zero_mul, mul_zero])
      have hQ₃c : Q₃.1.rep c ≠ 0 := fun hz => one_ne_zero (by rw [← h1, hz, mul_zero, mul_zero])
      refine ⟨?_, ?_, ?_⟩
      · rw [← Projectivization.mk_rep Q₁.1, affineChart, mk_eq_mk_iff_exists_ne_zero]
        refine ⟨(s * Q₂.1.rep b * Q₃.1.rep c)⁻¹,
          inv_ne_zero (mul_ne_zero (mul_ne_zero hs hQ₂b) hQ₃c), ?_⟩
        ext i; rw [Pi.smul_apply, smul_eq_mul, congrFun hsu i, hTv i b c]
        field_simp [hs, hQ₂b, hQ₃c]
      · rw [← Projectivization.mk_rep Q₂.1, affineChart, mk_eq_mk_iff_exists_ne_zero]
        refine ⟨(s * Q₁.1.rep a * Q₃.1.rep c)⁻¹,
          inv_ne_zero (mul_ne_zero (mul_ne_zero hs hQ₁a) hQ₃c), ?_⟩
        ext j; rw [Pi.smul_apply, smul_eq_mul, congrFun hsv j, hTv a j c]
        field_simp [hs, hQ₁a, hQ₃c]
      · rw [← Projectivization.mk_rep Q₃.1, affineChart, mk_eq_mk_iff_exists_ne_zero]
        refine ⟨(s * Q₁.1.rep a * Q₂.1.rep b)⁻¹,
          inv_ne_zero (mul_ne_zero (mul_ne_zero hs hQ₁a) hQ₂b), ?_⟩
        ext k; rw [Pi.smul_apply, smul_eq_mul, congrFun hsw k, hTv a b k]
        field_simp [hs, hQ₁a, hQ₂b]
    exact hA_eq x P₁ P₂ P₃ hEqC
  have hp1_ne : ePair p₁ (Fin.insertNth (α := fun _ => ℂ) a (1 : ℂ) u_x) ≠ 0 := by
    have hne : Fin.insertNth (α := fun _ => ℂ) a (1 : ℂ) u_x ≠ 0 := fun h =>
      one_ne_zero ((Fin.insertNth_apply_same (α := fun _ => ℂ) a (1 : ℂ) u_x).symm.trans
        (congrFun h a))
    by_cases hO : P₁ = ePointO
    · simp only [p₁, hO, ↓reduceIte]
      exact ePair1_ne_zero_of_eq_O hne (by
        change affineChart a u_x = ePointO.1; rw [← hP_charts.1, hO])
    · simp only [p₁, hO, ↓reduceIte]
      exact ePair0_ne_zero_of_ne_O hne (by
        change affineChart a u_x ≠ ePointO.1; rw [← hP_charts.1]; exact fun h => hO (Subtype.ext h))
  have hp2_ne : ePair p₂ (Fin.insertNth (α := fun _ => ℂ) b (1 : ℂ) v_x) ≠ 0 := by
    have hne : Fin.insertNth (α := fun _ => ℂ) b (1 : ℂ) v_x ≠ 0 := fun h =>
      one_ne_zero ((Fin.insertNth_apply_same (α := fun _ => ℂ) b (1 : ℂ) v_x).symm.trans
        (congrFun h b))
    by_cases hO : P₂ = ePointO
    · simp only [p₂, hO, ↓reduceIte]
      exact ePair1_ne_zero_of_eq_O hne (by
        change affineChart b v_x = ePointO.1; rw [← hP_charts.2.1, hO])
    · simp only [p₂, hO, ↓reduceIte]
      exact ePair0_ne_zero_of_ne_O hne (by
        change affineChart b v_x ≠ ePointO.1
        rw [← hP_charts.2.1]; exact fun h => hO (Subtype.ext h))
  have hp3_ne : ePair p₃ (Fin.insertNth (α := fun _ => ℂ) c (1 : ℂ) w_x) ≠ 0 := by
    have hne : Fin.insertNth (α := fun _ => ℂ) c (1 : ℂ) w_x ≠ 0 := fun h =>
      one_ne_zero ((Fin.insertNth_apply_same (α := fun _ => ℂ) c (1 : ℂ) w_x).symm.trans
        (congrFun h c))
    by_cases hO : P₃ = ePointO
    · simp only [p₃, hO, ↓reduceIte]
      exact ePair1_ne_zero_of_eq_O hne (by
        change affineChart c w_x = ePointO.1; rw [← hP_charts.2.2, hO])
    · simp only [p₃, hO, ↓reduceIte]
      exact ePair0_ne_zero_of_ne_O hne (by
        change affineChart c w_x ≠ ePointO.1
        rw [← hP_charts.2.2]; exact fun h => hO (Subtype.ext h))
  have hxU : affineChart (triIdx (a, b, c)) x ∈ U :=
    (hU_iff x).mpr ⟨hp1_ne, hp2_ne, hp3_ne⟩
  -- Build the 25 = 20 + 5 equations!
  let g : Fin (26 - 1) → MvPolynomial (Fin 26) ℂ := fun k =>
    if h : k.1 < 20 then
      X (depIdx a b c ⟨k.1, h⟩) - renamePoly (axisIdx a b c) (segreGraphPoly a b c ⟨k.1, h⟩)
    else
      renamePoly (axisIdx a b c)
        (cAxisEqs a b c p₁ p₂ p₃ ⟨k.1 - 20, Nat.sub_lt_left_of_lt_add (not_lt.mp h) k.2⟩)
  refine ⟨U, g, hU_closed, hxU, ?_, ?_⟩
  · -- hcut on U
    intro y hyU
    rcases (hU_iff y).mp hyU with ⟨hy1, hy2, hy3⟩
    let u_y : Fin 2 → ℂ := fun r => y (axisIdx a b c (axEmb1 r))
    let v_y : Fin 2 → ℂ := fun r => y (axisIdx a b c (axEmb2 r))
    let w_y : Fin 2 → ℂ := fun r => y (axisIdx a b c (axEmb3 r))
    have hA_rec : ∀ (Q₁ Q₂ Q₃ : ECarrier),
        affineChart (triIdx (a, b, c)) y = tripleSegre Q₁.1 Q₂.1 Q₃.1 →
        Q₁.1 = affineChart a u_y ∧ Q₂.1 = affineChart b v_y ∧ Q₃.1 = affineChart c w_y := by
      intro Q₁ Q₂ Q₃ hEq
      rcases hSlices y with ⟨hsu, hsv, hsw⟩
      unfold affineChart tripleSegre at hEq
      rw [mk_eq_mk_iff_exists_ne_zero] at hEq
      rcases hEq with ⟨s, hs, hsw'⟩
      have hTv : ∀ i j k,
          Fin.insertNth (α := fun _ => ℂ) (triIdx (a, b, c)) (1 : ℂ) y (triIdx (i, j, k)) =
          s * (Q₁.1.rep i * Q₂.1.rep j * Q₃.1.rep k) := fun i j k => by
        simpa [tripleSegreVec_apply] using (congrFun hsw' (triIdx (i, j, k))).symm
      have h1 : s * (Q₁.1.rep a * Q₂.1.rep b * Q₃.1.rep c) = 1 := by
        rw [← hTv a b c, Fin.insertNth_apply_same (α := fun _ => ℂ)]
      have hQ₁a : Q₁.1.rep a ≠ 0 :=
        fun hz => one_ne_zero (by rw [← h1, hz, zero_mul, zero_mul, mul_zero])
      have hQ₂b : Q₂.1.rep b ≠ 0 :=
        fun hz => one_ne_zero (by rw [← h1, hz, mul_zero, zero_mul, mul_zero])
      have hQ₃c : Q₃.1.rep c ≠ 0 := fun hz => one_ne_zero (by rw [← h1, hz, mul_zero, mul_zero])
      refine ⟨?_, ?_, ?_⟩
      · rw [← Projectivization.mk_rep Q₁.1, affineChart, mk_eq_mk_iff_exists_ne_zero]
        refine ⟨(s * Q₂.1.rep b * Q₃.1.rep c)⁻¹,
          inv_ne_zero (mul_ne_zero (mul_ne_zero hs hQ₂b) hQ₃c), ?_⟩
        ext i; rw [Pi.smul_apply, smul_eq_mul, congrFun hsu i, hTv i b c]
        field_simp [hs, hQ₂b, hQ₃c]
      · rw [← Projectivization.mk_rep Q₂.1, affineChart, mk_eq_mk_iff_exists_ne_zero]
        refine ⟨(s * Q₁.1.rep a * Q₃.1.rep c)⁻¹,
          inv_ne_zero (mul_ne_zero (mul_ne_zero hs hQ₁a) hQ₃c), ?_⟩
        ext j; rw [Pi.smul_apply, smul_eq_mul, congrFun hsv j, hTv a j c]
        field_simp [hs, hQ₁a, hQ₃c]
      · rw [← Projectivization.mk_rep Q₃.1, affineChart, mk_eq_mk_iff_exists_ne_zero]
        refine ⟨(s * Q₁.1.rep a * Q₂.1.rep b)⁻¹,
          inv_ne_zero (mul_ne_zero (mul_ne_zero hs hQ₁a) hQ₂b), ?_⟩
        ext k; rw [Pi.smul_apply, smul_eq_mul, congrFun hsw k, hTv a b k]
        field_simp [hs, hQ₁a, hQ₂b]
    have hg3 : eval y (renamePoly (axisIdx a b c) (cAxisEqs a b c p₁ p₂ p₃ 3)) =
        ePair p₁ (Fin.insertNth (α := fun _ => ℂ) a (1 : ℂ) u_y) 0 *
          (ePair p₂ (Fin.insertNth (α := fun _ => ℂ) b (1 : ℂ) v_y) 0 -
            2 * ePair p₂ (Fin.insertNth (α := fun _ => ℂ) b (1 : ℂ) v_y) 1) -
        ePair p₁ (Fin.insertNth (α := fun _ => ℂ) a (1 : ℂ) u_y) 1 *
          (3 * ePair p₂ (Fin.insertNth (α := fun _ => ℂ) b (1 : ℂ) v_y) 0 -
            5 * ePair p₂ (Fin.insertNth (α := fun _ => ℂ) b (1 : ℂ) v_y) 1) := by
      simp only [cAxisEqs, eval_renamePoly, map_sub, map_mul, eval_C, eval_ePairDehom]
      rfl
    have hg4 : eval y (renamePoly (axisIdx a b c) (cAxisEqs a b c p₁ p₂ p₃ 4)) =
        ePair p₁ (Fin.insertNth (α := fun _ => ℂ) a (1 : ℂ) u_y) 0 *
          (ePair p₃ (Fin.insertNth (α := fun _ => ℂ) c (1 : ℂ) w_y) 0 -
            2 * ePair p₃ (Fin.insertNth (α := fun _ => ℂ) c (1 : ℂ) w_y) 1) -
        ePair p₁ (Fin.insertNth (α := fun _ => ℂ) a (1 : ℂ) u_y) 1 *
          (6 * ePair p₃ (Fin.insertNth (α := fun _ => ℂ) c (1 : ℂ) w_y) 0 -
            11 * ePair p₃ (Fin.insertNth (α := fun _ => ℂ) c (1 : ℂ) w_y) 1) := by
      simp only [cAxisEqs, eval_renamePoly, map_sub, map_mul, eval_C, eval_ePairDehom]
      rfl
    constructor
    · rintro ⟨Q₁, Q₂, Q₃, hEq, hq12, hq13⟩
      rcases (affineChart_mem_A_iff a b c y).mp ⟨Q₁, Q₂, Q₃, hEq⟩ with ⟨hdep, hax⟩
      rcases hA_rec Q₁ Q₂ Q₃ hEq with ⟨hQ1, hQ2, hQ3⟩
      intro k
      dsimp only [g]
      split_ifs with hk
      · exact hdep ⟨k.1, hk⟩
      · have hs5 : k.1 - 20 = 0 ∨ k.1 - 20 = 1 ∨ k.1 - 20 = 2 ∨ k.1 - 20 = 3 ∨ k.1 - 20 = 4 := by
          omega
        rcases hs5 with h0 | h1 | h2 | h3 | h4
        · have : (⟨k.1 - 20, Nat.sub_lt_left_of_lt_add (not_lt.mp hk) k.2⟩ : Fin 5) = 0 :=
            Fin.ext h0
          rw [this]; exact hax 0
        · have : (⟨k.1 - 20, Nat.sub_lt_left_of_lt_add (not_lt.mp hk) k.2⟩ : Fin 5) = 1 :=
            Fin.ext h1
          rw [this]; exact hax 1
        · have : (⟨k.1 - 20, Nat.sub_lt_left_of_lt_add (not_lt.mp hk) k.2⟩ : Fin 5) = 2 :=
            Fin.ext h2
          rw [this]; exact hax 2
        · have : (⟨k.1 - 20, Nat.sub_lt_left_of_lt_add (not_lt.mp hk) k.2⟩ : Fin 5) = 3 :=
            Fin.ext h3
          rw [this, hg3]
          exact (pi1_eq_pi2_iff_cross _ _ hQ1 hQ2 hy1 hy2).mp hq12
        · have : (⟨k.1 - 20, Nat.sub_lt_left_of_lt_add (not_lt.mp hk) k.2⟩ : Fin 5) = 4 :=
            Fin.ext h4
          rw [this, hg4]
          exact (pi1_eq_pi3_iff_cross _ _ hQ1 hQ3 hy1 hy3).mp hq13
    · intro hall
      have hyA : affineChart (triIdx (a, b, c)) y ∈ ACarrier := by
        rw [affineChart_mem_A_iff]
        refine ⟨fun k => ?_, fun s => ?_⟩
        · have := hall ⟨k.1, by omega⟩
          simp only [g, k.2, ↓reduceDIte] at this; exact this
        · have := hall ⟨20 + s.1, by omega⟩
          simp only [g, show ¬ 20 + s.1 < 20 by omega, ↓reduceDIte] at this
          fin_cases s <;> exact this
      rcases hyA with ⟨Q₁, Q₂, Q₃, hEq⟩
      rcases hA_rec Q₁ Q₂ Q₃ hEq with ⟨hQ1, hQ2, hQ3⟩
      refine ⟨Q₁, Q₂, Q₃, hEq, ?_, ?_⟩
      · rw [pi1_eq_pi2_iff_cross _ _ hQ1 hQ2 hy1 hy2, ← hg3]
        have := hall ⟨23, by omega⟩
        simp only [g, show ¬ (23 : ℕ) < 20 by omega, ↓reduceDIte] at this
        exact this
      · rw [pi1_eq_pi3_iff_cross _ _ hQ1 hQ3 hy1 hy3, ← hg4]
        have := hall ⟨24, by omega⟩
        simp only [g, show ¬ (24 : ℕ) < 20 by omega, ↓reduceDIte] at this
        exact this
  · -- Surjectivity of the 25 × 26 Jacobian via polyJacobian_surj_of_block_triangular!
    let xax : Fin 6 → ℂ := fun r => x (axisIdx a b c r)
    rcases (affineChart_mem_A_iff a b c x).mp hxA with ⟨_, hax⟩
    have hu0 : eval u_x (dehomog a F_E) = 0 := by
      have := hax 0; simpa [aAxisEqs, eval_renamePoly, u_x, axEmb1] using this
    have hv0 : eval v_x (dehomog b F_E) = 0 := by
      have := hax 1; simpa [aAxisEqs, eval_renamePoly, v_x, axEmb2] using this
    have hw0 : eval w_x (dehomog c F_E) = 0 := by
      have := hax 2; simpa [aAxisEqs, eval_renamePoly, w_x, axEmb3] using this
    rcases smooth_E_chart a u_x hu0 with ⟨du₁, hdu₁⟩
    rcases smooth_E_chart b v_x hv0 with ⟨dv₁, hdv₁⟩
    rcases smooth_E_chart c w_x hw0 with ⟨dw₁, hdw₁⟩
    -- Express differentials of q 3 and q 4 in terms of dπ₁, dπ₂, dπ₃!
    set α₁ := eval u_x (ePairDehom a p₁ 0); set β₁ := eval u_x (ePairDehom a p₁ 1)
    set α₂ := eval v_x (ePairDehom b p₂ 0); set β₂ := eval v_x (ePairDehom b p₂ 1)
    set α₃ := eval w_x (ePairDehom c p₃ 0); set β₃ := eval w_x (ePairDehom c p₃ 1)
    have hlam2 : ∃ lam₂ : ℂ, lam₂ ≠ 0 ∧
        3 * α₂ - 5 * β₂ = lam₂ * α₁ ∧ α₂ - 2 * β₂ = lam₂ * β₁ := by
      have hEq12 := h12
      rw [pi1, pi2, xProj_eq_mk_ePair _ hP_charts.1 hp1_ne,
        xProj_eq_mk_ePair _ hP_charts.2.1 hp2_ne, mobius_mk det_pi2,
        mk_eq_mk_iff_exists_ne_zero] at hEq12
      rcases hEq12 with ⟨c', hc', hcw⟩
      refine ⟨c'⁻¹, inv_ne_zero hc', ?_, ?_⟩
      · have h0 := congrFun hcw 0
        simp only [Pi.smul_apply, smul_eq_mul, mobiusVec, Matrix.cons_val_zero,
          ← eval_ePairDehom] at h0
        change c' * (3 * α₂ + -5 * β₂) = α₁ at h0
        rw [← h0]; field_simp [hc']; ring
      · have h1 := congrFun hcw 1
        simp only [Pi.smul_apply, smul_eq_mul, mobiusVec, Matrix.cons_val_one,
          ← eval_ePairDehom] at h1
        change c' * (1 * α₂ + -2 * β₂) = β₁ at h1
        rw [← h1]; field_simp [hc']; ring
    have hlam3 : ∃ lam₃ : ℂ, lam₃ ≠ 0 ∧
        6 * α₃ - 11 * β₃ = lam₃ * α₁ ∧ α₃ - 2 * β₃ = lam₃ * β₁ := by
      have hEq13 := h13
      rw [pi1, pi3, xProj_eq_mk_ePair _ hP_charts.1 hp1_ne,
        xProj_eq_mk_ePair _ hP_charts.2.2 hp3_ne, mobius_mk det_pi3,
        mk_eq_mk_iff_exists_ne_zero] at hEq13
      rcases hEq13 with ⟨c', hc', hcw⟩
      refine ⟨c'⁻¹, inv_ne_zero hc', ?_, ?_⟩
      · have h0 := congrFun hcw 0
        simp only [Pi.smul_apply, smul_eq_mul, mobiusVec, Matrix.cons_val_zero,
          ← eval_ePairDehom] at h0
        change c' * (6 * α₃ + -11 * β₃) = α₁ at h0
        rw [← h0]; field_simp [hc']; ring
      · have h1 := congrFun hcw 1
        simp only [Pi.smul_apply, smul_eq_mul, mobiusVec, Matrix.cons_val_one,
          ← eval_ePairDehom] at h1
        change c' * (1 * α₃ + -2 * β₃) = β₁ at h1
        rw [← h1]; field_simp [hc']; ring
    rcases hlam2 with ⟨lam₂, hlam₂_ne, hlam₂_A, hlam₂_B⟩
    rcases hlam3 with ⟨lam₃, hlam₃_ne, hlam₃_A, hlam₃_B⟩
    let dπ₁ : (Fin 2 → ℂ) → ℂ := fun du =>
      β₁ * polyDiff u_x (ePairDehom a p₁ 0) du - α₁ * polyDiff u_x (ePairDehom a p₁ 1) du
    let dπ₂ : (Fin 2 → ℂ) → ℂ := fun dv =>
      β₂ * polyDiff v_x (ePairDehom b p₂ 0) dv - α₂ * polyDiff v_x (ePairDehom b p₂ 1) dv
    let dπ₃ : (Fin 2 → ℂ) → ℂ := fun dw =>
      β₃ * polyDiff w_x (ePairDehom c p₃ 0) dw - α₃ * polyDiff w_x (ePairDehom c p₃ 1) dw
    have hdiff_q3 : ∀ (du dv dw : Fin 2 → ℂ),
        let w6 : Fin 6 → ℂ := ![du 0, du 1, dv 0, dv 1, dw 0, dw 1]
        polyDiff xax (cAxisEqs a b c p₁ p₂ p₃ 3) w6 =
          lam₂ * dπ₁ du + lam₂⁻¹ * dπ₂ dv := by
      intro du dv dw w6
      have hw1 : (fun r => w6 (axEmb1 r)) = du := by ext r; fin_cases r <;> rfl
      have hw2 : (fun r => w6 (axEmb2 r)) = dv := by ext r; fin_cases r <;> rfl
      have hx1 : (fun r => xax (axEmb1 r)) = u_x := rfl
      have hx2 : (fun r => xax (axEmb2 r)) = v_x := rfl
      simp only [cAxisEqs, polyDiff_sub, polyDiff_mul, polyDiff_C, polyDiff_renamePoly,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        smul_eq_mul, eval_renamePoly, map_sub, map_mul, eval_C, hx1, hx2, hw1, hw2, mul_zero,
        zero_add]
      change (α₂ - 2 * β₂) * polyDiff u_x (ePairDehom a p₁ 0) du +
          α₁ * (polyDiff v_x (ePairDehom b p₂ 0) dv - 2 * polyDiff v_x (ePairDehom b p₂ 1) dv) -
        ((3 * α₂ - 5 * β₂) * polyDiff u_x (ePairDehom a p₁ 1) du +
          β₁ * (3 * polyDiff v_x (ePairDehom b p₂ 0) dv -
            5 * polyDiff v_x (ePairDehom b p₂ 1) dv)) =
        lam₂ * dπ₁ du + lam₂⁻¹ * dπ₂ dv
      have hα₁ : α₁ = lam₂⁻¹ * (3 * α₂ - 5 * β₂) := by
        rw [hlam₂_A]; field_simp [hlam₂_ne]
      have hβ₁ : β₁ = lam₂⁻¹ * (α₂ - 2 * β₂) := by
        rw [hlam₂_B]; field_simp [hlam₂_ne]
      dsimp only [dπ₁, dπ₂]
      rw [hlam₂_A, hlam₂_B, hα₁, hβ₁]
      field_simp [hlam₂_ne]; ring
    have hdiff_q4 : ∀ (du dv dw : Fin 2 → ℂ),
        let w6 : Fin 6 → ℂ := ![du 0, du 1, dv 0, dv 1, dw 0, dw 1]
        polyDiff xax (cAxisEqs a b c p₁ p₂ p₃ 4) w6 =
          lam₃ * dπ₁ du + lam₃⁻¹ * dπ₃ dw := by
      intro du dv dw w6
      have hw1 : (fun r => w6 (axEmb1 r)) = du := by ext r; fin_cases r <;> rfl
      have hw3 : (fun r => w6 (axEmb3 r)) = dw := by ext r; fin_cases r <;> rfl
      have hx1 : (fun r => xax (axEmb1 r)) = u_x := rfl
      have hx3 : (fun r => xax (axEmb3 r)) = w_x := rfl
      simp only [cAxisEqs, polyDiff_sub, polyDiff_mul, polyDiff_C, polyDiff_renamePoly,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        smul_eq_mul, eval_renamePoly, map_sub, map_mul, eval_C, hx1, hx3, hw1, hw3, mul_zero,
        zero_add]
      change (α₃ - 2 * β₃) * polyDiff u_x (ePairDehom a p₁ 0) du +
          α₁ * (polyDiff w_x (ePairDehom c p₃ 0) dw - 2 * polyDiff w_x (ePairDehom c p₃ 1) dw) -
        ((6 * α₃ - 11 * β₃) * polyDiff u_x (ePairDehom a p₁ 1) du +
          β₁ * (6 * polyDiff w_x (ePairDehom c p₃ 0) dw -
            11 * polyDiff w_x (ePairDehom c p₃ 1) dw)) =
        lam₃ * dπ₁ du + lam₃⁻¹ * dπ₃ dw
      have hα₁ : α₁ = lam₃⁻¹ * (6 * α₃ - 11 * β₃) := by
        rw [hlam₃_A]; field_simp [hlam₃_ne]
      have hβ₁ : β₁ = lam₃⁻¹ * (α₃ - 2 * β₃) := by
        rw [hlam₃_B]; field_simp [hlam₃_ne]
      dsimp only [dπ₁, dπ₃]
      rw [hlam₃_A, hlam₃_B, hα₁, hβ₁]
      field_simp [hlam₃_ne]; ring
    -- At least two of P₁, P₂, P₃ are unramified!
    have hunram2 : (¬ IsRamifiedOnE P₂ ∧ ¬ IsRamifiedOnE P₃) ∨
        (¬ IsRamifiedOnE P₁ ∧ ¬ IsRamifiedOnE P₃) ∨
        (¬ IsRamifiedOnE P₁ ∧ ¬ IsRamifiedOnE P₂) := by
      have h12' := branch_disjoint_12 h12
      have h13' := branch_disjoint_13 h13
      have h23' := branch_disjoint_23 (h12.symm.trans h13)
      tauto
    have hq_surj : Function.Surjective (polyJacobian xax (cAxisEqs a b c p₁ p₂ p₃)) := by
      intro rhs
      let du_b : Fin 2 → ℂ := rhs 0 • du₁
      let dv_b : Fin 2 → ℂ := rhs 1 • dv₁
      let dw_b : Fin 2 → ℂ := rhs 2 • dw₁
      let r₃ : ℂ := rhs 3 - (lam₂ * dπ₁ du_b + lam₂⁻¹ * dπ₂ dv_b)
      let r₄ : ℂ := rhs 4 - (lam₃ * dπ₁ du_b + lam₃⁻¹ * dπ₃ dw_b)
      have hker_hit : ∃ (du₀ dv₀ dw₀ : Fin 2 → ℂ),
          polyDiff u_x (dehomog a F_E) du₀ = 0 ∧
          polyDiff v_x (dehomog b F_E) dv₀ = 0 ∧
          polyDiff w_x (dehomog c F_E) dw₀ = 0 ∧
          lam₂ * dπ₁ du₀ + lam₂⁻¹ * dπ₂ dv₀ = r₃ ∧
          lam₃ * dπ₁ du₀ + lam₃⁻¹ * dπ₃ dw₀ = r₄ := by
        have hlin1 : ∀ (c : ℂ) (v : Fin 2 → ℂ), dπ₁ (c • v) = c * dπ₁ v := fun c v => by
          simp only [dπ₁, map_smul, smul_eq_mul]; ring
        have hlin2 : ∀ (c : ℂ) (v : Fin 2 → ℂ), dπ₂ (c • v) = c * dπ₂ v := fun c v => by
          simp only [dπ₂, map_smul, smul_eq_mul]; ring
        have hlin3 : ∀ (c : ℂ) (v : Fin 2 → ℂ), dπ₃ (c • v) = c * dπ₃ v := fun c v => by
          simp only [dπ₃, map_smul, smul_eq_mul]; ring
        have hd0_1 : dπ₁ 0 = 0 := by simp [dπ₁]
        have hd0_2 : dπ₂ 0 = 0 := by simp [dπ₂]
        have hd0_3 : dπ₃ 0 = 0 := by simp [dπ₃]
        rcases hunram2 with ⟨hu2, hu3⟩ | ⟨hu1, hu3⟩ | ⟨hu1, hu2⟩
        · have hp2_0 : p₂ = 0 := if_neg (fun h => hu2 (Or.inl h))
          have hp3_0 : p₃ = 0 := if_neg (fun h => hu3 (Or.inl h))
          rcases unramified_xProj_chart b v_x P₂ hP_charts.2.1 hu2 with ⟨ev, hevF, hevP⟩
          rcases unramified_xProj_chart c w_x P₃ hP_charts.2.2 hu3 with ⟨ew, hewF, hewP⟩
          have hdv_p : dπ₂ ev = 1 := by simpa [dπ₂, α₂, β₂, hp2_0] using hevP
          have hdw_p : dπ₃ ew = 1 := by simpa [dπ₃, α₃, β₃, hp3_0] using hewP
          refine ⟨0, (lam₂ * r₃) • ev, (lam₃ * r₄) • ew, by simp,
            by rw [map_smul, hevF, smul_zero], by rw [map_smul, hewF, smul_zero], ?_, ?_⟩
          · rw [hd0_1, mul_zero, zero_add, hlin2, hdv_p, mul_one]; field_simp [hlam₂_ne]
          · rw [hd0_1, mul_zero, zero_add, hlin3, hdw_p, mul_one]; field_simp [hlam₃_ne]
        · have hp1_0 : p₁ = 0 := if_neg (fun h => hu1 (Or.inl h))
          have hp3_0 : p₃ = 0 := if_neg (fun h => hu3 (Or.inl h))
          rcases unramified_xProj_chart a u_x P₁ hP_charts.1 hu1 with ⟨eu, heuF, heuP⟩
          rcases unramified_xProj_chart c w_x P₃ hP_charts.2.2 hu3 with ⟨ew, hewF, hewP⟩
          have hdu_p : dπ₁ eu = 1 := by simpa [dπ₁, α₁, β₁, hp1_0] using heuP
          have hdw_p : dπ₃ ew = 1 := by simpa [dπ₃, α₃, β₃, hp3_0] using hewP
          refine ⟨(lam₂⁻¹ * r₃) • eu, 0, (lam₃ * (r₄ - lam₃ * (lam₂⁻¹ * r₃))) • ew,
            by rw [map_smul, heuF, smul_zero], by simp, by rw [map_smul, hewF, smul_zero], ?_, ?_⟩
          · rw [hd0_2, mul_zero, add_zero, hlin1, hdu_p, mul_one]; field_simp [hlam₂_ne]
          · rw [hlin1, hdu_p, mul_one, hlin3, hdw_p, mul_one]; field_simp [hlam₂_ne, hlam₃_ne]; ring
        · have hp1_0 : p₁ = 0 := if_neg (fun h => hu1 (Or.inl h))
          have hp2_0 : p₂ = 0 := if_neg (fun h => hu2 (Or.inl h))
          rcases unramified_xProj_chart a u_x P₁ hP_charts.1 hu1 with ⟨eu, heuF, heuP⟩
          rcases unramified_xProj_chart b v_x P₂ hP_charts.2.1 hu2 with ⟨ev, hevF, hevP⟩
          have hdu_p : dπ₁ eu = 1 := by simpa [dπ₁, α₁, β₁, hp1_0] using heuP
          have hdv_p : dπ₂ ev = 1 := by simpa [dπ₂, α₂, β₂, hp2_0] using hevP
          refine ⟨(lam₃⁻¹ * r₄) • eu, (lam₂ * (r₃ - lam₂ * (lam₃⁻¹ * r₄))) • ev, 0,
            by rw [map_smul, heuF, smul_zero], by rw [map_smul, hevF, smul_zero], by simp, ?_, ?_⟩
          · rw [hlin1, hdu_p, mul_one, hlin2, hdv_p, mul_one]; field_simp [hlam₂_ne, hlam₃_ne]; ring
          · rw [hd0_3, mul_zero, add_zero, hlin1, hdu_p, mul_one]; field_simp [hlam₃_ne]
      rcases hker_hit with ⟨du₀, dv₀, dw₀, hF0u, hF0v, hF0w, hhit3, hhit4⟩
      let du := du_b + du₀; let dv := dv_b + dv₀; let dw := dw_b + dw₀
      let w6 : Fin 6 → ℂ := ![du 0, du 1, dv 0, dv 1, dw 0, dw 1]
      refine ⟨w6, ?_⟩
      have hadd1 : dπ₁ (du_b + du₀) = dπ₁ du_b + dπ₁ du₀ := by simp only [dπ₁, map_add]; ring
      have hadd2 : dπ₂ (dv_b + dv₀) = dπ₂ dv_b + dπ₂ dv₀ := by simp only [dπ₂, map_add]; ring
      have hadd3 : dπ₃ (dw_b + dw₀) = dπ₃ dw_b + dπ₃ dw₀ := by simp only [dπ₃, map_add]; ring
      ext s; fin_cases s
      · simp only [polyJacobian, LinearMap.pi_apply, cAxisEqs, aAxisEqs, polyDiff_renamePoly]
        have hw0' : (fun r : Fin 2 => w6 ⟨r.1, by omega⟩) = du := by ext r; fin_cases r <;> rfl
        have hx0' : (fun r : Fin 2 => xax ⟨r.1, by omega⟩) = u_x := rfl
        rw [hw0', hx0', show du = du_b + du₀ from rfl, map_add, hF0u, add_zero]
        change polyDiff u_x (dehomog a F_E) (rhs 0 • du₁) = rhs 0
        rw [map_smul, hdu₁, smul_eq_mul, mul_one]
      · simp only [polyJacobian, LinearMap.pi_apply, cAxisEqs, aAxisEqs, polyDiff_renamePoly]
        have hw1' : (fun r : Fin 2 => w6 ⟨2 + r.1, by omega⟩) = dv := by ext r; fin_cases r <;> rfl
        have hx1' : (fun r : Fin 2 => xax ⟨2 + r.1, by omega⟩) = v_x := rfl
        rw [hw1', hx1', show dv = dv_b + dv₀ from rfl, map_add, hF0v, add_zero]
        change polyDiff v_x (dehomog b F_E) (rhs 1 • dv₁) = rhs 1
        rw [map_smul, hdv₁, smul_eq_mul, mul_one]
      · simp only [polyJacobian, LinearMap.pi_apply, cAxisEqs, aAxisEqs, polyDiff_renamePoly]
        have hw2' : (fun r : Fin 2 => w6 ⟨4 + r.1, by omega⟩) = dw := by ext r; fin_cases r <;> rfl
        have hx2' : (fun r : Fin 2 => xax ⟨4 + r.1, by omega⟩) = w_x := rfl
        rw [hw2', hx2', show dw = dw_b + dw₀ from rfl, map_add, hF0w, add_zero]
        change polyDiff w_x (dehomog c F_E) (rhs 2 • dw₁) = rhs 2
        rw [map_smul, hdw₁, smul_eq_mul, mul_one]
      · change polyDiff xax (cAxisEqs a b c p₁ p₂ p₃ 3) w6 = rhs 3
        rw [hdiff_q3 du dv dw, show du = du_b + du₀ from rfl, show dv = dv_b + dv₀ from rfl,
          hadd1, hadd2]
        linear_combination hhit3
      · change polyDiff xax (cAxisEqs a b c p₁ p₂ p₃ 4) w6 = rhs 4
        rw [hdiff_q4 du dv dw, show du = du_b + du₀ from rfl, show dw = dw_b + dw₀ from rfl,
          hadd1, hadd3]
        linear_combination hhit4
    exact polyJacobian_surj_of_block_triangular (r := 5)
      (axisIdx a b c) (depIdx a b c) (axisIdx_inj a b c) (depIdx_inj a b c)
      (axisIdx_ne_depIdx a b c) (segreGraphPoly a b c) (cAxisEqs a b c p₁ p₂ p₃) x hq_surj

/-! ### Section 4B: Zariski-Irreducibility of `C` and Generation of `A` -/

/-- Generic 1-step quadratic extension `R[√p] = R[s]/(s² - p)` over a commutative ring `R`. -/
structure QuadExt (R : Type*) (p : R) where
  fst : R
  snd : R

namespace QuadExt

variable {R : Type*} {p : R}

lemma ext {x y : QuadExt R p} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

def add [Add R] (x y : QuadExt R p) : QuadExt R p := ⟨x.fst + y.fst, x.snd + y.snd⟩
def neg [Neg R] (x : QuadExt R p) : QuadExt R p := ⟨-x.fst, -x.snd⟩
def sub [Sub R] (x y : QuadExt R p) : QuadExt R p := ⟨x.fst - y.fst, x.snd - y.snd⟩
def mul [CommRing R] (x y : QuadExt R p) : QuadExt R p :=
  ⟨x.fst * y.fst + x.snd * y.snd * p, x.fst * y.snd + x.snd * y.fst⟩
def zero [Zero R] : QuadExt R p := ⟨0, 0⟩
def one [Zero R] [One R] : QuadExt R p := ⟨1, 0⟩
def inl [Zero R] (a : R) : QuadExt R p := ⟨a, 0⟩
def gen [Zero R] [One R] : QuadExt R p := ⟨0, 1⟩
def conj [Neg R] (x : QuadExt R p) : QuadExt R p := ⟨x.fst, -x.snd⟩

instance instZero [Zero R] : Zero (QuadExt R p) := ⟨zero⟩
instance instOne [Zero R] [One R] : One (QuadExt R p) := ⟨one⟩
instance instAdd [Add R] : Add (QuadExt R p) := ⟨add⟩
instance instNeg [Neg R] : Neg (QuadExt R p) := ⟨neg⟩
instance instSub [Sub R] : Sub (QuadExt R p) := ⟨sub⟩
instance instMul [CommRing R] : Mul (QuadExt R p) := ⟨mul⟩

lemma add_fst [Add R] (x y : QuadExt R p) : (x + y).fst = x.fst + y.fst := rfl
lemma add_snd [Add R] (x y : QuadExt R p) : (x + y).snd = x.snd + y.snd := rfl
lemma neg_fst [Neg R] (x : QuadExt R p) : (-x).fst = -x.fst := rfl
lemma neg_snd [Neg R] (x : QuadExt R p) : (-x).snd = -x.snd := rfl
lemma sub_fst [Sub R] (x y : QuadExt R p) : (x - y).fst = x.fst - y.fst := rfl
lemma sub_snd [Sub R] (x y : QuadExt R p) : (x - y).snd = x.snd - y.snd := rfl
lemma mul_fst [CommRing R] (x y : QuadExt R p) :
    (x * y).fst = x.fst * y.fst + x.snd * y.snd * p := rfl
lemma mul_snd [CommRing R] (x y : QuadExt R p) : (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl
lemma zero_fst [Zero R] : (0 : QuadExt R p).fst = 0 := rfl
lemma zero_snd [Zero R] : (0 : QuadExt R p).snd = 0 := rfl
lemma one_fst [Zero R] [One R] : (1 : QuadExt R p).fst = 1 := rfl
lemma one_snd [Zero R] [One R] : (1 : QuadExt R p).snd = 0 := rfl

lemma commRing_add_assoc [CommRing R] (a b c : QuadExt R p) : a + b + c = a + (b + c) := by
  apply QuadExt.ext <;> simp [add_fst, add_snd, _root_.add_assoc]
lemma commRing_zero_add [CommRing R] (a : QuadExt R p) : 0 + a = a := by
  apply QuadExt.ext <;> simp [add_fst, add_snd, zero_fst, zero_snd]
lemma commRing_add_zero [CommRing R] (a : QuadExt R p) : a + 0 = a := by
  apply QuadExt.ext <;> simp [add_fst, add_snd, zero_fst, zero_snd]
lemma commRing_add_comm [CommRing R] (a b : QuadExt R p) : a + b = b + a := by
  apply QuadExt.ext <;> simp [add_fst, add_snd, _root_.add_comm]
lemma commRing_sub_eq [CommRing R] (a b : QuadExt R p) : a - b = a + -b := by
  apply QuadExt.ext <;> simp [sub_fst, sub_snd, add_fst, add_snd, neg_fst, neg_snd, sub_eq_add_neg]
lemma commRing_neg_add [CommRing R] (a : QuadExt R p) : -a + a = 0 := by
  apply QuadExt.ext <;> simp [add_fst, add_snd, neg_fst, neg_snd, zero_fst, zero_snd]
lemma commRing_mul_assoc [CommRing R] (a b c : QuadExt R p) : a * b * c = a * (b * c) := by
  apply QuadExt.ext <;> simp [mul_fst, mul_snd] <;> ring
lemma commRing_zero_mul [CommRing R] (a : QuadExt R p) : 0 * a = 0 := by
  apply QuadExt.ext <;> simp [mul_fst, mul_snd, zero_fst, zero_snd]
lemma commRing_mul_zero [CommRing R] (a : QuadExt R p) : a * 0 = 0 := by
  apply QuadExt.ext <;> simp [mul_fst, mul_snd, zero_fst, zero_snd]
lemma commRing_one_mul [CommRing R] (a : QuadExt R p) : 1 * a = a := by
  apply QuadExt.ext <;> simp [mul_fst, mul_snd, one_fst, one_snd]
lemma commRing_mul_one [CommRing R] (a : QuadExt R p) : a * 1 = a := by
  apply QuadExt.ext <;> simp [mul_fst, mul_snd, one_fst, one_snd]
lemma commRing_left_distrib [CommRing R] (a b c : QuadExt R p) :
    a * (b + c) = a * b + a * c := by
  apply QuadExt.ext <;> simp [mul_fst, mul_snd, add_fst, add_snd] <;> ring
lemma commRing_right_distrib [CommRing R] (a b c : QuadExt R p) :
    (a + b) * c = a * c + b * c := by
  apply QuadExt.ext <;> simp [mul_fst, mul_snd, add_fst, add_snd] <;> ring
lemma commRing_mul_comm [CommRing R] (a b : QuadExt R p) : a * b = b * a := by
  apply QuadExt.ext <;> simp [mul_fst, mul_snd] <;> ring

instance instCommRing [CommRing R] : CommRing (QuadExt R p) where
  add_assoc := commRing_add_assoc
  zero_add := commRing_zero_add
  add_zero := commRing_add_zero
  nsmul := nsmulRec
  add_comm := commRing_add_comm
  zsmul := zsmulRec
  sub_eq_add_neg := commRing_sub_eq
  neg_add_cancel := commRing_neg_add
  left_distrib := commRing_left_distrib
  right_distrib := commRing_right_distrib
  zero_mul := commRing_zero_mul
  mul_zero := commRing_mul_zero
  mul_assoc := commRing_mul_assoc
  one_mul := commRing_one_mul
  mul_one := commRing_mul_one
  mul_comm := commRing_mul_comm

lemma inlHom_map_one [CommRing R] : (inl (p := p) (1 : R)) = 1 := rfl
lemma inlHom_map_mul [CommRing R] (a b : R) : inl (p := p) (a * b) = inl a * inl b := by
  apply QuadExt.ext <;> simp [inl, mul_fst, mul_snd]
lemma inlHom_map_zero [CommRing R] : (inl (p := p) (0 : R)) = 0 := rfl
lemma inlHom_map_add [CommRing R] (a b : R) : inl (p := p) (a + b) = inl a + inl b := by
  apply QuadExt.ext <;> simp [inl, add_fst, add_snd]

def inlHom [CommRing R] : R →+* QuadExt R p :=
  ⟨⟨⟨inl, inlHom_map_one⟩, inlHom_map_mul⟩, inlHom_map_zero, inlHom_map_add⟩

lemma evalHom_map_one [CommRing R] (φ : R →+* ℂ) (s : ℂ) :
    φ (1 : QuadExt R p).fst + φ (1 : QuadExt R p).snd * s = 1 := by
  simp [one_fst, one_snd]
lemma evalHom_map_mul [CommRing R] (φ : R →+* ℂ) {s : ℂ} (hs : s ^ 2 = φ p)
    (x y : QuadExt R p) :
    φ (x * y).fst + φ (x * y).snd * s =
      (φ x.fst + φ x.snd * s) * (φ y.fst + φ y.snd * s) := by
  simp only [mul_fst, mul_snd, map_add, map_mul]
  linear_combination -(φ x.snd * φ y.snd) * hs
lemma evalHom_map_zero [CommRing R] (φ : R →+* ℂ) (s : ℂ) :
    φ (0 : QuadExt R p).fst + φ (0 : QuadExt R p).snd * s = 0 := by
  simp [zero_fst, zero_snd]
lemma evalHom_map_add [CommRing R] (φ : R →+* ℂ) (s : ℂ) (x y : QuadExt R p) :
    φ (x + y).fst + φ (x + y).snd * s =
      (φ x.fst + φ x.snd * s) + (φ y.fst + φ y.snd * s) := by
  simp only [add_fst, add_snd, map_add]; ring

def evalHom [CommRing R] (φ : R →+* ℂ) {s : ℂ} (hs : s ^ 2 = φ p) : QuadExt R p →+* ℂ :=
  ⟨⟨⟨fun x => φ x.fst + φ x.snd * s, evalHom_map_one φ s⟩, evalHom_map_mul φ hs⟩,
   evalHom_map_zero φ s, evalHom_map_add φ s⟩

lemma evalHom_inl [CommRing R] (φ : R →+* ℂ) {s : ℂ} (hs : s ^ 2 = φ p) (a : R) :
    evalHom φ hs (inl a) = φ a := by
  change φ a + φ 0 * s = φ a; simp

lemma evalHom_gen [CommRing R] (φ : R →+* ℂ) {s : ℂ} (hs : s ^ 2 = φ p) :
    evalHom φ hs gen = s := by
  change φ 0 + φ 1 * s = s; simp

lemma mul_conj [CommRing R] (x : QuadExt R p) :
    x * conj x = inl (x.fst ^ 2 - x.snd ^ 2 * p) := by
  apply QuadExt.ext <;> simp [conj, inl, mul_fst, mul_snd] <;> ring

lemma sq_fst [CommRing R] (x : QuadExt R p) :
    (x ^ 2).fst = x.fst ^ 2 + x.snd ^ 2 * p := by
  rw [sq, mul_fst]; ring

lemma sq_snd [CommRing R] (x : QuadExt R p) :
    (x ^ 2).snd = 2 * x.fst * x.snd := by
  rw [sq, mul_snd]; ring

/-- If `p` is not a quotient of squares in an integral domain `R`, then `QuadExt R p` is an
integral domain! -/
lemma isDomain_of_not_sq [CommRing R] [IsDomain R]
    (hnsq : ∀ a b : R, b ≠ 0 → a ^ 2 ≠ b ^ 2 * p) : IsDomain (QuadExt R p) := by
  have : Nontrivial (QuadExt R p) :=
    ⟨⟨1, 0, fun h => one_ne_zero (congrArg QuadExt.fst h)⟩⟩
  have : NoZeroDivisors (QuadExt R p) := ⟨fun {x y} hxy => by
    have hA : x.fst * y.fst + x.snd * y.snd * p = 0 := congrArg QuadExt.fst hxy
    have hB : x.fst * y.snd + x.snd * y.fst = 0 := congrArg QuadExt.snd hxy
    by_cases hx2 : x.snd = 0
    · simp only [hx2, zero_mul, add_zero] at hA hB
      by_cases hx1 : x.fst = 0
      · exact Or.inl (QuadExt.ext hx1 hx2)
      · exact Or.inr (QuadExt.ext ((mul_eq_zero.mp hA).resolve_left hx1)
          ((mul_eq_zero.mp hB).resolve_left hx1))
    · by_cases hy2 : y.snd = 0
      · simp only [hy2, mul_zero, zero_mul, add_zero, zero_add] at hA hB
        by_cases hy1 : y.fst = 0
        · exact Or.inr (QuadExt.ext hy1 hy2)
        · exact Or.inl (QuadExt.ext ((mul_eq_zero.mp hA).resolve_right hy1)
            ((mul_eq_zero.mp hB).resolve_right hy1))
      · exfalso
        have h1 : x.snd * (y.snd ^ 2 * p - y.fst ^ 2) = 0 := by
          linear_combination y.snd * hA - y.fst * hB
        have h2 := (mul_eq_zero.mp h1).resolve_left hx2
        exact hnsq y.fst y.snd hy2 (sub_eq_zero.mp h2).symm⟩
  exact NoZeroDivisors.to_isDomain (QuadExt R p)

end QuadExt

/-- General odd-root multiplicity obstruction: if `q` has simple root `r` and `p(r) ≠ 0`, then
`a² p ≠ b² q` for all `a, b ∈ ℂ[t]` with `b ≠ 0`. -/
lemma poly_not_sq_mul_odd_root {r : ℂ} {p q : Polynomial ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hqr : Polynomial.rootMultiplicity r q = 1) (hpr : Polynomial.eval r p ≠ 0)
    (a b : Polynomial ℂ) (hb : b ≠ 0) :
    a ^ 2 * p ≠ b ^ 2 * q := by
  intro heq
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, zero_pow (by norm_num), zero_mul] at heq
    exact mul_ne_zero (pow_ne_zero 2 hb) hq heq.symm
  have h1 := congrArg (Polynomial.rootMultiplicity r) heq
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 ha0) hp),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 hb) hq),
    sq, Polynomial.rootMultiplicity_mul (mul_ne_zero ha0 ha0),
    sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hb hb),
    Polynomial.rootMultiplicity_eq_zero hpr, hqr] at h1
  omega

/-- The three radicand polynomials `p₁(t), p₂(t), p₃(t)` of the fiber product `C` over `ℙ¹`. -/
noncomputable def p1Poly : Polynomial ℂ :=
  Polynomial.X * (Polynomial.X - 1) * (Polynomial.X + 1)

noncomputable def p2Poly : Polynomial ℂ :=
  (Polynomial.X - Polynomial.C 2) * (Polynomial.C 2 * Polynomial.X - Polynomial.C 5) *
    (Polynomial.C 3 * Polynomial.X - Polynomial.C 8) * (Polynomial.X - Polynomial.C 3)

noncomputable def p3Poly : Polynomial ℂ :=
  (Polynomial.X - Polynomial.C 5) * (Polynomial.C 2 * Polynomial.X - Polynomial.C 11) *
    (Polynomial.C 3 * Polynomial.X - Polynomial.C 17) * (Polynomial.X - Polynomial.C 6)

lemma p1Poly_ne_zero : p1Poly ≠ 0 := by
  intro h; have := congrArg (Polynomial.eval 2) h; simp [p1Poly] at this; norm_num at this

lemma p2Poly_ne_zero : p2Poly ≠ 0 := by
  intro h; have := congrArg (Polynomial.eval 0) h; simp [p2Poly] at this

lemma p3Poly_ne_zero : p3Poly ≠ 0 := by
  intro h; have := congrArg (Polynomial.eval 0) h; simp [p3Poly] at this

lemma rootMult_0_p1Poly : Polynomial.rootMultiplicity 0 p1Poly = 1 := by
  have hfac : p1Poly =
      (Polynomial.X - Polynomial.C 0) * ((Polynomial.X - 1) * (Polynomial.X + 1)) := by
    simp [p1Poly]; ring
  rw [hfac, Polynomial.rootMultiplicity_mul (by rw [← hfac]; exact p1Poly_ne_zero),
    Polynomial.rootMultiplicity_X_sub_C,
    Polynomial.rootMultiplicity_eq_zero (by simp)]
  simp

lemma rootMult_2_p2Poly : Polynomial.rootMultiplicity 2 p2Poly = 1 := by
  have hfac : p2Poly = (Polynomial.X - Polynomial.C 2) *
      ((Polynomial.C 2 * Polynomial.X - Polynomial.C 5) *
        (Polynomial.C 3 * Polynomial.X - Polynomial.C 8) * (Polynomial.X - Polynomial.C 3)) := by
    simp [p2Poly]; ring
  rw [hfac, Polynomial.rootMultiplicity_mul (by rw [← hfac]; exact p2Poly_ne_zero),
    Polynomial.rootMultiplicity_X_sub_C,
    Polynomial.rootMultiplicity_eq_zero (by simp; norm_num)]
  simp

lemma rootMult_5_p3Poly : Polynomial.rootMultiplicity 5 p3Poly = 1 := by
  have hfac : p3Poly = (Polynomial.X - Polynomial.C 5) *
      ((Polynomial.C 2 * Polynomial.X - Polynomial.C 11) *
        (Polynomial.C 3 * Polynomial.X - Polynomial.C 17) * (Polynomial.X - Polynomial.C 6)) := by
    simp [p3Poly]; ring
  rw [hfac, Polynomial.rootMultiplicity_mul (by rw [← hfac]; exact p3Poly_ne_zero),
    Polynomial.rootMultiplicity_X_sub_C,
    Polynomial.rootMultiplicity_eq_zero (by simp; norm_num)]
  simp

/-- The 3-step tower of quadratic extensions `R₁ = ℂ[t][s₁]`, `R₂ = R₁[s₂]`, `R₃ = R₂[s₃]`. -/
abbrev R1 := QuadExt (Polynomial ℂ) p1Poly
abbrev R2 := QuadExt R1 (QuadExt.inl p2Poly)
abbrev R3 := QuadExt R2 (QuadExt.inl (QuadExt.inl p3Poly))

lemma isDomain_R1 : IsDomain R1 :=
  QuadExt.isDomain_of_not_sq (fun a b hb heq => by
    have h1 : a ^ 2 * 1 = b ^ 2 * p1Poly := by rw [mul_one, heq]
    exact poly_not_sq_mul_odd_root one_ne_zero p1Poly_ne_zero rootMult_0_p1Poly
      (by simp) a b hb h1)

lemma p1_not_sq_in_poly (a b : Polynomial ℂ) (hb : b ≠ 0) : a ^ 2 ≠ b ^ 2 * p1Poly := by
  intro heq
  exact poly_not_sq_mul_odd_root one_ne_zero p1Poly_ne_zero rootMult_0_p1Poly
    (by simp) a b hb (by rw [mul_one, heq])

lemma R1_not_sq_mul_odd {r : ℂ} {p q : Polynomial ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hqr : Polynomial.rootMultiplicity r q = 1)
    (hpr : Polynomial.eval r p ≠ 0) (hp1r : Polynomial.eval r p1Poly ≠ 0)
    (a b : R1) (hb : b ≠ 0) :
    a ^ 2 * QuadExt.inl p ≠ b ^ 2 * QuadExt.inl q := by
  intro heq
  have hN : b.fst ^ 2 - b.snd ^ 2 * p1Poly ≠ 0 := by
    intro h0
    by_cases hbs : b.snd = 0
    · rw [hbs, zero_pow (by norm_num), zero_mul, sub_zero] at h0
      exact hb (QuadExt.ext ((pow_eq_zero_iff (by norm_num)).mp h0) hbs)
    · exact p1_not_sq_in_poly b.fst b.snd hbs (sub_eq_zero.mp h0)
  let u : R1 := a * b.conj
  have hu : u ^ 2 * QuadExt.inl p = QuadExt.inl ((b.fst ^ 2 - b.snd ^ 2 * p1Poly) ^ 2 * q) := by
    have hmul : u ^ 2 * QuadExt.inl p = (b * b.conj) ^ 2 * QuadExt.inl q := by
      dsimp only [u]
      rw [mul_pow, mul_right_comm, heq, mul_right_comm, ← mul_pow]
    have hsq : (QuadExt.inl (p := p1Poly) (b.fst ^ 2 - b.snd ^ 2 * p1Poly)) ^ 2 * QuadExt.inl q =
        QuadExt.inl ((b.fst ^ 2 - b.snd ^ 2 * p1Poly) ^ 2 * q) := by
      rw [sq, ← QuadExt.inlHom_map_mul, ← QuadExt.inlHom_map_mul, ← sq]
    rw [QuadExt.mul_conj, hsq] at hmul
    exact hmul
  have hfst : (u.fst ^ 2 + u.snd ^ 2 * p1Poly) * p =
      (b.fst ^ 2 - b.snd ^ 2 * p1Poly) ^ 2 * q := by
    have := congrArg QuadExt.fst hu
    simpa [QuadExt.mul_fst, QuadExt.sq_fst, QuadExt.inl] using this
  have hsnd : 2 * u.fst * u.snd * p = 0 := by
    have := congrArg QuadExt.snd hu
    simpa [QuadExt.mul_snd, QuadExt.sq_snd, QuadExt.inl] using this
  have huv : u.fst = 0 ∨ u.snd = 0 := by
    have h2 : 2 * u.fst * u.snd = 0 := (mul_eq_zero.mp hsnd).resolve_right hp
    have h2' : u.fst * u.snd = 0 := by
      have : (2 : Polynomial ℂ) * (u.fst * u.snd) = 0 := by linear_combination h2
      exact (mul_eq_zero.mp this).resolve_left (by
        intro h0; have := congrArg (Polynomial.eval 0) h0; norm_num at this)
    exact mul_eq_zero.mp h2'
  rcases huv with hu1 | hu2
  · rw [hu1, zero_pow (by norm_num), zero_add, mul_assoc] at hfst
    exact poly_not_sq_mul_odd_root (mul_ne_zero p1Poly_ne_zero hp) hq hqr
      (by simp [mul_ne_zero hp1r hpr]) u.snd _ hN hfst
  · rw [hu2, zero_pow (by norm_num), zero_mul, add_zero] at hfst
    exact poly_not_sq_mul_odd_root hp hq hqr hpr u.fst _ hN hfst

lemma isDomain_R2 : IsDomain R2 := by
  let _ : IsDomain R1 := isDomain_R1
  refine QuadExt.isDomain_of_not_sq (fun a b hb heq => ?_)
  have h1 : a ^ 2 * QuadExt.inl (1 : Polynomial ℂ) = b ^ 2 * QuadExt.inl p2Poly := by
    rw [QuadExt.inlHom_map_one, mul_one, heq]
  exact R1_not_sq_mul_odd one_ne_zero p2Poly_ne_zero rootMult_2_p2Poly
    (by simp) (by simp [p1Poly]; norm_num) a b hb h1

lemma isDomain_R3 : IsDomain R3 := by
  let _ : IsDomain R1 := isDomain_R1
  let _ : IsDomain R2 := isDomain_R2
  refine QuadExt.isDomain_of_not_sq (fun a b hb heq => ?_)
  have hp1_5 : Polynomial.eval 5 p1Poly ≠ 0 := by simp [p1Poly]; norm_num
  have hp2_5 : Polynomial.eval 5 p2Poly ≠ 0 := by simp [p2Poly]; norm_num
  have hN : b.fst ^ 2 - b.snd ^ 2 * QuadExt.inl p2Poly ≠ 0 := by
    intro h0
    by_cases hbs : b.snd = 0
    · rw [hbs, zero_pow (by norm_num), zero_mul, sub_zero] at h0
      exact hb (QuadExt.ext ((pow_eq_zero_iff (by norm_num)).mp h0) hbs)
    · exact R1_not_sq_mul_odd one_ne_zero p2Poly_ne_zero rootMult_2_p2Poly
        (by simp) (by simp [p1Poly]; norm_num) b.fst b.snd hbs
        (by rw [QuadExt.inlHom_map_one, mul_one]; exact sub_eq_zero.mp h0)
  let u : R2 := a * b.conj
  have hu : u ^ 2 = QuadExt.inl ((b.fst ^ 2 - b.snd ^ 2 * QuadExt.inl p2Poly) ^ 2 *
      QuadExt.inl p3Poly) := by
    have hmul : u ^ 2 = (b * b.conj) ^ 2 * QuadExt.inl (QuadExt.inl p3Poly) := by
      dsimp only [u]
      rw [mul_pow, heq, mul_right_comm, ← mul_pow]
    have hsq : (QuadExt.inl (p := QuadExt.inl p2Poly)
          (b.fst ^ 2 - b.snd ^ 2 * QuadExt.inl p2Poly)) ^ 2 *
        QuadExt.inl (QuadExt.inl p3Poly) =
        QuadExt.inl ((b.fst ^ 2 - b.snd ^ 2 * QuadExt.inl p2Poly) ^ 2 * QuadExt.inl p3Poly) := by
      rw [sq, ← QuadExt.inlHom_map_mul, ← QuadExt.inlHom_map_mul, ← sq]
    rw [QuadExt.mul_conj, hsq] at hmul
    exact hmul
  have hfst : u.fst ^ 2 + u.snd ^ 2 * QuadExt.inl p2Poly =
      (b.fst ^ 2 - b.snd ^ 2 * QuadExt.inl p2Poly) ^ 2 * QuadExt.inl p3Poly := by
    have h := congrArg QuadExt.fst hu
    rw [QuadExt.sq_fst] at h
    exact h
  have hsnd : 2 * u.fst * u.snd = 0 := by
    have h := congrArg QuadExt.snd hu
    rw [QuadExt.sq_snd] at h
    exact h
  have huv : u.fst = 0 ∨ u.snd = 0 := by
    have h2 : (2 : R1) * (u.fst * u.snd) = 0 := by rw [← mul_assoc]; exact hsnd
    have h2ne : (2 : R1) ≠ 0 := by
      intro h0
      rw [← one_add_one_eq_two] at h0
      have h0' := congrArg QuadExt.fst h0
      rw [QuadExt.add_fst, QuadExt.one_fst, QuadExt.zero_fst] at h0'
      have := congrArg (Polynomial.eval 0) h0'; norm_num at this
    exact mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2ne)
  rcases huv with hu1 | hu2
  · rw [hu1, zero_pow (by norm_num), zero_add] at hfst
    exact R1_not_sq_mul_odd p2Poly_ne_zero p3Poly_ne_zero rootMult_5_p3Poly
      hp2_5 hp1_5 u.snd _ hN hfst
  · rw [hu2, zero_pow (by norm_num), zero_mul, add_zero] at hfst
    exact R1_not_sq_mul_odd one_ne_zero p3Poly_ne_zero rootMult_5_p3Poly
      (by simp) hp1_5 u.fst _ hN (by rw [QuadExt.inlHom_map_one, mul_one]; exact hfst)

/-- Ring homomorphism `ℂ →+* R3` and `Polynomial ℂ →+* R3`. -/
noncomputable def polyToR3 : Polynomial ℂ →+* R3 :=
  QuadExt.inlHom.comp (QuadExt.inlHom.comp QuadExt.inlHom)

noncomputable def cToR3 : ℂ →+* R3 := polyToR3.comp Polynomial.C

/-- Evaluation ring homomorphism `R3 →+* ℂ` at `(t, s₁, s₂, s₃)` with `s_i² = p_i(t)`. -/
noncomputable def evalR1 (t s₁ : ℂ) (h₁ : s₁ ^ 2 = p1Poly.eval t) : R1 →+* ℂ :=
  QuadExt.evalHom (Polynomial.evalRingHom t) h₁

lemma evalR1_inl (t s₁ : ℂ) (h₁ : s₁ ^ 2 = p1Poly.eval t) (p : Polynomial ℂ) :
    evalR1 t s₁ h₁ (QuadExt.inl p) = p.eval t := by
  change p.eval t + Polynomial.eval t 0 * s₁ = p.eval t; simp

lemma evalR1_gen (t s₁ : ℂ) (h₁ : s₁ ^ 2 = p1Poly.eval t) :
    evalR1 t s₁ h₁ QuadExt.gen = s₁ := by
  change Polynomial.eval t 0 + Polynomial.eval t 1 * s₁ = s₁; simp

lemma evalR2_sq (t s₁ s₂ : ℂ) (h₁ : s₁ ^ 2 = p1Poly.eval t) (h₂ : s₂ ^ 2 = p2Poly.eval t) :
    s₂ ^ 2 = evalR1 t s₁ h₁ (QuadExt.inl p2Poly) := by
  rw [evalR1_inl]; exact h₂

noncomputable def evalR2 (t s₁ s₂ : ℂ) (h₁ : s₁ ^ 2 = p1Poly.eval t)
    (h₂ : s₂ ^ 2 = p2Poly.eval t) : R2 →+* ℂ :=
  QuadExt.evalHom (evalR1 t s₁ h₁) (evalR2_sq t s₁ s₂ h₁ h₂)

lemma evalR2_inl (t s₁ s₂ : ℂ) (h₁ : s₁ ^ 2 = p1Poly.eval t)
    (h₂ : s₂ ^ 2 = p2Poly.eval t) (a : R1) :
    evalR2 t s₁ s₂ h₁ h₂ (QuadExt.inl a) = evalR1 t s₁ h₁ a := by
  change evalR1 t s₁ h₁ a + evalR1 t s₁ h₁ 0 * s₂ = evalR1 t s₁ h₁ a; simp

lemma evalR2_gen (t s₁ s₂ : ℂ) (h₁ : s₁ ^ 2 = p1Poly.eval t) (h₂ : s₂ ^ 2 = p2Poly.eval t) :
    evalR2 t s₁ s₂ h₁ h₂ QuadExt.gen = s₂ := by
  change evalR1 t s₁ h₁ 0 + evalR1 t s₁ h₁ 1 * s₂ = s₂; simp

lemma evalR3_sq (t s₁ s₂ s₃ : ℂ) (h₁ : s₁ ^ 2 = p1Poly.eval t) (h₂ : s₂ ^ 2 = p2Poly.eval t)
    (h₃ : s₃ ^ 2 = p3Poly.eval t) :
    s₃ ^ 2 = evalR2 t s₁ s₂ h₁ h₂ (QuadExt.inl (QuadExt.inl p3Poly)) := by
  rw [evalR2_inl, evalR1_inl]; exact h₃

noncomputable def evalR3 (t s₁ s₂ s₃ : ℂ) (h₁ : s₁ ^ 2 = p1Poly.eval t)
    (h₂ : s₂ ^ 2 = p2Poly.eval t) (h₃ : s₃ ^ 2 = p3Poly.eval t) : R3 →+* ℂ :=
  QuadExt.evalHom (evalR2 t s₁ s₂ h₁ h₂) (evalR3_sq t s₁ s₂ s₃ h₁ h₂ h₃)

lemma evalR3_inl (t s₁ s₂ s₃ : ℂ) (h₁ : s₁ ^ 2 = p1Poly.eval t) (h₂ : s₂ ^ 2 = p2Poly.eval t)
    (h₃ : s₃ ^ 2 = p3Poly.eval t) (a : R2) :
    evalR3 t s₁ s₂ s₃ h₁ h₂ h₃ (QuadExt.inl a) = evalR2 t s₁ s₂ h₁ h₂ a := by
  change evalR2 t s₁ s₂ h₁ h₂ a + evalR2 t s₁ s₂ h₁ h₂ 0 * s₃ = evalR2 t s₁ s₂ h₁ h₂ a; simp

lemma evalR3_gen (t s₁ s₂ s₃ : ℂ) (h₁ : s₁ ^ 2 = p1Poly.eval t) (h₂ : s₂ ^ 2 = p2Poly.eval t)
    (h₃ : s₃ ^ 2 = p3Poly.eval t) :
    evalR3 t s₁ s₂ s₃ h₁ h₂ h₃ QuadExt.gen = s₃ := by
  change evalR2 t s₁ s₂ h₁ h₂ 0 + evalR2 t s₁ s₂ h₁ h₂ 1 * s₃ = s₃; simp

lemma evalR3_polyToR3 (t s₁ s₂ s₃ : ℂ) (h₁ : s₁ ^ 2 = p1Poly.eval t)
    (h₂ : s₂ ^ 2 = p2Poly.eval t) (h₃ : s₃ ^ 2 = p3Poly.eval t) (p : Polynomial ℂ) :
    evalR3 t s₁ s₂ s₃ h₁ h₂ h₃ (polyToR3 p) = p.eval t := by
  change evalR3 t s₁ s₂ s₃ h₁ h₂ h₃ (QuadExt.inl (QuadExt.inl (QuadExt.inl p))) = p.eval t
  rw [evalR3_inl, evalR2_inl, evalR1_inl]

/-- Cleared-denominator polynomial coordinates of `C` in `R3` and in `ℂ²⁷`! -/
noncomputable def cAffVec (t s₁ s₂ s₃ : ℂ) : Fin 27 → ℂ :=
  tripleSegreVec ![t, s₁, 1] ![(2 * t - 5) * (t - 3), s₂, (t - 3) ^ 2]
    ![(2 * t - 11) * (t - 6), s₃, (t - 6) ^ 2]

noncomputable def cAffVecR3 : Fin 27 → R3 :=
  let u : Fin 3 → R3 := ![polyToR3 Polynomial.X, QuadExt.inl (QuadExt.inl QuadExt.gen), 1]
  let v : Fin 3 → R3 :=
    ![polyToR3 ((Polynomial.C 2 * Polynomial.X - Polynomial.C 5) * (Polynomial.X - Polynomial.C 3)),
      QuadExt.inl QuadExt.gen,
      polyToR3 ((Polynomial.X - Polynomial.C 3) ^ 2)]
  let w : Fin 3 → R3 :=
    ![polyToR3 ((Polynomial.C 2 * Polynomial.X - Polynomial.C 11) *
        (Polynomial.X - Polynomial.C 6)),
      QuadExt.gen,
      polyToR3 ((Polynomial.X - Polynomial.C 6) ^ 2)]
  fun m => u (triIdx.symm m).1 * v (triIdx.symm m).2.1 * w (triIdx.symm m).2.2

lemma evalR3_cAffVecR3 (t s₁ s₂ s₃ : ℂ) (h₁ : s₁ ^ 2 = p1Poly.eval t)
    (h₂ : s₂ ^ 2 = p2Poly.eval t) (h₃ : s₃ ^ 2 = p3Poly.eval t) (m : Fin 27) :
    evalR3 t s₁ s₂ s₃ h₁ h₂ h₃ (cAffVecR3 m) = cAffVec t s₁ s₂ s₃ m := by
  have hpoly := evalR3_polyToR3 t s₁ s₂ s₃ h₁ h₂ h₃
  have hs1 : evalR3 t s₁ s₂ s₃ h₁ h₂ h₃ (QuadExt.inl (QuadExt.inl QuadExt.gen)) = s₁ := by
    rw [evalR3_inl, evalR2_inl, evalR1_gen]
  have hs2 : evalR3 t s₁ s₂ s₃ h₁ h₂ h₃ (QuadExt.inl QuadExt.gen) = s₂ := by
    rw [evalR3_inl, evalR2_gen]
  have hs3 : evalR3 t s₁ s₂ s₃ h₁ h₂ h₃ QuadExt.gen = s₃ := evalR3_gen t s₁ s₂ s₃ h₁ h₂ h₃
  obtain ⟨⟨i, j, k⟩, rfl⟩ := triIdx.surjective m
  simp only [cAffVecR3, cAffVec, tripleSegreVec, Equiv.symm_apply_apply, map_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [hpoly, hs1, hs2, hs3]

lemma evalR3_eval₂ (F : MvPolynomial (Fin 27) ℂ) (t s₁ s₂ s₃ : ℂ)
    (h₁ : s₁ ^ 2 = p1Poly.eval t) (h₂ : s₂ ^ 2 = p2Poly.eval t) (h₃ : s₃ ^ 2 = p3Poly.eval t) :
    evalR3 t s₁ s₂ s₃ h₁ h₂ h₃ (MvPolynomial.eval₂ cToR3 cAffVecR3 F) =
      MvPolynomial.eval (cAffVec t s₁ s₂ s₃) F := by
  rw [MvPolynomial.hom_eval₂]
  have hC : (evalR3 t s₁ s₂ s₃ h₁ h₂ h₃).comp cToR3 = RingHom.id ℂ := by
    ext z
    simp only [RingHom.comp_apply, RingHom.id_apply, cToR3, evalR3_polyToR3, Polynomial.eval_C]
  rw [hC, MvPolynomial.eval₂_id]
  exact congrArg (fun v => MvPolynomial.eval v F) (funext (evalR3_cAffVecR3 t s₁ s₂ s₃ h₁ h₂ h₃))

/-- Walsh-Hadamard uniqueness: if `x ∈ R3` evaluates to `0` at all affine points `(t, s₁, s₂, s₃)`
with `t ∉ {3, 6}`, then `x = 0` in `R3`! -/
lemma R3_eq_zero_of_evalR3_zero (x : R3)
    (h : ∀ (t s₁ s₂ s₃ : ℂ) (h₁ : s₁ ^ 2 = p1Poly.eval t) (h₂ : s₂ ^ 2 = p2Poly.eval t)
      (h₃ : s₃ ^ 2 = p3Poly.eval t), t ≠ 3 → t ≠ 6 → evalR3 t s₁ s₂ s₃ h₁ h₂ h₃ x = 0) :
    x = 0 := by
  -- Step 1: for all t with p₁(t) p₂(t) p₃(t) ≠ 0, all 8 polynomial coefficients vanish at t!
  have h8 : ∀ t : ℂ, (p1Poly * p2Poly * p3Poly).eval t ≠ 0 →
      x.fst.fst.fst.eval t = 0 ∧ x.fst.fst.snd.eval t = 0 ∧
      x.fst.snd.fst.eval t = 0 ∧ x.fst.snd.snd.eval t = 0 ∧
      x.snd.fst.fst.eval t = 0 ∧ x.snd.fst.snd.eval t = 0 ∧
      x.snd.snd.fst.eval t = 0 ∧ x.snd.snd.snd.eval t = 0 := by
    intro t ht
    simp only [Polynomial.eval_mul] at ht
    have hp1 : p1Poly.eval t ≠ 0 := fun hz => ht (by simp [hz])
    have hp2 : p2Poly.eval t ≠ 0 := fun hz => ht (by simp [hz])
    have hp3 : p3Poly.eval t ≠ 0 := fun hz => ht (by simp [hz])
    have ht3 : t ≠ 3 := fun hz => hp2 (by rw [hz]; simp [p2Poly])
    have ht6 : t ≠ 6 := fun hz => hp3 (by rw [hz]; simp [p3Poly])
    rcases complex_exists_sq (p1Poly.eval t) with ⟨s₁, hs₁⟩
    rcases complex_exists_sq (p2Poly.eval t) with ⟨s₂, hs₂⟩
    rcases complex_exists_sq (p3Poly.eval t) with ⟨s₃, hs₃⟩
    have hs₁_ne : s₁ ≠ 0 := fun hz => hp1 (by rw [← hs₁, hz]; norm_num)
    have hs₂_ne : s₂ ≠ 0 := fun hz => hp2 (by rw [← hs₂, hz]; norm_num)
    have hs₃_ne : s₃ ≠ 0 := fun hz => hp3 (by rw [← hs₃, hz]; norm_num)
    have hsplit : ∀ (a b s : ℂ), s ≠ 0 → a + b * s = 0 → a + b * (-s) = 0 → a = 0 ∧ b = 0 := by
      intro a b s hs hpos hneg
      have ha : a = 0 := by linear_combination (1 / 2 : ℂ) * (hpos + hneg)
      have hbs : b * s = 0 := by linear_combination (1 / 2 : ℂ) * (hpos - hneg)
      exact ⟨ha, (mul_eq_zero.mp hbs).resolve_right hs⟩
    -- Peel s₃
    have hR2 : ∀ (y : R2) (s₁' s₂' : ℂ) (hs₁' : s₁' ^ 2 = p1Poly.eval t)
        (hs₂' : s₂' ^ 2 = p2Poly.eval t),
        (y = x.fst ∨ y = x.snd) → evalR2 t s₁' s₂' hs₁' hs₂' y = 0 := by
      intro y s₁' s₂' hs₁' hs₂' hy
      have hp := h t s₁' s₂' s₃ hs₁' hs₂' hs₃ ht3 ht6
      have hn := h t s₁' s₂' (-s₃) hs₁' hs₂' (by linear_combination hs₃) ht3 ht6
      have hpair := hsplit _ _ s₃ hs₃_ne hp hn
      rcases hy with rfl | rfl
      · exact hpair.1
      · exact hpair.2
    -- Peel s₂
    have hR1 : ∀ (z : R1) (s₁' : ℂ) (hs₁' : s₁' ^ 2 = p1Poly.eval t),
        (z = x.fst.fst ∨ z = x.fst.snd ∨ z = x.snd.fst ∨ z = x.snd.snd) →
        evalR1 t s₁' hs₁' z = 0 := by
      intro z s₁' hs₁' hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (hsplit _ _ s₂ hs₂_ne (hR2 x.fst s₁' s₂ hs₁' hs₂ (Or.inl rfl))
          (hR2 x.fst s₁' (-s₂) hs₁' (by linear_combination hs₂) (Or.inl rfl))).1
      · exact (hsplit _ _ s₂ hs₂_ne (hR2 x.fst s₁' s₂ hs₁' hs₂ (Or.inl rfl))
          (hR2 x.fst s₁' (-s₂) hs₁' (by linear_combination hs₂) (Or.inl rfl))).2
      · exact (hsplit _ _ s₂ hs₂_ne (hR2 x.snd s₁' s₂ hs₁' hs₂ (Or.inr rfl))
          (hR2 x.snd s₁' (-s₂) hs₁' (by linear_combination hs₂) (Or.inr rfl))).1
      · exact (hsplit _ _ s₂ hs₂_ne (hR2 x.snd s₁' s₂ hs₁' hs₂ (Or.inr rfl))
          (hR2 x.snd s₁' (-s₂) hs₁' (by linear_combination hs₂) (Or.inr rfl))).2
    -- Peel s₁
    have h1 := hsplit _ _ s₁ hs₁_ne (hR1 x.fst.fst s₁ hs₁ (Or.inl rfl))
      (hR1 x.fst.fst (-s₁) (by linear_combination hs₁) (Or.inl rfl))
    have h2 := hsplit _ _ s₁ hs₁_ne (hR1 x.fst.snd s₁ hs₁ (Or.inr (Or.inl rfl)))
      (hR1 x.fst.snd (-s₁) (by linear_combination hs₁) (Or.inr (Or.inl rfl)))
    have h3 := hsplit _ _ s₁ hs₁_ne (hR1 x.snd.fst s₁ hs₁ (Or.inr (Or.inr (Or.inl rfl))))
      (hR1 x.snd.fst (-s₁) (by linear_combination hs₁) (Or.inr (Or.inr (Or.inl rfl))))
    have h4 := hsplit _ _ s₁ hs₁_ne (hR1 x.snd.snd s₁ hs₁ (Or.inr (Or.inr (Or.inr rfl))))
      (hR1 x.snd.snd (-s₁) (by linear_combination hs₁) (Or.inr (Or.inr (Or.inr rfl))))
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2⟩
  -- Step 2: any polynomial vanishing on {t | (p1*p2*p3)(t) ≠ 0} is identically 0!
  have hpoly_zero : ∀ p : Polynomial ℂ,
      (∀ t : ℂ, (p1Poly * p2Poly * p3Poly).eval t ≠ 0 → p.eval t = 0) → p = 0 := by
    intro p hp
    by_contra hne
    have hprod_ne : p1Poly * p2Poly * p3Poly ≠ 0 :=
      mul_ne_zero (mul_ne_zero p1Poly_ne_zero p2Poly_ne_zero) p3Poly_ne_zero
    have huniv : (Set.univ : Set ℂ) ⊆
        (((p1Poly * p2Poly * p3Poly).roots.toFinset ∪ p.roots.toFinset : Finset ℂ) : Set ℂ) := by
      intro t _
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hprod_ne, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      by_cases ht : (p1Poly * p2Poly * p3Poly).eval t = 0
      · exact Or.inl ht
      · exact Or.inr (hp t ht)
    exact Set.infinite_univ (((p1Poly * p2Poly * p3Poly).roots.toFinset ∪
      p.roots.toFinset).finite_toSet.subset huniv)
  apply QuadExt.ext <;> apply QuadExt.ext <;> apply QuadExt.ext
  · exact hpoly_zero _ (fun t ht => (h8 t ht).1)
  · exact hpoly_zero _ (fun t ht => (h8 t ht).2.1)
  · exact hpoly_zero _ (fun t ht => (h8 t ht).2.2.1)
  · exact hpoly_zero _ (fun t ht => (h8 t ht).2.2.2.1)
  · exact hpoly_zero _ (fun t ht => (h8 t ht).2.2.2.2.1)
  · exact hpoly_zero _ (fun t ht => (h8 t ht).2.2.2.2.2.1)
  · exact hpoly_zero _ (fun t ht => (h8 t ht).2.2.2.2.2.2.1)
  · exact hpoly_zero _ (fun t ht => (h8 t ht).2.2.2.2.2.2.2)

/-- Every affine quadruple `(t, s₁, s₂, s₃)` with `t ∉ {3, 6}` and `s_i² = p_i(t)` yields a point
of `C` represented by `cAffVec t s₁ s₂ s₃`! -/
lemma cAffVec_mem_C {t s₁ s₂ s₃ : ℂ} (h₁ : s₁ ^ 2 = p1Poly.eval t)
    (h₂ : s₂ ^ 2 = p2Poly.eval t) (h₃ : s₃ ^ 2 = p3Poly.eval t) (ht3 : t ≠ 3) (ht6 : t ≠ 6) :
    ∃ (hne : cAffVec t s₁ s₂ s₃ ≠ 0),
      Projectivization.mk ℂ (cAffVec t s₁ s₂ s₃) hne ∈ CCarrier := by
  have hdt3 : t - 3 ≠ 0 := sub_ne_zero.mpr ht3
  have hdt6 : t - 6 ≠ 0 := sub_ne_zero.mpr ht6
  have hE1 : s₁ ^ 2 = t ^ 3 - t := by simp [p1Poly] at h₁; linear_combination h₁
  have hE2 : (s₂ / (t - 3) ^ 2) ^ 2 = ((2 * t - 5) / (t - 3)) ^ 3 - (2 * t - 5) / (t - 3) := by
    simp [p2Poly] at h₂
    field_simp [hdt3]; linear_combination h₂
  have hE3 : (s₃ / (t - 6) ^ 2) ^ 2 = ((2 * t - 11) / (t - 6)) ^ 3 - (2 * t - 11) / (t - 6) := by
    simp [p3Poly] at h₃
    field_simp [hdt6]; linear_combination h₃
  let P₁ := ePointAff t s₁ hE1
  let P₂ := ePointAff ((2 * t - 5) / (t - 3)) (s₂ / (t - 3) ^ 2) hE2
  let P₃ := ePointAff ((2 * t - 11) / (t - 6)) (s₃ / (t - 6) ^ 2) hE3
  have h12 : pi1 P₁ = pi2 P₂ := by
    rw [pi1, pi2, xProj_aff, xProj_aff, mobius_mk det_pi2, mk_eq_mk_iff_exists_ne_zero]
    refine ⟨t - 3, hdt3, ?_⟩
    ext j; fin_cases j <;> simp [mobiusVec] <;> (field_simp [hdt3]; ring)
  have h13 : pi1 P₁ = pi3 P₃ := by
    rw [pi1, pi3, xProj_aff, xProj_aff, mobius_mk det_pi3, mk_eq_mk_iff_exists_ne_zero]
    refine ⟨t - 6, hdt6, ?_⟩
    ext j; fin_cases j <;> simp [mobiusVec] <;> (field_simp [hdt6]; ring)
  have hne : cAffVec t s₁ s₂ s₃ ≠ 0 := by
    refine tripleSegreVec_ne_zero (vecAff_ne_zero t s₁) ?_ ?_
    · intro hz; exact pow_ne_zero 2 hdt3 (by simpa using congrFun hz 2)
    · intro hz; exact pow_ne_zero 2 hdt6 (by simpa using congrFun hz 2)
  refine ⟨hne, P₁, P₂, P₃, ?_, h12, h13⟩
  change Projectivization.mk ℂ (cAffVec t s₁ s₂ s₃) hne =
    tripleSegre (Projectivization.mk ℂ ![t, s₁, 1] _)
      (Projectivization.mk ℂ ![(2 * t - 5) / (t - 3), s₂ / (t - 3) ^ 2, 1] _)
      (Projectivization.mk ℂ ![(2 * t - 11) / (t - 6), s₃ / (t - 6) ^ 2, 1] _)
  rw [tripleSegre_mk, mk_eq_mk_iff_exists_ne_zero]
  refine ⟨(t - 3) ^ 2 * (t - 6) ^ 2, mul_ne_zero (pow_ne_zero 2 hdt3) (pow_ne_zero 2 hdt6), ?_⟩
  ext m
  obtain ⟨⟨i, j, k⟩, rfl⟩ := triIdx.surjective m
  simp only [cAffVec, Pi.smul_apply, smul_eq_mul, tripleSegreVec_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> (field_simp [hdt3, hdt6]; try ring)

/-- Real-valued radicands for the continuous boundary limits at `t = 3`, `t = 6`, and `t = ∞`! -/
def p1R (t : ℝ) : ℝ := t * (t - 1) * (t + 1)
def q2R (t : ℝ) : ℝ := (t - 2) * (2 * t - 5) * (3 * t - 8)
def p2R (t : ℝ) : ℝ := q2R t * (t - 3)
def q3R (t : ℝ) : ℝ := (t - 5) * (2 * t - 11) * (3 * t - 17)
def p3R (t : ℝ) : ℝ := q3R t * (t - 6)

lemma exists_sign_sqrt (y : ℂ) (r : ℝ) (hr : 0 ≤ r) (hy : y ^ 2 = (r : ℂ)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ y = ((ε * Real.sqrt r : ℝ) : ℂ) := by
  have hsq : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr
  have hfac : (y - ((Real.sqrt r : ℝ) : ℂ)) * (y + ((Real.sqrt r : ℝ) : ℂ)) = 0 := by
    linear_combination hy - hsq
  rcases mul_eq_zero.mp hfac with hp | hn
  · exact ⟨1, Or.inl rfl, by simp [sub_eq_zero.mp hp]⟩
  · exact ⟨-1, Or.inr rfl, by simp [eq_neg_of_add_eq_zero_left hn]⟩

lemma tendsto_inv_add_two :
    Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1

lemma homogZeroAt_C_case_inf {F : MvPolynomial (Fin 27) ℂ} {d : ℕ} (hF : F.IsHomogeneous d)
    (haff : ∀ (t s₁ s₂ s₃ : ℂ), s₁ ^ 2 = p1Poly.eval t → s₂ ^ 2 = p2Poly.eval t →
      s₃ ^ 2 = p3Poly.eval t → t ≠ 3 → t ≠ 6 → eval (cAffVec t s₁ s₂ s₃) F = 0)
    (P₂ P₃ : ECarrier) (h12 : pi1 ePointO = pi2 P₂) (h13 : pi1 ePointO = pi3 P₃) :
    HomogZeroAt F (tripleSegre ePointO.1 P₂.1 P₃.1) := by
  have hP2_aff : ∃ y₂ : ℂ, ∃ hy₂ : y₂ ^ 2 = 2 ^ 3 - 2, P₂ = ePointAff 2 y₂ hy₂ := by
    rcases ePoint_cases P₂ with rfl | ⟨x₂, y₂, hy₂, rfl⟩
    · exfalso; rcases branch_disjoint_12 h12 with h | h <;> exact h (Or.inl rfl)
    · rw [pi1, pi2, xProj_O, xProj_aff, mobius_mk det_pi2, mk_eq_mk_iff_exists_ne_zero] at h12
      rcases h12 with ⟨c, hc, hcw⟩
      have h1 := congrFun hcw 1
      simp [mobiusVec] at h1
      have hx2 : x₂ = 2 := by linear_combination h1.resolve_left hc
      subst hx2
      exact ⟨y₂, hy₂, rfl⟩
  have hP3_aff : ∃ y₃ : ℂ, ∃ hy₃ : y₃ ^ 2 = 2 ^ 3 - 2, P₃ = ePointAff 2 y₃ hy₃ := by
    rcases ePoint_cases P₃ with rfl | ⟨x₃, y₃, hy₃, rfl⟩
    · exfalso; rcases branch_disjoint_13 h13 with h | h <;> exact h (Or.inl rfl)
    · rw [pi1, pi3, xProj_O, xProj_aff, mobius_mk det_pi3, mk_eq_mk_iff_exists_ne_zero] at h13
      rcases h13 with ⟨c, hc, hcw⟩
      have h1 := congrFun hcw 1
      simp [mobiusVec] at h1
      have hx3 : x₃ = 2 := by linear_combination h1.resolve_left hc
      subst hx3
      exact ⟨y₃, hy₃, rfl⟩
  rcases hP2_aff with ⟨y₂, hy₂, rfl⟩
  rcases hP3_aff with ⟨y₃, hy₃, rfl⟩
  rcases exists_sign_sqrt y₂ 6 (by norm_num) (by norm_num at hy₂ ⊢; exact hy₂) with
    ⟨ε₂, hε₂, hy₂_eq⟩
  rcases exists_sign_sqrt y₃ 6 (by norm_num) (by norm_num at hy₃ ⊢; exact hy₃) with
    ⟨ε₃, hε₃, hy₃_eq⟩
  let uInf : ℝ → (Fin 3 → ℂ) := fun s =>
    ![((Real.sqrt s / Real.sqrt (1 - s ^ 2) : ℝ) : ℂ), 1,
      ((s * Real.sqrt s / Real.sqrt (1 - s ^ 2) : ℝ) : ℂ)]
  let vInf : ℝ → (Fin 3 → ℂ) := fun s =>
    ![(((2 - 5 * s) / (1 - 3 * s) : ℝ) : ℂ),
      ((ε₂ * Real.sqrt ((1 - 2 * s) * (2 - 5 * s) * (3 - 8 * s) * (1 - 3 * s)) /
        (1 - 3 * s) ^ 2 : ℝ) : ℂ), 1]
  let wInf : ℝ → (Fin 3 → ℂ) := fun s =>
    ![(((2 - 11 * s) / (1 - 6 * s) : ℝ) : ℂ),
      ((ε₃ * Real.sqrt ((1 - 5 * s) * (2 - 11 * s) * (3 - 17 * s) * (1 - 6 * s)) /
        (1 - 6 * s) ^ 2 : ℝ) : ℂ), 1]
  let γ : ℝ → (Fin 27 → ℂ) := fun s => tripleSegreVec (uInf s) (vInf s) (wInf s)
  have hγ0 : γ 0 = tripleSegreVec ![0, 1, 0] ![2, y₂, 1] ![2, y₃, 1] := by
    ext m; obtain ⟨⟨i, j, k⟩, rfl⟩ := triIdx.surjective m
    simp only [γ, tripleSegreVec_apply, uInf, vInf, wInf, hy₂_eq, hy₃_eq]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num
  have hcont : ContinuousAt (fun s => eval (γ s) F) 0 := by
    refine (continuous_mvPoly_eval F).continuousAt.comp ?_
    rw [continuousAt_pi]
    intro m
    obtain ⟨⟨i, j, k⟩, rfl⟩ := triIdx.surjective m
    simp only [γ, tripleSegreVec_apply]
    have hu_c : ContinuousAt (fun s => uInf s i) 0 := by
      fin_cases i
      · exact Complex.continuous_ofReal.continuousAt.comp
          (Real.continuous_sqrt.continuousAt.div
            (Real.continuous_sqrt.continuousAt.comp (by fun_prop)) (by norm_num))
      · exact continuousAt_const
      · exact Complex.continuous_ofReal.continuousAt.comp
          ((continuousAt_id.mul Real.continuous_sqrt.continuousAt).div
            (Real.continuous_sqrt.continuousAt.comp (by fun_prop)) (by norm_num))
    have hv_c : ContinuousAt (fun s => vInf s j) 0 := by
      fin_cases j
      · exact Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
      · exact Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div (continuousAt_const.mul
            (Real.continuous_sqrt.continuousAt.comp (by fun_prop))) (by fun_prop) (by norm_num))
      · exact continuousAt_const
    have hw_c : ContinuousAt (fun s => wInf s k) 0 := by
      fin_cases k
      · exact Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
      · exact Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div (continuousAt_const.mul
            (Real.continuous_sqrt.continuousAt.comp (by fun_prop))) (by fun_prop) (by norm_num))
      · exact continuousAt_const
    exact (hu_c.mul hv_c).mul hw_c
  let sseq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 7)
  have hs_tend : Filter.Tendsto sseq Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 7)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    simpa [sseq, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
  have hγ_zero : ∀ n : ℕ, eval (γ (sseq n)) F = 0 := by
    intro n
    set s := sseq n
    set t : ℝ := (n : ℝ) + 7
    have ht7 : (7 : ℝ) ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs_pos : 0 < s := by simp [s, sseq]; linarith
    have hs_le : s ≤ 1 / 7 := by
      simp only [s, sseq, one_div]; exact inv_anti₀ (by norm_num) ht7
    have hst : s * t = 1 := by simp [s, sseq, t]; field_simp [show t ≠ 0 by linarith]
    have hp1_pos : 0 < p1R t := by
      simp only [p1R]; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hp2_pos : 0 < p2R t := by
      simp only [p2R, q2R]
      exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
    have hp3_pos : 0 < p3R t := by
      simp only [p3R, q3R]
      exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
    have hε2_sq : ε₂ ^ 2 = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
    have hε3_sq : ε₃ ^ 2 = 1 := by rcases hε₃ with rfl | rfl <;> norm_num
    let s₁ : ℂ := ((Real.sqrt (p1R t) : ℝ) : ℂ)
    let s₂ : ℂ := ((ε₂ * Real.sqrt (p2R t) : ℝ) : ℂ)
    let s₃ : ℂ := ((ε₃ * Real.sqrt (p3R t) : ℝ) : ℂ)
    have hs₁_sq : s₁ ^ 2 = p1Poly.eval (t : ℂ) := by
      simp only [s₁, p1Poly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      exact_mod_cast Real.sq_sqrt (le_of_lt hp1_pos)
    have hs₂_sq : s₂ ^ 2 = p2Poly.eval (t : ℂ) := by
      simp only [s₂, p2Poly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      have hr : (ε₂ * Real.sqrt (p2R t)) ^ 2 = p2R t := by
        rw [mul_pow, hε2_sq, one_mul, Real.sq_sqrt (le_of_lt hp2_pos)]
      exact_mod_cast hr
    have hs₃_sq : s₃ ^ 2 = p3Poly.eval (t : ℂ) := by
      simp only [s₃, p3Poly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      have hr : (ε₃ * Real.sqrt (p3R t)) ^ 2 = p3R t := by
        rw [mul_pow, hε3_sq, one_mul, Real.sq_sqrt (le_of_lt hp3_pos)]
      exact_mod_cast hr
    have hscale : γ s =
        (((Real.sqrt (p1R t))⁻¹ * ((t - 3) ^ 2)⁻¹ * ((t - 6) ^ 2)⁻¹ : ℝ) : ℂ) •
          cAffVec (t : ℂ) s₁ s₂ s₃ := by
      have hsq1 : Real.sqrt (1 - s ^ 2) = s * Real.sqrt s * Real.sqrt (p1R t) := by
        have hnn : 0 ≤ s * Real.sqrt s * Real.sqrt (p1R t) := by positivity
        rw [← Real.sqrt_sq hnn]
        congr 1
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hs_pos), Real.sq_sqrt (le_of_lt hp1_pos)]
        simp only [p1R]
        have : s ^ 3 * (t * (t - 1) * (t + 1)) = (s * t) ^ 3 - s ^ 2 * (s * t) := by ring
        rw [show s ^ 2 * s * (t * (t - 1) * (t + 1)) = s ^ 3 * (t * (t - 1) * (t + 1)) by ring,
          this, hst]; ring
      have hsq2 : Real.sqrt ((1 - 2 * s) * (2 - 5 * s) * (3 - 8 * s) * (1 - 3 * s)) =
          s ^ 2 * Real.sqrt (p2R t) := by
        have hnn : 0 ≤ s ^ 2 * Real.sqrt (p2R t) := by positivity
        rw [← Real.sqrt_sq hnn]; congr 1
        rw [mul_pow, Real.sq_sqrt (le_of_lt hp2_pos)]
        simp only [p2R, q2R]
        have : (s ^ 2) ^ 2 * ((t - 2) * (2 * t - 5) * (3 * t - 8) * (t - 3)) =
            (s * t - 2 * s) * (2 * (s * t) - 5 * s) * (3 * (s * t) - 8 * s) * (s * t - 3 * s) := by
          ring
        rw [this, hst]; ring
      have hsq3 : Real.sqrt ((1 - 5 * s) * (2 - 11 * s) * (3 - 17 * s) * (1 - 6 * s)) =
          s ^ 2 * Real.sqrt (p3R t) := by
        have hnn : 0 ≤ s ^ 2 * Real.sqrt (p3R t) := by positivity
        rw [← Real.sqrt_sq hnn]; congr 1
        rw [mul_pow, Real.sq_sqrt (le_of_lt hp3_pos)]
        simp only [p3R, q3R]
        have : (s ^ 2) ^ 2 * ((t - 5) * (2 * t - 11) * (3 * t - 17) * (t - 6)) =
            (s * t - 5 * s) * (2 * (s * t) - 11 * s) *
              (3 * (s * t) - 17 * s) * (s * t - 6 * s) := by
          ring
        rw [this, hst]; ring
      have hu_sc : uInf s = (((Real.sqrt (p1R t))⁻¹ : ℝ) : ℂ) • ![(t : ℂ), s₁, 1] := by
        have hr1 : Real.sqrt (p1R t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp1_pos)
        have hr2 : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs_pos)
        ext i; fin_cases i
        · change ((Real.sqrt s / Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) =
            (((Real.sqrt (p1R t))⁻¹ : ℝ) : ℂ) * (t : ℂ)
          exact_mod_cast (show Real.sqrt s / Real.sqrt (1 - s ^ 2) = (Real.sqrt (p1R t))⁻¹ * t by
            rw [hsq1]; field_simp [hr1, hr2, ne_of_gt hs_pos]; linear_combination -hst)
        · change (1 : ℂ) = (((Real.sqrt (p1R t))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (p1R t) : ℝ) : ℂ)
          exact_mod_cast (inv_mul_cancel₀ hr1).symm
        · change ((s * Real.sqrt s / Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) =
            (((Real.sqrt (p1R t))⁻¹ : ℝ) : ℂ) * 1
          exact_mod_cast (show s * Real.sqrt s / Real.sqrt (1 - s ^ 2) =
              (Real.sqrt (p1R t))⁻¹ * 1 by
            rw [hsq1]; field_simp [hr1, hr2, ne_of_gt hs_pos])
      have hv_sc : vInf s = ((((t - 3) ^ 2)⁻¹ : ℝ) : ℂ) •
          ![(2 * (t : ℂ) - 5) * ((t : ℂ) - 3), s₂, ((t : ℂ) - 3) ^ 2] := by
        have ht3r : t - 3 ≠ 0 := by linarith
        have hs3_eq : 1 - 3 * s = s * (t - 3) := by linear_combination -hst
        ext j; fin_cases j
        · change (((2 - 5 * s) / (1 - 3 * s) : ℝ) : ℂ) =
            ((((t - 3) ^ 2)⁻¹ : ℝ) : ℂ) * ((2 * (t : ℂ) - 5) * ((t : ℂ) - 3))
          exact_mod_cast (show (2 - 5 * s) / (1 - 3 * s) =
              ((t - 3) ^ 2)⁻¹ * ((2 * t - 5) * (t - 3)) by
            rw [hs3_eq]; field_simp [ht3r, ne_of_gt hs_pos]; linear_combination -2 * hst)
        · change ((ε₂ * Real.sqrt ((1 - 2 * s) * (2 - 5 * s) * (3 - 8 * s) * (1 - 3 * s)) /
              (1 - 3 * s) ^ 2 : ℝ) : ℂ) =
            ((((t - 3) ^ 2)⁻¹ : ℝ) : ℂ) * ((ε₂ * Real.sqrt (p2R t) : ℝ) : ℂ)
          exact_mod_cast (show ε₂ * Real.sqrt ((1 - 2 * s) * (2 - 5 * s) * (3 - 8 * s) *
              (1 - 3 * s)) / (1 - 3 * s) ^ 2 = ((t - 3) ^ 2)⁻¹ * (ε₂ * Real.sqrt (p2R t)) by
            rw [hsq2, hs3_eq]; field_simp [ht3r, ne_of_gt hs_pos])
        · change (1 : ℂ) = ((((t - 3) ^ 2)⁻¹ : ℝ) : ℂ) * (((t : ℂ) - 3) ^ 2)
          exact_mod_cast (inv_mul_cancel₀ (pow_ne_zero 2 ht3r)).symm
      have hw_sc : wInf s = ((((t - 6) ^ 2)⁻¹ : ℝ) : ℂ) •
          ![(2 * (t : ℂ) - 11) * ((t : ℂ) - 6), s₃, ((t : ℂ) - 6) ^ 2] := by
        have ht6r : t - 6 ≠ 0 := by linarith
        have hs6_eq : 1 - 6 * s = s * (t - 6) := by linear_combination -hst
        ext k; fin_cases k
        · change (((2 - 11 * s) / (1 - 6 * s) : ℝ) : ℂ) =
            ((((t - 6) ^ 2)⁻¹ : ℝ) : ℂ) * ((2 * (t : ℂ) - 11) * ((t : ℂ) - 6))
          exact_mod_cast (show (2 - 11 * s) / (1 - 6 * s) =
              ((t - 6) ^ 2)⁻¹ * ((2 * t - 11) * (t - 6)) by
            rw [hs6_eq]; field_simp [ht6r, ne_of_gt hs_pos]; linear_combination -2 * hst)
        · change ((ε₃ * Real.sqrt ((1 - 5 * s) * (2 - 11 * s) * (3 - 17 * s) * (1 - 6 * s)) /
              (1 - 6 * s) ^ 2 : ℝ) : ℂ) =
            ((((t - 6) ^ 2)⁻¹ : ℝ) : ℂ) * ((ε₃ * Real.sqrt (p3R t) : ℝ) : ℂ)
          exact_mod_cast (show ε₃ * Real.sqrt ((1 - 5 * s) * (2 - 11 * s) * (3 - 17 * s) *
              (1 - 6 * s)) / (1 - 6 * s) ^ 2 = ((t - 6) ^ 2)⁻¹ * (ε₃ * Real.sqrt (p3R t)) by
            rw [hsq3, hs6_eq]; field_simp [ht6r, ne_of_gt hs_pos])
        · change (1 : ℂ) = ((((t - 6) ^ 2)⁻¹ : ℝ) : ℂ) * (((t : ℂ) - 6) ^ 2)
          exact_mod_cast (inv_mul_cancel₀ (pow_ne_zero 2 ht6r)).symm
      simp only [γ, cAffVec, hu_sc, hv_sc, hw_sc, tripleSegreVec_smul]
      congr 1; push_cast; ring
    rw [hscale, homog_eval_smul hF, haff (t : ℂ) s₁ s₂ s₃ hs₁_sq hs₂_sq hs₃_sq
      (by exact_mod_cast (show t ≠ 3 by linarith))
      (by exact_mod_cast (show t ≠ 6 by linarith)), mul_zero]
  have hlim1 := hcont.tendsto.comp hs_tend
  have hlim2 : Filter.Tendsto (fun n => eval (γ (sseq n)) F) Filter.atTop (nhds 0) := by
    simp only [hγ_zero]; exact tendsto_const_nhds
  have h0 : eval (γ 0) F = 0 := tendsto_nhds_unique hlim1 hlim2
  rw [hγ0] at h0
  change HomogZeroAt F (tripleSegre (Projectivization.mk ℂ ![0, 1, 0] vecO_ne_zero)
    (Projectivization.mk ℂ ![2, y₂, 1] (vecAff_ne_zero 2 y₂))
    (Projectivization.mk ℂ ![2, y₃, 1] (vecAff_ne_zero 2 y₃)))
  rw [tripleSegre_mk, homogZeroAt_mk_iff hF]
  exact h0

lemma homogZeroAt_C_case_3 {F : MvPolynomial (Fin 27) ℂ} {d : ℕ} (hF : F.IsHomogeneous d)
    (haff : ∀ (t s₁ s₂ s₃ : ℂ), s₁ ^ 2 = p1Poly.eval t → s₂ ^ 2 = p2Poly.eval t →
      s₃ ^ 2 = p3Poly.eval t → t ≠ 3 → t ≠ 6 → eval (cAffVec t s₁ s₂ s₃) F = 0)
    (x₁ y₁ : ℂ) (hy₁ : y₁ ^ 2 = x₁ ^ 3 - x₁) (P₃ : ECarrier)
    (h12 : pi1 (ePointAff x₁ y₁ hy₁) = pi2 ePointO)
    (h13 : pi1 (ePointAff x₁ y₁ hy₁) = pi3 P₃) :
    HomogZeroAt F (tripleSegre (ePointAff x₁ y₁ hy₁).1 ePointO.1 P₃.1) := by
  have hx1 : x₁ = 3 := by
    rw [pi1, pi2, xProj_aff, xProj_O, mobius_mk det_pi2, mk_eq_mk_iff_exists_ne_zero] at h12
    rcases h12 with ⟨c, _, hcw⟩
    have hc : c = 1 := by simpa [mobiusVec] using congrFun hcw 1
    subst hc; simpa [mobiusVec] using (congrFun hcw 0).symm
  subst hx1
  have hP3_aff : ∃ y₃ : ℂ, ∃ hy₃ : y₃ ^ 2 = (5 / 3) ^ 3 - (5 / 3),
      P₃ = ePointAff (5 / 3) y₃ hy₃ := by
    rcases ePoint_cases P₃ with rfl | ⟨x₃, y₃, hy₃, rfl⟩
    · exfalso; rcases branch_disjoint_23 (h12.symm.trans h13) with h | h <;> exact h (Or.inl rfl)
    · rw [pi1, pi3, xProj_aff, xProj_aff, mobius_mk det_pi3, mk_eq_mk_iff_exists_ne_zero] at h13
      rcases h13 with ⟨c, hc, hcw⟩
      have h0 : c * (6 * x₃ - 11) = 3 := by
        have := congrFun hcw 0; simp [mobiusVec] at this; linear_combination this
      have h1 : c * (x₃ - 2) = 1 := by
        have := congrFun hcw 1; simp [mobiusVec] at this; linear_combination this
      have hx3 : c * (3 * x₃ - 5) = 0 := by linear_combination h0 - 3 * h1
      have hx3' : x₃ = 5 / 3 := by
        have := (mul_eq_zero.mp hx3).resolve_left hc; linear_combination (1 / 3 : ℂ) * this
      subst hx3'
      exact ⟨y₃, hy₃, rfl⟩
  rcases hP3_aff with ⟨y₃, hy₃, rfl⟩
  rcases exists_sign_sqrt y₁ (p1R 3) (by simp [p1R]; norm_num)
    (by simp [p1R]; norm_num at hy₁ ⊢; exact hy₁) with ⟨ε₁, hε₁, hy₁_eq⟩
  rcases exists_sign_sqrt (9 * y₃) (p3R 3) (by simp [p3R, q3R]; norm_num)
    (by simp [p3R, q3R]; norm_num at hy₃ ⊢; linear_combination 81 * hy₃) with ⟨ε₃, hε₃, hy₃_eq⟩
  have hy₃_eq' : y₃ = ((ε₃ * Real.sqrt (p3R 3) / 9 : ℝ) : ℂ) := by
    push_cast at hy₃_eq ⊢; linear_combination (1 / 9 : ℂ) * hy₃_eq
  let u3 : ℝ → (Fin 3 → ℂ) := fun t => ![(t : ℂ), ((ε₁ * Real.sqrt (p1R t) : ℝ) : ℂ), 1]
  let v3 : ℝ → (Fin 3 → ℂ) := fun t =>
    ![(((2 * t - 5) * Real.sqrt (t - 3) / Real.sqrt (q2R t) : ℝ) : ℂ), 1,
      (((t - 3) * Real.sqrt (t - 3) / Real.sqrt (q2R t) : ℝ) : ℂ)]
  let w3 : ℝ → (Fin 3 → ℂ) := fun t =>
    ![(((2 * t - 11) / (t - 6) : ℝ) : ℂ),
      ((ε₃ * Real.sqrt (p3R t) / (t - 6) ^ 2 : ℝ) : ℂ), 1]
  let γ : ℝ → (Fin 27 → ℂ) := fun t => tripleSegreVec (u3 t) (v3 t) (w3 t)
  have hγ3 : γ 3 = tripleSegreVec ![3, y₁, 1] ![0, 1, 0] ![5 / 3, y₃, 1] := by
    ext m; obtain ⟨⟨i, j, k⟩, rfl⟩ := triIdx.surjective m
    simp only [γ, tripleSegreVec_apply, u3, v3, w3, hy₁_eq, hy₃_eq']
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num
  have hcont : ContinuousAt (fun t => eval (γ t) F) 3 := by
    refine (continuous_mvPoly_eval F).continuousAt.comp ?_
    rw [continuousAt_pi]
    intro m; obtain ⟨⟨i, j, k⟩, rfl⟩ := triIdx.surjective m
    simp only [γ, tripleSegreVec_apply]
    have hu_c : ContinuousAt (fun t => u3 t i) 3 := by
      fin_cases i
      · exact Complex.continuous_ofReal.continuousAt
      · exact Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
            (by unfold p1R; fun_prop)))
      · exact continuousAt_const
    have hv_c : ContinuousAt (fun t => v3 t j) 3 := by
      fin_cases j
      · exact Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div ((by fun_prop : ContinuousAt (fun t : ℝ => 2 * t - 5) 3).mul
            (Real.continuous_sqrt.continuousAt.comp (by fun_prop)))
            (Real.continuous_sqrt.continuousAt.comp (by unfold q2R; fun_prop))
            (by simp [q2R]; norm_num))
      · exact continuousAt_const
      · exact Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div ((by fun_prop : ContinuousAt (fun t : ℝ => t - 3) 3).mul
            (Real.continuous_sqrt.continuousAt.comp (by fun_prop)))
            (Real.continuous_sqrt.continuousAt.comp (by unfold q2R; fun_prop))
            (by simp [q2R]; norm_num))
    have hw_c : ContinuousAt (fun t => w3 t k) 3 := by
      fin_cases k
      · exact Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
      · exact Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div (continuousAt_const.mul
            (Real.continuous_sqrt.continuousAt.comp (by unfold p3R q3R; fun_prop)))
            (by fun_prop) (by norm_num))
      · exact continuousAt_const
    exact (hu_c.mul hv_c).mul hw_c
  let tseq : ℕ → ℝ := fun n => 3 + 1 / ((n : ℝ) + 2)
  have ht_tend : Filter.Tendsto tseq Filter.atTop (nhds 3) := by
    simpa [tseq] using tendsto_const_nhds.add tendsto_inv_add_two
  have hγ_zero : ∀ n : ℕ, eval (γ (tseq n)) F = 0 := by
    intro n
    set t := tseq n
    have ht_gt : (3 : ℝ) < t := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith [show t = 3 + 1 / ((n : ℝ) + 2) from rfl]
    have ht_lt : t ≤ 7 / 2 := by
      have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        simp only [one_div]; exact inv_anti₀ (by norm_num) h1
      linarith [show t = 3 + 1 / ((n : ℝ) + 2) from rfl]
    have hp1_pos : 0 < p1R t := by
      simp only [p1R]; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hq2_pos : 0 < q2R t := by
      simp only [q2R]; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hp2_pos : 0 < p2R t := mul_pos hq2_pos (by linarith)
    have hp3_pos : 0 < p3R t := by
      simp only [p3R, q3R]
      have h1 : (t - 5) * (2 * t - 11) > 0 := by nlinarith
      have h2 : (3 * t - 17) * (t - 6) > 0 := by nlinarith
      have : (t - 5) * (2 * t - 11) * (3 * t - 17) * (t - 6) =
          ((t - 5) * (2 * t - 11)) * ((3 * t - 17) * (t - 6)) := by ring
      rw [this]; exact mul_pos h1 h2
    have hε1_sq : ε₁ ^ 2 = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
    have hε3_sq : ε₃ ^ 2 = 1 := by rcases hε₃ with rfl | rfl <;> norm_num
    let s₁ : ℂ := ((ε₁ * Real.sqrt (p1R t) : ℝ) : ℂ)
    let s₂ : ℂ := ((Real.sqrt (p2R t) : ℝ) : ℂ)
    let s₃ : ℂ := ((ε₃ * Real.sqrt (p3R t) : ℝ) : ℂ)
    have hs₁_sq : s₁ ^ 2 = p1Poly.eval (t : ℂ) := by
      simp only [s₁, p1Poly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      have hr : (ε₁ * Real.sqrt (p1R t)) ^ 2 = p1R t := by
        rw [mul_pow, hε1_sq, one_mul, Real.sq_sqrt (le_of_lt hp1_pos)]
      exact_mod_cast hr
    have hs₂_sq : s₂ ^ 2 = p2Poly.eval (t : ℂ) := by
      simp only [s₂, p2Poly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact_mod_cast Real.sq_sqrt (le_of_lt hp2_pos)
    have hs₃_sq : s₃ ^ 2 = p3Poly.eval (t : ℂ) := by
      simp only [s₃, p3Poly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      have hr : (ε₃ * Real.sqrt (p3R t)) ^ 2 = p3R t := by
        rw [mul_pow, hε3_sq, one_mul, Real.sq_sqrt (le_of_lt hp3_pos)]
      exact_mod_cast hr
    have hscale : γ t =
        ((((Real.sqrt (p2R t))⁻¹ * ((t - 6) ^ 2)⁻¹ : ℝ) : ℂ)) • cAffVec (t : ℂ) s₁ s₂ s₃ := by
      have hv_sc : v3 t = (((Real.sqrt (p2R t))⁻¹ : ℝ) : ℂ) •
          ![(2 * (t : ℂ) - 5) * ((t : ℂ) - 3), s₂, ((t : ℂ) - 3) ^ 2] := by
        have hsp : Real.sqrt (p2R t) = Real.sqrt (q2R t) * Real.sqrt (t - 3) :=
          Real.sqrt_mul (le_of_lt hq2_pos) (t - 3)
        have hq2ne : Real.sqrt (q2R t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq2_pos)
        have ht3ne : Real.sqrt (t - 3) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
        have hp2ne : Real.sqrt (p2R t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp2_pos)
        have hsq3 : Real.sqrt (t - 3) ^ 2 = t - 3 := Real.sq_sqrt (by linarith)
        ext j; fin_cases j
        · change (((2 * t - 5) * Real.sqrt (t - 3) / Real.sqrt (q2R t) : ℝ) : ℂ) =
            (((Real.sqrt (p2R t))⁻¹ : ℝ) : ℂ) * ((2 * (t : ℂ) - 5) * ((t : ℂ) - 3))
          exact_mod_cast (show (2 * t - 5) * Real.sqrt (t - 3) / Real.sqrt (q2R t) =
              (Real.sqrt (p2R t))⁻¹ * ((2 * t - 5) * (t - 3)) by
            rw [hsp, ← hsq3]; field_simp [hq2ne, ht3ne]; rw [Real.sq_sqrt (sq_nonneg _)])
        · change (1 : ℂ) = (((Real.sqrt (p2R t))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (p2R t) : ℝ) : ℂ)
          exact_mod_cast (inv_mul_cancel₀ hp2ne).symm
        · change (((t - 3) * Real.sqrt (t - 3) / Real.sqrt (q2R t) : ℝ) : ℂ) =
            (((Real.sqrt (p2R t))⁻¹ : ℝ) : ℂ) * (((t : ℂ) - 3) ^ 2)
          exact_mod_cast (show (t - 3) * Real.sqrt (t - 3) / Real.sqrt (q2R t) =
              (Real.sqrt (p2R t))⁻¹ * (t - 3) ^ 2 by
            rw [hsp, ← hsq3]; field_simp [hq2ne, ht3ne]; rw [Real.sq_sqrt (sq_nonneg _)])
      have hw_sc : w3 t = ((((t - 6) ^ 2)⁻¹ : ℝ) : ℂ) •
          ![(2 * (t : ℂ) - 11) * ((t : ℂ) - 6), s₃, ((t : ℂ) - 6) ^ 2] := by
        have ht6ne : t - 6 ≠ 0 := by linarith
        ext k; fin_cases k
        · change (((2 * t - 11) / (t - 6) : ℝ) : ℂ) =
            ((((t - 6) ^ 2)⁻¹ : ℝ) : ℂ) * ((2 * (t : ℂ) - 11) * ((t : ℂ) - 6))
          exact_mod_cast (show (2 * t - 11) / (t - 6) =
              ((t - 6) ^ 2)⁻¹ * ((2 * t - 11) * (t - 6)) by
            field_simp [ht6ne])
        · change ((ε₃ * Real.sqrt (p3R t) / (t - 6) ^ 2 : ℝ) : ℂ) =
            ((((t - 6) ^ 2)⁻¹ : ℝ) : ℂ) * ((ε₃ * Real.sqrt (p3R t) : ℝ) : ℂ)
          exact_mod_cast (show ε₃ * Real.sqrt (p3R t) / (t - 6) ^ 2 =
              ((t - 6) ^ 2)⁻¹ * (ε₃ * Real.sqrt (p3R t)) by field_simp [ht6ne])
        · change (1 : ℂ) = ((((t - 6) ^ 2)⁻¹ : ℝ) : ℂ) * (((t : ℂ) - 6) ^ 2)
          exact_mod_cast (inv_mul_cancel₀ (pow_ne_zero 2 ht6ne)).symm
      have hu_sc : u3 t = (1 : ℂ) • ![(t : ℂ), s₁, 1] := by rw [one_smul]
      simp only [γ, cAffVec, hu_sc, hv_sc, hw_sc, tripleSegreVec_smul]
      congr 1; push_cast; ring
    rw [hscale, homog_eval_smul hF, haff (t : ℂ) s₁ s₂ s₃ hs₁_sq hs₂_sq hs₃_sq
      (by exact_mod_cast (show t ≠ 3 by linarith))
      (by exact_mod_cast (show t ≠ 6 by linarith)), mul_zero]
  have h0 : eval (γ 3) F = 0 :=
    tendsto_nhds_unique (hcont.tendsto.comp ht_tend)
      (by
        have hfun : (fun t => eval (γ t) F) ∘ tseq = fun _ => (0 : ℂ) := funext hγ_zero
        rw [hfun]
        exact tendsto_const_nhds)
  rw [hγ3] at h0
  change HomogZeroAt F (tripleSegre (Projectivization.mk ℂ ![3, y₁, 1] (vecAff_ne_zero 3 y₁))
    (Projectivization.mk ℂ ![0, 1, 0] vecO_ne_zero)
    (Projectivization.mk ℂ ![5 / 3, y₃, 1] (vecAff_ne_zero (5 / 3) y₃)))
  rw [tripleSegre_mk, homogZeroAt_mk_iff hF]
  exact h0

lemma homogZeroAt_C_case_6 {F : MvPolynomial (Fin 27) ℂ} {d : ℕ} (hF : F.IsHomogeneous d)
    (haff : ∀ (t s₁ s₂ s₃ : ℂ), s₁ ^ 2 = p1Poly.eval t → s₂ ^ 2 = p2Poly.eval t →
      s₃ ^ 2 = p3Poly.eval t → t ≠ 3 → t ≠ 6 → eval (cAffVec t s₁ s₂ s₃) F = 0)
    (x₁ y₁ : ℂ) (hy₁ : y₁ ^ 2 = x₁ ^ 3 - x₁) (x₂ y₂ : ℂ) (hy₂ : y₂ ^ 2 = x₂ ^ 3 - x₂)
    (h12 : pi1 (ePointAff x₁ y₁ hy₁) = pi2 (ePointAff x₂ y₂ hy₂))
    (h13 : pi1 (ePointAff x₁ y₁ hy₁) = pi3 ePointO) :
    HomogZeroAt F (tripleSegre (ePointAff x₁ y₁ hy₁).1 (ePointAff x₂ y₂ hy₂).1 ePointO.1) := by
  have hx1 : x₁ = 6 := by
    rw [pi1, pi3, xProj_aff, xProj_O, mobius_mk det_pi3, mk_eq_mk_iff_exists_ne_zero] at h13
    rcases h13 with ⟨c, _, hcw⟩
    have hc : c = 1 := by simpa [mobiusVec] using congrFun hcw 1
    subst hc; simpa [mobiusVec] using (congrFun hcw 0).symm
  subst hx1
  have hx2 : x₂ = 7 / 3 := by
    rw [pi1, pi2, xProj_aff, xProj_aff, mobius_mk det_pi2, mk_eq_mk_iff_exists_ne_zero] at h12
    rcases h12 with ⟨c, hc, hcw⟩
    have h0 : c * (3 * x₂ - 5) = 6 := by
      have := congrFun hcw 0; simp [mobiusVec] at this; linear_combination this
    have h1 : c * (x₂ - 2) = 1 := by
      have := congrFun hcw 1; simp [mobiusVec] at this; linear_combination this
    have h3 : c * (3 * x₂ - 7) = 0 := by linear_combination -h0 + 6 * h1
    have := (mul_eq_zero.mp h3).resolve_left hc; linear_combination (1 / 3 : ℂ) * this
  subst hx2
  rcases exists_sign_sqrt y₁ (p1R 6) (by simp [p1R]; norm_num)
    (by simp [p1R]; norm_num at hy₁ ⊢; exact hy₁) with ⟨ε₁, hε₁, hy₁_eq⟩
  rcases exists_sign_sqrt (9 * y₂) (p2R 6) (by simp [p2R, q2R]; norm_num)
    (by simp [p2R, q2R]; norm_num at hy₂ ⊢; linear_combination 81 * hy₂) with ⟨ε₂, hε₂, hy₂_eq⟩
  have hy₂_eq' : y₂ = ((ε₂ * Real.sqrt (p2R 6) / 9 : ℝ) : ℂ) := by
    push_cast at hy₂_eq ⊢; linear_combination (1 / 9 : ℂ) * hy₂_eq
  let u6 : ℝ → (Fin 3 → ℂ) := fun t => ![(t : ℂ), ((ε₁ * Real.sqrt (p1R t) : ℝ) : ℂ), 1]
  let v6 : ℝ → (Fin 3 → ℂ) := fun t =>
    ![(((2 * t - 5) / (t - 3) : ℝ) : ℂ),
      ((ε₂ * Real.sqrt (p2R t) / (t - 3) ^ 2 : ℝ) : ℂ), 1]
  let w6 : ℝ → (Fin 3 → ℂ) := fun t =>
    ![(((2 * t - 11) * Real.sqrt (t - 6) / Real.sqrt (q3R t) : ℝ) : ℂ), 1,
      (((t - 6) * Real.sqrt (t - 6) / Real.sqrt (q3R t) : ℝ) : ℂ)]
  let γ : ℝ → (Fin 27 → ℂ) := fun t => tripleSegreVec (u6 t) (v6 t) (w6 t)
  have hγ6 : γ 6 = tripleSegreVec ![6, y₁, 1] ![7 / 3, y₂, 1] ![0, 1, 0] := by
    ext m; obtain ⟨⟨i, j, k⟩, rfl⟩ := triIdx.surjective m
    simp only [γ, tripleSegreVec_apply, u6, v6, w6, hy₁_eq, hy₂_eq']
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num
  have hcont : ContinuousAt (fun t => eval (γ t) F) 6 := by
    refine (continuous_mvPoly_eval F).continuousAt.comp ?_
    rw [continuousAt_pi]
    intro m; obtain ⟨⟨i, j, k⟩, rfl⟩ := triIdx.surjective m
    simp only [γ, tripleSegreVec_apply]
    have hu_c : ContinuousAt (fun t => u6 t i) 6 := by
      fin_cases i
      · exact Complex.continuous_ofReal.continuousAt
      · exact Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
            (by unfold p1R; fun_prop)))
      · exact continuousAt_const
    have hv_c : ContinuousAt (fun t => v6 t j) 6 := by
      fin_cases j
      · exact Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
      · exact Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div (continuousAt_const.mul
            (Real.continuous_sqrt.continuousAt.comp (by unfold p2R q2R; fun_prop)))
            (by fun_prop) (by norm_num))
      · exact continuousAt_const
    have hw_c : ContinuousAt (fun t => w6 t k) 6 := by
      fin_cases k
      · exact Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div ((by fun_prop : ContinuousAt (fun t : ℝ => 2 * t - 11) 6).mul
            (Real.continuous_sqrt.continuousAt.comp (by fun_prop)))
            (Real.continuous_sqrt.continuousAt.comp (by unfold q3R; fun_prop))
            (by simp [q3R]; norm_num))
      · exact continuousAt_const
      · exact Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div ((by fun_prop : ContinuousAt (fun t : ℝ => t - 6) 6).mul
            (Real.continuous_sqrt.continuousAt.comp (by fun_prop)))
            (Real.continuous_sqrt.continuousAt.comp (by unfold q3R; fun_prop))
            (by simp [q3R]; norm_num))
    exact (hu_c.mul hv_c).mul hw_c
  let tseq : ℕ → ℝ := fun n => 6 + 1 / ((n : ℝ) + 2)
  have ht_tend : Filter.Tendsto tseq Filter.atTop (nhds 6) := by
    simpa [tseq] using tendsto_const_nhds.add tendsto_inv_add_two
  have hγ_zero : ∀ n : ℕ, eval (γ (tseq n)) F = 0 := by
    intro n
    set t := tseq n
    have ht_gt : (6 : ℝ) < t := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith [show t = 6 + 1 / ((n : ℝ) + 2) from rfl]
    have hp1_pos : 0 < p1R t := by
      simp only [p1R]; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hp2_pos : 0 < p2R t := by
      simp only [p2R, q2R]
      exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
    have hq3_pos : 0 < q3R t := by
      simp only [q3R]; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hp3_pos : 0 < p3R t := mul_pos hq3_pos (by linarith)
    have hε1_sq : ε₁ ^ 2 = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
    have hε2_sq : ε₂ ^ 2 = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
    let s₁ : ℂ := ((ε₁ * Real.sqrt (p1R t) : ℝ) : ℂ)
    let s₂ : ℂ := ((ε₂ * Real.sqrt (p2R t) : ℝ) : ℂ)
    let s₃ : ℂ := ((Real.sqrt (p3R t) : ℝ) : ℂ)
    have hs₁_sq : s₁ ^ 2 = p1Poly.eval (t : ℂ) := by
      simp only [s₁, p1Poly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      have hr : (ε₁ * Real.sqrt (p1R t)) ^ 2 = p1R t := by
        rw [mul_pow, hε1_sq, one_mul, Real.sq_sqrt (le_of_lt hp1_pos)]
      exact_mod_cast hr
    have hs₂_sq : s₂ ^ 2 = p2Poly.eval (t : ℂ) := by
      simp only [s₂, p2Poly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      have hr : (ε₂ * Real.sqrt (p2R t)) ^ 2 = p2R t := by
        rw [mul_pow, hε2_sq, one_mul, Real.sq_sqrt (le_of_lt hp2_pos)]
      exact_mod_cast hr
    have hs₃_sq : s₃ ^ 2 = p3Poly.eval (t : ℂ) := by
      simp only [s₃, p3Poly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact_mod_cast Real.sq_sqrt (le_of_lt hp3_pos)
    have hscale : γ t =
        ((((t - 3) ^ 2)⁻¹ * (Real.sqrt (p3R t))⁻¹ : ℝ) : ℂ) • cAffVec (t : ℂ) s₁ s₂ s₃ := by
      have hv_sc : v6 t = ((((t - 3) ^ 2)⁻¹ : ℝ) : ℂ) •
          ![(2 * (t : ℂ) - 5) * ((t : ℂ) - 3), s₂, ((t : ℂ) - 3) ^ 2] := by
        have ht3ne : t - 3 ≠ 0 := by linarith
        ext j; fin_cases j
        · change (((2 * t - 5) / (t - 3) : ℝ) : ℂ) =
            ((((t - 3) ^ 2)⁻¹ : ℝ) : ℂ) * ((2 * (t : ℂ) - 5) * ((t : ℂ) - 3))
          exact_mod_cast (show (2 * t - 5) / (t - 3) = ((t - 3) ^ 2)⁻¹ * ((2 * t - 5) * (t - 3)) by
            field_simp [ht3ne])
        · change ((ε₂ * Real.sqrt (p2R t) / (t - 3) ^ 2 : ℝ) : ℂ) =
            ((((t - 3) ^ 2)⁻¹ : ℝ) : ℂ) * ((ε₂ * Real.sqrt (p2R t) : ℝ) : ℂ)
          exact_mod_cast (show ε₂ * Real.sqrt (p2R t) / (t - 3) ^ 2 =
              ((t - 3) ^ 2)⁻¹ * (ε₂ * Real.sqrt (p2R t)) by field_simp [ht3ne])
        · change (1 : ℂ) = ((((t - 3) ^ 2)⁻¹ : ℝ) : ℂ) * (((t : ℂ) - 3) ^ 2)
          exact_mod_cast (inv_mul_cancel₀ (pow_ne_zero 2 ht3ne)).symm
      have hw_sc : w6 t = (((Real.sqrt (p3R t))⁻¹ : ℝ) : ℂ) •
          ![(2 * (t : ℂ) - 11) * ((t : ℂ) - 6), s₃, ((t : ℂ) - 6) ^ 2] := by
        have hsp : Real.sqrt (p3R t) = Real.sqrt (q3R t) * Real.sqrt (t - 6) :=
          Real.sqrt_mul (le_of_lt hq3_pos) (t - 6)
        have hq3ne : Real.sqrt (q3R t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq3_pos)
        have ht6ne : Real.sqrt (t - 6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
        have hp3ne : Real.sqrt (p3R t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp3_pos)
        have hsq6 : Real.sqrt (t - 6) ^ 2 = t - 6 := Real.sq_sqrt (by linarith)
        ext k; fin_cases k
        · change (((2 * t - 11) * Real.sqrt (t - 6) / Real.sqrt (q3R t) : ℝ) : ℂ) =
            (((Real.sqrt (p3R t))⁻¹ : ℝ) : ℂ) * ((2 * (t : ℂ) - 11) * ((t : ℂ) - 6))
          exact_mod_cast (show (2 * t - 11) * Real.sqrt (t - 6) / Real.sqrt (q3R t) =
              (Real.sqrt (p3R t))⁻¹ * ((2 * t - 11) * (t - 6)) by
            rw [hsp, ← hsq6]; field_simp [hq3ne, ht6ne]; rw [Real.sq_sqrt (sq_nonneg _)])
        · change (1 : ℂ) = (((Real.sqrt (p3R t))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (p3R t) : ℝ) : ℂ)
          exact_mod_cast (inv_mul_cancel₀ hp3ne).symm
        · change (((t - 6) * Real.sqrt (t - 6) / Real.sqrt (q3R t) : ℝ) : ℂ) =
            (((Real.sqrt (p3R t))⁻¹ : ℝ) : ℂ) * (((t : ℂ) - 6) ^ 2)
          exact_mod_cast (show (t - 6) * Real.sqrt (t - 6) / Real.sqrt (q3R t) =
              (Real.sqrt (p3R t))⁻¹ * (t - 6) ^ 2 by
            rw [hsp, ← hsq6]; field_simp [hq3ne, ht6ne]; rw [Real.sq_sqrt (sq_nonneg _)])
      have hu_sc : u6 t = (1 : ℂ) • ![(t : ℂ), s₁, 1] := by rw [one_smul]
      simp only [γ, cAffVec, hu_sc, hv_sc, hw_sc, tripleSegreVec_smul]
      congr 1; push_cast; ring
    rw [hscale, homog_eval_smul hF, haff (t : ℂ) s₁ s₂ s₃ hs₁_sq hs₂_sq hs₃_sq
      (by exact_mod_cast (show t ≠ 3 by linarith))
      (by exact_mod_cast (show t ≠ 6 by linarith)), mul_zero]
  have h0 : eval (γ 6) F = 0 :=
    tendsto_nhds_unique (hcont.tendsto.comp ht_tend)
      (by
        have hfun : (fun t => eval (γ t) F) ∘ tseq = fun _ => (0 : ℂ) := funext hγ_zero
        rw [hfun]
        exact tendsto_const_nhds)
  rw [hγ6] at h0
  change HomogZeroAt F (tripleSegre (Projectivization.mk ℂ ![6, y₁, 1] (vecAff_ne_zero 6 y₁))
    (Projectivization.mk ℂ ![7 / 3, y₂, 1] (vecAff_ne_zero (7 / 3) y₂))
    (Projectivization.mk ℂ ![0, 1, 0] vecO_ne_zero))
  rw [tripleSegre_mk, homogZeroAt_mk_iff hF]
  exact h0

lemma homogZeroAt_C_case_aff {F : MvPolynomial (Fin 27) ℂ} {d : ℕ} (hF : F.IsHomogeneous d)
    (haff : ∀ (t s₁ s₂ s₃ : ℂ), s₁ ^ 2 = p1Poly.eval t → s₂ ^ 2 = p2Poly.eval t →
      s₃ ^ 2 = p3Poly.eval t → t ≠ 3 → t ≠ 6 → eval (cAffVec t s₁ s₂ s₃) F = 0)
    (x₁ y₁ : ℂ) (hy₁ : y₁ ^ 2 = x₁ ^ 3 - x₁) (x₂ y₂ : ℂ) (hy₂ : y₂ ^ 2 = x₂ ^ 3 - x₂)
    (x₃ y₃ : ℂ) (hy₃ : y₃ ^ 2 = x₃ ^ 3 - x₃)
    (h12 : pi1 (ePointAff x₁ y₁ hy₁) = pi2 (ePointAff x₂ y₂ hy₂))
    (h13 : pi1 (ePointAff x₁ y₁ hy₁) = pi3 (ePointAff x₃ y₃ hy₃)) :
    HomogZeroAt F (tripleSegre (ePointAff x₁ y₁ hy₁).1
      (ePointAff x₂ y₂ hy₂).1 (ePointAff x₃ y₃ hy₃).1) := by
  have ht3 : x₁ ≠ 3 := by
    intro h3; subst h3
    rw [pi1, pi2, xProj_aff, xProj_aff, mobius_mk det_pi2, mk_eq_mk_iff_exists_ne_zero] at h12
    rcases h12 with ⟨c, hc, hcw⟩
    have h0 : c * (3 * x₂ - 5) = 3 := by
      have := congrFun hcw 0; simp [mobiusVec] at this; linear_combination this
    have h1 : c * (x₂ - 2) = 1 := by
      have := congrFun hcw 1; simp [mobiusVec] at this; linear_combination this
    have : c = 0 := by linear_combination h0 - 3 * h1
    exact hc this
  have ht6 : x₁ ≠ 6 := by
    intro h6; subst h6
    rw [pi1, pi3, xProj_aff, xProj_aff, mobius_mk det_pi3, mk_eq_mk_iff_exists_ne_zero] at h13
    rcases h13 with ⟨c, hc, hcw⟩
    have h0 : c * (6 * x₃ - 11) = 6 := by
      have := congrFun hcw 0; simp [mobiusVec] at this; linear_combination this
    have h1 : c * (x₃ - 2) = 1 := by
      have := congrFun hcw 1; simp [mobiusVec] at this; linear_combination this
    have : c = 0 := by linear_combination h0 - 6 * h1
    exact hc this
  have hx2 : x₂ = (2 * x₁ - 5) / (x₁ - 3) := by
    rw [pi1, pi2, xProj_aff, xProj_aff, mobius_mk det_pi2, mk_eq_mk_iff_exists_ne_zero] at h12
    rcases h12 with ⟨c, hc, hcw⟩
    have h0 : c * (3 * x₂ - 5) = x₁ := by
      have := congrFun hcw 0; simp [mobiusVec] at this; linear_combination this
    have h1 : c * (x₂ - 2) = 1 := by
      have := congrFun hcw 1; simp [mobiusVec] at this; linear_combination this
    have hrel : c * (x₂ * (x₁ - 3) - (2 * x₁ - 5)) = 0 := by
      linear_combination -h0 + x₁ * h1
    have hrel' := (mul_eq_zero.mp hrel).resolve_left hc
    have hdt3 : x₁ - 3 ≠ 0 := sub_ne_zero.mpr ht3
    rw [eq_div_iff hdt3]; linear_combination hrel'
  have hx3 : x₃ = (2 * x₁ - 11) / (x₁ - 6) := by
    rw [pi1, pi3, xProj_aff, xProj_aff, mobius_mk det_pi3, mk_eq_mk_iff_exists_ne_zero] at h13
    rcases h13 with ⟨c, hc, hcw⟩
    have h0 : c * (6 * x₃ - 11) = x₁ := by
      have := congrFun hcw 0; simp [mobiusVec] at this; linear_combination this
    have h1 : c * (x₃ - 2) = 1 := by
      have := congrFun hcw 1; simp [mobiusVec] at this; linear_combination this
    have hrel : c * (x₃ * (x₁ - 6) - (2 * x₁ - 11)) = 0 := by
      linear_combination -h0 + x₁ * h1
    have hrel' := (mul_eq_zero.mp hrel).resolve_left hc
    have hdt6 : x₁ - 6 ≠ 0 := sub_ne_zero.mpr ht6
    rw [eq_div_iff hdt6]; linear_combination hrel'
  have hdt3 : x₁ - 3 ≠ 0 := sub_ne_zero.mpr ht3
  have hdt6 : x₁ - 6 ≠ 0 := sub_ne_zero.mpr ht6
  let s₂ := (x₁ - 3) ^ 2 * y₂
  let s₃ := (x₁ - 6) ^ 2 * y₃
  have hs₁ : y₁ ^ 2 = p1Poly.eval x₁ := by simp [p1Poly]; linear_combination hy₁
  have hs₂ : s₂ ^ 2 = p2Poly.eval x₁ := by
    simp only [s₂, p2Poly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [hx2] at hy₂
    have hmul : ((x₁ - 3) ^ 2 * y₂) ^ 2 = (x₁ - 3) ^ 4 * y₂ ^ 2 := by ring
    rw [hmul, hy₂]; field_simp [hdt3]; ring
  have hs₃ : s₃ ^ 2 = p3Poly.eval x₁ := by
    simp only [s₃, p3Poly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [hx3] at hy₃
    have hmul : ((x₁ - 6) ^ 2 * y₃) ^ 2 = (x₁ - 6) ^ 4 * y₃ ^ 2 := by ring
    rw [hmul, hy₃]; field_simp [hdt6]; ring
  have hzero := haff x₁ y₁ s₂ s₃ hs₁ hs₂ hs₃ ht3 ht6
  have hscale : cAffVec x₁ y₁ s₂ s₃ =
      ((x₁ - 3) ^ 2 * (x₁ - 6) ^ 2) • tripleSegreVec ![x₁, y₁, 1] ![x₂, y₂, 1] ![x₃, y₃, 1] := by
    ext m; obtain ⟨⟨i, j, k⟩, rfl⟩ := triIdx.surjective m
    simp only [cAffVec, Pi.smul_apply, smul_eq_mul, tripleSegreVec_apply, hx2, hx3, s₂, s₃]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> (field_simp [hdt3, hdt6]; try ring)
  rw [hscale, homog_eval_smul hF, mul_eq_zero] at hzero
  have hsc_ne : ((x₁ - 3) ^ 2 * (x₁ - 6) ^ 2) ^ d ≠ 0 :=
    pow_ne_zero d (mul_ne_zero (pow_ne_zero 2 hdt3) (pow_ne_zero 2 hdt6))
  change HomogZeroAt F (tripleSegre (Projectivization.mk ℂ ![x₁, y₁, 1] (vecAff_ne_zero x₁ y₁))
    (Projectivization.mk ℂ ![x₂, y₂, 1] (vecAff_ne_zero x₂ y₂))
    (Projectivization.mk ℂ ![x₃, y₃, 1] (vecAff_ne_zero x₃ y₃)))
  rw [tripleSegre_mk, homogZeroAt_mk_iff hF]
  exact hzero.resolve_left hsc_ne

/-- Closure lemma for `C`: any homogeneous `F` vanishing on all affine points `cAffVec` (with
`t ∉ {3, 6}`) vanishes on ALL of `CCarrier` (including the 12 points with `t ∈ {3, 6, ∞}`)! -/
lemma homogZeroAt_C_of_aff {F : MvPolynomial (Fin 27) ℂ} {d : ℕ} (hF : F.IsHomogeneous d)
    (haff : ∀ (t s₁ s₂ s₃ : ℂ), s₁ ^ 2 = p1Poly.eval t → s₂ ^ 2 = p2Poly.eval t →
      s₃ ^ 2 = p3Poly.eval t → t ≠ 3 → t ≠ 6 → eval (cAffVec t s₁ s₂ s₃) F = 0) :
    ∀ s ∈ CCarrier, HomogZeroAt F s := by
  rintro s ⟨P₁, P₂, P₃, rfl, h12, h13⟩
  rcases ePoint_cases P₁ with rfl | ⟨x₁, y₁, hy₁, rfl⟩
  · exact homogZeroAt_C_case_inf hF haff P₂ P₃ h12 h13
  · rcases ePoint_cases P₂ with rfl | ⟨x₂, y₂, hy₂, rfl⟩
    · exact homogZeroAt_C_case_3 hF haff x₁ y₁ hy₁ P₃ h12 h13
    · rcases ePoint_cases P₃ with rfl | ⟨x₃, y₃, hy₃, rfl⟩
      · exact homogZeroAt_C_case_6 hF haff x₁ y₁ hy₁ x₂ y₂ hy₂ h12 h13
      · exact homogZeroAt_C_case_aff hF haff x₁ y₁ hy₁ x₂ y₂ hy₂ x₃ y₃ hy₃ h12 h13

lemma isZariskiIrreducible_C : IsZariskiIrreducible CCarrier := by
  let _ : IsDomain R3 := isDomain_R3
  have hnonempty : CCarrier.Nonempty := by
    rcases pi2_surjective (pi1 ePointO) with ⟨Q, hQ⟩
    rcases pi3_surjective (pi1 ePointO) with ⟨R, hR⟩
    exact ⟨tripleSegre ePointO.1 Q.1 R.1, ePointO, Q, R, rfl, hQ.symm, hR.symm⟩
  refine ⟨hnonempty, ?_⟩
  rintro Z₁ Z₂ ⟨I₁, hI₁, rfl⟩ ⟨I₂, hI₂, rfl⟩ hsub
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  have hpick : ∀ (I : Set (MvPolynomial (Fin 27) ℂ)),
      (∀ F ∈ I, ∃ d, F.IsHomogeneous d) →
      ¬ CCarrier ⊆ {p | ∀ F ∈ I, HomogZeroAt F p} →
      ∃ F ∈ I, ∃ d, F.IsHomogeneous d ∧ MvPolynomial.eval₂ cToR3 cAffVecR3 F ≠ 0 := by
    intro I hI hnsub
    rw [Set.not_subset] at hnsub
    rcases hnsub with ⟨p, hpC, hpI⟩
    simp only [Set.mem_ofPred_eq, not_forall] at hpI
    rcases hpI with ⟨F, hFI, hFp⟩
    rcases hI F hFI with ⟨d, hd⟩
    refine ⟨F, hFI, d, hd, ?_⟩
    intro hR3z
    apply hFp
    refine homogZeroAt_C_of_aff hd (fun t s₁ s₂ s₃ hs₁ hs₂ hs₃ _ _ => ?_) p hpC
    rw [← evalR3_eval₂ F t s₁ s₂ s₃ hs₁ hs₂ hs₃, hR3z, map_zero]
  rcases hpick I₁ hI₁ h1 with ⟨F₁, hF₁, d₁, hd₁, hne₁⟩
  rcases hpick I₂ hI₂ h2 with ⟨F₂, hF₂, d₂, hd₂, hne₂⟩
  have hprod0 : MvPolynomial.eval₂ cToR3 cAffVecR3 (F₁ * F₂) = 0 := by
    refine R3_eq_zero_of_evalR3_zero _ (fun t s₁ s₂ s₃ hs₁ hs₂ hs₃ ht3 ht6 => ?_)
    rw [evalR3_eval₂ (F₁ * F₂) t s₁ s₂ s₃ hs₁ hs₂ hs₃, map_mul]
    rcases cAffVec_mem_C hs₁ hs₂ hs₃ ht3 ht6 with ⟨hne, hmemC⟩
    rcases hsub hmemC with hm₁ | hm₂
    · have hz := hm₁ F₁ hF₁
      rw [homogZeroAt_mk_iff hd₁] at hz
      simp [hz]
    · have hz := hm₂ F₂ hF₂
      rw [homogZeroAt_mk_iff hd₂] at hz
      simp [hz]
  rw [MvPolynomial.eval₂_mul, mul_eq_zero] at hprod0
  exact hprod0.elim hne₁ hne₂

/-- The smooth projective irreducible curve `C = E ×_{ℙ¹} E ×_{ℙ¹} E ⊆ A`. -/
noncomputable def C_curve : CurveIn A_var where
  carrier := CCarrier
  subset := CCarrier_subset_ACarrier
  closed := isZariskiClosed_C
  irreducible := isZariskiIrreducible_C
  smooth := isSmoothOfDim_C

/-! #### `C` Generates `A` as an Algebraic Group (Both `⟨C⟩ = A` and `⟨C - p₀⟩ = A`) -/

lemma lift_to_C_from_1 (P : ECarrier) : ∃ Q R : ECarrier, (aPoint P Q R).1 ∈ CCarrier := by
  rcases pi2_surjective (pi1 P) with ⟨Q, hQ⟩
  rcases pi3_surjective (pi1 P) with ⟨R, hR⟩
  exact ⟨Q, R, (aPoint_mem_C_iff P Q R).mpr ⟨hQ.symm, hR.symm⟩⟩

lemma lift_to_C_from_2 (Q : ECarrier) : ∃ P R : ECarrier, (aPoint P Q R).1 ∈ CCarrier := by
  rcases pi1_surjective (pi2 Q) with ⟨P, hP⟩
  rcases pi3_surjective (pi2 Q) with ⟨R, hR⟩
  exact ⟨P, R, (aPoint_mem_C_iff P Q R).mpr ⟨hP, hP.trans hR.symm⟩⟩

lemma lift_to_C_from_3 (R : ECarrier) : ∃ P Q : ECarrier, (aPoint P Q R).1 ∈ CCarrier := by
  rcases pi1_surjective (pi3 R) with ⟨P, hP⟩
  rcases pi2_surjective (pi3 R) with ⟨Q, hQ⟩
  exact ⟨P, Q, (aPoint_mem_C_iff P Q R).mpr ⟨hP.trans hQ.symm, hP⟩⟩

lemma generates_A_C : GeneratesAbelianVariety A_var C_curve := by
  have htrans : ∀ p₀ : ACarrier, p₀.1 ∈ CCarrier →
      AddSubgroup.closure
        {q : ACarrier | ∃ p : ACarrier, p.1 ∈ CCarrier ∧ q = p - p₀} = ⊤ := by
    intro p₀ _
    set H := AddSubgroup.closure
      {q : ACarrier | ∃ p : ACarrier, p.1 ∈ CCarrier ∧ q = p - p₀}
    have hdiff : ∀ p₁ p₂ : ACarrier, p₁.1 ∈ CCarrier → p₂.1 ∈ CCarrier → p₁ - p₂ ∈ H := by
      intro p₁ p₂ h₁ h₂
      have hm1 : p₁ - p₀ ∈ H := AddSubgroup.subset_closure ⟨p₁, h₁, rfl⟩
      have hm2 : p₂ - p₀ ∈ H := AddSubgroup.subset_closure ⟨p₂, h₂, rfl⟩
      have heq : p₁ - p₂ = (p₁ - p₀) - (p₂ - p₀) := by abel
      rw [heq]; exact H.sub_mem hm1 hm2
    rw [eq_top_iff]
    intro s _
    rcases s.2 with ⟨X, Y, Z, hs⟩
    have hsA : s = aPoint X Y Z := Subtype.ext hs
    rw [hsA]
    rcases two_smul_surjective X with ⟨P, h2P⟩
    rcases two_smul_surjective Y with ⟨Q, h2Q⟩
    rcases two_smul_surjective Z with ⟨R, h2R⟩
    dsimp only at h2P h2Q h2R
    rcases lift_to_C_from_1 P with ⟨Q₁, R₁, hC₁⟩
    rcases lift_to_C_from_2 Q with ⟨P₂, R₂, hC₂⟩
    rcases lift_to_C_from_3 R with ⟨P₃, Q₃, hC₃⟩
    have hC₁' : (aPoint (-P) Q₁ R₁).1 ∈ CCarrier := by
      rcases (aPoint_mem_C_iff P Q₁ R₁).mp hC₁ with ⟨h12, h13⟩
      exact (aPoint_mem_C_iff (-P) Q₁ R₁).mpr
        ⟨by rw [pi1_neg]; exact h12, by rw [pi1_neg]; exact h13⟩
    have hC₂' : (aPoint P₂ (-Q) R₂).1 ∈ CCarrier := by
      rcases (aPoint_mem_C_iff P₂ Q R₂).mp hC₂ with ⟨h12, h13⟩
      exact (aPoint_mem_C_iff P₂ (-Q) R₂).mpr ⟨by rw [pi2_neg]; exact h12, h13⟩
    have hC₃' : (aPoint P₃ Q₃ (-R)).1 ∈ CCarrier := by
      rcases (aPoint_mem_C_iff P₃ Q₃ R).mp hC₃ with ⟨h12, h13⟩
      exact (aPoint_mem_C_iff P₃ Q₃ (-R)).mpr ⟨h12, by rw [pi3_neg]; exact h13⟩
    have hX : aPoint X 0 0 ∈ H := by
      have hd := hdiff (aPoint P Q₁ R₁) (aPoint (-P) Q₁ R₁) hC₁ hC₁'
      rw [aPoint_sub, sub_neg_eq_add, ← two_nsmul, h2P, sub_self, sub_self] at hd
      exact hd
    have hY : aPoint 0 Y 0 ∈ H := by
      have hd := hdiff (aPoint P₂ Q R₂) (aPoint P₂ (-Q) R₂) hC₂ hC₂'
      rw [aPoint_sub, sub_neg_eq_add, ← two_nsmul, h2Q, sub_self, sub_self] at hd
      exact hd
    have hZ : aPoint 0 0 Z ∈ H := by
      have hd := hdiff (aPoint P₃ Q₃ R) (aPoint P₃ Q₃ (-R)) hC₃ hC₃'
      rw [aPoint_sub, sub_neg_eq_add, ← two_nsmul, h2R, sub_self, sub_self] at hd
      exact hd
    have hsum : aPoint X Y Z = aPoint X 0 0 + aPoint 0 Y 0 + aPoint 0 0 Z := by
      rw [aPoint_add, aPoint_add, add_zero, add_zero, zero_add, add_zero, zero_add, zero_add]
    rw [hsum]
    exact H.add_mem (H.add_mem hX hY) hZ
  refine ⟨?_, htrans⟩
  rcases lift_to_C_from_1 ePointO with ⟨Q₀, R₀, hC₀⟩
  have hle : AddSubgroup.closure
      {q : ACarrier | ∃ p : ACarrier, p.1 ∈ CCarrier ∧ q = p - aPoint ePointO Q₀ R₀} ≤
      AddSubgroup.closure {p : ACarrier | p.1 ∈ CCarrier} := by
    rw [AddSubgroup.closure_le]
    rintro q ⟨p, hpC, rfl⟩
    exact (AddSubgroup.closure _).sub_mem
      (AddSubgroup.subset_closure hpC) (AddSubgroup.subset_closure hC₀)
  rw [htrans (aPoint ePointO Q₀ R₀) hC₀, top_le_iff] at hle
  exact hle

/-! ### Section 5: Unbounded-Intersection Regular Morphisms `f_k : C → A` and Final Disproof -/

/-- The 3 coordinate projections `A → E` and their regularity via linear degree-1 slice forms! -/
noncomputable def aProj1 (s : ACarrier) : ECarrier := (aEquiv s).1
noncomputable def aProj2 (s : ACarrier) : ECarrier := (aEquiv s).2.1
noncomputable def aProj3 (s : ACarrier) : ECarrier := (aEquiv s).2.2

lemma aProj1_aPoint (P Q R : ECarrier) : aProj1 (aPoint P Q R) = P := by
  simp [aProj1, aEquiv_aPoint]
lemma aProj2_aPoint (P Q R : ECarrier) : aProj2 (aPoint P Q R) = Q := by
  simp [aProj2, aEquiv_aPoint]
lemma aProj3_aPoint (P Q R : ECarrier) : aProj3 (aPoint P Q R) = R := by
  simp [aProj3, aEquiv_aPoint]

lemma aProj1_regular : IsRegularMorphism aProj1 := by
  intro s
  rcases s.2 with ⟨P₀, Q₀, R₀, hs⟩
  have hsA : s = aPoint P₀ Q₀ R₀ := Subtype.ext hs
  subst hsA
  rcases Function.ne_iff.mp Q₀.1.rep_nonzero with ⟨b, hb⟩
  rcases Function.ne_iff.mp R₀.1.rep_nonzero with ⟨c, hc⟩
  let H : Fin 3 → MvPolynomial (Fin 27) ℂ := fun i => X (triIdx (i, b, c))
  have hH : ∀ i, (H i).IsHomogeneous 1 := fun i => isHomogeneous_X ℂ _
  let U : Set (ProjSpace 26) := {r | ∃ i : Fin 3, ¬ HomogZeroAt (H i) r}
  refine ⟨U, 1, H, isZariskiClosed_compl_nonvanishing_fin H (fun i => ⟨1, hH i⟩), ?_, hH, ?_⟩
  · rcases Function.ne_iff.mp P₀.1.rep_nonzero with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change ¬ HomogZeroAt (H a) (tripleSegre P₀.1 Q₀.1 R₀.1)
    unfold tripleSegre
    rw [homogZeroAt_mk_iff (hH a)]
    simp only [H, eval_X, tripleSegreVec_apply]
    exact mul_ne_zero (mul_ne_zero ha hb) hc
  · intro q hqU
    rcases q.2 with ⟨P, Q, R, hq⟩
    have hqA : q = aPoint P Q R := Subtype.ext hq
    subst hqA
    rcases hqU with ⟨i₀, hi₀⟩
    have hqne : (fun i => eval (aPoint P Q R).1.rep (H i)) ≠ 0 := fun hz => hi₀ (congrFun hz i₀)
    refine ⟨hqne, ?_⟩
    rw [aProj1_aPoint]
    rcases rep_eq_smul_of_mk
        (tripleSegreVec_ne_zero P.1.rep_nonzero Q.1.rep_nonzero R.1.rep_nonzero)
      with ⟨c₀, hc₀, hrep₀⟩
    have hrepA : (aPoint P Q R).1.rep = c₀ • tripleSegreVec P.1.rep Q.1.rep R.1.rep := hrep₀
    have hval : (fun i => eval (aPoint P Q R).1.rep (H i)) =
        (c₀ * Q.1.rep b * R.1.rep c) • P.1.rep := by
      ext i
      simp only [H, hrepA, eval_X, Pi.smul_apply, smul_eq_mul, tripleSegreVec_apply]
      ring
    have hsc : c₀ * Q.1.rep b * R.1.rep c ≠ 0 := by
      intro h0; apply hqne; rw [hval, h0, zero_smul]
    rw [← Projectivization.mk_rep P.1, mk_eq_mk_iff_exists_ne_zero]
    refine ⟨(c₀ * Q.1.rep b * R.1.rep c)⁻¹, inv_ne_zero hsc, ?_⟩
    rw [hval, smul_smul, inv_mul_cancel₀ hsc, one_smul]

lemma aProj2_regular : IsRegularMorphism aProj2 := by
  intro s
  rcases s.2 with ⟨P₀, Q₀, R₀, hs⟩
  have hsA : s = aPoint P₀ Q₀ R₀ := Subtype.ext hs
  subst hsA
  rcases Function.ne_iff.mp P₀.1.rep_nonzero with ⟨a, ha⟩
  rcases Function.ne_iff.mp R₀.1.rep_nonzero with ⟨c, hc⟩
  let H : Fin 3 → MvPolynomial (Fin 27) ℂ := fun j => X (triIdx (a, j, c))
  have hH : ∀ j, (H j).IsHomogeneous 1 := fun j => isHomogeneous_X ℂ _
  let U : Set (ProjSpace 26) := {r | ∃ j : Fin 3, ¬ HomogZeroAt (H j) r}
  refine ⟨U, 1, H, isZariskiClosed_compl_nonvanishing_fin H (fun j => ⟨1, hH j⟩), ?_, hH, ?_⟩
  · rcases Function.ne_iff.mp Q₀.1.rep_nonzero with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    change ¬ HomogZeroAt (H b) (tripleSegre P₀.1 Q₀.1 R₀.1)
    unfold tripleSegre
    rw [homogZeroAt_mk_iff (hH b)]
    simp only [H, eval_X, tripleSegreVec_apply]
    exact mul_ne_zero (mul_ne_zero ha hb) hc
  · intro q hqU
    rcases q.2 with ⟨P, Q, R, hq⟩
    have hqA : q = aPoint P Q R := Subtype.ext hq
    subst hqA
    rcases hqU with ⟨j₀, hj₀⟩
    have hqne : (fun j => eval (aPoint P Q R).1.rep (H j)) ≠ 0 := fun hz => hj₀ (congrFun hz j₀)
    refine ⟨hqne, ?_⟩
    rw [aProj2_aPoint]
    rcases rep_eq_smul_of_mk
        (tripleSegreVec_ne_zero P.1.rep_nonzero Q.1.rep_nonzero R.1.rep_nonzero)
      with ⟨c₀, hc₀, hrep₀⟩
    have hrepA : (aPoint P Q R).1.rep = c₀ • tripleSegreVec P.1.rep Q.1.rep R.1.rep := hrep₀
    have hval : (fun j => eval (aPoint P Q R).1.rep (H j)) =
        (c₀ * P.1.rep a * R.1.rep c) • Q.1.rep := by
      ext j
      simp only [H, hrepA, eval_X, Pi.smul_apply, smul_eq_mul, tripleSegreVec_apply]
      ring
    have hsc : c₀ * P.1.rep a * R.1.rep c ≠ 0 := by
      intro h0; apply hqne; rw [hval, h0, zero_smul]
    rw [← Projectivization.mk_rep Q.1, mk_eq_mk_iff_exists_ne_zero]
    refine ⟨(c₀ * P.1.rep a * R.1.rep c)⁻¹, inv_ne_zero hsc, ?_⟩
    rw [hval, smul_smul, inv_mul_cancel₀ hsc, one_smul]

lemma aProj3_regular : IsRegularMorphism aProj3 := by
  intro s
  rcases s.2 with ⟨P₀, Q₀, R₀, hs⟩
  have hsA : s = aPoint P₀ Q₀ R₀ := Subtype.ext hs
  subst hsA
  rcases Function.ne_iff.mp P₀.1.rep_nonzero with ⟨a, ha⟩
  rcases Function.ne_iff.mp Q₀.1.rep_nonzero with ⟨b, hb⟩
  let H : Fin 3 → MvPolynomial (Fin 27) ℂ := fun k => X (triIdx (a, b, k))
  have hH : ∀ k, (H k).IsHomogeneous 1 := fun k => isHomogeneous_X ℂ _
  let U : Set (ProjSpace 26) := {r | ∃ k : Fin 3, ¬ HomogZeroAt (H k) r}
  refine ⟨U, 1, H, isZariskiClosed_compl_nonvanishing_fin H (fun k => ⟨1, hH k⟩), ?_, hH, ?_⟩
  · rcases Function.ne_iff.mp R₀.1.rep_nonzero with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    change ¬ HomogZeroAt (H c) (tripleSegre P₀.1 Q₀.1 R₀.1)
    unfold tripleSegre
    rw [homogZeroAt_mk_iff (hH c)]
    simp only [H, eval_X, tripleSegreVec_apply]
    exact mul_ne_zero (mul_ne_zero ha hb) hc
  · intro q hqU
    rcases q.2 with ⟨P, Q, R, hq⟩
    have hqA : q = aPoint P Q R := Subtype.ext hq
    subst hqA
    rcases hqU with ⟨k₀, hk₀⟩
    have hqne : (fun k => eval (aPoint P Q R).1.rep (H k)) ≠ 0 := fun hz => hk₀ (congrFun hz k₀)
    refine ⟨hqne, ?_⟩
    rw [aProj3_aPoint]
    rcases rep_eq_smul_of_mk
        (tripleSegreVec_ne_zero P.1.rep_nonzero Q.1.rep_nonzero R.1.rep_nonzero)
      with ⟨c₀, hc₀, hrep₀⟩
    have hrepA : (aPoint P Q R).1.rep = c₀ • tripleSegreVec P.1.rep Q.1.rep R.1.rep := hrep₀
    have hval : (fun k => eval (aPoint P Q R).1.rep (H k)) =
        (c₀ * P.1.rep a * Q.1.rep b) • R.1.rep := by
      ext k
      simp only [H, hrepA, eval_X, Pi.smul_apply, smul_eq_mul, tripleSegreVec_apply]
      ring
    have hsc : c₀ * P.1.rep a * Q.1.rep b ≠ 0 := by
      intro h0; apply hqne; rw [hval, h0, zero_smul]
    rw [← Projectivization.mk_rep R.1, mk_eq_mk_iff_exists_ne_zero]
    refine ⟨(c₀ * P.1.rep a * Q.1.rep b)⁻¹, inv_ne_zero hsc, ?_⟩
    rw [hval, smul_smul, inv_mul_cancel₀ hsc, one_smul]

/-- Triple product of three regular morphisms `V → E` into `A = E × E × E` is regular! -/
lemma isRegularMorphism_triple {M : ℕ} {V : Set (ProjSpace M)}
    {f₁ f₂ f₃ : V → ECarrier} (hf₁ : IsRegularMorphism f₁) (hf₂ : IsRegularMorphism f₂)
    (hf₃ : IsRegularMorphism f₃) :
    IsRegularMorphism (fun p : V => aPoint (f₁ p) (f₂ p) (f₃ p)) := by
  intro p
  rcases hf₁ p with ⟨U₁, d₁, F₁, hU₁, hpU₁, hF₁hom, hf₁F⟩
  rcases hf₂ p with ⟨U₂, d₂, F₂, hU₂, hpU₂, hF₂hom, hf₂F⟩
  rcases hf₃ p with ⟨U₃, d₃, F₃, hU₃, hpU₃, hF₃hom, hf₃F⟩
  let H : Fin 27 → MvPolynomial (Fin (M + 1)) ℂ := fun m =>
    F₁ (triIdx.symm m).1 * F₂ (triIdx.symm m).2.1 * F₃ (triIdx.symm m).2.2
  refine ⟨U₁ ∩ (U₂ ∩ U₃), d₁ + d₂ + d₃, H,
    by rw [Set.compl_inter, Set.compl_inter]
       exact isZariskiClosed_union hU₁ (isZariskiClosed_union hU₂ hU₃),
    ⟨hpU₁, hpU₂, hpU₃⟩,
    fun m => ((hF₁hom _).mul (hF₂hom _)).mul (hF₃hom _), ?_⟩
  intro q ⟨hqU₁, hqU₂, hqU₃⟩
  rcases hf₁F q hqU₁ with ⟨hq₁ne, hfq₁⟩
  rcases hf₂F q hqU₂ with ⟨hq₂ne, hfq₂⟩
  rcases hf₃F q hqU₃ with ⟨hq₃ne, hfq₃⟩
  rcases rep_eq_smul_of_mk hq₁ne with ⟨c₁, hc₁, hrep₁⟩
  rcases rep_eq_smul_of_mk hq₂ne with ⟨c₂, hc₂, hrep₂⟩
  rcases rep_eq_smul_of_mk hq₃ne with ⟨c₃, hc₃, hrep₃⟩
  have hval : (fun m => eval q.1.rep (H m)) =
      (c₁ * c₂ * c₃)⁻¹ • tripleSegreVec (f₁ q).1.rep (f₂ q).1.rep (f₃ q).1.rep := by
    ext m
    simp only [H, tripleSegreVec, map_mul, Pi.smul_apply, smul_eq_mul, hfq₁, hfq₂, hfq₃,
      hrep₁, hrep₂, hrep₃]
    field_simp [hc₁, hc₂, hc₃]
  have hne : (fun m => eval q.1.rep (H m)) ≠ 0 := by
    rw [hval]
    exact smul_ne_zero (inv_ne_zero (mul_ne_zero (mul_ne_zero hc₁ hc₂) hc₃))
      (tripleSegreVec_ne_zero (f₁ q).1.rep_nonzero (f₂ q).1.rep_nonzero (f₃ q).1.rep_nonzero)
  refine ⟨hne, ?_⟩
  change tripleSegre (f₁ q).1 (f₂ q).1 (f₃ q).1 = _
  unfold tripleSegre
  rw [mk_eq_mk_iff_exists_ne_zero]
  refine ⟨c₁ * c₂ * c₃, mul_ne_zero (mul_ne_zero hc₁ hc₂) hc₃, ?_⟩
  rw [hval, smul_smul, mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero hc₁ hc₂) hc₃), one_smul]

/-- The curve `C` packaged as a `SmoothProjVariety` of dimension `1` (serving as `X = C`). -/
noncomputable def X_curve : SmoothProjVariety where
  ambDim := 26
  dim := 1
  carrier := CCarrier
  closed := isZariskiClosed_C
  irreducible := isZariskiIrreducible_C
  smooth := isSmoothOfDim_C

/-- The family of regular morphisms `f_k : C → A`, `(P₁, P₂, P₃) ↦ (P₁, P₂, (2^(k+2) + 1) • P₃)`. -/
noncomputable def fkMap (k : ℕ) (r : CCarrier) : ACarrier :=
  let s : ACarrier := ⟨r.1, CCarrier_subset_ACarrier r.2⟩
  aPoint (aProj1 s) (aProj2 s) ((2 ^ (k + 2) + 1) • aProj3 s)

lemma fkMap_regular (k : ℕ) : IsRegularMorphism (fkMap k) := by
  have hincl : IsRegularMorphism (fun r : CCarrier =>
      (⟨r.1, CCarrier_subset_ACarrier r.2⟩ : ACarrier)) :=
    isRegularMorphism_sub_incl CCarrier_subset_ACarrier
  have h1 : IsRegularMorphism (fun r : CCarrier =>
      aProj1 ⟨r.1, CCarrier_subset_ACarrier r.2⟩) := isRegularMorphism_comp hincl aProj1_regular
  have h2 : IsRegularMorphism (fun r : CCarrier =>
      aProj2 ⟨r.1, CCarrier_subset_ACarrier r.2⟩) := isRegularMorphism_comp hincl aProj2_regular
  have h3 : IsRegularMorphism (fun r : CCarrier =>
      (2 ^ (k + 2) + 1) • aProj3 ⟨r.1, CCarrier_subset_ACarrier r.2⟩) :=
    isRegularMorphism_comp (isRegularMorphism_comp hincl aProj3_regular)
      (eNsmul_regular (2 ^ (k + 2) + 1))
  exact isRegularMorphism_triple h1 h2 h3

lemma fkMap_apply (k : ℕ) (P Q R : ECarrier) (hC : (aPoint P Q R).1 ∈ CCarrier) :
    fkMap k ⟨(aPoint P Q R).1, hC⟩ = aPoint P Q ((2 ^ (k + 2) + 1) • R) := by
  change aPoint (aProj1 (aPoint P Q R)) (aProj2 (aPoint P Q R))
    ((2 ^ (k + 2) + 1) • aProj3 (aPoint P Q R)) = aPoint P Q ((2 ^ (k + 2) + 1) • R)
  rw [aProj1_aPoint, aProj2_aPoint, aProj3_aPoint]

lemma fkMap_range_ne_C (k : ℕ) : Subtype.val '' Set.range (fkMap k) ≠ CCarrier := by
  intro heq
  rcases exists_exact_order_two_pow (k + 1) with ⟨Pstar, h0, hne⟩
  rcases lift_to_C_from_3 Pstar with ⟨P₁, P₂, hCstar⟩
  have hmem : (fkMap k ⟨(aPoint P₁ P₂ Pstar).1, hCstar⟩).1 ∈ CCarrier := by
    have h1 : (fkMap k ⟨(aPoint P₁ P₂ Pstar).1, hCstar⟩).1 ∈
        Subtype.val '' Set.range (fkMap k) :=
      ⟨fkMap k ⟨(aPoint P₁ P₂ Pstar).1, hCstar⟩,
        ⟨⟨(aPoint P₁ P₂ Pstar).1, hCstar⟩, rfl⟩, rfl⟩
    exact (Set.ext_iff.mp heq _).mp h1
  rw [fkMap_apply k P₁ P₂ Pstar hCstar, aPoint_mem_C_iff] at hmem
  rcases (aPoint_mem_C_iff P₁ P₂ Pstar).mp hCstar with ⟨_, h13star⟩
  have hpi3 : pi3 ((2 ^ (k + 2) + 1) • Pstar) = pi3 Pstar := hmem.2.symm.trans h13star
  have hx : xProj ((2 ^ (k + 2) + 1) • Pstar) = xProj Pstar :=
    (mobius_bijective det_pi3).1 hpi3
  rcases (xProj_eq_iff _ _).mp hx with hpos | hneg
  · rw [add_nsmul, one_nsmul] at hpos
    exact hne (add_eq_right.mp hpos)
  · have hsum0 : (2 ^ (k + 2) + 2) • Pstar = 0 := by
      rw [show 2 ^ (k + 2) + 2 = (2 ^ (k + 2) + 1) + 1 by omega, add_nsmul, one_nsmul, hneg,
        neg_add_cancel]
    have hmul0 : (2 ^ (k + 1)) • ((2 ^ (k + 2) + 2) • Pstar) = 0 := by rw [hsum0, nsmul_zero]
    rw [← mul_nsmul',
      show 2 ^ (k + 1) * (2 ^ (k + 2) + 2) = 2 ^ k * 2 ^ (k + 1 + 2) + 2 ^ (k + 1 + 1) by ring,
      add_nsmul, mul_nsmul', h0, nsmul_zero, zero_add] at hmul0
    exact hne hmul0

lemma fkMap_inter_gt (B : ℕ) :
    ¬ Set.encard (Subtype.val '' Set.range (fkMap (B + 1)) ∩ CCarrier) ≤ (B : ℕ∞) := by
  set k := B + 1
  rcases exists_exact_order_two_pow k with ⟨Pk, h0, hne⟩
  have hlift : ∀ j : Fin (2 ^ (k + 2)),
      ∃ P₁ P₂ : ECarrier, (aPoint P₁ P₂ (j.1 • Pk)).1 ∈ CCarrier :=
    fun j => lift_to_C_from_3 (j.1 • Pk)
  choose P₁ P₂ hC using hlift
  let pts : Fin (2 ^ (k + 2)) → ProjSpace 26 := fun j => (aPoint (P₁ j) (P₂ j) (j.1 • Pk)).1
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    have hR := (tripleSegre_inj hij).2.2
    exact exact_order_two_pow_inj h0 hne (Subtype.ext hR)
  have hpts_sub : Set.range pts ⊆ Subtype.val '' Set.range (fkMap k) ∩ CCarrier := by
    rintro _ ⟨j, rfl⟩
    refine ⟨?_, hC j⟩
    have hfix : (2 ^ (k + 2) + 1) • (j.1 • Pk) = j.1 • Pk := by
      rw [add_nsmul, one_nsmul, ← mul_nsmul', mul_comm (2 ^ (k + 2)) j.1, mul_nsmul', h0,
        nsmul_zero, zero_add]
    refine ⟨fkMap k ⟨pts j, hC j⟩, ⟨⟨pts j, hC j⟩, rfl⟩, ?_⟩
    dsimp only [pts]
    rw [fkMap_apply k (P₁ j) (P₂ j) (j.1 • Pk) (hC j), hfix]
  have hcard_le : ((2 ^ (k + 2) : ℕ) : ℕ∞) ≤
      Set.encard (Subtype.val '' Set.range (fkMap k) ∩ CCarrier) := by
    calc ((2 ^ (k + 2) : ℕ) : ℕ∞)
        = Set.encard (Set.univ : Set (Fin (2 ^ (k + 2)))) := by simp
      _ = Set.encard (pts '' (Set.univ : Set (Fin (2 ^ (k + 2))))) :=
          (hpts_inj.injOn.encard_image).symm
      _ = Set.encard (Set.range pts) := by rw [Set.image_univ]
      _ ≤ Set.encard (Subtype.val '' Set.range (fkMap k) ∩ CCarrier) :=
          Set.encard_le_encard hpts_sub
  intro hle
  have hnat : (2 ^ (k + 2) : ℕ) ≤ B := by
    exact_mod_cast le_trans hcard_le hle
  have hlt : B < 2 ^ (k + 2) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  omega

end OMA.P_mo_282697

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282697.main) := by
  intro hmain
  rcases hmain OMA.P_mo_282697.A_var (le_refl 3) OMA.P_mo_282697.C_curve
    OMA.P_mo_282697.generates_A_C OMA.P_mo_282697.X_curve rfl with ⟨B, hB⟩
  exact OMA.P_mo_282697.fkMap_inter_gt B
    (hB (OMA.P_mo_282697.fkMap (B + 1)) (OMA.P_mo_282697.fkMap_regular (B + 1))
      (OMA.P_mo_282697.fkMap_range_ne_C (B + 1)))
