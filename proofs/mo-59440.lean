import OMAStatements.S_mo_59440
import Mathlib

open scoped InnerProductSpace ComplexConjugate
open Filter Topology
noncomputable section
namespace OMA_Helpers
open OMA.S_mo_59440

variable {N : Type*} [CStarAlgebra N]
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma adjl (ρ : Action N H) (a b : N) (ξ ζ : H) :
    ⟪ρ.op a b ξ, ζ⟫_ℂ = ⟪ξ, ρ.op (star a) (star b) ζ⟫_ℂ := by
  rw [← ρ.adj, ContinuousLinearMap.adjoint_inner_right]

lemma ext_iso {ι : Type*} (g : ι → H) (h : ι → K)
    (hg : Dense (Submodule.span ℂ (Set.range g) : Set H))
    (hh : ∀ i j, ⟪g i, g j⟫_ℂ = ⟪h i, h j⟫_ℂ) :
    ∃ V : H →ₗᵢ[ℂ] K, ∀ i, V (g i) = h i := by
  let G := Finsupp.linearCombination ℂ g
  let C := Finsupp.linearCombination ℂ h
  have hin : ∀ p, ⟪C p, C p⟫_ℂ = ⟪G p, G p⟫_ℂ := by
    intro p
    simp only [G, C, Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
      inner_smul_left, inner_smul_right, hh]
  have hn : ∀ p, ‖C p‖ = ‖G p‖ := by
    intro p
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hin]
  have hd : DenseRange G := by
    have : Set.range G = (Submodule.span ℂ (Set.range g) : Set H) := by
      rw [← Finsupp.range_linearCombination]; rfl
    unfold DenseRange
    rw [this]; exact hg
  have hb : ∃ c, ∀ x, ‖C x‖ ≤ c * ‖G x‖ := ⟨1, fun x => by rw [hn, one_mul]⟩
  let V := C.extendOfNorm G
  have hV : ∀ p, V (G p) = C p := fun p => LinearMap.extendOfNorm_eq hd hb p
  refine ⟨⟨V.toLinearMap, ?_⟩, ?_⟩
  · intro x
    refine hd.induction_on (p := fun x => ‖V x‖ = ‖x‖) x
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro p; rw [hV, hn]
  · intro i
    have := hV (Finsupp.single i 1)
    simpa [G, C] using this

lemma embed (ρ : Action N H) (σ : Action N K) (u : N → H) (v : N → K) (hu : total ρ u)
    (h : ∀ b d x y, ⟪u b, ρ.op x y (u d)⟫_ℂ = ⟪v b, σ.op x y (v d)⟫_ℂ) :
    ∃ V : H →ₗᵢ[ℂ] K, ∀ a b ξ, V (ρ.op a b ξ) = σ.op a b (V ξ) := by
  obtain ⟨V, hV⟩ := ext_iso (fun p : N × N × N => ρ.op p.1 p.2.2 (u p.2.1))
    (fun p : N × N × N => σ.op p.1 p.2.2 (v p.2.1)) hu (by
      intro i j
      simp only [adjl, ρ.mul, σ.mul, h])
  refine ⟨V, fun a b ξ => ?_⟩
  have : V.toContinuousLinearMap ∘L ρ.op a b = σ.op a b ∘L V.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext_on hu ?_
    rintro _ ⟨p, rfl⟩
    have h1 := hV (a * p.1, p.2.1, p.2.2 * b)
    have h2 := hV p
    simp only at h1 h2
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      ρ.mul, h1, h2, σ.mul]
  exact congrArg (fun f => f ξ) this

lemma cb (ρ : Action N H) (σ : Action N K) (V : H →ₗᵢ[ℂ] K) (W : K →ₗᵢ[ℂ] H)
    (hV : ∀ a b ξ, V (ρ.op a b ξ) = σ.op a b (V ξ))
    (hW : ∀ a b ξ, W (σ.op a b ξ) = ρ.op a b (W ξ)) : bimoduleIso ρ σ := by
  let T : H →L[ℂ] H := W.toContinuousLinearMap ∘L V.toContinuousLinearMap
  have hTa : ∀ ξ, T ξ = W (V ξ) := fun _ => rfl
  let D := T.adjoint
  have hD : ∀ x y, ⟪D x, y⟫_ℂ = ⟪x, T y⟫_ℂ := fun x y => T.adjoint_inner_left y x
  have hTin : ∀ x y, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y => by
    simp only [hTa, LinearIsometry.inner_map_map]
  have hDT : ∀ x, D (T x) = x := fun x => ext_inner_right ℂ fun y => by rw [hD, hTin]
  have hTρ : ∀ a b ξ, T (ρ.op a b ξ) = ρ.op a b (T ξ) := fun a b ξ => by
    simp only [hTa, hV, hW]
  have hDρ : ∀ a b ξ, D (ρ.op a b ξ) = ρ.op a b (D ξ) := fun a b ξ =>
    ext_inner_right ℂ fun y => by rw [hD, adjl, adjl, hD, hTρ]
  let R : Submodule ℂ H := LinearMap.range W.toLinearMap
  have hR : ∀ x, x ∈ R ↔ ∃ k, W k = x := fun x => Iff.rfl
  have hRc : IsClosed (R : Set H) := by
    have := W.isometry.isClosedEmbedding.isClosed_range
    exact this
  let F : Submodule ℂ H := ⨅ n : ℕ, R.comap (D ^ n).toLinearMap
  have hF : ∀ x, x ∈ F ↔ ∀ n : ℕ, (D ^ n) x ∈ R := fun x => by
    rw [Submodule.mem_iInf]; exact Iff.rfl
  have hFc : IsClosed (F : Set H) := by
    have : (F : Set H) = ⋂ n : ℕ, (fun x => (D ^ n) x) ⁻¹' (R : Set H) := by
      ext x; simp only [SetLike.mem_coe, hF, Set.mem_iInter, Set.mem_preimage]
    rw [this]
    exact isClosed_iInter fun n => hRc.preimage (D ^ n).continuous
  haveI : CompleteSpace F := hFc.completeSpace_coe
  have hFR : ∀ x ∈ F, x ∈ R := fun x hx => by simpa using (hF x).1 hx 0
  have hTR : ∀ x, T x ∈ R := fun x => ⟨V x, rfl⟩
  have hDF : ∀ x ∈ F, D x ∈ F := fun x hx => (hF _).2 fun n => by
    have := (hF x).1 hx (n + 1)
    rwa [pow_succ] at this
  have hTF : ∀ x ∈ F, T x ∈ F := fun x hx => (hF _).2 fun n => by
    cases n with
    | zero => simpa using hTR x
    | succ n =>
      rw [pow_succ, ContinuousLinearMap.mul_apply, hDT]
      exact (hF x).1 hx n
  have hDpρ : ∀ (n : ℕ) a b ξ, (D ^ n) (ρ.op a b ξ) = ρ.op a b ((D ^ n) ξ) := by
    intro n
    induction n with
    | zero => intros; simp
    | succ n ih => intro a b ξ; rw [pow_succ, ContinuousLinearMap.mul_apply, hDρ, ih]; rfl
  have hρF : ∀ a b, ∀ x ∈ F, ρ.op a b x ∈ F := fun a b x hx => (hF _).2 fun n => by
    obtain ⟨k, hk⟩ := (hF x).1 hx n
    rw [hDpρ]
    exact ⟨σ.op a b k, by rw [← hk]; exact hW a b k⟩
  have hTo : ∀ x ∈ Fᗮ, T x ∈ Fᗮ := fun x hx => (Submodule.mem_orthogonal _ _).2 fun f hf => by
    rw [← hD]; exact (Submodule.mem_orthogonal _ _).1 hx _ (hDF f hf)
  have hDo : ∀ x ∈ Fᗮ, D x ∈ Fᗮ := fun x hx => (Submodule.mem_orthogonal' _ _).2 fun f hf => by
    rw [hD]; exact (Submodule.mem_orthogonal' _ _).1 hx _ (hTF f hf)
  have hρo : ∀ a b, ∀ x ∈ Fᗮ, ρ.op a b x ∈ Fᗮ := fun a b x hx =>
    (Submodule.mem_orthogonal' _ _).2 fun f hf => by
      rw [adjl]; exact (Submodule.mem_orthogonal' _ _).1 hx _ (hρF _ _ f hf)
  let P := F.starProjection
  have hP : ∀ f ∈ F, ∀ e ∈ Fᗮ, P (f + e) = f := fun f hf e he => by
    rw [map_add, Submodule.starProjection_eq_self_iff.2 hf,
      (Submodule.starProjection_apply_eq_zero_iff F).2 he, add_zero]
  have hdec : ∀ x, ∃ f ∈ F, ∃ e ∈ Fᗮ, x = f + e := fun x =>
    ⟨P x, Submodule.starProjection_apply_mem _ _, x - P x,
      Submodule.sub_starProjection_mem_orthogonal x, by abel⟩
  let U : H →L[ℂ] H := P + T ∘L (ContinuousLinearMap.id ℂ H - P)
  have hU : ∀ f ∈ F, ∀ e ∈ Fᗮ, U (f + e) = f + T e := fun f hf e he => by
    have : U (f + e) = P (f + e) + T ((f + e) - P (f + e)) := rfl
    rw [this, hP f hf e he, add_sub_cancel_left]
  have hUR : ∀ x, U x ∈ R := fun x => by
    obtain ⟨f, hf, e, he, rfl⟩ := hdec x
    rw [hU f hf e he]; exact R.add_mem (hFR f hf) (hTR e)
  have hUin : ∀ x, ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ := fun x => by
    obtain ⟨f, hf, e, he, rfl⟩ := hdec x
    rw [hU f hf e he]
    simp only [inner_add_left, inner_add_right, hTin,
      (Submodule.mem_orthogonal _ _).1 (hTo e he) f hf,
      (Submodule.mem_orthogonal' _ _).1 (hTo e he) f hf,
      (Submodule.mem_orthogonal _ _).1 he f hf,
      (Submodule.mem_orthogonal' _ _).1 he f hf]
  have hUn : ∀ x, ‖U x‖ = ‖x‖ := fun x => by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ x, hUin]
  have hUρ : ∀ a b x, U (ρ.op a b x) = ρ.op a b (U x) := fun a b x => by
    obtain ⟨f, hf, e, he, rfl⟩ := hdec x
    rw [hU f hf e he, map_add, hU _ (hρF a b f hf) _ (hρo a b e he), hTρ, map_add]
  have hUs : ∀ z ∈ R, ∃ x, U x = z := fun z hz => by
    obtain ⟨f, hf, e, he, rfl⟩ := hdec z
    have heR : e ∈ R := by simpa using R.sub_mem hz (hFR f hf)
    have h1 : e - T (D e) ∈ F := (hF _).2 fun n => by
      cases n with
      | zero => simpa using R.sub_mem heR (hTR (D e))
      | succ n =>
        rw [pow_succ, ContinuousLinearMap.mul_apply, map_sub, hDT, sub_self, map_zero]
        exact R.zero_mem
    have h2 : e - T (D e) ∈ Fᗮ := Fᗮ.sub_mem he (hTo _ (hDo e he))
    have h3 : e - T (D e) = 0 := inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 h2 _ h1)
    exact ⟨f + D e, by rw [hU f hf _ (hDo e he), ← sub_eq_zero.1 h3]⟩
  let S : H →L[ℂ] K := W.toContinuousLinearMap.adjoint ∘L U
  have hWW : ∀ k, W.toContinuousLinearMap.adjoint (W k) = k := fun k =>
    ext_inner_right ℂ fun y => by
      rw [ContinuousLinearMap.adjoint_inner_left]; exact W.inner_map_map k y
  have hS : ∀ x, W (S x) = U x := fun x => by
    obtain ⟨k, hk⟩ := (hR _).1 (hUR x)
    have : S x = W.toContinuousLinearMap.adjoint (U x) := rfl
    rw [this, ← hk, hWW]
  let SI : H →ₗᵢ[ℂ] K := ⟨S.toLinearMap, fun x => by
    have := hUn x
    rw [← hS, W.norm_map] at this
    exact this⟩
  have hSI : ∀ x, W (SI x) = U x := hS
  have hsurj : Function.Surjective SI := by
    intro k
    obtain ⟨x, hx⟩ := hUs (W k) ((hR _).2 ⟨k, rfl⟩)
    exact ⟨x, W.injective (by rw [hSI, hx])⟩
  refine ⟨LinearIsometryEquiv.ofSurjective SI hsurj, ?_⟩
  intro a b x
  apply W.injective
  change W (SI _) = W (σ.op a b (SI x))
  rw [hSI, hW, hSI, hUρ]

/-- realization of packets -/
def real (σ : Action N K) (η : K) (p : Packet N) : K := p.sum fun a s => s • σ.op a.1 a.2 η

lemma real_inner (τ : N →L[ℂ] ℂ) (θ : N →L[ℂ] N) (σ : Action N K) (η : K)
    (hη : ∀ x y, ⟪η, σ.op x y η⟫_ℂ = τ (θ x * y)) (p q : Packet N) (x y : N) :
    ⟪real σ η p, σ.op x y (real σ η q)⟫_ℂ = moment τ θ p q x y := by
  simp only [real, moment, Finsupp.sum, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, adjl, σ.mul, hη, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma real_dense (σ : Action N K) (η : K) (h : total σ (fun _ => η)) :
    DenseRange (real σ η) := by
  have h1 : Set.range (real σ η) =
      (Submodule.span ℂ (Set.range fun p : N × N × N => σ.op p.1 p.2.2 η) : Set K) := by
    have : (Set.range fun p : N × N × N => σ.op p.1 p.2.2 η) =
        Set.range fun p : N × N => σ.op p.1 p.2 η := by
      ext z; constructor
      · rintro ⟨p, rfl⟩; exact ⟨(p.1, p.2.2), rfl⟩
      · rintro ⟨p, rfl⟩; exact ⟨(p.1, 0, p.2), rfl⟩
    rw [this, ← Finsupp.range_linearCombination]; rfl
  unfold DenseRange
  rw [h1]; exact h

lemma cauchy_of (z : ℕ → K) (L : ℂ)
    (h0 : Tendsto (fun ij : ℕ × ℕ => ⟪z ij.1, z ij.2⟫_ℂ) (atTop ×ˢ atTop) (𝓝 L)) :
    CauchySeq z := by
  have hd : Tendsto (fun n : ℕ => ⟪z n, z n⟫_ℂ) atTop (𝓝 L) :=
    h0.comp (tendsto_id.prodMk tendsto_id)
  have d1 : Tendsto (fun ij : ℕ × ℕ => ⟪z ij.1, z ij.1⟫_ℂ) (atTop ×ˢ atTop) (𝓝 L) :=
    hd.comp tendsto_fst
  have d2 : Tendsto (fun ij : ℕ × ℕ => ⟪z ij.2, z ij.2⟫_ℂ) (atTop ×ˢ atTop) (𝓝 L) :=
    hd.comp tendsto_snd
  have d3 : Tendsto (fun ij : ℕ × ℕ => ⟪z ij.2, z ij.1⟫_ℂ) (atTop ×ˢ atTop) (𝓝 L) :=
    h0.comp (tendsto_snd.prodMk tendsto_fst)
  have h4 : Tendsto (fun ij : ℕ × ℕ => ⟪z ij.1 - z ij.2, z ij.1 - z ij.2⟫_ℂ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have h5 := (d1.sub h0).sub (d3.sub d2)
    simp only [sub_self L, sub_zero] at h5
    refine h5.congr fun ij => ?_
    simp only [inner_sub_left, inner_sub_right]
    ring
  have h6 : Tendsto (fun ij : ℕ × ℕ => ‖z ij.1 - z ij.2‖) (atTop ×ˢ atTop) (𝓝 0) := by
    have h7 := (Real.continuous_sqrt.tendsto _).comp ((Complex.continuous_re.tendsto _).comp h4)
    simp only [Complex.zero_re, Real.sqrt_zero] at h7
    refine h7.congr fun ij => ?_
    rw [@norm_eq_sqrt_re_inner ℂ]; rfl
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  simpa only [dist_eq_norm] using h6

lemma lim_inner (A : K →L[ℂ] K) (z w : ℕ → K) (a b : K) (hz : Tendsto z atTop (𝓝 a))
    (hw : Tendsto w atTop (𝓝 b)) :
    Tendsto (fun ij : ℕ × ℕ => ⟪z ij.1, A (w ij.2)⟫_ℂ) atTop (𝓝 ⟪a, A b⟫_ℂ) := by
  rw [← prod_atTop_atTop_eq]
  have h1 : Tendsto (fun ij : ℕ × ℕ => z ij.1) (atTop ×ˢ atTop) (𝓝 a) := hz.comp tendsto_fst
  have h2 : Tendsto (fun ij : ℕ × ℕ => A (w ij.2)) (atTop ×ˢ atTop) (𝓝 (A b)) :=
    ((A.continuous.tendsto _).comp hw).comp tendsto_snd
  exact h1.inner h2

lemma crit_vec (τ : N →L[ℂ] ℂ) (φ ψ : N →L[ℂ] N) (σ : Action N K) (η : K)
    (hη : ∀ x y, ⟪η, σ.op x y η⟫_ℂ = τ ((ψ.comp φ) x * y)) (h : scalarCriterion τ φ ψ) :
    ∃ v : N → K, ∀ b d x y,
      ⟪v b, σ.op x y (v d)⟫_ℂ = τ (ψ (star b * φ x * d) * y) := by
  obtain ⟨p, hp⟩ := h
  simp only [← real_inner τ (ψ.comp φ) σ η hη] at hp
  have hc : ∀ b, CauchySeq fun n => real σ η (p b n) := by
    intro b
    have h0 := hp b b 1 1
    simp only [σ.unit] at h0
    rw [← prod_atTop_atTop_eq] at h0
    exact cauchy_of _ _ h0
  choose v hv using fun b => cauchySeq_tendsto_of_complete (hc b)
  exact ⟨v, fun b d x y => tendsto_nhds_unique (lim_inner _ _ _ _ _ (hv b) (hv d)) (hp b d x y)⟩

end OMA_Helpers

open OMA.S_mo_59440 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_59440.main := by
  intro N _ H K _ _ _ _ _ _ τ φ ψ hτ ρ σ u η hu hug hη hηg
  have key : ∀ v : N → K,
      (∀ b d x y, ⟪v b, σ.op x y (v d)⟫_ℂ = τ (ψ (star b * φ x * d) * y)) →
      bimoduleIso ρ σ := by
    intro v hv
    obtain ⟨V, hV⟩ := embed ρ σ u v hu (fun b d x y => by rw [hug, hv])
    obtain ⟨W, hW⟩ := embed σ ρ (fun _ => η) (fun _ => u 1) hη
      (fun b d x y => by rw [hug, hηg]; simp)
    exact cb ρ σ V W hV hW
  have hηg' : ∀ x y, ⟪η, σ.op x y η⟫_ℂ = τ ((ψ.comp φ) x * y) := hηg
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨e, he⟩
    have hex : ∀ b, ∃ s : ℕ → Packet N,
        Tendsto (fun n => real σ η (s n)) atTop (𝓝 (e (u b))) := by
      intro b
      have h1 := real_dense σ η hη (e (u b))
      obtain ⟨z, hz, hzt⟩ := mem_closure_iff_seq_limit.1 h1
      choose s hs using hz
      exact ⟨s, by simpa only [hs] using hzt⟩
    choose p hp using hex
    refine ⟨p, fun b d x y => ?_⟩
    have h2 : τ (ψ (star b * φ x * d) * y) = ⟪e (u b), σ.op x y (e (u d))⟫_ℂ := by
      rw [← he, e.inner_map_map, hug]
    rw [h2]
    simp only [← real_inner τ (ψ.comp φ) σ η hηg']
    exact lim_inner _ _ _ _ _ (hp b) (hp d)
  · intro h
    obtain ⟨v, hv⟩ := crit_vec τ φ ψ σ η hηg' h
    exact key v hv
  · intro hm hs
    refine key (fun b => σ.op 1 (ψ b) η) fun b d x y => ?_
    simp only [adjl, σ.mul, hηg, hm, hs, star_one, one_mul, mul_one]
    have e1 : ψ (φ x) * (ψ d * y * star (ψ b)) = (ψ (φ x) * ψ d * y) * star (ψ b) := by
      simp only [mul_assoc]
    rw [e1, hτ]
    simp only [mul_assoc]
  · intro t ht
    refine key (fun b => σ.op (t * b * (↑t⁻¹ : N)) 1 η) fun b d x y => ?_
    simp only [adjl, σ.mul, hηg, star_one, one_mul, mul_one, ht]
    have h1 : star (t : N) * star (↑t⁻¹ : N) = 1 := by rw [← star_mul]; simp
    congr 3
    simp only [star_mul, mul_assoc, Units.inv_mul, mul_one]
    rw [← mul_assoc (star (t : N)) (star (↑t⁻¹ : N)), h1, one_mul]
  · intro t ht
    refine key (fun b => σ.op 1 ((↑t⁻¹ : N) * b * t) η) fun b d x y => ?_
    simp only [adjl, σ.mul, hηg, star_one, one_mul, mul_one, ht]
    have h1 : star (↑t⁻¹ : N) * star (t : N) = 1 := by rw [← star_mul]; simp
    have e1 : star (t : N) * φ x * t * ((↑t⁻¹ : N) * d * t * y * star ((↑t⁻¹ : N) * b * t))
        = star (t : N) * (φ x * d * t * y * star (t : N) * star b * star (↑t⁻¹ : N)) := by
      simp only [star_mul, mul_assoc, Units.mul_inv_cancel_left]
    have e2 : star (t : N) * (star b * φ x * d) * t * y
        = (star (t : N) * star b) * (φ x * d * t * y) := by simp only [mul_assoc]
    rw [e1, e2, hτ, hτ (star (t : N) * star b)]
    simp only [mul_assoc, h1, mul_one]
