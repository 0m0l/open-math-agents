import OMAStatements.S_mo_481910
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Proof of mo-481910: Avoiding Cartan subalgebras in sl_n(C)

Source: https://mathoverflow.net/questions/481910

Strategy:
1. For the upper bound (optimality), `finrank C (sl n) = n^2 - 1`. By Grassmann's
   dimension formula, any subspace `U <= sl n` of dimension `> n^2 - n` intersects
   every `(n - 1)`-dimensional subspace `t <= sl n` nontrivially.
2. For the lower bound, let `U <= sl n` have `finrank C U <= n^2 - n`. Using the
   trace pairing `(B, A) |-> tr(B A)` on `sl n`, the orthogonal complement `U^perp`
   has dimension at least `n - 1`, so we pick an `(n - 1)`-dimensional subspace
   `W <= End_C(C^n)` of traceless endomorphisms orthogonal to `U`.
3. By induction on `n >= 2` (stated coordinate-freely for any `n`-dimensional complex
   vector space `V` and `(n - 1)`-dimensional subspace `W <= End_C(V)` of traceless
   endomorphisms), there exists a basis `b : Fin n -> V` such that the diagonal-entry
   map `B |-> (i |-> b.repr (B (b i)) i)` is injective on `W`.
4. Rescaling the resulting change-of-basis matrix `P in GL_n(C)` by an `n`-th root of
   `det P` yields `g in SL_n(C)` such that `B |-> diag(g^{-1} B g)` maps `W`
   surjectively onto the `(n - 1)`-dimensional hyperplane `{v : Fin n -> C | sum v = 0}`.
   Hence any `A = g D g^{-1} in U ∩ conjCartan g` satisfies `sum v_i D_{ii} = 0`
   for all zero-sum `v`, forcing `D = 0` and `A = 0`.
-/

namespace OMA.S_mo_481910_Proof

open OMA.S_mo_481910

/-- Extend a nonzero vector `v` in an `(m' + 1)`-dimensional complex vector space `E`
to a basis `b : Fin (m' + 1) → E` with `b 0 = v`. -/
private lemma exists_basis_first {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {m' : ℕ} (hm : Module.finrank ℂ E = m' + 1)
    {v : E} (hv0 : v ≠ 0) :
    ∃ b : Module.Basis (Fin (m' + 1)) ℂ E, b 0 = v := by
  let S : Submodule ℂ E := Submodule.span ℂ {v}
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
  have hdimS : Module.finrank ℂ S = 1 := finrank_span_singleton hv0
  have hsum : Module.finrank ℂ S + Module.finrank ℂ T = Module.finrank ℂ E :=
    Submodule.finrank_add_eq_of_isCompl hT
  have hdimT : Module.finrank ℂ T = m' := by omega
  let bT : Module.Basis (Fin m') ℂ T := Module.finBasisOfFinrankEq ℂ T hdimT
  let f : Fin (m' + 1) → E := Fin.cases v (fun i => (bT i).1)
  have hf_lin : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    have hS_mem : c 0 • v ∈ S :=
      Submodule.smul_mem S (c 0) (Submodule.subset_span (Set.mem_singleton v))
    have hT_mem : (∑ i : Fin m', c i.succ • (bT i).1) ∈ T := by
      have : (∑ i : Fin m', c i.succ • (bT i).1) = (∑ i : Fin m', c i.succ • bT i : T).1 := by
        simp [Submodule.coe_sum]
      rw [this]
      exact (∑ i : Fin m', c i.succ • bT i).2
    have hneg : c 0 • v = -(∑ i : Fin m', c i.succ • (bT i).1) := eq_neg_of_add_eq_zero_left hc
    have hST : c 0 • v ∈ S ⊓ T := ⟨hS_mem, hneg ▸ T.neg_mem hT_mem⟩
    have hbot : c 0 • v = 0 := (Submodule.mem_bot ℂ).mp (hT.disjoint.eq_bot ▸ hST)
    have h0 : c 0 = 0 := (smul_eq_zero.mp hbot).resolve_right hv0
    rw [h0, zero_smul, zero_add] at hc
    have hsub : ∑ i : Fin m', c i.succ • bT i = 0 := by
      apply Subtype.ext; simpa [Submodule.coe_sum, f] using hc
    have hrest := Fintype.linearIndependent_iff.mp bT.linearIndependent (fun i => c i.succ) hsub
    exact fun k => Fin.cases h0 hrest k
  have hf_span : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    have hcard_eq : Module.finrank ℂ (Submodule.span ℂ (Set.range f)) = Module.finrank ℂ E := by
      rw [finrank_span_eq_card hf_lin, Fintype.card_fin, hm]
    exact le_of_eq (Submodule.eq_top_of_finrank_eq hcard_eq).symm
  refine ⟨Module.Basis.mk hf_lin hf_span, ?_⟩
  simp [f]

/-- Over `ℂ`, any finite-dimensional vector space admits a basis avoiding two given proper
subspaces `H₁` and `H₂`. -/
private lemma exists_basis_avoid_two {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {m : ℕ} (hm : Module.finrank ℂ E = m)
    (H₁ H₂ : Submodule ℂ E) (hH₁ : H₁ ≠ ⊤) (hH₂ : H₂ ≠ ⊤) :
    ∃ b : Module.Basis (Fin m) ℂ E, ∀ i : Fin m, b i ∉ H₁ ∧ b i ∉ H₂ := by
  cases m with
  | zero =>
    have hE0 : ∀ x : E, x = 0 := by
      intro x
      have hsub : Module.finrank ℂ (⊤ : Submodule ℂ E) = 0 := by
        rw [finrank_top, hm]
      have htop : (⊤ : Submodule ℂ E) = ⊥ := Submodule.finrank_eq_zero.mp hsub
      exact (Submodule.mem_bot ℂ).mp (htop ▸ Submodule.mem_top)
    exfalso
    apply hH₁
    ext x
    simp [hE0 x]
  | succ m' =>
    have hex1 : ∃ x : E, x ∉ H₁ := by
      by_contra h; push Not at h; exact hH₁ (eq_top_iff.mpr fun x _ => h x)
    have hex2 : ∃ y : E, y ∉ H₂ := by
      by_contra h; push Not at h; exact hH₂ (eq_top_iff.mpr fun y _ => h y)
    rcases hex1 with ⟨x, hx1⟩
    rcases hex2 with ⟨y, hy2⟩
    have hex0 : ∃ v : E, v ∉ H₁ ∧ v ∉ H₂ := by
      by_cases hx2 : x ∉ H₂
      · exact ⟨x, hx1, hx2⟩
      · push Not at hx2
        by_cases hy1 : y ∉ H₁
        · exact ⟨y, hy1, hy2⟩
        · push Not at hy1
          refine ⟨x + y, ?_, ?_⟩
          · intro hxy; exact hx1 (by simpa using H₁.sub_mem hxy hy1)
          · intro hxy; exact hy2 (by simpa using H₂.sub_mem hxy hx2)
    rcases hex0 with ⟨v, hv1, hv2⟩
    have hv0 : v ≠ 0 := fun h => hv1 (h ▸ H₁.zero_mem)
    obtain ⟨b1, hb1_0⟩ := exists_basis_first hm hv0
    have hchoose : ∀ i : Fin (m' + 1), ∃ c : ℂ,
        (i = 0 → c = 0) ∧ b1 i + c • b1 0 ∉ H₁ ∧ b1 i + c • b1 0 ∉ H₂ := by
      intro i
      by_cases hi : i = 0
      · subst hi
        exact ⟨0, fun _ => rfl, by simpa [hb1_0] using hv1, by simpa [hb1_0] using hv2⟩
      · have hnot_all : ∃ c ∈ ({(0 : ℂ), 1, 2} : Finset ℂ),
            b1 i + c • v ∉ H₁ ∧ b1 i + c • v ∉ H₂ := by
          by_contra hall
          push Not at hall
          have huniq : ∀ (H : Submodule ℂ E), v ∉ H → ∀ c₁ c₂ : ℂ,
              b1 i + c₁ • v ∈ H → b1 i + c₂ • v ∈ H → c₁ = c₂ := by
            intro H hvH c₁ c₂ h1 h2
            by_contra hne
            have hdiff : (c₁ - c₂) • v ∈ H := by
              have := H.sub_mem h1 h2
              rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
            have hinv : v ∈ H := by
              have := H.smul_mem (c₁ - c₂)⁻¹ hdiff
              rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
            exact hvH hinv
          have h0 := hall 0 (by simp)
          have h1 := hall 1 (by simp)
          have h2 := hall 2 (by simp)
          by_cases h01 : b1 i + (0 : ℂ) • v ∈ H₁
          · have h1n : b1 i + (1 : ℂ) • v ∉ H₁ := fun h => by
              have := huniq H₁ hv1 0 1 h01 h; norm_num at this
            have h2n : b1 i + (2 : ℂ) • v ∉ H₁ := fun h => by
              have := huniq H₁ hv1 0 2 h01 h; norm_num at this
            have h12 : b1 i + (1 : ℂ) • v ∈ H₂ := h1 h1n
            have h22 : b1 i + (2 : ℂ) • v ∈ H₂ := h2 h2n
            have := huniq H₂ hv2 1 2 h12 h22
            norm_num at this
          · have h02 : b1 i + (0 : ℂ) • v ∈ H₂ := h0 h01
            have h1n : b1 i + (1 : ℂ) • v ∉ H₂ := fun h => by
              have := huniq H₂ hv2 0 1 h02 h; norm_num at this
            have h2n : b1 i + (2 : ℂ) • v ∉ H₂ := fun h => by
              have := huniq H₂ hv2 0 2 h02 h; norm_num at this
            have h11 : b1 i + (1 : ℂ) • v ∈ H₁ := by by_contra hn; exact h1n (h1 hn)
            have h21 : b1 i + (2 : ℂ) • v ∈ H₁ := by by_contra hn; exact h2n (h2 hn)
            have := huniq H₁ hv1 1 2 h11 h21
            norm_num at this
        rcases hnot_all with ⟨c, _, hc1, hc2⟩
        exact ⟨c, fun h => absurd h hi, by rwa [hb1_0], by rwa [hb1_0]⟩
    choose c hc0 hc1 hc2 using hchoose
    let f : Fin (m' + 1) → E := fun i => b1 i + c i • b1 0
    have hf_lin : LinearIndependent ℂ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : ∑ i : Fin (m' + 1), g i • b1 i +
          (∑ i : Fin (m' + 1), (g i * c i)) • b1 0 = 0 := by
        calc ∑ i, g i • b1 i + (∑ i, g i * c i) • b1 0
            = ∑ i, g i • b1 i + ∑ i, (g i * c i) • b1 0 := by rw [Finset.sum_smul]
          _ = ∑ i, (g i • b1 i + (g i * c i) • b1 0) := by rw [← Finset.sum_add_distrib]
          _ = ∑ i, g i • f i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [f, smul_add, smul_smul]
          _ = 0 := hg
      let g' : Fin (m' + 1) → ℂ := fun i =>
        if i = 0 then g 0 + ∑ j : Fin (m' + 1), g j * c j else g i
      have hg' : ∑ i : Fin (m' + 1), g' i • b1 i = 0 := by
        have hsplit : ∑ i : Fin (m' + 1), g' i • b1 i =
            ∑ i : Fin (m' + 1), g i • b1 i + (∑ j : Fin (m' + 1), g j * c j) • b1 0 := by
          rw [← Finset.add_sum_erase Finset.univ (fun i => g' i • b1 i) (Finset.mem_univ (0 : Fin (m' + 1))),
              ← Finset.add_sum_erase Finset.univ (fun i => g i • b1 i) (Finset.mem_univ (0 : Fin (m' + 1)))]
          have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (m' + 1)), g' i • b1 i =
              ∑ i ∈ Finset.univ.erase (0 : Fin (m' + 1)), g i • b1 i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp [g', Finset.ne_of_mem_erase hi]
          rw [hrest]
          simp only [g', ↓reduceIte, add_smul]
          abel
        rw [hsplit, h0]
      have hall0 := Fintype.linearIndependent_iff.mp b1.linearIndependent g' hg'
      have hne0 : ∀ i : Fin (m' + 1), i ≠ 0 → g i = 0 := fun i hi => by
        have := hall0 i; simpa [g', hi] using this
      intro i
      by_cases hi : i = 0
      · subst hi
        have hsum0 : ∑ j : Fin (m' + 1), g j * c j = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j = 0
          · subst hj; simp [hc0 0 rfl]
          · simp [hne0 j hj]
        have := hall0 0
        simpa [g', hsum0] using this
      · exact hne0 i hi
    have hf_span : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
      have hcard_eq : Module.finrank ℂ (Submodule.span ℂ (Set.range f)) = Module.finrank ℂ E := by
        rw [finrank_span_eq_card hf_lin, Fintype.card_fin, hm]
      exact le_of_eq (Submodule.eq_top_of_finrank_eq hcard_eq).symm
    exact ⟨Module.Basis.mk hf_lin hf_span, fun i => by
      simp only [Module.Basis.coe_mk]
      exact ⟨hc1 i, hc2 i⟩⟩

/-- Existence of a basis of `V` for which the diagonal-entry linear map is injective on a
given `(n - 1)`-dimensional subspace `W <= End_C(V)` of traceless endomorphisms,
proved by induction on `n >= 2`. -/
private lemma exists_basis_diag_injective :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
        Module.finrank ℂ V = n →
        ∀ (W : Submodule ℂ (Module.End ℂ V)),
          (∀ B ∈ W, LinearMap.trace ℂ V B = 0) →
          Module.finrank ℂ W = n - 1 →
          ∃ b : Module.Basis (Fin n) ℂ V,
            ∀ B ∈ W, (∀ i : Fin n, b.repr (B (b i)) i = 0) → B = 0 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn V _ _ _ hdimV W hW_tr hdimW
    by_cases hn2 : n + 1 = 2
    · -- Base case: dim V = 2, dim W = 1
      have hW1 : Module.finrank ℂ W = 1 := by omega
      have hW_ne : W ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hW1; omega
      obtain ⟨B, hBW, hB0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
      have hv_ex : ∃ v : V, B v ≠ 0 := by
        by_contra h; push Not at h; exact hB0 (LinearMap.ext h)
      rcases hv_ex with ⟨v, hBv⟩
      have hv0 : v ≠ 0 := fun h => hBv (by simp [h])
      have hW_span : ∀ C ∈ W, ∃ α : ℂ, C = α • B := by
        intro C hCW
        have hsub : Submodule.span ℂ ({B} : Set (Module.End ℂ V)) ≤ W :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hBW)
        have hfr : Module.finrank ℂ (Submodule.span ℂ ({B} : Set (Module.End ℂ V))) =
            Module.finrank ℂ W := by
          rw [finrank_span_singleton hB0, hW1]
        have heq : Submodule.span ℂ ({B} : Set (Module.End ℂ V)) = W :=
          Submodule.eq_of_le_of_finrank_eq hsub hfr
        rcases Submodule.mem_span_singleton.mp (heq.symm ▸ hCW) with ⟨α, rfl⟩
        exact ⟨α, rfl⟩
      have hbasis_ex : ∃ b : Module.Basis (Fin (n + 1)) ℂ V, b.repr (B (b 0)) 0 ≠ 0 := by
        by_cases hdep : ∃ c : ℂ, B v = c • v
        · rcases hdep with ⟨c, hc⟩
          have hc0 : c ≠ 0 := fun h => hBv (by simp [hc, h])
          obtain ⟨b, hb0⟩ := exists_basis_first hdimV hv0
          refine ⟨b, ?_⟩
          rw [hb0, hc, ← hb0, map_smul, b.repr_self]
          simp [hc0]
        · push Not at hdep
          have hn1 : n = 1 := by omega
          subst hn1
          let f : Fin 2 → V := ![v, B v - v]
          have hf_lin : LinearIndependent ℂ f := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            simp only [Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one,
              smul_sub] at hg
            have h1 : g 1 = 0 := by
              by_contra hg1
              have h2 : g 1 • B v = (g 1 - g 0) • v := by
                rw [sub_smul]
                have hsub : g 1 • B v - (g 1 • v - g 0 • v) =
                    g 0 • v + (g 1 • B v - g 1 • v) := by abel
                exact eq_of_sub_eq_zero (by rw [hsub, hg])
              have hEq : B v = ((g 1 - g 0) / g 1) • v := by
                calc B v = (g 1)⁻¹ • (g 1 • B v) := by
                        rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
                  _ = (g 1)⁻¹ • ((g 1 - g 0) • v) := by rw [h2]
                  _ = ((g 1 - g 0) / g 1) • v := by rw [smul_smul, div_eq_inv_mul]
              exact hdep ((g 1 - g 0) / g 1) hEq
            have h0 : g 0 = 0 := by
              rw [h1, zero_smul, zero_smul, sub_zero, add_zero] at hg
              exact (smul_eq_zero.mp hg).resolve_right hv0
            intro i
            fin_cases i
            · exact h0
            · exact h1
          have hf_span : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
            have hcard_eq : Module.finrank ℂ (Submodule.span ℂ (Set.range f)) =
                Module.finrank ℂ V := by
              rw [finrank_span_eq_card hf_lin, Fintype.card_fin, hdimV]
            exact le_of_eq (Submodule.eq_top_of_finrank_eq hcard_eq).symm
          let b : Module.Basis (Fin 2) ℂ V := Module.Basis.mk hf_lin hf_span
          refine ⟨b, ?_⟩
          have hb0 : b 0 = v := by simp [b, f]
          have hb1 : b 1 = B v - v := by simp [b, f]
          have hBv_eq : B (b 0) = b 0 + b 1 := by rw [hb0, hb1]; abel
          rw [hBv_eq, map_add, b.repr_self, b.repr_self]
          simp
      rcases hbasis_ex with ⟨b, hbB⟩
      refine ⟨b, fun C hCW hCdiag => ?_⟩
      rcases hW_span C hCW with ⟨α, rfl⟩
      have h0 := hCdiag 0
      simp only [LinearMap.smul_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h0
      have hα : α = 0 := (mul_eq_zero.mp h0).resolve_right hbB
      simp [hα]
    · -- Inductive step: dim V = n + 1 >= 3, dim W = n >= 2
      have hn_ge2 : 2 ≤ n := by omega
      -- Step A: Find a basis `e` of `V` avoiding `K_W = ⋂_{B in W} ker B`
      let KW : Submodule ℂ V := ⨅ B : W, LinearMap.ker B.1
      have hKW_ne_top : KW ≠ ⊤ := by
        have hW_ne : W ≠ ⊥ := by
          intro hbot; rw [hbot, finrank_bot] at hdimW; omega
        obtain ⟨B, hBW, hB0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
        intro htop
        apply hB0
        ext v
        have hv : v ∈ KW := htop ▸ Submodule.mem_top
        exact (Submodule.mem_iInf _).mp hv ⟨B, hBW⟩
      obtain ⟨e, he_avoid⟩ := exists_basis_avoid_two hdimV KW KW hKW_ne_top hKW_ne_top
      -- Step B: Find `i_v` such that no nonzero `B in W` has `range B <= C • e i_v`
      have hex_i : ∃ i : Fin (n + 1),
          ∀ B ∈ W, LinearMap.range B ≤ Submodule.span ℂ {e i} → B = 0 := by
        by_contra hall
        push Not at hall
        choose Bs hBsW hBsRng hBs0 using hall
        have hBs_lin : LinearIndependent ℂ Bs := by
          rw [Fintype.linearIndependent_iff]
          intro c hc i
          have hex_v : ∃ v : V, Bs i v ≠ 0 := by
            by_contra hv; push Not at hv; exact hBs0 i (LinearMap.ext hv)
          rcases hex_v with ⟨v, hv⟩
          have hcoeff : ∀ j : Fin (n + 1), ∃ a : ℂ, Bs j v = a • e j := fun j => by
            rcases Submodule.mem_span_singleton.mp (hBsRng j ⟨v, rfl⟩) with ⟨a, ha⟩
            exact ⟨a, ha.symm⟩
          choose a ha using hcoeff
          have hlin_v : ∑ j : Fin (n + 1), (c j * a j) • e j = 0 := by
            have h0 := congrArg (fun f : Module.End ℂ V => f v) hc
            simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at h0
            rw [← h0]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [ha j, smul_smul]
          have hca := Fintype.linearIndependent_iff.mp e.linearIndependent
            (fun j => c j * a j) hlin_v i
          have hai0 : a i ≠ 0 := fun h => hv (by simp [ha i, h])
          exact (mul_eq_zero.mp hca).resolve_right hai0
        have hspan_le : Submodule.span ℂ (Set.range Bs) ≤ W := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hBsW i
        have hle := Submodule.finrank_mono hspan_le
        rw [finrank_span_eq_card hBs_lin, Fintype.card_fin, hdimW] at hle
        omega
      rcases hex_i with ⟨i_v, hv1_rng⟩
      let v1 : V := e i_v
      have hv1_ne : v1 ≠ 0 := e.ne_zero i_v
      have hv1_notKW : v1 ∉ KW := (he_avoid i_v).1
      have hex_B0 : ∃ B0 ∈ W, B0 v1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hv1_notKW
        exact (Submodule.mem_iInf _).mpr fun ⟨B, hBW⟩ => h B hBW
      rcases hex_B0 with ⟨B0, hB0W, hB0v1⟩
      -- Step C: Find a basis `f` of `Dual ℂ V` avoiding `{u | u v1 = 0}` and `{u | u (B0 v1) = 0}`
      let evalEquiv : V ≃ₗ[ℂ] Module.Dual ℂ (Module.Dual ℂ V) := Module.evalEquiv ℂ V
      let H1 : Submodule ℂ (Module.Dual ℂ V) :=
        LinearMap.ker (LinearMap.applyₗ (R := ℂ) v1)
      let H2 : Submodule ℂ (Module.Dual ℂ V) :=
        LinearMap.ker (LinearMap.applyₗ (R := ℂ) (B0 v1))
      have hH1_ne : H1 ≠ ⊤ := by
        intro htop
        have h0 : evalEquiv v1 = 0 := by
          ext u; exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : u ∈ H1)
        exact hv1_ne (evalEquiv.injective (by rw [h0, map_zero]))
      have hH2_ne : H2 ≠ ⊤ := by
        intro htop
        have h0 : evalEquiv (B0 v1) = 0 := by
          ext u; exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : u ∈ H2)
        exact hB0v1 (evalEquiv.injective (by rw [h0, map_zero]))
      have hdimDual : Module.finrank ℂ (Module.Dual ℂ V) = n + 1 := by
        rw [Subspace.dual_finrank_eq, hdimV]
      obtain ⟨f, hf_avoid⟩ := exists_basis_avoid_two hdimDual H1 H2 hH1_ne hH2_ne
      let x : Module.Basis (Fin (n + 1)) ℂ V := f.dualBasis.map evalEquiv.symm
      have hfx : ∀ i j : Fin (n + 1), f i (x j) = if i = j then 1 else 0 := by
        intro i j
        have h1 : evalEquiv (x j) (f i) = f i (x j) := rfl
        rw [← h1]
        simp only [x, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
        have h2 := f.dualBasis_apply_self j i
        by_cases hij : i = j
        · subst hij; simp [h2]
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji, h2]
      let spanV1 : Submodule ℂ V := Submodule.span ℂ {v1}
      let q : V →ₗ[ℂ] (V ⧸ spanV1) := spanV1.mkQ
      have hex_iu : ∃ i : Fin (n + 1),
          ∀ B ∈ W, (∀ y : V, f i y = 0 → B y ∈ spanV1) → B = 0 := by
        by_contra hall
        push Not at hall
        choose Cs hCsW hCsMap hCs0 using hall
        have hCs_lin : LinearIndependent ℂ Cs := by
          rw [Fintype.linearIndependent_iff]
          intro c hc j
          have hq_diag_ne : q (Cs j (x j)) ≠ 0 := by
            intro hq0
            have hker_all : ∀ k : Fin (n + 1), q (Cs j (x k)) = 0 := by
              intro k
              by_cases hkj : k = j
              · subst hkj; exact hq0
              · have hfk : f j (x k) = 0 := by rw [hfx j k, if_neg (Ne.symm hkj)]
                exact (Submodule.Quotient.mk_eq_zero spanV1).mpr (hCsMap j (x k) hfk)
            have hq_zero : q.comp (Cs j) = 0 := x.ext hker_all
            have hrng : LinearMap.range (Cs j) ≤ spanV1 := by
              rintro _ ⟨y, rfl⟩
              exact (Submodule.Quotient.mk_eq_zero spanV1).mp (LinearMap.congr_fun hq_zero y)
            exact hCs0 j (hv1_rng (Cs j) (hCsW j) hrng)
          have hsum_q : q ((∑ i : Fin (n + 1), c i • Cs i) (x j)) = 0 := by
            rw [hc, LinearMap.zero_apply, map_zero]
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul] at hsum_q
          have hsingle : ∑ i : Fin (n + 1), c i • q (Cs i (x j)) = c j • q (Cs j (x j)) := by
            refine Finset.sum_eq_single j ?_ (fun h => absurd (Finset.mem_univ j) h)
            intro i _ hij
            have hfij : f i (x j) = 0 := by rw [hfx i j, if_neg hij]
            have hq0 : q (Cs i (x j)) = 0 :=
              (Submodule.Quotient.mk_eq_zero spanV1).mpr (hCsMap i (x j) hfij)
            rw [hq0, smul_zero]
          rw [hsingle] at hsum_q
          exact (smul_eq_zero.mp hsum_q).resolve_right hq_diag_ne
        have hspan_le : Submodule.span ℂ (Set.range Cs) ≤ W := by
          rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hCsW i
        have hle := Submodule.finrank_mono hspan_le
        rw [finrank_span_eq_card hCs_lin, Fintype.card_fin, hdimW] at hle
        omega
      rcases hex_iu with ⟨i_u, hu_inj⟩
      have hfv1_ne : f i_u v1 ≠ 0 := fun h => (hf_avoid i_u).1 (LinearMap.mem_ker.mpr h)
      have hfB0_ne : f i_u (B0 v1) ≠ 0 := fun h => (hf_avoid i_u).2 (LinearMap.mem_ker.mpr h)
      let u1 : Module.Dual ℂ V := (f i_u v1)⁻¹ • f i_u
      have hu1_v1 : u1 v1 = 1 := by simp [u1, inv_mul_cancel₀ hfv1_ne]
      have hu1_B0 : u1 (B0 v1) ≠ 0 := by simp [u1, inv_ne_zero hfv1_ne, hfB0_ne]
      have hu1_ker : ∀ y : V, u1 y = 0 ↔ f i_u y = 0 := fun y => by
        simp [u1, inv_ne_zero hfv1_ne]
      -- Step D: Restrict to `V' = ker u1` and `W' = {B in W | u1 (B v1) = 0}`
      let V' : Submodule ℂ V := LinearMap.ker u1
      have hu1_surj : Function.Surjective u1 := fun c => ⟨c • v1, by simp [hu1_v1]⟩
      have hdimV' : Module.finrank ℂ V' = n := by
        have hrn := LinearMap.finrank_range_add_finrank_ker u1
        rw [LinearMap.range_eq_top.mpr hu1_surj, finrank_top, Module.finrank_self, hdimV] at hrn
        change 1 + Module.finrank ℂ V' = n + 1 at hrn
        omega
      let π : V →ₗ[ℂ] V' :=
        { toFun := fun y => ⟨y - u1 y • v1, by
            simp [V', LinearMap.mem_ker, map_sub, map_smul, hu1_v1]⟩
          map_add' := fun y₁ y₂ => by
            apply Subtype.ext
            simp only [Submodule.coe_add, map_add, add_smul]
            abel
          map_smul' := fun c y => by
            apply Subtype.ext
            simp only [SetLike.val_smul, map_smul, RingHom.id_apply, smul_sub, smul_smul,
              smul_eq_mul] }
      have hπ_v1 : π v1 = 0 := by apply Subtype.ext; simp [π, hu1_v1]
      have hπ_mem : ∀ y : V', π y.1 = y := fun y => by
        apply Subtype.ext; have hy : u1 y.1 = 0 := y.2; simp [π, hy]
      let evalW : W →ₗ[ℂ] ℂ :=
        { toFun := fun B => u1 (B.1 v1)
          map_add' := fun B₁ B₂ => by simp [map_add]
          map_smul' := fun c B => by simp [map_smul] }
      have hevalW_surj : Function.Surjective evalW := by
        intro c
        refine ⟨(c * (u1 (B0 v1))⁻¹) • ⟨B0, hB0W⟩, ?_⟩
        simp [evalW, mul_assoc, inv_mul_cancel₀ hu1_B0]
      let W'ker : Submodule ℂ W := LinearMap.ker evalW
      have hdimW'ker : Module.finrank ℂ W'ker = n - 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker evalW
        rw [LinearMap.range_eq_top.mpr hevalW_surj, finrank_top, Module.finrank_self, hdimW] at hrn
        change 1 + Module.finrank ℂ W'ker = n + 1 - 1 at hrn
        omega
      let Φ : W'ker →ₗ[ℂ] Module.End ℂ V' :=
        { toFun := fun B => π.comp (B.1.1.comp V'.subtype)
          map_add' := fun B₁ B₂ => by ext y; simp [map_add]
          map_smul' := fun c B => by ext y; simp [map_smul] }
      have hΦ_trace : ∀ B : W'ker, LinearMap.trace ℂ V' (Φ B) = 0 := by
        intro B
        let bV' : Module.Basis (Fin n) ℂ V' := Module.finBasisOfFinrankEq ℂ V' hdimV'
        let fExt : Fin (n + 1) → V := Fin.cases v1 (fun i => (bV' i).1)
        have hfExt_lin : LinearIndependent ℂ fExt := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [Fin.sum_univ_succ] at hc
          have h0 : c 0 = 0 := by
            have hu := congrArg u1 hc
            simp only [map_add, map_smul, map_sum, fExt, Fin.cases_zero, Fin.cases_succ,
              hu1_v1, smul_eq_mul, mul_one, map_zero] at hu
            have hsum0 : ∑ i : Fin n, c i.succ * u1 (bV' i).1 = 0 :=
              Finset.sum_eq_zero fun i _ => by rw [(bV' i).2, mul_zero]
            rw [hsum0, add_zero] at hu
            exact hu
          rw [h0, zero_smul, zero_add] at hc
          have hsub : ∑ i : Fin n, c i.succ • bV' i = 0 := by
            apply Subtype.ext; simpa [Submodule.coe_sum, fExt] using hc
          have hrest := Fintype.linearIndependent_iff.mp bV'.linearIndependent (fun i => c i.succ) hsub
          exact fun k => Fin.cases h0 hrest k
        have hfExt_span : ⊤ ≤ Submodule.span ℂ (Set.range fExt) := by
          have hcard_eq : Module.finrank ℂ (Submodule.span ℂ (Set.range fExt)) =
              Module.finrank ℂ V := by
            rw [finrank_span_eq_card hfExt_lin, Fintype.card_fin, hdimV]
          exact le_of_eq (Submodule.eq_top_of_finrank_eq hcard_eq).symm
        let bExt : Module.Basis (Fin (n + 1)) ℂ V := Module.Basis.mk hfExt_lin hfExt_span
        have hbExt_0 : ∀ y : V, bExt.repr y 0 = u1 y := by
          intro y
          have hu := congrArg u1 (bExt.sum_repr y)
          rw [Fin.sum_univ_succ] at hu
          simp only [map_add, map_smul, map_sum, bExt, Module.Basis.coe_mk, fExt,
            Fin.cases_zero, Fin.cases_succ, hu1_v1, smul_eq_mul, mul_one] at hu
          have hsum0 : ∑ i : Fin n, (bExt.repr y i.succ) * u1 (bV' i).1 = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [(bV' i).2, mul_zero]
          rw [hsum0, add_zero] at hu
          exact hu
        have hbExt_succ : ∀ (y : V) (i : Fin n), bExt.repr y i.succ = bV'.repr (π y) i := by
          intro y i
          have hdecomp : π y = ∑ j : Fin n, bExt.repr y j.succ • bV' j := by
            have hπy := congrArg π (bExt.sum_repr y)
            rw [Fin.sum_univ_succ] at hπy
            simp only [map_add, map_smul, map_sum, bExt, Module.Basis.coe_mk, fExt,
              Fin.cases_zero, Fin.cases_succ, hπ_v1, smul_zero, zero_add, hπ_mem] at hπy
            exact hπy.symm
          rw [hdecomp, map_sum]
          simp [bV'.repr_self, Finsupp.single_apply]
        have htrV : LinearMap.trace ℂ V B.1.1 = 0 := hW_tr B.1.1 B.1.2
        rw [LinearMap.trace_eq_matrix_trace ℂ bExt] at htrV
        rw [LinearMap.trace_eq_matrix_trace ℂ bV']
        change ∑ k : Fin (n + 1), LinearMap.toMatrix bExt bExt B.1.1 k k = 0 at htrV
        change ∑ i : Fin n, LinearMap.toMatrix bV' bV' (Φ B) i i = 0
        rw [Fin.sum_univ_succ] at htrV
        have h0_term : LinearMap.toMatrix bExt bExt B.1.1 0 0 = 0 := by
          rw [LinearMap.toMatrix_apply]
          have : bExt 0 = v1 := by simp [bExt, fExt]
          rw [this, hbExt_0]
          exact B.2
        have hsucc_eq : ∀ i : Fin n,
            LinearMap.toMatrix bExt bExt B.1.1 i.succ i.succ =
            LinearMap.toMatrix bV' bV' (Φ B) i i := by
          intro i
          rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
          have : bExt i.succ = (bV' i).1 := by simp [bExt, fExt]
          rw [this, hbExt_succ]
          rfl
        simp only [h0_term, zero_add, hsucc_eq] at htrV
        exact htrV
      have hΦ_inj : Function.Injective Φ := by
        rw [injective_iff_map_eq_zero]
        intro B hB
        have hmap : ∀ y : V, f i_u y = 0 → B.1.1 y ∈ spanV1 := by
          intro y hfy
          have hyV' : y ∈ V' := (hu1_ker y).mpr hfy
          have h0 : Φ B ⟨y, hyV'⟩ = 0 := by
            have := congrArg (fun g : Module.End ℂ V' => g ⟨y, hyV'⟩) hB
            simpa using this
          have hsub : B.1.1 y - u1 (B.1.1 y) • v1 = 0 := congrArg Subtype.val h0
          rw [sub_eq_zero.mp hsub]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v1))
        have hB0 : B.1.1 = 0 := hu_inj B.1.1 B.1.2 hmap
        exact Subtype.ext (Subtype.ext hB0)
      let W' : Submodule ℂ (Module.End ℂ V') := LinearMap.range Φ
      have hW'_tr : ∀ C ∈ W', LinearMap.trace ℂ V' C = 0 := by
        rintro _ ⟨B, rfl⟩; exact hΦ_trace B
      have hdimW' : Module.finrank ℂ W' = n - 1 := by
        rw [LinearMap.finrank_range_of_inj hΦ_inj, hdimW'ker]
      -- Step E: Apply IH to `(V', W')` and prepend `v1`
      obtain ⟨b', hb'_inj⟩ := ih hn_ge2 V' hdimV' W' hW'_tr hdimW'
      let fTot : Fin (n + 1) → V := Fin.cases v1 (fun i => (b' i).1)
      have hfTot_lin : LinearIndependent ℂ fTot := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_succ] at hc
        have h0 : c 0 = 0 := by
          have hu := congrArg u1 hc
          simp only [map_add, map_smul, map_sum, fTot, Fin.cases_zero, Fin.cases_succ,
            hu1_v1, smul_eq_mul, mul_one, map_zero] at hu
          have hsum0 : ∑ i : Fin n, c i.succ * u1 (b' i).1 = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [(b' i).2, mul_zero]
          rw [hsum0, add_zero] at hu
          exact hu
        rw [h0, zero_smul, zero_add] at hc
        have hsub : ∑ i : Fin n, c i.succ • b' i = 0 := by
          apply Subtype.ext; simpa [Submodule.coe_sum, fTot] using hc
        have hrest := Fintype.linearIndependent_iff.mp b'.linearIndependent (fun i => c i.succ) hsub
        exact fun k => Fin.cases h0 hrest k
      have hfTot_span : ⊤ ≤ Submodule.span ℂ (Set.range fTot) := by
        have hcard_eq : Module.finrank ℂ (Submodule.span ℂ (Set.range fTot)) =
            Module.finrank ℂ V := by
          rw [finrank_span_eq_card hfTot_lin, Fintype.card_fin, hdimV]
        exact le_of_eq (Submodule.eq_top_of_finrank_eq hcard_eq).symm
      let b : Module.Basis (Fin (n + 1)) ℂ V := Module.Basis.mk hfTot_lin hfTot_span
      have hb_0 : ∀ y : V, b.repr y 0 = u1 y := by
        intro y
        have hu := congrArg u1 (b.sum_repr y)
        rw [Fin.sum_univ_succ] at hu
        simp only [map_add, map_smul, map_sum, b, Module.Basis.coe_mk, fTot,
          Fin.cases_zero, Fin.cases_succ, hu1_v1, smul_eq_mul, mul_one] at hu
        have hsum0 : ∑ i : Fin n, (b.repr y i.succ) * u1 (b' i).1 = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [(b' i).2, mul_zero]
        rw [hsum0, add_zero] at hu
        exact hu
      have hb_succ : ∀ (y : V) (i : Fin n), b.repr y i.succ = b'.repr (π y) i := by
        intro y i
        have hdecomp : π y = ∑ j : Fin n, b.repr y j.succ • b' j := by
          have hπy := congrArg π (b.sum_repr y)
          rw [Fin.sum_univ_succ] at hπy
          simp only [map_add, map_smul, map_sum, b, Module.Basis.coe_mk, fTot,
            Fin.cases_zero, Fin.cases_succ, hπ_v1, smul_zero, zero_add, hπ_mem] at hπy
          exact hπy.symm
        rw [hdecomp, map_sum]
        simp [b'.repr_self, Finsupp.single_apply]
      refine ⟨b, fun B hBW hBdiag => ?_⟩
      have hB_ker : u1 (B v1) = 0 := by
        have h0 := hBdiag 0
        have hb0_eq : b 0 = v1 := by simp [b, fTot]
        rwa [hb0_eq, hb_0] at h0
      let B' : W'ker := ⟨⟨B, hBW⟩, hB_ker⟩
      have hΦB_diag : ∀ i : Fin n, b'.repr (Φ B' (b' i)) i = 0 := by
        intro i
        have hi := hBdiag i.succ
        have hbi : b i.succ = (b' i).1 := by simp [b, fTot]
        rw [hbi, hb_succ] at hi
        exact hi
      have hΦB_zero : Φ B' = 0 := hb'_inj (Φ B') ⟨B', rfl⟩ hΦB_diag
      have hB'_zero : B' = 0 := hΦ_inj (by rw [hΦB_zero, map_zero])
      exact congrArg (fun z : W'ker => z.1.1) hB'_zero

/-- `finrank ℂ (sl n) = n^2 - 1` for `n ≥ 1`. -/
private lemma finrank_sl (n : ℕ) (hn : 1 ≤ n) : Module.finrank ℂ (sl n) = n ^ 2 - 1 := by
  have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin n) ℂ ℂ) := by
    intro c
    let i0 : Fin n := ⟨0, by omega⟩
    refine ⟨Matrix.single i0 i0 c, ?_⟩
    simp [Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag, Matrix.single]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hrn
  change 1 + Module.finrank ℂ (sl n) = n * n at hrn
  have hsq : n ^ 2 = n * n := sq n
  omega

/-- Any subspace `W` of dimension `≥ k` contains a subspace of dimension `k`. -/
private lemma exists_subspace_of_le_finrank {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (W : Submodule ℂ E) (k : ℕ) (hk : k ≤ Module.finrank ℂ W) :
    ∃ W0 : Submodule ℂ E, W0 ≤ W ∧ Module.finrank ℂ W0 = k := by
  let b := Module.finBasis ℂ W
  let emb : Fin k ↪ Fin (Module.finrank ℂ W) :=
    ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hk⟩, fun i j h =>
      Fin.ext (congrArg (Fin.val : Fin (Module.finrank ℂ W) → ℕ) h)⟩
  let f : Fin k → W := fun i => b (emb i)
  have hf_linW : LinearIndependent ℂ f := b.linearIndependent.comp emb emb.injective
  have hf_linE : LinearIndependent ℂ (fun i => (f i : E)) :=
    hf_linW.map' W.subtype W.ker_subtype
  refine ⟨Submodule.span ℂ (Set.range (fun i => (f i : E))), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (f i).2
  · rw [finrank_span_eq_card hf_linE, Fintype.card_fin]

/-- Extract an `(n - 1)`-dimensional subspace `W0 ≤ End_C(C^n)` of traceless endomorphisms
whose matrices are orthogonal to `U` under the trace pairing. -/
private lemma exists_perp_end_subspace {n : ℕ} (hn : 2 ≤ n) (U : Submodule ℂ (sl n))
    (hU : Module.finrank ℂ U ≤ n ^ 2 - n) :
    ∃ W0 : Submodule ℂ (Module.End ℂ (Fin n → ℂ)),
      Module.finrank ℂ W0 = n - 1 ∧
      (∀ f ∈ W0, LinearMap.trace ℂ (Fin n → ℂ) f = 0) ∧
      (∀ f ∈ W0, ∀ A ∈ U, (LinearMap.toMatrix' f * A.1).trace = 0) := by
  have hfin_sl : Module.finrank ℂ (sl n) = n ^ 2 - 1 := finrank_sl n (by omega)
  haveI : Module.Free ℂ U := Module.Free.of_divisionRing ℂ U
  let bU := Module.finBasis ℂ U
  let pairMap : sl n →ₗ[ℂ] (Fin (Module.finrank ℂ U) → ℂ) :=
    { toFun := fun B i => (B.1 * (bU i).1.1).trace
      map_add' := fun B₁ B₂ => by
        ext i
        show ((B₁.1 + B₂.1) * (bU i).1.1).trace =
          (B₁.1 * (bU i).1.1).trace + (B₂.1 * (bU i).1.1).trace
        rw [add_mul, Matrix.trace_add]
      map_smul' := fun c B => by
        ext i
        show ((c • B.1) * (bU i).1.1).trace = c • (B.1 * (bU i).1.1).trace
        rw [Matrix.smul_mul, Matrix.trace_smul] }
  let Wperp : Submodule ℂ (sl n) := LinearMap.ker pairMap
  have hdimWperp : n - 1 ≤ Module.finrank ℂ Wperp := by
    have hrn := LinearMap.finrank_range_add_finrank_ker pairMap
    have hrng_le : Module.finrank ℂ (LinearMap.range pairMap) ≤ Module.finrank ℂ U := by
      calc Module.finrank ℂ (LinearMap.range pairMap)
          ≤ Module.finrank ℂ (Fin (Module.finrank ℂ U) → ℂ) := Submodule.finrank_le _
        _ = Module.finrank ℂ U := by rw [Module.finrank_pi, Fintype.card_fin]
    rw [hfin_sl] at hrn
    change Module.finrank ℂ (LinearMap.range pairMap) + Module.finrank ℂ Wperp = n ^ 2 - 1 at hrn
    have hsq : n ≤ n ^ 2 := by nlinarith
    omega
  obtain ⟨W_mat, hW_le, hdimW_mat⟩ := exists_subspace_of_le_finrank Wperp (n - 1) hdimWperp
  let toEnd : sl n →ₗ[ℂ] Module.End ℂ (Fin n → ℂ) :=
    Matrix.toLin'.toLinearMap.comp (sl n).subtype
  have htoEnd_inj : Function.Injective toEnd :=
    Matrix.toLin'.injective.comp Subtype.val_injective
  let W0 : Submodule ℂ (Module.End ℂ (Fin n → ℂ)) := W_mat.map toEnd
  refine ⟨W0, ?_, ?_, ?_⟩
  · have hcomp_inj : Function.Injective (toEnd.comp W_mat.subtype) :=
      htoEnd_inj.comp Subtype.val_injective
    have hrng : LinearMap.range (toEnd.comp W_mat.subtype) = W0 := by
      ext f; simp [W0]
    rw [← hrng, LinearMap.finrank_range_of_inj hcomp_inj, hdimW_mat]
  · rintro _ ⟨B, _, rfl⟩
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n))]
    change (LinearMap.toMatrix' (Matrix.toLin' B.1)).trace = 0
    rw [LinearMap.toMatrix'_toLin']
    exact B.2
  · rintro _ ⟨B, hBW, rfl⟩ A hAU
    change (LinearMap.toMatrix' (Matrix.toLin' B.1) * A.1).trace = 0
    rw [LinearMap.toMatrix'_toLin']
    have hBi : ∀ i : Fin (Module.finrank ℂ U), (B.1 * (bU i).1.1).trace = 0 := fun i =>
      congrFun (LinearMap.mem_ker.mp (hW_le hBW)) i
    have hA_repr : (⟨A, hAU⟩ : U) = ∑ i : Fin (Module.finrank ℂ U), bU.repr ⟨A, hAU⟩ i • bU i :=
      (bU.sum_repr ⟨A, hAU⟩).symm
    have hA_val : A.1 = ∑ i : Fin (Module.finrank ℂ U), bU.repr ⟨A, hAU⟩ i • (bU i).1.1 := by
      have h1 := congrArg (fun x : U => x.1.1) hA_repr
      simp only [Submodule.coe_sum, SetLike.val_smul] at h1
      exact h1
    rw [hA_val, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, hBi i, smul_zero]

/-- Given a basis `b` of `ℂ^n` for which the diagonal-entry map is injective on an
`(n - 1)`-dimensional traceless subspace `W0 ≤ End_C(C^n)`, construct `g ∈ SL_n(C)`
such that `f ↦ diag(g⁻¹ * toMatrix' f * g)` surjects onto `{v : Fin n → ℂ | ∑ i, v i = 0}`. -/
private lemma exists_sl_diag_surj {n : ℕ} (hn : 2 ≤ n)
    (W0 : Submodule ℂ (Module.End ℂ (Fin n → ℂ)))
    (hdimW0 : Module.finrank ℂ W0 = n - 1)
    (hW0_tr : ∀ f ∈ W0, LinearMap.trace ℂ (Fin n → ℂ) f = 0)
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (hb_inj : ∀ f ∈ W0, (∀ i : Fin n, b.repr (f (b i)) i = 0) → f = 0) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) ℂ,
      ∀ v : Fin n → ℂ, (∑ i : Fin n, v i) = 0 →
        ∃ f ∈ W0, ∀ i : Fin n, ((g⁻¹).1 * LinearMap.toMatrix' f * g.1) i i = v i := by
  let P : Matrix (Fin n) (Fin n) ℂ := (Pi.basisFun ℂ (Fin n)).toMatrix b
  let Pinv : Matrix (Fin n) (Fin n) ℂ := b.toMatrix (Pi.basisFun ℂ (Fin n))
  have hPPinv : P * Pinv = 1 := (Pi.basisFun ℂ (Fin n)).toMatrix_mul_toMatrix_flip b
  have hdetP_ne : P.det ≠ 0 := by
    intro h0
    have h1 : (P * Pinv).det = 1 := by rw [hPPinv, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq P.det (by omega : 0 < n)
  have hc_ne : c ≠ 0 := by
    intro hc0; rw [hc0, zero_pow (by omega : n ≠ 0)] at hc; exact hdetP_ne hc.symm
  let gMat : Matrix (Fin n) (Fin n) ℂ := c⁻¹ • P
  have hgdet : gMat.det = 1 := by
    simp only [gMat, Matrix.det_smul, Fintype.card_fin, inv_pow, hc]
    exact inv_mul_cancel₀ hdetP_ne
  let g : Matrix.SpecialLinearGroup (Fin n) ℂ := ⟨gMat, hgdet⟩
  have hmul_ginv_g : (g⁻¹).1 * g.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hmul_g_ginv : g.1 * (g⁻¹).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hginv : (g⁻¹).1 = c • Pinv := by
    have hmul : g.1 * (c • Pinv) = 1 := by
      show (c⁻¹ • P) * (c • Pinv) = 1
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul, hPPinv]
    calc (g⁻¹).1 = (g⁻¹).1 * 1 := (Matrix.mul_one _).symm
      _ = (g⁻¹).1 * (g.1 * (c • Pinv)) := by rw [hmul]
      _ = ((g⁻¹).1 * g.1) * (c • Pinv) := (Matrix.mul_assoc _ _ _).symm
      _ = c • Pinv := by rw [hmul_ginv_g, Matrix.one_mul]
  let sumZero : Submodule ℂ (Fin n → ℂ) :=
    LinearMap.ker (Fintype.linearCombination ℂ (fun _ : Fin n => (1 : ℂ)))
  have hdim_sumZero : Module.finrank ℂ sumZero = n - 1 := by
    let L : (Fin n → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ (fun _ : Fin n => (1 : ℂ))
    have hLsurj : Function.Surjective L := by
      intro a
      let i0 : Fin n := ⟨0, by omega⟩
      refine ⟨Pi.single i0 a, ?_⟩
      simp [L, Fintype.linearCombination_apply, Pi.single_apply]
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hLsurj, finrank_top, Module.finrank_self,
        Module.finrank_pi, Fintype.card_fin] at hrn
    change 1 + Module.finrank ℂ sumZero = n at hrn
    omega
  let diagMap : W0 →ₗ[ℂ] sumZero :=
    { toFun := fun f => ⟨fun i => ((g⁻¹).1 * LinearMap.toMatrix' f.1 * g.1) i i, by
        rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
        simp only [smul_eq_mul, mul_one]
        have htr : ((g⁻¹).1 * LinearMap.toMatrix' f.1 * g.1).trace = 0 := by
          rw [Matrix.trace_mul_cycle, hmul_g_ginv, Matrix.one_mul]
          have hf := hW0_tr f.1 f.2
          rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n))] at hf
          exact hf
        exact htr⟩
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext; ext i
        show ((g⁻¹).1 * LinearMap.toMatrix' (f₁.1 + f₂.1) * g.1) i i = _
        rw [map_add, mul_add, add_mul]; rfl
      map_smul' := fun α f => by
        apply Subtype.ext; ext i
        show ((g⁻¹).1 * LinearMap.toMatrix' (α • f.1) * g.1) i i =
          α * ((g⁻¹).1 * LinearMap.toMatrix' f.1 * g.1) i i
        rw [map_smul, Matrix.mul_smul (g⁻¹).1 α (LinearMap.toMatrix' f.1),
            Matrix.smul_mul α ((g⁻¹).1 * LinearMap.toMatrix' f.1) g.1,
            Matrix.smul_apply, smul_eq_mul] }
  have hdiag_inj : Function.Injective diagMap := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hf_diag : ∀ i : Fin n, b.repr (f.1 (b i)) i = 0 := by
      intro i
      have hi : ((g⁻¹).1 * LinearMap.toMatrix' f.1 * g.1) i i = 0 :=
        congrFun (congrArg Subtype.val hf) i
      have hconj : (g⁻¹).1 * LinearMap.toMatrix' f.1 * g.1 =
          Pinv * LinearMap.toMatrix' f.1 * P := by
        rw [hginv]
        show (c • Pinv) * LinearMap.toMatrix' f.1 * (c⁻¹ • P) = Pinv * LinearMap.toMatrix' f.1 * P
        rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            mul_inv_cancel₀ hc_ne, one_smul]
      rw [hconj] at hi
      have hmat : LinearMap.toMatrix b b f.1 = Pinv * LinearMap.toMatrix' f.1 * P := by
        have h1 := LinearMap.toMatrix_comp b (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n))
          (LinearMap.id : Module.End ℂ (Fin n → ℂ)) f.1
        have h2 := LinearMap.toMatrix_comp b (Pi.basisFun ℂ (Fin n)) b
          (f.1.comp LinearMap.id) (LinearMap.id : Module.End ℂ (Fin n → ℂ))
        have hid1 : LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) b
            (LinearMap.id : Module.End ℂ (Fin n → ℂ)) = Pinv :=
          LinearMap.toMatrix_id_eq_basis_toMatrix (Pi.basisFun ℂ (Fin n)) b
        have hid2 : LinearMap.toMatrix b (Pi.basisFun ℂ (Fin n))
            (LinearMap.id : Module.End ℂ (Fin n → ℂ)) = P :=
          LinearMap.toMatrix_id_eq_basis_toMatrix b (Pi.basisFun ℂ (Fin n))
        have hcomp : LinearMap.toMatrix b b f.1 =
            LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) b
              (LinearMap.id : Module.End ℂ (Fin n → ℂ)) *
            LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) f.1 *
            LinearMap.toMatrix b (Pi.basisFun ℂ (Fin n))
              (LinearMap.id : Module.End ℂ (Fin n → ℂ)) := by
          rw [← LinearMap.toMatrix_comp (v₁ := Pi.basisFun ℂ (Fin n))
                (v₂ := Pi.basisFun ℂ (Fin n)) (v₃ := b),
              ← LinearMap.toMatrix_comp (v₁ := b) (v₂ := Pi.basisFun ℂ (Fin n)) (v₃ := b)]
          simp
        rw [hcomp, hid1, hid2]
        rfl
      have hentry : b.repr (f.1 (b i)) i = (Pinv * LinearMap.toMatrix' f.1 * P) i i := by
        rw [← hmat, LinearMap.toMatrix_apply]
      rw [hentry, hi]
    exact Subtype.ext (hb_inj f.1 f.2 hf_diag)
  have hdiag_surj : Function.Surjective diagMap := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hdiag_inj, hdimW0, hdim_sumZero]
  refine ⟨g, fun v hv => ?_⟩
  have hv_mem : v ∈ sumZero := by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    simpa [smul_eq_mul, mul_one] using hv
  obtain ⟨f, hfv⟩ := hdiag_surj ⟨v, hv_mem⟩
  exact ⟨f.1, f.2, fun i => congrFun (congrArg Subtype.val hfv) i⟩

/-- A traceless diagonal matrix orthogonal to every zero-sum vector is zero. -/
private lemma diag_sl_eq_zero_of_orth {n : ℕ} (hn : 2 ≤ n) (D : sl n)
    (hDdiag : ∀ i j : Fin n, i ≠ j → D.1 i j = 0)
    (hD_orth : ∀ v : Fin n → ℂ, (∑ i : Fin n, v i) = 0 → ∑ i : Fin n, v i * D.1 i i = 0) :
    D.1 = 0 := by
  have hD_eq : ∀ i j : Fin n, D.1 i i = D.1 j j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · let v : Fin n → ℂ := Pi.single i 1 - Pi.single j 1
      have hv0 : ∑ k : Fin n, v k = 0 := by
        simp [v, Finset.sum_sub_distrib, Pi.single_apply]
      have h0 := hD_orth v hv0
      have hcalc : ∑ k : Fin n, v k * D.1 k k = D.1 i i - D.1 j j := by
        simp only [v, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hcalc, sub_eq_zero] at h0
      exact h0
  let i0 : Fin n := ⟨0, by omega⟩
  have hDi0 : D.1 i0 i0 = 0 := by
    have htrD : D.1.trace = 0 := D.2
    have hsum : D.1.trace = (n : ℂ) * D.1 i0 i0 := by
      change ∑ i : Fin n, D.1 i i = (n : ℂ) * D.1 i0 i0
      calc ∑ i : Fin n, D.1 i i = ∑ _i : Fin n, D.1 i0 i0 :=
              Finset.sum_congr rfl fun i _ => hD_eq i i0
        _ = (n : ℂ) * D.1 i0 i0 := by simp
    rw [hsum] at htrD
    exact (mul_eq_zero.mp htrD).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  ext i j
  by_cases hij : i = j
  · subst hij; rw [hD_eq i i0, hDi0]; rfl
  · rw [hDdiag i j hij]; rfl

end OMA.S_mo_481910_Proof

theorem OMA.solution : type_of% @OMA.S_mo_481910.main := by
  intro n hn
  have hfin_sl : Module.finrank ℂ (OMA.S_mo_481910.sl n) = n ^ 2 - 1 :=
    OMA.S_mo_481910_Proof.finrank_sl n (by omega)
  constructor
  · -- Part 1: Every subspace U <= sl n with finrank U <= n^2 - n avoids some conjCartan g
    intro U hU
    obtain ⟨W0, hdimW0, hW0_tr, hW0_orth⟩ :=
      OMA.S_mo_481910_Proof.exists_perp_end_subspace hn U hU
    have hdimFn : Module.finrank ℂ (Fin n → ℂ) = n := by
      rw [Module.finrank_pi, Fintype.card_fin]
    obtain ⟨b, hb_inj⟩ :=
      OMA.S_mo_481910_Proof.exists_basis_diag_injective n hn (Fin n → ℂ) hdimFn W0 hW0_tr hdimW0
    obtain ⟨g, hsurj⟩ :=
      OMA.S_mo_481910_Proof.exists_sl_diag_surj hn W0 hdimW0 hW0_tr b hb_inj
    refine ⟨g, ?_⟩
    rw [eq_bot_iff]
    rintro A ⟨hAU, ⟨D, hDdiag, hAeq⟩⟩
    rw [Submodule.mem_bot]
    have hD0 : D.1 = 0 := OMA.S_mo_481910_Proof.diag_sl_eq_zero_of_orth hn D hDdiag fun v hv => by
      obtain ⟨f, hfW0, hfv⟩ := hsurj v hv
      have htr0 : (LinearMap.toMatrix' f * A.1).trace = 0 := hW0_orth f hfW0 A hAU
      have htr_eq : (LinearMap.toMatrix' f * A.1).trace =
          ∑ i : Fin n, ((g⁻¹).1 * LinearMap.toMatrix' f * g.1) i i * D.1 i i := by
        rw [hAeq]
        have hcyc : (LinearMap.toMatrix' f * (g.1 * D.1 * (g⁻¹).1)).trace =
            ((g⁻¹).1 * LinearMap.toMatrix' f * g.1 * D.1).trace := by
          calc (LinearMap.toMatrix' f * (g.1 * D.1 * (g⁻¹).1)).trace
              = ((LinearMap.toMatrix' f * g.1 * D.1) * (g⁻¹).1).trace := by
                  simp only [Matrix.mul_assoc]
            _ = ((g⁻¹).1 * (LinearMap.toMatrix' f * g.1 * D.1)).trace :=
                  Matrix.trace_mul_comm _ _
            _ = ((g⁻¹).1 * LinearMap.toMatrix' f * g.1 * D.1).trace := by
                  simp only [Matrix.mul_assoc]
        rw [hcyc]
        change ∑ i : Fin n, ((g⁻¹).1 * LinearMap.toMatrix' f * g.1 * D.1) i i = _
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · intro j _ hji; rw [hDdiag j i hji, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [htr_eq] at htr0
      simpa only [hfv] using htr0
    apply Subtype.ext
    rw [hAeq, hD0, Matrix.mul_zero, Matrix.zero_mul]; rfl
  · -- Part 2: Optimality — any subspace U with finrank U > n^2 - n intersects every (n - 1)-dim t
    intro U hU t ht hbot
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U t
    rw [hbot, finrank_bot, add_zero] at hgrass
    have hle : Module.finrank ℂ (U ⊔ t : Submodule ℂ (OMA.S_mo_481910.sl n)) ≤
        Module.finrank ℂ (OMA.S_mo_481910.sl n) := Submodule.finrank_le _
    rw [hgrass, ht, hfin_sl] at hle
    have hsq : n ≤ n ^ 2 := by nlinarith
    omega
