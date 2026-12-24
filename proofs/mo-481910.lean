import OMAStatements.S_mo_481910
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace

open OMA.S_mo_481910

namespace OMA.P_mo_481910

-- Avoiding 2 proper submodules over any field
lemma exists_not_mem_union_two {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S₁ S₂ : Submodule ℂ V) (h₁ : S₁ ≠ ⊤) (h₂ : S₂ ≠ ⊤) :
    ∃ x : V, x ∉ S₁ ∧ x ∉ S₂ := by
  have h1' : ∃ a : V, a ∉ S₁ := by
    by_contra h
    push_neg at h
    exact h₁ (eq_top_iff.mpr fun x _ => h x)
  have h2' : ∃ b : V, b ∉ S₂ := by
    by_contra h
    push_neg at h
    exact h₂ (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨a, ha⟩ := h1'
  obtain ⟨b, hb⟩ := h2'
  by_cases ha2 : a ∉ S₂
  · exact ⟨a, ha, ha2⟩
  · push_neg at ha2
    by_cases hb1 : b ∉ S₁
    · exact ⟨b, hb1, hb⟩
    · push_neg at hb1
      refine ⟨a + b, ?_, ?_⟩
      · intro h
        have : a = (a + b) - b := by abel
        rw [this] at ha
        exact ha (S₁.sub_mem h hb1)
      · intro h
        have : b = (a + b) - a := by abel
        rw [this] at hb
        exact hb (S₂.sub_mem h ha2)

-- Avoiding 3 proper submodules over ℂ
lemma exists_not_mem_union_three {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S₁ S₂ S₃ : Submodule ℂ V) (h₁ : S₁ ≠ ⊤) (h₂ : S₂ ≠ ⊤) (h₃ : S₃ ≠ ⊤) :
    ∃ x : V, x ∉ S₁ ∧ x ∉ S₂ ∧ x ∉ S₃ := by
  obtain ⟨a, ha1, ha2⟩ := exists_not_mem_union_two S₁ S₂ h₁ h₂
  by_cases ha3 : a ∉ S₃
  · exact ⟨a, ha1, ha2, ha3⟩
  · push_neg at ha3
    have h3' : ∃ b : V, b ∉ S₃ := by
      by_contra h
      push_neg at h
      exact h₃ (eq_top_iff.mpr fun x _ => h x)
    obtain ⟨b, hb3⟩ := h3'
    have huniq : ∀ (S : Submodule ℂ V), a ∉ S →
        ∀ c₁ c₂ : ℂ, a + c₁ • b ∈ S → a + c₂ • b ∈ S → c₁ = c₂ := by
      intro S haS c₁ c₂ hc1 hc2
      by_contra hne
      have hsub : (c₁ - c₂) • b ∈ S := by
        have : (c₁ - c₂) • b = (a + c₁ • b) - (a + c₂ • b) := by
          rw [sub_smul]
          abel
        rw [this]
        exact S.sub_mem hc1 hc2
      have hbS : b ∈ S := by
        have hne' : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
        have : b = (c₁ - c₂)⁻¹ • ((c₁ - c₂) • b) := by
          rw [smul_smul, inv_mul_cancel₀ hne', one_smul]
        rw [this]
        exact S.smul_mem _ hsub
      have : a = (a + c₁ • b) - c₁ • b := by abel
      rw [this] at haS
      exact haS (S.sub_mem hc1 (S.smul_mem c₁ hbS))
    have hnot3 : ∀ c : ℂ, c ≠ 0 → a + c • b ∉ S₃ := by
      intro c hc hmem
      have hcb : c • b ∈ S₃ := by
        have : c • b = (a + c • b) - a := by abel
        rw [this]
        exact S₃.sub_mem hmem ha3
      have : b = c⁻¹ • (c • b) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [this] at hb3
      exact hb3 (S₃.smul_mem _ hcb)
    by_cases h11 : a + (1 : ℂ) • b ∉ S₁ ∧ a + (1 : ℂ) • b ∉ S₂
    · exact ⟨a + (1 : ℂ) • b, h11.1, h11.2, hnot3 1 one_ne_zero⟩
    · by_cases h22 : a + (2 : ℂ) • b ∉ S₁ ∧ a + (2 : ℂ) • b ∉ S₂
      · exact ⟨a + (2 : ℂ) • b, h22.1, h22.2, hnot3 2 (by norm_num)⟩
      · refine ⟨a + (3 : ℂ) • b, ?_, ?_, hnot3 3 (by norm_num)⟩
        · intro h31
          have h1not1 : a + (1 : ℂ) • b ∉ S₁ := by
            intro h
            have := huniq S₁ ha1 1 3 h h31
            norm_num at this
          have h2not1 : a + (2 : ℂ) • b ∉ S₁ := by
            intro h
            have := huniq S₁ ha1 2 3 h h31
            norm_num at this
          have h1in2 : a + (1 : ℂ) • b ∈ S₂ := by
            by_contra h
            exact h11 ⟨h1not1, h⟩
          have h2in2 : a + (2 : ℂ) • b ∈ S₂ := by
            by_contra h
            exact h22 ⟨h2not1, h⟩
          have := huniq S₂ ha2 1 2 h1in2 h2in2
          norm_num at this
        · intro h32
          have h1not2 : a + (1 : ℂ) • b ∉ S₂ := by
            intro h
            have := huniq S₂ ha2 1 3 h h32
            norm_num at this
          have h2not2 : a + (2 : ℂ) • b ∉ S₂ := by
            intro h
            have := huniq S₂ ha2 2 3 h h32
            norm_num at this
          have h1in1 : a + (1 : ℂ) • b ∈ S₁ := by
            by_contra h
            exact h11 ⟨h, h1not2⟩
          have h2in1 : a + (2 : ℂ) • b ∈ S₁ := by
            by_contra h
            exact h22 ⟨h, h2not2⟩
          have := huniq S₁ ha1 1 2 h1in1 h2in1
          norm_num at this

-- Projection onto ker w along v where w v = 1
def projKer {V : Type*} [AddCommGroup V] [Module ℂ V]
    (w : Module.Dual ℂ V) (v : V) (hwv : w v = 1) : V →ₗ[ℂ] LinearMap.ker w where
  toFun x := ⟨x - w x • v, by
    rw [LinearMap.mem_ker, map_sub, map_smul, hwv, smul_eq_mul, mul_one, sub_self]⟩
  map_add' x y := by
    ext
    simp [add_smul]
    abel
  map_smul' c x := by
    ext
    simp [smul_sub, smul_smul]

-- Restriction/projection of an endomorphism to ker w
def restrictEnd {V : Type*} [AddCommGroup V] [Module ℂ V]
    (w : Module.Dual ℂ V) (v : V) (hwv : w v = 1) :
    (V →ₗ[ℂ] V) →ₗ[ℂ] (LinearMap.ker w →ₗ[ℂ] LinearMap.ker w) where
  toFun A := (projKer w v hwv).comp (A.comp (LinearMap.ker w).subtype)
  map_add' A B := by
    ext h
    simp [projKer, add_smul]
    abel
  map_smul' c A := by
    ext h
    simp [projKer, smul_sub, smul_smul]

-- Extending a basis of ker w by v (with w v = 1)
lemma exists_extendBasis {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (w : Module.Dual ℂ V) (v : V) (hwv : w v = 1)
    (bH : Module.Basis (Fin n) ℂ (LinearMap.ker w)) :
    ∃ b : Module.Basis (Fin (n + 1)) ℂ V,
      (∀ i : Fin n, b (Fin.castSucc i) = (bH i : V)) ∧
      b (Fin.last n) = v ∧
      (∀ x : V, ∀ i : Fin n, b.repr x (Fin.castSucc i) = bH.repr (projKer w v hwv x) i) ∧
      (∀ x : V, b.repr x (Fin.last n) = w x) := by
  let e : V ≃ₗ[ℂ] (LinearMap.ker w × ℂ) :=
    { toFun := fun x => (projKer w v hwv x, w x)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp
      invFun := fun p => (p.1 : V) + p.2 • v
      left_inv := fun x => by
        change (x - w x • v) + w x • v = x
        abel
      right_inv := fun ⟨⟨h, hh⟩, c⟩ => by
        ext
        · change (h + c • v) - w (h + c • v) • v = h
          rw [map_add, map_smul, LinearMap.mem_ker.mp hh, hwv, smul_eq_mul, mul_one, zero_add]
          abel
        · change w (h + c • v) = c
          rw [map_add, map_smul, LinearMap.mem_ker.mp hh, hwv, smul_eq_mul, mul_one, zero_add] }
  let bProd : Module.Basis (Fin n ⊕ Fin 1) ℂ (LinearMap.ker w × ℂ) :=
    bH.prod (Module.Basis.singleton (Fin 1) ℂ)
  let b : Module.Basis (Fin (n + 1)) ℂ V :=
    (bProd.map e.symm).reindex finSumFinEquiv
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro i
    have h1 : finSumFinEquiv (Sum.inl i) = Fin.castSucc i := by
      ext
      simp [finSumFinEquiv_apply_left]
    rw [← h1]
    simp [b, bProd, e]
  · have h2 : finSumFinEquiv (Sum.inr (0 : Fin 1)) = Fin.last n := by
      ext
      simp [finSumFinEquiv_apply_right, Fin.last]
    rw [← h2]
    simp [b, bProd, e]
  · intro x i
    have h1 : finSumFinEquiv.symm (Fin.castSucc i) = Sum.inl i := by
      apply finSumFinEquiv.injective
      ext
      simp [finSumFinEquiv_apply_left]
    simp [b, bProd, e, h1]
  · intro x
    have h2 : finSumFinEquiv.symm (Fin.last n) = Sum.inr (0 : Fin 1) := by
      apply finSumFinEquiv.injective
      ext
      simp [finSumFinEquiv_apply_right, Fin.last]
    simp [b, bProd, e, h2]

-- Trace decomposition for restrictEnd
lemma trace_eq_trace_restrictEnd_add {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {n : ℕ}
    (w : Module.Dual ℂ V) (v : V) (hwv : w v = 1)
    (bH : Module.Basis (Fin n) ℂ (LinearMap.ker w)) (A : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V A =
      LinearMap.trace ℂ (LinearMap.ker w) (restrictEnd w v hwv A) + w (A v) := by
  obtain ⟨b, hb_cast, hb_last, hrepr_cast, hrepr_last⟩ := exists_extendBasis w v hwv bH
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ bH]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb_cast i, hrepr_cast]
    rfl
  · rw [hb_last, hrepr_last]

-- Core inductive theorem: coordinate-free version
lemma exists_basis_avoiding_zero_diag :
    ∀ n : ℕ, 1 ≤ n →
    ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n →
      ∀ W : Submodule ℂ (V →ₗ[ℂ] V),
        (∀ A ∈ W, LinearMap.trace ℂ V A = 0) →
        Module.finrank ℂ W = n - 1 →
        ∃ b : Module.Basis (Fin n) ℂ V,
          ∀ A ∈ W, (∀ i : Fin n, b.repr (A (b i)) i = 0) → A = 0 := by
  intro n
  induction n with
  | zero =>
    intro h
    omega
  | succ m ih =>
    intro _ V _ _ _ hdimV W hW_tr hW_dim
    by_cases hm : m = 0
    · subst hm
      have hW_bot : W = ⊥ := Submodule.finrank_eq_zero.mp hW_dim
      refine ⟨Module.finBasisOfFinrankEq ℂ V hdimV, fun A hA _ => ?_⟩
      rw [hW_bot] at hA
      exact hA
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hW_dim' : Module.finrank ℂ W = m := by simpa using hW_dim
      -- Step 1: Pick a nonzero A₀ ∈ W
      have hW_ne_bot : W ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hW_dim'
        omega
      obtain ⟨A₀, hA₀W, hA₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
      -- Step 2: T₁ = span {v | ∃ A ∈ W, A ≠ 0 ∧ ∀ x, A x ∈ ℂ ∙ v} is proper
      let S_vec : Set V := { v : V | ∃ A ∈ W, A ≠ 0 ∧ ∀ x : V, ∃ c : ℂ, A x = c • v }
      let T₁ : Submodule ℂ V := Submodule.span ℂ S_vec
      have hT₁_ne_top : T₁ ≠ ⊤ := by
        intro htop
        obtain ⟨bset, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℂ S_vec
        have hbspan_top : Submodule.span ℂ bset = ⊤ := by rw [hbspan]; exact htop
        let bV : Module.Basis bset ℂ V :=
          Module.Basis.mk hbli (by rw [Subtype.range_coe]; exact le_of_eq hbspan_top.symm)
        have hfin : Finite bset := Module.Finite.finite_basis bV
        letI : Fintype bset := Fintype.ofFinite bset
        have hcard : Fintype.card bset = m + 1 := by
          rw [← Module.finrank_eq_card_basis bV, hdimV]
        have hA_exists : ∀ i : bset, ∃ A : W, (A : V →ₗ[ℂ] V) ≠ 0 ∧
            ∀ x : V, ∃ c : ℂ, (A : V →ₗ[ℂ] V) x = c • (i : V) := by
          intro i
          obtain ⟨A, hAW, hAne, hAx⟩ := hbsub i.2
          exact ⟨⟨A, hAW⟩, hAne, hAx⟩
        choose A_fam hA_ne hA_im using hA_exists
        have hA_li : LinearIndependent ℂ A_fam := by
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          have hzero : ∀ x : V, (∑ j : bset, g j • (A_fam j : V →ₗ[ℂ] V) x) = 0 := by
            intro x
            have h1 := congr_arg (fun (f : W) => (f : V →ₗ[ℂ] V) x) hg
            simpa [LinearMap.sum_apply, LinearMap.smul_apply] using h1
          have hcoef : ∀ x : V, g i • (A_fam i : V →ₗ[ℂ] V) x = 0 := by
            intro x
            choose c hc using fun j => hA_im j x
            have hsum : ∑ j : bset, (g j * c j) • (j : V) = 0 := by
              convert hzero x using 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hc j, smul_smul]
            have hgi := (Fintype.linearIndependent_iff.mp hbli) (fun j => g j * c j) hsum i
            rw [hc i, smul_smul, hgi, zero_smul]
          have hgiA : g i • (A_fam i : V →ₗ[ℂ] V) = 0 := by
            ext x
            exact hcoef x
          rcases smul_eq_zero.mp hgiA with h | h
          · exact h
          · exact absurd h (hA_ne i)
        have hle := hA_li.fintype_card_le_finrank
        omega
      -- Step 3: ker A₀ is proper
      have hker_ne_top : LinearMap.ker A₀ ≠ ⊤ := by
        intro htop
        apply hA₀_ne
        ext x
        have : x ∈ LinearMap.ker A₀ := by rw [htop]; trivial
        exact this
      -- Step 4: Pick v ∉ T₁ ∪ ker A₀
      obtain ⟨v, hvT₁, hvker⟩ := exists_not_mem_union_two T₁ (LinearMap.ker A₀) hT₁_ne_top hker_ne_top
      have hv_ne : v ≠ 0 := by
        intro h
        subst h
        exact hvker (Submodule.zero_mem _)
      have hA₀v_ne : A₀ v ≠ 0 := by
        intro h
        exact hvker h
      -- Step 5: Three proper submodules in Dual ℂ V
      let S₁ : Submodule ℂ (Module.Dual ℂ V) := LinearMap.ker (Module.Dual.eval ℂ V v)
      let S₃ : Submodule ℂ (Module.Dual ℂ V) := LinearMap.ker (Module.Dual.eval ℂ V (A₀ v))
      let S_dual : Set (Module.Dual ℂ V) :=
        { w | ∃ A ∈ W, A ≠ 0 ∧ ∀ x : V, w x = 0 → ∃ c : ℂ, A x = c • v }
      let S₂ : Submodule ℂ (Module.Dual ℂ V) := Submodule.span ℂ S_dual
      have hS₁_ne_top : S₁ ≠ ⊤ := by
        intro htop
        let b0 := Module.finBasis ℂ V
        have hrepr : b0.repr v ≠ 0 := by
          intro h
          exact hv_ne (b0.repr.injective (by rw [h, map_zero]))
        obtain ⟨i, hi⟩ : ∃ i, b0.repr v i ≠ 0 := by
          by_contra h
          push_neg at h
          apply hrepr
          ext i
          exact h i
        have hmem : b0.coord i ∈ S₁ := by rw [htop]; trivial
        exact hi hmem
      have hS₃_ne_top : S₃ ≠ ⊤ := by
        intro htop
        let b0 := Module.finBasis ℂ V
        have hrepr : b0.repr (A₀ v) ≠ 0 := by
          intro h
          exact hA₀v_ne (b0.repr.injective (by rw [h, map_zero]))
        obtain ⟨i, hi⟩ : ∃ i, b0.repr (A₀ v) i ≠ 0 := by
          by_contra h
          push_neg at h
          apply hrepr
          ext i
          exact h i
        have hmem : b0.coord i ∈ S₃ := by rw [htop]; trivial
        exact hi hmem
      have hS₂_ne_top : S₂ ≠ ⊤ := by
        classical
        intro htop
        obtain ⟨bset, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℂ S_dual
        have hbspan_top : Submodule.span ℂ bset = ⊤ := by rw [hbspan]; exact htop
        let bw : Module.Basis bset ℂ (Module.Dual ℂ V) :=
          Module.Basis.mk hbli (by rw [Subtype.range_coe]; exact le_of_eq hbspan_top.symm)
        have hfin : Finite bset := Module.Finite.finite_basis bw
        letI : Fintype bset := Fintype.ofFinite bset
        have hcard : Fintype.card bset = m + 1 := by
          rw [← Module.finrank_eq_card_basis bw, Subspace.dual_finrank_eq, hdimV]
        -- Dual vectors z : bset → V with w_i (z j) = δ_{ij}
        let z : bset → V := fun j => (Module.evalEquiv ℂ V).symm (bw.dualBasis j)
        have hwz : ∀ i j : bset, (i : Module.Dual ℂ V) (z j) = if j = i then 1 else 0 := by
          intro i j
          have h1 : Module.evalEquiv ℂ V (z j) (bw i) = bw.dualBasis j (bw i) := by
            simp [z]
          have h2 : bw.dualBasis j (bw i) = if i = j then 1 else 0 :=
            bw.dualBasis_apply_self j i
          have h3 : Module.evalEquiv ℂ V (z j) (bw i) = (i : Module.Dual ℂ V) (z j) := by
            simp [Module.evalEquiv, bw]
          rw [← h3, h1, h2]
          by_cases hij : j = i
          · subst hij; simp
          · have : i ≠ j := Ne.symm hij
            simp [hij, this]
        have hA_exists : ∀ i : bset, ∃ A : W, (A : V →ₗ[ℂ] V) ≠ 0 ∧
            ∀ x : V, (i : Module.Dual ℂ V) x = 0 → ∃ c : ℂ, (A : V →ₗ[ℂ] V) x = c • v := by
          intro i
          obtain ⟨A, hAW, hAne, hAx⟩ := hbsub i.2
          exact ⟨⟨A, hAW⟩, hAne, hAx⟩
        choose A_fam hA_ne hA_ker using hA_exists
        have hAz_not_col : ∀ j : bset, ¬ ∃ c : ℂ, (A_fam j : V →ₗ[ℂ] V) (z j) = c • v := by
          intro j ⟨cj, hcj⟩
          apply hvT₁
          apply Submodule.subset_span
          refine ⟨(A_fam j : V →ₗ[ℂ] V), (A_fam j).2, hA_ne j, fun x => ?_⟩
          have hker_mem : (j : Module.Dual ℂ V) (x - (j : Module.Dual ℂ V) x • z j) = 0 := by
            rw [map_sub, map_smul, hwz j j, if_pos rfl, smul_eq_mul, mul_one, sub_self]
          obtain ⟨cx, hcx⟩ := hA_ker j (x - (j : Module.Dual ℂ V) x • z j) hker_mem
          refine ⟨cx + (j : Module.Dual ℂ V) x * cj, ?_⟩
          have h1 : (A_fam j : V →ₗ[ℂ] V) x =
              (A_fam j : V →ₗ[ℂ] V) (x - (j : Module.Dual ℂ V) x • z j) +
              (j : Module.Dual ℂ V) x • (A_fam j : V →ₗ[ℂ] V) (z j) := by
            rw [map_sub, map_smul]
            abel
          rw [h1, hcx, hcj, smul_smul, add_smul]
        have hA_li : LinearIndependent ℂ A_fam := by
          rw [Fintype.linearIndependent_iff]
          intro g hg j
          by_contra hgj
          have hzero : (∑ i : bset, g i • (A_fam i : V →ₗ[ℂ] V) (z j)) = 0 := by
            have h1 := congr_arg (fun (f : W) => (f : V →ₗ[ℂ] V) (z j)) hg
            simpa [LinearMap.sum_apply, LinearMap.smul_apply] using h1
          have hrest : ∀ i : bset, i ≠ j → ∃ c : ℂ, (A_fam i : V →ₗ[ℂ] V) (z j) = c • v := by
            intro i hij
            apply hA_ker i (z j)
            rw [hwz i j, if_neg (Ne.symm hij)]
          have hsum_erase : ∃ c : ℂ,
              (∑ i ∈ Finset.univ.erase j, g i • (A_fam i : V →ₗ[ℂ] V) (z j)) = c • v := by
            have : ∀ i ∈ Finset.univ.erase j,
                ∃ c : ℂ, g i • (A_fam i : V →ₗ[ℂ] V) (z j) = c • v := by
              intro i hi
              obtain ⟨ci, hci⟩ := hrest i (Finset.ne_of_mem_erase hi)
              exact ⟨g i * ci, by rw [hci, smul_smul]⟩
            choose c_fun hc_fun using this
            refine ⟨∑ i ∈ Finset.univ.erase j, if h : i ∈ Finset.univ.erase j then c_fun i h else 0, ?_⟩
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [dif_pos hi, hc_fun i hi]
          obtain ⟨c, hc⟩ := hsum_erase
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun i => g i • (A_fam i : V →ₗ[ℂ] V) (z j)) (Finset.mem_univ j)
          rw [hzero, hc] at hsplit
          apply hAz_not_col j
          refine ⟨-(g j)⁻¹ * c, ?_⟩
          have hgj_eq : g j • (A_fam j : V →ₗ[ℂ] V) (z j) = (-c) • v := by
            rw [neg_smul]
            exact eq_neg_of_add_eq_zero_left hsplit
          have h1 : (A_fam j : V →ₗ[ℂ] V) (z j) = (g j)⁻¹ • (g j • (A_fam j : V →ₗ[ℂ] V) (z j)) := by
            rw [smul_smul, inv_mul_cancel₀ hgj, one_smul]
          rw [h1, hgj_eq, smul_smul]
          ring_nf
        have hle := hA_li.fintype_card_le_finrank
        omega
      -- Step 6: Pick w ∉ S₁ ∪ S₂ ∪ S₃ and scale so w v = 1
      obtain ⟨w₀, hw₀1, hw₀2, hw₀3⟩ := exists_not_mem_union_three S₁ S₂ S₃ hS₁_ne_top hS₂_ne_top hS₃_ne_top
      have hw₀v_ne : w₀ v ≠ 0 := hw₀1
      let w : Module.Dual ℂ V := (w₀ v)⁻¹ • w₀
      have hwv : w v = 1 := by
        simp [w, inv_mul_cancel₀ hw₀v_ne]
      have hwA₀v : w (A₀ v) ≠ 0 := by
        simp only [w, LinearMap.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, inv_eq_zero, not_or]
        exact ⟨hw₀v_ne, hw₀3⟩
      have hw_not_S₂ : w ∉ S₂ := by
        intro hw2
        apply hw₀2
        have : w₀ = (w₀ v) • w := by
          simp [w, smul_smul, mul_inv_cancel₀ hw₀v_ne]
        rw [this]
        exact S₂.smul_mem _ hw2
      -- Step 7: H = ker w has finrank m
      have hw_surj : Function.Surjective w := by
        intro c
        exact ⟨c • v, by rw [map_smul, hwv, smul_eq_mul, mul_one]⟩
      have hH_dim : Module.finrank ℂ (LinearMap.ker w) = m := by
        have hrn := LinearMap.finrank_range_add_finrank_ker w
        have hrange : LinearMap.range w = ⊤ := LinearMap.range_eq_top.mpr hw_surj
        rw [hrange, finrank_top, Module.finrank_self, hdimV] at hrn
        omega
      -- Step 8: ℓ : W →ₗ[ℂ] ℂ, A ↦ w (A v)
      let ell : W →ₗ[ℂ] ℂ :=
        { toFun := fun A => w ((A : V →ₗ[ℂ] V) v)
          map_add' := fun A B => by simp
          map_smul' := fun c A => by simp }
      have hell_surj : Function.Surjective ell := by
        intro c
        refine ⟨(c * (w (A₀ v))⁻¹) • ⟨A₀, hA₀W⟩, ?_⟩
        simp only [ell, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul_of_tower,
          LinearMap.smul_apply, map_smul, smul_eq_mul]
        rw [mul_assoc, inv_mul_cancel₀ hwA₀v, mul_one]
      have hker_ell_dim : Module.finrank ℂ (LinearMap.ker ell) = m - 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker ell
        have hrange : LinearMap.range ell = ⊤ := LinearMap.range_eq_top.mpr hell_surj
        rw [hrange, finrank_top, Module.finrank_self, hW_dim'] at hrn
        omega
      -- Step 9: Φ : ker ell →ₗ[ℂ] (H →ₗ[ℂ] H)
      let Phi : LinearMap.ker ell →ₗ[ℂ] (LinearMap.ker w →ₗ[ℂ] LinearMap.ker w) :=
        (restrictEnd w v hwv).comp ((W.subtype).comp (LinearMap.ker ell).subtype)
      have hPhi_inj : Function.Injective Phi := by
        rw [injective_iff_map_eq_zero]
        intro A hA
        by_contra hAne
        have hA_ne_lin : ((A : W) : V →ₗ[ℂ] V) ≠ 0 := by
          intro h
          apply hAne
          ext x
          exact congr_arg (fun f : V →ₗ[ℂ] V => f x) h
        apply hw_not_S₂
        apply Submodule.subset_span
        refine ⟨((A : W) : V →ₗ[ℂ] V), (A : W).2, hA_ne_lin, fun x hx => ?_⟩
        have h1 : Phi A ⟨x, hx⟩ = 0 := by rw [hA]; rfl
        have h2 : (((A : W) : V →ₗ[ℂ] V) x) - w (((A : W) : V →ₗ[ℂ] V) x) • v = 0 :=
          congr_arg Subtype.val h1
        exact ⟨w (((A : W) : V →ₗ[ℂ] V) x), sub_eq_zero.mp h2⟩
      have hPhi_dim : Module.finrank ℂ (LinearMap.range Phi) = m - 1 := by
        rw [LinearMap.finrank_range_of_inj hPhi_inj, hker_ell_dim]
      have hPhi_tr : ∀ B ∈ LinearMap.range Phi, LinearMap.trace ℂ (LinearMap.ker w) B = 0 := by
        rintro B ⟨A, rfl⟩
        let bH0 : Module.Basis (Fin m) ℂ (LinearMap.ker w) :=
          Module.finBasisOfFinrankEq ℂ (LinearMap.ker w) hH_dim
        have htr := trace_eq_trace_restrictEnd_add w v hwv bH0 ((A : W) : V →ₗ[ℂ] V)
        have htr0 : LinearMap.trace ℂ V ((A : W) : V →ₗ[ℂ] V) = 0 := hW_tr _ (A : W).2
        have hell0 : w (((A : W) : V →ₗ[ℂ] V) v) = 0 := A.2
        rw [htr0, hell0, add_zero] at htr
        exact htr.symm
      -- Step 10: Induction hypothesis on H
      obtain ⟨bH, hbH⟩ := ih hm1 (LinearMap.ker w) hH_dim (LinearMap.range Phi) hPhi_tr hPhi_dim
      obtain ⟨b, hb_cast, hb_last, hrepr_cast, hrepr_last⟩ := exists_extendBasis w v hwv bH
      refine ⟨b, fun A hAW hdiag => ?_⟩
      have hellA : ell ⟨A, hAW⟩ = 0 := by
        have h := hdiag (Fin.last m)
        rw [hb_last, hrepr_last] at h
        exact h
      let A' : LinearMap.ker ell := ⟨⟨A, hAW⟩, hellA⟩
      have hPhiA' : Phi A' = 0 := by
        apply hbH (Phi A') ⟨A', rfl⟩
        intro i
        have h := hdiag (Fin.castSucc i)
        rw [hb_cast i, hrepr_cast] at h
        exact h
      have hA'0 : A' = 0 := hPhi_inj (by rw [hPhiA', map_zero])
      exact congr_arg (fun x : LinearMap.ker ell => ((x : W) : V →ₗ[ℂ] V)) hA'0

-- Dimension of sl n is n^2 - 1 for n ≥ 1
lemma finrank_sl {n : ℕ} (hn : 1 ≤ n) : Module.finrank ℂ (sl n) = n ^ 2 - 1 := by
  have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin n) ℂ ℂ) := by
    intro c
    let i0 : Fin n := ⟨0, by omega⟩
    refine ⟨Matrix.single i0 i0 c, ?_⟩
    simp [Matrix.traceLinearMap, Matrix.trace, Matrix.diag, Matrix.single]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)
  have hrange : LinearMap.range (Matrix.traceLinearMap (Fin n) ℂ ℂ) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one] at hrn
  change Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)) = n ^ 2 - 1
  have : n * n = n ^ 2 := by ring
  omega

-- Helper: submodule of traceless vectors in Fin n → ℂ
def tracelessVec (n : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  LinearMap.ker (Fintype.linearCombination ℂ (fun _ : Fin n => (1 : ℂ)))

lemma mem_tracelessVec {n : ℕ} (d : Fin n → ℂ) :
    d ∈ tracelessVec n ↔ ∑ i : Fin n, d i = 0 := by
  simp [tracelessVec, Fintype.linearCombination_apply]

lemma finrank_tracelessVec {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ (tracelessVec n) = n - 1 := by
  let f : (Fin n → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ (fun _ : Fin n => (1 : ℂ))
  have hsurj : Function.Surjective f := by
    intro c
    let i0 : Fin n := ⟨0, by omega⟩
    refine ⟨Pi.single i0 c, ?_⟩
    simp [f, Fintype.linearCombination_apply]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrn
  change Module.finrank ℂ (LinearMap.ker f) = n - 1
  omega

-- Existence of a submodule of given finrank ≤ finrank M
lemma exists_submodule_finrank_eq {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] {k : ℕ} (hk : k ≤ Module.finrank ℂ M) :
    ∃ N : Submodule ℂ M, Module.finrank ℂ N = k := by
  let b := Module.finBasis ℂ M
  let f : Fin k → M := fun i => b ⟨i.val, lt_of_lt_of_le i.2 hk⟩
  have hli : LinearIndependent ℂ f :=
    b.linearIndependent.comp (fun i : Fin k => (⟨i.val, lt_of_lt_of_le i.2 hk⟩ : Fin (Module.finrank ℂ M)))
      (fun i j h => Fin.ext (by simpa using congr_arg Fin.val h))
  refine ⟨Submodule.span ℂ (Set.range f), ?_⟩
  rw [finrank_span_eq_card hli, Fintype.card_fin]

-- Part 1
lemma part1 (n : ℕ) (hn : 2 ≤ n) (U : Submodule ℂ (sl n)) (hU : Module.finrank ℂ U ≤ n ^ 2 - n) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) ℂ, U ⊓ conjCartan g = ⊥ := by
  have hn1 : 1 ≤ n := by omega
  letI : AddCommGroup ↥U := @Submodule.addCommGroup ℂ ↥(sl n) _ (sl n).addCommGroup _ U
  have hsl_dim : Module.finrank ℂ (sl n) = n ^ 2 - 1 := finrank_sl hn1
  -- Map sl n →ₗ[ℂ] Dual ℂ U via B ↦ (A ↦ tr(A B))
  let pairing : sl n →ₗ[ℂ] Module.Dual ℂ U :=
    { toFun := fun B =>
        { toFun := fun A => (A.1.1 * B.1).trace
          map_add' := fun A₁ A₂ => by
            show ((A₁.1.1 + A₂.1.1) * B.1).trace = (A₁.1.1 * B.1).trace + (A₂.1.1 * B.1).trace
            rw [add_mul, Matrix.trace_add]
          map_smul' := fun c A => by
            show ((c • A.1.1) * B.1).trace = c • (A.1.1 * B.1).trace
            rw [Matrix.smul_mul, Matrix.trace_smul] }
      map_add' := fun B₁ B₂ => by
        ext A
        show (A.1.1 * (B₁.1 + B₂.1)).trace = (A.1.1 * B₁.1).trace + (A.1.1 * B₂.1).trace
        rw [mul_add, Matrix.trace_add]
      map_smul' := fun c B => by
        ext A
        show (A.1.1 * (c • B.1)).trace = c • (A.1.1 * B.1).trace
        rw [Matrix.mul_smul, Matrix.trace_smul] }
  have hker_dim : n - 1 ≤ Module.finrank ℂ (LinearMap.ker pairing) := by
    haveI : FiniteDimensional ℂ (Module.Dual ℂ U) :=
      Module.Finite.of_basis (Module.finBasis ℂ U).dualBasis
    have hrn := LinearMap.finrank_range_add_finrank_ker pairing
    have hrange_le : Module.finrank ℂ (LinearMap.range pairing) ≤ Module.finrank ℂ U := by
      calc Module.finrank ℂ (LinearMap.range pairing)
          ≤ Module.finrank ℂ (Module.Dual ℂ U) := Submodule.finrank_le _
        _ = Module.finrank ℂ U := Subspace.dual_finrank_eq
    rw [hsl_dim] at hrn
    have hsq : n ≤ n ^ 2 := by nlinarith
    omega
  letI : AddCommGroup ↥(LinearMap.ker pairing) :=
    @Submodule.addCommGroup ℂ ↥(sl n) _ (sl n).addCommGroup _ (LinearMap.ker pairing)
  obtain ⟨W₀, hW₀_dim⟩ := exists_submodule_finrank_eq (M := LinearMap.ker pairing) hker_dim
  -- Embed W₀ into End(Fin n → ℂ) via Matrix.toLin'
  let emb : LinearMap.ker pairing →ₗ[ℂ] ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :=
    (Matrix.toLin' : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] _).toLinearMap.comp
      ((sl n).subtype.comp (LinearMap.ker pairing).subtype)
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    have h1 : (x.1.1 : Matrix (Fin n) (Fin n) ℂ) = y.1.1 :=
      (Matrix.toLin' : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] _).injective hxy
    exact Subtype.ext (Subtype.ext h1)
  let embW₀ : W₀ →ₗ[ℂ] ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := emb.comp W₀.subtype
  have hembW₀_inj : Function.Injective embW₀ := hemb_inj.comp Subtype.val_injective
  let W_end : Submodule ℂ ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := LinearMap.range embW₀
  have hW_end_dim : Module.finrank ℂ W_end = n - 1 := by
    rw [LinearMap.finrank_range_of_inj hembW₀_inj, hW₀_dim]
  have hW_end_tr : ∀ A ∈ W_end, LinearMap.trace ℂ (Fin n → ℂ) A = 0 := by
    rintro A ⟨B, rfl⟩
    change LinearMap.trace ℂ (Fin n → ℂ) B.1.1.1.toLin' = 0
    rw [Matrix.trace_toLin'_eq]
    exact B.1.1.2
  have hdim_pi : Module.finrank ℂ (Fin n → ℂ) = n := by
    rw [Module.finrank_pi, Fintype.card_fin]
  obtain ⟨b, hb⟩ := exists_basis_avoiding_zero_diag n hn1 (Fin n → ℂ) hdim_pi W_end hW_end_tr hW_end_dim
  let e : Module.Basis (Fin n) ℂ (Fin n → ℂ) := Pi.basisFun ℂ (Fin n)
  let P : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b e LinearMap.id
  let Q : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix e b LinearMap.id
  have hQP : Q * P = 1 := by
    change LinearMap.toMatrix e b LinearMap.id * LinearMap.toMatrix b e LinearMap.id = 1
    rw [← LinearMap.toMatrix_comp b e b, LinearMap.comp_id, LinearMap.toMatrix_id]
  have hPQ : P * Q = 1 := by
    change LinearMap.toMatrix b e LinearMap.id * LinearMap.toMatrix e b LinearMap.id = 1
    rw [← LinearMap.toMatrix_comp e b e, LinearMap.comp_id, LinearMap.toMatrix_id]
  have hPdet : P.det ≠ 0 := by
    intro h0
    have h1 : (P * Q).det = 1 := by rw [hPQ, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  let c : ℂ := Complex.exp (-(Complex.log P.det) / (n : ℂ))
  have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
  have hc_pow : c ^ n = P.det⁻¹ := by
    rw [← Complex.exp_nat_mul]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (n : ℂ) * (-(Complex.log P.det) / (n : ℂ)) = -Complex.log P.det := by
      field_simp [hn_ne]
    rw [h1, Complex.exp_neg, Complex.exp_log hPdet]
  let g : Matrix.SpecialLinearGroup (Fin n) ℂ :=
    ⟨c • P, by rw [Matrix.det_smul, Fintype.card_fin, hc_pow, inv_mul_cancel₀ hPdet]⟩
  have hg_inv : (g⁻¹).1 = c⁻¹ • Q := by
    have hmul : g.1 * (c⁻¹ • Q) = 1 := by
      show (c • P) * (c⁻¹ • Q) = 1
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul, hPQ]
    have hinv_g : (g⁻¹).1 * g.1 = 1 := by
      have := mul_inv_cancel g
      exact congr_arg Subtype.val (inv_mul_cancel g)
    calc (g⁻¹).1 = (g⁻¹).1 * 1 := (Matrix.mul_one _).symm
      _ = (g⁻¹).1 * (g.1 * (c⁻¹ • Q)) := by rw [hmul]
      _ = ((g⁻¹).1 * g.1) * (c⁻¹ • Q) := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (c⁻¹ • Q) := by rw [hinv_g]
      _ = c⁻¹ • Q := Matrix.one_mul _
  have hconj_eq : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (g⁻¹).1 * M * g.1 = LinearMap.toMatrix b b M.toLin' := by
    intro M
    have h1 : (g⁻¹).1 * M * g.1 = Q * M * P := by
      rw [hg_inv]
      show (c⁻¹ • Q) * M * (c • P) = Q * M * P
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm c⁻¹ c,
        mul_inv_cancel₀ hc_ne, one_smul]
    rw [h1]
    have h2 : Q * M * P = LinearMap.toMatrix e b LinearMap.id *
        LinearMap.toMatrix e e M.toLin' * LinearMap.toMatrix b e LinearMap.id := by
      congr 2
      exact (LinearMap.toMatrix'_toLin' M).symm
    rw [h2, ← LinearMap.toMatrix_comp e e b, ← LinearMap.toMatrix_comp b e b]
    simp
  -- Map W₀ →ₗ[ℂ] tracelessVec n sending B ↦ diag ((g⁻¹).1 * B * g.1)
  let diagMap : W₀ →ₗ[ℂ] tracelessVec n :=
    { toFun := fun B =>
        ⟨fun i => ((g⁻¹).1 * B.1.1.1 * g.1) i i, by
          rw [mem_tracelessVec]
          change ((g⁻¹).1 * B.1.1.1 * g.1).trace = 0
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
          have hg1 : g.1 * (g⁻¹).1 = 1 := congr_arg Subtype.val (mul_inv_cancel g)
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, hg1, Matrix.mul_one]
          exact B.1.1.2⟩
      map_add' := fun B₁ B₂ => by
        ext i
        change ((g⁻¹).1 * (B₁.1.1.1 + B₂.1.1.1) * g.1) i i =
          ((g⁻¹).1 * B₁.1.1.1 * g.1) i i + ((g⁻¹).1 * B₂.1.1.1 * g.1) i i
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun r B => by
        ext i
        change ((g⁻¹).1 * (r • B.1.1.1) * g.1) i i = r • ((g⁻¹).1 * B.1.1.1 * g.1) i i
        rw [Matrix.mul_smul (g⁻¹).1 r B.1.1.1, Matrix.smul_mul, Matrix.smul_apply] }
  have hdiag_inj : Function.Injective diagMap := by
    intro B₁ B₂ hB
    let Bdiff : W₀ := B₁ + (-1 : ℂ) • B₂
    have hdiag0 : ∀ i : Fin n, b.repr (Bdiff.1.1.1.toLin' (b i)) i = 0 := by
      intro i
      have hBdiff : diagMap Bdiff = 0 := by
        simp only [Bdiff, map_add, map_smul, hB]
        ext j
        change (diagMap B₂).1 j + (-1 : ℂ) * (diagMap B₂).1 j = 0
        ring
      have hi : ((g⁻¹).1 * Bdiff.1.1.1 * g.1) i i = 0 :=
        congr_fun (congr_arg Subtype.val hBdiff) i
      rw [hconj_eq Bdiff.1.1.1, LinearMap.toMatrix_apply] at hi
      exact hi
    have hlin0 : embW₀ Bdiff = 0 := hb (embW₀ Bdiff) ⟨Bdiff, rfl⟩ hdiag0
    have hmat0 : Bdiff.1.1.1 = 0 :=
      (Matrix.toLin' : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] _).injective (by rw [map_zero]; exact hlin0)
    have hmat_eq : B₁.1.1.1 = B₂.1.1.1 := by
      have h1 : B₁.1.1.1 + (-1 : ℂ) • B₂.1.1.1 = 0 := hmat0
      rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h1
      exact h1
    exact Subtype.ext (Subtype.ext (Subtype.ext hmat_eq))
  have hdiag_surj : Function.Surjective diagMap := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hdiag_inj, hW₀_dim, finrank_tracelessVec hn1]
  refine ⟨g, ?_⟩
  rw [eq_bot_iff]
  rintro A ⟨hAU, hAg⟩
  obtain ⟨D, hD_diag, hA_eq⟩ := hAg
  let dStar : tracelessVec n :=
    ⟨fun i => star (D.1 i i), by
      rw [mem_tracelessVec, ← star_sum]
      have htr : ∑ i : Fin n, D.1 i i = 0 := D.2
      rw [htr, star_zero]⟩
  obtain ⟨B, hB⟩ := hdiag_surj dStar
  have hpair0 : (A.1 * B.1.1.1).trace = 0 := by
    have hker : pairing B.1.1 = 0 := B.1.2
    have := congr_arg (fun f : Module.Dual ℂ U => f ⟨A, hAU⟩) hker
    exact this
  have htr_eq : (A.1 * B.1.1.1).trace = ∑ i : Fin n, D.1 i i * star (D.1 i i) := by
    have htr2 : (D.1 * ((g⁻¹).1 * B.1.1.1 * g.1)).trace =
        ∑ i : Fin n, D.1 i i * ((g⁻¹).1 * B.1.1.1 * g.1) i i := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · intro j _ hji
        rw [hD_diag i j (Ne.symm hji), zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    calc (A.1 * B.1.1.1).trace
        = (g.1 * (D.1 * ((g⁻¹).1 * B.1.1.1))).trace := by
            rw [hA_eq, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (D.1 * ((g⁻¹).1 * B.1.1.1) * g.1).trace := Matrix.trace_mul_comm _ _
      _ = (D.1 * ((g⁻¹).1 * B.1.1.1 * g.1)).trace := by rw [Matrix.mul_assoc]
      _ = ∑ i : Fin n, D.1 i i * ((g⁻¹).1 * B.1.1.1 * g.1) i i := htr2
      _ = ∑ i : Fin n, D.1 i i * star (D.1 i i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi : ((g⁻¹).1 * B.1.1.1 * g.1) i i = star (D.1 i i) :=
            congr_fun (congr_arg Subtype.val hB) i
          rw [hi]
  rw [htr_eq] at hpair0
  have hre0 : ∑ i : Fin n, Complex.normSq (D.1 i i) = 0 := by
    have h := congr_arg Complex.re hpair0
    simp only [Complex.zero_re, Complex.re_sum] at h
    convert h using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change Complex.normSq (D.1 i i) = (D.1 i i * (starRingEnd ℂ) (D.1 i i)).re
    rw [Complex.mul_conj, Complex.ofReal_re]
  have hD_diag0 : ∀ i : Fin n, D.1 i i = 0 := by
    intro i
    have hns : Complex.normSq (D.1 i i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp hre0 i
        (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hns
  have hD0 : D.1 = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; exact hD_diag0 i
    · exact hD_diag i j hij
  have hA0 : A.1 = 0 := by
    rw [hA_eq, hD0, Matrix.mul_zero, Matrix.zero_mul]
  exact Subtype.ext hA0

-- Part 2
lemma part2 (n : ℕ) (hn : 2 ≤ n) (U : Submodule ℂ (sl n)) (hU : n ^ 2 - n < Module.finrank ℂ U)
    (t : Submodule ℂ (sl n)) (ht : Module.finrank ℂ t = n - 1) : U ⊓ t ≠ ⊥ := by
  have hn1 : 1 ≤ n := by omega
  letI : AddCommGroup ↥U := @Submodule.addCommGroup ℂ ↥(sl n) _ (sl n).addCommGroup _ U
  have hsl_dim : Module.finrank ℂ (sl n) = n ^ 2 - 1 := finrank_sl hn1
  have hgrass := @Submodule.finrank_sup_add_finrank_inf_eq ℂ ↥(sl n) _ (sl n).addCommGroup _ U t _ _
  have hsup_le : Module.finrank ℂ (U ⊔ t : Submodule ℂ (sl n)) ≤ n ^ 2 - 1 := by
    rw [← hsl_dim]
    exact Submodule.finrank_le _
  have hinf_pos : 0 < Module.finrank ℂ (U ⊓ t : Submodule ℂ (sl n)) := by
    have hsq : n ≤ n ^ 2 := by nlinarith
    omega
  intro hbot
  rw [hbot, finrank_bot] at hinf_pos
  omega

end OMA.P_mo_481910

theorem OMA.solution : type_of% @OMA.S_mo_481910.main := by
  intro n hn
  exact ⟨OMA.P_mo_481910.part1 n hn, OMA.P_mo_481910.part2 n hn⟩
