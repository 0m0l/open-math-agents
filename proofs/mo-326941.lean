import OMAStatements.S_mo_326941
import Mathlib

open OMA.S_mo_326941
open MvPolynomial
open scoped Classical

section Helpers

variable {k : Type} [Field k]

private lemma exists_dual_vanish_on_range_ne_zero {ι : Type*} [Fintype ι]
    {W₀ : Submodule k (ι → k)} (hne : W₀ ≠ ⊤) :
    ∃ g : Module.Dual k (ι → k), g ≠ 0 ∧ ∀ y ∈ W₀, g y = 0 := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl W₀
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    rw [hbot] at hW
    exact hne (by simpa using hW.sup_eq_top)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
  let pW : (ι → k) →ₗ[k] W := Submodule.projectionOnto W W₀ hW.symm
  let g : Module.Dual k (ι → k) := (LinearMap.proj i₀).comp (W.subtype.comp pW)
  refine ⟨g, ?_, ?_⟩
  · intro heq
    have := LinearMap.congr_fun heq w
    simp only [g, pW, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply,
      LinearMap.zero_apply] at this
    have hp : Submodule.projectionOnto W W₀ hW.symm w = ⟨w, hwW⟩ :=
      Submodule.projectionOnto_apply_left hW.symm ⟨w, hwW⟩
    rw [hp] at this
    exact hi₀ this
  · intro y hy
    simp only [g, pW, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply]
    have hp : Submodule.projectionOnto W W₀ hW.symm y = 0 :=
      Submodule.projectionOnto_apply_right hW.symm ⟨y, hy⟩
    simp [hp]

private lemma exists_dual_ne_zero_pi {v : Fin 4 → k} (hv : v ≠ 0) :
    ∃ g : Module.Dual k (Fin 4 → k), g v ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  exact ⟨LinearMap.proj i₀, hi₀⟩

private lemma surjective_of_dual_li {ι : Type*} [Fintype ι]
    (f : ι → Module.Dual k (Fin 4 → k)) (hli : LinearIndependent k f) :
    Function.Surjective ({ toFun := fun (x : Fin 4 → k) (i : ι) => f i x
                           map_add' := fun x y => by funext i; simp
                           map_smul' := fun c x => by funext i; simp } :
                         (Fin 4 → k) →ₗ[k] (ι → k)) := by
  set T : (Fin 4 → k) →ₗ[k] (ι → k) :=
    { toFun := fun x i => f i x
      map_add' := fun x y => by funext i; simp
      map_smul' := fun c x => by funext i; simp }
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨g, hgne, hgzero⟩ := exists_dual_vanish_on_range_ne_zero hne
  have hcomb : ∑ i : ι, g (Pi.single i 1) • f i = 0 := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    have hx : T x = ∑ i : ι, f i x • Pi.single i (1 : k) := by
      funext j; simp [T, Finset.sum_apply, Pi.single_apply]
    have := hgzero (T x) ⟨x, rfl⟩
    rw [hx, map_sum] at this
    simpa [mul_comm] using this
  have hzero := (Fintype.linearIndependent_iff.mp hli) (fun i => g (Pi.single i 1)) hcomb
  apply hgne
  apply LinearMap.ext
  intro y
  have hy : y = ∑ i : ι, y i • Pi.single i (1 : k) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hy, map_sum]
  simp [hzero]

private lemma eval_linPoly (f : Module.Dual k (Fin 4 → k)) (x : Fin 4 → k) :
    eval x (linPoly f) = f x := by
  simp only [linPoly, map_sum, map_mul, eval_C, eval_X]
  conv_rhs =>
    rw [show x = ∑ a : Fin 4, x a • Pi.single a (1 : k) by
      funext b
      simp [Finset.sum_apply, Pi.single_apply]]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private lemma pullback_linPoly (e : (Fin 4 → k) →ₗ[k] (Fin 4 → k))
    (f : Module.Dual k (Fin 4 → k)) :
    pullback e (linPoly f) = linPoly (f.comp e) := by
  simp only [linPoly, pullback, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, LinearMap.comp_apply]
  congr 2
  conv_rhs =>
    rw [show e (Pi.single b 1) = ∑ a : Fin 4, e (Pi.single b 1) a • Pi.single a (1 : k) by
      funext c
      simp [Finset.sum_apply, Pi.single_apply]]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private lemma eval_pderiv_linPoly (f : Module.Dual k (Fin 4 → k)) (a : Fin 4) (x : Fin 4 → k) :
    eval x (pderiv a (linPoly f)) = f (Pi.single a 1) := by
  simp only [linPoly, map_sum, pderiv_C_mul, pderiv_X, map_mul, eval_C]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [hba]
  · intro h
    exact absurd (Finset.mem_univ a) h

private lemma eval_pderiv_prod_of_unique {r : ℕ} (L : Fin r → Module.Dual k (Fin 4 → k))
    (i₀ : Fin r) (x : Fin 4 → k) (h0 : L i₀ x = 0) (a : Fin 4) :
    eval x (pderiv a (prodPoly L)) =
      (∏ i ∈ Finset.univ.erase i₀, L i x) * L i₀ (Pi.single a 1) := by
  have hfac : prodPoly L = (∏ i ∈ Finset.univ.erase i₀, linPoly (L i)) * linPoly (L i₀) := by
    simp only [prodPoly]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), mul_comm]
  rw [hfac, pderiv_mul, map_add, map_mul, map_mul]
  have hlin0 : eval x (linPoly (L i₀)) = 0 := by rw [eval_linPoly, h0]
  rw [hlin0, mul_zero, zero_add]
  simp only [map_prod, eval_linPoly, eval_pderiv_linPoly]

private lemma eval_pderiv_mul_X0_X1 (u : MvPolynomial (Fin 4) k) (a : Fin 4) :
    eval (Pi.single 3 (1 : k)) (pderiv a (u * (X 0 * X 1))) = 0 := by
  simp only [pderiv_mul, map_add, map_mul, eval_X, Pi.single_apply]
  fin_cases a <;> simp

private lemma lin_indep_of_lgp {m n : ℕ}
    (M : Fin m → Module.Dual k (Fin 4 → k))
    (N : Fin n → Module.Dual k (Fin 4 → k))
    (hlgp : InLinearlyGeneralPosition (Sum.elim M N ∘ finSumFinEquiv.symm))
    (s : Finset (Fin m ⊕ Fin n)) (hs : s.card ≤ 4) :
    LinearIndependent k (fun i : s => Sum.elim M N i.1) := by
  let t : Finset (Fin (m + n)) := s.map finSumFinEquiv.toEmbedding
  have ht : t.card ≤ 4 := by
    simpa [t] using hs
  have hli := hlgp t ht
  let e : s ≃ t :=
    { toFun := fun i => ⟨finSumFinEquiv i.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
      invFun := fun j => ⟨finSumFinEquiv.symm j.1, by
        rcases Finset.mem_map.mp j.2 with ⟨i, hi, heq⟩
        simpa [← heq] using hi⟩
      left_inv := fun i => by ext; simp
      right_inv := fun j => by ext; simp }
  have hcomp := hli.comp e e.injective
  convert hcomp using 1
  funext i
  simp [e]

private lemma exists_unique_zero_of_three {f : Fin 3 → Module.Dual k (Fin 4 → k)}
    (hli : LinearIndependent k f) :
    ∃! p : Projectivization k (Fin 4 → k), ∀ i : Fin 3, f i p.rep = 0 := by
  let T : (Fin 4 → k) →ₗ[k] (Fin 3 → k) :=
    { toFun := fun x i => f i x
      map_add' := fun x y => by funext i; simp
      map_smul' := fun c x => by funext i; simp }
  have hT_surj : Function.Surjective T := surjective_of_dual_li f hli
  have hrank_range : Module.finrank k (LinearMap.range T) = 3 := by
    rw [LinearMap.range_eq_top.mpr hT_surj, finrank_top, Module.finrank_fin_fun]
  have hrank_ker : Module.finrank k (LinearMap.ker T) = 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker T
    rw [hrank_range, Module.finrank_fin_fun] at hsum
    omega
  rw [finrank_eq_one_iff'] at hrank_ker
  rcases hrank_ker with ⟨⟨v, hvker⟩, hvne, hvspan⟩
  have hv0 : v ≠ 0 := by
    intro h; apply hvne; ext; exact congrFun h _
  refine ⟨Projectivization.mk k v hv0, ?_, ?_⟩
  · intro i
    have hrep := Projectivization.rep_nonzero (Projectivization.mk k v hv0)
    have hmk : Projectivization.mk k _ hrep = Projectivization.mk k v hv0 :=
      Projectivization.mk_rep _
    rw [Projectivization.mk_eq_mk_iff] at hmk
    rcases hmk with ⟨c, hc⟩
    have hv_i : f i v = 0 := congrFun hvker i
    rw [← hc, Units.smul_def, map_smul, hv_i, smul_zero]
  · intro p hp
    have hpker : p.rep ∈ LinearMap.ker T := by
      change T p.rep = 0
      funext i
      exact hp i
    rcases hvspan ⟨p.rep, hpker⟩ with ⟨c, hc⟩
    have hcval : c • v = p.rep := congrArg Subtype.val hc
    have hcne : c ≠ 0 := by
      intro h
      rw [h, zero_smul] at hcval
      exact Projectivization.rep_nonzero p hcval.symm
    rw [← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 c hcne, hcval⟩

private lemma extend_three_to_coord_equiv {f : Fin 3 → Module.Dual k (Fin 4 → k)}
    (hli : LinearIndependent k f) (p : Projectivization k (Fin 4 → k))
    (hp : ∀ i : Fin 3, f i p.rep = 0) :
    ∃ e : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k),
      e (Pi.single 3 1) = p.rep ∧
      ∀ i : Fin 3, (f i).comp e.toLinearMap = LinearMap.proj (Fin.castSucc i) := by
  have hrep_ne : p.rep ≠ 0 := Projectivization.rep_nonzero p
  obtain ⟨g0, hg0⟩ := exists_dual_ne_zero_pi hrep_ne
  let g : Module.Dual k (Fin 4 → k) := (g0 p.rep)⁻¹ • g0
  have hg_rep : g p.rep = 1 := by
    simp [g, inv_mul_cancel₀ hg0]
  let φ : (Fin 4 → k) →ₗ[k] (Fin 4 → k) :=
    { toFun := fun x => ![f 0 x, f 1 x, f 2 x, g x]
      map_add' := fun x y => by
        funext j; fin_cases j <;> simp
      map_smul' := fun c x => by
        funext j; fin_cases j <;> simp }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hfx : ∀ i : Fin 3, f i x = 0 := by
      intro i
      fin_cases i
      · exact congrFun hx 0
      · exact congrFun hx 1
      · exact congrFun hx 2
    have hgx : g x = 0 := congrFun hx 3
    obtain ⟨q, _, huniq⟩ := exists_unique_zero_of_three hli
    by_cases hx0 : x = 0
    · exact hx0
    · have hxp : Projectivization.mk k x hx0 = p := by
        have h1 := huniq (Projectivization.mk k x hx0) (by
          intro i
          have hmk := Projectivization.mk_rep (Projectivization.mk k x hx0)
          rw [Projectivization.mk_eq_mk_iff] at hmk
          rcases hmk with ⟨c, hc⟩
          rw [← hc, Units.smul_def, map_smul, hfx i, smul_zero])
        have h2 := huniq p hp
        exact h1.trans h2.symm
      have hmk : Projectivization.mk k x hx0 = Projectivization.mk k p.rep hrep_ne := by
        rw [hxp, Projectivization.mk_rep]
      rw [Projectivization.mk_eq_mk_iff] at hmk
      rcases hmk with ⟨c, hc⟩
      have := congrArg g hc
      rw [Units.smul_def, map_smul, hg_rep, smul_eq_mul, mul_one, hgx] at this
      exact absurd this (Units.ne_zero c)
  have hφ_bij : Function.Bijective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hφ_inj |> fun hs => ⟨hφ_inj, hs⟩
  let φe : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k) := LinearEquiv.ofBijective φ hφ_bij
  refine ⟨φe.symm, ?_, ?_⟩
  · apply φe.injective
    simp only [LinearEquiv.apply_symm_apply]
    symm
    change φ p.rep = Pi.single 3 1
    funext j
    fin_cases j
    · simp [φ, hp 0]
    · simp [φ, hp 1]
    · simp [φ, hp 2]
    · simp [φ, hg_rep]
  · intro i
    apply LinearMap.ext
    intro x
    change f i (φe.symm x) = x (Fin.castSucc i)
    have h := congrFun (φe.apply_symm_apply x) (Fin.castSucc i)
    fin_cases i <;> exact h

private lemma card_vanish_le_three {m n : ℕ}
    (M : Fin m → Module.Dual k (Fin 4 → k))
    (N : Fin n → Module.Dual k (Fin 4 → k))
    (hlgp : InLinearlyGeneralPosition (Sum.elim M N ∘ finSumFinEquiv.symm))
    (p : Projectivization k (Fin 4 → k)) :
    (Finset.univ.filter fun i : Fin m => M i p.rep = 0).card +
      (Finset.univ.filter fun j : Fin n => N j p.rep = 0).card ≤ 3 := by
  by_contra hgt
  push Not at hgt
  let sM : Finset (Fin m) := Finset.univ.filter fun i : Fin m => M i p.rep = 0
  let sN : Finset (Fin n) := Finset.univ.filter fun j : Fin n => N j p.rep = 0
  let sAll : Finset (Fin m ⊕ Fin n) :=
    sM.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ sN.map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint (sM.map ⟨Sum.inl, Sum.inl_injective⟩)
      (sN.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
    cases h
  have hcardAll : 4 ≤ sAll.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    exact hgt
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcardAll
  have hli := lin_indep_of_lgp M N hlgp t (by omega)
  let T : (Fin 4 → k) →ₗ[k] (t → k) :=
    { toFun := fun x i => Sum.elim M N i.1 x
      map_add' := fun x y => by funext i; simp
      map_smul' := fun c x => by funext i; simp }
  have hT_surj : Function.Surjective T := surjective_of_dual_li (fun i : t => Sum.elim M N i.1) hli
  have hrank_range : Module.finrank k (LinearMap.range T) = 4 := by
    rw [LinearMap.range_eq_top.mpr hT_surj, finrank_top, Module.finrank_pi, Fintype.card_coe, ht_card]
  have hrank_ker : Module.finrank k (LinearMap.ker T) = 0 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker T
    rw [hrank_range, Module.finrank_fin_fun] at hsum
    omega
  have hpker : p.rep ∈ LinearMap.ker T := by
    change T p.rep = 0
    funext ⟨x, hx⟩
    have hx' := ht_sub hx
    simp only [sAll, Finset.mem_union, Finset.mem_map] at hx'
    rcases hx' with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · exact (Finset.mem_filter.mp hi).2
    · exact (Finset.mem_filter.mp hj).2
  have hbot : LinearMap.ker T = ⊥ := Submodule.finrank_eq_zero.mp hrank_ker
  rw [hbot] at hpker
  exact Projectivization.rep_nonzero p hpker

private lemma isNode_iff_card {m n : ℕ}
    (M : Fin m → Module.Dual k (Fin 4 → k))
    (N : Fin n → Module.Dual k (Fin 4 → k))
    (hlgp : InLinearlyGeneralPosition (Sum.elim M N ∘ finSumFinEquiv.symm))
    (p : Projectivization k (Fin 4 → k)) :
    IsNode M N p ↔
      ((Finset.univ.filter fun i : Fin m => M i p.rep = 0).card = 2 ∧
        (Finset.univ.filter fun j : Fin n => N j p.rep = 0).card = 1) ∨
      ((Finset.univ.filter fun i : Fin m => M i p.rep = 0).card = 1 ∧
        (Finset.univ.filter fun j : Fin n => N j p.rep = 0).card = 2) := by
  let sM : Finset (Fin m) := Finset.univ.filter fun i : Fin m => M i p.rep = 0
  let sN : Finset (Fin n) := Finset.univ.filter fun j : Fin n => N j p.rep = 0
  constructor
  · rintro ⟨hM0, hN0, e, u, v, he3, _, _, hcase⟩
    have hMpos : 1 ≤ sM.card := by
      rcases Finset.prod_eq_zero_iff.mp hM0 with ⟨i, _, hi⟩
      exact Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hNpos : 1 ≤ sN.card := by
      rcases Finset.prod_eq_zero_iff.mp hN0 with ⟨j, _, hj⟩
      exact Finset.one_le_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hle3 : sM.card + sN.card ≤ 3 := card_vanish_le_three M N hlgp p
    have hnot_both_one : ¬ (sM.card = 1 ∧ sN.card = 1) := by
      rintro ⟨hcM, hcN⟩
      rcases Finset.card_eq_one.mp hcM with ⟨i₀, hi₀⟩
      rcases Finset.card_eq_one.mp hcN with ⟨j₀, hj₀⟩
      have hM_only : ∀ i ≠ i₀, M i p.rep ≠ 0 := by
        intro i hi h0
        have : i ∈ sM := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        rw [hi₀, Finset.mem_singleton] at this
        exact hi this
      have hN_only : ∀ j ≠ j₀, N j p.rep ≠ 0 := by
        intro j hj h0
        have : j ∈ sN := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        rw [hj₀, Finset.mem_singleton] at this
        exact hj this
      have hM_i0 : M i₀ p.rep = 0 := by
        have : i₀ ∈ sM := by rw [hi₀]; simp
        exact (Finset.mem_filter.mp this).2
      have hN_j0 : N j₀ p.rep = 0 := by
        have : j₀ ∈ sN := by rw [hj₀]; simp
        exact (Finset.mem_filter.mp this).2
      rcases hcase with ⟨hMp, _⟩ | ⟨_, hNp⟩
      · have hprod_eq : pullback e.toLinearMap (prodPoly M) = prodPoly (fun i => (M i).comp e.toLinearMap) := by
          simp only [prodPoly, map_prod, pullback_linPoly]
        rw [hprod_eq] at hMp
        have hzero : ∀ a : Fin 4, M i₀ (e (Pi.single a 1)) = 0 := by
          intro a
          have hd := congrArg (fun P => eval (Pi.single 3 (1 : k)) (pderiv a P)) hMp
          rw [eval_pderiv_mul_X0_X1, eval_pderiv_prod_of_unique _ i₀ _ (by simpa [he3] using hM_i0)] at hd
          have hne_prod : (∏ i ∈ Finset.univ.erase i₀, ((M i).comp e.toLinearMap) (Pi.single 3 1)) ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro i hi
            simpa [he3] using hM_only i (Finset.ne_of_mem_erase hi)
          exact (mul_eq_zero.mp hd).resolve_left hne_prod
        have hMi0_eq_zero : M i₀ = 0 := by
          apply LinearMap.ext
          intro x
          have hx : e.symm x = ∑ a : Fin 4, e.symm x a • Pi.single a (1 : k) := by
            funext b; simp [Finset.sum_apply, Pi.single_apply]
          rw [← e.apply_symm_apply x, hx, map_sum, map_sum]
          simp [hzero]
        have hli1 := lin_indep_of_lgp M N hlgp {Sum.inl i₀} (by simp)
        have hne := hli1.ne_zero (⟨Sum.inl i₀, Finset.mem_singleton_self _⟩ : ({Sum.inl i₀} : Finset (Fin m ⊕ Fin n)))
        exact hne hMi0_eq_zero
      · have hprod_eq : pullback e.toLinearMap (prodPoly N) = prodPoly (fun j => (N j).comp e.toLinearMap) := by
          simp only [prodPoly, map_prod, pullback_linPoly]
        rw [hprod_eq] at hNp
        have hzero : ∀ a : Fin 4, N j₀ (e (Pi.single a 1)) = 0 := by
          intro a
          have hd := congrArg (fun P => eval (Pi.single 3 (1 : k)) (pderiv a P)) hNp
          rw [eval_pderiv_mul_X0_X1, eval_pderiv_prod_of_unique _ j₀ _ (by simpa [he3] using hN_j0)] at hd
          have hne_prod : (∏ j ∈ Finset.univ.erase j₀, ((N j).comp e.toLinearMap) (Pi.single 3 1)) ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]
            intro j hj
            simpa [he3] using hN_only j (Finset.ne_of_mem_erase hj)
          exact (mul_eq_zero.mp hd).resolve_left hne_prod
        have hNj0_eq_zero : N j₀ = 0 := by
          apply LinearMap.ext
          intro x
          have hx : e.symm x = ∑ a : Fin 4, e.symm x a • Pi.single a (1 : k) := by
            funext b; simp [Finset.sum_apply, Pi.single_apply]
          rw [← e.apply_symm_apply x, hx, map_sum, map_sum]
          simp [hzero]
        have hli1 := lin_indep_of_lgp M N hlgp {Sum.inr j₀} (by simp)
        have hne := hli1.ne_zero (⟨Sum.inr j₀, Finset.mem_singleton_self _⟩ : ({Sum.inr j₀} : Finset (Fin m ⊕ Fin n)))
        exact hne hNj0_eq_zero
    change (sM.card = 2 ∧ sN.card = 1) ∨ (sM.card = 1 ∧ sN.card = 2)
    omega
  · intro h
    have h' : (sM.card = 2 ∧ sN.card = 1) ∨ (sM.card = 1 ∧ sN.card = 2) := by
      convert h using 4
    rcases h' with ⟨hcM, hcN⟩ | ⟨hcM, hcN⟩
    · rcases Finset.card_eq_two.mp hcM with ⟨i₁, i₂, hi12, hsM⟩
      rcases Finset.card_eq_one.mp hcN with ⟨j₀, hsN⟩
      have hi1_0 : M i₁ p.rep = 0 := (Finset.mem_filter.mp (show i₁ ∈ sM by rw [hsM]; simp)).2
      have hi2_0 : M i₂ p.rep = 0 := (Finset.mem_filter.mp (show i₂ ∈ sM by rw [hsM]; simp)).2
      have hj0_0 : N j₀ p.rep = 0 := (Finset.mem_filter.mp (show j₀ ∈ sN by rw [hsN]; simp)).2
      let s3 : Finset (Fin m ⊕ Fin n) := {Sum.inl i₁, Sum.inl i₂, Sum.inr j₀}
      have hs3_card : s3.card ≤ 4 := by
        calc s3.card ≤ ({Sum.inl i₂, Sum.inr j₀} : Finset (Fin m ⊕ Fin n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := by gcongr; calc _ ≤ ({Sum.inr j₀} : Finset (Fin m ⊕ Fin n)).card + 1 := Finset.card_insert_le _ _
                                      _ = 2 := by simp
          _ ≤ 4 := by omega
      let f3 : Fin 3 → Module.Dual k (Fin 4 → k) := ![M i₁, M i₂, N j₀]
      let idx3 : Fin 3 → s3 := ![⟨Sum.inl i₁, by simp [s3]⟩, ⟨Sum.inl i₂, by simp [s3]⟩, ⟨Sum.inr j₀, by simp [s3]⟩]
      have hidx_inj : Function.Injective idx3 := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [idx3, hi12, hi12.symm] at hab ⊢
      have hli3 : LinearIndependent k f3 := by
        have hli := (lin_indep_of_lgp M N hlgp s3 hs3_card).comp idx3 hidx_inj
        convert hli using 1
        funext a; fin_cases a <;> rfl
      have hfp : ∀ a : Fin 3, f3 a p.rep = 0 := by
        intro a; fin_cases a <;> assumption
      obtain ⟨e, he3, hfe⟩ := extend_three_to_coord_equiv hli3 p hfp
      let remM : Finset (Fin m) := (Finset.univ.erase i₁).erase i₂
      let remN : Finset (Fin n) := Finset.univ.erase j₀
      let u : MvPolynomial (Fin 4) k := ∏ i ∈ remM, linPoly ((M i).comp e.toLinearMap)
      let v : MvPolynomial (Fin 4) k := ∏ j ∈ remN, linPoly ((N j).comp e.toLinearMap)
      have hu : eval (Pi.single 3 1) u ≠ 0 := by
        simp only [u, map_prod, eval_linPoly, LinearMap.comp_apply, LinearEquiv.coe_coe, he3]
        rw [Finset.prod_ne_zero_iff]
        intro i hi h0
        have hi_mem : i ∈ sM := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        rw [hsM, Finset.mem_insert, Finset.mem_singleton] at hi_mem
        rcases hi_mem with rfl | rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 rfl
        · exact (Finset.mem_erase.mp hi).1 rfl
      have hv : eval (Pi.single 3 1) v ≠ 0 := by
        simp only [v, map_prod, eval_linPoly, LinearMap.comp_apply, LinearEquiv.coe_coe, he3]
        rw [Finset.prod_ne_zero_iff]
        intro j hj h0
        have hj_mem : j ∈ sN := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        rw [hsN, Finset.mem_singleton] at hj_mem
        exact (Finset.mem_erase.mp hj).1 hj_mem
      have hlin_proj : ∀ c : Fin 4, linPoly (LinearMap.proj (R := k) c) = X c := by
        intro c
        simp only [linPoly, LinearMap.proj_apply, Pi.single_apply]
        rw [Finset.sum_eq_single c]
        · simp
        · intro a _ hac; simp [Ne.symm hac]
        · intro h; exact absurd (Finset.mem_univ c) h
      have hMp : pullback e.toLinearMap (prodPoly M) = u * (X 0 * X 1) := by
        simp only [prodPoly, map_prod, pullback_linPoly]
        have hi2_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
            ← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hi2_mem]
        have h0 := hfe 0
        have h1 := hfe 1
        simp only [f3, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        rw [h0, h1, hlin_proj (Fin.castSucc 0), hlin_proj (Fin.castSucc 1)]
        change X 0 * (X 1 * ∏ x ∈ (Finset.univ.erase i₁).erase i₂, linPoly (M x ∘ₗ ↑e)) = u * (X 0 * X 1); simp only [u, remM]; ring
      have hNp : pullback e.toLinearMap (prodPoly N) = v * X 2 := by
        simp only [prodPoly, map_prod, pullback_linPoly]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        have h2 := hfe 2
        simp only [f3, Matrix.cons_val] at h2
        rw [h2, hlin_proj (Fin.castSucc 2)]
        change X 2 * ∏ x ∈ Finset.univ.erase j₀, linPoly (N x ∘ₗ ↑e) = v * X 2; simp only [v, remN]; ring
      exact ⟨Finset.prod_eq_zero (Finset.mem_univ i₁) hi1_0,
             Finset.prod_eq_zero (Finset.mem_univ j₀) hj0_0,
             e, u, v, he3, hu, hv, Or.inl ⟨hMp, hNp⟩⟩
    · rcases Finset.card_eq_one.mp hcM with ⟨i₀, hsM⟩
      rcases Finset.card_eq_two.mp hcN with ⟨j₁, j₂, hj12, hsN⟩
      have hi0_0 : M i₀ p.rep = 0 := (Finset.mem_filter.mp (show i₀ ∈ sM by rw [hsM]; simp)).2
      have hj1_0 : N j₁ p.rep = 0 := (Finset.mem_filter.mp (show j₁ ∈ sN by rw [hsN]; simp)).2
      have hj2_0 : N j₂ p.rep = 0 := (Finset.mem_filter.mp (show j₂ ∈ sN by rw [hsN]; simp)).2
      let s3 : Finset (Fin m ⊕ Fin n) := {Sum.inr j₁, Sum.inr j₂, Sum.inl i₀}
      have hs3_card : s3.card ≤ 4 := by
        calc s3.card ≤ ({Sum.inr j₂, Sum.inl i₀} : Finset (Fin m ⊕ Fin n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := by gcongr; calc _ ≤ ({Sum.inl i₀} : Finset (Fin m ⊕ Fin n)).card + 1 := Finset.card_insert_le _ _
                                      _ = 2 := by simp
          _ ≤ 4 := by omega
      let f3 : Fin 3 → Module.Dual k (Fin 4 → k) := ![N j₁, N j₂, M i₀]
      let idx3 : Fin 3 → s3 := ![⟨Sum.inr j₁, by simp [s3]⟩, ⟨Sum.inr j₂, by simp [s3]⟩, ⟨Sum.inl i₀, by simp [s3]⟩]
      have hidx_inj : Function.Injective idx3 := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [idx3, hj12, hj12.symm] at hab ⊢
      have hli3 : LinearIndependent k f3 := by
        have hli := (lin_indep_of_lgp M N hlgp s3 hs3_card).comp idx3 hidx_inj
        convert hli using 1
        funext a; fin_cases a <;> rfl
      have hfp : ∀ a : Fin 3, f3 a p.rep = 0 := by
        intro a; fin_cases a <;> assumption
      obtain ⟨e, he3, hfe⟩ := extend_three_to_coord_equiv hli3 p hfp
      let remM : Finset (Fin m) := Finset.univ.erase i₀
      let remN : Finset (Fin n) := (Finset.univ.erase j₁).erase j₂
      let u : MvPolynomial (Fin 4) k := ∏ i ∈ remM, linPoly ((M i).comp e.toLinearMap)
      let v : MvPolynomial (Fin 4) k := ∏ j ∈ remN, linPoly ((N j).comp e.toLinearMap)
      have hu : eval (Pi.single 3 1) u ≠ 0 := by
        simp only [u, map_prod, eval_linPoly, LinearMap.comp_apply, LinearEquiv.coe_coe, he3]
        rw [Finset.prod_ne_zero_iff]
        intro i hi h0
        have hi_mem : i ∈ sM := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        rw [hsM, Finset.mem_singleton] at hi_mem
        exact (Finset.mem_erase.mp hi).1 hi_mem
      have hv : eval (Pi.single 3 1) v ≠ 0 := by
        simp only [v, map_prod, eval_linPoly, LinearMap.comp_apply, LinearEquiv.coe_coe, he3]
        rw [Finset.prod_ne_zero_iff]
        intro j hj h0
        have hj_mem : j ∈ sN := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        rw [hsN, Finset.mem_insert, Finset.mem_singleton] at hj_mem
        rcases hj_mem with rfl | rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 rfl
        · exact (Finset.mem_erase.mp hj).1 rfl
      have hlin_proj : ∀ c : Fin 4, linPoly (LinearMap.proj (R := k) c) = X c := by
        intro c
        simp only [linPoly, LinearMap.proj_apply, Pi.single_apply]
        rw [Finset.sum_eq_single c]
        · simp
        · intro a _ hac; simp [Ne.symm hac]
        · intro h; exact absurd (Finset.mem_univ c) h
      have hMp : pullback e.toLinearMap (prodPoly M) = u * X 2 := by
        simp only [prodPoly, map_prod, pullback_linPoly]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h2 := hfe 2
        simp only [f3, Matrix.cons_val] at h2
        rw [h2, hlin_proj (Fin.castSucc 2)]
        change X 2 * ∏ x ∈ Finset.univ.erase i₀, linPoly (M x ∘ₗ ↑e) = u * X 2; simp only [u, remM]; ring
      have hNp : pullback e.toLinearMap (prodPoly N) = v * (X 0 * X 1) := by
        simp only [prodPoly, map_prod, pullback_linPoly]
        have hj2_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
            ← Finset.mul_prod_erase (Finset.univ.erase j₁) _ hj2_mem]
        have h0 := hfe 0
        have h1 := hfe 1
        simp only [f3, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        rw [h0, h1, hlin_proj (Fin.castSucc 0), hlin_proj (Fin.castSucc 1)]
        change X 0 * (X 1 * ∏ x ∈ (Finset.univ.erase j₁).erase j₂, linPoly (N x ∘ₗ ↑e)) = v * (X 0 * X 1); simp only [v, remN]; ring
      exact ⟨Finset.prod_eq_zero (Finset.mem_univ i₀) hi0_0,
             Finset.prod_eq_zero (Finset.mem_univ j₁) hj1_0,
             e, u, v, he3, hu, hv, Or.inr ⟨hMp, hNp⟩⟩

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_326941.main := by
  intro k _ m n M N hlgp
  let Idx :=
    ({a : Finset (Fin m) // a.card = 2} × Fin n) ⊕
      (Fin m × {b : Finset (Fin n) // b.card = 2})
  let spec : Idx → Projectivization k (Fin 4 → k) → Prop := fun t p =>
    match t with
    | Sum.inl (a, j) => (∀ i ∈ a.1, M i p.rep = 0) ∧ N j p.rep = 0
    | Sum.inr (i, b) => M i p.rep = 0 ∧ (∀ j ∈ b.1, N j p.rep = 0)
  have hpoint : ∀ t : Idx, ∃! p : Projectivization k (Fin 4 → k), spec t p := by
    intro t
    cases t with
    | inl aj =>
      rcases aj with ⟨⟨a, ha⟩, j⟩
      rcases Finset.card_eq_two.mp ha with ⟨i₁, i₂, hi12, rfl⟩
      let s3 : Finset (Fin m ⊕ Fin n) := {Sum.inl i₁, Sum.inl i₂, Sum.inr j}
      have hs3 : s3.card ≤ 4 := by
        calc s3.card ≤ ({Sum.inl i₂, Sum.inr j} : Finset _).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := by gcongr; calc _ ≤ ({Sum.inr j} : Finset _).card + 1 := Finset.card_insert_le _ _
                                      _ = 2 := by simp
          _ ≤ 4 := by omega
      let f3 : Fin 3 → Module.Dual k (Fin 4 → k) := ![M i₁, M i₂, N j]
      let idx3 : Fin 3 → s3 := ![⟨Sum.inl i₁, by simp [s3]⟩, ⟨Sum.inl i₂, by simp [s3]⟩, ⟨Sum.inr j, by simp [s3]⟩]
      have hinj : Function.Injective idx3 := by
        intro x y hxy; fin_cases x <;> fin_cases y <;> simp [idx3, hi12, hi12.symm] at hxy ⊢
      have hli : LinearIndependent k f3 := by
        convert (lin_indep_of_lgp M N hlgp s3 hs3).comp idx3 hinj using 1
        funext x; fin_cases x <;> rfl
      obtain ⟨p, hp, huniq⟩ := exists_unique_zero_of_three hli
      refine ⟨p, ?_, ?_⟩
      · refine ⟨?_, hp 2⟩
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact hp 0
        · exact hp 1
      · intro q ⟨hqM, hqN⟩
        apply huniq
        intro x; fin_cases x
        · exact hqM i₁ (by simp)
        · exact hqM i₂ (by simp)
        · exact hqN
    | inr ib =>
      rcases ib with ⟨i, ⟨b, hb⟩⟩
      rcases Finset.card_eq_two.mp hb with ⟨j₁, j₂, hj12, rfl⟩
      let s3 : Finset (Fin m ⊕ Fin n) := {Sum.inr j₁, Sum.inr j₂, Sum.inl i}
      have hs3 : s3.card ≤ 4 := by
        calc s3.card ≤ ({Sum.inr j₂, Sum.inl i} : Finset _).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := by gcongr; calc _ ≤ ({Sum.inl i} : Finset _).card + 1 := Finset.card_insert_le _ _
                                      _ = 2 := by simp
          _ ≤ 4 := by omega
      let f3 : Fin 3 → Module.Dual k (Fin 4 → k) := ![N j₁, N j₂, M i]
      let idx3 : Fin 3 → s3 := ![⟨Sum.inr j₁, by simp [s3]⟩, ⟨Sum.inr j₂, by simp [s3]⟩, ⟨Sum.inl i, by simp [s3]⟩]
      have hinj : Function.Injective idx3 := by
        intro x y hxy; fin_cases x <;> fin_cases y <;> simp [idx3, hj12, hj12.symm] at hxy ⊢
      have hli : LinearIndependent k f3 := by
        convert (lin_indep_of_lgp M N hlgp s3 hs3).comp idx3 hinj using 1
        funext x; fin_cases x <;> rfl
      obtain ⟨p, hp, huniq⟩ := exists_unique_zero_of_three hli
      refine ⟨p, ?_, ?_⟩
      · refine ⟨hp 2, ?_⟩
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact hp 0
        · exact hp 1
      · intro q ⟨hqM, hqN⟩
        apply huniq
        intro x; fin_cases x
        · exact hqN j₁ (by simp)
        · exact hqN j₂ (by simp)
        · exact hqM
  let φ : Idx → Projectivization k (Fin 4 → k) := fun t => (hpoint t).choose
  have hφ_prop : ∀ t : Idx, spec t (φ t) := fun t => (hpoint t).choose_spec.1
  have hφ_inj : Function.Injective φ := by
    intro t1 t2 h12
    have hle := card_vanish_le_three M N hlgp (φ t1)
    set sM : Finset (Fin m) := Finset.univ.filter fun i : Fin m => M i (φ t1).rep = 0
    set sN : Finset (Fin n) := Finset.univ.filter fun j : Fin n => N j (φ t1).rep = 0
    cases t1 with
    | inl aj1 =>
      rcases aj1 with ⟨⟨a1, ha1⟩, j1⟩
      have h1 : (∀ i ∈ a1, M i (φ (Sum.inl (⟨a1, ha1⟩, j1))).rep = 0) ∧
          N j1 (φ (Sum.inl (⟨a1, ha1⟩, j1))).rep = 0 := hφ_prop (Sum.inl (⟨a1, ha1⟩, j1))
      have ha1_sub : a1 ⊆ sM := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1 i hi⟩
      have hj1_mem : j1 ∈ sN := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩
      have hM_eq : sM = a1 := by
        apply (Finset.eq_of_subset_of_card_le ha1_sub _).symm
        have := Finset.one_le_card.mpr ⟨j1, hj1_mem⟩
        omega
      have hN_eq : sN = {j1} := by
        apply (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hj1_mem) _).symm
        have := Finset.card_le_card ha1_sub
        rw [ha1] at this
        simp only [Finset.card_singleton]; omega
      cases t2 with
      | inl aj2 =>
        rcases aj2 with ⟨⟨a2, ha2⟩, j2⟩
        have h2' : (∀ i ∈ a2, M i (φ (Sum.inl (⟨a1, ha1⟩, j1))).rep = 0) ∧
            N j2 (φ (Sum.inl (⟨a1, ha1⟩, j1))).rep = 0 := by
          have := hφ_prop (Sum.inl (⟨a2, ha2⟩, j2))
          rwa [← h12] at this
        have ha2_sub : a2 ⊆ sM := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'.1 i hi⟩
        have hj2_mem : j2 ∈ sN := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'.2⟩
        rw [hM_eq] at ha2_sub
        rw [hN_eq, Finset.mem_singleton] at hj2_mem
        have haeq : a2 = a1 := Finset.eq_of_subset_of_card_le ha2_sub (by omega)
        subst hj2_mem
        congr 1; exact Prod.ext (Subtype.ext haeq.symm) rfl
      | inr ib2 =>
        rcases ib2 with ⟨i2, ⟨b2, hb2⟩⟩
        have h2' : M i2 (φ (Sum.inl (⟨a1, ha1⟩, j1))).rep = 0 ∧
            (∀ j ∈ b2, N j (φ (Sum.inl (⟨a1, ha1⟩, j1))).rep = 0) := by
          have := hφ_prop (Sum.inr (i2, ⟨b2, hb2⟩))
          rwa [← h12] at this
        have hb2_sub : b2 ⊆ sN := fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'.2 j hj⟩
        rw [hN_eq] at hb2_sub
        have := Finset.card_le_card hb2_sub
        simp only [hb2, Finset.card_singleton] at this
        omega
    | inr ib1 =>
      rcases ib1 with ⟨i1, ⟨b1, hb1⟩⟩
      have h1 : M i1 (φ (Sum.inr (i1, ⟨b1, hb1⟩))).rep = 0 ∧
          (∀ j ∈ b1, N j (φ (Sum.inr (i1, ⟨b1, hb1⟩))).rep = 0) := hφ_prop (Sum.inr (i1, ⟨b1, hb1⟩))
      have hi1_mem : i1 ∈ sM := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩
      have hb1_sub : b1 ⊆ sN := fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2 j hj⟩
      have hN_eq : sN = b1 := by
        apply (Finset.eq_of_subset_of_card_le hb1_sub _).symm
        have := Finset.one_le_card.mpr ⟨i1, hi1_mem⟩
        omega
      have hM_eq : sM = {i1} := by
        apply (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi1_mem) _).symm
        have := Finset.card_le_card hb1_sub
        rw [hb1] at this
        simp only [Finset.card_singleton]; omega
      cases t2 with
      | inl aj2 =>
        rcases aj2 with ⟨⟨a2, ha2⟩, j2⟩
        have h2' : (∀ i ∈ a2, M i (φ (Sum.inr (i1, ⟨b1, hb1⟩))).rep = 0) ∧
            N j2 (φ (Sum.inr (i1, ⟨b1, hb1⟩))).rep = 0 := by
          have := hφ_prop (Sum.inl (⟨a2, ha2⟩, j2))
          rwa [← h12] at this
        have ha2_sub : a2 ⊆ sM := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'.1 i hi⟩
        rw [hM_eq] at ha2_sub
        have := Finset.card_le_card ha2_sub
        simp only [ha2, Finset.card_singleton] at this
        omega
      | inr ib2 =>
        rcases ib2 with ⟨i2, ⟨b2, hb2⟩⟩
        have h2' : M i2 (φ (Sum.inr (i1, ⟨b1, hb1⟩))).rep = 0 ∧
            (∀ j ∈ b2, N j (φ (Sum.inr (i1, ⟨b1, hb1⟩))).rep = 0) := by
          have := hφ_prop (Sum.inr (i2, ⟨b2, hb2⟩))
          rwa [← h12] at this
        have hi2_mem : i2 ∈ sM := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'.1⟩
        have hb2_sub : b2 ⊆ sN := fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'.2 j hj⟩
        rw [hM_eq, Finset.mem_singleton] at hi2_mem
        rw [hN_eq] at hb2_sub
        have hbeq : b2 = b1 := Finset.eq_of_subset_of_card_le hb2_sub (by omega)
        subst hi2_mem
        congr 1; exact Prod.ext rfl (Subtype.ext hbeq.symm)
  refine ⟨Finset.univ.image φ, ?_, ?_⟩
  · intro p
    rw [isNode_iff_card M N hlgp p, Finset.mem_image]
    constructor
    · rintro ⟨t, _, rfl⟩
      have hle := card_vanish_le_three M N hlgp (φ t)
      cases t with
      | inl aj =>
        rcases aj with ⟨⟨a, ha⟩, j⟩
        have h1 : (∀ i ∈ a, M i (φ (Sum.inl (⟨a, ha⟩, j))).rep = 0) ∧
            N j (φ (Sum.inl (⟨a, ha⟩, j))).rep = 0 := hφ_prop (Sum.inl (⟨a, ha⟩, j))
        have hsub : a ⊆ Finset.univ.filter fun i : Fin m => M i (φ (Sum.inl (⟨a, ha⟩, j))).rep = 0 :=
          fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1 i hi⟩
        have hmem : j ∈ Finset.univ.filter fun j' : Fin n => N j' (φ (Sum.inl (⟨a, ha⟩, j))).rep = 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩
        have hcm := Finset.card_le_card hsub
        have hcn := Finset.one_le_card.mpr ⟨j, hmem⟩
        left; omega
      | inr ib =>
        rcases ib with ⟨i, ⟨b, hb⟩⟩
        have h1 : M i (φ (Sum.inr (i, ⟨b, hb⟩))).rep = 0 ∧
            (∀ j ∈ b, N j (φ (Sum.inr (i, ⟨b, hb⟩))).rep = 0) := hφ_prop (Sum.inr (i, ⟨b, hb⟩))
        have hmem : i ∈ Finset.univ.filter fun i' : Fin m => M i' (φ (Sum.inr (i, ⟨b, hb⟩))).rep = 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩
        have hsub : b ⊆ Finset.univ.filter fun j : Fin n => N j (φ (Sum.inr (i, ⟨b, hb⟩))).rep = 0 :=
          fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2 j hj⟩
        have hcm := Finset.one_le_card.mpr ⟨i, hmem⟩
        have hcn := Finset.card_le_card hsub
        right; omega
    · rintro (⟨hcM, hcN⟩ | ⟨hcM, hcN⟩)
      · rcases Finset.card_eq_one.mp hcN with ⟨j, hsN⟩
        let a : {s : Finset (Fin m) // s.card = 2} :=
          ⟨Finset.univ.filter fun i : Fin m => M i p.rep = 0, hcM⟩
        refine ⟨Sum.inl (a, j), Finset.mem_univ _, ?_⟩
        have hj0 : N j p.rep = 0 := (Finset.mem_filter.mp (show j ∈ Finset.univ.filter (fun j' : Fin n => N j' p.rep = 0) by rw [hsN]; simp)).2
        exact ((hpoint (Sum.inl (a, j))).choose_spec.2 p ⟨fun i hi => (Finset.mem_filter.mp hi).2, hj0⟩).symm
      · rcases Finset.card_eq_one.mp hcM with ⟨i, hsM⟩
        let b : {s : Finset (Fin n) // s.card = 2} :=
          ⟨Finset.univ.filter fun j : Fin n => N j p.rep = 0, hcN⟩
        refine ⟨Sum.inr (i, b), Finset.mem_univ _, ?_⟩
        have hi0 : M i p.rep = 0 := (Finset.mem_filter.mp (show i ∈ Finset.univ.filter (fun i' : Fin m => M i' p.rep = 0) by rw [hsM]; simp)).2
        exact ((hpoint (Sum.inr (i, b))).choose_spec.2 p ⟨hi0, fun j hj => (Finset.mem_filter.mp hj).2⟩).symm
  · rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
    have hcard_choose : ∀ r : ℕ, Fintype.card {s : Finset (Fin r) // s.card = 2} = r.choose 2 := by
      intro r
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun s : Finset (Fin r) => s.card = 2) =
          (Finset.univ : Finset (Fin r)).powersetCard 2 := by
        ext s; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    change Fintype.card Idx = _
    simp only [Idx, Fintype.card_sum, Fintype.card_prod, hcard_choose, Fintype.card_fin,
      Nat.choose_two_right]
    cases m with
    | zero => simp
    | succ m' =>
      cases n with
      | zero => simp
      | succ n' =>
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
        set q1 := (m' + 1) * m' / 2
        set q2 := (n' + 1) * n' / 2
        have h1 : (m' + 1) * m' = 2 * q1 := by
          have hev := Nat.even_mul_pred_self (m' + 1)
          rw [Nat.add_sub_cancel] at hev
          rcases hev with ⟨t, ht⟩
          omega
        have h2 : (n' + 1) * n' = 2 * q2 := by
          have hev := Nat.even_mul_pred_self (n' + 1)
          rw [Nat.add_sub_cancel] at hev
          rcases hev with ⟨t, ht⟩
          omega
        have h3 : (m' + 1) * (n' + 1) * (m' + 1 + (n' + 1) - 2) =
            2 * (q1 * (n' + 1) + (m' + 1) * q2) := by
          have hsub : m' + 1 + (n' + 1) - 2 = m' + n' := by omega
          rw [hsub]
          calc (m' + 1) * (n' + 1) * (m' + n')
              = ((m' + 1) * m') * (n' + 1) + (m' + 1) * ((n' + 1) * n') := by ring
            _ = (2 * q1) * (n' + 1) + (m' + 1) * (2 * q2) := by rw [h1, h2]
            _ = 2 * (q1 * (n' + 1) + (m' + 1) * q2) := by ring
        rw [h3]
        omega
