-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_511833

open LieModule LieAlgebra Module

namespace OMA_Work

section SemisimpleIdeals

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsSemisimple ℂ L]

lemma ideal_lie_self_eq (I : LieIdeal ℂ L) : ⁅I, I⁆ = I := by
  have : IsKilling ℂ L := inferInstance
  refine le_antisymm (LieSubmodule.lie_le_right I I) ?_
  have hcompl : IsCompl ⁅I, I⁆ ⁅I, I⁆.killingCompl := LieIdeal.isCompl_killingCompl ⁅I, I⁆
  let J : LieIdeal ℂ L := I ⊓ ⁅I, I⁆.killingCompl
  have hJabel : IsLieAbelian J := by
    rw [LieSubmodule.lie_abelian_iff_lie_self_eq_bot, eq_bot_iff]
    intro x hx
    have h1 : x ∈ ⁅I, I⁆ := by
      have hle : ⁅J, J⁆ ≤ ⁅I, I⁆ := by
        rw [← LieSubmodule.toSubmodule_le_toSubmodule,
          LieSubmodule.lieIdeal_oper_eq_linear_span, LieSubmodule.lieIdeal_oper_eq_linear_span,
          Submodule.span_le]
        rintro _ ⟨a, b, rfl⟩
        exact Submodule.subset_span ⟨⟨a.1, a.2.1⟩, ⟨b.1, b.2.1⟩, rfl⟩
      exact hle hx
    have h2 : x ∈ ⁅I, I⁆.killingCompl :=
      (LieSubmodule.lie_le_right J J hx).2
    have hbot : x ∈ ⁅I, I⁆ ⊓ ⁅I, I⁆.killingCompl := ⟨h1, h2⟩
    rwa [hcompl.inf_eq_bot] at hbot
  have hJbot : J = ⊥ := IsKilling.ideal_eq_bot_of_isLieAbelian J
  intro x hx
  have hx_sup : x ∈ ⁅I, I⁆ ⊔ ⁅I, I⁆.killingCompl := by rw [hcompl.sup_eq_top]; trivial
  rw [LieSubmodule.mem_sup] at hx_sup
  obtain ⟨a, ha, b, hb, rfl⟩ := hx_sup
  have hbI : b ∈ I := by
    have : a + b - a ∈ I := sub_mem hx (LieSubmodule.lie_le_right I I ha)
    simpa using this
  have hb0 : b ∈ J := ⟨hbI, hb⟩
  rw [hJbot, LieSubmodule.mem_bot] at hb0
  simpa [hb0] using ha

lemma derivedSeries_one_eq_top_of_isSemisimple :
    LieAlgebra.derivedSeries ℂ L 1 = ⊤ := by
  simpa [LieAlgebra.derivedSeries_def] using ideal_lie_self_eq (⊤ : LieIdeal ℂ L)

lemma isSemisimple_of_ideal (I : LieIdeal ℂ L) : LieAlgebra.IsSemisimple ℂ I := by
  have : IsKilling ℂ L := inferInstance
  have hcompl : IsCompl I I.killingCompl := LieIdeal.isCompl_killingCompl I
  let BI : LinearMap.BilinForm ℂ I := (killingForm ℂ L).restrict I.toSubmodule
  have hBIsym : BI.IsSymm := by
    refine ⟨fun x y => ?_⟩
    exact (LieModule.traceForm_isSymm ℂ L L).eq x.1 y.1
  have hnd : BI.Nondegenerate := by
    refine hBIsym.isRefl.nondegenerate_iff_separatingLeft.mpr ?_
    rw [LinearMap.separatingLeft_iff_ker_eq_bot]
    rw [LinearMap.BilinForm.ker_restrict_eq_of_codisjoint
      (by simpa [← LieSubmodule.codisjoint_toSubmodule] using hcompl.codisjoint)
      (fun x hx y hy => by
        exact (LieIdeal.mem_killingCompl ℂ L I).mp hy x hx)]
    ext ⟨x, hx⟩
    simp only [Submodule.mem_comap, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_bot]
    rw [← LinearMap.mem_ker, IsKilling.ker_killingForm_eq_bot, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congr_arg Subtype.val h⟩
  have hinv : BI.lieInvariant I := by
    intro x y z
    exact LieModule.traceForm_lieInvariant ℂ L L x.1 y.1 z.1
  apply InvariantForm.isSemisimple_of_nondegenerate BI hnd hinv hBIsym.isRefl
  intro J hJatom hJabel
  let J' : LieIdeal ℂ L :=
    { toSubmodule := J.toSubmodule.map I.toSubmodule.subtype
      lie_mem := by
        rintro x _ ⟨y, hy, rfl⟩
        have hx : x ∈ I ⊔ I.killingCompl := by rw [hcompl.sup_eq_top]; trivial
        rw [LieSubmodule.mem_sup] at hx
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        rw [add_lie]
        have hby : ⁅b, (y : L)⁆ = 0 := by
          have hm : ⁅b, (y : L)⁆ ∈ I ⊓ I.killingCompl :=
            ⟨lie_mem_right ℂ L I b y y.2, lie_mem_left ℂ L I.killingCompl b y hb⟩
          rwa [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hm
        change ⁅a, (y : L)⁆ + ⁅b, (y : L)⁆ ∈ Submodule.map I.toSubmodule.subtype J.toSubmodule
        rw [hby, add_zero]
        refine ⟨⁅(⟨a, ha⟩ : I), y⁆, lie_mem_right ℂ I J ⟨a, ha⟩ y hy, rfl⟩ }
  have hJ'abel : IsLieAbelian J' := by
    constructor
    rintro ⟨_, ⟨a, ha, rfl⟩⟩ ⟨_, ⟨b, hb, rfl⟩⟩
    ext
    have h0 : ⁅(⟨a, ha⟩ : J), (⟨b, hb⟩ : J)⁆ = 0 := trivial_lie_zero _ _ _ _
    have h1 := congr_arg (fun z : J => ((z : I) : L)) h0
    simpa using h1
  have hJ'bot : J' = ⊥ := IsKilling.ideal_eq_bot_of_isLieAbelian J'
  apply hJatom.1
  rw [eq_bot_iff]
  intro y hy
  have hy' : (y : L) ∈ J' := ⟨y, hy, rfl⟩
  rw [hJ'bot, LieSubmodule.mem_bot] at hy'
  exact Subtype.ext hy'

end SemisimpleIdeals

section WeylCompleteReducibility

lemma lieSubmodule_nontrivial_of_ne_bot {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    {N : LieSubmodule ℂ L V} (hN : N ≠ ⊥) : Nontrivial N := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  apply hN
  rw [eq_bot_iff]
  intro x hx
  exact congr_arg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 0)

lemma schur_end_eq_smul_id {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V]
    (f : V →ₗ⁅ℂ, L⁆ V) :
    ∃ c : ℂ, (f : V →ₗ[ℂ] V) = c • LinearMap.id := by
  have : Nontrivial V := LieModule.nontrivial_of_isIrreducible ℂ L V
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f : V →ₗ[ℂ] V)
  refine ⟨c, ?_⟩
  let g : V →ₗ⁅ℂ, L⁆ V := f - c • LieModuleHom.id
  have hker_ne : g.ker ≠ ⊥ := by
    rw [ne_eq, LieSubmodule.eq_bot_iff]
    push Not
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    refine ⟨v, ?_, hv.2⟩
    change f v - c • v = 0
    rw [sub_eq_zero]
    exact hv.apply_eq_smul
  have : Nontrivial g.ker := lieSubmodule_nontrivial_of_ne_bot hker_ne
  have hker_top : g.ker = ⊤ := LieSubmodule.eq_top_of_isIrreducible ℂ L V g.ker
  ext v
  have hv : v ∈ g.ker := by rw [hker_top]; trivial
  change f v - c • v = 0 at hv
  simpa [sub_eq_zero] using hv

lemma lie_dual_basis_casimir_comm {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (B : LinearMap.BilinForm ℂ L) (hBinv : B.lieInvariant L)
    (ι : Type*) [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ L) (b' : Basis ι ℂ L)
    (hdual : ∀ i j, B (b i) (b' j) = if i = j then 1 else 0) :
    let C : Module.End ℂ V := ∑ i, LieModule.toEnd ℂ L V (b i) ∘ₗ LieModule.toEnd ℂ L V (b' i)
    ∀ x : L, C ∘ₗ LieModule.toEnd ℂ L V x = LieModule.toEnd ℂ L V x ∘ₗ C := by
  intro C x
  have hcomm : ∀ y z : L,
      LieModule.toEnd ℂ L V y ∘ₗ LieModule.toEnd ℂ L V z -
      LieModule.toEnd ℂ L V z ∘ₗ LieModule.toEnd ℂ L V y =
      LieModule.toEnd ℂ L V ⁅y, z⁆ := by
    intro y z
    ext v
    change ⁅y, ⁅z, v⁆⁆ - ⁅z, ⁅y, v⁆⁆ = ⁅⁅y, z⁆, v⁆
    rw [lie_lie]
  have hB1 : ∀ i j, B ⁅x, b i⁆ (b' j) = - B (b i) ⁅x, b' j⁆ := fun i j => hBinv x (b i) (b' j)
  have hexp1 : ∀ i, ⁅x, b i⁆ = ∑ j, B ⁅x, b i⁆ (b' j) • b j := by
    intro i
    conv_lhs => rw [← b.sum_repr ⁅x, b i⁆]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hcalc : B ⁅x, b i⁆ (b' j) = ∑ k, (b.repr ⁅x, b i⁆ k) * B (b k) (b' j) := by
      conv_lhs => rw [← b.sum_repr ⁅x, b i⁆]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hcalc]
    simp [hdual]
  have hexp2 : ∀ j, ⁅x, b' j⁆ = ∑ i, B (b i) ⁅x, b' j⁆ • b' i := by
    intro j
    conv_lhs => rw [← b'.sum_repr ⁅x, b' j⁆]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hcalc : B (b i) ⁅x, b' j⁆ = ∑ k, (b'.repr ⁅x, b' j⁆ k) * B (b i) (b' k) := by
      conv_lhs => rw [← b'.sum_repr ⁅x, b' j⁆]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [hcalc]
    simp [hdual]
  rw [← sub_eq_zero]
  have hstep : C ∘ₗ toEnd ℂ L V x - toEnd ℂ L V x ∘ₗ C =
      ∑ i, (toEnd ℂ L V (b i) ∘ₗ toEnd ℂ L V ⁅b' i, x⁆ +
            toEnd ℂ L V ⁅b i, x⁆ ∘ₗ toEnd ℂ L V (b' i)) := by
    ext v
    simp only [C, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.add_apply, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := LinearMap.congr_fun (hcomm (b' i) x) v
    have h2 := LinearMap.congr_fun (hcomm (b i) x) ((toEnd ℂ L V (b' i)) v)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h1 h2
    rw [← h1, ← h2, map_sub]
    abel
  rw [hstep, Finset.sum_add_distrib]
  have hsum1 : ∑ i, toEnd ℂ L V (b i) ∘ₗ toEnd ℂ L V ⁅b' i, x⁆ =
      - ∑ i, ∑ j, B (b j) ⁅x, b' i⁆ • (toEnd ℂ L V (b i) ∘ₗ toEnd ℂ L V (b' j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hskew : ⁅b' i, x⁆ = -⁅x, b' i⁆ := by rw [← lie_skew]
    rw [hskew, map_neg, LinearMap.comp_neg, neg_inj]
    ext v
    conv_lhs => rw [hexp2 i]
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  have hsum2 : ∑ i, toEnd ℂ L V ⁅b i, x⁆ ∘ₗ toEnd ℂ L V (b' i) =
      ∑ i, ∑ j, B (b j) ⁅x, b' i⁆ • (toEnd ℂ L V (b i) ∘ₗ toEnd ℂ L V (b' j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hskew : ⁅b j, x⁆ = -⁅x, b j⁆ := by rw [← lie_skew]
    rw [hskew, map_neg, LinearMap.neg_comp]
    ext v
    conv_lhs => rw [hexp1 j]
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB1 j i, neg_smul, neg_neg]
  rw [hsum1, hsum2, neg_add_cancel]

lemma exists_dual_basis_of_nondegenerate {L : Type*} [AddCommGroup L] [Module ℂ L]
    [FiniteDimensional ℂ L] (B : LinearMap.BilinForm ℂ L) (hB : B.Nondegenerate) (hBsym : B.IsSymm) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b b' : Basis ι ℂ L),
      ∀ i j, B (b i) (b' j) = if i = j then 1 else 0 := by
  let b := Module.finBasis ℂ L
  let e : L ≃ₗ[ℂ] Module.Dual ℂ L := B.toDual hB
  let b' : Basis (Fin (finrank ℂ L)) ℂ L := b.dualBasis.map e.symm
  refine ⟨Fin (finrank ℂ L), inferInstance, inferInstance, b, b', fun i j => ?_⟩
  rw [hBsym.eq]
  change (e (b' j)) (b i) = _
  have he : e (b' j) = b.dualBasis j := by simp [b']
  rw [he, Basis.dualBasis_apply_self]

lemma maxTriv_ne_bot_of_isNilpotent {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [Nontrivial V] [LieModule.IsNilpotent L V] :
    LieModule.maxTrivSubmodule ℂ L V ≠ ⊥ := by
  classical
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℂ L V).mp ‹LieModule.IsNilpotent L V›
  have h0 : LieModule.lowerCentralSeries ℂ L V 0 ≠ ⊥ := by
    rw [LieModule.lowerCentralSeries_zero]
    exact top_ne_bot
  let P : ℕ → Prop := fun n => LieModule.lowerCentralSeries ℂ L V n = ⊥
  let m := Nat.find (⟨k, hk⟩ : ∃ n, P n)
  have hm : LieModule.lowerCentralSeries ℂ L V m = ⊥ := Nat.find_spec (⟨k, hk⟩ : ∃ n, P n)
  have hm0 : m ≠ 0 := by
    intro h
    rw [h] at hm
    exact h0 hm
  obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hr : LieModule.lowerCentralSeries ℂ L V r ≠ ⊥ :=
    Nat.find_min (⟨k, hk⟩ : ∃ n, P n) (by omega)
  intro hbot
  apply hr
  rw [eq_bot_iff]
  intro v hv
  have hv_triv : v ∈ LieModule.maxTrivSubmodule ℂ L V := by
    intro x
    have hx : ⁅x, v⁆ ∈ LieModule.lowerCentralSeries ℂ L V (r + 1) := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hv
    rw [show r + 1 = m from hr_eq.symm, hm, LieSubmodule.mem_bot] at hx
    exact hx
  rwa [hbot] at hv_triv

lemma exists_isCompl_codim_one_of_isIrreducible {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsSemisimple ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [FiniteDimensional ℂ V] (A : LieSubmodule ℂ L V)
    [LieModule.IsIrreducible ℂ L A]
    (_hcodim : finrank ℂ (V ⧸ A) = 1)
    (htriv : ∀ x : L, ∀ v : V, ⁅x, v⁆ ∈ A) :
    ∃ C : LieSubmodule ℂ L V, IsCompl A C := by
  by_cases hA_triv : ∀ (x : L) (a : A), ⁅x, a⁆ = 0
  · have hV_triv : ∀ (x : L) (v : V), ⁅x, v⁆ = 0 := by
      have hcomm : ∀ (x y : L) (v : V), ⁅⁅x, y⁆, v⁆ = 0 := by
        intro x y v
        rw [lie_lie]
        have h1 : ⁅x, ⁅y, v⁆⁆ = 0 :=
          congr_arg Subtype.val (hA_triv x ⟨⁅y, v⁆, htriv y v⟩)
        have h2 : ⁅y, ⁅x, v⁆⁆ = 0 :=
          congr_arg Subtype.val (hA_triv y ⟨⁅x, v⁆, htriv x v⟩)
        rw [h1, h2, sub_self]
      intro x v
      have hx : x ∈ (⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆ : LieIdeal ℂ L).toSubmodule := by
        have htop : (⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆ : LieIdeal ℂ L) = ⊤ :=
          ideal_lie_self_eq ⊤
        rw [htop]
        trivial
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨a, b, rfl⟩
        exact hcomm a.1 b.1 v
      | zero => simp
      | add a b _ _ ha hb => rw [add_lie, ha, hb, add_zero]
      | smul c a _ ha => rw [smul_lie, ha, smul_zero]
    obtain ⟨Csub, hC⟩ := Submodule.exists_isCompl A.toSubmodule
    refine ⟨{ toSubmodule := Csub
              lie_mem := fun {x m} _ => by
                change ⁅x, m⁆ ∈ Csub
                rw [hV_triv x m]
                exact zero_mem Csub }, ?_⟩
    rw [← LieSubmodule.isCompl_toSubmodule]
    exact hC
  · push Not at hA_triv
    let K : LieIdeal ℂ L :=
      { carrier := {x : L | ∀ a : A, ⁅x, a⁆ = 0}
        add_mem' := fun hx hy a => by rw [add_lie, hx a, hy a, add_zero]
        zero_mem' := fun a => by simp
        smul_mem' := fun c x hx a => by rw [smul_lie, hx a, smul_zero]
        lie_mem := fun {x y} hy a => by
          rw [lie_lie]
          have h1 : ⁅y, ⁅x, a⁆⁆ = 0 := hy ⁅x, a⁆
          have h2 : ⁅x, ⁅y, a⁆⁆ = 0 := by rw [hy a, lie_zero]
          rw [h2, h1, sub_zero] }
    have : IsKilling ℂ L := inferInstance
    let S : LieIdeal ℂ L := K.killingCompl
    have hKS : IsCompl K S := LieIdeal.isCompl_killingCompl K
    have : LieAlgebra.IsSemisimple ℂ S := isSemisimple_of_ideal S
    have : LieAlgebra.IsSemisimple ℂ K := isSemisimple_of_ideal K
    have hK_V : ∀ (x : L), x ∈ K → ∀ v : V, ⁅x, v⁆ = 0 := by
      have hKcomm : ∀ x ∈ K, ∀ y ∈ K, ∀ v : V, ⁅⁅x, y⁆, v⁆ = 0 := by
        intro x hx y hy v
        rw [lie_lie]
        have h1 : ⁅x, ⁅y, v⁆⁆ = 0 := congr_arg Subtype.val (hx ⟨⁅y, v⁆, htriv y v⟩)
        have h2 : ⁅y, ⁅x, v⁆⁆ = 0 := congr_arg Subtype.val (hy ⟨⁅x, v⁆, htriv x v⟩)
        rw [h1, h2, sub_self]
      intro x hx v
      have hx' : x ∈ (⁅K, K⁆ : LieIdeal ℂ L).toSubmodule := by
        rw [ideal_lie_self_eq K]; exact hx
      clear hx
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hx'
      induction hx' using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨a, b, rfl⟩
        exact hKcomm a.1 a.2 b.1 b.2 v
      | zero => simp
      | add a b _ _ ha hb => rw [add_lie, ha, hb, add_zero]
      | smul c a _ ha => rw [smul_lie, ha, smul_zero]
    have hS_faith : ∀ x : S, (∀ a : A, ⁅(x : L), a⁆ = 0) → x = 0 := by
      intro x hx
      have hxbot : (x : L) ∈ K ⊓ S := ⟨hx, x.2⟩
      rw [hKS.inf_eq_bot, LieSubmodule.mem_bot] at hxbot
      exact Subtype.ext hxbot
    have hS_nontriv : Nontrivial S := by
      obtain ⟨x, a, hxa⟩ := hA_triv
      have hx : x ∈ K ⊔ S := by rw [hKS.sup_eq_top]; trivial
      rw [LieSubmodule.mem_sup] at hx
      obtain ⟨k, hk, s, hs, rfl⟩ := hx
      refine nontrivial_of_ne ⟨s, hs⟩ 0 ?_
      intro hs0
      have hs0' : s = 0 := congr_arg Subtype.val hs0
      apply hxa
      rw [hs0', add_zero]
      exact hk a
    have hA_irred_S : LieModule.IsIrreducible ℂ S A := by
      have : Nontrivial A := LieModule.nontrivial_of_isIrreducible ℂ L A
      refine LieModule.IsIrreducible.mk fun N hN => ?_
      let N' : LieSubmodule ℂ L A :=
        { toSubmodule := N.toSubmodule
          lie_mem := fun {x a} ha => by
            have hx : x ∈ K ⊔ S := by rw [hKS.sup_eq_top]; trivial
            rw [LieSubmodule.mem_sup] at hx
            obtain ⟨k, hk, s, hs, rfl⟩ := hx
            rw [add_lie, hk a, zero_add]
            exact N.lie_mem (x := ⟨s, hs⟩) ha }
      have hN' : N' ≠ ⊥ := by
        intro h
        apply hN
        ext a
        have := congr_arg (fun M : LieSubmodule ℂ L A => a ∈ M) h
        simpa [N'] using this
      have : Nontrivial N' := lieSubmodule_nontrivial_of_ne_bot hN'
      have htop : N' = ⊤ := LieSubmodule.eq_top_of_isIrreducible ℂ L A N'
      ext a
      have := congr_arg (fun M : LieSubmodule ℂ L A => a ∈ M) htop
      simpa [N'] using this
    let B : LinearMap.BilinForm ℂ S := LieModule.traceForm ℂ S A
    have hBsym : B.IsSymm := ⟨fun x y => (LieModule.traceForm_isSymm ℂ S A).eq x y⟩
    have hBinv : B.lieInvariant S := LieModule.traceForm_lieInvariant ℂ S A
    have hBnd : B.Nondegenerate := by
      refine hBsym.isRefl.nondegenerate_iff_separatingLeft.mpr ?_
      rw [LinearMap.separatingLeft_iff_ker_eq_bot]
      let J : LieIdeal ℂ S :=
        { toSubmodule := LinearMap.ker B
          lie_mem := fun {x y} hy => by
            change y ∈ LinearMap.ker B at hy
            change ⁅x, y⁆ ∈ LinearMap.ker B
            rw [LinearMap.mem_ker] at hy ⊢
            ext z
            change B ⁅x, y⁆ z = 0
            rw [hBinv x y z, LinearMap.congr_fun hy ⁅x, z⁆]
            simp }
      have hJ_nil : LieModule.IsNilpotent (LieAlgebra.derivedSeries ℂ J 1) A := by
        apply LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero
        ext x y
        change B (x : S) (y : S) = 0
        exact LinearMap.congr_fun x.2 (y : S)
      have : LieAlgebra.IsSemisimple ℂ J := isSemisimple_of_ideal J
      have hJ_der : LieAlgebra.derivedSeries ℂ J 1 = ⊤ :=
        derivedSeries_one_eq_top_of_isSemisimple
      have hJ_nil' : LieModule.IsNilpotent J A := by
        rw [LieModule.isNilpotent_iff_forall' (R := ℂ)]
        intro x
        have hx : x ∈ LieAlgebra.derivedSeries ℂ J 1 := by rw [hJ_der]; trivial
        exact (LieModule.isNilpotent_iff_forall' (R := ℂ)).mp hJ_nil ⟨x, hx⟩
      have : Nontrivial A := LieModule.nontrivial_of_isIrreducible ℂ L A
      have htriv_ne : LieModule.maxTrivSubmodule ℂ J A ≠ ⊥ := maxTriv_ne_bot_of_isNilpotent
      let T : LieSubmodule ℂ S A :=
        { toSubmodule := (LieModule.maxTrivSubmodule ℂ J A).toSubmodule
          lie_mem := fun {x a} ha => by
            intro y
            have hyx : ⁅(y : S), x⁆ ∈ J := lie_mem_left ℂ S J y x y.2
            change ⁅(y : S), ⁅x, a⁆⁆ = 0
            rw [leibniz_lie]
            have h1 : ⁅⁅(y : S), x⁆, a⁆ = 0 := ha ⟨⁅(y : S), x⁆, hyx⟩
            have h2 : ⁅(y : S), a⁆ = 0 := ha y
            rw [h1, h2, lie_zero, add_zero] }
      have hT_ne : T ≠ ⊥ := by
        intro h
        apply htriv_ne
        ext a
        have ha : a ∈ T ↔ a ∈ (⊥ : LieSubmodule ℂ S A) := by rw [h]
        exact ha
      have : Nontrivial T := lieSubmodule_nontrivial_of_ne_bot hT_ne
      have hT_top : T = ⊤ := LieSubmodule.eq_top_of_isIrreducible ℂ S A T
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      apply hS_faith x
      intro a
      have ha : a ∈ T := by rw [hT_top]; trivial
      exact ha ⟨x, hx⟩
    obtain ⟨ι, _, _, b, b', hdual⟩ := exists_dual_basis_of_nondegenerate B hBnd hBsym
    let CV : Module.End ℂ V := ∑ i, toEnd ℂ S V (b i) ∘ₗ toEnd ℂ S V (b' i)
    have hCV_comm_S : ∀ x : S, CV ∘ₗ toEnd ℂ S V x = toEnd ℂ S V x ∘ₗ CV :=
      lie_dual_basis_casimir_comm B hBinv ι b b' hdual
    have hCV_comm_L : ∀ x : L, CV ∘ₗ toEnd ℂ L V x = toEnd ℂ L V x ∘ₗ CV := by
      intro x
      have hx : x ∈ K ⊔ S := by rw [hKS.sup_eq_top]; trivial
      rw [LieSubmodule.mem_sup] at hx
      obtain ⟨k, hk, s, hs, rfl⟩ := hx
      ext v
      have hk1 : ⁅k, v⁆ = 0 := hK_V k hk v
      have hk2 : ⁅k, CV v⁆ = 0 := hK_V k hk (CV v)
      have hs_eq : CV ⁅s, v⁆ = ⁅s, CV v⁆ := LinearMap.congr_fun (hCV_comm_S ⟨s, hs⟩) v
      change CV ⁅k + s, v⁆ = ⁅k + s, CV v⁆
      rw [add_lie, add_lie, hk1, hk2, zero_add, zero_add, hs_eq]
    let CV_hom : V →ₗ⁅ℂ, L⁆ V :=
      { toLinearMap := CV
        map_lie' := fun {x v} => by
          have := LinearMap.congr_fun (hCV_comm_L x) v
          simpa using this }
    have hCV_mem_A : ∀ v : V, CV v ∈ A := by
      intro v
      have hCVv : CV v = ∑ i, ⁅(b i : L), ⁅(b' i : L), v⁆⁆ := by
        simp [CV]
      rw [hCVv]
      exact sum_mem fun i _ => htriv (b i : L) ⁅(b' i : L), v⁆
    let CA_hom : A →ₗ⁅ℂ, L⁆ A :=
      { toFun := fun a => ⟨CV a.1, hCV_mem_A a.1⟩
        map_add' := fun a₁ a₂ => Subtype.ext (map_add CV a₁.1 a₂.1)
        map_smul' := fun c a => Subtype.ext (map_smul CV c a.1)
        map_lie' := fun {x a} => Subtype.ext (CV_hom.map_lie x a.1) }
    obtain ⟨α, hα⟩ := schur_end_eq_smul_id CA_hom
    have hCA_eq : (CA_hom : Module.End ℂ A) = ∑ i, toEnd ℂ S A (b i) ∘ₗ toEnd ℂ S A (b' i) := by
      ext ⟨a, ha⟩
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, toEnd_apply_apply]
      change CV a = ↑(∑ i, ⁅b i, ⁅b' i, (⟨a, ha⟩ : A)⁆⁆)
      simp [CV]
    have htrace : LinearMap.trace ℂ A (CA_hom : Module.End ℂ A) = (finrank ℂ S : ℂ) := by
      rw [hCA_eq, map_sum]
      have hterm : ∀ i : ι, LinearMap.trace ℂ A (toEnd ℂ S A (b i) ∘ₗ toEnd ℂ S A (b' i)) = 1 := by
        intro i
        change B (b i) (b' i) = 1
        simp [hdual]
      simp [hterm, finrank_eq_card_basis b]
    have htrace2 : LinearMap.trace ℂ A (CA_hom : Module.End ℂ A) = α * (finrank ℂ A : ℂ) := by
      rw [show (CA_hom : Module.End ℂ A) = α • LinearMap.id from hα, map_smul,
        LinearMap.trace_id, smul_eq_mul]
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at htrace2
      have hSpos : 0 < finrank ℂ S := Module.finrank_pos
      have : (finrank ℂ S : ℂ) = 0 := htrace.symm.trans htrace2
      exact hSpos.ne' (Nat.cast_eq_zero.mp this)
    refine ⟨CV_hom.ker, ?_⟩
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      intro v ⟨hvA, hvker⟩
      have h1 : CA_hom ⟨v, hvA⟩ = 0 := Subtype.ext hvker
      have h2 : CA_hom ⟨v, hvA⟩ = α • (⟨v, hvA⟩ : A) := by
        have := LinearMap.congr_fun hα ⟨v, hvA⟩
        simpa using this
      rw [h2] at h1
      have h3 : (⟨v, hvA⟩ : A) = 0 := (smul_eq_zero.mp h1).resolve_left hα_ne
      exact congr_arg Subtype.val h3
    · rw [eq_top_iff]
      intro v _
      rw [LieSubmodule.mem_sup]
      refine ⟨α⁻¹ • CV v, Submodule.smul_mem A.toSubmodule α⁻¹ (hCV_mem_A v),
        v - α⁻¹ • CV v, ?_, by abel⟩
      change CV (v - α⁻¹ • CV v) = 0
      rw [map_sub, map_smul]
      have hCV2 : CV (CV v) = α • CV v := by
        have := LinearMap.congr_fun hα ⟨CV v, hCV_mem_A v⟩
        exact congr_arg Subtype.val this
      rw [hCV2, smul_smul, inv_mul_cancel₀ hα_ne, one_smul, sub_self]

lemma exists_isCompl_codim_one {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsSemisimple ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [FiniteDimensional ℂ V] (A : LieSubmodule ℂ L V)
    (hcodim : finrank ℂ (V ⧸ A) = 1)
    (htriv : ∀ x : L, ∀ v : V, ⁅x, v⁆ ∈ A) :
    ∃ C : LieSubmodule ℂ L V, IsCompl A C := by
  generalize hn : finrank ℂ A = n
  induction n using Nat.strong_induction_on generalizing V A with
  | h n ih =>
    by_cases hAbot : A = ⊥
    · subst hAbot
      exact ⟨⊤, isCompl_bot_top⟩
    have : Nontrivial A := lieSubmodule_nontrivial_of_ne_bot hAbot
    by_cases hAirred : LieModule.IsIrreducible ℂ L A
    · exact exists_isCompl_codim_one_of_isIrreducible A hcodim htriv
    · have hB_ex : ∃ B : LieSubmodule ℂ L A, B ≠ ⊥ ∧ B ≠ ⊤ := by
        by_contra h
        push Not at h
        exact hAirred (LieModule.IsIrreducible.mk h)
      obtain ⟨B, hBbot, hBtop⟩ := hB_ex
      let B' : LieSubmodule ℂ L V := B.map A.incl
      have hB'leA : B' ≤ A := by
        rintro _ ⟨a, -, rfl⟩
        exact a.2
      have hB'ltA : B' < A := by
        refine lt_of_le_of_ne hB'leA fun heq => hBtop ?_
        rw [eq_top_iff]
        intro a _
        have ha : (a : V) ∈ B' := by rw [heq]; exact a.2
        rcases ha with ⟨b, hb, hba⟩
        have : b = a := Subtype.ext hba
        rwa [← this]
      let Q := V ⧸ B'
      let mkB : V →ₗ⁅ℂ, L⁆ Q := LieSubmodule.Quotient.mk' B'
      let A' : LieSubmodule ℂ L Q := A.map mkB
      have hrankA' : finrank ℂ A' < n := by
        rw [← hn]
        let fA : A →ₗ[ℂ] Q := mkB.toLinearMap.domRestrict A.toSubmodule
        have hker : LinearMap.ker fA = B.toSubmodule := by
          ext ⟨a, ha⟩
          change mkB a = 0 ↔ (⟨a, ha⟩ : A) ∈ B
          have hmk : mkB a = 0 ↔ a ∈ B' := by
            rw [← LieModuleHom.mem_ker, LieSubmodule.Quotient.mk'_ker]
          rw [hmk]
          refine ⟨fun h => ?_, fun h => ⟨⟨a, ha⟩, h, rfl⟩⟩
          rcases h with ⟨b, hb, hba⟩
          have : b = ⟨a, ha⟩ := Subtype.ext hba
          rwa [← this]
        have hrange : LinearMap.range fA = A'.toSubmodule := by
          ext q
          change (∃ a : A, mkB a.1 = q) ↔ ∃ y ∈ A, mkB y = q
          exact ⟨fun ⟨a, ha⟩ => ⟨a.1, a.2, ha⟩, fun ⟨y, hy, hq⟩ => ⟨⟨y, hy⟩, hq⟩⟩
        have hnull := LinearMap.finrank_range_add_finrank_ker fA
        rw [hrange, hker] at hnull
        have : Nontrivial B := lieSubmodule_nontrivial_of_ne_bot hBbot
        have hBpos : 0 < finrank ℂ B := Module.finrank_pos
        change finrank ℂ A' + finrank ℂ B = finrank ℂ A at hnull
        omega
      have hcodimA' : finrank ℂ (Q ⧸ A') = 1 := by
        let qmap : Q →ₗ[ℂ] (V ⧸ A) :=
          Submodule.mapQ B'.toSubmodule A.toSubmodule LinearMap.id hB'leA
        have hqsurj : Function.Surjective qmap := by
          intro z
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective A.toSubmodule z
          exact ⟨Submodule.Quotient.mk v, rfl⟩
        have hqker : LinearMap.ker qmap = A'.toSubmodule := by
          ext q
          obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' B' q
          change (Submodule.Quotient.mk v : V ⧸ A) = 0 ↔ ∃ y ∈ A, mkB y = mkB v
          rw [Submodule.Quotient.mk_eq_zero]
          constructor
          · intro hv; exact ⟨v, hv, rfl⟩
          · rintro ⟨y, hy, hyv⟩
            have hsub : y - v ∈ B' := by
              rw [← LieSubmodule.Quotient.mk'_ker (N := B'), LieModuleHom.mem_ker]
              change mkB (y - v) = 0
              rw [map_sub, hyv, sub_self]
            have hv_eq : v = y - (y - v) := by abel
            rw [hv_eq]
            exact sub_mem hy (hB'leA hsub)
        let e2 : (Q ⧸ A') ≃ₗ[ℂ] (V ⧸ A) :=
          (Submodule.quotEquivOfEq A'.toSubmodule (LinearMap.ker qmap) hqker.symm).trans
            (LinearMap.quotKerEquivOfSurjective qmap hqsurj)
        exact e2.finrank_eq.trans hcodim
      have htrivA' : ∀ x : L, ∀ q : Q, ⁅x, q⁆ ∈ A' := by
        intro x q
        obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' B' q
        exact ⟨⁅x, v⁆, htriv x v, (mkB.map_lie x v).symm⟩
      obtain ⟨C1, hC1⟩ := ih (finrank ℂ A') hrankA' A' hcodimA' htrivA' rfl
      let V1 : LieSubmodule ℂ L V := C1.comap mkB
      let B1 : LieSubmodule ℂ L V1 :=
        { toSubmodule := B'.toSubmodule.comap V1.toSubmodule.subtype
          lie_mem := fun {x v} hv => B'.lie_mem hv }
      have hB'leV1 : B' ≤ V1 := by
        intro v hv
        change mkB v ∈ C1
        have h0 : mkB v = 0 := by
          rw [← LieModuleHom.mem_ker, LieSubmodule.Quotient.mk'_ker]; exact hv
        rw [h0]
        exact zero_mem C1
      have hrankB1 : finrank ℂ B1 < n := by
        rw [← hn]
        have heq1 : finrank ℂ B1 = finrank ℂ B' := by
          let e : B1 ≃ₗ[ℂ] B' :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, hB'leV1 y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          exact e.finrank_eq
        rw [heq1]
        exact Submodule.finrank_lt_finrank_of_lt hB'ltA
      have hcodimB1 : finrank ℂ (V1 ⧸ B1) = 1 := by
        have hC1_dim : finrank ℂ C1 = 1 := by
          have h1 : finrank ℂ A' + finrank ℂ C1 = finrank ℂ Q :=
            Submodule.finrank_add_eq_of_isCompl (LieSubmodule.isCompl_toSubmodule.mpr hC1)
          have h2 : finrank ℂ (Q ⧸ A') + finrank ℂ A' = finrank ℂ Q :=
            Submodule.finrank_quotient_add_finrank A'.toSubmodule
          rw [hcodimA'] at h2
          omega
        let φ : V1 →ₗ[ℂ] C1 :=
          { toFun := fun v => ⟨mkB v.1, v.2⟩
            map_add' := fun u v => Subtype.ext (map_add mkB u.1 v.1)
            map_smul' := fun c v => Subtype.ext (map_smul mkB c v.1) }
        have hφ_surj : Function.Surjective φ := by
          intro ⟨q, hq⟩
          obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' B' q
          exact ⟨⟨v, hq⟩, rfl⟩
        have hφ_ker : LinearMap.ker φ = B1.toSubmodule := by
          ext ⟨v, hv⟩
          have h1 : (⟨v, hv⟩ : V1) ∈ LinearMap.ker φ ↔ mkB v = 0 := by
            simp [φ, Subtype.ext_iff]
          rw [h1]
          change mkB v = 0 ↔ v ∈ B'
          rw [← LieModuleHom.mem_ker, LieSubmodule.Quotient.mk'_ker]
        let hquot : (V1 ⧸ B1) ≃ₗ[ℂ] C1 :=
          (Submodule.quotEquivOfEq B1.toSubmodule (LinearMap.ker φ) hφ_ker.symm).trans
            (LinearMap.quotKerEquivOfSurjective φ hφ_surj)
        rw [hquot.finrank_eq, hC1_dim]
      have htrivB1 : ∀ x : L, ∀ v : V1, ⁅x, v⁆ ∈ B1 := by
        intro x v
        change ⁅x, (v : V)⁆ ∈ B'
        rw [← LieSubmodule.Quotient.mk'_ker (N := B'), LieModuleHom.mem_ker]
        have h1 : mkB ⁅x, (v : V)⁆ ∈ A' := ⟨⁅x, (v : V)⁆, htriv x v, rfl⟩
        have h2 : mkB ⁅x, (v : V)⁆ ∈ C1 := by
          rw [mkB.map_lie]
          exact C1.lie_mem v.2
        have h3 : mkB ⁅x, (v : V)⁆ ∈ A' ⊓ C1 := ⟨h1, h2⟩
        rwa [hC1.inf_eq_bot, LieSubmodule.mem_bot] at h3
      obtain ⟨C2, hC2⟩ := ih (finrank ℂ B1) hrankB1 B1 hcodimB1 htrivB1 rfl
      let C : LieSubmodule ℂ L V := C2.map V1.incl
      refine ⟨C, ?_⟩
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      constructor
      · rw [eq_bot_iff]
        rintro v ⟨hvA, ⟨u, huC2, rfl⟩⟩
        have hqA : mkB (u : V) ∈ A' := ⟨u, hvA, rfl⟩
        have hqC1 : mkB (u : V) ∈ C1 := u.2
        have hq0 : mkB (u : V) = 0 := by
          have hm : mkB (u : V) ∈ A' ⊓ C1 := ⟨hqA, hqC1⟩
          rwa [hC1.inf_eq_bot, LieSubmodule.mem_bot] at hm
        have huB1 : u ∈ B1 := by
          change (u : V) ∈ B'
          rw [← LieSubmodule.Quotient.mk'_ker (N := B'), LieModuleHom.mem_ker]
          exact hq0
        have hu0 : u ∈ B1 ⊓ C2 := ⟨huB1, huC2⟩
        rw [hC2.inf_eq_bot, LieSubmodule.mem_bot] at hu0
        exact congr_arg Subtype.val hu0
      · rw [eq_top_iff]
        intro v _
        have hq : mkB v ∈ A' ⊔ C1 := by rw [hC1.sup_eq_top]; trivial
        rw [LieSubmodule.mem_sup] at hq
        obtain ⟨_, ⟨a, ha, rfl⟩, c, hcC1, hac⟩ := hq
        obtain ⟨w, rfl⟩ := LieSubmodule.Quotient.surjective_mk' B' c
        have hwV1 : w ∈ V1 := hcC1
        have hvaw : v - (a + w) ∈ B' := by
          rw [← LieSubmodule.Quotient.mk'_ker (N := B'), LieModuleHom.mem_ker]
          have hac' : mkB a + mkB w = mkB v := hac
          change mkB (v - (a + w)) = 0
          rw [map_sub, map_add, hac', sub_self]
        have hu : (⟨w, hwV1⟩ : V1) ∈ B1 ⊔ C2 := by rw [hC2.sup_eq_top]; trivial
        rw [LieSubmodule.mem_sup] at hu
        obtain ⟨b1, hb1, c2, hc2, hbc⟩ := hu
        have hw_eq : w = (b1 : V) + (c2 : V) := congr_arg (fun z : V1 => (z : V)) hbc.symm
        rw [LieSubmodule.mem_sup]
        refine ⟨(v - (a + w)) + a + (b1 : V),
          add_mem (add_mem (hB'leA hvaw) ha) (hB'leA hb1),
          (c2 : V), ⟨c2, hc2, rfl⟩, ?_⟩
        rw [hw_eq]; abel

theorem exists_isCompl_of_isSemisimple {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsSemisimple ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [FiniteDimensional ℂ V] (N : LieSubmodule ℂ L V) :
    ∃ N' : LieSubmodule ℂ L V, IsCompl N N' := by
  by_cases hNtop : N = ⊤
  · subst hNtop
    exact ⟨⊥, isCompl_top_bot⟩
  let Q := V ⧸ N
  let πHom : V →ₗ⁅ℂ, L⁆ Q := LieSubmodule.Quotient.mk' N
  let π : V →ₗ[ℂ] Q := πHom.toLinearMap
  have hQ_nontriv : Nontrivial Q := by
    rw [nontrivial_iff]
    have : ∃ v : V, v ∉ N := by
      by_contra h
      push Not at h
      exact hNtop (eq_top_iff.mpr fun v _ => h v)
    obtain ⟨v, hv⟩ := this
    refine ⟨πHom v, 0, ?_⟩
    intro h0
    have : v ∈ N := by rw [← LieSubmodule.Quotient.mk'_ker (N := N), LieModuleHom.mem_ker]; exact h0
    exact hv this
  have hπ_lie : ∀ (x : L) (v : V), π ⁅x, v⁆ = ⁅x, π v⁆ := fun x v => πHom.map_lie x v
  let B : LieSubmodule ℂ L (Q →ₗ[ℂ] V) :=
    { carrier := {f | ∃ c : ℂ, π ∘ₗ f = c • LinearMap.id}
      add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ + c₂, by rw [LinearMap.comp_add, h₁, h₂, add_smul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun a f ⟨c, hc⟩ => ⟨a * c, by rw [LinearMap.comp_smul, hc, smul_smul]⟩
      lie_mem := fun {x f} ⟨c, hc⟩ => by
        refine ⟨0, ?_⟩
        rw [zero_smul]
        ext q
        change π (⁅x, f q⁆ - f ⁅x, q⁆) = 0
        rw [map_sub, hπ_lie]
        have h1 : π (f q) = c • q := by simpa using LinearMap.congr_fun hc q
        have h2 : π (f ⁅x, q⁆) = c • ⁅x, q⁆ := by simpa using LinearMap.congr_fun hc ⁅x, q⁆
        rw [h1, h2, lie_smul, sub_self] }
  let A : LieSubmodule ℂ L B :=
    { carrier := {f : B | π ∘ₗ f.1 = 0}
      add_mem' := fun {f g} hf hg => by
        change π ∘ₗ (f.1 + g.1) = 0; rw [LinearMap.comp_add, hf, hg, add_zero]
      zero_mem' := by change π ∘ₗ 0 = 0; simp
      smul_mem' := fun a f hf => by
        change π ∘ₗ (a • f.1) = 0; rw [LinearMap.comp_smul, hf, smul_zero]
      lie_mem := fun {x f} hf => by
        change π ∘ₗ ⁅x, f.1⁆ = 0
        ext q
        change π (⁅x, f.1 q⁆ - f.1 ⁅x, q⁆) = 0
        rw [map_sub, hπ_lie]
        have h1 : π (f.1 q) = 0 := by simpa using LinearMap.congr_fun hf q
        have h2 : π (f.1 ⁅x, q⁆) = 0 := by simpa using LinearMap.congr_fun hf ⁅x, q⁆
        rw [h1, h2, lie_zero, sub_self] }
  have hscalar_uniq : ∀ (c₁ c₂ : ℂ), c₁ • (LinearMap.id : Q →ₗ[ℂ] Q) = c₂ • LinearMap.id → c₁ = c₂ := by
    intro c₁ c₂ h
    obtain ⟨q, hq⟩ := exists_ne (0 : Q)
    have hq' : c₁ • q = c₂ • q := by simpa using LinearMap.congr_fun h q
    exact smul_left_injective ℂ hq hq'
  let scalarMap : B →ₗ[ℂ] ℂ :=
    { toFun := fun f => f.2.choose
      map_add' := fun f g => by
        apply hscalar_uniq
        have hf : π ∘ₗ f.1 = f.2.choose • LinearMap.id := f.2.choose_spec
        have hg : π ∘ₗ g.1 = g.2.choose • LinearMap.id := g.2.choose_spec
        have hfg : π ∘ₗ (f.1 + g.1) = (f + g).2.choose • LinearMap.id := (f + g).2.choose_spec
        rw [← hfg, add_smul, ← hf, ← hg]
        ext q; simp
      map_smul' := fun a f => by
        apply hscalar_uniq
        have hf : π ∘ₗ f.1 = f.2.choose • LinearMap.id := f.2.choose_spec
        have haf : π ∘ₗ (a • f.1) = (a • f).2.choose • LinearMap.id := (a • f).2.choose_spec
        rw [← haf, RingHom.id_apply, smul_eq_mul, mul_smul, ← hf]
        ext q; simp }
  have hker_scalar : LinearMap.ker scalarMap = A.toSubmodule := by
    ext f
    simp only [LinearMap.mem_ker, LieSubmodule.mem_toSubmodule]
    change f.2.choose = 0 ↔ π ∘ₗ f.1 = 0
    have hf : π ∘ₗ f.1 = f.2.choose • LinearMap.id := f.2.choose_spec
    constructor
    · intro h0; rw [h0, zero_smul] at hf; exact hf
    · intro h0; apply hscalar_uniq; rw [← hf, h0, zero_smul]
  have hsurj_scalar : Function.Surjective scalarMap := by
    obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (LieSubmodule.Quotient.surjective_mk' N))
    intro c
    have hsB : s ∈ B := ⟨1, by simpa using hs⟩
    have hsc : scalarMap ⟨s, hsB⟩ = 1 := by
      apply hscalar_uniq
      have hspec : π ∘ₗ s = scalarMap ⟨s, hsB⟩ • LinearMap.id := hsB.choose_spec
      rw [one_smul, ← hspec, hs]
    refine ⟨c • ⟨s, hsB⟩, ?_⟩
    rw [map_smul, hsc, smul_eq_mul, mul_one]
  have hcodim : finrank ℂ (B ⧸ A) = 1 := by
    let e : (B ⧸ A) ≃ₗ[ℂ] ℂ :=
      (Submodule.quotEquivOfEq A.toSubmodule (LinearMap.ker scalarMap) hker_scalar.symm).trans
        (LinearMap.quotKerEquivOfSurjective scalarMap hsurj_scalar)
    rw [e.finrank_eq, Module.finrank_self]
  have htriv : ∀ x : L, ∀ f : B, ⁅x, f⁆ ∈ A := by
    intro x f
    change π ∘ₗ ⁅x, f.1⁆ = 0
    obtain ⟨c, hc⟩ := f.2
    ext q
    change π (⁅x, f.1 q⁆ - f.1 ⁅x, q⁆) = 0
    rw [map_sub, hπ_lie]
    have h1 : π (f.1 q) = c • q := by simpa using LinearMap.congr_fun hc q
    have h2 : π (f.1 ⁅x, q⁆) = c • ⁅x, q⁆ := by simpa using LinearMap.congr_fun hc ⁅x, q⁆
    rw [h1, h2, lie_smul, sub_self]
  obtain ⟨C, hC⟩ := exists_isCompl_codim_one A hcodim htriv
  obtain ⟨g, hg⟩ := hsurj_scalar 1
  have hgAC : g ∈ A ⊔ C := by rw [hC.sup_eq_top]; trivial
  rw [LieSubmodule.mem_sup] at hgAC
  obtain ⟨a, ha, f, hfC, haf⟩ := hgAC
  have hsf : scalarMap f = 1 := by
    have hsa : scalarMap a = 0 := by rw [← LinearMap.mem_ker, hker_scalar]; exact ha
    rw [← hg, ← haf, map_add, hsa, zero_add]
  have hf_sec : π ∘ₗ f.1 = LinearMap.id := by
    have hspec : π ∘ₗ f.1 = scalarMap f • LinearMap.id := f.2.choose_spec
    rw [hspec, hsf, one_smul]
  have hf_lie : ∀ x : L, ⁅x, f.1⁆ = 0 := by
    intro x
    have h1 : ⁅x, f⁆ ∈ A ⊓ C := ⟨htriv x f, C.lie_mem hfC⟩
    rw [hC.inf_eq_bot, LieSubmodule.mem_bot] at h1
    exact congr_arg Subtype.val h1
  let sHom : Q →ₗ⁅ℂ, L⁆ V :=
    { toLinearMap := f.1
      map_lie' := fun {x q} => by
        have h0 := LinearMap.congr_fun (hf_lie x) q
        change ⁅x, f.1 q⁆ - f.1 ⁅x, q⁆ = 0 at h0
        exact (sub_eq_zero.mp h0).symm }
  refine ⟨sHom.range, ?_⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    rintro v ⟨hvN, ⟨q, rfl⟩⟩
    have hq : π (f.1 q) = q := by simpa using LinearMap.congr_fun hf_sec q
    have h0 : π (f.1 q) = 0 := by
      change πHom (f.1 q) = 0
      rw [← LieModuleHom.mem_ker, LieSubmodule.Quotient.mk'_ker]
      exact hvN
    rw [h0] at hq
    simp [sHom, ← hq]
  · rw [eq_top_iff]
    intro v _
    rw [LieSubmodule.mem_sup]
    refine ⟨v - f.1 (π v), ?_, f.1 (π v), ⟨π v, rfl⟩, by abel⟩
    have hkerN : v - f.1 (π v) ∈ πHom.ker := by
      change π (v - f.1 (π v)) = 0
      rw [map_sub]
      have h1 : π (f.1 (π v)) = π v := by simpa using LinearMap.congr_fun hf_sec (π v)
      rw [h1, sub_self]
    rwa [LieSubmodule.Quotient.mk'_ker] at hkerN

end WeylCompleteReducibility

section Sl2Theory

lemma isSl2Triple_linearIndependent {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {h e f : L} (t : IsSl2Triple h e f) :
    LinearIndependent ℂ ![h, e, f] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • h + g 1 • e + g 2 • f = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hg
  have h1 : ⁅h, g 0 • h + g 1 • e + g 2 • f⁆ = 0 := by rw [hsum, lie_zero]
  have h1' : (2 * g 1) • e - (2 * g 2) • f = 0 := by
    rw [lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_self, smul_zero, zero_add,
      t.lie_h_e_smul ℂ, t.lie_lie_smul_f ℂ] at h1
    simpa [smul_smul, mul_comm, sub_eq_add_neg] using h1
  have h2 : ⁅h, (2 * g 1) • e - (2 * g 2) • f⁆ = 0 := by rw [h1', lie_zero]
  have h2' : (4 * g 1) • e + (4 * g 2) • f = 0 := by
    rw [lie_sub, lie_smul, lie_smul, t.lie_h_e_smul ℂ, t.lie_lie_smul_f ℂ] at h2
    have h2'' : (2 * g 1 * 2) • e + (2 * g 2 * 2) • f = 0 := by
      simpa [smul_smul, sub_neg_eq_add] using h2
    convert h2'' using 1
    module
  have he0 : g 1 = 0 := by
    have hadd : (8 * g 1) • e = 0 := by
      have hcomb := congr_arg₂ (· + ·) (congr_arg ((2 : ℂ) • ·) h1') h2'
      simp only [smul_sub, smul_smul, smul_zero, add_zero] at hcomb
      calc (8 * g 1) • e = (2 * (2 * g 1)) • e - (2 * (2 * g 2)) • f +
            ((4 * g 1) • e + (4 * g 2) • f) := by module
        _ = 0 := hcomb
    have := (smul_eq_zero.mp hadd).resolve_right t.e_ne_zero
    exact mul_eq_zero.mp this |>.resolve_left (by norm_num)
  have hf0 : g 2 = 0 := by
    rw [he0, mul_zero, zero_smul, zero_sub, neg_eq_zero] at h1'
    have := (smul_eq_zero.mp h1').resolve_right t.f_ne_zero
    exact mul_eq_zero.mp this |>.resolve_left (by norm_num)
  have hh0 : g 0 = 0 := by
    rw [he0, hf0, zero_smul, zero_smul, add_zero, add_zero] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right t.h_ne_zero
  intro i
  fin_cases i
  · exact hh0
  · exact he0
  · exact hf0

lemma isSemisimple_sl2Subalgebra {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {h e f : L} (t : IsSl2Triple h e f) :
    let S := t.toLieSubalgebra ℂ
    FiniteDimensional ℂ S ∧ LieAlgebra.IsSemisimple ℂ S := by
  intro S
  have hh : h ∈ S := Submodule.subset_span (by simp)
  have he : e ∈ S := Submodule.subset_span (by simp)
  have hf : f ∈ S := Submodule.subset_span (by simp)
  let v : Fin 3 → S := ![⟨h, hh⟩, ⟨e, he⟩, ⟨f, hf⟩]
  have hv_li : LinearIndependent ℂ v := by
    have hcomp : S.toSubmodule.subtype ∘ v = ![h, e, f] := by
      ext i; fin_cases i <;> rfl
    exact LinearIndependent.of_comp S.toSubmodule.subtype
      (by rw [hcomp]; exact isSl2Triple_linearIndependent t)
  have hv_sp : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨c₁, c₂, c₃, hx⟩ := (IsSl2Triple.mem_toLieSubalgebra_iff (R := ℂ) (t := t)).mp x.2
    have hx' : x = c₃ • v 0 + c₁ • v 1 + c₂ • v 2 := by
      apply Subtype.ext
      change (x : L) = c₃ • h + c₁ • e + c₂ • f
      rw [t.lie_e_f] at hx
      rw [hx]; abel
    rw [hx']
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  let b : Basis (Fin 3) ℂ S := Basis.mk hv_li (le_of_eq hv_sp.symm)
  have : FiniteDimensional ℂ S := Module.Finite.of_basis b
  refine ⟨inferInstance, ?_⟩
  have hb0 : b 0 = ⟨h, hh⟩ := by simp [b, v]
  have hb1 : b 1 = ⟨e, he⟩ := by simp [b, v]
  have hb2 : b 2 = ⟨f, hf⟩ := by simp [b, v]
  have hbr00 : ⁅b 0, b 0⁆ = 0 := lie_self _
  have hbr01 : ⁅b 0, b 1⁆ = (2 : ℂ) • b 1 := by
    ext; simp [hb0, hb1, t.lie_h_e_smul ℂ]
  have hbr02 : ⁅b 0, b 2⁆ = (-2 : ℂ) • b 2 := by
    ext; simp [hb0, hb2, t.lie_lie_smul_f ℂ]
  have hbr10 : ⁅b 1, b 0⁆ = (-2 : ℂ) • b 1 := by rw [← lie_skew, hbr01]; simp
  have hbr11 : ⁅b 1, b 1⁆ = 0 := lie_self _
  have hbr12 : ⁅b 1, b 2⁆ = b 0 := by ext; simp [hb0, hb1, hb2, t.lie_e_f]
  have hbr20 : ⁅b 2, b 0⁆ = (2 : ℂ) • b 2 := by rw [← lie_skew, hbr02]; simp
  have hbr21 : ⁅b 2, b 1⁆ = -b 0 := by rw [← lie_skew, hbr12]
  have hbr22 : ⁅b 2, b 2⁆ = 0 := lie_self _
  have hK : IsKilling ℂ S := by
    constructor
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    have hx' : ∀ y : S, killingForm ℂ S x y = 0 := fun y => by
      have := (LieIdeal.mem_killingCompl ℂ S ⊤).mp hx y (LieSubmodule.mem_top y)
      rwa [LieModule.traceForm_comm] at this
    have hmat : ∀ u w : S, killingForm ℂ S u w =
        ∑ i : Fin 3, b.repr ⁅u, ⁅w, b i⁆⁆ i := by
      intro u w
      change LinearMap.trace ℂ S (ad ℂ S u ∘ₗ ad ℂ S w) = _
      rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [LinearMap.toMatrix_apply]
    have hx0 := hx' (b 0)
    have hx1 := hx' (b 1)
    have hx2 := hx' (b 2)
    have hdecomp : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 + b.repr x 2 • b 2 := by
      conv_lhs => rw [← b.sum_repr x]
      rw [Fin.sum_univ_three]
    have hcalc0 : killingForm ℂ S x (b 0) = 8 * b.repr x 0 := by
      rw [hmat, Fin.sum_univ_three, hdecomp]
      simp [hbr01, hbr02, hbr12, hbr21,
        add_lie, smul_lie, lie_smul, map_add, map_smul, map_neg]
      ring
    have hcalc1 : killingForm ℂ S x (b 1) = 4 * b.repr x 2 := by
      rw [hmat, Fin.sum_univ_three, hdecomp]
      simp [hbr01, hbr10, hbr12, hbr20, hbr21,
        add_lie, smul_lie, lie_smul, map_add, map_smul, map_neg]
      ring
    have hcalc2 : killingForm ℂ S x (b 2) = 4 * b.repr x 1 := by
      rw [hmat, Fin.sum_univ_three, hdecomp]
      simp [hbr02, hbr10, hbr12, hbr20, hbr21,
        add_lie, smul_lie, lie_smul, map_add, map_smul, map_neg]
      ring
    rw [hcalc0] at hx0
    rw [hcalc1] at hx1
    rw [hcalc2] at hx2
    have hc0 : b.repr x 0 = 0 := by linear_combination hx0 / 8
    have hc2 : b.repr x 2 = 0 := by linear_combination hx1 / 4
    have hc1 : b.repr x 1 = 0 := by linear_combination hx2 / 4
    rw [hdecomp, hc0, hc1, hc2]; simp
  exact inferInstance

lemma isSl2Triple_pow_f_lie_h {L W : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
    {h e f : L} (t : IsSl2Triple h e f) {u : W} {μ : ℂ} (hu : ⁅h, u⁆ = μ • u) (k : ℕ) :
    ⁅h, (toEnd ℂ L W f ^ k) u⁆ = (μ - 2 * k) • (toEnd ℂ L W f ^ k) u := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply, leibniz_lie, ih,
      t.lie_lie_smul_f ℂ, neg_lie, smul_lie, lie_smul]
    push_cast
    module

lemma isSl2Triple_pow_f_lie_e {L W : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
    {h e f : L} (t : IsSl2Triple h e f) {u : W} {μ : ℂ}
    (hu_h : ⁅h, u⁆ = μ • u) (hu_e : ⁅e, u⁆ = 0) (k : ℕ) :
    ⁅e, (toEnd ℂ L W f ^ (k + 1)) u⁆ = ((k + 1 : ℂ) * (μ - k)) • (toEnd ℂ L W f ^ k) u := by
  induction k with
  | zero =>
    simp only [pow_one, pow_zero, Module.End.one_apply, toEnd_apply_apply, leibniz_lie,
      t.lie_e_f, hu_h, hu_e, lie_zero, add_zero, Nat.cast_zero, sub_zero, zero_add, one_mul]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply, leibniz_lie, t.lie_e_f,
      isSl2Triple_pow_f_lie_h t hu_h (k + 1), ih, lie_smul]
    rw [show ⁅f, (toEnd ℂ L W f ^ k) u⁆ = (toEnd ℂ L W f ^ (k + 1)) u by
      rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply]]
    push_cast
    module

lemma isSl2Triple_toEnd_h_diag_and_int_eigs {L W : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
    [FiniteDimensional ℂ W]
    {h e f : L} (t : IsSl2Triple h e f) :
    (⨆ μ : ℂ, (toEnd ℂ L W h).eigenspace μ) = ⊤ ∧
    (∀ c : ℂ, (toEnd ℂ L W h).HasEigenvalue c → ∃ z : ℤ, (z : ℂ) = c) ∧
    (∀ (k : ℕ) (w : W), w ≠ 0 → ⁅h, w⁆ = (k : ℂ) • w → (toEnd ℂ L W f ^ k) w ≠ 0) ∧
    (∀ (k : ℕ) (w : W), w ≠ 0 → ⁅h, w⁆ = (-(k : ℂ)) • w → (toEnd ℂ L W e ^ k) w ≠ 0) := by
  let S := t.toLieSubalgebra ℂ
  have ⟨hSfin, hSss⟩ := isSemisimple_sl2Subalgebra t
  have : FiniteDimensional ℂ S := hSfin
  have : LieAlgebra.IsSemisimple ℂ S := hSss
  have hhS : h ∈ S := Submodule.subset_span (by simp)
  have heS : e ∈ S := Submodule.subset_span (by simp)
  have hfS : f ∈ S := Submodule.subset_span (by simp)
  suffices key : ∀ (n : ℕ) (M : Type _) [AddCommGroup M] [Module ℂ M]
      [LieRingModule S M] [LieModule ℂ S M] [FiniteDimensional ℂ M],
      finrank ℂ M = n →
      (⨆ μ : ℂ, (toEnd ℂ S M ⟨h, hhS⟩).eigenspace μ) = ⊤ ∧
      (∀ c : ℂ, (toEnd ℂ S M ⟨h, hhS⟩).HasEigenvalue c → ∃ z : ℤ, (z : ℂ) = c) ∧
      (∀ (k : ℕ) (w : M), w ≠ 0 → ⁅(⟨h, hhS⟩ : S), w⁆ = (k : ℂ) • w →
        (toEnd ℂ S M ⟨f, hfS⟩ ^ k) w ≠ 0) ∧
      (∀ (k : ℕ) (w : M), w ≠ 0 → ⁅(⟨h, hhS⟩ : S), w⁆ = (-(k : ℂ)) • w →
        (toEnd ℂ S M ⟨e, heS⟩ ^ k) w ≠ 0) by
    exact key (finrank ℂ W) W rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ _ _ hdim
    by_cases hM0 : n = 0
    · subst hM0
      have : Subsingleton M := Module.finrank_zero_iff.mp hdim
      refine ⟨?_, fun c hc => ?_, fun _ w hw => (hw (Subsingleton.elim w 0)).elim,
        fun _ w hw => (hw (Subsingleton.elim w 0)).elim⟩
      · rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 0]; exact zero_mem _
      · exfalso
        obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
        exact hv.2 (Subsingleton.elim v 0)
    have hpos : 0 < finrank ℂ M := by omega
    have : Nontrivial M := Module.nontrivial_of_finrank_pos hpos
    by_cases hMirred : LieModule.IsIrreducible ℂ S M
    · let Bsub : Submodule ℂ S := Submodule.span ℂ {(⟨h, hhS⟩ : S), ⟨e, heS⟩}
      let B : LieSubalgebra ℂ S :=
        { toSubmodule := Bsub
          lie_mem' := fun {x y} hx hy => by
            change x ∈ Bsub at hx
            change y ∈ Bsub at hy
            change ⁅x, y⁆ ∈ Bsub
            induction hx using Submodule.span_induction with
            | zero => simp
            | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv
            | smul c u _ hu => rw [smul_lie]; exact Submodule.smul_mem Bsub c hu
            | mem u hu =>
              induction hy using Submodule.span_induction with
              | zero => simp
              | add u' v' _ _ hu' hv' => rw [lie_add]; exact add_mem hu' hv'
              | smul c u' _ hu' => rw [lie_smul]; exact Submodule.smul_mem Bsub c hu'
              | mem v hv =>
                rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
                · simp
                · have hhe : ⁅(⟨h, hhS⟩ : S), (⟨e, heS⟩ : S)⁆ = (2 : ℂ) • (⟨e, heS⟩ : S) := by
                    ext; exact t.lie_h_e_smul ℂ
                  rw [hhe]
                  exact Submodule.smul_mem Bsub 2 (Submodule.subset_span (by simp))
                · have heh : ⁅(⟨e, heS⟩ : S), (⟨h, hhS⟩ : S)⁆ = (-2 : ℂ) • (⟨e, heS⟩ : S) := by
                    ext
                    change ⁅e, h⁆ = (-2 : ℂ) • e
                    have hsk : ⁅e, h⁆ = -⁅h, e⁆ := by rw [← lie_skew]
                    rw [hsk, t.lie_h_e_smul ℂ, neg_smul]
                  rw [heh]
                  exact Submodule.smul_mem Bsub (-2) (Submodule.subset_span (by simp))
                · simp }
      have hB_solv : LieAlgebra.IsSolvable B := by
        apply LieAlgebra.IsSolvable.mk (R := ℂ) (k := 2)
        rw [eq_bot_iff]
        intro x hx
        have hder1 : ∀ y : B, y ∈ LieAlgebra.derivedSeries ℂ B 1 →
            ∃ c : ℂ, (y : S) = c • (⟨e, heS⟩ : S) := by
          intro y hy
          have hy' : y ∈ (⁅(⊤ : LieIdeal ℂ B), (⊤ : LieIdeal ℂ B)⁆ : LieIdeal ℂ B).toSubmodule := hy
          clear hy
          rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hy'
          induction hy' using Submodule.span_induction with
          | zero => exact ⟨0, by simp⟩
          | add u v _ _ hu hv =>
            obtain ⟨c₁, h₁⟩ := hu
            obtain ⟨c₂, h₂⟩ := hv
            exact ⟨c₁ + c₂, by simp [h₁, h₂, add_smul]⟩
          | smul a u _ hu =>
            obtain ⟨c, hc⟩ := hu
            exact ⟨a * c, by simp [hc, mul_smul]⟩
          | mem z hz =>
            rcases hz with ⟨a, b, rfl⟩
            have ha : (a.1 : S) ∈ Bsub := a.1.2
            have hb : (b.1 : S) ∈ Bsub := b.1.2
            rw [Submodule.mem_span_pair] at ha hb
            obtain ⟨a₁, a₂, ha_eq⟩ := ha
            obtain ⟨b₁, b₂, hb_eq⟩ := hb
            refine ⟨2 * (a₁ * b₂ - a₂ * b₁), ?_⟩
            change ⁅(a.1 : S), (b.1 : S)⁆ = _
            rw [← ha_eq, ← hb_eq]
            apply Subtype.ext
            change ⁅a₁ • h + a₂ • e, b₁ • h + b₂ • e⁆ = (2 * (a₁ * b₂ - a₂ * b₁)) • e
            have hsk : ⁅e, h⁆ = -⁅h, e⁆ := by rw [← lie_skew]
            simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero,
              zero_add, hsk, t.lie_h_e_smul ℂ]
            module
        have hx' : x ∈ (⁅LieAlgebra.derivedSeries ℂ B 1, LieAlgebra.derivedSeries ℂ B 1⁆ :
            LieIdeal ℂ B).toSubmodule := hx
        clear hx
        rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hx'
        induction hx' using Submodule.span_induction with
        | zero => exact zero_mem _
        | add _ _ _ _ hu hv => exact add_mem hu hv
        | smul c _ _ hu => exact Submodule.smul_mem _ c hu
        | mem z hz =>
          rcases hz with ⟨a, b, rfl⟩
          obtain ⟨ca, hca⟩ := hder1 a.1 a.2
          obtain ⟨cb, hcb⟩ := hder1 b.1 b.2
          rw [LieSubmodule.mem_bot]
          apply Subtype.ext
          change ⁅(a.1 : S), (b.1 : S)⁆ = 0
          rw [hca, hcb, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
      obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ B M
      obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : LieModule.weightSpace M χ)
      have hu_ne : u ≠ 0 := by simpa using hu0
      have hhB : (⟨h, hhS⟩ : S) ∈ B := Submodule.subset_span (by simp)
      have heB : (⟨e, heS⟩ : S) ∈ B := Submodule.subset_span (by simp)
      have hu_h : ⁅(⟨h, hhS⟩ : S), u⁆ = χ ⟨⟨h, hhS⟩, hhB⟩ • u :=
        (LieModule.mem_weightSpace χ u).mp hu ⟨⟨h, hhS⟩, hhB⟩
      have hu_e : ⁅(⟨e, heS⟩ : S), u⁆ = χ ⟨⟨e, heS⟩, heB⟩ • u :=
        (LieModule.mem_weightSpace χ u).mp hu ⟨⟨e, heS⟩, heB⟩
      have htS : IsSl2Triple (⟨h, hhS⟩ : S) ⟨e, heS⟩ ⟨f, hfS⟩ :=
        { h_ne_zero := by intro h0; exact t.h_ne_zero (congr_arg Subtype.val h0)
          lie_e_f := Subtype.ext t.lie_e_f
          lie_h_e_nsmul := Subtype.ext t.lie_h_e_nsmul
          lie_h_f_nsmul := Subtype.ext t.lie_h_f_nsmul }
      have : IsAddTorsionFree M := IsAddTorsionFree.of_isTorsionFree ℂ M
      have hprim : htS.HasPrimitiveVectorWith u (χ ⟨⟨h, hhS⟩, hhB⟩) :=
        IsSl2Triple.HasPrimitiveVectorWith.mk' htS u _ _ hu_ne hu_h hu_e
      obtain ⟨m, hm⟩ := hprim.exists_nat
      have hu_h' : ⁅(⟨h, hhS⟩ : S), u⁆ = (m : ℂ) • u := by rw [hu_h, hm]
      let fEnd : Module.End ℂ M := toEnd ℂ S M ⟨f, hfS⟩
      let v : ℕ → M := fun k => (fEnd ^ k) u
      have hv_h : ∀ k, ⁅(⟨h, hhS⟩ : S), v k⁆ = ((m : ℂ) - 2 * k) • v k :=
        isSl2Triple_pow_f_lie_h htS hu_h'
      have hv_e : ∀ k, ⁅(⟨e, heS⟩ : S), v (k + 1)⁆ = ((k + 1 : ℂ) * ((m : ℂ) - k)) • v k :=
        isSl2Triple_pow_f_lie_e htS hu_h' hprim.lie_e
      let TailSub : Submodule ℂ M := Submodule.span ℂ {w | ∃ k, m + 1 ≤ k ∧ w = v k}
      let Tail : LieSubmodule ℂ S M :=
        { toSubmodule := TailSub
          lie_mem := fun {x w} hw => by
            change w ∈ TailSub at hw
            change ⁅x, w⁆ ∈ TailSub
            obtain ⟨c₁, c₂, c₃, hx⟩ := (IsSl2Triple.mem_toLieSubalgebra_iff (R := ℂ) (t := t)).mp x.2
            have hxS : x = c₁ • ⟨e, heS⟩ + c₂ • ⟨f, hfS⟩ + c₃ • ⟨h, hhS⟩ := by
              ext; simpa [t.lie_e_f] using hx
            rw [hxS, add_lie, add_lie, smul_lie, smul_lie, smul_lie]
            refine add_mem (add_mem (Submodule.smul_mem TailSub _ ?_) (Submodule.smul_mem TailSub _ ?_))
              (Submodule.smul_mem TailSub _ ?_)
            · induction hw using Submodule.span_induction with
              | zero => simp
              | add _ _ _ _ ha hb => rw [lie_add]; exact add_mem ha hb
              | smul c _ _ ha => rw [lie_smul]; exact Submodule.smul_mem TailSub c ha
              | mem z hz =>
                rcases hz with ⟨k, hk, rfl⟩
                obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
                rw [hv_e j]
                by_cases hj : j = m
                · subst hj; simp
                · exact Submodule.smul_mem TailSub _ (Submodule.subset_span ⟨j, by omega, rfl⟩)
            · induction hw using Submodule.span_induction with
              | zero => simp
              | add _ _ _ _ ha hb => rw [lie_add]; exact add_mem ha hb
              | smul c _ _ ha => rw [lie_smul]; exact Submodule.smul_mem TailSub c ha
              | mem z hz =>
                rcases hz with ⟨k, hk, rfl⟩
                have hfv : ⁅(⟨f, hfS⟩ : S), v k⁆ = v (k + 1) := by
                  simp [v, fEnd, pow_succ']
                rw [hfv]
                exact Submodule.subset_span ⟨k + 1, by omega, rfl⟩
            · induction hw using Submodule.span_induction with
              | zero => simp
              | add _ _ _ _ ha hb => rw [lie_add]; exact add_mem ha hb
              | smul c _ _ ha => rw [lie_smul]; exact Submodule.smul_mem TailSub c ha
              | mem z hz =>
                rcases hz with ⟨k, hk, rfl⟩
                rw [hv_h k]
                exact Submodule.smul_mem TailSub _ (Submodule.subset_span ⟨k, hk, rfl⟩) }
      have hTail_le : Tail.toSubmodule ≤ ⨆ (c : ℂ) (_ : c ≠ (m : ℂ)),
          (toEnd ℂ S M ⟨h, hhS⟩).eigenspace c := by
        rw [Submodule.span_le]
        rintro _ ⟨k, hk, rfl⟩
        refine Submodule.mem_iSup_of_mem ((m : ℂ) - 2 * k) ?_
        have hne : (m : ℂ) - 2 * k ≠ (m : ℂ) := by
          intro heq
          have : (2 * k : ℂ) = 0 := by linear_combination -heq
          have : k = 0 := by
            have := mul_eq_zero.mp this |>.resolve_left (by norm_num)
            exact Nat.cast_eq_zero.mp this
          omega
        refine Submodule.mem_iSup_of_mem hne ?_
        rw [Module.End.mem_eigenspace_iff]
        exact hv_h k
      have hu_not_Tail : u ∉ Tail := by
        intro huT
        have hmem1 : u ∈ (toEnd ℂ S M ⟨h, hhS⟩).eigenspace (m : ℂ) := by
          rw [Module.End.mem_eigenspace_iff]; exact hu_h'
        have hmem2 := hTail_le huT
        have hdisj := Module.End.eigenspaces_iSupIndep (toEnd ℂ S M ⟨h, hhS⟩) (m : ℂ)
        have hu0' : u ∈ (toEnd ℂ S M ⟨h, hhS⟩).eigenspace (m : ℂ) ⊓
            ⨆ (c : ℂ) (_ : c ≠ (m : ℂ)), (toEnd ℂ S M ⟨h, hhS⟩).eigenspace c :=
          ⟨hmem1, hmem2⟩
        rw [hdisj.eq_bot, Submodule.mem_bot] at hu0'
        exact hu_ne hu0'
      have hTail_bot : Tail = ⊥ := by
        by_contra hne
        have : Nontrivial Tail := lieSubmodule_nontrivial_of_ne_bot hne
        have htop : Tail = ⊤ := LieSubmodule.eq_top_of_isIrreducible ℂ S M Tail
        exact hu_not_Tail (by rw [htop]; trivial)
      have hv_succ_zero : v (m + 1) = 0 := by
        have hm1 : v (m + 1) ∈ Tail := Submodule.subset_span ⟨m + 1, le_rfl, rfl⟩
        rwa [hTail_bot, LieSubmodule.mem_bot] at hm1
      let Usub : Submodule ℂ M := Submodule.span ℂ (Set.range fun k : Fin (m + 1) => v k)
      let U : LieSubmodule ℂ S M :=
        { toSubmodule := Usub
          lie_mem := fun {x w} hw => by
            change w ∈ Usub at hw
            change ⁅x, w⁆ ∈ Usub
            obtain ⟨c₁, c₂, c₃, hx⟩ := (IsSl2Triple.mem_toLieSubalgebra_iff (R := ℂ) (t := t)).mp x.2
            have hxS : x = c₁ • ⟨e, heS⟩ + c₂ • ⟨f, hfS⟩ + c₃ • ⟨h, hhS⟩ := by
              ext; simpa [t.lie_e_f] using hx
            rw [hxS, add_lie, add_lie, smul_lie, smul_lie, smul_lie]
            refine add_mem (add_mem (Submodule.smul_mem Usub _ ?_) (Submodule.smul_mem Usub _ ?_))
              (Submodule.smul_mem Usub _ ?_)
            · induction hw using Submodule.span_induction with
              | zero => simp
              | add _ _ _ _ ha hb => rw [lie_add]; exact add_mem ha hb
              | smul c _ _ ha => rw [lie_smul]; exact Submodule.smul_mem Usub c ha
              | mem z hz =>
                rcases hz with ⟨k, rfl⟩
                rcases k with ⟨k, hk⟩
                cases k with
                | zero =>
                  change ⁅(⟨e, heS⟩ : S), u⁆ ∈ Usub
                  rw [hprim.lie_e]; exact zero_mem Usub
                | succ j =>
                  rw [hv_e j]
                  exact Submodule.smul_mem Usub _ (Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩)
            · induction hw using Submodule.span_induction with
              | zero => simp
              | add _ _ _ _ ha hb => rw [lie_add]; exact add_mem ha hb
              | smul c _ _ ha => rw [lie_smul]; exact Submodule.smul_mem Usub c ha
              | mem z hz =>
                rcases hz with ⟨k, rfl⟩
                have hfv : ⁅(⟨f, hfS⟩ : S), v k⁆ = v (k + 1) := by
                  simp [v, fEnd, pow_succ']
                rw [hfv]
                by_cases hkm : (k : ℕ) = m
                · rw [hkm, hv_succ_zero]; exact zero_mem Usub
                · exact Submodule.subset_span ⟨⟨k + 1, by omega⟩, rfl⟩
            · induction hw using Submodule.span_induction with
              | zero => simp
              | add _ _ _ _ ha hb => rw [lie_add]; exact add_mem ha hb
              | smul c _ _ ha => rw [lie_smul]; exact Submodule.smul_mem Usub c ha
              | mem z hz =>
                rcases hz with ⟨k, rfl⟩
                rw [hv_h k]
                exact Submodule.smul_mem Usub _ (Submodule.subset_span ⟨k, rfl⟩) }
      have hU_ne : U ≠ ⊥ := by
        intro hbot
        have huU : u ∈ U := Submodule.subset_span ⟨⟨0, Nat.zero_lt_succ m⟩, rfl⟩
        rw [hbot, LieSubmodule.mem_bot] at huU
        exact hu_ne huU
      have : Nontrivial U := lieSubmodule_nontrivial_of_ne_bot hU_ne
      have hU_top : U = ⊤ := LieSubmodule.eq_top_of_isIrreducible ℂ S M U
      have hspan_eigs : ⨆ k : Fin (m + 1),
          (toEnd ℂ S M ⟨h, hhS⟩).eigenspace ((m : ℂ) - 2 * k) = ⊤ := by
        rw [eq_top_iff, ← LieSubmodule.top_toSubmodule (R := ℂ) (L := S), ← hU_top]
        change Usub ≤ _
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        refine Submodule.mem_iSup_of_mem k ?_
        rw [Module.End.mem_eigenspace_iff]
        exact hv_h k
      have hwg_eq_smul : ∀ (c : ℂ) (w : M), w ≠ 0 → ⁅(⟨h, hhS⟩ : S), w⁆ = c • w →
          ∃ (k₀ : Fin (m + 1)) (a : ℂ), a ≠ 0 ∧ (m : ℂ) - 2 * k₀ = c ∧ w = a • v k₀ := by
        intro c w hw_ne hw_h
        have hwU : w ∈ Usub := by
          have : w ∈ U := by rw [hU_top]; trivial
          exact this
        rw [Submodule.mem_span_range_iff_exists_fun] at hwU
        obtain ⟨a, ha⟩ := hwU
        have hex : ∃ k₀ : Fin (m + 1), (m : ℂ) - 2 * k₀ = c := by
          by_contra hnone
          push Not at hnone
          have hdisj := Module.End.eigenspaces_iSupIndep (toEnd ℂ S M ⟨h, hhS⟩) c
          have hmem1 : w ∈ (toEnd ℂ S M ⟨h, hhS⟩).eigenspace c :=
            Module.End.mem_eigenspace_iff.mpr hw_h
          have hmem2 : w ∈ ⨆ (μ : ℂ) (_ : μ ≠ c), (toEnd ℂ S M ⟨h, hhS⟩).eigenspace μ := by
            rw [← ha]
            refine Submodule.sum_mem _ fun k _ => ?_
            refine Submodule.smul_mem _ _ ?_
            refine Submodule.mem_iSup_of_mem ((m : ℂ) - 2 * k) ?_
            refine Submodule.mem_iSup_of_mem (hnone k) ?_
            exact Module.End.mem_eigenspace_iff.mpr (hv_h k)
          have h0 : w ∈ (toEnd ℂ S M ⟨h, hhS⟩).eigenspace c ⊓
              ⨆ (μ : ℂ) (_ : μ ≠ c), (toEnd ℂ S M ⟨h, hhS⟩).eigenspace μ := ⟨hmem1, hmem2⟩
          rw [hdisj.eq_bot, Submodule.mem_bot] at h0
          exact hw_ne h0
        obtain ⟨k₀, hk₀⟩ := hex
        have hdiff_eq : w - a k₀ • v k₀ = 0 := by
          have hmem1 : w - a k₀ • v k₀ ∈ (toEnd ℂ S M ⟨h, hhS⟩).eigenspace c := by
            refine sub_mem (Module.End.mem_eigenspace_iff.mpr hw_h) ?_
            refine Submodule.smul_mem _ _ ?_
            rw [Module.End.mem_eigenspace_iff, ← hk₀]
            exact hv_h k₀
          have hmem2 : w - a k₀ • v k₀ ∈
              ⨆ (μ : ℂ) (_ : μ ≠ c), (toEnd ℂ S M ⟨h, hhS⟩).eigenspace μ := by
            have hsum : w - a k₀ • v k₀ = ∑ k ∈ Finset.univ.erase k₀, a k • v k := by
              rw [← ha, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), add_sub_cancel_left]
            rw [hsum]
            refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
            have hne_k : k ≠ k₀ := Finset.ne_of_mem_erase hk
            have hne_eig : (m : ℂ) - 2 * k ≠ c := by
              rw [← hk₀]
              intro heq
              have h2 : (2 : ℂ) * (k : ℕ) = (2 : ℂ) * (k₀ : ℕ) := by linear_combination -heq
              have hval : (k : ℕ) = (k₀ : ℕ) := Nat.cast_injective
                ((mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)) h2)
              exact hne_k (Fin.ext hval)
            refine Submodule.mem_iSup_of_mem ((m : ℂ) - 2 * k) ?_
            refine Submodule.mem_iSup_of_mem hne_eig ?_
            exact Module.End.mem_eigenspace_iff.mpr (hv_h k)
          have hdisj := Module.End.eigenspaces_iSupIndep (toEnd ℂ S M ⟨h, hhS⟩) c
          have h0 : w - a k₀ • v k₀ ∈ (toEnd ℂ S M ⟨h, hhS⟩).eigenspace c ⊓
              ⨆ (μ : ℂ) (_ : μ ≠ c), (toEnd ℂ S M ⟨h, hhS⟩).eigenspace μ := ⟨hmem1, hmem2⟩
          rw [hdisj.eq_bot, Submodule.mem_bot] at h0
          exact h0
        have hw_eq : w = a k₀ • v k₀ := sub_eq_zero.mp hdiff_eq
        have ha0 : a k₀ ≠ 0 := by intro h0; rw [h0, zero_smul] at hw_eq; exact hw_ne hw_eq
        exact ⟨k₀, a k₀, ha0, hk₀, hw_eq⟩
      refine ⟨?_, fun c hc => ?_, fun k w hw_ne hw_h => ?_, fun k w hw_ne hw_h => ?_⟩
      · rw [eq_top_iff, ← hspan_eigs]
        refine iSup_le fun k => le_iSup (fun μ => (toEnd ℂ S M ⟨h, hhS⟩).eigenspace μ) _
      · by_contra hnot
        have hdisj0 := Module.End.eigenspaces_iSupIndep (toEnd ℂ S M ⟨h, hhS⟩) c
        have hle_ne : (⨆ k : Fin (m + 1), (toEnd ℂ S M ⟨h, hhS⟩).eigenspace ((m : ℂ) - 2 * k)) ≤
            ⨆ (μ : ℂ) (_ : μ ≠ c), (toEnd ℂ S M ⟨h, hhS⟩).eigenspace μ := by
          refine iSup_le fun k => le_iSup₂_of_le ((m : ℂ) - 2 * k) ?_ le_rfl
          intro hk
          apply hnot
          refine ⟨(m : ℤ) - 2 * (k : ℤ), ?_⟩
          push_cast
          exact hk
        rw [hspan_eigs, top_le_iff] at hle_ne
        rw [hle_ne, disjoint_top] at hdisj0
        obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
        have hw0 : w ∈ (toEnd ℂ S M ⟨h, hhS⟩).eigenspace c :=
          Module.End.mem_eigenspace_iff.mpr hw.apply_eq_smul
        rw [hdisj0, Submodule.mem_bot] at hw0
        exact hw.2 hw0
      · obtain ⟨k₀, a, ha0, hk₀, rfl⟩ := hwg_eq_smul (k : ℂ) w hw_ne hw_h
        have hnat : m = k + 2 * (k₀ : ℕ) := by
          have hc : ((m : ℕ) : ℂ) = ((k + 2 * (k₀ : ℕ) : ℕ) : ℂ) := by
            push_cast; linear_combination hk₀
          exact Nat.cast_injective hc
        have hpow : (toEnd ℂ S M ⟨f, hfS⟩ ^ k) (a • v k₀) = a • v (k + k₀) := by
          rw [map_smul]
          congr 1
          change (fEnd ^ k) ((fEnd ^ (k₀ : ℕ)) u) = (fEnd ^ (k + (k₀ : ℕ))) u
          rw [← Module.End.mul_apply, ← pow_add]
        rw [hpow]
        intro h0
        have hv0 : v (k + k₀) = 0 := (smul_eq_zero.mp h0).resolve_left ha0
        exact hprim.pow_toEnd_f_ne_zero_of_eq_nat hm (by omega : k + (k₀ : ℕ) ≤ m) hv0
      · obtain ⟨k₀, a, ha0, hk₀, rfl⟩ := hwg_eq_smul (-(k : ℂ)) w hw_ne hw_h
        have hnat : 2 * (k₀ : ℕ) = m + k := by
          have hc : ((2 * (k₀ : ℕ) : ℕ) : ℂ) = ((m + k : ℕ) : ℂ) := by
            push_cast; linear_combination -hk₀
          exact Nat.cast_injective hc
        have hle : k ≤ (k₀ : ℕ) := by omega
        have he_pow : ∀ r ≤ (k₀ : ℕ), ∃ q : ℂ, q ≠ 0 ∧
            (toEnd ℂ S M ⟨e, heS⟩ ^ r) (v k₀) = q • v ((k₀ : ℕ) - r) := by
          intro r
          induction r with
          | zero => intro _; exact ⟨1, one_ne_zero, by simp⟩
          | succ r ihr =>
            intro hr
            obtain ⟨q, hq0, hq⟩ := ihr (by omega)
            have hstep : (k₀ : ℕ) - r = ((k₀ : ℕ) - (r + 1)) + 1 := by omega
            have hlt : (k₀ : ℕ) - (r + 1) < m := by omega
            let j := (k₀ : ℕ) - (r + 1)
            refine ⟨q * (((j : ℂ) + 1) * ((m : ℂ) - j)), ?_, ?_⟩
            · refine mul_ne_zero hq0 (mul_ne_zero ?_ ?_)
              · exact_mod_cast Nat.succ_ne_zero j
              · intro hmj
                have : (m : ℕ) = j := Nat.cast_injective (sub_eq_zero.mp hmj)
                omega
            · rw [pow_succ', Module.End.mul_apply, hq, map_smul]
              change q • ⁅(⟨e, heS⟩ : S), v ((k₀ : ℕ) - r)⁆ = _
              rw [hstep, hv_e j, smul_smul]
        obtain ⟨q, hq0, hq⟩ := he_pow k hle
        rw [map_smul, hq, smul_smul]
        intro h0
        have hv0 : v ((k₀ : ℕ) - k) = 0 := (smul_eq_zero.mp h0).resolve_left (mul_ne_zero ha0 hq0)
        exact hprim.pow_toEnd_f_ne_zero_of_eq_nat hm (by omega : (k₀ : ℕ) - k ≤ m) hv0
    · have hN_ex : ∃ N : LieSubmodule ℂ S M, N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra h
        push Not at h
        exact hMirred (LieModule.IsIrreducible.mk h)
      obtain ⟨N, hNbot, hNtop⟩ := hN_ex
      obtain ⟨N', hcompl⟩ := exists_isCompl_of_isSemisimple N
      have hN_lt : finrank ℂ N < n := by
        rw [← hdim, ← finrank_top ℂ M]
        exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (by
          intro h; exact hNtop (LieSubmodule.toSubmodule_injective h)))
      have hN'_lt : finrank ℂ N' < n := by
        rw [← hdim, ← finrank_top ℂ M]
        have hN'top : N' ≠ ⊤ := by
          intro h
          apply hNbot
          rw [← inf_top_eq N, ← h]
          exact hcompl.inf_eq_bot
        exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (by
          intro h; exact hN'top (LieSubmodule.toSubmodule_injective h)))
      obtain ⟨hss1, heig1, hf1, he1⟩ := ih (finrank ℂ N) hN_lt N rfl
      obtain ⟨hss2, heig2, hf2, he2⟩ := ih (finrank ℂ N') hN'_lt N' rfl
      have hss_M : (⨆ μ : ℂ, (toEnd ℂ S M ⟨h, hhS⟩).eigenspace μ) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : x ∈ N ⊔ N' := by rw [hcompl.sup_eq_top]; trivial
        rw [LieSubmodule.mem_sup] at hx
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        have ha' : (⟨a, ha⟩ : N) ∈ ⨆ μ, (toEnd ℂ S N ⟨h, hhS⟩).eigenspace μ := by
          rw [hss1]; trivial
        have hb' : (⟨b, hb⟩ : N') ∈ ⨆ μ, (toEnd ℂ S N' ⟨h, hhS⟩).eigenspace μ := by
          rw [hss2]; trivial
        have hmap1 : Submodule.map N.toSubmodule.subtype (⨆ μ, (toEnd ℂ S N ⟨h, hhS⟩).eigenspace μ) ≤
            ⨆ μ, (toEnd ℂ S M ⟨h, hhS⟩).eigenspace μ := by
          rw [Submodule.map_iSup]
          refine iSup_le fun μ => le_trans ?_ (le_iSup _ μ)
          rintro _ ⟨y, hy, rfl⟩
          change y ∈ ((toEnd ℂ S N ⟨h, hhS⟩).eigenspace μ) at hy
          rw [Module.End.mem_eigenspace_iff] at hy ⊢
          exact congr_arg Subtype.val hy
        have hmap2 : Submodule.map N'.toSubmodule.subtype (⨆ μ, (toEnd ℂ S N' ⟨h, hhS⟩).eigenspace μ) ≤
            ⨆ μ, (toEnd ℂ S M ⟨h, hhS⟩).eigenspace μ := by
          rw [Submodule.map_iSup]
          refine iSup_le fun μ => le_trans ?_ (le_iSup _ μ)
          rintro _ ⟨y, hy, rfl⟩
          change y ∈ ((toEnd ℂ S N' ⟨h, hhS⟩).eigenspace μ) at hy
          rw [Module.End.mem_eigenspace_iff] at hy ⊢
          exact congr_arg Subtype.val hy
        exact add_mem (hmap1 ⟨⟨a, ha⟩, ha', rfl⟩) (hmap2 ⟨⟨b, hb⟩, hb', rfl⟩)
      have hsplit_eig : ∀ (c : ℂ) (v : M), ⁅(⟨h, hhS⟩ : S), v⁆ = c • v →
          ∃ a ∈ N, ∃ b ∈ N', v = a + b ∧
            ⁅(⟨h, hhS⟩ : S), a⁆ = c • a ∧ ⁅(⟨h, hhS⟩ : S), b⁆ = c • b := by
        intro c v hv
        have hv_mem : v ∈ N ⊔ N' := by rw [hcompl.sup_eq_top]; trivial
        rw [LieSubmodule.mem_sup] at hv_mem
        obtain ⟨a, ha, b, hb, rfl⟩ := hv_mem
        have hcomm_ab : ⁅(⟨h, hhS⟩ : S), a⁆ - c • a = -(⁅(⟨h, hhS⟩ : S), b⁆ - c • b) := by
          rw [lie_add, smul_add] at hv
          rw [eq_neg_iff_add_eq_zero]
          calc (⁅(⟨h, hhS⟩ : S), a⁆ - c • a) + (⁅(⟨h, hhS⟩ : S), b⁆ - c • b)
              = (⁅(⟨h, hhS⟩ : S), a⁆ + ⁅(⟨h, hhS⟩ : S), b⁆) - (c • a + c • b) := by abel
            _ = 0 := sub_eq_zero.mpr hv
        have ha_eig : ⁅(⟨h, hhS⟩ : S), a⁆ = c • a := by
          have hm1 : ⁅(⟨h, hhS⟩ : S), a⁆ - c • a ∈ N :=
            sub_mem (N.lie_mem ha) (Submodule.smul_mem N.toSubmodule c ha)
          have hm2 : ⁅(⟨h, hhS⟩ : S), a⁆ - c • a ∈ N' := by
            rw [hcomm_ab]
            exact neg_mem (sub_mem (N'.lie_mem hb) (Submodule.smul_mem N'.toSubmodule c hb))
          have hm : ⁅(⟨h, hhS⟩ : S), a⁆ - c • a ∈ N ⊓ N' := ⟨hm1, hm2⟩
          rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hm
          exact sub_eq_zero.mp hm
        have hb_eig : ⁅(⟨h, hhS⟩ : S), b⁆ = c • b := by
          rw [ha_eig, sub_self, eq_comm, neg_eq_zero] at hcomm_ab
          exact sub_eq_zero.mp hcomm_ab
        exact ⟨a, ha, b, hb, rfl, ha_eig, hb_eig⟩
      have hpow_sub : ∀ (K : LieSubmodule ℂ S M) (x : S) (k : ℕ) (a : K),
          ((toEnd ℂ S M x ^ k) (a : M)) = ((toEnd ℂ S K x ^ k) a : M) := by
        intro K x k a
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [pow_succ', Module.End.mul_apply, toEnd_apply_apply]
          rw [ihk]; rfl
      refine ⟨hss_M, fun c hc => ?_, fun k w hw_ne hw_h => ?_, fun k w hw_ne hw_h => ?_⟩
      · obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
        obtain ⟨a, ha, b, hb, rfl, ha_eig, hb_eig⟩ := hsplit_eig c v hv.apply_eq_smul
        by_cases ha0 : a ≠ 0
        · have hvN : (toEnd ℂ S N ⟨h, hhS⟩).HasEigenvector c ⟨a, ha⟩ :=
            ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext ha_eig), by simpa using ha0⟩
          exact heig1 c (Module.End.hasEigenvalue_of_hasEigenvector hvN)
        · push Not at ha0
          have hb0 : b ≠ 0 := by intro hb0; exact hv.2 (by simp [ha0, hb0])
          have hvN' : (toEnd ℂ S N' ⟨h, hhS⟩).HasEigenvector c ⟨b, hb⟩ :=
            ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext hb_eig), by simpa using hb0⟩
          exact heig2 c (Module.End.hasEigenvalue_of_hasEigenvector hvN')
      · obtain ⟨a, ha, b, hb, rfl, ha_eig, hb_eig⟩ := hsplit_eig (k : ℂ) w hw_h
        intro h0
        rw [map_add] at h0
        have ha_mem : (toEnd ℂ S M ⟨f, hfS⟩ ^ k) a ∈ N := by
          rw [hpow_sub N ⟨f, hfS⟩ k ⟨a, ha⟩]; exact ((toEnd ℂ S N ⟨f, hfS⟩ ^ k) ⟨a, ha⟩).2
        have hb_mem : (toEnd ℂ S M ⟨f, hfS⟩ ^ k) b ∈ N' := by
          rw [hpow_sub N' ⟨f, hfS⟩ k ⟨b, hb⟩]; exact ((toEnd ℂ S N' ⟨f, hfS⟩ ^ k) ⟨b, hb⟩).2
        have ha_eq0 : (toEnd ℂ S M ⟨f, hfS⟩ ^ k) a = 0 := by
          have hm : (toEnd ℂ S M ⟨f, hfS⟩ ^ k) a ∈ N ⊓ N' :=
            ⟨ha_mem, by rw [eq_neg_of_add_eq_zero_left h0]; exact neg_mem hb_mem⟩
          rwa [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hm
        have hb_eq0 : (toEnd ℂ S M ⟨f, hfS⟩ ^ k) b = 0 := by
          rw [ha_eq0, zero_add] at h0; exact h0
        by_cases ha0 : a ≠ 0
        · exact hf1 k ⟨a, ha⟩ (by simpa using ha0) (Subtype.ext ha_eig)
            (Subtype.ext (by rw [← hpow_sub N ⟨f, hfS⟩ k ⟨a, ha⟩]; exact ha_eq0))
        · push Not at ha0
          have hb0 : b ≠ 0 := by intro hb0; exact hw_ne (by simp [ha0, hb0])
          exact hf2 k ⟨b, hb⟩ (by simpa using hb0) (Subtype.ext hb_eig)
            (Subtype.ext (by rw [← hpow_sub N' ⟨f, hfS⟩ k ⟨b, hb⟩]; exact hb_eq0))
      · obtain ⟨a, ha, b, hb, rfl, ha_eig, hb_eig⟩ := hsplit_eig (-(k : ℂ)) w hw_h
        intro h0
        rw [map_add] at h0
        have ha_mem : (toEnd ℂ S M ⟨e, heS⟩ ^ k) a ∈ N := by
          rw [hpow_sub N ⟨e, heS⟩ k ⟨a, ha⟩]; exact ((toEnd ℂ S N ⟨e, heS⟩ ^ k) ⟨a, ha⟩).2
        have hb_mem : (toEnd ℂ S M ⟨e, heS⟩ ^ k) b ∈ N' := by
          rw [hpow_sub N' ⟨e, heS⟩ k ⟨b, hb⟩]; exact ((toEnd ℂ S N' ⟨e, heS⟩ ^ k) ⟨b, hb⟩).2
        have ha_eq0 : (toEnd ℂ S M ⟨e, heS⟩ ^ k) a = 0 := by
          have hm : (toEnd ℂ S M ⟨e, heS⟩ ^ k) a ∈ N ⊓ N' :=
            ⟨ha_mem, by rw [eq_neg_of_add_eq_zero_left h0]; exact neg_mem hb_mem⟩
          rwa [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hm
        have hb_eq0 : (toEnd ℂ S M ⟨e, heS⟩ ^ k) b = 0 := by
          rw [ha_eq0, zero_add] at h0; exact h0
        by_cases ha0 : a ≠ 0
        · exact he1 k ⟨a, ha⟩ (by simpa using ha0) (Subtype.ext ha_eig)
            (Subtype.ext (by rw [← hpow_sub N ⟨e, heS⟩ k ⟨a, ha⟩]; exact ha_eq0))
        · push Not at ha0
          have hb0 : b ≠ 0 := by intro hb0; exact hw_ne (by simp [ha0, hb0])
          exact he2 k ⟨b, hb⟩ (by simpa using hb0) (Subtype.ext hb_eig)
            (Subtype.ext (by rw [← hpow_sub N' ⟨e, heS⟩ k ⟨b, hb⟩]; exact hb_eq0))

end Sl2Theory

end OMA_Work

namespace OMA_Cartan

section TraceAdditivity

lemma trace_eq_trace_restrict_add_trace_mapQ {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (E : Submodule ℂ V) (f : Module.End ℂ V)
    (hE : ∀ v ∈ E, f v ∈ E) :
    LinearMap.trace ℂ V f =
      LinearMap.trace ℂ E (f.restrict hE) +
      LinearMap.trace ℂ (V ⧸ E) (Submodule.mapQ E E f (fun v hv => hE v hv)) := by
  obtain ⟨E', hcompl⟩ := Submodule.exists_isCompl E
  let b1 := Module.finBasis ℂ E
  let b2 := Module.finBasis ℂ E'
  let eSum : (E × E') ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl E E' hcompl
  let b : Basis (Fin (finrank ℂ E) ⊕ Fin (finrank ℂ E')) ℂ V :=
    (b1.prod b2).map eSum
  let eQ : E' ≃ₗ[ℂ] (V ⧸ E) :=
    LinearEquiv.ofBijective (E.mkQ.comp E'.subtype) ⟨by
      intro x y hxy
      have hsub : (x : V) - (y : V) ∈ E := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change E.mkQ (x.1 - y.1) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr hxy
      have hmem : (x : V) - (y : V) ∈ E ⊓ E' := ⟨hsub, sub_mem x.2 y.2⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext (sub_eq_zero.mp hmem), by
      intro q
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective E q
      have hv : v ∈ E ⊔ E' := by rw [hcompl.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hv
      obtain ⟨a, ha, x, hx, rfl⟩ := hv
      refine ⟨⟨x, hx⟩, ?_⟩
      change E.mkQ x = E.mkQ (a + x)
      rw [map_add]
      simp only [Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero E).mpr ha, zero_add]⟩
  let bQ : Basis (Fin (finrank ℂ E')) ℂ (V ⧸ E) := b2.map eQ
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b1,
    LinearMap.trace_eq_matrix_trace ℂ bQ, Matrix.trace, Matrix.trace, Matrix.trace,
    Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hbi : b (Sum.inl i) = (b1 i : V) := by
      simp [b, eSum]
    have hfi : f (b (Sum.inl i)) = ((f.restrict hE) (b1 i) : V) := by
      rw [hbi]; rfl
    have hpre : eSum.symm (((f.restrict hE) (b1 i) : V)) = ((f.restrict hE) (b1 i), 0) := by
      apply eSum.injective
      rw [eSum.apply_symm_apply]
      change ((f.restrict hE) (b1 i) : V) = ((f.restrict hE) (b1 i) : V) + 0
      rw [add_zero]
    rw [hfi]
    simp only [b, Basis.map_repr, LinearEquiv.trans_apply, Basis.prod_repr_inl]
    rw [hpre]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hbj : b (Sum.inr j) = (b2 j : V) := by
      simp [b, eSum]
    have hbq : bQ j = E.mkQ (b2 j : V) := rfl
    set w := eSum.symm (f (b2 j : V)) with hw_def
    have hw_eq : f (b2 j : V) = (w.1 : V) + (w.2 : V) := by
      have := eSum.apply_symm_apply (f (b2 j : V))
      simpa [eSum, hw_def] using this.symm
    have hlhs : b.repr (f (b (Sum.inr j))) (Sum.inr j) = b2.repr w.2 j := by
      rw [hbj]
      simp [b, hw_def]
    have hrhs : bQ.repr (Submodule.mapQ E E f (fun v hv => hE v hv) (bQ j)) j = b2.repr w.2 j := by
      rw [hbq]
      have hmap : Submodule.mapQ E E f (fun v hv => hE v hv) (E.mkQ (b2 j : V)) = eQ w.2 := by
        change E.mkQ (f (b2 j : V)) = E.mkQ w.2.1
        rw [hw_eq, map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero E).mpr w.1.2, zero_add]
      rw [hmap]
      simp [bQ]
    rw [hlhs, hrhs]

lemma trace_toEnd_derivedSeries_eq_zero {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [FiniteDimensional ℂ V] {z : L} (hz : z ∈ LieAlgebra.derivedSeries ℂ L 1) :
    LinearMap.trace ℂ V (toEnd ℂ L V z) = 0 := by
  have hz' : z ∈ (⁅(⊤ : LieIdeal ℂ L), (⊤ : LieIdeal ℂ L)⁆ : LieIdeal ℂ L).toSubmodule := hz
  clear hz
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hz'
  induction hz' using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul c _ _ ha => rw [map_smul, map_smul, ha, smul_zero]
  | mem w hw =>
    rcases hw with ⟨a, b, rfl⟩
    have hcomm' : toEnd ℂ L V ⁅(a : L), (b : L)⁆ =
        toEnd ℂ L V a * toEnd ℂ L V b - toEnd ℂ L V b * toEnd ℂ L V a := by
      ext v
      change ⁅⁅(a : L), (b : L)⁆, v⁆ = ⁅(a : L), ⁅(b : L), v⁆⁆ - ⁅(b : L), ⁅(a : L), v⁆⁆
      exact lie_lie a.1 b.1 v
    rw [hcomm', map_sub, LinearMap.trace_mul_comm, sub_self]

lemma trace_center_inter_derived_eq_zero {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [FiniteDimensional ℂ V] {z : L}
    (hz_c : z ∈ LieAlgebra.center ℂ L) (hz_d : z ∈ LieAlgebra.derivedSeries ℂ L 1) (y : L) :
    LinearMap.trace ℂ V (toEnd ℂ L V z ∘ₗ toEnd ℂ L V y) = 0 := by
  generalize hn : finrank ℂ V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0
      have : Subsingleton V := Module.finrank_zero_iff.mp hn
      have hf : toEnd ℂ L V z ∘ₗ toEnd ℂ L V y = 0 := Subsingleton.elim _ _
      rw [hf, map_zero]
    have hpos : 0 < finrank ℂ V := by omega
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (toEnd ℂ L V z)
    let E : LieSubmodule ℂ L V :=
      { toSubmodule := (toEnd ℂ L V z).eigenspace c
        lie_mem := fun {x v} hv => by
          change v ∈ (toEnd ℂ L V z).eigenspace c at hv
          change ⁅x, v⁆ ∈ (toEnd ℂ L V z).eigenspace c
          rw [Module.End.mem_eigenspace_iff] at hv ⊢
          change ⁅z, ⁅x, v⁆⁆ = c • ⁅x, v⁆
          have hzx : ⁅z, x⁆ = 0 := by
            have := hz_c x
            rw [← lie_skew] at this
            exact neg_eq_zero.mp this
          rw [leibniz_lie, hzx, zero_lie, zero_add, ← lie_smul]
          exact congr_arg (fun w => ⁅x, w⁆) hv }
    have hEpos : 0 < finrank ℂ E := by
      obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
      have : Nontrivial E := nontrivial_of_ne ⟨v, hv.1⟩ 0 (fun h => hv.2 (congr_arg Subtype.val h))
      exact Module.finrank_pos
    have hc0 : c = 0 := by
      have htr0 : LinearMap.trace ℂ E (toEnd ℂ L E z) = 0 :=
        trace_toEnd_derivedSeries_eq_zero hz_d
      have hscalar : toEnd ℂ L E z = c • LinearMap.id := by
        ext ⟨v, hv⟩
        change ⁅z, v⁆ = c • v
        exact Module.End.mem_eigenspace_iff.mp hv
      rw [hscalar, map_smul, LinearMap.trace_id, smul_eq_mul] at htr0
      exact (mul_eq_zero.mp htr0).resolve_right (Nat.cast_ne_zero.mpr hEpos.ne')
    have hEz : ∀ v : E, ⁅z, (v : V)⁆ = 0 := by
      intro ⟨v, hv⟩
      have := Module.End.mem_eigenspace_iff.mp hv
      simpa [hc0] using this
    let f : Module.End ℂ V := toEnd ℂ L V z ∘ₗ toEnd ℂ L V y
    have hfE : ∀ v ∈ E.toSubmodule, f v ∈ E.toSubmodule := fun v hv => E.lie_mem (E.lie_mem hv)
    rw [trace_eq_trace_restrict_add_trace_mapQ E.toSubmodule f hfE]
    have htr1 : LinearMap.trace ℂ E (f.restrict hfE) = 0 := by
      have hzero : f.restrict hfE = 0 := by
        ext ⟨v, hv⟩
        change ⁅z, ⁅y, v⁆⁆ = 0
        exact hEz ⟨⁅y, v⁆, E.lie_mem hv⟩
      rw [hzero, map_zero]
    have htr2 : LinearMap.trace ℂ (V ⧸ E) (Submodule.mapQ E.toSubmodule E.toSubmodule f hfE) = 0 := by
      have hmap_eq : Submodule.mapQ E.toSubmodule E.toSubmodule f hfE =
          toEnd ℂ L (V ⧸ E) z ∘ₗ toEnd ℂ L (V ⧸ E) y := by
        ext v
        rfl
      rw [hmap_eq]
      have hqlt : finrank ℂ (V ⧸ E) < n := by
        have hadd : finrank ℂ (V ⧸ E) + finrank ℂ E = finrank ℂ V :=
          Submodule.finrank_quotient_add_finrank E.toSubmodule
        omega
      exact ih (finrank ℂ (V ⧸ E)) hqlt rfl
    change LinearMap.trace ℂ E (f.restrict hfE) +
      LinearMap.trace ℂ (V ⧸ E) (Submodule.mapQ E.toSubmodule E.toSubmodule f hfE) = 0
    rw [htr1, htr2, add_zero]

lemma trace_lie_solvable_ideal_eq_zero {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [FiniteDimensional ℂ V] (A : LieIdeal ℂ L) [LieAlgebra.IsSolvable A]
    {x : L} (hx : x ∈ (⁅(⊤ : LieIdeal ℂ L), A⁆ : LieIdeal ℂ L)) (y : L) :
    LinearMap.trace ℂ V (toEnd ℂ L V x ∘ₗ toEnd ℂ L V y) = 0 := by
  generalize hn : finrank ℂ V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0
      have : Subsingleton V := Module.finrank_zero_iff.mp hn
      have hf : toEnd ℂ L V x ∘ₗ toEnd ℂ L V y = 0 := Subsingleton.elim _ _
      rw [hf, map_zero]
    have hpos : 0 < finrank ℂ V := by omega
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ A V
    let W : LieSubmodule ℂ L V := LieModule.weightSpaceOfIsLieTower ℂ V χ
    have hWpos : 0 < finrank ℂ W := by
      have : Nontrivial W := hχ
      exact Module.finrank_pos
    have hWx : ∀ w : W, ⁅x, (w : V)⁆ = 0 := by
      intro w
      have hx' : x ∈ (⁅(⊤ : LieIdeal ℂ L), A⁆ : LieIdeal ℂ L).toSubmodule := hx
      clear hx ih
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hx'
      induction hx' using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ ha hb => rw [add_lie, ha, hb, add_zero]
      | smul c _ _ ha => rw [smul_lie, ha, smul_zero]
      | mem z hz =>
        rcases hz with ⟨u, a, rfl⟩
        rw [lie_lie]
        have hw1 : ⁅(a : L), (w : V)⁆ = χ a • (w : V) :=
          (LieModule.mem_weightSpace χ w.1).mp w.2 a
        have huw : ⁅(u : L), (w : V)⁆ ∈ W := W.lie_mem (x := u.1) w.2
        have hw2 : ⁅(a : L), ⁅(u : L), (w : V)⁆⁆ = χ a • ⁅(u : L), (w : V)⁆ :=
          (LieModule.mem_weightSpace χ _).mp huw a
        rw [hw1, hw2, lie_smul, sub_self]
    let f : Module.End ℂ V := toEnd ℂ L V x ∘ₗ toEnd ℂ L V y
    have hfW : ∀ v ∈ W.toSubmodule, f v ∈ W.toSubmodule := fun v hv => W.lie_mem (W.lie_mem hv)
    rw [trace_eq_trace_restrict_add_trace_mapQ W.toSubmodule f hfW]
    have htr1 : LinearMap.trace ℂ W (f.restrict hfW) = 0 := by
      have hzero : f.restrict hfW = 0 := by
        ext ⟨v, hv⟩
        change ⁅x, ⁅y, v⁆⁆ = 0
        exact hWx ⟨⁅y, v⁆, W.lie_mem hv⟩
      rw [hzero, map_zero]
    have htr2 : LinearMap.trace ℂ (V ⧸ W) (Submodule.mapQ W.toSubmodule W.toSubmodule f hfW) = 0 := by
      have hmap_eq : Submodule.mapQ W.toSubmodule W.toSubmodule f hfW =
          toEnd ℂ L (V ⧸ W) x ∘ₗ toEnd ℂ L (V ⧸ W) y := by
        ext v
        rfl
      rw [hmap_eq]
      have hqlt : finrank ℂ (V ⧸ W) < n := by
        have hadd : finrank ℂ (V ⧸ W) + finrank ℂ W = finrank ℂ V :=
          Submodule.finrank_quotient_add_finrank W.toSubmodule
        omega
      exact ih (finrank ℂ (V ⧸ W)) hqlt rfl
    change LinearMap.trace ℂ W (f.restrict hfW) +
      LinearMap.trace ℂ (V ⧸ W) (Submodule.mapQ W.toSubmodule W.toSubmodule f hfW) = 0
    rw [htr1, htr2, add_zero]

end TraceAdditivity

section SymmetricPairCartan

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSemisimple ℂ g] (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : ∀ x, θ (θ x) = x)

abbrev fixSub : LieSubalgebra ℂ g := OMA.S_mo_511833.fixedSubalgebra θ

def minusSub : Submodule ℂ g where
  carrier := {x | θ x = -x}
  add_mem' := fun ha hb => by change θ _ = _; rw [map_add, ha, hb, neg_add]
  zero_mem' := by change θ 0 = -0; simp
  smul_mem' := fun c _ hx => by change θ _ = _; rw [map_smul, hx, smul_neg]

omit [FiniteDimensional ℂ g] [IsSemisimple ℂ g] in
include hθ in
lemma isCompl_fixSub_minusSub :
    IsCompl (fixSub θ).toSubmodule (minusSub θ) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    intro x ⟨h1, h2⟩
    change θ x = x at h1
    change θ x = -x at h2
    have h2x : (2 : ℂ) • x = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (h1.symm.trans h2)
    exact (smul_eq_zero.mp h2x).resolve_left (by norm_num)
  · rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨(2⁻¹ : ℂ) • (x + θ x), ?_, (2⁻¹ : ℂ) • (x - θ x), ?_, ?_⟩
    · change θ ((2⁻¹ : ℂ) • (x + θ x)) = (2⁻¹ : ℂ) • (x + θ x)
      rw [map_smul, map_add, hθ x, add_comm]
    · change θ ((2⁻¹ : ℂ) • (x - θ x)) = -((2⁻¹ : ℂ) • (x - θ x))
      rw [map_smul, map_sub, hθ x, ← smul_neg, neg_sub]
    · module

omit [FiniteDimensional ℂ g] [IsSemisimple ℂ g] in
lemma killingForm_fixSub_minusSub_zero (x y : g) (hx : x ∈ fixSub θ) (hy : y ∈ minusSub θ) :
    killingForm ℂ g x y = 0 := by
  have h1 : killingForm ℂ g (θ x) (θ y) = killingForm ℂ g x y :=
    LieAlgebra.killingForm_of_equiv_apply θ x y
  change θ x = x at hx
  change θ y = -y at hy
  rw [hx, hy, map_neg] at h1
  have h2 : 2 * killingForm ℂ g x y = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

include hθ in
lemma killingForm_restrict_fixSub_nondegenerate :
    ((killingForm ℂ g).restrict (fixSub θ).toSubmodule).Nondegenerate := by
  have : IsKilling ℂ g := inferInstance
  let Bk : LinearMap.BilinForm ℂ (fixSub θ) := (killingForm ℂ g).restrict (fixSub θ).toSubmodule
  have hBksym : Bk.IsSymm := ⟨fun x y => (LieModule.traceForm_isSymm ℂ g g).eq x.1 y.1⟩
  refine hBksym.isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  rw [LinearMap.separatingLeft_iff_ker_eq_bot]
  rw [LinearMap.BilinForm.ker_restrict_eq_of_codisjoint
    (isCompl_fixSub_minusSub θ hθ).codisjoint
    (fun x hx y hy => killingForm_fixSub_minusSub_zero θ x y hx hy)]
  ext ⟨x, hx⟩
  simp only [Submodule.mem_comap, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_bot]
  rw [← LinearMap.mem_ker, IsKilling.ker_killingForm_eq_bot, Submodule.mem_bot]
  exact ⟨fun h => Subtype.ext h, fun h => congr_arg Subtype.val h⟩

include hθ in
lemma fixSub_reductive :
    let k := fixSub θ
    let z := LieAlgebra.center ℂ k
    let s := LieAlgebra.derivedSeries ℂ k 1
    IsCompl z s ∧
    ((killingForm ℂ g).restrict (z.toSubmodule.map k.toSubmodule.subtype)).Nondegenerate ∧
    ((killingForm ℂ g).restrict (s.toSubmodule.map k.toSubmodule.subtype)).Nondegenerate ∧
    LieAlgebra.IsSemisimple ℂ s := by
  intro k z s
  let Bk : LinearMap.BilinForm ℂ k := (killingForm ℂ g).restrict k.toSubmodule
  have hBknd : Bk.Nondegenerate := killingForm_restrict_fixSub_nondegenerate θ hθ
  have hBksym : Bk.IsSymm := ⟨fun x y => (LieModule.traceForm_isSymm ℂ g g).eq x.1 y.1⟩
  have hBkinv : Bk.lieInvariant k := fun x y w => LieModule.traceForm_lieInvariant ℂ g g x.1 y.1 w.1
  -- z ⊓ s = ⊥
  have hzs_disj : Disjoint z s := by
    rw [disjoint_iff, eq_bot_iff]
    intro x ⟨hxz, hxs⟩
    rw [LieSubmodule.mem_bot]
    apply hBknd.1 x
    intro y
    change LinearMap.trace ℂ g (toEnd ℂ k g x ∘ₗ toEnd ℂ k g y) = 0
    exact trace_center_inter_derived_eq_zero hxz hxs y
  -- Bk.orthogonal s.toSubmodule = z.toSubmodule
  have horth_s : Bk.orthogonal s.toSubmodule = z.toSubmodule := by
    ext x
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro hx a
      -- Need ⁅a, x⁆ = 0
      apply hBknd.1 ⁅a, x⁆
      intro b
      have h1 : Bk ⁅a, x⁆ b = -Bk x ⁅a, b⁆ := hBkinv a x b
      have hab : ⁅a, b⁆ ∈ s := LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)
      have h2 : Bk ⁅a, b⁆ x = 0 := hx ⁅a, b⁆ hab
      rw [hBksym.eq] at h2
      rw [h1, h2, neg_zero]
    · intro hxz y hy
      have hy' : y ∈ (⁅(⊤ : LieIdeal ℂ k), (⊤ : LieIdeal ℂ k)⁆ : LieIdeal ℂ k).toSubmodule := hy
      clear hy
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hy'
      induction hy' using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      | smul c _ _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
      | mem w hw =>
        rcases hw with ⟨a, b, rfl⟩
        rw [hBkinv a.1 b.1 x]
        have hax : ⁅a.1, x⁆ = 0 := hxz a.1
        rw [hax, map_zero, neg_zero]
  have hcompl_sub : IsCompl z.toSubmodule s.toSubmodule := by
    rw [← horth_s]
    refine ((LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hBksym.isRefl).mpr ?_).symm
    rw [horth_s]
    exact LieSubmodule.disjoint_toSubmodule.mpr hzs_disj.symm
  have hcompl : IsCompl z s := LieSubmodule.isCompl_toSubmodule.mp hcompl_sub
  -- Nondegeneracy of Bk on z and s (and their images in g)
  have hBk_z_nd : (Bk.restrict z.toSubmodule).Nondegenerate := by
    refine (⟨fun a b => hBksym.eq a.1 b.1⟩ : (Bk.restrict z.toSubmodule).IsSymm).isRefl.nondegenerate_iff_separatingLeft.mpr ?_
    rw [LinearMap.separatingLeft_iff_ker_eq_bot]
    rw [LinearMap.BilinForm.ker_restrict_eq_of_codisjoint hcompl_sub.codisjoint
      (fun a ha b hb => by
        rw [← horth_s] at ha
        rw [hBksym.eq]
        exact (LinearMap.BilinForm.mem_orthogonal_iff.mp ha) b hb)]
    ext ⟨x, hx⟩
    simp only [Submodule.mem_comap, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_bot]
    have hker : LinearMap.ker Bk = ⊥ :=
      LinearMap.separatingLeft_iff_ker_eq_bot.mp (hBksym.isRefl.nondegenerate_iff_separatingLeft.mp hBknd)
    rw [← LinearMap.mem_ker, hker, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congr_arg Subtype.val h⟩
  have hBk_s_nd : (Bk.restrict s.toSubmodule).Nondegenerate := by
    refine (⟨fun a b => hBksym.eq a.1 b.1⟩ : (Bk.restrict s.toSubmodule).IsSymm).isRefl.nondegenerate_iff_separatingLeft.mpr ?_
    rw [LinearMap.separatingLeft_iff_ker_eq_bot]
    rw [LinearMap.BilinForm.ker_restrict_eq_of_codisjoint hcompl_sub.symm.codisjoint
      (fun a ha b hb => by
        rw [← horth_s] at hb
        exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hb) a ha)]
    ext ⟨x, hx⟩
    simp only [Submodule.mem_comap, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_bot]
    have hker : LinearMap.ker Bk = ⊥ :=
      LinearMap.separatingLeft_iff_ker_eq_bot.mp (hBksym.isRefl.nondegenerate_iff_separatingLeft.mp hBknd)
    rw [← LinearMap.mem_ker, hker, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congr_arg Subtype.val h⟩
  -- Semisimplicity of s
  have hss_s : LieAlgebra.IsSemisimple ℂ s := by
    let Bs : LinearMap.BilinForm ℂ s := Bk.restrict s.toSubmodule
    have hBssym : Bs.IsSymm := ⟨fun a b => hBksym.eq a.1 b.1⟩
    have hBsinv : Bs.lieInvariant s := fun x y w => hBkinv x.1 y.1 w.1
    apply InvariantForm.isSemisimple_of_nondegenerate Bs hBk_s_nd hBsinv hBssym.isRefl
    intro A hAatom hAabel
    -- A is solvable because it is abelian
    have hAsolv : LieAlgebra.IsSolvable A := by
      apply LieAlgebra.IsSolvable.mk (R := ℂ) (k := 1)
      rw [eq_bot_iff]
      intro a ha
      have ha' : a ∈ (⁅(⊤ : LieIdeal ℂ A), (⊤ : LieIdeal ℂ A)⁆ : LieIdeal ℂ A).toSubmodule := ha
      clear ha
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at ha'
      induction ha' using Submodule.span_induction with
      | zero => exact zero_mem _
      | add _ _ _ _ hu hv => exact add_mem hu hv
      | smul c _ _ hu => exact Submodule.smul_mem _ c hu
      | mem w hw =>
        rcases hw with ⟨u, v, rfl⟩
        rw [LieSubmodule.mem_bot]
        exact trivial_lie_zero _ _ u.1 v.1
    by_cases hcomm : (⁅(⊤ : LieIdeal ℂ s), A⁆ : LieIdeal ℂ s) = ⊥
    · -- Then A ≤ center ℂ s, hence every a ∈ A lies in z ⊓ s = ⊥!
      apply hAatom.1
      rw [eq_bot_iff]
      intro a ha
      rw [LieSubmodule.mem_bot]
      have ha_z : a.1 ∈ z := by
        intro x
        have hx : x ∈ z ⊔ s := by rw [hcompl.sup_eq_top]; trivial
        rw [LieSubmodule.mem_sup] at hx
        obtain ⟨u, hu, v, hv, rfl⟩ := hx
        rw [add_lie]
        have hua : ⁅u, a.1⁆ = 0 := by
          have := hu a.1
          rw [← lie_skew] at this
          exact neg_eq_zero.mp this
        have hva : ⁅v, a.1⁆ = 0 := by
          have hm : ⁅(⟨v, hv⟩ : s), a⁆ ∈ (⁅(⊤ : LieIdeal ℂ s), A⁆ : LieIdeal ℂ s) :=
            LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) ha
          rw [hcomm, LieSubmodule.mem_bot] at hm
          exact congr_arg Subtype.val hm
        rw [hua, hva, add_zero]
      have ha_bot : a.1 ∈ z ⊓ s := ⟨ha_z, a.2⟩
      rw [hzs_disj.eq_bot, LieSubmodule.mem_bot] at ha_bot
      exact Subtype.ext ha_bot
    · -- Since A is an atom and ⁅⊤, A⁆ ≤ A is nonzero, ⁅⊤, A⁆ = A
      have heqA : (⁅(⊤ : LieIdeal ℂ s), A⁆ : LieIdeal ℂ s) = A :=
        (hAatom.le_iff.mp (LieSubmodule.lie_le_right A ⊤)).resolve_left hcomm
      apply hAatom.1
      rw [eq_bot_iff]
      intro a ha
      rw [LieSubmodule.mem_bot]
      apply hBk_s_nd.1 a
      intro b
      change LinearMap.trace ℂ g (toEnd ℂ s g a ∘ₗ toEnd ℂ s g b) = 0
      exact trace_lie_solvable_ideal_eq_zero A (heqA.symm ▸ ha) b
  -- Transfer nondegeneracy to submodules of g
  have hnd_map : ∀ (M : Submodule ℂ k), (Bk.restrict M).Nondegenerate →
      ((killingForm ℂ g).restrict (M.map k.toSubmodule.subtype)).Nondegenerate := by
    intro M hM
    have hsym : ((killingForm ℂ g).restrict (M.map k.toSubmodule.subtype)).IsSymm :=
      ⟨fun a b => (LieModule.traceForm_isSymm ℂ g g).eq a.1 b.1⟩
    refine hsym.isRefl.nondegenerate_iff_separatingLeft.mpr ?_
    intro ⟨_, ⟨x, hxM, rfl⟩⟩ hx
    apply Subtype.ext
    change (x : g) = 0
    have hx0 : (⟨x, hxM⟩ : M) = 0 := by
      apply hM.1 ⟨x, hxM⟩
      intro ⟨y, hyM⟩
      exact hx ⟨y.1, ⟨y, hyM, rfl⟩⟩
    exact congr_arg (fun u : M => (u.1 : g)) hx0
  exact ⟨hcompl, hnd_map z.toSubmodule hBk_z_nd, hnd_map s.toSubmodule hBk_s_nd, hss_s⟩

lemma isSemisimple_ad_of_mem_cartan_fixSub
    (t : LieSubalgebra ℂ (fixSub θ)) [IsLieAbelian t]
    (ht_norm : t.normalizer = t)
    (ht_nd : ((killingForm ℂ g).restrict (t.toSubmodule.map (fixSub θ).toSubmodule.subtype)).Nondegenerate)
    (x : t) :
    (ad ℂ g (x.1 : g)).IsSemisimple := by
  have : IsKilling ℂ g := inferInstance
  -- Jordan-Chevalley decomposition of ad ℂ g x
  obtain ⟨N, hN_adj, S, hS_adj, hN_nil, hS_ss, hNS⟩ :=
    (ad ℂ g (x.1 : g)).exists_isNilpotent_isSemisimple
  have hS_comm : Commute (ad ℂ g (x.1 : g)) S :=
    Algebra.commute_of_mem_adjoin_self hS_adj
  have hN_eq : N = ad ℂ g (x.1 : g) - S := eq_sub_of_add_eq hNS.symm
  -- S is a derivation of g (same proof as Weights/Killing.lean lines 333-362)
  have hS_eig : ∀ (μ : ℂ) (y : g), y ∈ (ad ℂ g (x.1 : g)).maxGenEigenspace μ → S y = μ • y := by
    intro μ y hy
    rw [Module.End.maxGenEigenspace_eq] at hy
    exact Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hy hS_comm
      hS_ss.isFinitelySemisimple (hN_eq ▸ hN_nil)
  have hS_der_eig : ∀ (μ ν : ℂ) (y z : g),
      y ∈ (ad ℂ g (x.1 : g)).maxGenEigenspace μ →
      z ∈ (ad ℂ g (x.1 : g)).maxGenEigenspace ν →
      S ⁅y, z⁆ = ⁅S y, z⁆ + ⁅y, S z⁆ := by
    intro μ ν y z hy hz
    have hyz : ⁅y, z⁆ ∈ (ad ℂ g (x.1 : g)).maxGenEigenspace (μ + ν) :=
      LieModule.lie_mem_maxGenEigenspace_toEnd hy hz
    rw [hS_eig _ _ hy, hS_eig _ _ hz, hS_eig _ _ hyz, smul_lie, lie_smul, add_smul]
  have hS_der : ∀ y z : g, S ⁅y, z⁆ = ⁅y, S z⁆ - ⁅z, S y⁆ := by
    have hspan : ⨆ μ : ℂ, (ad ℂ g (x.1 : g)).maxGenEigenspace μ = ⊤ :=
      Module.End.iSup_maxGenEigenspace_eq_top _
    have h1 : ∀ y z : g, S ⁅y, z⁆ = ⁅S y, z⁆ + ⁅y, S z⁆ := by
      intro y z
      have hy : y ∈ ⨆ μ : ℂ, (ad ℂ g (x.1 : g)).maxGenEigenspace μ := by rw [hspan]; trivial
      have hz : z ∈ ⨆ ν : ℂ, (ad ℂ g (x.1 : g)).maxGenEigenspace ν := by rw [hspan]; trivial
      induction hy using Submodule.iSup_induction' with
      | zero => simp
      | add _ _ _ _ ha hb => rw [add_lie, map_add, map_add, add_lie, add_lie, ha, hb]; abel
      | mem μ u hu =>
        induction hz using Submodule.iSup_induction' with
        | zero => simp
        | add _ _ _ _ ha hb => rw [lie_add, map_add, map_add, lie_add, lie_add, ha, hb]; abel
        | mem ν v hv => exact hS_der_eig μ ν u v hu hv
    intro y z
    rw [h1 y z, ← lie_skew z (S y)]
    abel
  let S' : LieDerivation ℂ g g := ⟨S, hS_der⟩
  obtain ⟨ys, hys⟩ := LieDerivation.IsKilling.exists_eq_ad S'
  have hS_eq_ad : S = ad ℂ g ys := by
    ext v
    change S' v = ⁅ys, v⁆
    rw [← hys]
    exact LinearMap.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply ys) v
  let yn : g := (x.1 : g) - ys
  have hN_eq_ad : N = ad ℂ g yn := by
    rw [hN_eq, hS_eq_ad, map_sub]
  -- Any linear equiv conjugating ad(x) to itself also conjugates any polynomial in ad(x) to itself
  have hconj_adjoin : ∀ (e : g ≃ₗ[ℂ] g) (f : Module.End ℂ g),
      e.conj (ad ℂ g (x.1 : g)) = ad ℂ g (x.1 : g) →
      f ∈ Algebra.adjoin ℂ ({ad ℂ g (x.1 : g)} : Set (Module.End ℂ g)) →
      e.conj f = f := by
    intro e f he hf
    let algConj : Module.End ℂ g →ₐ[ℂ] Module.End ℂ g :=
      { toFun := e.conj
        map_one' := by ext v; simp [LinearEquiv.conj_apply]
        map_mul' := fun a b => by ext v; simp [LinearEquiv.conj_apply]
        map_zero' := by ext v; simp [LinearEquiv.conj_apply]
        map_add' := fun a b => by ext v; simp [LinearEquiv.conj_apply]
        commutes' := fun c => by ext v; simp [LinearEquiv.conj_apply] }
    have hmem : f ∈ AlgHom.equalizer algConj (AlgHom.id ℂ _) := by
      refine Algebra.adjoin_le ?_ hf
      rintro _ rfl
      exact he
    exact hmem
  -- θ fixes yn, so yn ∈ fixSub θ
  have hyn_k : yn ∈ fixSub θ := by
    have hconjθ : θ.toLinearEquiv.conj (ad ℂ g (x.1 : g)) = ad ℂ g (x.1 : g) := by
      ext v
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, ad_apply]
      change θ ⁅(x.1 : g), θ.symm v⁆ = ⁅(x.1 : g), v⁆
      rw [LieEquiv.map_lie]
      have hxθ : θ (x.1 : g) = (x.1 : g) := x.1.2
      rw [hxθ, θ.apply_symm_apply]
    have hNθ : θ.toLinearEquiv.conj N = N := hconj_adjoin θ.toLinearEquiv N hconjθ hN_adj
    have had_eq : ad ℂ g (θ yn) = ad ℂ g yn := by
      rw [← hN_eq_ad]
      ext v
      have := LinearMap.congr_fun hNθ v
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply] at this
      rw [← this, hN_eq_ad]
      change ⁅θ yn, v⁆ = θ ⁅yn, θ.symm v⁆
      rw [LieEquiv.map_lie, θ.apply_symm_apply]
    have hsub : θ yn - yn ∈ LieAlgebra.center ℂ g := by
      intro v
      have h0 : ⁅θ yn - yn, v⁆ = 0 := by
        rw [sub_lie, sub_eq_zero]
        exact LinearMap.congr_fun had_eq v
      rw [← lie_skew] at h0
      exact neg_eq_zero.mp h0
    rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
  -- yn commutes with every u ∈ t, so yn ∈ t.normalizer = t
  have hyn_comm_t : ∀ u : t, ⁅(u.1 : g), yn⁆ = 0 := by
    intro u
    have hcomm_ux : Commute (ad ℂ g (u.1 : g)) (ad ℂ g (x.1 : g)) := by
      ext v
      simp only [Module.End.mul_apply, ad_apply]
      have hux : ⁅(u.1 : g), (x.1 : g)⁆ = 0 := by
        have h0 : ⁅u, x⁆ = 0 := trivial_lie_zero _ _ u x
        exact congr_arg (fun w : t => (w.1 : g)) h0
      rw [leibniz_lie, hux, zero_lie, zero_add]
    have hcomm_uN : Commute (ad ℂ g (u.1 : g)) N :=
      Algebra.commute_of_mem_adjoin_singleton_of_commute hN_adj hcomm_ux
    have hbracket : ad ℂ g ⁅(u.1 : g), yn⁆ = 0 := by
      ext v
      change ⁅⁅(u.1 : g), yn⁆, v⁆ = 0
      rw [lie_lie]
      have := LinearMap.congr_fun hcomm_uN.eq v
      rw [hN_eq_ad] at this
      exact sub_eq_zero.mpr this
    have hmem : ⁅(u.1 : g), yn⁆ ∈ LieAlgebra.center ℂ g := by
      intro v
      have h0 := LinearMap.congr_fun hbracket v
      change ⁅⁅(u.1 : g), yn⁆, v⁆ = 0 at h0
      rw [← lie_skew] at h0
      exact neg_eq_zero.mp h0
    rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hmem
    exact hmem
  have hyn_t : (⟨yn, hyn_k⟩ : fixSub θ) ∈ t := by
    rw [← ht_norm, LieSubalgebra.mem_normalizer_iff]
    intro u hu
    have h0 : ⁅u, (⟨yn, hyn_k⟩ : fixSub θ)⁆ = 0 := Subtype.ext (hyn_comm_t ⟨u, hu⟩)
    have h1 : ⁅(⟨yn, hyn_k⟩ : fixSub θ), u⁆ = 0 := by rw [← lie_skew, h0, neg_zero]
    rw [h1]
    exact zero_mem t
  -- Hence yn = 0 by nondegeneracy of B|_t!
  have hyn_zero : yn = 0 := by
    let yn_mem : t.toSubmodule.map (fixSub θ).toSubmodule.subtype :=
      ⟨yn, ⟨⟨yn, hyn_k⟩, hyn_t, rfl⟩⟩
    have h0 : yn_mem = 0 := by
      apply ht_nd.1 yn_mem
      rintro ⟨_, ⟨u, hu, rfl⟩⟩
      change LinearMap.trace ℂ g (ad ℂ g yn ∘ₗ ad ℂ g (u : g)) = 0
      rw [← hN_eq_ad]
      have hcomm_Nu : Commute N (ad ℂ g (u : g)) := by
        ext v
        have h1 := hyn_comm_t ⟨u, hu⟩
        rw [hN_eq_ad]
        simp only [Module.End.mul_apply, ad_apply]
        have h2 := lie_lie (u : g) yn v
        rw [h1, zero_lie] at h2
        exact (sub_eq_zero.mp h2.symm).symm
      exact IsNilpotent.eq_zero (LinearMap.isNilpotent_trace_of_isNilpotent
        (hcomm_Nu.isNilpotent_mul_right hN_nil))
    exact congr_arg Subtype.val h0
  have hN_zero : N = 0 := by rw [hN_eq_ad, hyn_zero, map_zero]
  rw [hNS, hN_zero, zero_add]
  exact hS_ss

structure ThetaStableCartan
    {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g] (θ : g ≃ₗ⁅ℂ⁆ g) where
  ts : LieSubalgebra ℂ (derivedSeries ℂ (fixSub θ) 1)
  ts_cartan : ts.IsCartanSubalgebra
  t : LieSubalgebra ℂ (fixSub θ)
  t_abelian : IsLieAbelian t
  t_eq_sup : t.toSubmodule =
    (center ℂ (fixSub θ)).toSubmodule ⊔
      ts.toSubmodule.map (derivedSeries ℂ (fixSub θ) 1).toSubmodule.subtype
  h : LieSubalgebra ℂ g
  h_cartan : h.IsCartanSubalgebra
  t_le_h : ∀ x : t, (x.1 : g) ∈ h
  h_theta : ∀ x ∈ h, θ x ∈ h
  h_inter_k : ∀ x (hx : x ∈ fixSub θ), x ∈ h → ⟨x, hx⟩ ∈ t
  t_ss : ∀ x : t, (ad ℂ g (x.1 : g)).IsSemisimple
  no_zero_root : ∀ α : h.root, ∃ u : t, α.1 ⟨(u.1 : g), t_le_h u⟩ ≠ 0
  s_semisimple : LieAlgebra.IsSemisimple ℂ (derivedSeries ℂ (fixSub θ) 1)
  k_compl : IsCompl (center ℂ (fixSub θ)) (derivedSeries ℂ (fixSub θ) 1)

include hθ in
theorem exists_theta_stable_cartan : Nonempty (ThetaStableCartan θ) := by
  let k := fixSub θ
  let z := center ℂ k
  let s := derivedSeries ℂ k 1
  obtain ⟨hcompl, hnd_z, hnd_s, hss_s⟩ := fixSub_reductive θ hθ
  have : LieAlgebra.IsSemisimple ℂ s := hss_s
  have : IsKilling ℂ s := inferInstance
  have : IsKilling ℂ g := inferInstance
  obtain ⟨x_reg, hts_cartan⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ s
  let ts : LieSubalgebra ℂ s := LieSubalgebra.engel ℂ x_reg
  have : ts.IsCartanSubalgebra := hts_cartan
  have hts_abel : IsLieAbelian ts := IsKilling.instIsLieAbelianOfIsCartanSubalgebra ℂ s ts
  -- Orthogonality of z and s under killingForm ℂ g
  have hzs_orth : ∀ (u : k), u ∈ z → ∀ (v : k), v ∈ s → killingForm ℂ g u.1 v.1 = 0 := by
    intro u hu v hv
    have hv' : v ∈ (⁅(⊤ : LieIdeal ℂ k), (⊤ : LieIdeal ℂ k)⁆ : LieIdeal ℂ k).toSubmodule := hv
    clear hv
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hv'
    induction hv' using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb =>
      change killingForm ℂ g u.1 (a.1 + b.1) = 0
      rw [map_add, ha, hb, add_zero]
    | smul c _ _ ha => rw [SetLike.val_smul, map_smul, ha, smul_zero]
    | mem w hw =>
      rcases hw with ⟨a, b, rfl⟩
      change killingForm ℂ g u.1 ⁅a.1.1, b.1.1⁆ = 0
      have hinv := LieModule.traceForm_lieInvariant ℂ g g a.1.1 u.1 b.1.1
      have hcomm : ⁅a.1.1, u.1⁆ = 0 := by
        have h0 : ⁅a.1, u⁆ = 0 := hu a.1
        exact congr_arg Subtype.val h0
      rw [hcomm, map_zero, LinearMap.zero_apply] at hinv
      exact neg_eq_zero.mp hinv.symm
  -- Define t = z ⊔ ts inside k
  let ts_in_k : Submodule ℂ k := ts.toSubmodule.map s.toSubmodule.subtype
  let tSub : Submodule ℂ k := z.toSubmodule ⊔ ts_in_k
  have ht_comm : ∀ x ∈ tSub, ∀ y ∈ tSub, ⁅x, y⁆ = 0 := by
    intro x hx y hy
    rw [Submodule.mem_sup] at hx hy
    obtain ⟨xz, hxz, xs, ⟨⟨xs', hxs'⟩, hxs_ts, rfl⟩, rfl⟩ := hx
    obtain ⟨yz, hyz, ys, ⟨⟨ys', hys'⟩, hys_ts, rfl⟩, rfl⟩ := hy
    change ⁅xz + xs', yz + ys'⁆ = 0
    have h1 : ⁅xz, yz + ys'⁆ = 0 := by
      have h0 : ⁅yz + ys', xz⁆ = 0 := hxz (yz + ys')
      rw [← lie_skew, h0, neg_zero]
    have h2 : ⁅xs', yz⁆ = 0 := hyz xs'
    have h3 : ⁅xs', ys'⁆ = 0 := by
      have h0 : ⁅(⟨⟨xs', hxs'⟩, hxs_ts⟩ : ts), (⟨⟨ys', hys'⟩, hys_ts⟩ : ts)⁆ = 0 :=
        trivial_lie_zero _ _ _ _
      exact congr_arg (fun w : ts => (w.1.1 : k)) h0
    rw [add_lie, h1, zero_add, lie_add, h2, h3, add_zero]
  let t : LieSubalgebra ℂ k :=
    { tSub with
      lie_mem' := fun {x y} hx hy => by
        rw [ht_comm x hx y hy]
        exact zero_mem tSub }
  have ht_abel : IsLieAbelian t :=
    ⟨fun x y => Subtype.ext (ht_comm x.1 x.2 y.1 y.2)⟩
  -- t ⊓ s = ts_in_k
  have ht_inf_s : ∀ w : k, w ∈ t → w ∈ s → ∃ hw : w ∈ s, (⟨w, hw⟩ : s) ∈ ts := by
    intro w hwt hws
    have hwt' : w ∈ tSub := hwt
    rw [Submodule.mem_sup] at hwt'
    obtain ⟨wz, hwz, ws, ⟨ws', hws'_ts, rfl⟩, rfl⟩ := hwt'
    have hwz_s : wz ∈ s := by
      have hsub : wz + ws'.1 - ws'.1 ∈ s := sub_mem hws ws'.2
      simpa using hsub
    have hwz_bot : wz ∈ z ⊓ s := ⟨hwz, hwz_s⟩
    rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hwz_bot
    subst hwz_bot
    rw [zero_add]
    exact ⟨ws'.2, hws'_ts⟩
  -- t is self-normalizing in k
  have ht_norm : t.normalizer = t := by
    refine le_antisymm ?_ t.le_normalizer
    intro x hx
    rw [LieSubalgebra.mem_normalizer_iff] at hx
    have hx_sup : x ∈ z ⊔ s := by rw [hcompl.sup_eq_top]; trivial
    rw [LieSubmodule.mem_sup] at hx_sup
    obtain ⟨xz, hxz, xs, hxs, rfl⟩ := hx_sup
    have hxz_t : xz ∈ t := Submodule.mem_sup_left hxz
    have hxs_ts : (⟨xs, hxs⟩ : s) ∈ ts := by
      rw [← (inferInstance : ts.IsCartanSubalgebra).self_normalizing, LieSubalgebra.mem_normalizer_iff]
      intro u hu
      have hu_t : (u : k) ∈ t := Submodule.mem_sup_right ⟨u, hu, rfl⟩
      have hxu : ⁅xz + xs, (u : k)⁆ ∈ t := hx (u : k) hu_t
      have hxz_u : ⁅xz, (u : k)⁆ = 0 := by
        have h0 : ⁅(u : k), xz⁆ = 0 := hxz (u : k)
        rw [← lie_skew, h0, neg_zero]
      rw [add_lie, hxz_u, zero_add] at hxu
      have hxs_u_s : ⁅xs, (u : k)⁆ ∈ s := s.lie_mem u.2
      obtain ⟨_, hmem⟩ := ht_inf_s ⁅xs, (u : k)⁆ hxu hxs_u_s
      exact hmem
    exact t.add_mem hxz_t (Submodule.mem_sup_right ⟨⟨xs, hxs⟩, hxs_ts, rfl⟩)
  -- ts is killingForm-orthogonal to nonzero root spaces in s
  have hts_orth_pos : ∀ (x : ts) (α : ts → ℂ), α ≠ 0 →
      ∀ y ∈ rootSpace ts α, killingForm ℂ g x.1.1.1 y.1.1 = 0 := by
    intro x α hα y hy
    have hex : ∃ u : ts, α u ≠ 0 := by
      by_contra h
      push Not at h
      exact hα (funext h)
    obtain ⟨u, hu⟩ := hex
    have huy : ⁅u, y⁆ = α u • y := IsKilling.lie_eq_smul_of_mem_rootSpace hy u
    have hux : ⁅u, x⁆ = 0 := trivial_lie_zero _ _ u x
    have hux_g : ⁅(u.1.1.1 : g), (x.1.1.1 : g)⁆ = 0 :=
      congr_arg (fun w : ts => (w.1.1.1 : g)) hux
    have huy_g : ⁅(u.1.1.1 : g), (y.1.1 : g)⁆ = α u • (y.1.1 : g) :=
      congr_arg (fun w : s => (w.1.1 : g)) huy
    have hinv := LieModule.traceForm_lieInvariant ℂ g g u.1.1.1 x.1.1.1 y.1.1
    rw [hux_g, map_zero, LinearMap.zero_apply, huy_g, map_smul, smul_eq_mul] at hinv
    have hmul : α u * killingForm ℂ g x.1.1.1 y.1.1 = 0 := neg_eq_zero.mp hinv.symm
    exact (mul_eq_zero.mp hmul).resolve_left hu
  -- Nondegeneracy of killingForm ℂ g restricted to t
  have ht_nd : ((killingForm ℂ g).restrict (t.toSubmodule.map k.toSubmodule.subtype)).Nondegenerate := by
    have hsym : ((killingForm ℂ g).restrict (t.toSubmodule.map k.toSubmodule.subtype)).IsSymm :=
      ⟨fun a b => (LieModule.traceForm_isSymm ℂ g g).eq a.1 b.1⟩
    refine hsym.isRefl.nondegenerate_iff_separatingLeft.mpr ?_
    rintro ⟨_, ⟨x, hxt, rfl⟩⟩ hx
    apply Subtype.ext
    change (x : g) = 0
    have hxt' : x ∈ tSub := hxt
    rw [Submodule.mem_sup] at hxt'
    obtain ⟨xz, hxz, _, ⟨xs, hxs_ts, rfl⟩, rfl⟩ := hxt'
    -- First show xz = 0
    have hxz0 : (xz : g) = 0 := by
      have h0 : (⟨xz.1, ⟨xz, hxz, rfl⟩⟩ : z.toSubmodule.map k.toSubmodule.subtype) = 0 := by
        apply hnd_z.1
        rintro ⟨_, ⟨uz, huz, rfl⟩⟩
        have huz_t : uz ∈ t := Submodule.mem_sup_left huz
        have htot : killingForm ℂ g (xz.1 + xs.1.1) uz.1 = 0 :=
          hx ⟨uz.1, ⟨uz, huz_t, rfl⟩⟩
        rw [map_add, LinearMap.add_apply] at htot
        have hxs_uz : killingForm ℂ g xs.1.1 uz.1 = 0 :=
          (LieModule.traceForm_comm ℂ g g xs.1.1 uz.1).trans (hzs_orth uz huz xs.1 xs.2)
        rw [hxs_uz, add_zero] at htot
        exact htot
      exact congr_arg Subtype.val h0
    have hxs_orth : ∀ u ∈ t, killingForm ℂ g xs.1.1 (u : g) = 0 := by
      intro u hu
      have htot : killingForm ℂ g (xz.1 + xs.1.1) (u : g) = 0 :=
        hx ⟨u.1, ⟨u, hu, rfl⟩⟩
      rw [hxz0, zero_add] at htot
      exact htot
    -- Now show xs = 0 using hnd_s and root space decomposition of s
    have hxs0 : (xs.1.1 : g) = 0 := by
      have h0 : (⟨xs.1.1, ⟨xs.1, xs.2, rfl⟩⟩ : s.toSubmodule.map k.toSubmodule.subtype) = 0 := by
        apply hnd_s.1
        rintro ⟨_, ⟨w, hw, rfl⟩⟩
        suffices ∀ ws : s, killingForm ℂ g xs.1.1 ws.1.1 = 0 from this ⟨w, hw⟩
        intro ws
        have hws_top : ws ∈ ⨆ α : ts → ℂ, rootSpace ts α := by
          rw [LieModule.iSup_genWeightSpace_eq_top ℂ ts s]; trivial
        induction hws_top using LieSubmodule.iSup_induction' with
        | zero => simp
        | add _ _ _ _ ha hb =>
          change killingForm ℂ g xs.1.1 (_ + _) = 0
          rw [map_add, ha, hb, add_zero]
        | mem α y hy =>
          by_cases hα : α = 0
          · subst hα
            rw [LieAlgebra.rootSpace_zero_eq ℂ s ts, LieSubalgebra.mem_toLieSubmodule] at hy
            have hy_t : (y.1 : k) ∈ t := Submodule.mem_sup_right ⟨y, hy, rfl⟩
            exact hxs_orth y.1 hy_t
          · exact hts_orth_pos ⟨xs, hxs_ts⟩ α hα y hy
      exact congr_arg Subtype.val h0
    change xz.1 + xs.1.1 = 0
    rw [hxz0, zero_add]
    exact hxs0
  -- Every x ∈ t has semisimple ad ℂ g x
  have ht_ss : ∀ x : t, (ad ℂ g (x.1 : g)).IsSemisimple :=
    isSemisimple_ad_of_mem_cartan_fixSub θ t ht_norm ht_nd
  -- Define h = centralizer of t in g
  let h : LieSubalgebra ℂ g :=
    { carrier := {x : g | ∀ u : t, ⁅(u.1 : g), x⁆ = 0}
      zero_mem' := fun u => lie_zero _
      add_mem' := fun hx hy u => by rw [lie_add, hx u, hy u, add_zero]
      smul_mem' := fun c _ hx u => by rw [lie_smul, hx u, smul_zero]
      lie_mem' := fun hx hy u => by rw [leibniz_lie, hx u, hy u, zero_lie, lie_zero, add_zero] }
  have ht_le_h : ∀ x : t, (x.1 : g) ∈ h := by
    intro x u
    have h0 : ⁅u, x⁆ = 0 := trivial_lie_zero _ _ u x
    exact congr_arg (fun w : t => (w.1 : g)) h0
  have hh_theta : ∀ x ∈ h, θ x ∈ h := by
    intro x hx u
    have huθ : θ (u.1 : g) = (u.1 : g) := u.1.2
    rw [← huθ, ← LieEquiv.map_lie, hx u, map_zero]
  have hh_inter_k : ∀ x (hx : x ∈ fixSub θ), x ∈ h → ⟨x, hx⟩ ∈ t := by
    intro x hxk hxh
    rw [← ht_norm, LieSubalgebra.mem_normalizer_iff]
    intro u hu
    have h0 : ⁅(u : g), x⁆ = 0 := hxh ⟨u, hu⟩
    have h1 : ⁅x, (u : g)⁆ = 0 := by rw [← lie_skew, h0, neg_zero]
    have h2 : ⁅(⟨x, hxk⟩ : k), u⁆ = 0 := Subtype.ext h1
    rw [h2]
    exact zero_mem t
  -- h is abelian
  have hh_abel : IsLieAbelian h := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    change ⁅(x : g), (y : g)⁆ = 0
    let xk : g := (2 : ℂ)⁻¹ • (x.1 + θ x.1)
    let xp : g := (2 : ℂ)⁻¹ • (x.1 - θ x.1)
    let yk : g := (2 : ℂ)⁻¹ • (y.1 + θ y.1)
    let yp : g := (2 : ℂ)⁻¹ • (y.1 - θ y.1)
    have hx_eq : x.1 = xk + xp := by
      simp only [xk, xp, ← smul_add]
      have : (x.1 + θ x.1) + (x.1 - θ x.1) = (2 : ℂ) • x.1 := by
        rw [two_smul]; abel
      rw [this, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    have hy_eq : y.1 = yk + yp := by
      simp only [yk, yp, ← smul_add]
      have : (y.1 + θ y.1) + (y.1 - θ y.1) = (2 : ℂ) • y.1 := by
        rw [two_smul]; abel
      rw [this, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    have hxk_k : xk ∈ fixSub θ := by
      change θ xk = xk
      simp only [xk, map_smul, map_add, hθ, add_comm]
    have hyk_k : yk ∈ fixSub θ := by
      change θ yk = yk
      simp only [yk, map_smul, map_add, hθ, add_comm]
    have hxp_p : θ xp = -xp := by
      simp only [xp, map_smul, map_sub, hθ, ← smul_neg, neg_sub]
    have hyp_p : θ yp = -yp := by
      simp only [yp, map_smul, map_sub, hθ, ← smul_neg, neg_sub]
    have hxk_h : xk ∈ h := h.smul_mem _ (h.add_mem x.2 (hh_theta x.1 x.2))
    have hxp_h : xp ∈ h := h.smul_mem _ (h.sub_mem x.2 (hh_theta x.1 x.2))
    have hyk_h : yk ∈ h := h.smul_mem _ (h.add_mem y.2 (hh_theta y.1 y.2))
    have hyp_h : yp ∈ h := h.smul_mem _ (h.sub_mem y.2 (hh_theta y.1 y.2))
    have hxk_t : (⟨xk, hxk_k⟩ : k) ∈ t := hh_inter_k xk hxk_k hxk_h
    have hyk_t : (⟨yk, hyk_k⟩ : k) ∈ t := hh_inter_k yk hyk_k hyk_h
    have h1 : ⁅xk, y.1⁆ = 0 := y.2 ⟨⟨xk, hxk_k⟩, hxk_t⟩
    have h2 : ⁅xp, yk⁆ = 0 := by
      have h0 := hxp_h ⟨⟨yk, hyk_k⟩, hyk_t⟩
      rw [← lie_skew, h0, neg_zero]
    have h3 : ⁅xp, yp⁆ = 0 := by
      have hxy_k : ⁅xp, yp⁆ ∈ fixSub θ := by
        change θ ⁅xp, yp⁆ = ⁅xp, yp⁆
        rw [LieEquiv.map_lie, hxp_p, hyp_p, neg_lie, lie_neg, neg_neg]
      have hxy_h : ⁅xp, yp⁆ ∈ h := h.lie_mem' hxp_h hyp_h
      have hxy_t : (⟨⁅xp, yp⁆, hxy_k⟩ : k) ∈ t := hh_inter_k ⁅xp, yp⁆ hxy_k hxy_h
      have h0 : (⟨⁅xp, yp⁆, ⟨⟨⁅xp, yp⁆, hxy_k⟩, hxy_t, rfl⟩⟩ :
          t.toSubmodule.map k.toSubmodule.subtype) = 0 := by
        apply ht_nd.1
        rintro ⟨_, ⟨u, hu, rfl⟩⟩
        change killingForm ℂ g ⁅xp, yp⁆ (u : g) = 0
        have hinv := LieModule.traceForm_lieInvariant ℂ g g xp yp (u : g)
        have hxu : ⁅xp, (u : g)⁆ = 0 := by
          have h0 := hxp_h ⟨u, hu⟩
          rw [← lie_skew, h0, neg_zero]
        rw [hxu, map_zero, neg_zero] at hinv
        exact hinv
      exact congr_arg Subtype.val h0
    rw [hx_eq, add_lie, h1, zero_add, hy_eq, lie_add, h2, h3, add_zero]
  -- h is self-normalizing in g
  have hh_norm : h.normalizer = h := by
    refine le_antisymm ?_ h.le_normalizer
    intro x hx u
    rw [LieSubalgebra.mem_normalizer_iff] at hx
    have hxu : ⁅x, (u.1 : g)⁆ ∈ h := hx (u.1 : g) (ht_le_h u)
    have hux : ⁅(u.1 : g), x⁆ ∈ h := by
      rw [← lie_skew]
      exact h.neg_mem hxu
    have hpow2 : ((ad ℂ g (u.1 : g)) ^ 2) x = 0 := by
      simp only [sq, Module.End.mul_apply, ad_apply]
      exact hux u
    have hmem_gen : x ∈ (ad ℂ g (u.1 : g)).maxGenEigenspace 0 := by
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨2, by simpa using hpow2⟩
    rw [(ht_ss u).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
      Module.End.mem_eigenspace_iff, zero_smul] at hmem_gen
    exact hmem_gen
  have hh_cartan : h.IsCartanSubalgebra := ⟨inferInstance, hh_norm⟩
  -- No root of (g, h) vanishes on t
  have hno_zero_root : ∀ α : h.root, ∃ u : t, α.1 ⟨(u.1 : g), ht_le_h u⟩ ≠ 0 := by
    intro α
    by_contra hvan
    push Not at hvan
    obtain ⟨x, hx, hx0⟩ := α.1.exists_ne_zero
    have hxh : x ∈ h := by
      intro u
      have h1 := IsKilling.lie_eq_smul_of_mem_rootSpace hx ⟨(u.1 : g), ht_le_h u⟩
      rw [hvan u, zero_smul] at h1
      exact h1
    have hx_zero : x ∈ rootSpace h (0 : h → ℂ) := by
      rw [LieAlgebra.rootSpace_zero_eq ℂ g h]
      exact hxh
    have hα_ne : (α.1 : h → ℂ) ≠ 0 := LieSubalgebra.isNonZero_coe_root α
    have hdisj : Disjoint (rootSpace h (α.1 : h → ℂ)) (rootSpace h (0 : h → ℂ)) :=
      (LieModule.iSupIndep_genWeightSpace ℂ h g).pairwiseDisjoint hα_ne
    have hbot : x ∈ rootSpace h (α.1 : h → ℂ) ⊓ rootSpace h (0 : h → ℂ) := ⟨hx, hx_zero⟩
    rw [hdisj.eq_bot, LieSubmodule.mem_bot] at hbot
    exact hx0 hbot
  exact ⟨{
    ts := ts
    ts_cartan := hts_cartan
    t := t
    t_abelian := ht_abel
    t_eq_sup := rfl
    h := h
    h_cartan := hh_cartan
    t_le_h := ht_le_h
    h_theta := hh_theta
    h_inter_k := hh_inter_k
    t_ss := ht_ss
    no_zero_root := hno_zero_root
    s_semisimple := hss_s
    k_compl := hcompl
  }⟩

end SymmetricPairCartan

end OMA_Cartan

namespace OMA_PBW

section PBW

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {d : ℕ} (b : Basis (Fin d) ℂ L)

def mdeg (α : Fin d →₀ ℕ) : ℕ := α.sum (fun _ n => n)

lemma mdeg_zero : mdeg (0 : Fin d →₀ ℕ) = 0 := by simp [mdeg]

lemma mdeg_single (i : Fin d) : mdeg (Finsupp.single i 1) = 1 := by simp [mdeg]

lemma mdeg_add (α β : Fin d →₀ ℕ) : mdeg (α + β) = mdeg α + mdeg β := by
  simp only [mdeg]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma mdeg_sub_single {α : Fin d →₀ ℕ} {j : Fin d} (hj : j ∈ α.support) :
    mdeg (α - Finsupp.single j 1) + 1 = mdeg α := by
  have h1 : α = (α - Finsupp.single j 1) + Finsupp.single j 1 := by
    ext k
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    by_cases hkj : j = k
    · subst hkj
      have hpos : 0 < α j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      simp; omega
    · simp [hkj]
  conv_rhs => rw [h1, mdeg_add, mdeg_single]

lemma deg_bound_add {p q : MvPolynomial (Fin d) ℂ} {m : ℕ}
    (hp : ∀ γ ∈ p.support, mdeg γ ≤ m) (hq : ∀ γ ∈ q.support, mdeg γ ≤ m) :
    ∀ γ ∈ (p + q).support, mdeg γ ≤ m := by
  intro γ hγ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
  · exact hp γ h
  · exact hq γ h

lemma deg_bound_smul {p : MvPolynomial (Fin d) ℂ} {c : ℂ} {m : ℕ}
    (hp : ∀ γ ∈ p.support, mdeg γ ≤ m) :
    ∀ γ ∈ (c • p).support, mdeg γ ≤ m := by
  intro γ hγ
  exact hp γ (MvPolynomial.support_smul hγ)

lemma deg_bound_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℂ) {m : ℕ}
    (hf : ∀ x ∈ s, ∀ γ ∈ (f x).support, mdeg γ ≤ m) :
    ∀ γ ∈ (∑ x ∈ s, f x).support, mdeg γ ≤ m := by
  classical
  induction s using Finset.induction with
  | empty => intro γ hγ; simp at hγ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact deg_bound_add (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma deg_bound_monomial (γ : Fin d →₀ ℕ) (c : ℂ) {m : ℕ} (hγ : mdeg γ ≤ m) :
    ∀ δ ∈ (MvPolynomial.monomial γ c).support, mdeg δ ≤ m := by
  intro δ hδ
  have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hδ)
  rwa [this]

noncomputable def pbwRemAux : ∀ (m : ℕ) (_i : Fin d) (α : Fin d →₀ ℕ),
    mdeg α ≤ m → {p : MvPolynomial (Fin d) ℂ // ∀ γ ∈ p.support, mdeg γ ≤ mdeg α}
  | 0, _, _, _ => ⟨0, by simp⟩
  | m + 1, i, α, hα =>
    if hm : mdeg α ≤ m then
      pbwRemAux m i α hm
    else if hle : ∀ k : Fin d, k < i → α k = 0 then
      ⟨0, by simp⟩
    else
      let hne : α.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
        exact hle fun k _ => by simp [h]
      let j : Fin d := α.support.min' hne
      let β : Fin d →₀ ℕ := α - Finsupp.single j 1
      have hβ : mdeg β ≤ m := by
        have hsub := mdeg_sub_single (Finset.min'_mem α.support hne)
        change mdeg β + 1 = mdeg α at hsub
        omega
      let actM (r : Fin d) (γ : Fin d →₀ ℕ) (hγ : mdeg γ ≤ m) : MvPolynomial (Fin d) ℂ :=
        MvPolynomial.monomial (γ + Finsupp.single r 1) 1 + (pbwRemAux m r γ hγ).1
      have hactM : ∀ (r : Fin d) (γ : Fin d →₀ ℕ) (hγ : mdeg γ ≤ m)
          (δ : Fin d →₀ ℕ), δ ∈ (actM r γ hγ).support → mdeg δ ≤ mdeg α := by
        intro r γ hγ δ hδ
        refine deg_bound_add (deg_bound_monomial _ _ ?_) (fun ε hε => ?_) δ hδ
        · rw [mdeg_add, mdeg_single]; omega
        · have := (pbwRemAux m r γ hγ).2 ε hε; omega
      let q := pbwRemAux m i β hβ
      let term1 : MvPolynomial (Fin d) ℂ :=
        ∑ γ ∈ q.1.support.attach,
          q.1.coeff γ.1 • actM j γ.1 (le_trans (q.2 γ.1 γ.2) hβ)
      let term2 : MvPolynomial (Fin d) ℂ :=
        ∑ r : Fin d, b.repr ⁅b i, b j⁆ r • actM r β hβ
      ⟨term1 + term2, deg_bound_add
        (deg_bound_sum _ _ fun γ _ => deg_bound_smul (hactM j γ.1 _))
        (deg_bound_sum _ _ fun r _ => deg_bound_smul (hactM r β hβ))⟩

lemma pbwRemAux_eq (m₁ m₂ : ℕ) (i : Fin d) (α : Fin d →₀ ℕ)
    (h₁ : mdeg α ≤ m₁) (h₂ : mdeg α ≤ m₂) :
    (pbwRemAux b m₁ i α h₁).1 = (pbwRemAux b m₂ i α h₂).1 := by
  suffices ∀ k m (h : mdeg α ≤ m), m = mdeg α + k →
      (pbwRemAux b m i α h).1 = (pbwRemAux b (mdeg α) i α le_rfl).1 by
    rw [this (m₁ - mdeg α) m₁ h₁ (by omega), this (m₂ - mdeg α) m₂ h₂ (by omega)]
  intro k
  induction k with
  | zero =>
    intro m h hm
    have hmeq : m = mdeg α := by omega
    subst hmeq
    rfl
  | succ k ih =>
    intro m h hm
    have hms : m = (mdeg α + k) + 1 := by omega
    subst hms
    simp only [pbwRemAux, dif_pos (Nat.le_add_right (mdeg α) k)]
    exact ih (mdeg α + k) (Nat.le_add_right (mdeg α) k) rfl

noncomputable def pbwRem (i : Fin d) (α : Fin d →₀ ℕ) : MvPolynomial (Fin d) ℂ :=
  (pbwRemAux b (mdeg α) i α le_rfl).1

lemma pbwRem_deg_le (i : Fin d) (α : Fin d →₀ ℕ) :
    ∀ γ ∈ (pbwRem b i α).support, mdeg γ ≤ mdeg α :=
  (pbwRemAux b (mdeg α) i α le_rfl).2

noncomputable def pbwAct (i : Fin d) (α : Fin d →₀ ℕ) : MvPolynomial (Fin d) ℂ :=
  MvPolynomial.monomial (α + Finsupp.single i 1) 1 + pbwRem b i α

noncomputable def pbwEnd (i : Fin d) : Module.End ℂ (MvPolynomial (Fin d) ℂ) where
  toFun p := ∑ γ ∈ p.support, p.coeff γ • pbwAct b i γ
  map_add' p q := by
    classical
    have h1 : ∑ γ ∈ p.support, p.coeff γ • pbwAct b i γ =
        ∑ γ ∈ p.support ∪ q.support, p.coeff γ • pbwAct b i γ :=
      Finset.sum_subset Finset.subset_union_left fun γ _ hγ => by
        rw [MvPolynomial.notMem_support_iff.mp hγ, zero_smul]
    have h2 : ∑ γ ∈ q.support, q.coeff γ • pbwAct b i γ =
        ∑ γ ∈ p.support ∪ q.support, q.coeff γ • pbwAct b i γ :=
      Finset.sum_subset Finset.subset_union_right fun γ _ hγ => by
        rw [MvPolynomial.notMem_support_iff.mp hγ, zero_smul]
    have h3 : ∑ γ ∈ (p + q).support, (p + q).coeff γ • pbwAct b i γ =
        ∑ γ ∈ p.support ∪ q.support, (p + q).coeff γ • pbwAct b i γ :=
      Finset.sum_subset MvPolynomial.support_add fun γ _ hγ => by
        rw [MvPolynomial.notMem_support_iff.mp hγ, zero_smul]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [MvPolynomial.coeff_add, add_smul]
  map_smul' c p := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    have h1 : ∑ γ ∈ (c • p).support, (c • p).coeff γ • pbwAct b i γ =
        ∑ γ ∈ p.support, (c • p).coeff γ • pbwAct b i γ :=
      Finset.sum_subset MvPolynomial.support_smul fun γ _ hγ => by
        rw [MvPolynomial.notMem_support_iff.mp hγ, zero_smul]
    rw [h1]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

lemma pbwEnd_monomial (i : Fin d) (α : Fin d →₀ ℕ) (c : ℂ) :
    pbwEnd b i (MvPolynomial.monomial α c) = c • pbwAct b i α := by
  by_cases hc : c = 0
  · subst hc; simp
  · change ∑ γ ∈ (MvPolynomial.monomial α c).support,
        (MvPolynomial.monomial α c).coeff γ • pbwAct b i γ = c • pbwAct b i α
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, MvPolynomial.coeff_monomial,
      if_pos rfl]

lemma pbwEnd_apply (i : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    pbwEnd b i p = ∑ γ ∈ p.support, p.coeff γ • pbwAct b i γ := rfl

lemma pbwRem_of_le (i : Fin d) (α : Fin d →₀ ℕ) (hle : ∀ k : Fin d, k < i → α k = 0) :
    pbwRem b i α = 0 := by
  unfold pbwRem
  rcases Nat.eq_zero_or_pos (mdeg α) with h0 | hpos
  · rw [pbwRemAux_eq b (mdeg α) 0 i α le_rfl (by omega)]
    rfl
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hnot : ¬ mdeg α ≤ m := by omega
    rw [pbwRemAux_eq b (mdeg α) (m + 1) i α le_rfl (by omega)]
    simp only [pbwRemAux, dif_neg hnot, dif_pos hle]

lemma pbwAct_of_le (i : Fin d) (α : Fin d →₀ ℕ) (hle : ∀ k : Fin d, k < i → α k = 0) :
    pbwAct b i α = MvPolynomial.monomial (α + Finsupp.single i 1) 1 := by
  simp [pbwAct, pbwRem_of_le b i α hle]

lemma pbwEnd_monomial_of_le (i : Fin d) (α : Fin d →₀ ℕ)
    (hle : ∀ k : Fin d, k < i → α k = 0) :
    pbwEnd b i (MvPolynomial.monomial α 1) = MvPolynomial.monomial (α + Finsupp.single i 1) 1 := by
  rw [pbwEnd_monomial, one_smul, pbwAct_of_le b i α hle]

lemma pbwRem_of_min (i : Fin d) (α : Fin d →₀ ℕ) (hne : α.support.Nonempty)
    (hji : α.support.min' hne < i) :
    let j := α.support.min' hne
    let β := α - Finsupp.single j 1
    pbwRem b i α = pbwEnd b j (pbwRem b i β) +
      ∑ r : Fin d, b.repr ⁅b i, b j⁆ r • pbwAct b r β := by
  intro j β
  have hpos : 0 < mdeg α := by
    have := mdeg_sub_single (Finset.min'_mem α.support hne)
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hnot_le : ¬ ∀ k : Fin d, k < i → α k = 0 := by
    intro h
    exact Finsupp.mem_support_iff.mp (Finset.min'_mem α.support hne) (h j hji)
  have hnot_m : ¬ mdeg α ≤ m := by omega
  unfold pbwRem
  rw [pbwRemAux_eq b (mdeg α) (m + 1) i α le_rfl (by omega)]
  simp only [pbwRemAux, dif_neg hnot_m, dif_neg hnot_le]
  have hβ_eq : mdeg β ≤ m := by
    have hsub := mdeg_sub_single (Finset.min'_mem α.support hne)
    change mdeg β + 1 = mdeg α at hsub
    omega
  have hq_eq : (pbwRemAux b m i β hβ_eq).1 = pbwRem b i β :=
    pbwRemAux_eq b m (mdeg β) i β hβ_eq le_rfl
  congr 1
  · rw [pbwEnd_apply]
    have hsum_eq : ∀ (q : MvPolynomial (Fin d) ℂ) (hq : ∀ γ ∈ q.support, mdeg γ ≤ m),
        (∑ γ ∈ q.support.attach,
          q.coeff γ.1 • (MvPolynomial.monomial (γ.1 + Finsupp.single j 1) 1 +
            (pbwRemAux b m j γ.1 (hq γ.1 γ.2)).1)) =
        ∑ γ ∈ q.support, q.coeff γ • pbwAct b j γ := by
      intro q hq
      rw [← Finset.sum_attach q.support (fun γ => q.coeff γ • pbwAct b j γ)]
      refine Finset.sum_congr rfl fun γ _ => ?_
      congr 1
      unfold pbwAct pbwRem
      congr 1
      exact pbwRemAux_eq b m (mdeg γ.1) j γ.1 (hq γ.1 γ.2) le_rfl
    rw [hsum_eq _ (fun γ hγ => le_trans ((pbwRemAux b m i β hβ_eq).2 γ hγ) hβ_eq), hq_eq]
    rfl
  · refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    unfold pbwAct pbwRem
    congr 1
    exact pbwRemAux_eq b m (mdeg β) r β hβ_eq le_rfl

noncomputable def pbwLin : L →ₗ[ℂ] Module.End ℂ (MvPolynomial (Fin d) ℂ) :=
  b.constr ℂ (pbwEnd b)

lemma pbwLin_basis (i : Fin d) : pbwLin b (b i) = pbwEnd b i := by
  simp [pbwLin]

lemma pbwLin_apply (x : L) : pbwLin b x = ∑ r : Fin d, b.repr x r • pbwEnd b r := by
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, pbwLin_basis]

lemma pbwLin_comm_of_le (i k : Fin d) (α : Fin d →₀ ℕ)
    (hle : ∀ l : Fin d, l < k → α l = 0) :
    pbwEnd b i (pbwEnd b k (MvPolynomial.monomial α 1)) -
      pbwEnd b k (pbwEnd b i (MvPolynomial.monomial α 1)) =
    pbwLin b ⁅b i, b k⁆ (MvPolynomial.monomial α 1) := by
  have hgt : ∀ (i' k' : Fin d), k' < i' → (∀ l : Fin d, l < k' → α l = 0) →
      pbwEnd b i' (pbwEnd b k' (MvPolynomial.monomial α 1)) -
        pbwEnd b k' (pbwEnd b i' (MvPolynomial.monomial α 1)) =
      pbwLin b ⁅b i', b k'⁆ (MvPolynomial.monomial α 1) := by
    intro i' k' hki hle'
    have h1 : pbwEnd b k' (MvPolynomial.monomial α 1) =
        MvPolynomial.monomial (α + Finsupp.single k' 1) 1 :=
      pbwEnd_monomial_of_le b k' α hle'
    have hne : (α + Finsupp.single k' 1).support.Nonempty :=
      ⟨k', Finsupp.mem_support_iff.mpr (by simp)⟩
    have hmin : (α + Finsupp.single k' 1).support.min' hne = k' := by
      refine le_antisymm (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr (by simp))) ?_
      rw [Finset.le_min'_iff]
      intro l hl
      by_contra hlt
      push Not at hlt
      have h0 : (α + Finsupp.single k' (1 : ℕ)) l = 0 := by
        simp [hle' l hlt, ne_of_gt hlt]
      exact Finsupp.mem_support_iff.mp hl h0
    have hsub : (α + Finsupp.single k' 1) - Finsupp.single k' 1 = α := by
      ext l
      simp
    have h2 : pbwEnd b i' (MvPolynomial.monomial (α + Finsupp.single k' 1) 1) =
        MvPolynomial.monomial (α + Finsupp.single k' 1 + Finsupp.single i' 1) 1 +
          pbwEnd b k' (pbwRem b i' α) +
          ∑ r : Fin d, b.repr ⁅b i', b k'⁆ r • pbwAct b r α := by
      rw [pbwEnd_monomial, one_smul, pbwAct]
      have hrem := pbwRem_of_min b i' (α + Finsupp.single k' 1) hne (by rwa [hmin])
      simp only [hmin, hsub] at hrem
      rw [hrem, ← add_assoc]
    have hle_i' : ∀ l : Fin d, l < k' → (α + Finsupp.single i' (1 : ℕ)) l = 0 := by
      intro l hl
      simp [hle' l hl, ne_of_gt (lt_trans hl hki)]
    have h3 : pbwEnd b k' (pbwEnd b i' (MvPolynomial.monomial α 1)) =
        MvPolynomial.monomial (α + Finsupp.single i' 1 + Finsupp.single k' 1) 1 +
          pbwEnd b k' (pbwRem b i' α) := by
      rw [pbwEnd_monomial, one_smul, pbwAct, map_add, pbwEnd_monomial_of_le b k' _ hle_i']
    rw [h1, h2, h3]
    have hcomm_add : α + Finsupp.single k' 1 + Finsupp.single i' 1 =
        α + Finsupp.single i' 1 + Finsupp.single k' 1 := by abel
    rw [hcomm_add]
    have hlin : pbwLin b ⁅b i', b k'⁆ (MvPolynomial.monomial α 1) =
        ∑ r : Fin d, b.repr ⁅b i', b k'⁆ r • pbwAct b r α := by
      rw [pbwLin_apply, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [LinearMap.smul_apply, pbwEnd_monomial, one_smul]
    rw [hlin]
    abel
  rcases lt_trichotomy k i with hki | rfl | hik
  · exact hgt i k hki hle
  · simp
  · have hle_i : ∀ l : Fin d, l < i → α l = 0 := fun l hl => hle l (lt_trans hl hik)
    have hswap := hgt k i hik hle_i
    have hsk : ⁅b k, b i⁆ = -⁅b i, b k⁆ := by rw [← lie_skew]
    rw [hsk, map_neg, LinearMap.neg_apply] at hswap
    rw [← neg_inj, neg_sub]
    exact hswap

omit [LieAlgebra ℂ L] in
lemma finset_sum_lie {ι : Type*} (s : Finset ι) (f : ι → L) (y : L) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_lie, ih, Finset.sum_insert ha]

omit [LieAlgebra ℂ L] in
lemma finset_lie_sum {ι : Type*} (x : L) (s : Finset ι) (f : ι → L) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, lie_add, ih, Finset.sum_insert ha]

lemma pbwLin_comm_x_of_le (x : L) (k : Fin d) (α : Fin d →₀ ℕ)
    (hle : ∀ l : Fin d, l < k → α l = 0) :
    pbwLin b x (pbwEnd b k (MvPolynomial.monomial α 1)) -
      pbwEnd b k (pbwLin b x (MvPolynomial.monomial α 1)) =
    pbwLin b ⁅x, b k⁆ (MvPolynomial.monomial α 1) := by
  conv_lhs => rw [← b.sum_repr x]
  conv_rhs => rw [← b.sum_repr x]
  rw [finset_sum_lie]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_lie,
    pbwLin_basis, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pbwLin_comm_of_le b i k α hle]

lemma pbwLin_comm_all : ∀ (m : ℕ) (p : MvPolynomial (Fin d) ℂ),
    (∀ γ ∈ p.support, mdeg γ ≤ m) →
    ∀ (x y : L), pbwLin b x (pbwLin b y p) - pbwLin b y (pbwLin b x p) = pbwLin b ⁅x, y⁆ p := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    -- First prove on monomials of degree ≤ m for basis elements b i, b k
    have hmon : ∀ (α : Fin d →₀ ℕ), mdeg α ≤ m → ∀ (i k : Fin d),
        pbwEnd b i (pbwEnd b k (MvPolynomial.monomial α 1)) -
          pbwEnd b k (pbwEnd b i (MvPolynomial.monomial α 1)) =
        pbwLin b ⁅b i, b k⁆ (MvPolynomial.monomial α 1) := by
      intro α hα i k
      by_cases hlek : ∀ l : Fin d, l < k → α l = 0
      · exact pbwLin_comm_of_le b i k α hlek
      by_cases hlei : ∀ l : Fin d, l < i → α l = 0
      · have hswap := pbwLin_comm_of_le b k i α hlei
        have hsk : ⁅b k, b i⁆ = -⁅b i, b k⁆ := by rw [← lie_skew]
        rw [hsk, map_neg, LinearMap.neg_apply] at hswap
        rw [← neg_inj, neg_sub]
        exact hswap
      have hne : α.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
        exact hlek fun l _ => by simp [h]
      let j : Fin d := α.support.min' hne
      have hjk : j < k := by
        by_contra hge
        push Not at hge
        apply hlek
        intro l hl
        by_contra hl0
        have := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hl0)
        exact not_lt_of_ge (le_trans hge this) hl
      have hji : j < i := by
        by_contra hge
        push Not at hge
        apply hlei
        intro l hl
        by_contra hl0
        have := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hl0)
        exact not_lt_of_ge (le_trans hge this) hl
      let β : Fin d →₀ ℕ := α - Finsupp.single j 1
      have hβ_deg : mdeg β < m := by
        have hsub := mdeg_sub_single (Finset.min'_mem α.support hne)
        change mdeg β + 1 = mdeg α at hsub
        omega
      have hβ_le : ∀ l : Fin d, l < j → β l = 0 := by
        intro l hl
        have hαl : α l = 0 := by
          by_contra hl0
          have := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hl0)
          exact not_lt_of_ge this hl
        simp [β, hαl]
      have hα_eq : α = β + Finsupp.single j 1 := by
        ext l
        simp only [β, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        by_cases hlj : j = l
        · subst hlj
          have hpos : 0 < α j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne))
          simp; omega
        · simp [hlj]
      let p := MvPolynomial.monomial β (1 : ℂ)
      have hp_deg : ∀ γ ∈ p.support, mdeg γ ≤ mdeg β := deg_bound_monomial β 1 le_rfl
      have hmon_eq : MvPolynomial.monomial α (1 : ℂ) = pbwEnd b j p := by
        rw [pbwEnd_monomial_of_le b j β hβ_le, ← hα_eq]
      -- Step helper: for any a, c with j < c, expand a (c (j p))
      have hexpand : ∀ (a c : Fin d), j < c →
          pbwEnd b a (pbwEnd b c (pbwEnd b j p)) =
          pbwEnd b j (pbwEnd b a (pbwEnd b c p)) +
            pbwLin b ⁅b a, b j⁆ (pbwEnd b c p) +
            pbwEnd b a (pbwLin b ⁅b c, b j⁆ p) := by
        intro a c hjc
        have hcj : pbwEnd b c (pbwEnd b j p) =
            pbwEnd b j (pbwEnd b c p) + pbwLin b ⁅b c, b j⁆ p := by
          have hsub := pbwLin_comm_of_le b c j β hβ_le
          exact eq_add_of_sub_eq' hsub
        have haj_c : pbwEnd b a (pbwEnd b j (pbwEnd b c p)) =
            pbwEnd b j (pbwEnd b a (pbwEnd b c p)) + pbwLin b ⁅b a, b j⁆ (pbwEnd b c p) := by
          rw [pbwEnd_monomial, one_smul, pbwAct, map_add, map_add, map_add, map_add, map_add]
          have hle_bc : ∀ l : Fin d, l < j → (β + Finsupp.single c (1 : ℕ)) l = 0 := by
            intro l hl
            simp [hβ_le l hl, ne_of_gt (lt_trans hl hjc)]
          have hterm1 : pbwEnd b a (pbwEnd b j (MvPolynomial.monomial (β + Finsupp.single c 1) 1)) =
              pbwEnd b j (pbwEnd b a (MvPolynomial.monomial (β + Finsupp.single c 1) 1)) +
                pbwLin b ⁅b a, b j⁆ (MvPolynomial.monomial (β + Finsupp.single c 1) 1) := by
            have hsub := pbwLin_comm_of_le b a j (β + Finsupp.single c 1) hle_bc
            exact eq_add_of_sub_eq' hsub
          have hterm2 : pbwEnd b a (pbwEnd b j (pbwRem b c β)) =
              pbwEnd b j (pbwEnd b a (pbwRem b c β)) + pbwLin b ⁅b a, b j⁆ (pbwRem b c β) := by
            have hsub := ih (mdeg β) hβ_deg (pbwRem b c β) (pbwRem_deg_le b c β) (b a) (b j)
            simp only [pbwLin_basis] at hsub
            exact eq_add_of_sub_eq' hsub
          rw [hterm1, hterm2]
          abel
        rw [hcj, map_add, haj_c]
      have h1 := hexpand i k hjk
      have h2 := hexpand k i hji
      have hih_ik : pbwEnd b i (pbwEnd b k p) - pbwEnd b k (pbwEnd b i p) =
          pbwLin b ⁅b i, b k⁆ p := by
        simpa [pbwLin_basis] using ih (mdeg β) hβ_deg p hp_deg (b i) (b k)
      have hih_1 : pbwLin b ⁅b i, b j⁆ (pbwEnd b k p) - pbwEnd b k (pbwLin b ⁅b i, b j⁆ p) =
          pbwLin b ⁅⁅b i, b j⁆, b k⁆ p := by
        simpa [pbwLin_basis] using ih (mdeg β) hβ_deg p hp_deg ⁅b i, b j⁆ (b k)
      have hih_2 : pbwEnd b i (pbwLin b ⁅b k, b j⁆ p) - pbwLin b ⁅b k, b j⁆ (pbwEnd b i p) =
          pbwLin b ⁅b i, ⁅b k, b j⁆⁆ p := by
        simpa [pbwLin_basis] using ih (mdeg β) hβ_deg p hp_deg (b i) ⁅b k, b j⁆
      have hjac : ⁅⁅b i, b j⁆, b k⁆ + ⁅b i, ⁅b k, b j⁆⁆ = ⁅⁅b i, b k⁆, b j⁆ := by
        have h := lie_jacobi (b i) (b k) (b j)
        have hskew1 : ⁅b j, ⁅b i, b k⁆⁆ = -⁅⁅b i, b k⁆, b j⁆ := by rw [← lie_skew]
        have hskew2 : ⁅b k, ⁅b j, b i⁆⁆ = ⁅⁅b i, b j⁆, b k⁆ := by
          have hji_s : ⁅b j, b i⁆ = -⁅b i, b j⁆ := by rw [← lie_skew]
          rw [hji_s, lie_neg, ← lie_skew, neg_neg]
        rw [hskew1, hskew2] at h
        rw [← sub_eq_zero]
        calc ⁅⁅b i, b j⁆, b k⁆ + ⁅b i, ⁅b k, b j⁆⁆ - ⁅⁅b i, b k⁆, b j⁆
            = ⁅b i, ⁅b k, b j⁆⁆ + ⁅⁅b i, b j⁆, b k⁆ + -⁅⁅b i, b k⁆, b j⁆ := by abel
          _ = 0 := h
      have hlast := pbwLin_comm_x_of_le b ⁅b i, b k⁆ j β hβ_le
      rw [hmon_eq, h1, h2]
      calc (pbwEnd b j (pbwEnd b i (pbwEnd b k p)) + pbwLin b ⁅b i, b j⁆ (pbwEnd b k p) +
              pbwEnd b i (pbwLin b ⁅b k, b j⁆ p)) -
            (pbwEnd b j (pbwEnd b k (pbwEnd b i p)) + pbwLin b ⁅b k, b j⁆ (pbwEnd b i p) +
              pbwEnd b k (pbwLin b ⁅b i, b j⁆ p))
          = pbwEnd b j (pbwEnd b i (pbwEnd b k p) - pbwEnd b k (pbwEnd b i p)) +
            (pbwLin b ⁅b i, b j⁆ (pbwEnd b k p) - pbwEnd b k (pbwLin b ⁅b i, b j⁆ p)) +
            (pbwEnd b i (pbwLin b ⁅b k, b j⁆ p) - pbwLin b ⁅b k, b j⁆ (pbwEnd b i p)) := by
              rw [map_sub]; abel
        _ = pbwEnd b j (pbwLin b ⁅b i, b k⁆ p) +
            (pbwLin b ⁅⁅b i, b j⁆, b k⁆ p + pbwLin b ⁅b i, ⁅b k, b j⁆⁆ p) := by
              rw [hih_ik, hih_1, hih_2, add_assoc]
        _ = pbwEnd b j (pbwLin b ⁅b i, b k⁆ p) + pbwLin b ⁅⁅b i, b k⁆, b j⁆ p := by
              rw [← LinearMap.add_apply, ← map_add, hjac]
        _ = pbwLin b ⁅b i, b k⁆ (pbwEnd b j p) := by
              rw [← hlast]; abel
    intro p hp x y
    have hlin_mon : ∀ (α : Fin d →₀ ℕ), mdeg α ≤ m →
        pbwLin b x (pbwLin b y (MvPolynomial.monomial α 1)) -
          pbwLin b y (pbwLin b x (MvPolynomial.monomial α 1)) =
        pbwLin b ⁅x, y⁆ (MvPolynomial.monomial α 1) := by
      intro α hα
      conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
      conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
      rw [finset_sum_lie]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, pbwLin_basis]
      have hterm_l : (∑ k : Fin d, b.repr y k • ∑ i : Fin d, b.repr x i •
            pbwEnd b i (pbwEnd b k (MvPolynomial.monomial α 1))) =
          ∑ i : Fin d, ∑ k : Fin d,
            b.repr x i • b.repr y k • pbwEnd b i (pbwEnd b k (MvPolynomial.monomial α 1)) := by
        have hstep : (∑ k : Fin d, b.repr y k • ∑ i : Fin d, b.repr x i •
              pbwEnd b i (pbwEnd b k (MvPolynomial.monomial α 1))) =
            ∑ k : Fin d, ∑ i : Fin d,
              b.repr x i • b.repr y k • pbwEnd b i (pbwEnd b k (MvPolynomial.monomial α 1)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_comm]
        rw [hstep, Finset.sum_comm]
      have hterm_r : (∑ i : Fin d, b.repr x i • ∑ k : Fin d, b.repr y k •
            pbwEnd b k (pbwEnd b i (MvPolynomial.monomial α 1))) =
          ∑ i : Fin d, ∑ k : Fin d,
            b.repr x i • b.repr y k • pbwEnd b k (pbwEnd b i (MvPolynomial.monomial α 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
      have hterm_rhs : (∑ i : Fin d, pbwLin b ⁅b.repr x i • b i, ∑ k : Fin d, b.repr y k • b k⁆
            (MvPolynomial.monomial α 1)) =
          ∑ i : Fin d, ∑ k : Fin d,
            b.repr x i • b.repr y k • pbwLin b ⁅b i, b k⁆ (MvPolynomial.monomial α 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [finset_lie_sum, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_lie, lie_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
      rw [hterm_l, hterm_r, hterm_rhs, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← smul_sub, ← smul_sub, hmon α hα i k]
    have hp_eq : p = ∑ α ∈ p.support, p.coeff α • MvPolynomial.monomial α (1 : ℂ) := by
      conv_lhs => rw [MvPolynomial.as_sum p]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => rw [hp_eq]
    conv_rhs => rw [hp_eq]
    simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [hlin_mon α (hp α hα)]

noncomputable def pbwLift :
    UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] Module.End ℂ (MvPolynomial (Fin d) ℂ) :=
  letI : LieRing (Module.End ℂ (MvPolynomial (Fin d) ℂ)) := LieRing.ofAssociativeRing
  let f : L →ₗ⁅ℂ⁆ Module.End ℂ (MvPolynomial (Fin d) ℂ) :=
    { toLinearMap := pbwLin b
      map_lie' := fun {x y} => LinearMap.ext fun p => by
        obtain ⟨m, hm⟩ : ∃ m, ∀ γ ∈ p.support, mdeg γ ≤ m :=
          ⟨p.support.sup mdeg, fun γ hγ => Finset.le_sup (f := mdeg) hγ⟩
        exact (pbwLin_comm_all b m p hm x y).symm }
  UniversalEnvelopingAlgebra.lift ℂ f

noncomputable def pbwMonomial (α : Fin d →₀ ℕ) : UniversalEnvelopingAlgebra ℂ L :=
  (List.finRange d).foldr (fun i acc => (UniversalEnvelopingAlgebra.ι ℂ (b i)) ^ (α i) * acc) 1

lemma pbwLift_pbwMonomial (α : Fin d →₀ ℕ) :
    pbwLift b (pbwMonomial b α) 1 = MvPolynomial.monomial α 1 := by
  let U := pbwLift b
  have hpow : ∀ (i : Fin d) (n : ℕ) (γ : Fin d →₀ ℕ),
      (∀ k : Fin d, k < i → γ k = 0) →
      (pbwEnd b i ^ n) (MvPolynomial.monomial γ 1) =
        MvPolynomial.monomial (γ + n • Finsupp.single i 1) 1 := by
    intro i n
    induction n with
    | zero => intro γ _; simp
    | succ n ih =>
      intro γ hle
      rw [pow_succ', Module.End.mul_apply, ih γ hle]
      have hle' : ∀ k : Fin d, k < i → (γ + n • Finsupp.single i (1 : ℕ)) k = 0 := by
        intro k hk
        simp [hle k hk, ne_of_gt hk]
      rw [pbwEnd_monomial_of_le b i _ hle']
      congr 1
      rw [succ_nsmul, add_assoc]
  have hfold : ∀ (l : List (Fin d)), l.Pairwise (· < ·) →
      U (l.foldr (fun i acc => (UniversalEnvelopingAlgebra.ι ℂ (b i)) ^ (α i) * acc) 1) 1 =
        MvPolynomial.monomial (l.foldr (fun i acc => α i • Finsupp.single i (1 : ℕ) + acc) 0) 1 := by
    intro l hl
    induction l with
    | nil =>
      simp only [List.foldr_nil, map_one, Module.End.one_apply]
      rfl
    | cons i tl ih =>
      rw [List.pairwise_cons] at hl
      simp only [List.foldr_cons, map_mul, map_pow, Module.End.mul_apply]
      rw [ih hl.2]
      have hUι : U (UniversalEnvelopingAlgebra.ι ℂ (b i)) = pbwEnd b i := by
        unfold U pbwLift
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        exact pbwLin_basis b i
      rw [hUι]
      have hle_tl : ∀ k : Fin d, k < i →
          (tl.foldr (fun j acc => α j • Finsupp.single j (1 : ℕ) + acc) (0 : Fin d →₀ ℕ)) k = 0 := by
        intro k hk
        have haux : ∀ (l' : List (Fin d)), (∀ j ∈ l', i < j) →
            (l'.foldr (fun j acc => α j • Finsupp.single j (1 : ℕ) + acc) (0 : Fin d →₀ ℕ)) k = 0 := by
          intro l' hl'
          induction l' with
          | nil => simp
          | cons j rest ihr =>
            simp only [List.foldr_cons, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
              Pi.smul_apply, Finsupp.single_apply, smul_eq_mul]
            have hkj : j ≠ k := ne_of_gt (lt_trans hk (hl' j List.mem_cons_self))
            rw [if_neg hkj, mul_zero, zero_add]
            exact ihr fun j' hj' => hl' j' (List.mem_cons_of_mem j hj')
        exact haux tl hl.1
      rw [hpow i (α i) _ hle_tl]
      congr 1
      rw [add_comm]
  have hpw : (List.finRange d).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b' ha hb' hab
    simp [hab]
  change U ((List.finRange d).foldr (fun i acc => (UniversalEnvelopingAlgebra.ι ℂ (b i)) ^ (α i) * acc) 1) 1 = _
  rw [hfold (List.finRange d) hpw]
  refine congr_arg (fun γ => MvPolynomial.monomial γ (1 : ℂ)) ?_
  ext k
  have hfold_eval : ∀ (l : List (Fin d)), l.Nodup →
      (l.foldr (fun i acc => α i • Finsupp.single i (1 : ℕ) + acc) (0 : Fin d →₀ ℕ)) k =
        if k ∈ l then α k else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons i tl ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldr_cons, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, ih hl.2, List.mem_cons]
      by_cases hik : i = k
      · subst hik
        simp [hl.1]
      · simp [hik, Ne.symm hik]
  rw [hfold_eval (List.finRange d) (List.nodup_finRange d), if_pos (List.mem_finRange k)]

theorem pbwMonomial_linearIndependent :
    LinearIndependent ℂ (pbwMonomial b) := by
  let U := pbwLift b
  let ev : UniversalEnvelopingAlgebra ℂ L →ₗ[ℂ] MvPolynomial (Fin d) ℂ :=
    (LinearMap.applyₗ (1 : MvPolynomial (Fin d) ℂ)).comp U.toLinearMap
  have hcomp : ev ∘ pbwMonomial b = fun α => MvPolynomial.monomial α (1 : ℂ) := by
    funext α
    exact pbwLift_pbwMonomial b α
  have hli_mon : LinearIndependent ℂ (fun α : Fin d →₀ ℕ => MvPolynomial.monomial α (1 : ℂ)) := by
    rw [linearIndependent_iff']
    intro s g hg α hα
    have hcoeff := congr_arg (MvPolynomial.coeff α) hg
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcoeff
    have hsum : (∑ x ∈ s, MvPolynomial.coeff α (g x • (MvPolynomial.monomial x) (1 : ℂ))) = g α := by
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_neg hβα, smul_zero]
      · intro hnot; exact (hnot hα).elim
    rwa [hsum] at hcoeff
  exact LinearIndependent.of_comp ev (by rw [hcomp]; exact hli_mon)

lemma pbwMonomial_zero : pbwMonomial b 0 = 1 := by
  unfold pbwMonomial
  have haux : ∀ (l : List (Fin d)),
      l.foldr (fun i acc => (UniversalEnvelopingAlgebra.ι ℂ (b i)) ^ ((0 : Fin d →₀ ℕ) i) * acc) 1 = 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons i tl ih => simp
  exact haux (List.finRange d)

lemma pbwMonomial_mul_of_min (i : Fin d) (α : Fin d →₀ ℕ) (hmin : ∀ k < i, α k = 0) :
    UniversalEnvelopingAlgebra.ι ℂ (b i) * pbwMonomial b α =
      pbwMonomial b (α + Finsupp.single i 1) := by
  unfold pbwMonomial
  have haux : ∀ (l : List (Fin d)), l.Pairwise (· < ·) →
      (i ∈ l →
        UniversalEnvelopingAlgebra.ι ℂ (b i) *
          l.foldr (fun j acc => (UniversalEnvelopingAlgebra.ι ℂ (b j)) ^ (α j) * acc) 1 =
        l.foldr (fun j acc => (UniversalEnvelopingAlgebra.ι ℂ (b j)) ^ (((α + Finsupp.single i (1 : ℕ)) : Fin d →₀ ℕ) j) * acc) 1) ∧
      (i ∉ l →
        l.foldr (fun j acc => (UniversalEnvelopingAlgebra.ι ℂ (b j)) ^ (α j) * acc) 1 =
        l.foldr (fun j acc => (UniversalEnvelopingAlgebra.ι ℂ (b j)) ^ (((α + Finsupp.single i (1 : ℕ)) : Fin d →₀ ℕ) j) * acc) 1) := by
    intro l hl
    induction l with
    | nil => simp
    | cons j tl ih =>
      rw [List.pairwise_cons] at hl
      obtain ⟨ih_in, ih_notin⟩ := ih hl.2
      constructor
      · intro hmem
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hmem with rfl | htl
        · have hinot : i ∉ tl := fun h => (lt_irrefl i) (hl.1 i h)
          rw [← ih_notin hinot, Finsupp.add_apply, Finsupp.single_eq_same, pow_succ', mul_assoc]
        · have hji : j < i := hl.1 i htl
          have hαj : α j = 0 := hmin j hji
          have hne : j ≠ i := ne_of_lt hji
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, hαj, add_zero, pow_zero, one_mul, one_mul]
          exact ih_in htl
      · intro hnotin
        simp only [List.foldr_cons]
        have hji : j ≠ i := fun h => hnotin (h ▸ List.mem_cons_self)
        have htl : i ∉ tl := fun h => hnotin (List.mem_cons_of_mem j h)
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero, ih_notin htl]
  have hpw : (List.finRange d).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b' ha hb' hab
    simp [hab]
  exact (haux (List.finRange d) hpw).1 (List.mem_finRange i)

lemma pbwMonomial_span_eq_top :
    Submodule.span ℂ (Set.range (pbwMonomial b)) = ⊤ := by
  let deg : (Fin d →₀ ℕ) → ℕ := fun α => α.sum (fun _ n => n)
  let Sdeg : ℕ → Submodule ℂ (UniversalEnvelopingAlgebra ℂ L) :=
    fun k => Submodule.span ℂ {u | ∃ α : Fin d →₀ ℕ, deg α ≤ k ∧ pbwMonomial b α = u}
  have hSdeg_mono : ∀ {a c}, a ≤ c → Sdeg a ≤ Sdeg c := by
    intro a c hac
    refine Submodule.span_mono ?_
    rintro u ⟨α, hα, rfl⟩
    exact ⟨α, le_trans hα hac, rfl⟩
  have hSdeg_le : ∀ k, Sdeg k ≤ Submodule.span ℂ (Set.range (pbwMonomial b)) := by
    intro k
    refine Submodule.span_le.mpr ?_
    rintro u ⟨α, _, rfl⟩
    exact Submodule.subset_span ⟨α, rfl⟩
  have hι_mul_Sdeg : ∀ (N : ℕ) (i : Fin d) (α : Fin d →₀ ℕ),
      deg α ≤ N →
      UniversalEnvelopingAlgebra.ι ℂ (b i) * pbwMonomial b α ∈ Sdeg (N + 1) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ihN =>
      -- Inner induction on i.val
      have hinner : ∀ (m : ℕ) (hm : m < d) (α : Fin d →₀ ℕ),
          deg α ≤ N →
          UniversalEnvelopingAlgebra.ι ℂ (b ⟨m, hm⟩) * pbwMonomial b α ∈ Sdeg (N + 1) := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ihm =>
          intro hm α hαN
          let i : Fin d := ⟨m, hm⟩
          by_cases hmin : ∀ k : Fin d, k < i → α k = 0
          · rw [pbwMonomial_mul_of_min b i α hmin]
            refine Submodule.subset_span ⟨α + Finsupp.single i 1, ?_, rfl⟩
            have hdeg : deg (α + Finsupp.single i 1) = deg α + 1 := by
              change (α + Finsupp.single i 1).sum (fun _ n => n) = α.sum (fun _ n => n) + 1
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                Finsupp.sum_single_index rfl]
            omega
          · push Not at hmin
            have hex : ∃ n : ℕ, ∃ hn : n < m, α ⟨n, lt_trans hn hm⟩ ≠ 0 := by
              obtain ⟨k, hki, hk0⟩ := hmin
              exact ⟨k.val, hki, hk0⟩
            classical
            let jnat := Nat.find hex
            have hj_spec := Nat.find_spec hex
            obtain ⟨hjm, hαj_ne⟩ := hj_spec
            let j : Fin d := ⟨jnat, lt_trans hjm hm⟩
            have hmin_j : ∀ k : Fin d, k < j → α k = 0 := by
              intro k hkj
              by_contra hk0
              exact Nat.find_min hex hkj ⟨lt_trans hkj hjm, hk0⟩
            -- Write α = α' + single j 1
            let α' : Fin d →₀ ℕ := α - Finsupp.single j 1
            have hα_eq : α' + Finsupp.single j 1 = α := by
              ext k
              simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases hkj : j = k
              · subst hkj
                simp only [↓reduceIte]
                have hpos : 1 ≤ α j := Nat.pos_of_ne_zero hαj_ne
                omega
              · simp [hkj]
            have hmin_j' : ∀ k : Fin d, k < j → α' k = 0 := by
              intro k hkj
              have := hmin_j k hkj
              simp [α', this]
            have hmon_eq : pbwMonomial b α = UniversalEnvelopingAlgebra.ι ℂ (b j) * pbwMonomial b α' := by
              rw [pbwMonomial_mul_of_min b j α' hmin_j', hα_eq]
            have hdeg_eq : deg α = deg α' + 1 := by
              rw [← hα_eq]
              change (α' + Finsupp.single j 1).sum (fun _ n => n) = α'.sum (fun _ n => n) + 1
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                Finsupp.sum_single_index rfl]
            have hN_pos : 0 < N := by omega
            let M := N - 1
            have hMN : M < N := by omega
            have hMN1 : M + 1 = N := by omega
            have hα'M : deg α' ≤ M := by omega
            -- Commute ι (b i) past ι (b j)
            have hcomm : UniversalEnvelopingAlgebra.ι ℂ (b i) * UniversalEnvelopingAlgebra.ι ℂ (b j) =
                UniversalEnvelopingAlgebra.ι ℂ (b j) * UniversalEnvelopingAlgebra.ι ℂ (b i) +
                  UniversalEnvelopingAlgebra.ι ℂ ⁅b i, b j⁆ := by
              have hrel : UniversalEnvelopingAlgebra.mkAlgHom ℂ L
                  (TensorAlgebra.ι ℂ ⁅b i, b j⁆ + TensorAlgebra.ι ℂ (b j) * TensorAlgebra.ι ℂ (b i)) =
                  UniversalEnvelopingAlgebra.mkAlgHom ℂ L
                    (TensorAlgebra.ι ℂ (b i) * TensorAlgebra.ι ℂ (b j)) :=
                Quotient.sound (RingCon.le_ringConGen _ _
                  (UniversalEnvelopingAlgebra.Rel.lie_compat (b i) (b j)))
              rw [map_add, map_mul, map_mul] at hrel
              change UniversalEnvelopingAlgebra.ι ℂ ⁅b i, b j⁆ +
                UniversalEnvelopingAlgebra.ι ℂ (b j) * UniversalEnvelopingAlgebra.ι ℂ (b i) =
                UniversalEnvelopingAlgebra.ι ℂ (b i) * UniversalEnvelopingAlgebra.ι ℂ (b j) at hrel
              rw [← hrel, add_comm]
            rw [hmon_eq, ← mul_assoc, hcomm, add_mul, mul_assoc]
            refine add_mem ?_ ?_
            · -- First term: ι (b j) * (ι (b i) * pbwMonomial b α')
              have hterm1 : UniversalEnvelopingAlgebra.ι ℂ (b i) * pbwMonomial b α' ∈ Sdeg N := by
                rw [← hMN1]
                exact ihN M hMN i α' hα'M
              generalize hw_eq : UniversalEnvelopingAlgebra.ι ℂ (b i) * pbwMonomial b α' = w at hterm1 ⊢
              clear hw_eq
              induction hterm1 using Submodule.span_induction with
              | zero => rw [mul_zero]; exact zero_mem _
              | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
              | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
              | mem u hu =>
                rcases hu with ⟨β, hβN, rfl⟩
                exact ihm jnat hjm (lt_trans hjm hm) β hβN
            · -- Second term: ι ⁅b i, b j⁆ * pbwMonomial b α'
              have hbr : ⁅b i, b j⁆ = ∑ k : Fin d, (b.repr ⁅b i, b j⁆ k) • b k :=
                (b.sum_repr ⁅b i, b j⁆).symm
              rw [hbr, map_sum, Finset.sum_mul]
              refine Submodule.sum_mem _ fun k _ => ?_
              rw [map_smul, smul_mul_assoc]
              refine Submodule.smul_mem _ _ ?_
              exact hSdeg_mono (by omega : M + 1 ≤ N + 1) (ihN M hMN k α' hα'M)
      exact fun i α hα => hinner i.val i.isLt α hα
  let S : Submodule ℂ (UniversalEnvelopingAlgebra ℂ L) :=
    Submodule.span ℂ (Set.range (pbwMonomial b))
  have h1S : (1 : UniversalEnvelopingAlgebra ℂ L) ∈ S := by
    rw [← pbwMonomial_zero b]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hι_S : ∀ (x : L) (u : UniversalEnvelopingAlgebra ℂ L), u ∈ S →
      UniversalEnvelopingAlgebra.ι ℂ x * u ∈ S := by
    intro x u hu
    induction hu using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem S
    | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem S c ha
    | mem w hw =>
      rcases hw with ⟨α, rfl⟩
      have hx : x = ∑ i : Fin d, (b.repr x i) • b i := (b.sum_repr x).symm
      rw [hx, map_sum, Finset.sum_mul]
      refine Submodule.sum_mem S fun i _ => ?_
      rw [map_smul, smul_mul_assoc]
      refine Submodule.smul_mem S _ ?_
      exact hSdeg_le (deg α + 1) (hι_mul_Sdeg (deg α) i α le_rfl)
  have hmul_S : ∀ (t : TensorAlgebra ℂ L) (u : UniversalEnvelopingAlgebra ℂ L), u ∈ S →
      UniversalEnvelopingAlgebra.mkAlgHom ℂ L t * u ∈ S := by
    intro t
    induction t using TensorAlgebra.induction with
    | algebraMap c =>
      intro u hu
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem S c hu
    | ι x =>
      intro u hu
      exact hι_S x u hu
    | mul a c iha ihc =>
      intro u hu
      rw [map_mul, mul_assoc]
      exact iha _ (ihc u hu)
    | add a c iha ihc =>
      intro u hu
      rw [map_add, add_mul]
      exact add_mem (iha u hu) (ihc u hu)
  rw [eq_top_iff]
  intro y _
  obtain ⟨t, rfl⟩ : ∃ t : TensorAlgebra ℂ L, UniversalEnvelopingAlgebra.mkAlgHom ℂ L t = y :=
    Quotient.mk_surjective y
  simpa using hmul_S t 1 h1S



end PBW

end OMA_PBW

namespace OMA_HWM

section GeneralHelpers

lemma mem_weightSpace_component_of_mem_submodule {H M : Type*} [LieRing H] [LieAlgebra ℂ H]
    [AddCommGroup M] [Module ℂ M] [LieRingModule H M] [LieModule ℂ H M]
    (N : LieSubmodule ℂ H M) {s : Finset (H → ℂ)} {f : (H → ℂ) → M}
    (hf : ∀ χ ∈ s, f χ ∈ LieModule.weightSpace M χ)
    (hsum : ∑ χ ∈ s, f χ ∈ N) :
    ∀ χ ∈ s, f χ ∈ N := by
  classical
  have key : ∀ (t : Finset (H → ℂ)) (χ₀ : H → ℂ) (w₀ : M) (g : (H → ℂ) → M),
      χ₀ ∉ t →
      w₀ ∈ LieModule.weightSpace M χ₀ →
      (∀ χ ∈ t, g χ ∈ LieModule.weightSpace M χ) →
      w₀ + ∑ χ ∈ t, g χ ∈ N →
      w₀ ∈ N := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro χ₀ w₀ g _ _ _ hmem
      simpa using hmem
    | @insert χ₁ t' hχ₁t' iht =>
      intro χ₀ w₀ g hnot hw₀ hg hmem
      have hne : χ₀ ≠ χ₁ := fun h => hnot (h ▸ Finset.mem_insert_self χ₁ t')
      have hex : ∃ x : H, χ₀ x ≠ χ₁ x := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨x, hx⟩ := hex
      have hdiff : χ₀ x - χ₁ x ≠ 0 := sub_ne_zero.mpr hx
      have hmem1 : ⁅x, w₀ + ∑ χ ∈ insert χ₁ t', g χ⁆ -
          χ₁ x • (w₀ + ∑ χ ∈ insert χ₁ t', g χ) ∈ N :=
        sub_mem (N.lie_mem hmem) (Submodule.smul_mem N.toSubmodule (χ₁ x) hmem)
      rw [Finset.sum_insert hχ₁t'] at hmem1
      have hw₀x : ⁅x, w₀⁆ = χ₀ x • w₀ := (LieModule.mem_weightSpace χ₀ w₀).mp hw₀ x
      have hg1x : ⁅x, g χ₁⁆ = χ₁ x • g χ₁ :=
        (LieModule.mem_weightSpace χ₁ (g χ₁)).mp (hg χ₁ (Finset.mem_insert_self χ₁ t')) x
      have hgx : ∀ χ ∈ t', ⁅x, g χ⁆ = χ x • g χ := fun χ hχ =>
        (LieModule.mem_weightSpace χ (g χ)).mp (hg χ (Finset.mem_insert_of_mem hχ)) x
      have hcalc : ⁅x, w₀ + (g χ₁ + ∑ χ ∈ t', g χ)⁆ - χ₁ x • (w₀ + (g χ₁ + ∑ χ ∈ t', g χ)) =
          (χ₀ x - χ₁ x) • w₀ + ∑ χ ∈ t', (χ x - χ₁ x) • g χ := by
        rw [lie_add, lie_add, hw₀x, hg1x, lie_sum, smul_add, smul_add, Finset.smul_sum]
        have hsum_eq : ∑ χ ∈ t', ⁅x, g χ⁆ = ∑ χ ∈ t', χ x • g χ :=
          Finset.sum_congr rfl fun χ hχ => hgx χ hχ
        rw [hsum_eq]
        have hsub_sum : ∑ χ ∈ t', (χ x - χ₁ x) • g χ =
            (∑ χ ∈ t', χ x • g χ) - ∑ χ ∈ t', χ₁ x • g χ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun χ _ => sub_smul _ _ _
        rw [hsub_sum, sub_smul]
        abel
      rw [hcalc] at hmem1
      have hw₀_scaled : (χ₀ x - χ₁ x) • w₀ ∈ N :=
        iht χ₀ ((χ₀ x - χ₁ x) • w₀) (fun χ => (χ x - χ₁ x) • g χ)
          (fun h => hnot (Finset.mem_insert_of_mem h))
          (Submodule.smul_mem _ _ hw₀)
          (fun χ hχ => Submodule.smul_mem _ _ (hg χ (Finset.mem_insert_of_mem hχ)))
          hmem1
      have hres := Submodule.smul_mem N.toSubmodule (χ₀ x - χ₁ x)⁻¹ hw₀_scaled
      rwa [smul_smul, inv_mul_cancel₀ hdiff, one_smul] at hres
  intro χ hχ
  have hmem : f χ + ∑ χ' ∈ s.erase χ, f χ' ∈ N := by
    rwa [Finset.add_sum_erase _ _ hχ]
  exact key (s.erase χ) χ (f χ) f (Finset.notMem_erase χ s) (hf χ hχ)
    (fun χ' hχ' => hf χ' (Finset.mem_of_mem_erase hχ')) hmem

lemma lieSubmodule_eq_iSup_inf_weightSpace {H M : Type*} [LieRing H] [LieAlgebra ℂ H]
    [AddCommGroup M] [Module ℂ M] [LieRingModule H M] [LieModule ℂ H M]
    (hspan : (⨆ χ : H → ℂ, LieModule.weightSpace M χ) = ⊤)
    (N : LieSubmodule ℂ H M) :
    N = ⨆ χ : H → ℂ, N ⊓ LieModule.weightSpace M χ := by
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  intro w hw
  have hw_top : w ∈ ⨆ χ : H → ℂ, (LieModule.weightSpace M χ).toSubmodule := by
    rw [← LieSubmodule.iSup_toSubmodule, hspan]; trivial
  classical
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hw_top
  obtain ⟨f, hf_mem, rfl⟩ := hw_top
  change ∑ χ ∈ f.support, f χ ∈ N at hw
  have hcomp := mem_weightSpace_component_of_mem_submodule N (fun χ _ => hf_mem χ) hw
  refine Submodule.sum_mem _ fun χ hχ => ?_
  exact LieSubmodule.mem_iSup_of_mem χ ⟨hcomp χ hχ, hf_mem χ⟩

lemma toEnd_pow_lie_eq_zero {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (x : L) :
    ∀ (K : ℕ) (N M : ℕ), N + M = K → ∀ (y : L) (v : V),
      (ad ℂ L x ^ N) y = 0 → (toEnd ℂ L V x ^ M) v = 0 →
      (toEnd ℂ L V x ^ K) ⁅y, v⁆ = 0 := by
  intro K
  induction K with
  | zero =>
    intro N M hNM y v hy hv
    have hN0 : N = 0 := by omega
    subst hN0
    simp only [pow_zero, Module.End.one_apply] at hy
    simp [hy]
  | succ K ih =>
    intro N M hNM y v hy hv
    cases N with
    | zero =>
      simp only [pow_zero, Module.End.one_apply] at hy
      simp [hy]
    | succ N' =>
      cases M with
      | zero =>
        simp only [pow_zero, Module.End.one_apply] at hv
        simp [hv]
      | succ M' =>
        rw [pow_succ, Module.End.mul_apply, toEnd_apply_apply, leibniz_lie, map_add]
        have h1 : (toEnd ℂ L V x ^ K) ⁅⁅x, y⁆, v⁆ = 0 :=
          ih N' (M' + 1) (by omega) ⁅x, y⁆ v (by simpa [pow_succ, Module.End.mul_apply] using hy) hv
        have h2 : (toEnd ℂ L V x ^ K) ⁅y, ⁅x, v⁆⁆ = 0 :=
          ih (N' + 1) M' (by omega) y ⁅x, v⁆ hy (by simpa [pow_succ, Module.End.mul_apply] using hv)
        rw [h1, h2, add_zero]

lemma isSl2Triple_pow_f_lie_h_aux {L W : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
    {h e f : L} (t : IsSl2Triple h e f) {u : W} {c : ℂ} (hu : ⁅h, u⁆ = c • u) (k : ℕ) :
    ⁅h, (toEnd ℂ L W f ^ k) u⁆ = (c - 2 * k) • (toEnd ℂ L W f ^ k) u := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply, leibniz_lie, ih, lie_smul]
    have hhf : ⁅h, f⁆ = (-2 : ℂ) • f := by
      have := t.lie_h_f_nsmul
      rw [← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul] at this
      simpa using this
    rw [hhf, smul_lie]
    push_cast
    module

lemma isSl2Triple_pow_f_lie_e_aux {L W : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
    {h e f : L} (t : IsSl2Triple h e f) {u : W} {c : ℂ}
    (hu_h : ⁅h, u⁆ = c • u) (hu_e : ⁅e, u⁆ = 0) (k : ℕ) :
    ⁅e, (toEnd ℂ L W f ^ (k + 1)) u⁆ = ((k + 1 : ℂ) * (c - k)) • (toEnd ℂ L W f ^ k) u := by
  induction k with
  | zero =>
    simp only [pow_one, pow_zero, Module.End.one_apply, toEnd_apply_apply,
      CharP.cast_eq_zero, zero_add, sub_zero, one_mul]
    rw [leibniz_lie, t.lie_e_f, hu_h, hu_e, lie_zero, add_zero]
  | succ k ih =>
    rw [pow_succ' (toEnd ℂ L W f) (k + 1), Module.End.mul_apply, toEnd_apply_apply,
      leibniz_lie, t.lie_e_f, isSl2Triple_pow_f_lie_h_aux t hu_h (k + 1), ih, lie_smul]
    rw [show ⁅f, (toEnd ℂ L W f ^ k) u⁆ = (toEnd ℂ L W f ^ (k + 1)) u by
      rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply]]
    push_cast
    module

noncomputable def pbwMon {L : Type*} [LieRing L] [LieAlgebra ℂ L] {d : ℕ}
    (b : Module.Basis (Fin d) ℂ L) (α : Fin d →₀ ℕ) : UniversalEnvelopingAlgebra ℂ L :=
  (List.finRange d).foldr (fun i acc => (UniversalEnvelopingAlgebra.ι ℂ (b i)) ^ (α i) * acc) 1

lemma pbwMon_zero {L : Type*} [LieRing L] [LieAlgebra ℂ L] {d : ℕ}
    (b : Module.Basis (Fin d) ℂ L) : pbwMon b 0 = 1 := by
  unfold pbwMon
  have haux : ∀ (l : List (Fin d)),
      l.foldr (fun i acc => (UniversalEnvelopingAlgebra.ι ℂ (b i)) ^ ((0 : Fin d →₀ ℕ) i) * acc) 1 = 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ _ => simp
  exact haux (List.finRange d)

lemma uea_ι_comm {L : Type*} [LieRing L] [LieAlgebra ℂ L] (x y : L) :
    UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ y =
      UniversalEnvelopingAlgebra.ι ℂ y * UniversalEnvelopingAlgebra.ι ℂ x +
        UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ := by
  have hrel : UniversalEnvelopingAlgebra.mkAlgHom ℂ L
      (TensorAlgebra.ι ℂ ⁅x, y⁆ + TensorAlgebra.ι ℂ y * TensorAlgebra.ι ℂ x) =
      UniversalEnvelopingAlgebra.mkAlgHom ℂ L (TensorAlgebra.ι ℂ x * TensorAlgebra.ι ℂ y) :=
    Quotient.sound (RingCon.le_ringConGen _ _ (UniversalEnvelopingAlgebra.Rel.lie_compat x y))
  rw [map_add, map_mul, map_mul] at hrel
  change UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ +
    UniversalEnvelopingAlgebra.ι ℂ y * UniversalEnvelopingAlgebra.ι ℂ x =
    UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ y at hrel
  rw [← hrel, add_comm]

lemma foldr_mul_append {α R : Type*} [Monoid R] (f : α → R) (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldr (fun i acc => f i * acc) 1 =
      l₁.foldr (fun i acc => f i * acc) 1 * l₂.foldr (fun i acc => f i * acc) 1 := by
  induction l₁ with
  | nil => simp
  | cons a tl ih => simp [ih, mul_assoc]

lemma finRange_eq_append (a b : ℕ) :
    List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_finRange]
    by_cases hia : i < a
    · rw [List.getElem_append_left (by simp [hia]), List.getElem_map, List.getElem_finRange]
      rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
      simp only [List.length_map, List.length_finRange]
      ext
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega

lemma foldr_add_finRange {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin n → M) :
    (List.finRange n).foldr (fun a acc => f a + acc) 0 = ∑ a : Fin n, f a := by
  have h1 : ∀ l : List (Fin n), l.foldr (fun a acc => f a + acc) 0 = (l.map f).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a tl ih => simp [ih]
  rw [h1]
  have hfin : (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset := by ext a; simp
  rw [hfin, List.sum_toFinset _ (List.nodup_finRange n)]

lemma foldr_mul_finRange {M : Type*} [CommMonoid M] (n : ℕ) (f : Fin n → M) :
    (List.finRange n).foldr (fun a acc => f a * acc) 1 = ∏ a : Fin n, f a := by
  have h1 : ∀ l : List (Fin n), l.foldr (fun a acc => f a * acc) 1 = (l.map f).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons a tl ih => simp [ih]
  rw [h1]
  have hfin : (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset := by ext a; simp
  rw [hfin, List.prod_toFinset _ (List.nodup_finRange n)]

noncomputable def ueaMap {L₁ L₂ : Type} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (f : L₁ →ₗ⁅ℂ⁆ L₂) :
    UniversalEnvelopingAlgebra ℂ L₁ →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ L₂ :=
  letI : LieRing (UniversalEnvelopingAlgebra ℂ L₂) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ L₂) := LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp f)

lemma ueaMap_ι {L₁ L₂ : Type} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (f : L₁ →ₗ⁅ℂ⁆ L₂) (x : L₁) :
    ueaMap f (UniversalEnvelopingAlgebra.ι ℂ x) = UniversalEnvelopingAlgebra.ι ℂ (f x) := by
  let : LieRing (UniversalEnvelopingAlgebra ℂ L₂) := LieRing.ofAssociativeRing
  let : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ L₂) := LieAlgebra.ofAssociativeAlgebra
  exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp f) x

noncomputable def ueaAug (L : Type) [LieRing L] [LieAlgebra ℂ L] :
    UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] ℂ :=
  letI : LieRing ℂ := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift ℂ
    { toFun := fun _ => (0 : ℂ)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      map_lie' := fun {_ _} => by simp }

lemma ueaAug_ι (L : Type) [LieRing L] [LieAlgebra ℂ L] (x : L) :
    ueaAug L (UniversalEnvelopingAlgebra.ι ℂ x) = 0 := by
  let : LieRing ℂ := LieRing.ofAssociativeRing
  let : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra
  exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x

noncomputable def ueaToEnd (L V : Type) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] :
    UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] Module.End ℂ V :=
  letI : LieRing (Module.End ℂ V) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ (Module.End ℂ V) := LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift ℂ (toEnd ℂ L V)

lemma ueaToEnd_ι (L V : Type) [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] (x : L) :
    ueaToEnd L V (UniversalEnvelopingAlgebra.ι ℂ x) = toEnd ℂ L V x := by
  let : LieRing (Module.End ℂ V) := LieRing.ofAssociativeRing
  let : LieAlgebra ℂ (Module.End ℂ V) := LieAlgebra.ofAssociativeAlgebra
  exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ (toEnd ℂ L V) x

/-- A left ideal of U(L) bundled with left-multiplication closure. -/
structure LeftIdeal (L : Type) [LieRing L] [LieAlgebra ℂ L] where
  toSubmodule : Submodule ℂ (UniversalEnvelopingAlgebra ℂ L)
  mul_left : ∀ (w : UniversalEnvelopingAlgebra ℂ L) {y}, y ∈ toSubmodule → w * y ∈ toSubmodule

/-- Quotient of U(L) by a left ideal as a Lie module over L (avoids local instances). -/
structure LeftIdealQuot {L : Type} [LieRing L] [LieAlgebra ℂ L] (I : LeftIdeal L) where
  val : UniversalEnvelopingAlgebra ℂ L ⧸ I.toSubmodule

namespace LeftIdealQuot

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
variable {I : LeftIdeal L}

instance : AddCommGroup (LeftIdealQuot I) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  add_assoc a b c := by cases a; cases b; cases c; exact congr_arg LeftIdealQuot.mk (add_assoc _ _ _)
  zero_add a := by cases a; exact congr_arg LeftIdealQuot.mk (zero_add _)
  add_zero a := by cases a; exact congr_arg LeftIdealQuot.mk (add_zero _)
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  nsmul_zero a := by cases a; exact congr_arg LeftIdealQuot.mk (zero_nsmul _)
  nsmul_succ n a := by cases a; exact congr_arg LeftIdealQuot.mk (succ_nsmul _ _)
  zsmul_zero' a := by cases a; exact congr_arg LeftIdealQuot.mk (zero_zsmul _)
  zsmul_succ' n a := by
    cases a
    refine congr_arg LeftIdealQuot.mk ?_
    change (Int.ofNat n.succ) • _ = (Int.ofNat n) • _ + _
    rw [show Int.ofNat n.succ = Int.ofNat n + 1 from rfl, add_zsmul, one_zsmul]
  zsmul_neg' n a := by cases a; exact congr_arg LeftIdealQuot.mk (negSucc_zsmul _ _)
  neg_add_cancel a := by cases a; exact congr_arg LeftIdealQuot.mk (neg_add_cancel _)
  add_comm a b := by cases a; cases b; exact congr_arg LeftIdealQuot.mk (add_comm _ _)
  sub_eq_add_neg a b := by cases a; cases b; exact congr_arg LeftIdealQuot.mk (sub_eq_add_neg _ _)

instance : Module ℂ (LeftIdealQuot I) where
  smul c a := ⟨c • a.val⟩
  one_smul a := by cases a; exact congr_arg LeftIdealQuot.mk (one_smul _ _)
  mul_smul c d a := by cases a; exact congr_arg LeftIdealQuot.mk (mul_smul _ _ _)
  smul_zero c := congr_arg LeftIdealQuot.mk (smul_zero c)
  smul_add c a b := by cases a; cases b; exact congr_arg LeftIdealQuot.mk (smul_add _ _ _)
  add_smul c d a := by cases a; exact congr_arg LeftIdealQuot.mk (add_smul _ _ _)
  zero_smul a := by cases a; exact congr_arg LeftIdealQuot.mk (zero_smul _ _)

def of (u : UniversalEnvelopingAlgebra ℂ L) : LeftIdealQuot I := ⟨Submodule.Quotient.mk u⟩

lemma of_surjective : Function.Surjective (of (I := I)) := fun ⟨q⟩ => by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule q
  exact ⟨u, rfl⟩

lemma of_add (u v : UniversalEnvelopingAlgebra ℂ L) : of (I := I) (u + v) = of u + of v := rfl
lemma of_sub (u v : UniversalEnvelopingAlgebra ℂ L) : of (I := I) (u - v) = of u - of v := rfl
lemma of_smul (c : ℂ) (u : UniversalEnvelopingAlgebra ℂ L) : of (I := I) (c • u) = c • of u := rfl
lemma of_eq_zero {u : UniversalEnvelopingAlgebra ℂ L} : of (I := I) u = 0 ↔ u ∈ I.toSubmodule := by
  constructor
  · intro h
    have hv : (Submodule.Quotient.mk u : _ ⧸ I.toSubmodule) = 0 := congr_arg LeftIdealQuot.val h
    exact (Submodule.Quotient.mk_eq_zero I.toSubmodule).mp hv
  · intro hu
    exact congr_arg LeftIdealQuot.mk ((Submodule.Quotient.mk_eq_zero I.toSubmodule).mpr hu)

instance : LieRingModule L (LeftIdealQuot I) where
  bracket x m :=
    ⟨Submodule.mapQ I.toSubmodule I.toSubmodule (LinearMap.mulLeft ℂ (UniversalEnvelopingAlgebra.ι ℂ x))
      (fun _ hy => I.mul_left _ hy) m.val⟩
  add_lie x y m := by
    obtain ⟨u, rfl⟩ := of_surjective m
    change of (UniversalEnvelopingAlgebra.ι ℂ (x + y) * u) =
      of (UniversalEnvelopingAlgebra.ι ℂ x * u) + of (UniversalEnvelopingAlgebra.ι ℂ y * u)
    rw [map_add, add_mul, of_add]
  lie_add x m n := by
    cases m; cases n
    exact congr_arg LeftIdealQuot.mk (map_add _ _ _)
  leibniz_lie x y m := by
    obtain ⟨u, rfl⟩ := of_surjective m
    change of (UniversalEnvelopingAlgebra.ι ℂ x * (UniversalEnvelopingAlgebra.ι ℂ y * u)) =
      of (UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ * u) +
      of (UniversalEnvelopingAlgebra.ι ℂ y * (UniversalEnvelopingAlgebra.ι ℂ x * u))
    rw [← of_add, ← mul_assoc, ← mul_assoc, ← add_mul, add_comm, ← uea_ι_comm]

instance : LieModule ℂ L (LeftIdealQuot I) where
  smul_lie c x m := by
    obtain ⟨u, rfl⟩ := of_surjective m
    change of (UniversalEnvelopingAlgebra.ι ℂ (c • x) * u) =
      c • of (UniversalEnvelopingAlgebra.ι ℂ x * u)
    rw [map_smul, smul_mul_assoc, of_smul]
  lie_smul c x m := by
    cases m
    exact congr_arg LeftIdealQuot.mk (map_smul _ c _)

end LeftIdealQuot

end GeneralHelpers

section RootSystemHelpers

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
variable (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

lemma rootSpace_bracket_eq_of_add {i j k : h.root}
    (hk : (IsKilling.rootSystem h).root k = (IsKilling.rootSystem h).root i +
      (IsKilling.rootSystem h).root j) :
    ∀ z ∈ rootSpace h (k.1 : h → ℂ), ∃ x ∈ rootSpace h (j.1 : h → ℂ),
      ∃ y ∈ rootSpace h (i.1 : h → ℂ), z = ⁅x, y⁆ := by
  have hj_nz : j.1.IsNonZero := LieSubalgebra.isNonZero_coe_root j
  have hk_nz : k.1.IsNonZero := LieSubalgebra.isNonZero_coe_root k
  obtain ⟨hj_elt, ej, fj, t, hej, hfj⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hj_nz
  obtain rfl := t.h_eq_coroot hj_nz hej hfj
  obtain ⟨vtop, hvtop, hvtop0⟩ := (chainTop j.1 i.1).exists_ne_zero
  have hprim : t.HasPrimitiveVectorWith vtop (IsKilling.chainLength j.1 i.1 : ℂ) := by
    have hev : ⁅ej, vtop⁆ ∈ genWeightSpace g ((j.1 : h → ℂ) + (chainTop j.1 i.1 : h → ℂ)) :=
      lie_mem_genWeightSpace_of_mem_genWeightSpace hej hvtop
    refine ⟨hvtop0, (IsKilling.chainLength_smul j.1 i.1 hvtop).symm, ?_⟩
    rwa [genWeightSpace_add_chainTop j.1 i.1 hj_nz, LieSubmodule.mem_bot] at hev
  let n := chainTopCoeff j.1 i.1
  let Llen := IsKilling.chainLength j.1 i.1
  have hadd_eq : (k.1 : h → ℂ) = (1 : ℤ) • (j.1 : h → ℂ) + (i.1 : h → ℂ) := by
    ext u
    have := LinearMap.congr_fun hk u
    simpa [add_comm] using this
  have hn_pos : 1 ≤ n := by
    have hmem := (IsKilling.rootSpace_zsmul_add_ne_bot_iff j.1 i.1 hj_nz 1).mp
      (by rw [← hadd_eq]; exact k.1.genWeightSpace_ne_bot)
    omega
  have hn_le : n ≤ Llen := by
    have := IsKilling.chainBotCoeff_add_chainTopCoeff j.1 i.1
    omega
  let n1 := n - 1
  have hn_eq : n = n1 + 1 := by omega
  let y₀ : g := (toEnd ℂ g g fj ^ n) vtop
  have hy₀_mem : y₀ ∈ rootSpace h (i.1 : h → ℂ) := by
    have hm := toEnd_pow_apply_mem hfj hvtop n
    convert hm using 2
    rw [coe_chainTop']
    ext u
    simp only [Pi.add_apply, Pi.neg_apply, nsmul_eq_mul, mul_neg, n]
    ring
  have hej_y₀ : ⁅ej, y₀⁆ = ((n1 + 1 : ℂ) * ((Llen : ℂ) - n1)) • (toEnd ℂ g g fj ^ n1) vtop := by
    change ⁅ej, (toEnd ℂ g g fj ^ n) vtop⁆ = _
    rw [hn_eq]
    exact isSl2Triple_pow_f_lie_e_aux t (IsKilling.chainLength_smul j.1 i.1 hvtop).symm hprim.lie_e n1
  have hbr_ne : ⁅ej, y₀⁆ ≠ 0 := by
    rw [hej_y₀]
    intro h0
    have hcoeff : ((n1 + 1 : ℂ) * ((Llen : ℂ) - n1)) ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n1) ?_
      intro hc
      have : (Llen : ℕ) = n1 := Nat.cast_injective (sub_eq_zero.mp hc)
      omega
    have hv_zero : (toEnd ℂ g g fj ^ n1) vtop = 0 := (smul_eq_zero.mp h0).resolve_left hcoeff
    exact hprim.pow_toEnd_f_ne_zero_of_eq_nat rfl (by omega : n1 ≤ Llen) hv_zero
  have hbr_mem : ⁅ej, y₀⁆ ∈ rootSpace h (k.1 : h → ℂ) := by
    have hm := lie_mem_genWeightSpace_of_mem_genWeightSpace hej hy₀_mem
    convert hm using 2
    rw [hadd_eq, one_zsmul]
  intro z hz
  have h1 := IsKilling.finrank_rootSpace_eq_one k.1 hk_nz
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨⁅ej, y₀⁆, hbr_mem⟩
    (by simpa using hbr_ne)).mp h1 ⟨z, hz⟩
  refine ⟨c • ej, Submodule.smul_mem _ c hej, y₀, hy₀_mem, ?_⟩
  rw [smul_lie]
  exact (congr_arg Subtype.val hc).symm

lemma finite_weylGroup_rootSystem :
    Finite (IsKilling.rootSystem h).weylGroup := by
  let P := IsKilling.rootSystem h
  have hinj : Function.Injective P.weylGroupToPerm := by
    intro w₁ w₂ hperm
    apply Subtype.ext
    apply RootPairing.Equiv.ext
    · apply LinearMap.ext_on (RootPairing.IsRootSystem.span_root_eq_top (P := P))
      rintro _ ⟨α, rfl⟩
      change w₁ • P.root α = w₂ • P.root α
      rw [P.weylGroup_apply_root w₁ α, P.weylGroup_apply_root w₂ α, hperm]
    · apply LinearMap.ext_on (RootPairing.IsRootSystem.span_coroot_eq_top (P := P))
      rintro _ ⟨α, rfl⟩
      have hsymm : w₁.1.indexEquiv.symm α = w₂.1.indexEquiv.symm α :=
        Equiv.congr_fun (congr_arg Equiv.symm hperm) α
      have h1' := RootPairing.Hom.coroot_coweightMap_apply P P α w₁.1.toHom
      have h2' := RootPairing.Hom.coroot_coweightMap_apply P P α w₂.1.toHom
      exact h1'.trans (by rw [hsymm, ← h2'])
    · exact hperm
  exact Finite.of_injective P.weylGroupToPerm hinj

lemma rootSpan_rat_basis (B : (IsKilling.rootSystem h).Base) :
    LinearIndependent ℚ (fun i : B.support => (IsKilling.rootSystem h).rootSpanMem ℚ i.1) ∧
    Submodule.span ℚ (Set.range (fun i : B.support => (IsKilling.rootSystem h).rootSpanMem ℚ i.1)) = ⊤ := by
  let P := IsKilling.rootSystem h
  have hli : LinearIndependent ℚ (fun i : B.support => P.rootSpanMem ℚ i.1) := by
    have := (B.linearIndepOn_root).restrict_scalars' ℚ
    exact (LinearMap.linearIndependent_iff (P.rootSpan ℚ).subtype (Submodule.ker_subtype _)).mp this
  have hsp : Submodule.span ℚ (Set.range (fun i : B.support => P.rootSpanMem ℚ i.1)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have hy' : y ∈ Submodule.span ℚ (P.root '' (B.support : Set h.root)) := by
      have h1 : P.rootSpan ℚ = Submodule.span ℚ (P.root '' (B.support : Set h.root)) := by
        change Submodule.span ℚ (Set.range P.root) = _
        rw [← Submodule.span_span_of_tower (R := ℤ), ← B.span_int_root_support,
          Submodule.span_span_of_tower]
      rwa [← h1]
    have hmem : ∀ z, (hz : z ∈ Submodule.span ℚ (P.root '' (B.support : Set h.root))) →
        (⟨z, by
          have hsub : Submodule.span ℚ (P.root '' (B.support : Set h.root)) ≤ P.rootSpan ℚ :=
            Submodule.span_mono (Set.image_subset_range _ _)
          exact hsub hz⟩ : P.rootSpan ℚ) ∈
        Submodule.span ℚ (Set.range (fun i : B.support => P.rootSpanMem ℚ i.1)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | zero => exact zero_mem _
      | add a b ha hb iha ihb => exact add_mem iha ihb
      | smul c a ha iha => exact Submodule.smul_mem _ c iha
      | mem w hw =>
        rcases hw with ⟨i, hi, rfl⟩
        exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    exact hmem y hy'
  exact ⟨hli, hsp⟩

lemma mem_rootSpan_rat_of_forall_coroot_rat (B : (IsKilling.rootSystem h).Base)
    (Λ : Dual ℂ h) (hΛ : ∀ i ∈ B.support, ∃ q : ℚ, Λ (IsKilling.coroot i.1) = (q : ℂ)) :
    Λ ∈ (IsKilling.rootSystem h).rootSpan ℚ := by
  let P := IsKilling.rootSystem h
  let Φ : P.rootSpan ℚ →ₗ[ℚ] (B.support → ℚ) :=
    { toFun := fun x i => P.coroot'In ℚ i.1 x
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    apply B.toCoweightBasis.ext
    intro i
    have h0 : P.coroot'In ℚ i.1 x = 0 := congr_fun hx i
    have h1 : (algebraMap ℚ ℂ) (P.coroot'In ℚ i.1 x) = 0 := by rw [h0, map_zero]
    rw [P.algebraMap_coroot'In_apply] at h1
    simpa [P] using h1
  obtain ⟨hli, hsp⟩ := rootSpan_rat_basis h B
  let bQ : Module.Basis B.support ℚ (P.rootSpan ℚ) := Module.Basis.mk hli (by rw [hsp])
  have hfin1 : finrank ℚ (P.rootSpan ℚ) = B.support.card := by
    rw [Module.finrank_eq_card_basis bQ, Fintype.card_coe]
  have hfin2 : finrank ℚ (B.support → ℚ) = B.support.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin1.trans hfin2.symm)).mp hΦ_inj
  let target : B.support → ℚ := fun i => (hΛ i.1 i.2).choose
  obtain ⟨x, hx⟩ := hΦ_surj target
  have hxeq : (x : Dual ℂ h) = Λ := by
    apply B.toCoweightBasis.ext
    intro i
    have h1 : (algebraMap ℚ ℂ) (P.coroot'In ℚ i.1 x) = (algebraMap ℚ ℂ) (target i) :=
      congr_arg (algebraMap ℚ ℂ) (congr_fun hx i)
    rw [P.algebraMap_coroot'In_apply] at h1
    have h2 : Λ (IsKilling.coroot i.1) = ((target i : ℚ) : ℂ) := (hΛ i.1 i.2).choose_spec
    simpa [P, h2] using h1
  rw [← hxeq]
  exact x.2

end RootSystemHelpers

section TriangularDecomp

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
variable (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

structure TriangularData (B : (IsKilling.rootSystem h).Base) where
  p : ℕ
  r : ℕ
  ePos : Fin p ≃ {α : h.root // B.IsPos α}
  eBase : Fin r ≃ B.support
  eVec : Fin p → g
  fVec : Fin p → g
  hVec : Fin r → g
  hVec_eq : ∀ j, hVec j = (IsKilling.coroot (eBase j).1.1 : g)
  sl2 : ∀ a : Fin p, IsSl2Triple (IsKilling.coroot (ePos a).1.1 : g) (eVec a) (fVec a)
  eVec_mem : ∀ a : Fin p, eVec a ∈ rootSpace h ((ePos a).1.1 : h → ℂ)
  fVec_mem : ∀ a : Fin p, fVec a ∈ rootSpace h (-(ePos a).1.1 : h → ℂ)
  bG : Module.Basis (Fin ((p + r) + p)) ℂ g
  bG_f : ∀ a : Fin p, bG (Fin.castAdd p (Fin.castAdd r a)) = fVec a
  bG_h : ∀ j : Fin r, bG (Fin.castAdd p (Fin.natAdd p j)) = hVec j
  bG_e : ∀ a : Fin p, bG (Fin.natAdd (p + r) a) = eVec a
  nPos : LieSubalgebra ℂ g
  nPos_eq : nPos.toSubmodule = ⨆ (α : h.root) (_ : B.IsPos α), (rootSpace h (α.1 : h → ℂ)).toSubmodule
  bPos : Module.Basis (Fin p) ℂ nPos
  bPos_coe : ∀ a : Fin p, (bPos a : g) = eVec a
  htC : Dual ℂ h →ₗ[ℂ] ℂ
  htC_root : ∀ α : h.root, htC ((IsKilling.rootSystem h).root α) = (B.height α : ℂ)

lemma exists_triangularData (B : (IsKilling.rootSystem h).Base) :
    Nonempty (TriangularData h B) := by
  classical
  let P := IsKilling.rootSystem h
  let posType := {α : h.root // B.IsPos α}
  let p : ℕ := Fintype.card posType
  let r : ℕ := Fintype.card B.support
  let ePos : Fin p ≃ posType := (Fintype.equivFin posType).symm
  let eBase : Fin r ≃ B.support := (Fintype.equivFin B.support).symm
  let sl2Data : ∀ a : Fin p,
      { triple : g × g //
        IsSl2Triple (IsKilling.coroot (ePos a).1.1 : g) triple.1 triple.2 ∧
        triple.1 ∈ rootSpace h ((ePos a).1.1 : h → ℂ) ∧
        triple.2 ∈ rootSpace h (-(ePos a).1.1 : h → ℂ) } := fun a => by
    have hα : (ePos a).1.1.IsNonZero := LieSubalgebra.isNonZero_coe_root (ePos a).1
    have hex := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
    let hh := hex.choose
    let ee := hex.choose_spec.choose
    let ff := hex.choose_spec.choose_spec.choose
    obtain ⟨ht, he, hf⟩ := hex.choose_spec.choose_spec.choose_spec
    have hheq : hh = (IsKilling.coroot (ePos a).1.1 : g) := ht.h_eq_coroot hα he hf
    exact ⟨(ee, ff), hheq ▸ ht, he, hf⟩
  let eVec : Fin p → g := fun a => (sl2Data a).1.1
  let fVec : Fin p → g := fun a => (sl2Data a).1.2
  let hVec : Fin r → g := fun j => (IsKilling.coroot (eBase j).1.1 : g)
  have heVec_mem : ∀ a : Fin p, eVec a ∈ rootSpace h ((ePos a).1.1 : h → ℂ) := fun a => (sl2Data a).2.2.1
  have hfVec_mem : ∀ a : Fin p, fVec a ∈ rootSpace h (-(ePos a).1.1 : h → ℂ) := fun a => (sl2Data a).2.2.2
  have heVec_ne : ∀ a : Fin p, eVec a ≠ 0 := fun a => (sl2Data a).2.1.e_ne_zero
  have hfVec_ne : ∀ a : Fin p, fVec a ≠ 0 := fun a => (sl2Data a).2.1.f_ne_zero
  let d := (p + r) + p
  let fIdx : Fin p → Fin d := fun a => Fin.castAdd p (Fin.castAdd r a)
  let hIdx : Fin r → Fin d := fun j => Fin.castAdd p (Fin.natAdd p j)
  let eIdx : Fin p → Fin d := fun a => Fin.natAdd (p + r) a
  let vG : Fin d → g := fun k =>
    if hk1 : k.val < p then fVec ⟨k.val, hk1⟩
    else if hk2 : k.val < p + r then hVec ⟨k.val - p, by omega⟩
    else eVec ⟨k.val - (p + r), by omega⟩
  have hvG_f : ∀ a : Fin p, vG (fIdx a) = fVec a := fun a => by simp [vG, fIdx, a.isLt]
  have hvG_h : ∀ j : Fin r, vG (hIdx j) = hVec j := fun j => by
    have h1 : ¬ (p + j.val < p) := by omega
    have h2 : p + j.val < p + r := by omega
    simp [vG, hIdx, h1, h2]
  have hvG_e : ∀ a : Fin p, vG (eIdx a) = eVec a := fun a => by
    have h1 : ¬ (p + r + a.val < p) := by omega
    have h2 : ¬ (p + r + a.val < p + r) := by omega
    simp [vG, eIdx, h1, h2]
  have hvG_li : LinearIndependent ℂ vG := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : ∑ k : Fin d, c k • vG k =
        (∑ a : Fin p, c (fIdx a) • fVec a) +
        (∑ j : Fin r, c (hIdx j) • hVec j) +
        (∑ a : Fin p, c (eIdx a) • eVec a) := by
      have h1 : ∑ k : Fin d, c k • vG k =
          (∑ k : Fin (p + r), c (Fin.castAdd p k) • vG (Fin.castAdd p k)) +
          (∑ a : Fin p, c (eIdx a) • vG (eIdx a)) := Fin.sum_univ_add _
      have h2 : ∑ k : Fin (p + r), c (Fin.castAdd p k) • vG (Fin.castAdd p k) =
          (∑ a : Fin p, c (fIdx a) • vG (fIdx a)) +
          (∑ j : Fin r, c (hIdx j) • vG (hIdx j)) := Fin.sum_univ_add _
      rw [h1, h2]
      simp_rw [hvG_f, hvG_h, hvG_e]
    rw [hsplit] at hc
    have hneg_ne_pos : ∀ a b : Fin p, (-(ePos a).1.1 : h → ℂ) ≠ ((ePos b).1.1 : h → ℂ) := by
      intro a b heq
      let := P.indexNeg
      have hneg_root : P.root (-(ePos a).1) = P.root (ePos b).1 := by
        rw [P.indexNeg_neg, P.root_reflectionPerm, P.reflection_apply_self]
        ext x; have := congr_fun heq x; simpa [P] using this
      have hidx : -(ePos a).1 = (ePos b).1 := P.root.injective hneg_root
      have hnp : ¬ B.IsPos (-(ePos a).1) := by
        rw [RootPairing.Base.IsPos.neg_iff_not B]; exact not_not.mpr (ePos a).2
      rw [hidx] at hnp
      exact hnp (ePos b).2
    have hneg_ne_zero : ∀ a : Fin p, (-(ePos a).1.1 : h → ℂ) ≠ 0 := by
      intro a h0
      apply LieSubalgebra.isNonZero_coe_root (ePos a).1
      ext x; have := congr_fun h0 x; simpa using this
    have hpos_ne_zero : ∀ a : Fin p, ((ePos a).1.1 : h → ℂ) ≠ 0 := fun a =>
      LieSubalgebra.isNonZero_coe_root (ePos a).1
    have hind := LieModule.iSupIndep_genWeightSpace ℂ h g
    have hzero_comp : (∑ j : Fin r, c (hIdx j) • hVec j) = 0 := by
      have hmem0 : (∑ j : Fin r, c (hIdx j) • hVec j) ∈ rootSpace h (0 : h → ℂ) := by
        rw [LieAlgebra.rootSpace_zero_eq ℂ g h]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (IsKilling.coroot _).2
      have hmem_ne : (∑ a : Fin p, c (fIdx a) • fVec a) + (∑ a : Fin p, c (eIdx a) • eVec a) ∈
          ⨆ (χ : h → ℂ) (_ : χ ≠ 0), rootSpace h χ := by
        refine add_mem (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_)
          (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_)
        · exact LieSubmodule.mem_iSup_of_mem _ (LieSubmodule.mem_iSup_of_mem (hneg_ne_zero a) (hfVec_mem a))
        · exact LieSubmodule.mem_iSup_of_mem _ (LieSubmodule.mem_iSup_of_mem (hpos_ne_zero a) (heVec_mem a))
      have heq_neg : (∑ j : Fin r, c (hIdx j) • hVec j) =
          -((∑ a : Fin p, c (fIdx a) • fVec a) + (∑ a : Fin p, c (eIdx a) • eVec a)) := by
        rw [eq_neg_iff_add_eq_zero, ← hc]; abel
      have hbot : (∑ j : Fin r, c (hIdx j) • hVec j) ∈
          rootSpace h (0 : h → ℂ) ⊓ ⨆ (χ : h → ℂ) (_ : χ ≠ 0), rootSpace h χ :=
        ⟨hmem0, heq_neg ▸ neg_mem hmem_ne⟩
      rwa [(hind 0).eq_bot, LieSubmodule.mem_bot] at hbot
    have hcf : ∀ a : Fin p, c (fIdx a) = 0 := by
      intro a₀
      have hmem1 : c (fIdx a₀) • fVec a₀ ∈ rootSpace h (-(ePos a₀).1.1 : h → ℂ) :=
        Submodule.smul_mem _ _ (hfVec_mem a₀)
      have hmem2 : (∑ a ∈ Finset.univ.erase a₀, c (fIdx a) • fVec a) +
          (∑ j : Fin r, c (hIdx j) • hVec j) + (∑ a : Fin p, c (eIdx a) • eVec a) ∈
          ⨆ (χ : h → ℂ) (_ : χ ≠ (-(ePos a₀).1.1 : h → ℂ)), rootSpace h χ := by
        refine add_mem (add_mem (Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_) ?_)
          (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_)
        · have hne : (-(ePos a).1.1 : h → ℂ) ≠ (-(ePos a₀).1.1 : h → ℂ) := by
            intro heq
            have h1 : (ePos a).1.1 = (ePos a₀).1.1 := by ext x; have := congr_fun heq x; simpa using this
            exact Finset.ne_of_mem_erase ha (ePos.injective (Subtype.ext (Subtype.ext h1)))
          exact LieSubmodule.mem_iSup_of_mem _ (LieSubmodule.mem_iSup_of_mem hne (hfVec_mem a))
        · rw [hzero_comp]; exact zero_mem _
        · exact LieSubmodule.mem_iSup_of_mem _ (LieSubmodule.mem_iSup_of_mem (hneg_ne_pos a₀ a).symm (heVec_mem a))
      have heq : c (fIdx a₀) • fVec a₀ =
          -((∑ a ∈ Finset.univ.erase a₀, c (fIdx a) • fVec a) +
            (∑ j : Fin r, c (hIdx j) • hVec j) + (∑ a : Fin p, c (eIdx a) • eVec a)) := by
        have h1 := Finset.add_sum_erase Finset.univ (fun a => c (fIdx a) • fVec a) (Finset.mem_univ a₀)
        rw [eq_neg_iff_add_eq_zero, ← hc, ← h1]; abel
      have hbot : c (fIdx a₀) • fVec a₀ ∈ rootSpace h (-(ePos a₀).1.1 : h → ℂ) ⊓
          ⨆ (χ : h → ℂ) (_ : χ ≠ (-(ePos a₀).1.1 : h → ℂ)), rootSpace h χ :=
        ⟨hmem1, heq ▸ neg_mem hmem2⟩
      rw [(hind _).eq_bot, LieSubmodule.mem_bot] at hbot
      exact (smul_eq_zero.mp hbot).resolve_right (hfVec_ne a₀)
    have hce : ∀ a : Fin p, c (eIdx a) = 0 := by
      intro a₀
      have hmem1 : c (eIdx a₀) • eVec a₀ ∈ rootSpace h ((ePos a₀).1.1 : h → ℂ) :=
        Submodule.smul_mem _ _ (heVec_mem a₀)
      have hmem2 : (∑ a : Fin p, c (fIdx a) • fVec a) +
          (∑ j : Fin r, c (hIdx j) • hVec j) + (∑ a ∈ Finset.univ.erase a₀, c (eIdx a) • eVec a) ∈
          ⨆ (χ : h → ℂ) (_ : χ ≠ ((ePos a₀).1.1 : h → ℂ)), rootSpace h χ := by
        refine add_mem (add_mem (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_) ?_)
          (Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_)
        · exact LieSubmodule.mem_iSup_of_mem _ (LieSubmodule.mem_iSup_of_mem (hneg_ne_pos a a₀) (hfVec_mem a))
        · rw [hzero_comp]; exact zero_mem _
        · have hne : ((ePos a).1.1 : h → ℂ) ≠ ((ePos a₀).1.1 : h → ℂ) := by
            intro heq
            exact Finset.ne_of_mem_erase ha
              (ePos.injective (Subtype.ext (Subtype.ext (by ext x; exact congr_fun heq x))))
          exact LieSubmodule.mem_iSup_of_mem _ (LieSubmodule.mem_iSup_of_mem hne (heVec_mem a))
      have heq : c (eIdx a₀) • eVec a₀ =
          -((∑ a : Fin p, c (fIdx a) • fVec a) +
            (∑ j : Fin r, c (hIdx j) • hVec j) + (∑ a ∈ Finset.univ.erase a₀, c (eIdx a) • eVec a)) := by
        have h1 := Finset.add_sum_erase Finset.univ (fun a => c (eIdx a) • eVec a) (Finset.mem_univ a₀)
        rw [eq_neg_iff_add_eq_zero, ← hc, ← h1]; abel
      have hbot : c (eIdx a₀) • eVec a₀ ∈ rootSpace h ((ePos a₀).1.1 : h → ℂ) ⊓
          ⨆ (χ : h → ℂ) (_ : χ ≠ ((ePos a₀).1.1 : h → ℂ)), rootSpace h χ :=
        ⟨hmem1, heq ▸ neg_mem hmem2⟩
      rw [(hind _).eq_bot, LieSubmodule.mem_bot] at hbot
      exact (smul_eq_zero.mp hbot).resolve_right (heVec_ne a₀)
    have hch : ∀ j : Fin r, c (hIdx j) = 0 := by
      have hsum_h : (∑ j : Fin r, c (hIdx j) • B.toCoweightBasis (eBase j)) = 0 := by
        apply Subtype.ext
        simpa [hVec, B.toCoweightBasis_apply, P] using hzero_comp
      have hli_b := (B.toCoweightBasis.reindex eBase.symm).linearIndependent
      intro j
      exact Fintype.linearIndependent_iff.mp hli_b (fun j' => c (hIdx j'))
        (by simpa [Module.Basis.reindex_apply] using hsum_h) j
    intro k
    by_cases hk1 : k.val < p
    · rw [show k = fIdx ⟨k.val, hk1⟩ from Fin.ext rfl]; exact hcf _
    · by_cases hk2 : k.val < p + r
      · rw [show k = hIdx ⟨k.val - p, by omega⟩ from Fin.ext (by simp [hIdx]; omega)]; exact hch _
      · rw [show k = eIdx ⟨k.val - (p + r), by omega⟩ from Fin.ext (by simp [eIdx]; omega)]; exact hce _
  have hvG_span : Submodule.span ℂ (Set.range vG) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    have hx_top : x ∈ ⨆ χ : h → ℂ, (rootSpace h χ).toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top ℂ h g]; trivial
    induction hx_top using Submodule.iSup_induction' with
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mem χ y hy =>
      by_cases hχ0 : χ = 0
      · subst hχ0
        change y ∈ rootSpace h (0 : h → ℂ) at hy
        rw [LieAlgebra.rootSpace_zero_eq ℂ g h] at hy
        let y' : h := ⟨y, hy⟩
        have hy_eq : y' = ∑ i : B.support, (B.toCoweightBasis.repr y' i) • B.toCoweightBasis i :=
          (B.toCoweightBasis.sum_repr y').symm
        have hy_g : y = ∑ j : Fin r, (B.toCoweightBasis.repr y' (eBase j)) • vG (hIdx j) := by
          have h1 := congr_arg Subtype.val hy_eq
          have h2 : (∑ j : Fin r, (B.toCoweightBasis.repr y' (eBase j)) • B.toCoweightBasis (eBase j)) =
              ∑ i : B.support, (B.toCoweightBasis.repr y' i) • B.toCoweightBasis i :=
            Fintype.sum_equiv eBase _ _ (fun _ => rfl)
          rw [← h2] at h1
          simp only [hvG_h, hVec, B.toCoweightBasis_apply, IsKilling.rootSystem_coroot_apply,
            AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h1 ⊢
          exact h1
        rw [hy_g]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨hIdx j, rfl⟩)
      · by_cases hy0 : y = 0
        · rw [hy0]; exact zero_mem _
        · have hne : rootSpace h χ ≠ ⊥ := by
            intro hbot; rw [hbot] at hy; exact hy0 hy
          let α : h.root := ⟨⟨χ, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ0⟩⟩
          by_cases hpos : B.IsPos α
          · let a : Fin p := ePos.symm ⟨α, hpos⟩
            have ha_eq : (ePos a).1 = α := congr_arg Subtype.val (ePos.apply_symm_apply _)
            have he_mem : eVec a ∈ rootSpace h χ := by
              have h1 := heVec_mem a; rw [ha_eq] at h1; exact h1
            obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨eVec a, he_mem⟩
              (by simpa using heVec_ne a)).mp (IsKilling.finrank_rootSpace_eq_one α.1 hχ0) ⟨y, hy⟩
            have hy_eq : y = c • vG (eIdx a) := by rw [hvG_e]; exact (congr_arg Subtype.val hc).symm
            rw [hy_eq]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨eIdx a, rfl⟩)
          · let := P.indexNeg
            have hneg_pos : B.IsPos (-α) := (RootPairing.Base.IsPos.neg_iff_not B α).mpr hpos
            let a : Fin p := ePos.symm ⟨-α, hneg_pos⟩
            have ha_eq : (ePos a).1 = -α := congr_arg Subtype.val (ePos.apply_symm_apply _)
            have hneg_coe : (-(ePos a).1.1 : h → ℂ) = χ := by
              rw [ha_eq]
              have h1 : P.root (-α) = -P.root α := by
                rw [P.indexNeg_neg, P.root_reflectionPerm, P.reflection_apply_self]
              ext u
              have h2 := LinearMap.congr_fun h1 u
              change (-α).1 u = -(α.1 u) at h2
              change -((-α).1 u) = χ u
              rw [h2, neg_neg]; rfl
            have hf_mem : fVec a ∈ rootSpace h χ := by
              have h1 := hfVec_mem a; rw [hneg_coe] at h1; exact h1
            obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨fVec a, hf_mem⟩
              (by simpa using hfVec_ne a)).mp (IsKilling.finrank_rootSpace_eq_one α.1 hχ0) ⟨y, hy⟩
            have hy_eq : y = c • vG (fIdx a) := by rw [hvG_f]; exact (congr_arg Subtype.val hc).symm
            rw [hy_eq]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fIdx a, rfl⟩)
  let bG : Module.Basis (Fin d) ℂ g := Module.Basis.mk hvG_li (by rw [hvG_span])
  have hbG_apply : ∀ k, bG k = vG k := Module.Basis.mk_apply hvG_li (by rw [hvG_span])
  have heVec_li : LinearIndependent ℂ eVec := by
    have h1 : LinearIndependent ℂ (fun a : Fin p => bG (eIdx a)) :=
      bG.linearIndependent.comp eIdx (fun a₁ a₂ h12 => by simpa [eIdx, Fin.ext_iff] using h12)
    have h2 : (fun a : Fin p => bG (eIdx a)) = eVec := funext fun a => (hbG_apply _).trans (hvG_e a)
    rwa [h2] at h1
  let nPosSub : Submodule ℂ g := Submodule.span ℂ (Set.range eVec)
  have hnPos_eq : nPosSub = ⨆ (α : h.root) (_ : B.IsPos α), (rootSpace h (α.1 : h → ℂ)).toSubmodule := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact Submodule.mem_iSup_of_mem (ePos a).1 (Submodule.mem_iSup_of_mem (ePos a).2 (heVec_mem a))
    · refine iSup_le fun α => iSup_le fun hpos => ?_
      let a : Fin p := ePos.symm ⟨α, hpos⟩
      have ha_eq : (ePos a).1 = α := congr_arg Subtype.val (ePos.apply_symm_apply _)
      intro y hy
      have he_mem : eVec a ∈ rootSpace h (α.1 : h → ℂ) := by
        have h1 := heVec_mem a; rw [ha_eq] at h1; exact h1
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨eVec a, he_mem⟩
        (by simpa using heVec_ne a)).mp
        (IsKilling.finrank_rootSpace_eq_one α.1 (LieSubalgebra.isNonZero_coe_root α)) ⟨y, hy⟩
      have hy_eq : y = c • eVec a := (congr_arg Subtype.val hc).symm
      rw [hy_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  let nPos : LieSubalgebra ℂ g :=
    { nPosSub with
      lie_mem' := fun {x y} hx hy => by
        change x ∈ nPosSub at hx
        change y ∈ nPosSub at hy
        change ⁅x, y⁆ ∈ nPosSub
        rw [hnPos_eq] at hx hy ⊢
        induction hx using Submodule.iSup_induction' with
        | zero => simp
        | add _ _ _ _ ha hb => rw [add_lie]; exact add_mem ha hb
        | mem α u hu =>
          by_cases hα : B.IsPos α
          · simp only [hα, iSup_pos] at hu
            induction hy using Submodule.iSup_induction' with
            | zero => simp
            | add _ _ _ _ ha hb => rw [lie_add]; exact add_mem ha hb
            | mem β v hv =>
              by_cases hβ : B.IsPos β
              · simp only [hβ, iSup_pos] at hv
                by_cases huv : ⁅u, v⁆ = 0
                · rw [huv]; exact zero_mem _
                · have hmem : ⁅u, v⁆ ∈ rootSpace h ((α.1 : h → ℂ) + (β.1 : h → ℂ)) :=
                    lie_mem_genWeightSpace_of_mem_genWeightSpace hu hv
                  have hne_sp : rootSpace h ((α.1 : h → ℂ) + (β.1 : h → ℂ)) ≠ ⊥ := by
                    intro hbot; rw [hbot, LieSubmodule.mem_bot] at hmem; exact huv hmem
                  have hne_sum : ((α.1 : h → ℂ) + (β.1 : h → ℂ)) ≠ 0 := by
                    intro h0
                    let := P.indexNeg
                    have hαβ : P.root α = -P.root β := by
                      ext w; have := congr_fun h0 w; exact eq_neg_of_add_eq_zero_left this
                    have hα_neg : α = -β := P.root.injective (by
                      rw [P.indexNeg_neg, P.root_reflectionPerm, P.reflection_apply_self]; exact hαβ)
                    rw [hα_neg, RootPairing.Base.IsPos.neg_iff_not B] at hα
                    exact hα hβ
                  let γ : h.root := ⟨⟨_, hne_sp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_sum⟩⟩
                  have hγ_pos : B.IsPos γ := hα.add hβ (by ext w; rfl)
                  exact Submodule.mem_iSup_of_mem γ (Submodule.mem_iSup_of_mem hγ_pos hmem)
              · simp only [hβ, iSup_false, Submodule.mem_bot] at hv; rw [hv, lie_zero]; exact zero_mem _
          · simp only [hα, iSup_false, Submodule.mem_bot] at hu; rw [hu, zero_lie]; exact zero_mem _ }
  let bPos : Module.Basis (Fin p) ℂ nPos :=
    (Module.Basis.span heVec_li).map (LinearEquiv.ofEq _ _ rfl)
  have hbPos_coe : ∀ a : Fin p, (bPos a : g) = eVec a := fun a => by
    simp only [bPos, Module.Basis.map_apply, Module.Basis.span_apply]; rfl
  let htC : Dual ℂ h →ₗ[ℂ] ℂ := B.toWeightBasis.constr ℂ (fun _ => (1 : ℂ))
  have hhtC_root : ∀ α : h.root, htC (P.root α) = (B.height α : ℂ) := by
    intro α
    obtain ⟨f, _, _, hf⟩ := B.exists_root_eq_sum_int α
    have h1 := B.height_eq_sum hf
    rw [hf, h1, map_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_zsmul, zsmul_eq_mul]
    have h2 : htC (P.root j) = 1 := by
      have h3 := B.toWeightBasis.constr_basis (S := ℂ) (f := fun _ : B.support => (1 : ℂ)) ⟨j, hj⟩
      rw [B.toWeightBasis_apply] at h3
      exact h3
    rw [h2, mul_one]
  exact ⟨{
    p := p
    r := r
    ePos := ePos
    eBase := eBase
    eVec := eVec
    fVec := fVec
    hVec := hVec
    hVec_eq := fun _ => rfl
    sl2 := fun a => (sl2Data a).2.1
    eVec_mem := heVec_mem
    fVec_mem := hfVec_mem
    bG := bG
    bG_f := fun a => (hbG_apply _).trans (hvG_f a)
    bG_h := fun j => (hbG_apply _).trans (hvG_h j)
    bG_e := fun a => (hbG_apply _).trans (hvG_e a)
    nPos := nPos
    nPos_eq := hnPos_eq
    bPos := bPos
    bPos_coe := hbPos_coe
    htC := htC
    htC_root := hhtC_root
  }⟩

end TriangularDecomp

section VermaAndIrred

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
variable (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

lemma lie_pow_mem_weightSpace {W : Type*} [AddCommGroup W] [Module ℂ W]
    [LieRingModule g W] [LieModule ℂ g W]
    {α : h → ℂ} {y : g} (hy : y ∈ rootSpace h α)
    {χ : h → ℂ} {w : W} (hw : w ∈ LieModule.weightSpace W χ) (k : ℕ) :
    (toEnd ℂ g W y ^ k) w ∈ LieModule.weightSpace W (χ + (k : ℂ) • α) := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply, LieModule.mem_weightSpace]
    intro x
    change ⁅(x : g), ⁅y, (toEnd ℂ g W y ^ k) w⁆⁆ = _
    have hxy : ⁅(x : g), y⁆ = α x • y := IsKilling.lie_eq_smul_of_mem_rootSpace hy x
    have hxw : ⁅(x : g), (toEnd ℂ g W y ^ k) w⁆ =
        (χ + (k : ℂ) • α) x • (toEnd ℂ g W y ^ k) w :=
      (LieModule.mem_weightSpace _ _).mp ih x
    rw [leibniz_lie, hxy, smul_lie, hxw, lie_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    module

structure IrredHWModule (B : (IsKilling.rootSystem h).Base) (Λ : Dual ℂ h) where
  V : Type
  [instAddCommGroup : AddCommGroup V]
  [instModule : Module ℂ V]
  [instLieRingModule : LieRingModule g V]
  [instLieModule : LieModule ℂ g V]
  [instIsIrreducible : LieModule.IsIrreducible ℂ g V]
  v₀ : V
  v₀_ne_zero : v₀ ≠ 0
  v₀_weight : ∀ x : h, ⁅(x : g), v₀⁆ = Λ x • v₀
  v₀_killed_pos : ∀ α : h.root, B.IsPos α → ∀ e ∈ rootSpace h (α.1 : h → ℂ), ⁅e, v₀⁆ = 0
  weightSpace_fin : ∀ χ : h → ℂ, FiniteDimensional ℂ (LieModule.weightSpace V χ)
  weightSpace_span : (⨆ χ : h → ℂ, LieModule.weightSpace V χ) = ⊤
  weights_le : ∀ χ : h → ℂ, LieModule.weightSpace V χ ≠ ⊥ →
    ∃ k : h.root → ℕ, χ = (Λ : h → ℂ) - ∑ i ∈ B.support, (k i : ℂ) • (i.1 : h → ℂ)
  top_weightSpace_eq : ∀ w : V, (∀ x : h, ⁅(x : g), w⁆ = Λ x • w) → ∃ c : ℂ, w = c • v₀
  hw_eq_zero_of_ne : ∀ (μ : h → ℂ) (w : V),
    w ∈ LieModule.weightSpace V μ →
    (∀ α : h.root, B.IsPos α → ∀ e ∈ rootSpace h (α.1 : h → ℂ), ⁅e, w⁆ = 0) →
    μ ≠ (Λ : h → ℂ) → w = 0

instance {B : (IsKilling.rootSystem h).Base} {Λ : Dual ℂ h} (irred : IrredHWModule h B Λ) :
    AddCommGroup irred.V := irred.instAddCommGroup
instance {B : (IsKilling.rootSystem h).Base} {Λ : Dual ℂ h} (irred : IrredHWModule h B Λ) :
    Module ℂ irred.V := irred.instModule
instance {B : (IsKilling.rootSystem h).Base} {Λ : Dual ℂ h} (irred : IrredHWModule h B Λ) :
    LieRingModule g irred.V := irred.instLieRingModule
instance {B : (IsKilling.rootSystem h).Base} {Λ : Dual ℂ h} (irred : IrredHWModule h B Λ) :
    LieModule ℂ g irred.V := irred.instLieModule
instance {B : (IsKilling.rootSystem h).Base} {Λ : Dual ℂ h} (irred : IrredHWModule h B Λ) :
    LieModule.IsIrreducible ℂ g irred.V := irred.instIsIrreducible

noncomputable def tdFPart {B : (IsKilling.rootSystem h).Base} (td : TriangularData h B)
    (α : Fin td.p →₀ ℕ) : UniversalEnvelopingAlgebra ℂ g :=
  (List.finRange td.p).foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (td.fVec a)) ^ (α a) * acc) 1

noncomputable def tdHPart {B : (IsKilling.rootSystem h).Base} (td : TriangularData h B)
    (β : Fin td.r →₀ ℕ) : UniversalEnvelopingAlgebra ℂ g :=
  (List.finRange td.r).foldr (fun j acc => (UniversalEnvelopingAlgebra.ι ℂ (td.hVec j)) ^ (β j) * acc) 1

noncomputable def tdEPart {B : (IsKilling.rootSystem h).Base} (td : TriangularData h B)
    (γ : Fin td.p →₀ ℕ) : UniversalEnvelopingAlgebra ℂ g :=
  (List.finRange td.p).foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (td.eVec a)) ^ (γ a) * acc) 1

noncomputable def tdSplitF {B : (IsKilling.rootSystem h).Base} (td : TriangularData h B)
    (δ : Fin ((td.p + td.r) + td.p) →₀ ℕ) : Fin td.p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun a => δ (Fin.castAdd td.p (Fin.castAdd td.r a)))

noncomputable def tdSplitH {B : (IsKilling.rootSystem h).Base} (td : TriangularData h B)
    (δ : Fin ((td.p + td.r) + td.p) →₀ ℕ) : Fin td.r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => δ (Fin.castAdd td.p (Fin.natAdd td.p j)))

noncomputable def tdSplitE {B : (IsKilling.rootSystem h).Base} (td : TriangularData h B)
    (δ : Fin ((td.p + td.r) + td.p) →₀ ℕ) : Fin td.p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun a => δ (Fin.natAdd (td.p + td.r) a))

noncomputable def tdCombine {B : (IsKilling.rootSystem h).Base} (td : TriangularData h B)
    (α : Fin td.p →₀ ℕ) (β : Fin td.r →₀ ℕ) (γ : Fin td.p →₀ ℕ) : Fin ((td.p + td.r) + td.p) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k =>
    if hk1 : k.val < td.p then α ⟨k.val, hk1⟩
    else if hk2 : k.val < td.p + td.r then β ⟨k.val - td.p, by omega⟩
    else γ ⟨k.val - (td.p + td.r), by omega⟩

lemma td_split_combine {B : (IsKilling.rootSystem h).Base} (td : TriangularData h B)
    (α : Fin td.p →₀ ℕ) (β : Fin td.r →₀ ℕ) (γ : Fin td.p →₀ ℕ) :
    tdSplitF h td (tdCombine h td α β γ) = α ∧
    tdSplitH h td (tdCombine h td α β γ) = β ∧
    tdSplitE h td (tdCombine h td α β γ) = γ := by
  refine ⟨?_, ?_, ?_⟩
  · ext a; simp [tdSplitF, tdCombine]
  · ext j; simp [tdSplitH, tdCombine]
  · ext a
    have h1 : ¬ (td.p + td.r + a.val < td.p) := by omega
    simp [tdSplitE, tdCombine, h1]

lemma td_pbwMon_split {B : (IsKilling.rootSystem h).Base} (td : TriangularData h B)
    (δ : Fin ((td.p + td.r) + td.p) →₀ ℕ) :
    pbwMon td.bG δ = tdFPart h td (tdSplitF h td δ) * tdHPart h td (tdSplitH h td δ) *
      tdEPart h td (tdSplitE h td δ) := by
  unfold pbwMon
  rw [finRange_eq_append (td.p + td.r) td.p,
    foldr_mul_append, finRange_eq_append td.p td.r, List.map_append, foldr_mul_append]
  simp only [List.foldr_map, tdFPart, tdHPart, tdEPart, tdSplitF, tdSplitH, tdSplitE,
    Finsupp.equivFunOnFinite_symm_apply_apply]
  congr 1
  · congr 1
    · refine congr_arg (fun F => (List.finRange td.p).foldr F 1) ?_
      funext a acc
      exact congr_arg (fun x => (UniversalEnvelopingAlgebra.ι ℂ x) ^ (δ _) * acc) (td.bG_f a)
    · refine congr_arg (fun F => (List.finRange td.r).foldr F 1) ?_
      funext j acc
      exact congr_arg (fun x => (UniversalEnvelopingAlgebra.ι ℂ x) ^ (δ _) * acc) (td.bG_h j)
  · refine congr_arg (fun F => (List.finRange td.p).foldr F 1) ?_
    funext a acc
    exact congr_arg (fun x => (UniversalEnvelopingAlgebra.ι ℂ x) ^ (δ _) * acc) (td.bG_e a)

lemma td_pbwMon_combine {B : (IsKilling.rootSystem h).Base} (td : TriangularData h B)
    (α : Fin td.p →₀ ℕ) (β : Fin td.r →₀ ℕ) (γ : Fin td.p →₀ ℕ) :
    pbwMon td.bG (tdCombine h td α β γ) = tdFPart h td α * tdHPart h td β * tdEPart h td γ := by
  rw [td_pbwMon_split, (td_split_combine h td α β γ).1, (td_split_combine h td α β γ).2.1,
    (td_split_combine h td α β γ).2.2]

lemma tdEPart_zero {B : (IsKilling.rootSystem h).Base} (td : TriangularData h B) :
    tdEPart h td 0 = 1 := by
  unfold tdEPart
  have haux : ∀ (l : List (Fin td.p)),
      l.foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (td.eVec a)) ^ ((0 : Fin td.p →₀ ℕ) a) * acc) 1 = 1 := by
    intro l; induction l with | nil => rfl | cons _ _ _ => simp
  exact haux (List.finRange td.p)

lemma tdFPart_zero {B : (IsKilling.rootSystem h).Base} (td : TriangularData h B) :
    tdFPart h td 0 = 1 := by
  unfold tdFPart
  have haux : ∀ (l : List (Fin td.p)),
      l.foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (td.fVec a)) ^ ((0 : Fin td.p →₀ ℕ) a) * acc) 1 = 1 := by
    intro l; induction l with | nil => rfl | cons _ _ _ => simp
  exact haux (List.finRange td.p)

noncomputable def vermaIdeal (B : (IsKilling.rootSystem h).Base)
    (td : TriangularData h B) (Λ : Dual ℂ h) : LeftIdeal g where
  toSubmodule := Submodule.span ℂ
    ({y | ∃ (u : UniversalEnvelopingAlgebra ℂ g) (e : g), e ∈ td.nPos ∧ y = u * UniversalEnvelopingAlgebra.ι ℂ e} ∪
     {y | ∃ (u : UniversalEnvelopingAlgebra ℂ g) (x : h),
       y = u * (UniversalEnvelopingAlgebra.ι ℂ (x : g) - algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g) (Λ x))})
  mul_left := fun w y hy => by
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    | mem z hz =>
      rcases hz with ⟨u, e, he, rfl⟩ | ⟨u, x, rfl⟩
      · rw [← mul_assoc]; exact Submodule.subset_span (Or.inl ⟨w * u, e, he, rfl⟩)
      · rw [← mul_assoc]; exact Submodule.subset_span (Or.inr ⟨w * u, x, rfl⟩)

lemma vermaIdeal_one_not_mem
    (h_pbw_li : ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L] {d : ℕ}
      (b : Module.Basis (Fin d) ℂ L), LinearIndependent ℂ (pbwMon b))
    (h_pbw_span : ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L] {d : ℕ}
      (b : Module.Basis (Fin d) ℂ L), Submodule.span ℂ (Set.range (pbwMon b)) = ⊤)
    (B : (IsKilling.rootSystem h).Base)
    (td : TriangularData h B)
    (Λ : Dual ℂ h) :
    (1 : UniversalEnvelopingAlgebra ℂ g) ∉ (vermaIdeal h B td Λ).toSubmodule := by
  classical
  let p := td.p
  let r := td.r
  let d := (p + r) + p
  let U := UniversalEnvelopingAlgebra ℂ g
  let pbwB : Module.Basis (Fin d →₀ ℕ) ℂ U :=
    Module.Basis.mk (h_pbw_li td.bG) (by rw [h_pbw_span td.bG])
  have hpbwB_apply : ∀ δ, pbwB δ = pbwMon td.bG δ :=
    Module.Basis.mk_apply (h_pbw_li td.bG) (by rw [h_pbw_span td.bG])
  let φ_Λ : U →ₗ[ℂ] ℂ :=
    pbwB.constr ℂ fun δ =>
      if tdSplitF h td δ = 0 ∧ tdSplitE h td δ = 0 then
        ∏ j : Fin r, (Λ (IsKilling.coroot (td.eBase j).1.1)) ^ (tdSplitH h td δ j)
      else 0
  have hφ_mon : ∀ α β γ, φ_Λ (tdFPart h td α * tdHPart h td β * tdEPart h td γ) =
      if α = 0 ∧ γ = 0 then ∏ j : Fin r, (Λ (IsKilling.coroot (td.eBase j).1.1)) ^ (β j) else 0 := by
    intro α β γ
    rw [← td_pbwMon_combine h td α β γ, ← hpbwB_apply]
    simp only [φ_Λ, Module.Basis.constr_basis,
      (td_split_combine h td α β γ).1, (td_split_combine h td α β γ).2.1, (td_split_combine h td α β γ).2.2]
  have hφ_one : φ_Λ 1 = 1 := by
    have h0 : tdFPart h td 0 * tdHPart h td 0 * tdEPart h td 0 = 1 := by
      rw [← td_pbwMon_combine h td 0 0 0]
      have hc0 : tdCombine h td 0 0 0 = 0 := by
        ext k
        simp only [tdCombine, Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.coe_zero, Pi.zero_apply]
        split_ifs <;> rfl
      rw [hc0, pbwMon_zero]
    rw [← h0, hφ_mon]; simp
  have hePart_mul_pos : ∀ (γ : Fin p →₀ ℕ) (e : g), e ∈ td.nPos →
      tdEPart h td γ * UniversalEnvelopingAlgebra.ι ℂ e ∈
        Submodule.span ℂ {u : U | ∃ γ' : Fin p →₀ ℕ, γ' ≠ 0 ∧ u = tdEPart h td γ'} := by
    let inclU : UniversalEnvelopingAlgebra ℂ td.nPos →ₐ[ℂ] U := ueaMap td.nPos.incl
    have hincl_mon : ∀ γ' : Fin p →₀ ℕ, inclU (pbwMon td.bPos γ') = tdEPart h td γ' := by
      intro γ'
      unfold pbwMon tdEPart
      have haux : ∀ (l : List (Fin p)),
          inclU (l.foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (td.bPos a)) ^ (γ' a) * acc) 1) =
          l.foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (td.eVec a)) ^ (γ' a) * acc) 1 := by
        intro l
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.foldr_cons, map_mul, map_pow, ih]
          congr 2
          rw [ueaMap_ι, LieSubalgebra.coe_incl, td.bPos_coe]
      exact haux (List.finRange p)
    let ε : UniversalEnvelopingAlgebra ℂ td.nPos →ₐ[ℂ] ℂ := ueaAug td.nPos
    have hε_mon : ∀ γ' : Fin p →₀ ℕ, ε (pbwMon td.bPos γ') = if γ' = 0 then 1 else 0 := by
      intro γ'
      by_cases hγ0 : γ' = 0
      · subst hγ0; rw [if_pos rfl, pbwMon_zero, map_one]
      · rw [if_neg hγ0]
        have hex : ∃ a : Fin p, γ' a ≠ 0 := by
          by_contra hall; push Not at hall; exact hγ0 (Finsupp.ext hall)
        obtain ⟨a₀, ha₀⟩ := hex
        unfold pbwMon
        have haux : ∀ (l : List (Fin p)), a₀ ∈ l →
            ε (l.foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (td.bPos a)) ^ (γ' a) * acc) 1) = 0 := by
          intro l hl
          induction l with
          | nil => simp at hl
          | cons a tl ih =>
            simp only [List.foldr_cons, map_mul, map_pow]
            rcases List.mem_cons.mp hl with rfl | htl
            · have hεa : ε (UniversalEnvelopingAlgebra.ι ℂ (td.bPos a₀)) = 0 := ueaAug_ι td.nPos _
              rw [hεa, zero_pow ha₀, zero_mul]
            · rw [ih htl, mul_zero]
        exact haux (List.finRange p) (List.mem_finRange a₀)
    intro γ e he
    let w : UniversalEnvelopingAlgebra ℂ td.nPos :=
      pbwMon td.bPos γ * UniversalEnvelopingAlgebra.ι ℂ (⟨e, he⟩ : td.nPos)
    have hεw : ε w = 0 := by
      change ueaAug td.nPos (pbwMon td.bPos γ * UniversalEnvelopingAlgebra.ι ℂ (⟨e, he⟩ : td.nPos)) = 0
      rw [map_mul, ueaAug_ι, mul_zero]
    have hw_span : w ∈ Submodule.span ℂ (Set.range (pbwMon td.bPos)) := by
      rw [h_pbw_span td.bPos]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw_span
    obtain ⟨c, hc⟩ := hw_span
    have hc0 : c 0 = 0 := by
      have h1 := congr_arg ε hc
      rw [hεw, Finsupp.sum, map_sum] at h1
      have h2 : ∑ γ' ∈ c.support, ε (c γ' • pbwMon td.bPos γ') = c 0 := by
        by_cases h0 : (0 : Fin p →₀ ℕ) ∈ c.support
        · rw [Finset.sum_eq_single 0]
          · simp [hε_mon]
          · intro γ' _ hγ'; simp [hε_mon, hγ']
          · intro h; exact (h h0).elim
        · rw [Finsupp.notMem_support_iff.mp h0]
          refine Finset.sum_eq_zero fun γ' hγ' => ?_
          have hne : γ' ≠ 0 := fun h => h0 (h ▸ hγ')
          simp [hε_mon, hne]
      rw [h2] at h1; exact h1
    have hincl_w : inclU w = tdEPart h td γ * UniversalEnvelopingAlgebra.ι ℂ e := by
      simp only [w, map_mul, hincl_mon]; congr 1; exact ueaMap_ι td.nPos.incl ⟨e, he⟩
    rw [← hincl_w, ← hc]
    simp only [Finsupp.sum, map_sum, map_smul, hincl_mon]
    refine Submodule.sum_mem _ fun γ' hγ' => ?_
    have hne : γ' ≠ 0 := fun h => (Finsupp.mem_support_iff.mp hγ') (h ▸ hc0)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ', hne, rfl⟩)
  have hhPart_mul : ∀ (β : Fin r →₀ ℕ) (j : Fin r),
      tdHPart h td β * UniversalEnvelopingAlgebra.ι ℂ (td.hVec j) =
        tdHPart h td (β + Finsupp.single j 1) := by
    intro β j
    have hcomm_h : ∀ j₁ j₂ : Fin r,
        UniversalEnvelopingAlgebra.ι ℂ (td.hVec j₁) * UniversalEnvelopingAlgebra.ι ℂ (td.hVec j₂) =
        UniversalEnvelopingAlgebra.ι ℂ (td.hVec j₂) * UniversalEnvelopingAlgebra.ι ℂ (td.hVec j₁) := by
      intro j₁ j₂
      rw [uea_ι_comm]
      have h0 : ⁅td.hVec j₁, td.hVec j₂⁆ = 0 := by
        rw [td.hVec_eq, td.hVec_eq]
        exact congr_arg Subtype.val (trivial_lie_zero _ _ (IsKilling.coroot (td.eBase j₁).1.1)
          (IsKilling.coroot (td.eBase j₂).1.1))
      rw [h0, map_zero, add_zero]
    have hcomm_pow : ∀ (j₁ j₂ : Fin r) (k : ℕ),
        (UniversalEnvelopingAlgebra.ι ℂ (td.hVec j₁)) ^ k * UniversalEnvelopingAlgebra.ι ℂ (td.hVec j₂) =
        UniversalEnvelopingAlgebra.ι ℂ (td.hVec j₂) * (UniversalEnvelopingAlgebra.ι ℂ (td.hVec j₁)) ^ k := by
      intro j₁ j₂ k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hcomm_h, mul_assoc]
    unfold tdHPart
    have haux : ∀ (l : List (Fin r)), l.Nodup →
        (j ∈ l →
          l.foldr (fun k acc => (UniversalEnvelopingAlgebra.ι ℂ (td.hVec k)) ^ (β k) * acc) 1 *
            UniversalEnvelopingAlgebra.ι ℂ (td.hVec j) =
          l.foldr (fun k acc => (UniversalEnvelopingAlgebra.ι ℂ (td.hVec k)) ^ (((β + Finsupp.single j 1) : Fin r →₀ ℕ) k) * acc) 1) ∧
        (j ∉ l →
          l.foldr (fun k acc => (UniversalEnvelopingAlgebra.ι ℂ (td.hVec k)) ^ (β k) * acc) 1 =
          l.foldr (fun k acc => (UniversalEnvelopingAlgebra.ι ℂ (td.hVec k)) ^ (((β + Finsupp.single j 1) : Fin r →₀ ℕ) k) * acc) 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons k tl ih =>
        rw [List.nodup_cons] at hl
        obtain ⟨ih_in, ih_notin⟩ := ih hl.2
        constructor
        · intro hmem
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hmem with rfl | htl
          · have hcomm_tl : ∀ (l' : List (Fin r)),
                l'.foldr (fun k' acc => (UniversalEnvelopingAlgebra.ι ℂ (td.hVec k')) ^ (β k') * acc) 1 *
                  UniversalEnvelopingAlgebra.ι ℂ (td.hVec j) =
                UniversalEnvelopingAlgebra.ι ℂ (td.hVec j) *
                  l'.foldr (fun k' acc => (UniversalEnvelopingAlgebra.ι ℂ (td.hVec k')) ^ (β k') * acc) 1 := by
              intro l'
              induction l' with
              | nil => simp
              | cons k' rest ihr =>
                simp only [List.foldr_cons, mul_assoc, ihr, ← mul_assoc _ (UniversalEnvelopingAlgebra.ι ℂ (td.hVec j)),
                  hcomm_pow]
            rw [mul_assoc, hcomm_tl tl, ← mul_assoc, ← pow_succ, ← ih_notin hl.1]; simp
          · have hne : k ≠ j := fun h => hl.1 (h ▸ htl)
            rw [mul_assoc, ih_in htl]; simp [hne]
        · intro hnot
          simp only [List.foldr_cons]
          have hne : k ≠ j := fun h => hnot (h ▸ List.mem_cons_self)
          have htl : j ∉ tl := fun h => hnot (List.mem_cons_of_mem k h)
          rw [ih_notin htl]; simp [hne]
    exact (haux (List.finRange r) (List.nodup_finRange r)).1 (List.mem_finRange j)
  have hePart_mul_h : ∀ (γ : Fin p →₀ ℕ) (x : h),
      tdEPart h td γ * UniversalEnvelopingAlgebra.ι ℂ (x : g) =
        (UniversalEnvelopingAlgebra.ι ℂ (x : g) -
          algebraMap ℂ U (∑ a : Fin p, (γ a : ℂ) * (td.ePos a).1.1 x)) * tdEPart h td γ := by
    intro γ x
    have he_pow_h : ∀ (a : Fin p) (k : ℕ),
        (UniversalEnvelopingAlgebra.ι ℂ (td.eVec a)) ^ k * UniversalEnvelopingAlgebra.ι ℂ (x : g) =
        (UniversalEnvelopingAlgebra.ι ℂ (x : g) - algebraMap ℂ U ((k : ℂ) * (td.ePos a).1.1 x)) *
          (UniversalEnvelopingAlgebra.ι ℂ (td.eVec a)) ^ k := by
      intro a k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : UniversalEnvelopingAlgebra.ι ℂ (td.eVec a) * UniversalEnvelopingAlgebra.ι ℂ (x : g) =
            (UniversalEnvelopingAlgebra.ι ℂ (x : g) - algebraMap ℂ U ((td.ePos a).1.1 x)) *
              UniversalEnvelopingAlgebra.ι ℂ (td.eVec a) := by
          rw [uea_ι_comm]
          have hbr : ⁅td.eVec a, (x : g)⁆ = -((td.ePos a).1.1 x • td.eVec a) := by
            rw [← lie_skew]
            exact congr_arg Neg.neg (IsKilling.lie_eq_smul_of_mem_rootSpace (td.eVec_mem a) x)
          rw [hbr, map_neg, map_smul, sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
            one_mul, sub_eq_add_neg]
        rw [pow_succ', mul_assoc, ih, ← mul_assoc, mul_sub, hstep]
        have hcomm_alg : UniversalEnvelopingAlgebra.ι ℂ (td.eVec a) *
            algebraMap ℂ U ((k : ℂ) * (td.ePos a).1.1 x) =
            algebraMap ℂ U ((k : ℂ) * (td.ePos a).1.1 x) * UniversalEnvelopingAlgebra.ι ℂ (td.eVec a) :=
          (Algebra.commutes _ _).symm
        rw [hcomm_alg, Nat.cast_add, Nat.cast_one, add_mul, one_mul, map_add]
        simp only [sub_mul, add_mul, mul_assoc]
        abel
    unfold tdEPart
    have haux : ∀ (l : List (Fin p)), l.Nodup →
        l.foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (td.eVec a)) ^ (γ a) * acc) 1 *
          UniversalEnvelopingAlgebra.ι ℂ (x : g) =
        (UniversalEnvelopingAlgebra.ι ℂ (x : g) -
          algebraMap ℂ U (l.foldr (fun a acc => (γ a : ℂ) * (td.ePos a).1.1 x + acc) 0)) *
        l.foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (td.eVec a)) ^ (γ a) * acc) 1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hl
        simp only [List.foldr_cons]
        rw [mul_assoc, ih hl.2, ← mul_assoc, mul_sub, he_pow_h a (γ a)]
        have hcomm_alg : (UniversalEnvelopingAlgebra.ι ℂ (td.eVec a)) ^ (γ a) *
            algebraMap ℂ U (tl.foldr (fun a acc => (γ a : ℂ) * (td.ePos a).1.1 x + acc) 0) =
            algebraMap ℂ U (tl.foldr (fun a acc => (γ a : ℂ) * (td.ePos a).1.1 x + acc) 0) *
              (UniversalEnvelopingAlgebra.ι ℂ (td.eVec a)) ^ (γ a) :=
          (Algebra.commutes _ _).symm
        rw [hcomm_alg, map_add]
        simp only [sub_mul, add_mul, mul_assoc]
        abel
    have hfold_sum : (List.finRange p).foldr (fun a acc => (γ a : ℂ) * (td.ePos a).1.1 x + acc) 0 =
        ∑ a : Fin p, (γ a : ℂ) * (td.ePos a).1.1 x :=
      foldr_add_finRange p (fun a => (γ a : ℂ) * (td.ePos a).1.1 x)
    rw [haux (List.finRange p) (List.nodup_finRange p), hfold_sum]
  have hφ_vanish : ∀ y ∈ (vermaIdeal h B td Λ).toSubmodule, φ_Λ y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | zero => exact map_zero φ_Λ
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c _ _ ha => rw [map_smul, ha, smul_zero]
    | mem z hz =>
      rcases hz with ⟨u, e, he, rfl⟩ | ⟨u, x, rfl⟩
      · have hu_span : u ∈ Submodule.span ℂ (Set.range (pbwMon td.bG)) := by rw [h_pbw_span td.bG]; trivial
        induction hu_span using Submodule.span_induction with
        | zero => simp
        | add _ _ _ _ ha hb => rw [add_mul, map_add, ha, hb, add_zero]
        | smul c _ _ ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]
        | mem w hw =>
          rcases hw with ⟨δ, rfl⟩
          rw [td_pbwMon_split h td δ, mul_assoc]
          have hmem := hePart_mul_pos (tdSplitE h td δ) e he
          generalize heq : tdEPart h td (tdSplitE h td δ) * UniversalEnvelopingAlgebra.ι ℂ e = t at hmem ⊢
          clear heq
          induction hmem using Submodule.span_induction with
          | zero => simp
          | add _ _ _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
          | smul c _ _ ha => rw [mul_smul_comm, map_smul, ha, smul_zero]
          | mem w' hw' =>
            rcases hw' with ⟨γ', hγ'0, rfl⟩
            rw [hφ_mon, if_neg (fun hc => hγ'0 hc.2)]
      · have hx_eq : x = ∑ j : Fin r, (B.toCoweightBasis.repr x (td.eBase j)) • B.toCoweightBasis (td.eBase j) := by
          rw [Fintype.sum_equiv td.eBase _ (fun i => B.toCoweightBasis.repr x i • B.toCoweightBasis i) (fun _ => rfl),
            B.toCoweightBasis.sum_repr]
        have hx_sub : UniversalEnvelopingAlgebra.ι ℂ (x : g) - algebraMap ℂ U (Λ x) =
            ∑ j : Fin r, (B.toCoweightBasis.repr x (td.eBase j)) •
              (UniversalEnvelopingAlgebra.ι ℂ (td.hVec j) - algebraMap ℂ U (Λ (IsKilling.coroot (td.eBase j).1.1))) := by
          have h1 : (x : g) = ∑ j : Fin r, (B.toCoweightBasis.repr x (td.eBase j)) • td.hVec j := by
            simpa [td.hVec_eq, B.toCoweightBasis_apply] using congr_arg Subtype.val hx_eq
          have h2 : Λ x = ∑ j : Fin r, (B.toCoweightBasis.repr x (td.eBase j)) * Λ (IsKilling.coroot (td.eBase j).1.1) := by
            conv_lhs => rw [hx_eq]
            simp [B.toCoweightBasis_apply]
          rw [h1, h2, map_sum, map_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_sub, map_mul, Algebra.smul_def, Algebra.smul_def]
        rw [hx_sub, Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [mul_smul_comm, map_smul]
        suffices φ_Λ (u * (UniversalEnvelopingAlgebra.ι ℂ (td.hVec j) -
            algebraMap ℂ U (Λ (IsKilling.coroot (td.eBase j).1.1)))) = 0 by rw [this, smul_zero]
        have hu_span : u ∈ Submodule.span ℂ (Set.range (pbwMon td.bG)) := by rw [h_pbw_span td.bG]; trivial
        induction hu_span using Submodule.span_induction with
        | zero => simp
        | add _ _ _ _ ha hb => rw [add_mul, map_add, ha, hb, add_zero]
        | smul c _ _ ha => rw [smul_mul_assoc, map_smul, ha, smul_zero]
        | mem w hw =>
          rcases hw with ⟨δ, rfl⟩
          rw [td_pbwMon_split h td δ]
          let α := tdSplitF h td δ
          let β := tdSplitH h td δ
          let γ := tdSplitE h td δ
          let xj : h := IsKilling.coroot (td.eBase j).1.1
          have hxj_eq : td.hVec j = (xj : g) := td.hVec_eq j
          rw [hxj_eq, mul_sub, mul_assoc (tdFPart h td α * tdHPart h td β), hePart_mul_h γ xj]
          have hcomm_c : ∀ c : ℂ, tdFPart h td α * tdHPart h td β * tdEPart h td γ * algebraMap ℂ U c =
              c • (tdFPart h td α * tdHPart h td β * tdEPart h td γ) := fun c => by
            rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
          rw [hcomm_c, sub_mul, mul_sub, ← mul_assoc (tdFPart h td α * tdHPart h td β),
            mul_assoc (tdFPart h td α) (tdHPart h td β), ← hxj_eq, hhPart_mul β j]
          have hcomm_c2 : ∀ c : ℂ, tdFPart h td α * tdHPart h td β * (algebraMap ℂ U c * tdEPart h td γ) =
              c • (tdFPart h td α * tdHPart h td β * tdEPart h td γ) := fun c => by
            rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm]
          rw [hcomm_c2, map_sub, map_sub, map_smul, map_smul, hφ_mon, hφ_mon]
          by_cases hαγ : α = 0 ∧ γ = 0
          · rw [if_pos hαγ, if_pos hαγ, hαγ.2]
            simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
              sub_zero, smul_eq_mul]
            have hprod : ∏ j' : Fin r, (Λ (IsKilling.coroot (td.eBase j').1.1)) ^ (((β + Finsupp.single j 1) : Fin r →₀ ℕ) j') =
                Λ xj * ∏ j' : Fin r, (Λ (IsKilling.coroot (td.eBase j').1.1)) ^ (β j') := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc]
              congr 1
              · simp only [Finsupp.add_apply, Finsupp.single_eq_same, xj, pow_succ']
              · refine Finset.prod_congr rfl fun j' hj' => ?_
                have hne : j' ≠ j := Finset.ne_of_mem_erase hj'
                simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hne), add_zero]
            rw [hprod, sub_self]
          · rw [if_neg hαγ, if_neg hαγ]; simp
  intro h1
  have h2 := hφ_vanish 1 h1
  rw [hφ_one] at h2
  exact one_ne_zero h2

structure VermaData (B : (IsKilling.rootSystem h).Base) (td : TriangularData h B) (Λ : Dual ℂ h) where
  M : Type
  [instAddCommGroup : AddCommGroup M]
  [instModule : Module ℂ M]
  [instLieRingModule : LieRingModule g M]
  [instLieModule : LieModule ℂ g M]
  vΛ : M
  vΛ_ne : vΛ ≠ 0
  vΛ_h : ∀ x : h, ⁅(x : g), vΛ⁆ = Λ x • vΛ
  vΛ_pos : ∀ e ∈ td.nPos, ⁅e, vΛ⁆ = 0
  mkF : (Fin td.p →₀ ℕ) → M
  span_mkF : Submodule.span ℂ (Set.range mkF) = ⊤
  mkF_wt : ∀ α : Fin td.p →₀ ℕ,
    mkF α ∈ LieModule.weightSpace M ((Λ : h → ℂ) - ∑ a : Fin td.p, (α a : ℂ) • ((td.ePos a).1.1 : h → ℂ))
  wt_span : (⨆ χ : h → ℂ, LieModule.weightSpace M χ) = ⊤
  wt_fin : ∀ χ : h → ℂ, FiniteDimensional ℂ (LieModule.weightSpace M χ)
  top_wt : ∀ w ∈ LieModule.weightSpace M (Λ : h → ℂ), ∃ c : ℂ, w = c • vΛ
  vΛ_gen : ∀ N : LieSubmodule ℂ g M, vΛ ∈ N → N = ⊤

instance {B : (IsKilling.rootSystem h).Base} {td : TriangularData h B} {Λ : Dual ℂ h}
    (vd : VermaData h B td Λ) : AddCommGroup vd.M := vd.instAddCommGroup
instance {B : (IsKilling.rootSystem h).Base} {td : TriangularData h B} {Λ : Dual ℂ h}
    (vd : VermaData h B td Λ) : Module ℂ vd.M := vd.instModule
instance {B : (IsKilling.rootSystem h).Base} {td : TriangularData h B} {Λ : Dual ℂ h}
    (vd : VermaData h B td Λ) : LieRingModule g vd.M := vd.instLieRingModule
instance {B : (IsKilling.rootSystem h).Base} {td : TriangularData h B} {Λ : Dual ℂ h}
    (vd : VermaData h B td Λ) : LieModule ℂ g vd.M := vd.instLieModule

lemma exists_vermaData
    (h_pbw_li : ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L] {d : ℕ}
      (b : Module.Basis (Fin d) ℂ L), LinearIndependent ℂ (pbwMon b))
    (h_pbw_span : ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L] {d : ℕ}
      (b : Module.Basis (Fin d) ℂ L), Submodule.span ℂ (Set.range (pbwMon b)) = ⊤)
    (B : (IsKilling.rootSystem h).Base)
    (td : TriangularData h B)
    (Λ : Dual ℂ h) :
    Nonempty (VermaData h B td Λ) := by
  classical
  let P := IsKilling.rootSystem h
  let p := td.p
  let r := td.r
  let U := UniversalEnvelopingAlgebra ℂ g
  let I_Λ : LeftIdeal g := vermaIdeal h B td Λ
  let M := LeftIdealQuot I_Λ
  let vΛ : M := LeftIdealQuot.of 1
  have hvΛ_ne : vΛ ≠ 0 := by
    intro h0
    exact vermaIdeal_one_not_mem h h_pbw_li h_pbw_span B td Λ (LeftIdealQuot.of_eq_zero.mp h0)
  have hvΛ_h : ∀ x : h, ⁅(x : g), vΛ⁆ = Λ x • vΛ := by
    intro x
    change LeftIdealQuot.of (UniversalEnvelopingAlgebra.ι ℂ (x : g) * 1) = Λ x • LeftIdealQuot.of 1
    rw [mul_one, ← LeftIdealQuot.of_smul, ← sub_eq_zero, ← LeftIdealQuot.of_sub, LeftIdealQuot.of_eq_zero]
    have hmem : 1 * (UniversalEnvelopingAlgebra.ι ℂ (x : g) - algebraMap ℂ U (Λ x)) ∈ I_Λ.toSubmodule :=
      Submodule.subset_span (Or.inr ⟨1, x, rfl⟩)
    simpa [Algebra.algebraMap_eq_smul_one] using hmem
  have hvΛ_pos : ∀ e ∈ td.nPos, ⁅e, vΛ⁆ = 0 := by
    intro e he
    change LeftIdealQuot.of (UniversalEnvelopingAlgebra.ι ℂ e * 1) = 0
    rw [mul_one, LeftIdealQuot.of_eq_zero]
    have hmem : 1 * UniversalEnvelopingAlgebra.ι ℂ e ∈ I_Λ.toSubmodule :=
      Submodule.subset_span (Or.inl ⟨1, e, he, rfl⟩)
    simpa using hmem
  let mkF : (Fin p →₀ ℕ) → M := fun α => LeftIdealQuot.of (tdFPart h td α)
  have hmk_hPart : ∀ β : Fin r →₀ ℕ,
      (LeftIdealQuot.of (tdHPart h td β) : M) =
        (∏ j : Fin r, (Λ (IsKilling.coroot (td.eBase j).1.1)) ^ (β j)) • vΛ := by
    intro β
    have haux : ∀ (l : List (Fin r)), l.Nodup →
        (LeftIdealQuot.of (l.foldr (fun j acc => (UniversalEnvelopingAlgebra.ι ℂ (td.hVec j)) ^ (β j) * acc) 1) : M) =
        (l.foldr (fun j acc => (Λ (IsKilling.coroot (td.eBase j).1.1)) ^ (β j) * acc) 1) • vΛ := by
      intro l hl
      induction l with
      | nil => simp [vΛ]
      | cons j tl ih =>
        rw [List.nodup_cons] at hl
        simp only [List.foldr_cons]
        have hpow_mk : ∀ (k : ℕ) (u : U),
            (LeftIdealQuot.of ((UniversalEnvelopingAlgebra.ι ℂ (td.hVec j)) ^ k * u) : M) =
              ((toEnd ℂ g M (td.hVec j)) ^ k) (LeftIdealQuot.of u) := by
          intro k u
          induction k with
          | zero => simp
          | succ k ihk => rw [pow_succ', mul_assoc, pow_succ', Module.End.mul_apply, ← ihk]; rfl
        have hpow_vΛ : ∀ k : ℕ, ((toEnd ℂ g M (td.hVec j)) ^ k) vΛ =
            (Λ (IsKilling.coroot (td.eBase j).1.1)) ^ k • vΛ := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ', Module.End.mul_apply, ihk, map_smul]
            change _ • ⁅td.hVec j, vΛ⁆ = _
            rw [td.hVec_eq, hvΛ_h, smul_smul, pow_succ]
        rw [hpow_mk, ih hl.2, map_smul, hpow_vΛ, smul_smul, mul_comm]
    have hprod : (List.finRange r).foldr (fun j acc => (Λ (IsKilling.coroot (td.eBase j).1.1)) ^ (β j) * acc) 1 =
        ∏ j : Fin r, (Λ (IsKilling.coroot (td.eBase j).1.1)) ^ (β j) :=
      foldr_mul_finRange r (fun j => (Λ (IsKilling.coroot (td.eBase j).1.1)) ^ (β j))
    exact (haux (List.finRange r) (List.nodup_finRange r)).trans (by rw [hprod])
  have hePart_mem_I : ∀ γ : Fin p →₀ ℕ, γ ≠ 0 → tdEPart h td γ ∈ I_Λ.toSubmodule := by
    intro γ hγ
    have hex : ∃ a : Fin p, γ a ≠ 0 := by
      by_contra hall; push Not at hall; exact hγ (Finsupp.ext hall)
    obtain ⟨a₀, ha₀⟩ := hex
    unfold tdEPart
    have haux : ∀ (l : List (Fin p)), (∃ a' ∈ l, γ a' ≠ 0) →
        l.foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (td.eVec a)) ^ (γ a) * acc) 1 ∈ I_Λ.toSubmodule := by
      intro l
      induction l with
      | nil => rintro ⟨_, h, _⟩; simp at h
      | cons b rest ihr =>
        rintro ⟨a', ha', hγa'⟩
        simp only [List.foldr_cons]
        by_cases hrest : ∃ a'' ∈ rest, γ a'' ≠ 0
        · exact I_Λ.mul_left _ (ihr hrest)
        · push Not at hrest
          have hrest1 : rest.foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (td.eVec a)) ^ (γ a) * acc) 1 = 1 := by
            clear ihr hγ ha₀ ha' hγa'
            induction rest with
            | nil => rfl
            | cons c rs ihrs =>
              simp only [List.foldr_cons]
              rw [hrest c List.mem_cons_self, pow_zero, one_mul]
              exact ihrs (fun a'' ha'' => hrest a'' (List.mem_cons_of_mem c ha''))
          rw [hrest1, mul_one]
          have hba' : b = a' := by
            rcases List.mem_cons.mp ha' with rfl | hr
            · rfl
            · exact (hγa' (hrest a' hr)).elim
          subst hba'
          obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hγa'
          rw [hk', pow_succ]
          have he_mem : td.eVec b ∈ td.nPos := by
            rw [← td.bPos_coe b]; exact (td.bPos b).2
          exact Submodule.subset_span (Or.inl ⟨_, td.eVec b, he_mem, rfl⟩)
    exact haux (List.finRange p) ⟨a₀, List.mem_finRange a₀, ha₀⟩
  have hM_span_f : Submodule.span ℂ (Set.range mkF) = ⊤ := by
    rw [eq_top_iff]
    rintro m -
    obtain ⟨u, rfl⟩ := LeftIdealQuot.of_surjective m
    have hu_span : u ∈ Submodule.span ℂ (Set.range (pbwMon td.bG)) := by rw [h_pbw_span td.bG]; trivial
    induction hu_span using Submodule.span_induction with
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => rw [LeftIdealQuot.of_add]; exact add_mem ha hb
    | smul c _ _ ha => rw [LeftIdealQuot.of_smul]; exact Submodule.smul_mem _ c ha
    | mem w hw =>
      rcases hw with ⟨δ, rfl⟩
      rw [td_pbwMon_split h td δ]
      by_cases hγ : tdSplitE h td δ = 0
      · rw [hγ, tdEPart_zero, mul_one]
        have hdiff : tdFPart h td (tdSplitF h td δ) * tdHPart h td (tdSplitH h td δ) -
            (∏ j : Fin r, (Λ (IsKilling.coroot (td.eBase j).1.1)) ^ (tdSplitH h td δ j)) •
              tdFPart h td (tdSplitF h td δ) ∈ I_Λ.toSubmodule := by
          have h1 : tdHPart h td (tdSplitH h td δ) -
              (∏ j : Fin r, (Λ (IsKilling.coroot (td.eBase j).1.1)) ^ (tdSplitH h td δ j)) • (1 : U) ∈
                I_Λ.toSubmodule := by
            rw [← LeftIdealQuot.of_eq_zero, LeftIdealQuot.of_sub, LeftIdealQuot.of_smul,
              hmk_hPart (tdSplitH h td δ), sub_self]
          have h2 := I_Λ.mul_left (tdFPart h td (tdSplitF h td δ)) h1
          rwa [mul_sub, mul_smul_comm, mul_one] at h2
        have hq : (LeftIdealQuot.of (tdFPart h td (tdSplitF h td δ) * tdHPart h td (tdSplitH h td δ)) : M) =
            (∏ j : Fin r, (Λ (IsKilling.coroot (td.eBase j).1.1)) ^ (tdSplitH h td δ j)) •
              mkF (tdSplitF h td δ) := by
          rw [← sub_eq_zero, ← LeftIdealQuot.of_smul, ← LeftIdealQuot.of_sub, LeftIdealQuot.of_eq_zero]
          exact hdiff
        rw [hq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨tdSplitF h td δ, rfl⟩)
      · have hmemI : tdFPart h td (tdSplitF h td δ) * tdHPart h td (tdSplitH h td δ) *
            tdEPart h td (tdSplitE h td δ) ∈ I_Λ.toSubmodule :=
          I_Λ.mul_left _ (hePart_mem_I (tdSplitE h td δ) hγ)
        rw [LeftIdealQuot.of_eq_zero.mpr hmemI]; exact zero_mem _
  let wtOf : (Fin p →₀ ℕ) → (h → ℂ) := fun α =>
    (Λ : h → ℂ) - ∑ a : Fin p, (α a : ℂ) • ((td.ePos a).1.1 : h → ℂ)
  have hmkF_wt : ∀ α : Fin p →₀ ℕ, mkF α ∈ LieModule.weightSpace M (wtOf α) := by
    intro α
    have haux : ∀ (l : List (Fin p)), l.Nodup →
        (LeftIdealQuot.of (l.foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (td.fVec a)) ^ (α a) * acc) 1) : M) ∈
        LieModule.weightSpace M ((Λ : h → ℂ) - l.foldr (fun a acc => (α a : ℂ) • ((td.ePos a).1.1 : h → ℂ) + acc) 0) := by
      intro l hl
      induction l with
      | nil => simp only [List.foldr_nil, sub_zero]; exact (LieModule.mem_weightSpace _ _).mpr hvΛ_h
      | cons a tl ih =>
        rw [List.nodup_cons] at hl
        simp only [List.foldr_cons]
        have hpow_mk : ∀ (k : ℕ) (u : U),
            (LeftIdealQuot.of ((UniversalEnvelopingAlgebra.ι ℂ (td.fVec a)) ^ k * u) : M) =
              ((toEnd ℂ g M (td.fVec a)) ^ k) (LeftIdealQuot.of u) := by
          intro k u
          induction k with
          | zero => simp
          | succ k ihk => rw [pow_succ', mul_assoc, pow_succ', Module.End.mul_apply, ← ihk]; rfl
        rw [hpow_mk]
        have h1 := lie_pow_mem_weightSpace h (td.fVec_mem a) (ih hl.2) (α a)
        convert h1 using 2
        ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hsum_eq : (List.finRange p).foldr (fun a acc => (α a : ℂ) • ((td.ePos a).1.1 : h → ℂ) + acc) 0 =
        ∑ a : Fin p, (α a : ℂ) • ((td.ePos a).1.1 : h → ℂ) :=
      foldr_add_finRange p (fun a => (α a : ℂ) • ((td.ePos a).1.1 : h → ℂ))
    have := haux (List.finRange p) (List.nodup_finRange p)
    rwa [hsum_eq] at this
  have hwtOf_ht : ∀ α : Fin p →₀ ℕ,
      (∑ a : Fin p, (α a : ℂ) • (P.root (td.ePos a).1)) = 0 → α = 0 := by
    intro α h0
    have hht := congr_arg td.htC h0
    rw [map_zero, map_sum] at hht
    have hnat : ∑ a : Fin p, α a * (B.height (td.ePos a).1).toNat = 0 := by
      have hc : ((∑ a : Fin p, α a * (B.height (td.ePos a).1).toNat : ℕ) : ℂ) = 0 := by
        rw [Nat.cast_sum, ← hht]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, td.htC_root, smul_eq_mul, Nat.cast_mul]
        congr 1
        have hpos_ht : 0 < B.height (td.ePos a).1 := (td.ePos a).2
        exact_mod_cast Int.toNat_of_nonneg (le_of_lt hpos_ht)
      exact Nat.cast_injective (hc.trans Nat.cast_zero.symm)
    ext a
    have hterm := Finset.sum_eq_zero_iff.mp hnat a (Finset.mem_univ a)
    have hpos_ht : 0 < (B.height (td.ePos a).1).toNat := by
      have := (td.ePos a).2; change 0 < B.height (td.ePos a).1 at this; omega
    exact (mul_eq_zero.mp hterm).resolve_right hpos_ht.ne'
  have hM_wt_span : (⨆ χ : h → ℂ, LieModule.weightSpace M χ) = ⊤ := by
    rw [eq_top_iff, ← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.top_toSubmodule,
      ← hM_span_f, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    exact LieSubmodule.mem_iSup_of_mem (wtOf α) (hmkF_wt α)
  have hM_wt_fin : ∀ χ : h → ℂ, FiniteDimensional ℂ (LieModule.weightSpace M χ) := by
    intro χ
    by_cases hχ_ex : ∃ α₀ : Fin p →₀ ℕ, wtOf α₀ = χ
    · obtain ⟨α₀, rfl⟩ := hχ_ex
      let N : ℕ := ∑ a : Fin p, α₀ a * (B.height (td.ePos a).1).toNat
      let Sfin : Set (Fin p →₀ ℕ) := {α | ∀ a : Fin p, α a ≤ N}
      have hSfin_finite : Sfin.Finite := by
        let fMap : (Fin p → Fin (N + 1)) → (Fin p →₀ ℕ) :=
          fun f => Finsupp.equivFunOnFinite.symm (fun a => (f a).val)
        refine (Set.finite_range fMap).subset fun α hα => ?_
        refine ⟨fun a => ⟨α a, Nat.lt_succ_of_le (hα a)⟩, ?_⟩
        ext a; simp [fMap]
      have hle : (LieModule.weightSpace M (wtOf α₀)).toSubmodule ≤ Submodule.span ℂ (mkF '' Sfin) := by
        intro w hw
        have hw_sp : w ∈ Submodule.span ℂ (Set.range mkF) := by rw [hM_span_f]; trivial
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw_sp
        obtain ⟨c, hc⟩ := hw_sp
        let s1 := c.support.filter (fun α => wtOf α = wtOf α₀)
        let s2 := c.support.filter (fun α => wtOf α ≠ wtOf α₀)
        have hsplit_w : w = (∑ α ∈ s1, c α • mkF α) + (∑ α ∈ s2, c α • mkF α) := by
          rw [← hc, Finsupp.sum]
          exact (Finset.sum_filter_add_sum_filter_not c.support (fun α => wtOf α = wtOf α₀) _).symm
        have h1_mem : (∑ α ∈ s1, c α • mkF α) ∈ LieModule.weightSpace M (wtOf α₀) :=
          Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ ((Finset.mem_filter.mp hα).2 ▸ hmkF_wt α)
        have h2_mem : (∑ α ∈ s2, c α • mkF α) ∈
            ⨆ (χ' : h → ℂ) (_ : χ' ≠ wtOf α₀), LieModule.weightSpace M χ' :=
          Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _
            (LieSubmodule.mem_iSup_of_mem (wtOf α) (LieSubmodule.mem_iSup_of_mem (Finset.mem_filter.mp hα).2 (hmkF_wt α)))
        have h2_zero : (∑ α ∈ s2, c α • mkF α) = 0 := by
          have hdisj := (LieModule.iSupIndep_genWeightSpace ℂ h M) (wtOf α₀)
          have hle_wt : ∀ χ', LieModule.weightSpace M χ' ≤ LieModule.genWeightSpace M χ' :=
            LieModule.weightSpace_le_genWeightSpace (R := ℂ) (L := h) M
          have hbot : (∑ α ∈ s2, c α • mkF α) ∈
              LieModule.genWeightSpace M (wtOf α₀) ⊓
              ⨆ (χ' : h → ℂ) (_ : χ' ≠ wtOf α₀), LieModule.genWeightSpace M χ' :=
            ⟨hle_wt _ (by rw [eq_sub_of_add_eq' hsplit_w.symm]; exact sub_mem hw h1_mem),
             (iSup₂_mono fun χ' _ => hle_wt χ') h2_mem⟩
          rwa [hdisj.eq_bot, LieSubmodule.mem_bot] at hbot
        rw [hsplit_w, h2_zero, add_zero]
        refine Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ ?_
        refine Submodule.subset_span ⟨α, ?_, rfl⟩
        have hwt_eq : wtOf α = wtOf α₀ := (Finset.mem_filter.mp hα).2
        have hsum_lin : (∑ a : Fin p, (α a : ℂ) • P.root (td.ePos a).1) =
            ∑ a : Fin p, (α₀ a : ℂ) • P.root (td.ePos a).1 := by
          ext x; have := congr_fun hwt_eq x; simp only [wtOf, Pi.sub_apply] at this
          simpa [P] using sub_right_inj.mp this
        have hht_eq := congr_arg td.htC hsum_lin
        have hnat_eq : ∑ a : Fin p, α a * (B.height (td.ePos a).1).toNat = N := by
          have hc' : ((∑ a : Fin p, α a * (B.height (td.ePos a).1).toNat : ℕ) : ℂ) = (N : ℂ) := by
            simp only [N, Nat.cast_sum, Nat.cast_mul]
            simp only [map_sum, map_smul, smul_eq_mul] at hht_eq
            change (∑ a : Fin p, (α a : ℂ) * td.htC ((IsKilling.rootSystem h).root (td.ePos a).1)) =
              ∑ a : Fin p, (α₀ a : ℂ) * td.htC ((IsKilling.rootSystem h).root (td.ePos a).1) at hht_eq
            simp_rw [td.htC_root] at hht_eq
            have hconv : ∀ (β : Fin p →₀ ℕ),
                (∑ a : Fin p, (β a : ℂ) * ((B.height (td.ePos a).1).toNat : ℂ)) =
                ∑ a : Fin p, (β a : ℂ) * (B.height (td.ePos a).1 : ℂ) := fun β =>
              Finset.sum_congr rfl fun a _ => by
                congr 1; have hpos_ht : 0 < B.height (td.ePos a).1 := (td.ePos a).2
                exact_mod_cast Int.toNat_of_nonneg (le_of_lt hpos_ht)
            rw [hconv α, hconv α₀, hht_eq]
          exact Nat.cast_injective hc'
        intro a
        have hpos_ht : 1 ≤ (B.height (td.ePos a).1).toNat := by
          have := (td.ePos a).2; change 0 < B.height (td.ePos a).1 at this; omega
        calc α a ≤ α a * (B.height (td.ePos a).1).toNat := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ ∑ a' : Fin p, α a' * (B.height (td.ePos a').1).toNat :=
            Finset.single_le_sum (f := fun a' : Fin p => α a' * (B.height (td.ePos a').1).toNat)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          _ = N := hnat_eq
      have : FiniteDimensional ℂ (Submodule.span ℂ (mkF '' Sfin)) :=
        FiniteDimensional.span_of_finite ℂ (hSfin_finite.image mkF)
      exact Submodule.finiteDimensional_of_le hle
    · push Not at hχ_ex
      have hbot : LieModule.weightSpace M χ = ⊥ := by
        rw [eq_bot_iff]
        intro w hw
        have hw_sp : w ∈ Submodule.span ℂ (Set.range mkF) := by rw [hM_span_f]; trivial
        have hmem2 : w ∈ ⨆ (χ' : h → ℂ) (_ : χ' ≠ χ), LieModule.weightSpace M χ' := by
          clear hw
          induction hw_sp using Submodule.span_induction with
          | zero => exact zero_mem _
          | add _ _ _ _ ha hb => exact add_mem ha hb
          | smul c _ _ ha => exact Submodule.smul_mem _ c ha
          | mem z hz =>
            rcases hz with ⟨α, rfl⟩
            exact LieSubmodule.mem_iSup_of_mem (wtOf α)
              (LieSubmodule.mem_iSup_of_mem (hχ_ex α) (hmkF_wt α))
        have hdisj := (LieModule.iSupIndep_genWeightSpace ℂ h M) χ
        have hle_wt : ∀ χ', LieModule.weightSpace M χ' ≤ LieModule.genWeightSpace M χ' :=
          LieModule.weightSpace_le_genWeightSpace (R := ℂ) (L := h) M
        have h0 : w ∈ LieModule.genWeightSpace M χ ⊓
            ⨆ (χ' : h → ℂ) (_ : χ' ≠ χ), LieModule.genWeightSpace M χ' :=
          ⟨hle_wt χ hw, (iSup₂_mono fun χ' _ => hle_wt χ') hmem2⟩
        rwa [hdisj.eq_bot] at h0
      have hle_bot : LieModule.weightSpace M χ ≤ ⊥ := hbot.le
      have : Subsingleton (LieModule.weightSpace M χ) := ⟨fun a b => Subtype.ext (by
        have ha : (a : M) = 0 := by have h := hle_bot a.2; rwa [LieSubmodule.mem_bot] at h
        have hb : (b : M) = 0 := by have h := hle_bot b.2; rwa [LieSubmodule.mem_bot] at h
        rw [ha, hb])⟩
      infer_instance
  have hM_top_wt : ∀ w ∈ LieModule.weightSpace M (Λ : h → ℂ), ∃ c : ℂ, w = c • vΛ := by
    intro w hw
    have hw_sp : w ∈ Submodule.span ℂ (Set.range mkF) := by rw [hM_span_f]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw_sp
    obtain ⟨c, hc⟩ := hw_sp
    have hmk0 : mkF 0 = vΛ := by simp only [mkF, vΛ, tdFPart_zero]
    have hdiff : w - c 0 • vΛ ∈ LieModule.genWeightSpace M (Λ : h → ℂ) ⊓
        ⨆ (χ' : h → ℂ) (_ : χ' ≠ (Λ : h → ℂ)), LieModule.genWeightSpace M χ' := by
      refine ⟨sub_mem (LieModule.weightSpace_le_genWeightSpace M _ hw)
        (Submodule.smul_mem _ _ (LieModule.weightSpace_le_genWeightSpace M _
          ((LieModule.mem_weightSpace _ _).mpr hvΛ_h))), ?_⟩
      have hsum : w - c 0 • vΛ = ∑ α ∈ c.support.erase 0, c α • mkF α := by
        rw [← hc, Finsupp.sum]
        by_cases h0 : (0 : Fin p →₀ ℕ) ∈ c.support
        · rw [← Finset.add_sum_erase _ _ h0, hmk0, add_sub_cancel_left]
        · rw [Finsupp.notMem_support_iff.mp h0, zero_smul, sub_zero, Finset.erase_eq_of_notMem h0]
      rw [hsum]
      refine Submodule.sum_mem _ fun α hα => Submodule.smul_mem _ _ ?_
      have hne0 : α ≠ 0 := Finset.ne_of_mem_erase hα
      have hwt_ne : wtOf α ≠ (Λ : h → ℂ) := by
        intro heq; apply hne0; apply hwtOf_ht α
        ext x
        have h1 := congr_fun heq x
        simp only [wtOf, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        have h2 : ∑ a : Fin p, (α a : ℂ) * (td.ePos a).1.1 x = 0 := by linear_combination -h1
        simpa [P] using h2
      exact LieSubmodule.mem_iSup_of_mem (wtOf α)
        (LieSubmodule.mem_iSup_of_mem hwt_ne (LieModule.weightSpace_le_genWeightSpace M _ (hmkF_wt α)))
    have hdisj := (LieModule.iSupIndep_genWeightSpace ℂ h M) (Λ : h → ℂ)
    rw [hdisj.eq_bot, LieSubmodule.mem_bot] at hdiff
    exact ⟨c 0, sub_eq_zero.mp hdiff⟩
  have hvΛ_gen_M : ∀ N : LieSubmodule ℂ g M, vΛ ∈ N → N = ⊤ := by
    intro N hvN
    rw [eq_top_iff]
    rintro m -
    have hm : m ∈ Submodule.span ℂ (Set.range mkF) := by rw [hM_span_f]; trivial
    induction hm using Submodule.span_induction with
    | zero => exact zero_mem N
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul c _ _ ha => exact Submodule.smul_mem N.toSubmodule c ha
    | mem z hz =>
      rcases hz with ⟨α, rfl⟩
      unfold mkF tdFPart
      have haux : ∀ (l : List (Fin p)),
          (LeftIdealQuot.of (l.foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (td.fVec a)) ^ (α a) * acc) 1) : M) ∈ N := by
        intro l
        induction l with
        | nil => exact hvN
        | cons a tl ih =>
          simp only [List.foldr_cons]
          have hpow : ∀ (k : ℕ) (u : U), (LeftIdealQuot.of u : M) ∈ N →
              (LeftIdealQuot.of ((UniversalEnvelopingAlgebra.ι ℂ (td.fVec a)) ^ k * u) : M) ∈ N := by
            intro k u hu
            induction k with
            | zero => simpa using hu
            | succ k ihk => rw [pow_succ', mul_assoc]; exact N.lie_mem (x := td.fVec a) ihk
          exact hpow (α a) _ ih
      exact haux (List.finRange p)
  exact ⟨{
    M := M
    instAddCommGroup := inferInstance
    instModule := inferInstance
    instLieRingModule := inferInstance
    instLieModule := inferInstance
    vΛ := vΛ
    vΛ_ne := hvΛ_ne
    vΛ_h := hvΛ_h
    vΛ_pos := hvΛ_pos
    mkF := mkF
    span_mkF := hM_span_f
    mkF_wt := hmkF_wt
    wt_span := hM_wt_span
    wt_fin := hM_wt_fin
    top_wt := hM_top_wt
    vΛ_gen := hvΛ_gen_M
  }⟩

lemma exists_irredHWModule
    (h_pbw_li : ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L] {d : ℕ}
      (b : Module.Basis (Fin d) ℂ L), LinearIndependent ℂ (pbwMon b))
    (h_pbw_span : ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L] {d : ℕ}
      (b : Module.Basis (Fin d) ℂ L), Submodule.span ℂ (Set.range (pbwMon b)) = ⊤)
    (B : (IsKilling.rootSystem h).Base)
    (td : TriangularData h B)
    (Λ : Dual ℂ h) :
    Nonempty (IrredHWModule h B Λ) := by
  classical
  obtain ⟨vd⟩ := exists_vermaData h h_pbw_li h_pbw_span B td Λ
  let P := IsKilling.rootSystem h
  let p := td.p
  let r := td.r
  let U := UniversalEnvelopingAlgebra ℂ g
  let wtOf : (Fin p →₀ ℕ) → (h → ℂ) := fun α =>
    (Λ : h → ℂ) - ∑ a : Fin p, (α a : ℂ) • ((td.ePos a).1.1 : h → ℂ)
  let propSubs : Set (LieSubmodule ℂ g vd.M) := {N | N ≠ ⊤}
  let Jmax : LieSubmodule ℂ g vd.M := sSup propSubs
  have hvΛ_not_Jmax : vd.vΛ ∉ Jmax := by
    have hJ_le : Jmax.toSubmodule ≤
        (⨆ (χ : h → ℂ) (_ : χ ≠ (Λ : h → ℂ)), LieModule.weightSpace vd.M χ).toSubmodule := by
      have hle_all : ∀ N ∈ propSubs,
          N.toSubmodule ≤ (⨆ (χ : h → ℂ) (_ : χ ≠ (Λ : h → ℂ)), LieModule.weightSpace vd.M χ).toSubmodule := by
        intro N hN
        change (N.restr h).toSubmodule ≤ _
        rw [LieSubmodule.toSubmodule_le_toSubmodule, lieSubmodule_eq_iSup_inf_weightSpace vd.wt_span (N.restr h)]
        refine iSup_le fun χ => ?_
        by_cases hχ : χ = (Λ : h → ℂ)
        · subst hχ
          have hbot : (N.restr h) ⊓ LieModule.weightSpace vd.M (Λ : h → ℂ) = ⊥ := by
            rw [eq_bot_iff]
            intro w ⟨hwN, hwΛ⟩
            obtain ⟨c, rfl⟩ := vd.top_wt w hwΛ
            by_cases hc : c = 0
            · rw [hc, zero_smul]; exact zero_mem _
            · exfalso
              have hvN : vd.vΛ ∈ N := by
                have h1 := Submodule.smul_mem N.toSubmodule c⁻¹ hwN
                rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
              exact hN (vd.vΛ_gen N hvN)
          rw [hbot]; exact bot_le
        · exact le_trans inf_le_right (le_iSup₂_of_le χ hχ le_rfl)
      change (sSup propSubs).toSubmodule ≤ _
      rw [LieSubmodule.sSup_toSubmodule]
      exact sSup_le fun S hS => by rcases hS with ⟨N, hN, rfl⟩; exact hle_all N hN
    intro hvJ
    have hmem1 : vd.vΛ ∈ LieModule.genWeightSpace vd.M (Λ : h → ℂ) :=
      LieModule.weightSpace_le_genWeightSpace vd.M _ ((LieModule.mem_weightSpace _ _).mpr vd.vΛ_h)
    have hmem2 : vd.vΛ ∈ ⨆ (χ : h → ℂ) (_ : χ ≠ (Λ : h → ℂ)), LieModule.genWeightSpace vd.M χ :=
      (iSup₂_mono fun χ _ => LieModule.weightSpace_le_genWeightSpace vd.M χ) (hJ_le hvJ)
    have hdisj := (LieModule.iSupIndep_genWeightSpace ℂ h vd.M) (Λ : h → ℂ)
    have h0 : vd.vΛ ∈ LieModule.genWeightSpace vd.M (Λ : h → ℂ) ⊓
        ⨆ (χ : h → ℂ) (_ : χ ≠ (Λ : h → ℂ)), LieModule.genWeightSpace vd.M χ := ⟨hmem1, hmem2⟩
    rw [hdisj.eq_bot, LieSubmodule.mem_bot] at h0
    exact vd.vΛ_ne h0
  let L := vd.M ⧸ Jmax
  let qL : vd.M →ₗ⁅ℂ, g⁆ L := LieSubmodule.Quotient.mk' Jmax
  have hqL_zero : ∀ x : vd.M, qL x = 0 ↔ x ∈ Jmax := fun x =>
    ⟨fun h => by have h1 : x ∈ qL.ker := h; rwa [LieSubmodule.Quotient.mk'_ker] at h1,
     fun hx => by rw [← LieSubmodule.Quotient.mk'_ker Jmax] at hx; exact hx⟩
  let v₀ : L := qL vd.vΛ
  have hv₀_ne : v₀ ≠ 0 := fun h0 => hvΛ_not_Jmax ((hqL_zero vd.vΛ).mp h0)
  have : Nontrivial L := nontrivial_of_ne v₀ 0 hv₀_ne
  have hL_irred : LieModule.IsIrreducible ℂ g L := by
    refine LieModule.IsIrreducible.mk fun Q hQbot => ?_
    let K : LieSubmodule ℂ g vd.M := Q.comap qL
    have hJK : Jmax < K := by
      refine lt_of_le_of_ne ?_ ?_
      · intro x hx
        change qL x ∈ Q
        rw [(hqL_zero x).mpr hx]; exact zero_mem Q
      · intro heq
        apply hQbot
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' Jmax y
        have hxK : x ∈ K := hy
        rw [← heq] at hxK
        rw [(hqL_zero x).mpr hxK]; exact zero_mem _
    have hK_top : K = ⊤ := by by_contra hK_ne; exact (not_le_of_gt hJK) (le_sSup hK_ne)
    rw [eq_top_iff]
    rintro y -
    obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' Jmax y
    exact show x ∈ K by rw [hK_top]; trivial
  have hv₀_h : ∀ x : h, ⁅(x : g), v₀⁆ = Λ x • v₀ := fun x => by
    change ⁅(x : g), qL vd.vΛ⁆ = Λ x • qL vd.vΛ
    rw [← qL.map_lie, vd.vΛ_h, map_smul]
  have hv₀_pos : ∀ e ∈ td.nPos, ⁅e, v₀⁆ = 0 := fun e he => by
    change ⁅e, qL vd.vΛ⁆ = 0
    rw [← qL.map_lie, vd.vΛ_pos e he, map_zero]
  have hqL_wt_surj : ∀ (χ : h → ℂ) (w : L), w ∈ LieModule.weightSpace L χ →
      ∃ m ∈ LieModule.weightSpace vd.M χ, qL m = w := by
    intro χ w hw
    obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' Jmax w
    have hm_top : m ∈ ⨆ χ' : h → ℂ, (LieModule.weightSpace vd.M χ').toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule, vd.wt_span]; trivial
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hm_top
    obtain ⟨f, hf_mem, rfl⟩ := hm_top
    refine ⟨f χ, hf_mem χ, ?_⟩
    have hq_wt : ∀ χ', qL (f χ') ∈ LieModule.weightSpace L χ' := fun χ' => by
      rw [LieModule.mem_weightSpace]; intro x
      change ⁅(x : g), qL (f χ')⁆ = χ' x • qL (f χ')
      have h1 : ⁅(x : g), f χ'⁆ = χ' x • f χ' := (LieModule.mem_weightSpace χ' (f χ')).mp (hf_mem χ') x
      rw [← qL.map_lie, h1, map_smul]
    have hdiff : qL (f χ) - qL (∑ χ' ∈ f.support, f χ') ∈
        LieModule.genWeightSpace L χ ⊓
        ⨆ (χ' : h → ℂ) (_ : χ' ≠ χ), LieModule.genWeightSpace L χ' := by
      refine ⟨sub_mem (LieModule.weightSpace_le_genWeightSpace L _ (hq_wt χ))
        (LieModule.weightSpace_le_genWeightSpace L _ hw), ?_⟩
      rw [map_sum]
      have hsum : qL (f χ) - ∑ χ' ∈ f.support, qL (f χ') =
          -(∑ χ' ∈ f.support.erase χ, qL (f χ')) := by
        by_cases hχs : χ ∈ f.support
        · rw [← Finset.add_sum_erase _ _ hχs]; abel
        · rw [Finsupp.notMem_support_iff.mp hχs, map_zero, zero_sub, Finset.erase_eq_of_notMem hχs]
      rw [hsum]
      refine neg_mem (Submodule.sum_mem _ fun χ' hχ' => ?_)
      exact LieSubmodule.mem_iSup_of_mem χ'
        (LieSubmodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hχ')
          (LieModule.weightSpace_le_genWeightSpace L _ (hq_wt χ')))
    have hdisj := (LieModule.iSupIndep_genWeightSpace ℂ h L) χ
    rw [hdisj.eq_bot, LieSubmodule.mem_bot] at hdiff
    exact sub_eq_zero.mp hdiff
  have hL_wt_fin : ∀ χ : h → ℂ, FiniteDimensional ℂ (LieModule.weightSpace L χ) := by
    intro χ
    let mapWt : LieModule.weightSpace vd.M χ →ₗ[ℂ] LieModule.weightSpace L χ :=
      { toFun := fun m => ⟨qL m.1, by
          rw [LieModule.mem_weightSpace]; intro x
          change ⁅(x : g), qL m.1⁆ = χ x • qL m.1
          have h1 : ⁅(x : g), m.1⁆ = χ x • m.1 := (LieModule.mem_weightSpace χ m.1).mp m.2 x
          rw [← qL.map_lie, h1, map_smul]⟩
        map_add' := fun a b => Subtype.ext (map_add qL a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul qL c a.1) }
    have hsurj : Function.Surjective mapWt := fun ⟨w, hw⟩ => by
      obtain ⟨m, hm, hqm⟩ := hqL_wt_surj χ w hw
      exact ⟨⟨m, hm⟩, Subtype.ext hqm⟩
    have : FiniteDimensional ℂ (LieModule.weightSpace vd.M χ) := vd.wt_fin χ
    exact Module.Finite.of_surjective mapWt hsurj
  have hL_wt_span : (⨆ χ : h → ℂ, LieModule.weightSpace L χ) = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' Jmax y
    have hm : m ∈ ⨆ χ : h → ℂ, (LieModule.weightSpace vd.M χ).toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule, vd.wt_span]; trivial
    induction hm using Submodule.iSup_induction' with
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mem χ x hx =>
      refine LieSubmodule.mem_iSup_of_mem χ ?_
      rw [LieModule.mem_weightSpace]; intro u
      change ⁅(u : g), qL x⁆ = χ u • qL x
      have h1 : ⁅(u : g), x⁆ = χ u • x := (LieModule.mem_weightSpace χ x).mp hx u
      rw [← qL.map_lie, h1, map_smul]
  have hL_top_wt : ∀ w : L, (∀ x : h, ⁅(x : g), w⁆ = Λ x • w) → ∃ c : ℂ, w = c • v₀ := by
    intro w hw
    obtain ⟨m, hm, rfl⟩ := hqL_wt_surj (Λ : h → ℂ) w ((LieModule.mem_weightSpace _ _).mpr hw)
    obtain ⟨c, rfl⟩ := vd.top_wt m hm
    exact ⟨c, map_smul qL c vd.vΛ⟩
  have hL_weights_le : ∀ χ : h → ℂ, LieModule.weightSpace L χ ≠ ⊥ →
      ∃ k : h.root → ℕ, χ = (Λ : h → ℂ) - ∑ i ∈ B.support, (k i : ℂ) • (i.1 : h → ℂ) := by
    intro χ hne
    have hex : ∃ w : L, w ∈ LieModule.weightSpace L χ ∧ w ≠ 0 := by
      by_contra h0; push Not at h0; exact hne (eq_bot_iff.mpr fun w hw => h0 w hw)
    obtain ⟨w, hw, hw0⟩ := hex
    obtain ⟨m, hm, rfl⟩ := hqL_wt_surj χ w hw
    have hm0 : m ≠ 0 := fun h => hw0 (by rw [h, map_zero])
    have hχ_ex : ∃ α : Fin p →₀ ℕ, wtOf α = χ := by
      by_contra hnone; push Not at hnone
      have hm_sp : m ∈ Submodule.span ℂ (Set.range vd.mkF) := by rw [vd.span_mkF]; trivial
      have hmem2 : m ∈ ⨆ (χ' : h → ℂ) (_ : χ' ≠ χ), LieModule.genWeightSpace vd.M χ' := by
        clear hm hm0 hw hw0
        induction hm_sp using Submodule.span_induction with
        | zero => exact zero_mem _
        | add _ _ _ _ ha hb => exact add_mem ha hb
        | smul c _ _ ha => exact Submodule.smul_mem _ c ha
        | mem z hz =>
          rcases hz with ⟨α, rfl⟩
          exact LieSubmodule.mem_iSup_of_mem (wtOf α)
            (LieSubmodule.mem_iSup_of_mem (hnone α) (LieModule.weightSpace_le_genWeightSpace vd.M _ (vd.mkF_wt α)))
      have hdisj := (LieModule.iSupIndep_genWeightSpace ℂ h vd.M) χ
      have h0 : m ∈ LieModule.genWeightSpace vd.M χ ⊓
          ⨆ (χ' : h → ℂ) (_ : χ' ≠ χ), LieModule.genWeightSpace vd.M χ' :=
        ⟨LieModule.weightSpace_le_genWeightSpace vd.M _ hm, hmem2⟩
      rw [hdisj.eq_bot, LieSubmodule.mem_bot] at h0; exact hm0 h0
    obtain ⟨α, rfl⟩ := hχ_ex
    have hpos_nat : ∀ a : Fin p, ∃ f : h.root → ℕ,
        P.root (td.ePos a).1 = ∑ i ∈ B.support, (f i : ℂ) • P.root i := by
      intro a
      obtain ⟨f, _, hf | hf⟩ := B.exists_root_eq_sum_nat_or_neg (td.ePos a).1
      · exact ⟨f, by simpa only [Nat.cast_smul_eq_nsmul] using hf⟩
      · exfalso
        have h1 : B.height (td.ePos a).1 = ∑ i ∈ B.support, -(f i : ℤ) :=
          B.height_eq_sum (by simpa [neg_smul, Finset.sum_neg_distrib] using hf)
        have hpos_ht : 0 < B.height (td.ePos a).1 := (td.ePos a).2
        have hnonpos : ∑ i ∈ B.support, -(f i : ℤ) ≤ 0 := Finset.sum_nonpos fun i _ => by omega
        omega
    choose coeff hcoeff using hpos_nat
    refine ⟨fun i => ∑ a : Fin p, α a * coeff a i, ?_⟩
    ext x
    simp only [wtOf, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    have hsum : ∑ a : Fin p, (α a : ℂ) * ((td.ePos a).1.1 x) =
        ∑ a : Fin p, ∑ i ∈ B.support, ((α a : ℂ) * (coeff a i : ℂ)) * (i.1 x) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hx := LinearMap.congr_fun (hcoeff a) x
      simp only [P, IsKilling.rootSystem_root_apply, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.smul_apply, smul_eq_mul] at hx
      have hx' : (td.ePos a).1.1 x = ∑ i ∈ B.support, (coeff a i : ℂ) * i.1 x := hx
      rw [hx', Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Nat.cast_mul]
  have hhw_eq_zero_of_ne : ∀ (μ : h → ℂ) (w : L),
      w ∈ LieModule.weightSpace L μ →
      (∀ α : h.root, B.IsPos α → ∀ e ∈ rootSpace h (α.1 : h → ℂ), ⁅e, w⁆ = 0) →
      μ ≠ (Λ : h → ℂ) → w = 0 := by
    intro μ w hw_wt hw_pos' hμ_ne
    have hw_pos : ∀ e ∈ td.nPos, ⁅e, w⁆ = 0 := by
      intro e he
      have he' : e ∈ td.nPos.toSubmodule := he
      rw [td.nPos_eq] at he'
      clear he
      induction he' using Submodule.iSup_induction' with
      | zero => exact zero_lie w
      | add _ _ _ _ ha hb => rw [add_lie, ha, hb, add_zero]
      | mem α u hu =>
        by_cases hα : B.IsPos α
        · simp only [hα, iSup_pos] at hu; exact hw_pos' α hα u hu
        · simp only [hα, iSup_false, Submodule.mem_bot] at hu; rw [hu, zero_lie]
    let actU : U →ₐ[ℂ] Module.End ℂ L := ueaToEnd g L
    let Ssub : Submodule ℂ L := LinearMap.range ((LinearMap.applyₗ w).comp actU.toLinearMap)
    let S : LieSubmodule ℂ g L :=
      { toSubmodule := Ssub
        lie_mem := fun {x z} hz => by
          rcases hz with ⟨u, rfl⟩
          refine ⟨UniversalEnvelopingAlgebra.ι ℂ x * u, ?_⟩
          simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
            map_mul, Module.End.mul_apply]
          change ueaToEnd g L (UniversalEnvelopingAlgebra.ι ℂ x) (actU u w) = _
          rw [ueaToEnd_ι]; rfl }
    have hwS : w ∈ S := ⟨1, by simp [actU]⟩
    have hact_ePart : ∀ (γ : Fin p →₀ ℕ), γ ≠ 0 → actU (tdEPart h td γ) w = 0 := by
      intro γ hγ
      have hex : ∃ a : Fin p, γ a ≠ 0 := by
        by_contra hall; push Not at hall; exact hγ (Finsupp.ext hall)
      obtain ⟨a₀, ha₀⟩ := hex
      unfold tdEPart
      have haux : ∀ (l : List (Fin p)), (∃ a ∈ l, γ a ≠ 0) →
          actU (l.foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (td.eVec a)) ^ (γ a) * acc) 1) w = 0 := by
        intro l
        induction l with
        | nil => rintro ⟨_, h, _⟩; simp at h
        | cons a tl ih =>
          rintro ⟨a', ha', hγa'⟩
          simp only [List.foldr_cons, map_mul, Module.End.mul_apply]
          by_cases htl : ∃ a'' ∈ tl, γ a'' ≠ 0
          · rw [ih htl, map_zero]
          · push Not at htl
            have htl1 : tl.foldr (fun a'' acc => (UniversalEnvelopingAlgebra.ι ℂ (td.eVec a'')) ^ (γ a'') * acc) 1 = 1 := by
              clear ih hγ ha₀ ha' hγa'
              induction tl with
              | nil => rfl
              | cons c rs ihrs =>
                simp only [List.foldr_cons]
                rw [htl c List.mem_cons_self, pow_zero, one_mul]
                exact ihrs (fun a'' ha'' => htl a'' (List.mem_cons_of_mem c ha''))
            rw [htl1, map_one, Module.End.one_apply]
            have haeq : a = a' := by
              rcases List.mem_cons.mp ha' with rfl | hmem
              · rfl
              · exact (hγa' (htl a' hmem)).elim
            subst haeq
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hγa'
            rw [hk, map_pow, pow_succ, Module.End.mul_apply]
            have he0 : actU (UniversalEnvelopingAlgebra.ι ℂ (td.eVec a)) w = 0 := by
              change ueaToEnd g L (UniversalEnvelopingAlgebra.ι ℂ (td.eVec a)) w = 0
              rw [ueaToEnd_ι, toEnd_apply_apply]
              exact hw_pos (td.eVec a) (by rw [← td.bPos_coe a]; exact (td.bPos a).2)
            rw [he0, map_zero]
      exact haux (List.finRange p) ⟨a₀, List.mem_finRange a₀, ha₀⟩
    have hact_hPart : ∀ β : Fin r →₀ ℕ, ∃ c : ℂ, actU (tdHPart h td β) w = c • w := by
      intro β
      unfold tdHPart
      have haux : ∀ (l : List (Fin r)),
          ∃ c : ℂ, actU (l.foldr (fun j acc => (UniversalEnvelopingAlgebra.ι ℂ (td.hVec j)) ^ (β j) * acc) 1) w = c • w := by
        intro l
        induction l with
        | nil => exact ⟨1, by simp⟩
        | cons j tl ih =>
          obtain ⟨c, hc⟩ := ih
          simp only [List.foldr_cons, map_mul, map_pow, Module.End.mul_apply, hc, map_smul]
          have hpow : ∀ k : ℕ, ((actU (UniversalEnvelopingAlgebra.ι ℂ (td.hVec j))) ^ k) w =
              (μ (IsKilling.coroot (td.eBase j).1.1)) ^ k • w := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ', Module.End.mul_apply, ihk, map_smul]
              have hact_j : actU (UniversalEnvelopingAlgebra.ι ℂ (td.hVec j)) w =
                  μ (IsKilling.coroot (td.eBase j).1.1) • w := by
                change ueaToEnd g L (UniversalEnvelopingAlgebra.ι ℂ (td.hVec j)) w = _
                rw [ueaToEnd_ι, toEnd_apply_apply, td.hVec_eq]
                exact (LieModule.mem_weightSpace μ w).mp hw_wt (IsKilling.coroot (td.eBase j).1.1)
              rw [hact_j, smul_smul, pow_succ]
          rw [hpow, smul_smul]; exact ⟨_, rfl⟩
      exact haux (List.finRange r)
    have hact_fPart_wt : ∀ α : Fin p →₀ ℕ,
        actU (tdFPart h td α) w ∈ LieModule.weightSpace L (μ - ∑ a : Fin p, (α a : ℂ) • ((td.ePos a).1.1 : h → ℂ)) := by
      intro α
      unfold tdFPart
      have haux : ∀ (l : List (Fin p)), l.Nodup →
          actU (l.foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (td.fVec a)) ^ (α a) * acc) 1) w ∈
          LieModule.weightSpace L (μ - l.foldr (fun a acc => (α a : ℂ) • ((td.ePos a).1.1 : h → ℂ) + acc) 0) := by
        intro l hl
        induction l with
        | nil => simpa using hw_wt
        | cons a tl ih =>
          rw [List.nodup_cons] at hl
          simp only [List.foldr_cons, map_mul, map_pow, Module.End.mul_apply]
          have h1 : actU (UniversalEnvelopingAlgebra.ι ℂ (td.fVec a)) = toEnd ℂ g L (td.fVec a) :=
            ueaToEnd_ι g L (td.fVec a)
          rw [h1]
          have h2 := lie_pow_mem_weightSpace h (td.fVec_mem a) (ih hl.2) (α a)
          convert h2 using 2
          ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
      have hsum_eq : (List.finRange p).foldr (fun a acc => (α a : ℂ) • ((td.ePos a).1.1 : h → ℂ) + acc) 0 =
          ∑ a : Fin p, (α a : ℂ) • ((td.ePos a).1.1 : h → ℂ) :=
        foldr_add_finRange p (fun a => (α a : ℂ) • ((td.ePos a).1.1 : h → ℂ))
      have := haux (List.finRange p) (List.nodup_finRange p)
      rwa [hsum_eq] at this
    by_contra hw0
    have hμ_ne_bot : LieModule.weightSpace L μ ≠ ⊥ := by
      intro hbot; rw [hbot, LieSubmodule.mem_bot] at hw_wt; exact hw0 hw_wt
    obtain ⟨k, hk⟩ := hL_weights_le μ hμ_ne_bot
    have hk_pos : 0 < ∑ i ∈ B.support, k i := by
      by_contra h0
      have hall : ∀ i ∈ B.support, k i = 0 := fun i hi =>
        Finset.sum_eq_zero_iff.mp (by omega : ∑ i' ∈ B.support, k i' = 0) i hi
      apply hμ_ne; rw [hk]; ext x
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_eq_self]
      exact Finset.sum_eq_zero fun i hi => by simp [hall i hi]
    have hS_le : S.toSubmodule ≤
        (⨆ (χ : h → ℂ) (_ : χ ≠ (Λ : h → ℂ)), LieModule.genWeightSpace L χ).toSubmodule := by
      rintro _ ⟨u, rfl⟩
      have hu_sp : u ∈ Submodule.span ℂ (Set.range (pbwMon td.bG)) := by rw [h_pbw_span td.bG]; trivial
      induction hu_sp using Submodule.span_induction with
      | zero => change actU 0 w ∈ _; rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
      | add _ _ _ _ ha hb => change actU (_ + _) w ∈ _; rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
      | smul c _ _ ha => change actU (_ • _) w ∈ _; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha
      | mem z hz =>
        rcases hz with ⟨δ, rfl⟩
        change actU (pbwMon td.bG δ) w ∈ _
        rw [td_pbwMon_split h td δ, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
        by_cases hγ : tdSplitE h td δ = 0
        · rw [hγ, tdEPart_zero, map_one, Module.End.one_apply]
          obtain ⟨c, hc⟩ := hact_hPart (tdSplitH h td δ)
          rw [hc, map_smul]
          refine Submodule.smul_mem _ c ?_
          have hwt_ne : (μ - ∑ a : Fin p, ((tdSplitF h td δ) a : ℂ) • ((td.ePos a).1.1 : h → ℂ)) ≠ (Λ : h → ℂ) := by
            intro heq
            have hsum_zero : (∑ i ∈ B.support, (k i : ℂ) • P.root i) +
                (∑ a : Fin p, ((tdSplitF h td δ) a : ℂ) • P.root (td.ePos a).1) = 0 := by
              ext x; have h1 := congr_fun heq x; rw [hk] at h1
              simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
              have h2 : (∑ i ∈ B.support, (k i : ℂ) * i.1 x) +
                  (∑ a : Fin p, ((tdSplitF h td δ) a : ℂ) * (td.ePos a).1.1 x) = 0 := by linear_combination -h1
              simpa [P] using h2
            have hht0 := congr_arg td.htC hsum_zero
            rw [map_zero, map_add, map_sum, map_sum] at hht0
            have hnat0 : (∑ i ∈ B.support, k i) +
                (∑ a : Fin p, (tdSplitF h td δ) a * (B.height (td.ePos a).1).toNat) = 0 := by
              have hc' : (((∑ i ∈ B.support, k i) +
                  (∑ a : Fin p, (tdSplitF h td δ) a * (B.height (td.ePos a).1).toNat) : ℕ) : ℂ) = 0 := by
                rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum, ← hht0]
                congr 1
                · refine Finset.sum_congr rfl fun i hi => ?_
                  rw [map_smul, td.htC_root, B.height_one_of_mem_support hi, Int.cast_one, smul_eq_mul, mul_one]
                · refine Finset.sum_congr rfl fun a _ => ?_
                  rw [map_smul, td.htC_root, smul_eq_mul, Nat.cast_mul]
                  congr 1
                  have hpos_ht : 0 < B.height (td.ePos a).1 := (td.ePos a).2
                  exact_mod_cast Int.toNat_of_nonneg (le_of_lt hpos_ht)
              exact Nat.cast_injective (hc'.trans Nat.cast_zero.symm)
            omega
          exact LieSubmodule.mem_iSup_of_mem _
            (LieSubmodule.mem_iSup_of_mem hwt_ne
              (LieModule.weightSpace_le_genWeightSpace L _ (hact_fPart_wt (tdSplitF h td δ))))
        · rw [hact_ePart (tdSplitE h td δ) hγ, map_zero, map_zero]; exact zero_mem _
    have hS_top : S = ⊤ :=
      (hL_irred.eq_bot_or_eq_top S).resolve_left fun hbot => hw0 (by rw [hbot, LieSubmodule.mem_bot] at hwS; exact hwS)
    have hv₀S : v₀ ∈ S := by rw [hS_top]; trivial
    have hdisj := (LieModule.iSupIndep_genWeightSpace ℂ h L) (Λ : h → ℂ)
    have hbot : v₀ ∈ LieModule.genWeightSpace L (Λ : h → ℂ) ⊓
        ⨆ (χ : h → ℂ) (_ : χ ≠ (Λ : h → ℂ)), LieModule.genWeightSpace L χ :=
      ⟨LieModule.weightSpace_le_genWeightSpace L _ ((LieModule.mem_weightSpace _ _).mpr hv₀_h), hS_le hv₀S⟩
    rw [hdisj.eq_bot, LieSubmodule.mem_bot] at hbot
    exact hv₀_ne hbot
  exact ⟨{
    V := L
    instAddCommGroup := inferInstance
    instModule := inferInstance
    instLieRingModule := inferInstance
    instLieModule := inferInstance
    instIsIrreducible := hL_irred
    v₀ := v₀
    v₀_ne_zero := hv₀_ne
    v₀_weight := hv₀_h
    v₀_killed_pos := fun α hpos e he =>
      hv₀_pos e (by
        change e ∈ td.nPos.toSubmodule
        rw [td.nPos_eq]
        exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hpos he))
    weightSpace_fin := hL_wt_fin
    weightSpace_span := hL_wt_span
    weights_le := hL_weights_le
    top_weightSpace_eq := hL_top_wt
    hw_eq_zero_of_ne := hhw_eq_zero_of_ne
  }⟩

end VermaAndIrred

section FiniteDimHWM

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
variable (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

lemma irredHWModule_e_f_loc_nilp
    (B : (IsKilling.rootSystem h).Base)
    (td : TriangularData h B)
    (Λ : Dual ℂ h)
    (hΛ_dom : ∀ i ∈ B.support, ∃ m : ℕ, Λ (IsKilling.coroot i.1) = (m : ℂ))
    (irred : IrredHWModule h B Λ)
    (i : h.root) (hi : i ∈ B.support) :
    (∀ v : irred.V, ∃ M : ℕ,
      (toEnd ℂ g irred.V (td.eVec (td.ePos.symm ⟨i, B.isPos_of_mem_support hi⟩)) ^ M) v = 0) ∧
    (∀ v : irred.V, ∃ M : ℕ,
      (toEnd ℂ g irred.V (td.fVec (td.ePos.symm ⟨i, B.isPos_of_mem_support hi⟩)) ^ M) v = 0) := by
  classical
  let P := IsKilling.rootSystem h
  let L := irred.V
  let v₀ : L := irred.v₀
  have hi_pos : B.IsPos i := B.isPos_of_mem_support hi
  let a : Fin td.p := td.ePos.symm ⟨i, hi_pos⟩
  have ha_eq : (td.ePos a).1 = i := congr_arg Subtype.val (td.ePos.apply_symm_apply _)
  let hi_g : g := (IsKilling.coroot i.1 : g)
  let ei : g := td.eVec a
  let fi : g := td.fVec a
  have hti : IsSl2Triple hi_g ei fi := by have h1 := td.sl2 a; rw [ha_eq] at h1; exact h1
  have hei_mem : ei ∈ rootSpace h (i.1 : h → ℂ) := by have h1 := td.eVec_mem a; rw [ha_eq] at h1; exact h1
  have hfi_mem : fi ∈ rootSpace h (-i.1 : h → ℂ) := by have h1 := td.fVec_mem a; rw [ha_eq] at h1; exact h1
  obtain ⟨mi, hmi⟩ := hΛ_dom i hi
  have hsimple_kills_nPos : ∀ w : L,
      (∀ j ∈ B.support, ∀ e ∈ rootSpace h (j.1 : h → ℂ), ⁅e, w⁆ = 0) →
      ∀ α : h.root, B.IsPos α → ∀ e ∈ rootSpace h (α.1 : h → ℂ), ⁅e, w⁆ = 0 := by
    intro w hw α hα
    refine hα.induction_on_add (fun j hj e he => hw j hj e he) ?_
    intro j₁ j₂ k hk ih₁ hj₂ e he
    obtain ⟨x, hx, y, hy, rfl⟩ := rootSpace_bracket_eq_of_add h hk e he
    rw [lie_lie, ih₁ y hy, hw j₂ hj₂ x hx, lie_zero, lie_zero, sub_self]
  have hfi_kill_v₀ : (toEnd ℂ g L fi ^ (mi + 1)) v₀ = 0 := by
    let w : L := (toEnd ℂ g L fi ^ (mi + 1)) v₀
    have hw_wt : w ∈ LieModule.weightSpace L ((Λ : h → ℂ) - ((mi + 1 : ℕ) : ℂ) • (i.1 : h → ℂ)) := by
      have h1 := lie_pow_mem_weightSpace h hfi_mem ((LieModule.mem_weightSpace (Λ : h → ℂ) v₀).mpr irred.v₀_weight) (mi + 1)
      convert h1 using 2
      ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hw_pos : ∀ α : h.root, B.IsPos α → ∀ e ∈ rootSpace h (α.1 : h → ℂ), ⁅e, w⁆ = 0 := by
      apply hsimple_kills_nPos w
      intro j hj ej hej
      by_cases hji : j = i
      · subst hji
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨ei, hei_mem⟩
          (by simpa using hti.e_ne_zero)).mp
          (IsKilling.finrank_rootSpace_eq_one j.1 (LieSubalgebra.isNonZero_coe_root j)) ⟨ej, hej⟩
        have hej_eq : ej = c • ei := (congr_arg Subtype.val hc).symm
        rw [hej_eq, smul_lie]
        have hv₀_hi : ⁅hi_g, v₀⁆ = (mi : ℂ) • v₀ := by
          rw [irred.v₀_weight (IsKilling.coroot j.1), hmi]
        have hv₀_ei : ⁅ei, v₀⁆ = 0 := irred.v₀_killed_pos j hi_pos ei hei_mem
        have hcalc := isSl2Triple_pow_f_lie_e_aux hti hv₀_hi hv₀_ei mi
        change c • ⁅ei, (toEnd ℂ g L fi ^ (mi + 1)) v₀⁆ = 0
        rw [hcalc, sub_self, mul_zero, zero_smul, smul_zero]
      · have hcomm_ej_fi : ⁅ej, fi⁆ = 0 := by
          have hmem : ⁅ej, fi⁆ ∈ rootSpace h ((j.1 : h → ℂ) + (-i.1 : h → ℂ)) :=
            lie_mem_genWeightSpace_of_mem_genWeightSpace hej hfi_mem
          have hne_zero : ((j.1 : h → ℂ) + (-i.1 : h → ℂ)) ≠ 0 := by
            intro h0
            have heq : P.root j = P.root i := by
              ext x; have := congr_fun h0 x
              simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
              exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
            exact hji (P.root.injective heq)
          have hbot : rootSpace h ((j.1 : h → ℂ) + (-i.1 : h → ℂ)) = ⊥ := by
            by_contra hne_bot
            let γ : h.root := ⟨⟨_, hne_bot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_zero⟩⟩
            have hsub : P.root j - P.root i ∈ Set.range P.root :=
              ⟨γ, by ext x; change j.1 x + (-i.1 x) = j.1 x - i.1 x; ring⟩
            exact B.sub_notMem_range_root hj hi hsub
          rwa [hbot, LieSubmodule.mem_bot] at hmem
        have hpow_comm : ∀ k : ℕ, ⁅ej, (toEnd ℂ g L fi ^ k) v₀⁆ = 0 := by
          intro k
          induction k with
          | zero => simpa using irred.v₀_killed_pos j (B.isPos_of_mem_support hj) ej hej
          | succ k ihk =>
            rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply, leibniz_lie,
              hcomm_ej_fi, zero_lie, zero_add, ihk, lie_zero]
        exact hpow_comm (mi + 1)
    have hμ_ne : ((Λ : h → ℂ) - ((mi + 1 : ℕ) : ℂ) • (i.1 : h → ℂ)) ≠ (Λ : h → ℂ) := by
      intro heq
      have h0 : ((mi + 1 : ℕ) : ℂ) • P.root i = 0 := by
        ext x
        have h1 := congr_fun heq x
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
        have h2 : ((mi + 1 : ℕ) : ℂ) * i.1 x = 0 := by linear_combination -h1
        simpa [P] using h2
      have hht := congr_arg td.htC h0
      rw [map_zero, map_smul, td.htC_root, B.height_one_of_mem_support hi, Int.cast_one,
        smul_eq_mul, mul_one] at hht
      exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero mi)) hht
    exact irred.hw_eq_zero_of_ne _ w hw_wt hw_pos hμ_ne
  have had_nilp : ∀ (α : h → ℂ) (x : g), α ≠ 0 → x ∈ rootSpace h α →
      (ad ℂ g x) ^ (finrank ℂ g + 1) = 0 := by
    intro α x hα hx
    have hkill_wt : ∀ (χ' : h → ℂ) (y : g), y ∈ rootSpace h χ' →
        ((ad ℂ g x) ^ (finrank ℂ g + 1)) y = 0 := by
      intro χ' y hy
      by_contra hne0
      have hvk_ne : ∀ k : Fin (finrank ℂ g + 1), ((ad ℂ g x) ^ k.val) y ≠ 0 := by
        intro k hk0; apply hne0
        rw [show finrank ℂ g + 1 = (finrank ℂ g + 1 - k.val) + k.val by omega,
          pow_add, Module.End.mul_apply, hk0, map_zero]
      have hvk_mem : ∀ k : Fin (finrank ℂ g + 1), ((ad ℂ g x) ^ k.val) y ∈ rootSpace h (k.val • α + χ') :=
        fun k => toEnd_pow_apply_mem hx hy k.val
      have hinj_wt : Function.Injective (fun k : Fin (finrank ℂ g + 1) => k.val • α + χ') := by
        intro k₁ k₂ h12
        have hsub : (k₁.val : ℂ) • α = (k₂.val : ℂ) • α := by
          ext u; have := congr_fun h12 u
          simp only [Pi.add_apply, nsmul_eq_mul] at this
          simpa using add_right_cancel this
        have hc0 : (k₁.val : ℂ) = (k₂.val : ℂ) :=
          sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hsub, sub_self])).resolve_right hα)
        exact Fin.ext (Nat.cast_injective hc0)
      have hli : LinearIndependent ℂ (fun k : Fin (finrank ℂ g + 1) => ((ad ℂ g x) ^ k.val) y) :=
        (LieSubmodule.iSupIndep_toSubmodule.mpr
          ((LieModule.iSupIndep_genWeightSpace ℂ h g).comp hinj_wt)).linearIndependent _ hvk_mem hvk_ne
      have hle := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin] at hle; omega
    ext y
    have hy_top : y ∈ ⨆ χ' : h → ℂ, (rootSpace h χ').toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top ℂ h g]; trivial
    induction hy_top using Submodule.iSup_induction' with
    | zero => simp
    | add _ _ _ _ ha hb => simp only [map_add, ha, hb, LinearMap.zero_apply, add_zero]
    | mem χ' z hz => exact hkill_wt χ' z hz
  have hloc_nilp : ∀ (x : g) (N : ℕ), (ad ℂ g x) ^ N = 0 →
      (∃ M : ℕ, (toEnd ℂ g L x ^ M) v₀ = 0) →
      ∀ v : L, ∃ M : ℕ, (toEnd ℂ g L x ^ M) v = 0 := by
    intro x N hN hv₀_nil
    let LNsub : Submodule ℂ L :=
      { carrier := {v : L | ∃ M : ℕ, (toEnd ℂ g L x ^ M) v = 0}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun {u v} ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩ => ⟨M₁ + M₂, by
          rw [map_add]
          have h1 : (toEnd ℂ g L x ^ (M₁ + M₂)) u = 0 := by
            rw [add_comm, pow_add, Module.End.mul_apply, hM₁, map_zero]
          have h2 : (toEnd ℂ g L x ^ (M₁ + M₂)) v = 0 := by
            rw [pow_add, Module.End.mul_apply, hM₂, map_zero]
          rw [h1, h2, add_zero]⟩
        smul_mem' := fun c _ ⟨M, hM⟩ => ⟨M, by rw [map_smul, hM, smul_zero]⟩ }
    let LN : LieSubmodule ℂ g L :=
      { toSubmodule := LNsub
        lie_mem := fun {y v} ⟨M, hM⟩ => ⟨N + M,
          toEnd_pow_lie_eq_zero x (N + M) N M rfl y v (by rw [hN]; rfl) hM⟩ }
    have hv₀_LN : v₀ ∈ LN := hv₀_nil
    have hLN_top : LN = ⊤ :=
      (irred.instIsIrreducible.eq_bot_or_eq_top LN).resolve_left fun hbot =>
        irred.v₀_ne_zero (by rw [hbot, LieSubmodule.mem_bot] at hv₀_LN; exact hv₀_LN)
    intro v
    exact show v ∈ LN by rw [hLN_top]; trivial
  refine ⟨?_, ?_⟩
  · exact hloc_nilp ei (finrank ℂ g + 1)
      (had_nilp _ ei (LieSubalgebra.isNonZero_coe_root i) hei_mem)
      ⟨1, by simpa using irred.v₀_killed_pos i hi_pos ei hei_mem⟩
  · exact hloc_nilp fi (finrank ℂ g + 1)
      (had_nilp _ fi (fun h0 => LieSubalgebra.isNonZero_coe_root i (by
        ext x; have := congr_fun h0 x; simpa using this)) hfi_mem)
      ⟨mi + 1, hfi_kill_v₀⟩

lemma irredHWModule_reflect_wt
    (h_sl2 : ∀ {L W : Type} [LieRing L] [LieAlgebra ℂ L]
      [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
      [FiniteDimensional ℂ W] {h' e' f' : L}, IsSl2Triple h' e' f' →
      (⨆ μ : ℂ, (toEnd ℂ L W h').eigenspace μ) = ⊤ ∧
      (∀ c : ℂ, (toEnd ℂ L W h').HasEigenvalue c → ∃ z : ℤ, (z : ℂ) = c) ∧
      (∀ (k : ℕ) (w : W), w ≠ 0 → ⁅h', w⁆ = (k : ℂ) • w → (toEnd ℂ L W f' ^ k) w ≠ 0) ∧
      (∀ (k : ℕ) (w : W), w ≠ 0 → ⁅h', w⁆ = (-(k : ℂ)) • w → (toEnd ℂ L W e' ^ k) w ≠ 0))
    (B : (IsKilling.rootSystem h).Base)
    (td : TriangularData h B)
    (Λ : Dual ℂ h)
    (hΛ_dom : ∀ i ∈ B.support, ∃ m : ℕ, Λ (IsKilling.coroot i.1) = (m : ℂ))
    (irred : IrredHWModule h B Λ)
    (i : h.root) (hi : i ∈ B.support)
    (χ : Dual ℂ h) (hχ_ne : LieModule.weightSpace irred.V (χ : h → ℂ) ≠ ⊥) :
    (∃ z : ℤ, χ (IsKilling.coroot i.1) = (z : ℂ)) ∧
    LieModule.weightSpace irred.V (((IsKilling.rootSystem h).reflection i χ : Dual ℂ h) : h → ℂ) ≠ ⊥ := by
  classical
  let P := IsKilling.rootSystem h
  let L := irred.V
  have hi_pos : B.IsPos i := B.isPos_of_mem_support hi
  let a : Fin td.p := td.ePos.symm ⟨i, hi_pos⟩
  have ha_eq : (td.ePos a).1 = i := congr_arg Subtype.val (td.ePos.apply_symm_apply _)
  let hi_g : g := (IsKilling.coroot i.1 : g)
  let ei : g := td.eVec a
  let fi : g := td.fVec a
  have hti : IsSl2Triple hi_g ei fi := by have h1 := td.sl2 a; rw [ha_eq] at h1; exact h1
  have hei_mem : ei ∈ rootSpace h (i.1 : h → ℂ) := by have h1 := td.eVec_mem a; rw [ha_eq] at h1; exact h1
  have hfi_mem : fi ∈ rootSpace h (-i.1 : h → ℂ) := by have h1 := td.fVec_mem a; rw [ha_eq] at h1; exact h1
  obtain ⟨hei_ln, hfi_ln⟩ := irredHWModule_e_f_loc_nilp h B td Λ hΛ_dom irred i hi
  have hex : ∃ v : L, v ∈ LieModule.weightSpace L (χ : h → ℂ) ∧ v ≠ 0 := by
    by_contra hall; push Not at hall
    exact hχ_ne (eq_bot_iff.mpr fun v hv => hall v hv)
  obtain ⟨v, hv_wt, hv_ne⟩ := hex
  let S := hti.toLieSubalgebra ℂ
  have hhiS : hi_g ∈ S := Submodule.subset_span (by simp)
  have heiS : ei ∈ S := Submodule.subset_span (by simp)
  have hfiS : fi ∈ S := Submodule.subset_span (by simp)
  obtain ⟨a_nil, ha_nil⟩ := hei_ln v
  have ha_pos : 0 < a_nil := by
    by_contra h0
    have ha0 : a_nil = 0 := by omega
    subst ha0; simp only [pow_zero, Module.End.one_apply] at ha_nil
    exact hv_ne ha_nil
  choose b_nil hb_nil using fun t : Fin a_nil => hfi_ln ((toEnd ℂ g L ei ^ t.val) v)
  let b_max : ℕ := (∑ t : Fin a_nil, b_nil t) + 1
  have hb_le : ∀ t : Fin a_nil, b_nil t < b_max := fun t =>
    Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
  let genF : Fin a_nil × Fin b_max → L :=
    fun ts => (toEnd ℂ g L fi ^ ts.2.val) ((toEnd ℂ g L ei ^ ts.1.val) v)
  let Fsub : Submodule ℂ L := Submodule.span ℂ (Set.range genF)
  have hF_fin : FiniteDimensional ℂ Fsub := FiniteDimensional.span_of_finite ℂ (Set.finite_range genF)
  have hgenF_h : ∀ (t : ℕ) (s : ℕ),
      ⁅hi_g, (toEnd ℂ g L fi ^ s) ((toEnd ℂ g L ei ^ t) v)⁆ =
        (χ (IsKilling.coroot i.1) + 2 * (t : ℂ) - 2 * (s : ℂ)) •
          (toEnd ℂ g L fi ^ s) ((toEnd ℂ g L ei ^ t) v) := by
    intro t s
    have ht_h : ⁅hi_g, (toEnd ℂ g L ei ^ t) v⁆ =
        (χ (IsKilling.coroot i.1) + 2 * (t : ℂ)) • (toEnd ℂ g L ei ^ t) v := by
      induction t with
      | zero =>
        simp only [pow_zero, Module.End.one_apply, CharP.cast_eq_zero, mul_zero, add_zero]
        exact (LieModule.mem_weightSpace (χ : h → ℂ) v).mp hv_wt (IsKilling.coroot i.1)
      | succ t iht =>
        rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply, leibniz_lie,
          hti.lie_h_e_smul ℂ, smul_lie, iht, lie_smul]
        push_cast; module
    exact isSl2Triple_pow_f_lie_h_aux hti ht_h s
  have hgenF_e : ∀ (t : ℕ) (s : ℕ),
      ⁅ei, (toEnd ℂ g L fi ^ s) ((toEnd ℂ g L ei ^ t) v)⁆ =
        (toEnd ℂ g L fi ^ s) ((toEnd ℂ g L ei ^ (t + 1)) v) +
        if s = 0 then 0 else
          ((s : ℂ) * (χ (IsKilling.coroot i.1) + 2 * (t : ℂ) - ((s - 1 : ℕ) : ℂ))) •
            (toEnd ℂ g L fi ^ (s - 1)) ((toEnd ℂ g L ei ^ t) v) := by
    intro t s
    induction s with
    | zero =>
      simp only [pow_zero, Module.End.one_apply, ↓reduceIte, add_zero, pow_succ',
        Module.End.mul_apply, toEnd_apply_apply]
    | succ s ihs =>
      conv_lhs => rw [pow_succ' (toEnd ℂ g L fi) s]
      rw [Module.End.mul_apply, toEnd_apply_apply, leibniz_lie,
        hti.lie_e_f, hgenF_h t s, ihs, lie_add]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hstep1 : ⁅fi, (toEnd ℂ g L fi ^ s) ((toEnd ℂ g L ei ^ (t + 1)) v)⁆ =
          (toEnd ℂ g L fi ^ (s + 1)) ((toEnd ℂ g L ei ^ (t + 1)) v) := by
        rw [pow_succ' (toEnd ℂ g L fi) s, Module.End.mul_apply, toEnd_apply_apply]
      rw [hstep1]
      cases s with
      | zero =>
        simp only [↓reduceIte, lie_zero, add_zero, CharP.cast_eq_zero, mul_zero, sub_zero,
          zero_add, Nat.cast_one, one_mul, pow_zero, Module.End.one_apply]
        rw [add_comm]
      | succ s' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, lie_smul]
        have hstep2 : ⁅fi, (toEnd ℂ g L fi ^ s') ((toEnd ℂ g L ei ^ t) v)⁆ =
            (toEnd ℂ g L fi ^ (s' + 1)) ((toEnd ℂ g L ei ^ t) v) := by
          rw [pow_succ' (toEnd ℂ g L fi) s', Module.End.mul_apply, toEnd_apply_apply]
        rw [hstep2]; push_cast; module
  let F : LieSubmodule ℂ S L :=
    { toSubmodule := Fsub
      lie_mem := fun {x z} hz => by
        change z ∈ Fsub at hz; change ⁅(x : g), z⁆ ∈ Fsub
        obtain ⟨c₁, c₂, c₃, hx⟩ := (IsSl2Triple.mem_toLieSubalgebra_iff (R := ℂ) (t := hti)).mp x.2
        have hx_eq : (x : g) = c₁ • ei + c₂ • fi + c₃ • hi_g := by simpa [hti.lie_e_f] using hx
        rw [hx_eq, add_lie, add_lie, smul_lie, smul_lie, smul_lie]
        refine add_mem (add_mem (Submodule.smul_mem Fsub _ ?_) (Submodule.smul_mem Fsub _ ?_))
          (Submodule.smul_mem Fsub _ ?_)
        · induction hz using Submodule.span_induction with
          | zero => simp
          | add _ _ _ _ ha hb => rw [lie_add]; exact add_mem ha hb
          | smul c _ _ ha => rw [lie_smul]; exact Submodule.smul_mem Fsub c ha
          | mem w hw =>
            rcases hw with ⟨⟨t, s⟩, rfl⟩
            change ⁅ei, (toEnd ℂ g L fi ^ s.val) ((toEnd ℂ g L ei ^ t.val) v)⁆ ∈ Fsub
            rw [hgenF_e t.val s.val]
            refine add_mem ?_ ?_
            · by_cases ht1 : t.val + 1 < a_nil
              · exact Submodule.subset_span ⟨(⟨t.val + 1, ht1⟩, s), rfl⟩
              · rw [show t.val + 1 = a_nil by omega, ha_nil, map_zero]; exact zero_mem Fsub
            · split_ifs with hs0
              · exact zero_mem Fsub
              · exact Submodule.smul_mem Fsub _ (Submodule.subset_span ⟨(t, ⟨s.val - 1, by omega⟩), rfl⟩)
        · induction hz using Submodule.span_induction with
          | zero => simp
          | add _ _ _ _ ha hb => rw [lie_add]; exact add_mem ha hb
          | smul c _ _ ha => rw [lie_smul]; exact Submodule.smul_mem Fsub c ha
          | mem w hw =>
            rcases hw with ⟨⟨t, s⟩, rfl⟩
            have hfv : ⁅fi, genF (t, s)⁆ = (toEnd ℂ g L fi ^ (s.val + 1)) ((toEnd ℂ g L ei ^ t.val) v) := by
              simp [genF, pow_succ']
            rw [hfv]
            by_cases hs1 : s.val + 1 < b_max
            · exact Submodule.subset_span ⟨(t, ⟨s.val + 1, hs1⟩), rfl⟩
            · have hsge : b_nil t ≤ s.val + 1 := by have := hb_le t; omega
              rw [show s.val + 1 = (s.val + 1 - b_nil t) + b_nil t by omega,
                pow_add, Module.End.mul_apply, hb_nil t, map_zero]
              exact zero_mem Fsub
        · induction hz using Submodule.span_induction with
          | zero => simp
          | add _ _ _ _ ha hb => rw [lie_add]; exact add_mem ha hb
          | smul c _ _ ha => rw [lie_smul]; exact Submodule.smul_mem Fsub c ha
          | mem w hw =>
            rcases hw with ⟨⟨t, s⟩, rfl⟩
            change ⁅hi_g, (toEnd ℂ g L fi ^ s.val) ((toEnd ℂ g L ei ^ t.val) v)⁆ ∈ Fsub
            rw [hgenF_h t.val s.val]
            exact Submodule.smul_mem Fsub _ (Submodule.subset_span ⟨(t, s), rfl⟩) }
  have hvF : v ∈ F := Submodule.subset_span ⟨(⟨0, ha_pos⟩, ⟨0, Nat.succ_pos _⟩), by simp [genF]⟩
  have htiS : IsSl2Triple (⟨hi_g, hhiS⟩ : S) ⟨ei, heiS⟩ ⟨fi, hfiS⟩ :=
    { h_ne_zero := fun h0 => hti.h_ne_zero (congr_arg Subtype.val h0)
      lie_e_f := Subtype.ext hti.lie_e_f
      lie_h_e_nsmul := Subtype.ext hti.lie_h_e_nsmul
      lie_h_f_nsmul := Subtype.ext hti.lie_h_f_nsmul }
  have : FiniteDimensional ℂ F := hF_fin
  obtain ⟨_, heig_int, hf_nz, he_nz⟩ := h_sl2 (L := S) (W := F) htiS
  have hvF_h : ⁅(⟨hi_g, hhiS⟩ : S), (⟨v, hvF⟩ : F)⁆ = χ (IsKilling.coroot i.1) • ⟨v, hvF⟩ :=
    Subtype.ext ((LieModule.mem_weightSpace (χ : h → ℂ) v).mp hv_wt (IsKilling.coroot i.1))
  have hvF_ne : (⟨v, hvF⟩ : F) ≠ 0 := by simpa using hv_ne
  have hev : (toEnd ℂ S F ⟨hi_g, hhiS⟩).HasEigenvector (χ (IsKilling.coroot i.1)) ⟨v, hvF⟩ :=
    ⟨Module.End.mem_eigenspace_iff.mpr hvF_h, hvF_ne⟩
  obtain ⟨z, hz⟩ := heig_int _ (Module.End.hasEigenvalue_of_hasEigenvector hev)
  refine ⟨⟨z, hz.symm⟩, ?_⟩
  have hpow_wt_f : ∀ k : ℕ, (toEnd ℂ g L fi ^ k) v ∈
      LieModule.weightSpace L ((χ : h → ℂ) - (k : ℂ) • (i.1 : h → ℂ)) := fun k => by
    have h1 := lie_pow_mem_weightSpace h hfi_mem hv_wt k
    convert h1 using 2
    ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  have hpow_wt_e : ∀ k : ℕ, (toEnd ℂ g L ei ^ k) v ∈
      LieModule.weightSpace L ((χ : h → ℂ) + (k : ℂ) • (i.1 : h → ℂ)) := fun k =>
    lie_pow_mem_weightSpace h hei_mem hv_wt k
  have hpow_sub : ∀ (x : S) (k : ℕ) (u : F),
      ((toEnd ℂ S F x ^ k) u : L) = (toEnd ℂ g L (x : g) ^ k) (u : L) := by
    intro x k u
    induction k with
    | zero => rfl
    | succ k ihk =>
      simp only [pow_succ', Module.End.mul_apply, toEnd_apply_apply]
      change ⁅(x : g), ((toEnd ℂ S F x ^ k) u : L)⁆ = _
      rw [ihk]
  by_cases hz0 : 0 ≤ z
  · let k : ℕ := z.toNat
    have hk_eq : (k : ℂ) = χ (IsKilling.coroot i.1) := by
      rw [← hz]; exact_mod_cast Int.toNat_of_nonneg hz0
    have hnz_F := hf_nz k ⟨v, hvF⟩ hvF_ne (by rw [hvF_h, hk_eq])
    have hnz : (toEnd ℂ g L fi ^ k) v ≠ 0 := fun h0 =>
      hnz_F (Subtype.ext (by rw [hpow_sub]; exact h0))
    have hmem := hpow_wt_f k
    have hwt_eq : ((P.reflection i χ : Dual ℂ h) : h → ℂ) = (χ : h → ℂ) - (k : ℂ) • (i.1 : h → ℂ) := by
      ext x
      have hcor : P.coroot' i χ = χ (IsKilling.coroot i.1) := rfl
      rw [P.reflection_apply]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, hcor, ← hk_eq, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      rfl
    rw [hwt_eq]
    intro hbot; rw [hbot, LieSubmodule.mem_bot] at hmem; exact hnz hmem
  · let k : ℕ := (-z).toNat
    have hk_eq : (-(k : ℂ)) = χ (IsKilling.coroot i.1) := by
      rw [← hz]
      have h1 : (k : ℤ) = -z := Int.toNat_of_nonneg (by omega)
      have h2 : -(k : ℤ) = z := by omega
      exact_mod_cast h2
    have hnz_F := he_nz k ⟨v, hvF⟩ hvF_ne (by rw [hvF_h, hk_eq])
    have hnz : (toEnd ℂ g L ei ^ k) v ≠ 0 := fun h0 =>
      hnz_F (Subtype.ext (by rw [hpow_sub]; exact h0))
    have hmem := hpow_wt_e k
    have hwt_eq : ((P.reflection i χ : Dual ℂ h) : h → ℂ) = (χ : h → ℂ) + (k : ℂ) • (i.1 : h → ℂ) := by
      ext x
      have hcor : P.coroot' i χ = χ (IsKilling.coroot i.1) := rfl
      rw [P.reflection_apply]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, hcor, ← hk_eq, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      change χ x - -(k : ℂ) * i.1 x = χ x + (k : ℂ) * i.1 x
      ring
    rw [hwt_eq]
    intro hbot; rw [hbot, LieSubmodule.mem_bot] at hmem; exact hnz hmem

structure HighestWeightRep (B : (IsKilling.rootSystem h).Base) (Λ : Dual ℂ h) where
  V : Type
  [instAddCommGroup : AddCommGroup V]
  [instModule : Module ℂ V]
  [instLieRingModule : LieRingModule g V]
  [instLieModule : LieModule ℂ g V]
  [instFiniteDimensional : FiniteDimensional ℂ V]
  [instIsIrreducible : LieModule.IsIrreducible ℂ g V]
  v₀ : V
  v₀_ne_zero : v₀ ≠ 0
  v₀_weight : ∀ x : h, ⁅(x : g), v₀⁆ = Λ x • v₀
  v₀_killed_pos : ∀ α : h.root, B.IsPos α → ∀ e ∈ rootSpace h (α.1 : h → ℂ), ⁅e, v₀⁆ = 0
  weightSpace_span : (⨆ χ : h → ℂ, LieModule.weightSpace V χ) = ⊤
  weights_le : ∀ χ : h → ℂ, LieModule.weightSpace V χ ≠ ⊥ →
    ∃ k : h.root → ℕ, χ = (Λ : h → ℂ) - ∑ i ∈ B.support, (k i : ℂ) • (i.1 : h → ℂ)
  top_weightSpace_eq : ∀ w : V, (∀ x : h, ⁅(x : g), w⁆ = Λ x • w) → ∃ c : ℂ, w = c • v₀

instance {B : (IsKilling.rootSystem h).Base} {Λ : Dual ℂ h} (rep : HighestWeightRep h B Λ) :
    AddCommGroup rep.V := rep.instAddCommGroup
instance {B : (IsKilling.rootSystem h).Base} {Λ : Dual ℂ h} (rep : HighestWeightRep h B Λ) :
    Module ℂ rep.V := rep.instModule
instance {B : (IsKilling.rootSystem h).Base} {Λ : Dual ℂ h} (rep : HighestWeightRep h B Λ) :
    LieRingModule g rep.V := rep.instLieRingModule
instance {B : (IsKilling.rootSystem h).Base} {Λ : Dual ℂ h} (rep : HighestWeightRep h B Λ) :
    LieModule ℂ g rep.V := rep.instLieModule
instance {B : (IsKilling.rootSystem h).Base} {Λ : Dual ℂ h} (rep : HighestWeightRep h B Λ) :
    FiniteDimensional ℂ rep.V := rep.instFiniteDimensional
instance {B : (IsKilling.rootSystem h).Base} {Λ : Dual ℂ h} (rep : HighestWeightRep h B Λ) :
    LieModule.IsIrreducible ℂ g rep.V := rep.instIsIrreducible

theorem exists_highestWeightRep
    (h_pbw_li : ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L] {d : ℕ}
      (b : Module.Basis (Fin d) ℂ L), LinearIndependent ℂ (pbwMon b))
    (h_pbw_span : ∀ {L : Type} [LieRing L] [LieAlgebra ℂ L] {d : ℕ}
      (b : Module.Basis (Fin d) ℂ L), Submodule.span ℂ (Set.range (pbwMon b)) = ⊤)
    (h_sl2 : ∀ {L W : Type} [LieRing L] [LieAlgebra ℂ L]
      [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
      [FiniteDimensional ℂ W] {h' e' f' : L}, IsSl2Triple h' e' f' →
      (⨆ μ : ℂ, (toEnd ℂ L W h').eigenspace μ) = ⊤ ∧
      (∀ c : ℂ, (toEnd ℂ L W h').HasEigenvalue c → ∃ z : ℤ, (z : ℂ) = c) ∧
      (∀ (k : ℕ) (w : W), w ≠ 0 → ⁅h', w⁆ = (k : ℂ) • w → (toEnd ℂ L W f' ^ k) w ≠ 0) ∧
      (∀ (k : ℕ) (w : W), w ≠ 0 → ⁅h', w⁆ = (-(k : ℂ)) • w → (toEnd ℂ L W e' ^ k) w ≠ 0))
    (B : (IsKilling.rootSystem h).Base)
    (Λ : Dual ℂ h)
    (hΛ_dom : ∀ i ∈ B.support, ∃ m : ℕ, Λ (IsKilling.coroot i.1) = (m : ℂ)) :
    Nonempty (HighestWeightRep h B Λ) := by
  classical
  obtain ⟨td⟩ := exists_triangularData h B
  obtain ⟨irred⟩ := exists_irredHWModule h h_pbw_li h_pbw_span B td Λ
  let P := IsKilling.rootSystem h
  let L := irred.V
  have hL_reflect_wt := irredHWModule_reflect_wt h h_sl2 B td Λ hΛ_dom irred
  let Wb : Subgroup P.weylGroup :=
    Subgroup.closure ((fun i : B.support => RootPairing.weylGroup.ofIdx P i.1) '' Set.univ)
  have hW_fin : Finite P.weylGroup := finite_weylGroup_rootSystem h
  have : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  have : Finite Wb := Subtype.finite
  have : Fintype Wb := Fintype.ofFinite Wb
  have hWb_pres : ∀ (w : Wb) (χ : Dual ℂ h),
      LieModule.weightSpace L (χ : h → ℂ) ≠ ⊥ →
      LieModule.weightSpace L ((w.1 • χ : Dual ℂ h) : h → ℂ) ≠ ⊥ := by
    rintro ⟨w, hw⟩
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨i, _, rfl⟩
      intro χ hχ
      exact (hL_reflect_wt i.1 i.2 χ hχ).2
    | one => intro χ hχ; simpa using hχ
    | mul x y _ _ ihx ihy => intro χ hχ; rw [mul_smul]; exact ihx (y • χ) (ihy χ hχ)
    | inv x _ ihx =>
      intro χ hχ
      have hord_pos : 0 < orderOf x := orderOf_pos x
      have hxpow : ∀ n : ℕ, ∀ μ : Dual ℂ h,
          LieModule.weightSpace L (μ : h → ℂ) ≠ ⊥ →
          LieModule.weightSpace L (((x ^ n) • μ : Dual ℂ h) : h → ℂ) ≠ ⊥ := by
        intro n
        induction n with
        | zero => intro μ hμ; simpa using hμ
        | succ n ihn => intro μ hμ; rw [pow_succ', mul_smul]; exact ihx _ (ihn μ hμ)
      have hinv_eq : x⁻¹ = x ^ (orderOf x - 1) :=
        inv_eq_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one])
      change LieModule.weightSpace L ((x⁻¹ • χ : Dual ℂ h) : h → ℂ) ≠ ⊥
      rw [hinv_eq]
      exact hxpow (orderOf x - 1) χ hχ
  have hΛ_rat : Λ ∈ P.rootSpan ℚ :=
    mem_rootSpan_rat_of_forall_coroot_rat h B Λ (fun i hi => by
      obtain ⟨m, hm⟩ := hΛ_dom i hi; exact ⟨(m : ℚ), by simpa using hm⟩)
  let ΛQ : P.rootSpan ℚ := ⟨Λ, hΛ_rat⟩
  obtain ⟨hliQ, hspQ⟩ := rootSpan_rat_basis h B
  let bQ : Module.Basis B.support ℚ (P.rootSpan ℚ) := Module.Basis.mk hliQ (by rw [hspQ])
  have hbQ_apply : ∀ i : B.support, bQ i = P.rootSpanMem ℚ i.1 :=
    Module.Basis.mk_apply hliQ (by rw [hspQ])
  let htQ : P.rootSpan ℚ →ₗ[ℚ] ℚ := bQ.constr ℚ (fun _ => (1 : ℚ))
  have hhtQ_root : ∀ i : B.support, htQ (P.rootSpanMem ℚ i.1) = 1 := fun i => by
    rw [← hbQ_apply i, Module.Basis.constr_basis]
  have hW_pres_Q : ∀ (w : P.weylGroup) (x : P.rootSpan ℚ), w • (x : Dual ℂ h) ∈ P.rootSpan ℚ := by
    intro w x
    rcases x with ⟨x, hx⟩
    induction hx using Submodule.span_induction with
    | zero => rw [smul_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [smul_add]; exact add_mem ha hb
    | smul c _ _ ha => rw [smul_comm]; exact Submodule.smul_mem _ c ha
    | mem z hz =>
      rcases hz with ⟨α, rfl⟩
      rw [P.weylGroup_apply_root w α]
      exact Submodule.subset_span ⟨P.weylGroupToPerm w α, rfl⟩
  let actQ : Wb → P.rootSpan ℚ → P.rootSpan ℚ := fun w x => ⟨w.1 • (x : Dual ℂ h), hW_pres_Q w.1 x⟩
  have hreflQ_eq : ∀ (i : h.root) (x : P.rootSpan ℚ),
      (⟨P.reflection i (x : Dual ℂ h), hW_pres_Q (RootPairing.weylGroup.ofIdx P i) x⟩ : P.rootSpan ℚ) =
        x - P.coroot'In ℚ i x • P.rootSpanMem ℚ i := by
    intro i x
    apply Subtype.ext
    change P.reflection i (x : Dual ℂ h) = (x : Dual ℂ h) - (P.coroot'In ℚ i x : ℚ) • P.root i
    rw [P.reflection_apply, ← P.algebraMap_coroot'In_apply ℚ i x,
      algebra_compatible_smul ℂ (P.coroot'In ℚ i x) (P.root i)]
  have hhtQ_refl : ∀ (i : B.support) (x : P.rootSpan ℚ),
      htQ ⟨P.reflection i.1 (x : Dual ℂ h), hW_pres_Q (RootPairing.weylGroup.ofIdx P i.1) x⟩ =
        htQ x - P.coroot'In ℚ i.1 x := fun i x => by
    rw [hreflQ_eq i.1 x, map_sub, map_smul, hhtQ_root i, smul_eq_mul, mul_one]
  let RF : LinearMap.BilinForm ℚ (P.rootSpan ℚ) :=
    LinearMap.mk₂ ℚ (fun x y => ∑ β : h.root, P.coroot'In ℚ β x * P.coroot'In ℚ β y)
      (fun _ _ _ => by simp only [map_add, add_mul, Finset.sum_add_distrib])
      (fun _ _ _ => by simp only [map_smul, smul_eq_mul, mul_assoc, Finset.mul_sum])
      (fun _ _ _ => by simp only [map_add, mul_add, Finset.sum_add_distrib])
      (fun _ _ _ => by
        simp only [map_smul, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)
  have hRF_symm : ∀ x y, RF x y = RF y x := fun x y =>
    Finset.sum_congr rfl fun β _ => mul_comm _ _
  have hRF_refl : ∀ (i : h.root) (x y : P.rootSpan ℚ),
      RF ⟨P.reflection i (x : Dual ℂ h), hW_pres_Q (RootPairing.weylGroup.ofIdx P i) x⟩
         ⟨P.reflection i (y : Dual ℂ h), hW_pres_Q (RootPairing.weylGroup.ofIdx P i) y⟩ = RF x y := by
    intro i x y
    change ∑ β : h.root, P.coroot'In ℚ β _ * P.coroot'In ℚ β _ =
      ∑ β : h.root, P.coroot'In ℚ β x * P.coroot'In ℚ β y
    refine Fintype.sum_equiv (P.reflectionPerm i) _ _ fun β => ?_
    have hcor : ∀ z : P.rootSpan ℚ,
        P.coroot'In ℚ β ⟨P.reflection i (z : Dual ℂ h), hW_pres_Q (RootPairing.weylGroup.ofIdx P i) z⟩ =
          P.coroot'In ℚ (P.reflectionPerm i β) z := fun z => by
      apply FaithfulSMul.algebraMap_injective ℚ ℂ
      rw [P.algebraMap_coroot'In_apply, P.algebraMap_coroot'In_apply]
      change (P.reflection i (z : Dual ℂ h)) (P.coroot β) = (z : Dual ℂ h) (P.coroot (P.reflectionPerm i β))
      rw [P.reflection_apply, P.coroot_reflectionPerm, P.coreflection_apply]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul]
      change z.1 (P.coroot β) - z.1 (P.coroot i) * (P.root i) (P.coroot β) =
        z.1 (P.coroot β) - (P.root i) (P.coroot β) * z.1 (P.coroot i)
      ring
    rw [hcor x, hcor y]
  have hRF_root : ∀ (x : P.rootSpan ℚ) (i : h.root),
      2 * RF x (P.rootSpanMem ℚ i) =
        P.coroot'In ℚ i x * RF (P.rootSpanMem ℚ i) (P.rootSpanMem ℚ i) := by
    intro x i
    have h1 := hRF_refl i x (P.rootSpanMem ℚ i)
    have hri : (⟨P.reflection i (P.root i),
        hW_pres_Q (RootPairing.weylGroup.ofIdx P i) (P.rootSpanMem ℚ i)⟩ : P.rootSpan ℚ) =
        -(P.rootSpanMem ℚ i) := Subtype.ext (P.reflection_apply_self i)
    rw [hreflQ_eq i x, hri] at h1
    simp only [map_sub, map_smul, map_neg, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul] at h1
    linarith
  let K : ℕ := Nat.ceil (RF ΛQ ΛQ)
  let domSet : Set (P.rootSpan ℚ) :=
    {ν | ∀ i : B.support, ∃ n : ℕ, n ≤ K ∧ P.coroot'In ℚ i.1 ν = (n : ℚ)}
  have hdomSet_fin : domSet.Finite := by
    let Φ : P.rootSpan ℚ →ₗ[ℚ] (B.support → ℚ) :=
      { toFun := fun x i => P.coroot'In ℚ i.1 x
        map_add' := fun x y => by ext i; simp
        map_smul' := fun c x => by ext i; simp }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      apply Subtype.ext
      apply B.toCoweightBasis.ext
      intro i
      have hi0 : P.coroot'In ℚ i.1 x = 0 := congr_fun hx i
      have h0 : (algebraMap ℚ ℂ) (P.coroot'In ℚ i.1 x) = 0 := by rw [hi0, map_zero]
      rw [P.algebraMap_coroot'In_apply] at h0
      simpa [P] using h0
    let finMap : (B.support → Fin (K + 1)) → (B.support → ℚ) := fun f i => ((f i).val : ℚ)
    have himg : Φ '' domSet ⊆ Set.range finMap := by
      rintro _ ⟨ν, hν, rfl⟩
      choose n hnK hneq using hν
      refine ⟨fun i => ⟨n i, Nat.lt_succ_of_le (hnK i)⟩, ?_⟩
      ext i; exact (hneq i).symm
    exact Set.Finite.of_finite_image ((Set.finite_range finMap).subset himg) hΦ_inj.injOn
  let allWtsSet : Set (h → ℂ) :=
    (fun p : Wb × P.rootSpan ℚ => ((p.1.1⁻¹ • (p.2 : Dual ℂ h) : Dual ℂ h) : h → ℂ)) ''
      (Set.univ ×ˢ domSet)
  have hallWts_fin : allWtsSet.Finite := (Set.finite_univ.prod hdomSet_fin).image _
  have hL_wt_mem_all : ∀ χ : h → ℂ, LieModule.weightSpace L χ ≠ ⊥ → χ ∈ allWtsSet := by
    intro χ hχ
    obtain ⟨k, hk⟩ := irred.weights_le χ hχ
    let ν₀ : P.rootSpan ℚ := ΛQ - ∑ i ∈ B.support, (k i : ℚ) • P.rootSpanMem ℚ i
    have hν₀_coe : ((ν₀ : Dual ℂ h) : h → ℂ) = χ := by
      rw [hk]; ext x
      simp only [ν₀, Submodule.coe_sub, Submodule.coe_sum, SetLike.val_smul,
        LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ΛQ]
      refine congrArg (Λ x - ·) (Finset.sum_congr rfl fun i _ => ?_)
      change ((k i : ℚ) • (i.1 : Dual ℂ h)) x = (k i : ℂ) * i.1 x
      rw [← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_natCast, LinearMap.smul_apply, smul_eq_mul]
      rfl
    obtain ⟨w, _, hw_max⟩ := Finset.exists_max_image (Finset.univ : Finset Wb)
      (fun w' => htQ (actQ w' ν₀)) Finset.univ_nonempty
    let νp : P.rootSpan ℚ := actQ w ν₀
    have hνp_wt : LieModule.weightSpace L ((νp : Dual ℂ h) : h → ℂ) ≠ ⊥ :=
      hWb_pres w (ν₀ : Dual ℂ h) (by rwa [hν₀_coe])
    have hνp_dom : ∀ i : B.support, 0 ≤ P.coroot'In ℚ i.1 νp := by
      intro i
      by_contra hlt; push Not at hlt
      let si : Wb := ⟨RootPairing.weylGroup.ofIdx P i.1,
        Subgroup.subset_closure ⟨i, Set.mem_univ _, rfl⟩⟩
      have hge := hw_max (si * w) (Finset.mem_univ _)
      have hact : actQ (si * w) ν₀ =
          ⟨P.reflection i.1 (νp : Dual ℂ h), hW_pres_Q (RootPairing.weylGroup.ofIdx P i.1) νp⟩ := by
        apply Subtype.ext
        change (si.1 * w.1) • (ν₀ : Dual ℂ h) = P.reflection i.1 (w.1 • (ν₀ : Dual ℂ h))
        rw [mul_smul]; rfl
      rw [hact, hhtQ_refl i νp] at hge
      linarith
    have hνp_nat : ∀ i : B.support, ∃ n : ℕ, P.coroot'In ℚ i.1 νp = (n : ℚ) := by
      intro i
      obtain ⟨z, hz⟩ := (hL_reflect_wt i.1 i.2 (νp : Dual ℂ h) hνp_wt).1
      have hz_rat : P.coroot'In ℚ i.1 νp = (z : ℚ) := by
        apply FaithfulSMul.algebraMap_injective ℚ ℂ
        rw [P.algebraMap_coroot'In_apply]; simpa [P] using hz
      have hz0 : 0 ≤ z := by have := hνp_dom i; rw [hz_rat] at this; exact_mod_cast this
      exact ⟨z.toNat, by rw [hz_rat]; exact_mod_cast (Int.toNat_of_nonneg hz0).symm⟩
    obtain ⟨kp, hkp⟩ := irred.weights_le ((νp : Dual ℂ h) : h → ℂ) hνp_wt
    have hdiff_Q : ΛQ - νp = ∑ i ∈ B.support, (kp i : ℚ) • P.rootSpanMem ℚ i := by
      apply Subtype.ext; ext x
      have hx := congr_fun hkp x
      simp only [Submodule.coe_sub, Submodule.coe_sum, SetLike.val_smul,
        LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply, ΛQ]
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx
      have h1 : Λ x - (νp : Dual ℂ h) x = ∑ i ∈ B.support, (kp i : ℂ) * i.1 x := by
        linear_combination -hx
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (kp i : ℂ) * i.1 x = ((kp i : ℚ) • (i.1 : Dual ℂ h)) x
      rw [← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_natCast, LinearMap.smul_apply, smul_eq_mul]
      rfl
    have hRF_le : RF νp νp ≤ RF ΛQ ΛQ := by
      have hsub_eq : RF ΛQ ΛQ - RF νp νp = RF (ΛQ + νp) (ΛQ - νp) := by
        simp only [map_add, map_sub, LinearMap.add_apply]
        have hsym := hRF_symm νp ΛQ; linarith
      have hnonneg : 0 ≤ RF (ΛQ + νp) (ΛQ - νp) := by
        rw [hdiff_Q, map_sum]
        refine Finset.sum_nonneg fun i hi => ?_
        rw [map_smul, smul_eq_mul]
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        have h2 := hRF_root (ΛQ + νp) i
        have hcor_nonneg : 0 ≤ P.coroot'In ℚ i (ΛQ + νp) := by
          rw [map_add]
          have hΛi : 0 ≤ P.coroot'In ℚ i ΛQ := by
            obtain ⟨m, hm⟩ := hΛ_dom i hi
            have hq : P.coroot'In ℚ i ΛQ = (m : ℚ) := by
              apply FaithfulSMul.algebraMap_injective ℚ ℂ
              rw [P.algebraMap_coroot'In_apply]; simpa [P, ΛQ] using hm
            rw [hq]; exact Nat.cast_nonneg m
          exact add_nonneg hΛi (hνp_dom ⟨i, hi⟩)
        have hlen_pos : 0 < RF (P.rootSpanMem ℚ i) (P.rootSpanMem ℚ i) := by
          have hci : P.coroot'In ℚ i (P.rootSpanMem ℚ i) = 2 := by
            rw [P.coroot'In_rootSpanMem_eq_pairingIn, P.pairingIn_same]
          have hle2 : (2 : ℚ) * 2 ≤ RF (P.rootSpanMem ℚ i) (P.rootSpanMem ℚ i) := by
            rw [← hci]
            exact Finset.single_le_sum (f := fun β : h.root =>
              P.coroot'In ℚ β (P.rootSpanMem ℚ i) * P.coroot'In ℚ β (P.rootSpanMem ℚ i))
              (fun β _ => mul_self_nonneg _) (Finset.mem_univ i)
          linarith
        linarith [mul_nonneg hcor_nonneg (le_of_lt hlen_pos)]
      linarith
    have hνp_domSet : νp ∈ domSet := by
      intro i
      obtain ⟨n, hn⟩ := hνp_nat i
      refine ⟨n, ?_, hn⟩
      have hsq_le : (n : ℚ) * (n : ℚ) ≤ RF νp νp := by
        rw [← hn]
        exact Finset.single_le_sum (f := fun β : h.root => P.coroot'In ℚ β νp * P.coroot'In ℚ β νp)
          (fun β _ => mul_self_nonneg _) (Finset.mem_univ i.1)
      have hn_le_sq : (n : ℚ) ≤ (n : ℚ) * (n : ℚ) := by exact_mod_cast Nat.le_mul_self n
      exact_mod_cast le_trans hn_le_sq (le_trans hsq_le (le_trans hRF_le (Nat.le_ceil _)))
    refine ⟨(w, νp), ⟨Set.mem_univ w, hνp_domSet⟩, ?_⟩
    change ((w.1⁻¹ • (w.1 • (ν₀ : Dual ℂ h)) : Dual ℂ h) : h → ℂ) = χ
    rw [inv_smul_smul, hν₀_coe]
  have hL_fin : FiniteDimensional ℂ L := by
    let Fset : Finset (h → ℂ) := hallWts_fin.toFinset
    have htop_eq : (⨆ χ ∈ Fset, (LieModule.weightSpace L χ).toSubmodule) = ⊤ := by
      rw [eq_top_iff, ← LieSubmodule.top_toSubmodule (R := ℂ) (L := h), ← irred.weightSpace_span,
        LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun χ => ?_
      by_cases hbot : LieModule.weightSpace L χ = ⊥
      · rw [hbot]; exact bot_le
      · exact le_iSup₂_of_le χ (hallWts_fin.mem_toFinset.mpr (hL_wt_mem_all χ hbot)) le_rfl
    have hfin_sup : ∀ s : Finset (h → ℂ),
        FiniteDimensional ℂ ↥(⨆ χ ∈ s, (LieModule.weightSpace L χ).toSubmodule) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        have hbot : (⨆ χ ∈ (∅ : Finset (h → ℂ)), (LieModule.weightSpace L χ).toSubmodule) = ⊥ := by
          simp
        rw [hbot]; infer_instance
      | @insert χ t hχt iht =>
        rw [Finset.iSup_insert]
        have : FiniteDimensional ℂ (LieModule.weightSpace L χ).toSubmodule := irred.weightSpace_fin χ
        have : FiniteDimensional ℂ ↥(⨆ χ' ∈ t, (LieModule.weightSpace L χ').toSubmodule) := iht
        exact Submodule.finiteDimensional_sup _ _
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ L) := htop_eq ▸ hfin_sup Fset
    exact Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℂ L) ≃ₗ[ℂ] L)
  exact ⟨{
    V := L
    instAddCommGroup := inferInstance
    instModule := inferInstance
    instLieRingModule := inferInstance
    instLieModule := inferInstance
    instFiniteDimensional := hL_fin
    instIsIrreducible := inferInstance
    v₀ := irred.v₀
    v₀_ne_zero := irred.v₀_ne_zero
    v₀_weight := irred.v₀_weight
    v₀_killed_pos := irred.v₀_killed_pos
    weightSpace_span := irred.weightSpace_span
    weights_le := irred.weights_le
    top_weightSpace_eq := irred.top_weightSpace_eq
  }⟩

end FiniteDimHWM

end OMA_HWM

namespace OMA_Mult1

open OMA_Cartan OMA_HWM

section LinearAlgebraHelpers

/-- A finite family of nonzero ℚ-linear functionals on a ℚ-vector space has a common non-zero point. -/
lemma exists_forall_ne_zero_rat {E ι : Type*} [AddCommGroup E] [Module ℚ E] [Finite ι]
    (f : ι → (E →ₗ[ℚ] ℚ)) (hf : ∀ i, f i ≠ 0) :
    ∃ x : E, ∀ i, f i x ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ x : E, ∀ i ∈ s, f i x ≠ 0 by
    obtain ⟨x, hx⟩ := this Finset.univ
    exact ⟨x, fun i => hx i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i t hit ih =>
    obtain ⟨x, hx⟩ := ih
    by_cases hix : f i x ≠ 0
    · refine ⟨x, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjt
      · exact hix
      · exact hx j hjt
    · push Not at hix
      have hex_y : ∃ y : E, f i y ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hf i (LinearMap.ext hall)
      obtain ⟨y, hy⟩ := hex_y
      -- For each j ∈ t, at most one q ∈ ℚ makes f j (x + q • y) = 0
      let bad : Finset ℚ := (insert (0 : ℚ) (t.image fun j => -(f j x) / (f j y)))
      obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset bad
      have hq0 : q ≠ 0 := fun h => hq (h ▸ Finset.mem_insert_self _ _)
      refine ⟨x + q • y, fun j hj => ?_⟩
      rw [map_add, map_smul, smul_eq_mul]
      rcases Finset.mem_insert.mp hj with rfl | hjt
      · rw [hix, zero_add]; exact mul_ne_zero hq0 hy
      · intro h0
        by_cases hjy : f j y = 0
        · rw [hjy, mul_zero, add_zero] at h0
          exact hx j hjt h0
        · have hq_eq : q = -(f j x) / (f j y) := by
            apply eq_div_of_mul_eq hjy
            linarith
          apply hq
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjt, hq_eq.symm⟩)

/-- If a linear endomorphism `f` is diagonalizable (`⨆ μ, f.eigenspace μ = ⊤`), then any
`f`-invariant subspace `E` is spanned by its intersections with the eigenspaces of `f`. -/
lemma invariant_subspace_eq_iSup_inf_eigenspace {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : Module.End ℂ W) (hdiag : (⨆ μ : ℂ, f.eigenspace μ) = ⊤)
    (E : Submodule ℂ W) (hE : ∀ v ∈ E, f v ∈ E) :
    E = ⨆ μ : ℂ, E ⊓ f.eigenspace μ := by
  classical
  have key : ∀ (t : Finset ℂ) (μ₀ : ℂ) (w₀ : W) (g : ℂ → W),
      μ₀ ∉ t → w₀ ∈ f.eigenspace μ₀ → (∀ μ ∈ t, g μ ∈ f.eigenspace μ) →
      w₀ + ∑ μ ∈ t, g μ ∈ E → w₀ ∈ E := by
    intro t
    induction t using Finset.induction with
    | empty => intro μ₀ w₀ g _ _ _ hm; simpa using hm
    | @insert μ₁ t' hμ₁t' iht =>
      intro μ₀ w₀ g hnot hw₀ hg hm
      have hne : μ₀ ≠ μ₁ := fun h => hnot (h ▸ Finset.mem_insert_self μ₁ t')
      have hdiff : μ₀ - μ₁ ≠ 0 := sub_ne_zero.mpr hne
      have hm1 : f (w₀ + ∑ μ ∈ insert μ₁ t', g μ) - μ₁ • (w₀ + ∑ μ ∈ insert μ₁ t', g μ) ∈ E :=
        sub_mem (hE _ hm) (Submodule.smul_mem E μ₁ hm)
      rw [Finset.sum_insert hμ₁t'] at hm1
      have hw₀f : f w₀ = μ₀ • w₀ := Module.End.mem_eigenspace_iff.mp hw₀
      have hg1f : f (g μ₁) = μ₁ • g μ₁ :=
        Module.End.mem_eigenspace_iff.mp (hg μ₁ (Finset.mem_insert_self μ₁ t'))
      have hgf : ∀ μ ∈ t', f (g μ) = μ • g μ := fun μ hμ =>
        Module.End.mem_eigenspace_iff.mp (hg μ (Finset.mem_insert_of_mem hμ))
      have hcalc : f (w₀ + (g μ₁ + ∑ μ ∈ t', g μ)) - μ₁ • (w₀ + (g μ₁ + ∑ μ ∈ t', g μ)) =
          (μ₀ - μ₁) • w₀ + ∑ μ ∈ t', (μ - μ₁) • g μ := by
        rw [map_add, map_add, map_sum, hw₀f, hg1f, smul_add, smul_add, Finset.smul_sum]
        have hsum_eq : ∑ μ ∈ t', f (g μ) = ∑ μ ∈ t', μ • g μ :=
          Finset.sum_congr rfl fun μ hμ => hgf μ hμ
        rw [hsum_eq]
        have hsub : ∑ μ ∈ t', (μ - μ₁) • g μ = (∑ μ ∈ t', μ • g μ) - ∑ μ ∈ t', μ₁ • g μ := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => sub_smul _ _ _
        rw [hsub, sub_smul]; abel
      rw [hcalc] at hm1
      have hsc : (μ₀ - μ₁) • w₀ ∈ E :=
        iht μ₀ ((μ₀ - μ₁) • w₀) (fun μ => (μ - μ₁) • g μ)
          (fun h => hnot (Finset.mem_insert_of_mem h))
          (Submodule.smul_mem _ _ hw₀)
          (fun μ hμ => Submodule.smul_mem _ _ (hg μ (Finset.mem_insert_of_mem hμ))) hm1
      have hres := Submodule.smul_mem E (μ₀ - μ₁)⁻¹ hsc
      rwa [smul_smul, inv_mul_cancel₀ hdiff, one_smul] at hres
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  intro v hv
  have hv_top : v ∈ ⨆ μ : ℂ, f.eigenspace μ := by rw [hdiag]; trivial
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hv_top
  obtain ⟨g, hg_mem, rfl⟩ := hv_top
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have hcomp : g μ ∈ E := key (g.support.erase μ) μ (g μ) g (Finset.notMem_erase μ _)
    (hg_mem μ) (fun μ' _ => hg_mem μ') (by rwa [Finset.add_sum_erase _ _ hμ])
  exact Submodule.mem_iSup_of_mem μ ⟨hcomp, hg_mem μ⟩

/-- Simultaneous diagonalization of a finite commuting family of diagonalizable endomorphisms. -/
lemma simultaneous_diag_finset {W ι : Type*} [AddCommGroup W] [Module ℂ W]
    (T : ι → Module.End ℂ W)
    (hcomm : ∀ i j, Commute (T i) (T j))
    (hdiag : ∀ i, (⨆ μ : ℂ, (T i).eigenspace μ) = ⊤) :
    ∀ s : Finset ι, (⨆ χ : ι → ℂ, ⨅ i ∈ s, (T i).eigenspace (χ i)) = ⊤ := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
    rw [eq_top_iff]
    intro v _
    refine Submodule.mem_iSup_of_mem (0 : ι → ℂ) ?_
    simp
  | @insert i t hit ih =>
    rw [eq_top_iff, ← ih]
    refine iSup_le fun χ => ?_
    let E : Submodule ℂ W := ⨅ j ∈ t, (T j).eigenspace (χ j)
    have hE_inv : ∀ v ∈ E, T i v ∈ E := by
      intro v hv
      simp only [E, Submodule.mem_iInf] at hv ⊢
      intro j hj
      rw [Module.End.mem_eigenspace_iff]
      have h1 : T j (T i v) = T i (T j v) := LinearMap.congr_fun (hcomm j i).eq v
      rw [h1, Module.End.mem_eigenspace_iff.mp (hv j hj), map_smul]
    change E ≤ _
    rw [invariant_subspace_eq_iSup_inf_eigenspace (T i) (hdiag i) E hE_inv]
    refine iSup_le fun μ => ?_
    let χ' : ι → ℂ := Function.update χ i μ
    refine le_trans ?_ (le_iSup (fun f : ι → ℂ => ⨅ j ∈ insert i t, (T j).eigenspace (f j)) χ')
    intro v ⟨hvE, hvμ⟩
    simp only [Submodule.mem_iInf]
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjt
    · simpa [χ'] using hvμ
    · have hne : j ≠ i := fun h => hit (h ▸ hjt)
      change v ∈ ⨅ j ∈ t, (T j).eigenspace (χ j) at hvE
      simp only [Submodule.mem_iInf] at hvE
      simpa [χ', hne] using hvE j hjt

end LinearAlgebraHelpers

section CartanWeightDecomp

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
variable (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

/-- Every finite-dimensional g-module W decomposes into true h-weight spaces with integral weights. -/
lemma finiteDim_weightSpace_decomp_and_integral
    (h_sl2 : ∀ {L W : Type} [LieRing L] [LieAlgebra ℂ L]
      [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
      [FiniteDimensional ℂ W] {h' e' f' : L}, IsSl2Triple h' e' f' →
      (⨆ μ : ℂ, (toEnd ℂ L W h').eigenspace μ) = ⊤ ∧
      (∀ c : ℂ, (toEnd ℂ L W h').HasEigenvalue c → ∃ z : ℤ, (z : ℂ) = c) ∧
      (∀ (k : ℕ) (w : W), w ≠ 0 → ⁅h', w⁆ = (k : ℂ) • w → (toEnd ℂ L W f' ^ k) w ≠ 0) ∧
      (∀ (k : ℕ) (w : W), w ≠ 0 → ⁅h', w⁆ = (-(k : ℂ)) • w → (toEnd ℂ L W e' ^ k) w ≠ 0))
    {W : Type} [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [FiniteDimensional ℂ W] :
    (⨆ lam : Dual ℂ h, LieModule.weightSpace W (lam : h → ℂ)) = ⊤ ∧
    ∀ (lam : Dual ℂ h), LieModule.weightSpace W (lam : h → ℂ) ≠ ⊥ →
      ∀ α : h.root, ∃ z : ℤ, lam (IsKilling.coroot α.1) = (z : ℂ) := by
  classical
  let P := IsKilling.rootSystem h
  -- For each root α, coroot α is diagonalizable on W with integer eigenvalues
  have hcor_diag : ∀ α : h.root,
      (⨆ μ : ℂ, (toEnd ℂ g W (IsKilling.coroot α.1 : g)).eigenspace μ) = ⊤ ∧
      ∀ c : ℂ, (toEnd ℂ g W (IsKilling.coroot α.1 : g)).HasEigenvalue c → ∃ z : ℤ, (z : ℂ) = c := by
    intro α
    have hα : α.1.IsNonZero := LieSubalgebra.isNonZero_coe_root α
    obtain ⟨hh, ee, ff, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
    obtain rfl := ht.h_eq_coroot hα he hf
    have hres := h_sl2 (L := g) (W := W) ht
    exact ⟨hres.1, hres.2.1⟩
  let T : h.root → Module.End ℂ W := fun α => toEnd ℂ g W (IsKilling.coroot α.1 : g)
  have hT_comm : ∀ α β : h.root, Commute (T α) (T β) := by
    intro α β
    ext w
    simp only [T, Module.End.mul_apply, toEnd_apply_apply]
    have hbr : ⁅(IsKilling.coroot α.1 : g), (IsKilling.coroot β.1 : g)⁆ = 0 :=
      congr_arg Subtype.val (trivial_lie_zero _ _ (IsKilling.coroot α.1) (IsKilling.coroot β.1))
    rw [leibniz_lie, hbr, zero_lie, zero_add]
  have hsim := simultaneous_diag_finset T hT_comm (fun α => (hcor_diag α).1) Finset.univ
  have hspan_cor : Submodule.span ℂ (Set.range (fun α : h.root => IsKilling.coroot α.1)) = ⊤ :=
    RootPairing.IsRootSystem.span_coroot_eq_top (P := P)
  have hdecomp : (⨆ lam : Dual ℂ h, LieModule.weightSpace W (lam : h → ℂ)) = ⊤ := by
    apply LieSubmodule.toSubmodule_injective
    rw [LieSubmodule.top_toSubmodule, eq_top_iff, ← hsim, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ => ?_
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0]; exact zero_mem _
    · -- On the simultaneous eigenspace of coroots containing nonzero w, define lam : Dual ℂ h
      have hact_cor : ∀ α : h.root, ⁅(IsKilling.coroot α.1 : g), w⁆ = χ α • w := by
        intro α
        simp only [Submodule.mem_iInf, Finset.mem_univ, iInf_pos] at hw
        exact Module.End.mem_eigenspace_iff.mp (hw α)
      have hact_all : ∀ x : h, ∃ c : ℂ, ⁅(x : g), w⁆ = c • w := by
        intro x
        have hx : x ∈ Submodule.span ℂ (Set.range (fun α : h.root => IsKilling.coroot α.1)) := by
          rw [hspan_cor]; trivial
        induction hx using Submodule.span_induction with
        | zero => exact ⟨0, by simp⟩
        | add a b _ _ ha hb =>
          obtain ⟨ca, hca⟩ := ha; obtain ⟨cb, hcb⟩ := hb
          exact ⟨ca + cb, by change ⁅(a : g) + (b : g), w⁆ = _; rw [add_lie, hca, hcb, add_smul]⟩
        | smul r a _ ha =>
          obtain ⟨ca, hca⟩ := ha
          exact ⟨r * ca, by change ⁅r • (a : g), w⁆ = _; rw [smul_lie, hca, smul_smul]⟩
        | mem z hz =>
          rcases hz with ⟨α, rfl⟩
          exact ⟨χ α, hact_cor α⟩
      choose lamFun hlamFun using hact_all
      let lam : Dual ℂ h :=
        { toFun := lamFun
          map_add' := fun x y => by
            have h1 : lamFun (x + y) • w = (lamFun x + lamFun y) • w := by
              rw [← hlamFun (x + y), add_smul, ← hlamFun x, ← hlamFun y]
              change ⁅(x : g) + (y : g), w⁆ = ⁅(x : g), w⁆ + ⁅(y : g), w⁆
              exact add_lie _ _ _
            exact smul_left_injective ℂ hw0 h1
          map_smul' := fun c x => by
            have h1 : lamFun (c • x) • w = (c * lamFun x) • w := by
              rw [← hlamFun (c • x), mul_smul, ← hlamFun x]
              change ⁅c • (x : g), w⁆ = c • ⁅(x : g), w⁆
              exact smul_lie _ _ _
            exact smul_left_injective ℂ hw0 h1 }
      refine Submodule.mem_iSup_of_mem lam ?_
      exact (LieModule.mem_weightSpace (lam : h → ℂ) w).mpr hlamFun
  refine ⟨hdecomp, fun lam hlam α => ?_⟩
  have hex : ∃ w : W, w ∈ LieModule.weightSpace W (lam : h → ℂ) ∧ w ≠ 0 := by
    by_contra hall; push Not at hall
    exact hlam (eq_bot_iff.mpr fun w hw => hall w hw)
  obtain ⟨w, hw, hw0⟩ := hex
  have hev : (toEnd ℂ g W (IsKilling.coroot α.1 : g)).HasEigenvector (lam (IsKilling.coroot α.1)) w :=
    ⟨Module.End.mem_eigenspace_iff.mpr ((LieModule.mem_weightSpace (lam : h → ℂ) w).mp hw (IsKilling.coroot α.1)),
     hw0⟩
  obtain ⟨z, hz⟩ := (hcor_diag α).2 _ (Module.End.hasEigenvalue_of_hasEigenvector hev)
  exact ⟨z, hz.symm⟩

end CartanWeightDecomp

section StandaloneInterfaces

instance {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g] {θ : g ≃ₗ⁅ℂ⁆ g} (tsc : ThetaStableCartan θ) :
    tsc.h.IsCartanSubalgebra := tsc.h_cartan
instance {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g] {θ : g ≃ₗ⁅ℂ⁆ g} (tsc : ThetaStableCartan θ) :
    IsLieAbelian tsc.t := tsc.t_abelian
instance {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g] {θ : g ≃ₗ⁅ℂ⁆ g} (tsc : ThetaStableCartan θ) :
    tsc.ts.IsCartanSubalgebra := tsc.ts_cartan

noncomputable instance instModuleRatLieSubalgebra {g : Type} [LieRing g] [LieAlgebra ℂ g]
    [Module ℚ g] [IsScalarTower ℚ ℂ g] (L : LieSubalgebra ℂ g) : Module ℚ L :=
  (L.toSubmodule.restrictScalars ℚ).module

instance instIsScalarTowerRatLieSubalgebra {g : Type} [LieRing g] [LieAlgebra ℂ g]
    [Module ℚ g] [IsScalarTower ℚ ℂ g] (L : LieSubalgebra ℂ g) : IsScalarTower ℚ ℂ L :=
  ⟨fun q c x => Subtype.ext (smul_assoc q c (x : g))⟩

lemma mem_weightSpace_component_single
    {H W : Type*} [LieRing H] [LieAlgebra ℂ H] [IsLieAbelian H]
    [AddCommGroup W] [Module ℂ W] [LieRingModule H W] [LieModule ℂ H W]
    (N : LieSubmodule ℂ H W) (t : Finset (H → ℂ))
    (χ₀ : H → ℂ) (w₀ : W) (f : (H → ℂ) → W)
    (hnot : χ₀ ∉ t)
    (hw₀ : w₀ ∈ LieModule.weightSpace W χ₀)
    (hf : ∀ χ ∈ t, f χ ∈ LieModule.weightSpace W χ)
    (hmem : w₀ + ∑ χ ∈ t, f χ ∈ N) :
    w₀ ∈ N := by
  classical
  induction t using Finset.induction generalizing w₀ f with
  | empty => simpa using hmem
  | @insert χ₁ t' hχ₁t' ih =>
    have hne : χ₀ ≠ χ₁ := fun h => hnot (h ▸ Finset.mem_insert_self χ₁ t')
    have hex : ∃ x : H, χ₀ x ≠ χ₁ x := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨x, hx⟩ := hex
    have hdiff : χ₀ x - χ₁ x ≠ 0 := sub_ne_zero.mpr hx
    have hm1 : ⁅x, w₀ + ∑ χ ∈ insert χ₁ t', f χ⁆ - χ₁ x • (w₀ + ∑ χ ∈ insert χ₁ t', f χ) ∈ N :=
      sub_mem (N.lie_mem hmem) (Submodule.smul_mem N.toSubmodule (χ₁ x) hmem)
    rw [Finset.sum_insert hχ₁t'] at hm1
    have hw₀x : ⁅x, w₀⁆ = χ₀ x • w₀ := (LieModule.mem_weightSpace χ₀ w₀).mp hw₀ x
    have hf1x : ⁅x, f χ₁⁆ = χ₁ x • f χ₁ :=
      (LieModule.mem_weightSpace χ₁ (f χ₁)).mp (hf χ₁ (Finset.mem_insert_self χ₁ t')) x
    have hfx : ∀ χ ∈ t', ⁅x, f χ⁆ = χ x • f χ := fun χ hχ =>
      (LieModule.mem_weightSpace χ (f χ)).mp (hf χ (Finset.mem_insert_of_mem hχ)) x
    have hcalc : ⁅x, w₀ + (f χ₁ + ∑ χ ∈ t', f χ)⁆ - χ₁ x • (w₀ + (f χ₁ + ∑ χ ∈ t', f χ)) =
        (χ₀ x - χ₁ x) • w₀ + ∑ χ ∈ t', (χ x - χ₁ x) • f χ := by
      rw [lie_add, lie_add, lie_sum, hw₀x, hf1x, smul_add, smul_add, Finset.smul_sum]
      have hsum_eq : ∑ χ ∈ t', ⁅x, f χ⁆ = ∑ χ ∈ t', χ x • f χ := Finset.sum_congr rfl fun χ hχ => hfx χ hχ
      rw [hsum_eq]
      have hsub : ∑ χ ∈ t', (χ x - χ₁ x) • f χ = (∑ χ ∈ t', χ x • f χ) - ∑ χ ∈ t', χ₁ x • f χ := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => sub_smul _ _ _
      rw [hsub, sub_smul]; abel
    rw [hcalc] at hm1
    have hsc : (χ₀ x - χ₁ x) • w₀ ∈ N :=
      ih ((χ₀ x - χ₁ x) • w₀) (fun χ => (χ x - χ₁ x) • f χ)
        (fun h => hnot (Finset.mem_insert_of_mem h))
        (Submodule.smul_mem _ _ hw₀)
        (fun χ hχ => Submodule.smul_mem _ _ (hf χ (Finset.mem_insert_of_mem hχ))) hm1
    have hres := Submodule.smul_mem N.toSubmodule (χ₀ x - χ₁ x)⁻¹ hsc
    rwa [smul_smul, inv_mul_cancel₀ hdiff, one_smul] at hres

lemma corootSpan_rat_basis {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [Module ℚ g] [IsScalarTower ℚ ℂ g]
    [IsKilling ℂ g] (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (B : (IsKilling.rootSystem h).Base) :
    LinearIndependent ℚ (fun i : B.support => (IsKilling.rootSystem h).corootSpanMem ℚ i.1) ∧
    Submodule.span ℚ (Set.range (fun i : B.support => (IsKilling.rootSystem h).corootSpanMem ℚ i.1)) = ⊤ := by
  let P := IsKilling.rootSystem h
  have hli : LinearIndependent ℚ (fun i : B.support => P.corootSpanMem ℚ i.1) := by
    have := (B.linearIndepOn_coroot).restrict_scalars' ℚ
    exact (LinearMap.linearIndependent_iff (P.corootSpan ℚ).subtype (Submodule.ker_subtype _)).mp this
  have hsp : Submodule.span ℚ (Set.range (fun i : B.support => P.corootSpanMem ℚ i.1)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ -
    have hy' : y ∈ Submodule.span ℚ (P.coroot '' (B.support : Set h.root)) := by
      have h1 : P.corootSpan ℚ = Submodule.span ℚ (P.coroot '' (B.support : Set h.root)) := by
        change Submodule.span ℚ (Set.range P.coroot) = _
        rw [← Submodule.span_span_of_tower (R := ℤ), ← B.span_int_coroot_support, Submodule.span_span_of_tower]
      rwa [← h1]
    have hmem : ∀ z (hz : z ∈ Submodule.span ℚ (P.coroot '' (B.support : Set h.root))),
        (⟨z, Submodule.span_mono (Set.image_subset_range _ _) hz⟩ : P.corootSpan ℚ) ∈
        Submodule.span ℚ (Set.range (fun i : B.support => P.corootSpanMem ℚ i.1)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | zero => exact zero_mem _
      | add _ _ _ _ iha ihb => exact add_mem iha ihb
      | smul c _ _ iha => exact Submodule.smul_mem _ c iha
      | mem w hw => rcases hw with ⟨i, hi, rfl⟩; exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    exact hmem y hy'
  exact ⟨hli, hsp⟩

lemma mem_corootSpan_rat_of_forall_root_rat {g : Type} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [Module ℚ g] [IsScalarTower ℚ ℂ g]
    [IsKilling ℂ g] (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (B : (IsKilling.rootSystem h).Base)
    (u : h) (hu : ∀ i ∈ B.support, ∃ q : ℚ, i.1 u = (q : ℂ)) :
    u ∈ (IsKilling.rootSystem h).corootSpan ℚ := by
  let P := IsKilling.rootSystem h
  let Φ : P.corootSpan ℚ →ₗ[ℚ] (B.support → ℚ) :=
    { toFun := fun x i => P.root'In ℚ i.1 x
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    have hdual : ∀ φ : Dual ℂ h, φ x.1 = 0 := by
      have hsp' : Submodule.span ℂ (Set.range (fun i : B.support => P.root i.1)) = ⊤ := by
        have hr : Set.range (fun i : B.support => P.root i.1) = Set.range B.toWeightBasis := by
          ext z; constructor
          · rintro ⟨i, rfl⟩; exact ⟨i, B.toWeightBasis_apply i⟩
          · rintro ⟨i, rfl⟩; exact ⟨i, (B.toWeightBasis_apply i).symm⟩
        rw [hr, B.toWeightBasis.span_eq]
      intro φ
      have hφ : φ ∈ Submodule.span ℂ (Set.range (fun i : B.support => P.root i.1)) := by rw [hsp']; trivial
      induction hφ using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ ha hb => simp [ha, hb]
      | smul c _ _ ha => simp [ha]
      | mem z hz =>
        rcases hz with ⟨i, rfl⟩
        have h0 : P.root'In ℚ i.1 x = 0 := congr_fun hx i
        have h1 : (algebraMap ℚ ℂ) (P.root'In ℚ i.1 x) = 0 := by rw [h0, map_zero]
        rw [P.algebraMap_root'In_apply] at h1
        simpa [P] using h1
    exact Module.evalEquiv ℂ h |>.injective (LinearMap.ext fun φ => by simpa [Module.evalEquiv] using hdual φ)
  obtain ⟨hli, hsp⟩ := corootSpan_rat_basis h B
  let bQ : Module.Basis B.support ℚ (P.corootSpan ℚ) := Module.Basis.mk hli (by rw [hsp])
  have hfin1 : finrank ℚ (P.corootSpan ℚ) = B.support.card := by
    rw [Module.finrank_eq_card_basis bQ, Fintype.card_coe]
  have hfin2 : finrank ℚ (B.support → ℚ) = B.support.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hΦ_surj : Function.Surjective Φ :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin1.trans hfin2.symm) |>.mp hΦ_inj
  choose qVal hqVal using fun i : B.support => hu i.1 i.2
  obtain ⟨x, hx⟩ := hΦ_surj qVal
  have hx_eq : x.1 = u := by
    have hdual : ∀ φ : Dual ℂ h, φ (x.1 - u) = 0 := by
      have hsp' : Submodule.span ℂ (Set.range (fun i : B.support => P.root i.1)) = ⊤ := by
        have hr : Set.range (fun i : B.support => P.root i.1) = Set.range B.toWeightBasis := by
          ext z; constructor
          · rintro ⟨i, rfl⟩; exact ⟨i, B.toWeightBasis_apply i⟩
          · rintro ⟨i, rfl⟩; exact ⟨i, (B.toWeightBasis_apply i).symm⟩
        rw [hr, B.toWeightBasis.span_eq]
      intro φ
      have hφ : φ ∈ Submodule.span ℂ (Set.range (fun i : B.support => P.root i.1)) := by rw [hsp']; trivial
      induction hφ using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ ha hb => simp [ha, hb]
      | smul c _ _ ha => simp [ha]
      | mem z hz =>
        rcases hz with ⟨i, rfl⟩
        rw [map_sub, sub_eq_zero]
        have h1 := congr_arg (algebraMap ℚ ℂ) (congr_fun hx i)
        change (algebraMap ℚ ℂ) (P.root'In ℚ i.1 x) = (algebraMap ℚ ℂ) (qVal i) at h1
        rw [P.algebraMap_root'In_apply] at h1
        simpa [P, hqVal i] using h1
    exact sub_eq_zero.mp ((Module.evalEquiv ℂ h).injective
      (LinearMap.ext fun φ => by simpa [Module.evalEquiv] using hdual φ))
  exact hx_eq ▸ x.2

end StandaloneInterfaces

section KillingAndThetaHelpers

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
variable [Module ℚ g] [IsScalarTower ℚ ℂ g]
variable [LieAlgebra.IsSemisimple ℂ g]

omit [Module ℚ g] [IsScalarTower ℚ ℂ g] in
lemma killingForm_eq_sum_roots (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (x y : h) :
    killingForm ℂ g (x : g) (y : g) = ∑ α : h.root, α.1 x * α.1 y := by
  classical
  have h1 := LieModule.traceForm_eq_sum_finrank_nsmul' (K := ℂ) (L := h) (M := g)
  have h2 := LinearMap.congr_fun (LinearMap.congr_fun h1 x) y
  change killingForm ℂ g (x : g) (y : g) = _ at h2
  rw [h2]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    nsmul_eq_mul]
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hdim : finrank ℂ (genWeightSpace g α.1) = 1 :=
    IsKilling.finrank_rootSpace_eq_one α.1 (LieSubalgebra.isNonZero_coe_root α)
  simp only [hdim, Nat.cast_one, one_mul, smul_eq_mul]
  rfl

omit [FiniteDimensional ℂ g] [Module ℚ g] [IsScalarTower ℚ ℂ g] [LieAlgebra.IsSemisimple ℂ g] in
lemma killingForm_sl2_h_eq {hh ee ff : g} (ht : IsSl2Triple hh ee ff)
    (u : g) (c : ℂ) (hue : ⁅u, ee⁆ = c • ee) :
    2 * killingForm ℂ g hh u = killingForm ℂ g hh hh * c := by
  have hrel : ∀ (v : g) (d : ℂ), ⁅v, ee⁆ = d • ee →
      killingForm ℂ g hh v = d * killingForm ℂ g ff ee := by
    intro v d hve
    have hinv := LieModule.traceForm_lieInvariant ℂ g g ee ff v
    rw [ht.lie_e_f] at hinv
    have hev : ⁅ee, v⁆ = -(d • ee) := by rw [← lie_skew, hve]
    rw [hev, map_neg, map_smul, neg_neg, smul_eq_mul] at hinv
    exact hinv
  have h1 := hrel u c hue
  have h2 := hrel hh 2 (by simpa using ht.lie_h_e_smul ℂ)
  rw [h1, h2]; ring

structure ThetaRootData (θ : g ≃ₗ⁅ℂ⁆ g) (tsc : ThetaStableCartan θ) where
  θ_h : tsc.h ≃ₗ[ℂ] tsc.h
  θ_h_coe : ∀ x : tsc.h, (θ_h x : g) = θ (x : g)
  θ_h_invol : ∀ x : tsc.h, θ_h (θ_h x) = x
  θ_dual : Dual ℂ tsc.h ≃ₗ[ℂ] Dual ℂ tsc.h
  θ_dual_apply : ∀ (φ : Dual ℂ tsc.h) (x : tsc.h), θ_dual φ x = φ (θ_h x)
  θ_root : tsc.h.root ≃ tsc.h.root
  θ_root_invol : ∀ α : tsc.h.root, θ_root (θ_root α) = α
  θ_root_apply : ∀ (α : tsc.h.root) (x : tsc.h), (θ_root α).1 x = α.1 (θ_h x)
  θ_h_coroot : ∀ α : tsc.h.root, θ_h (IsKilling.coroot α.1) = IsKilling.coroot (θ_root α).1
  θ_h_Q : (IsKilling.rootSystem tsc.h).corootSpan ℚ ≃ₗ[ℚ] (IsKilling.rootSystem tsc.h).corootSpan ℚ
  θ_h_Q_coe : ∀ x, (θ_h_Q x : tsc.h) = θ_h (x : tsc.h)
  θ_dual_Q : (IsKilling.rootSystem tsc.h).rootSpan ℚ ≃ₗ[ℚ] (IsKilling.rootSystem tsc.h).rootSpan ℚ
  θ_dual_Q_coe : ∀ x, (θ_dual_Q x : Dual ℂ tsc.h) = θ_dual (x : Dual ℂ tsc.h)
  t_Q : Submodule ℚ ((IsKilling.rootSystem tsc.h).corootSpan ℚ)
  mem_t_Q_iff : ∀ x, x ∈ t_Q ↔ θ_h_Q x = x
  pairQ : (IsKilling.rootSystem tsc.h).rootSpan ℚ →ₗ[ℚ]
    (IsKilling.rootSystem tsc.h).corootSpan ℚ →ₗ[ℚ] ℚ
  algebraMap_pairQ : ∀ x y, algebraMap ℚ ℂ (pairQ x y) = (x : Dual ℂ tsc.h) (y : tsc.h)
  B_Q : LinearMap.BilinForm ℚ ((IsKilling.rootSystem tsc.h).corootSpan ℚ)
  B_Q_symm : B_Q.IsSymm
  B_Q_pos : ∀ x, x ≠ 0 → 0 < B_Q x x
  B_Q_nd : B_Q.Nondegenerate
  algebraMap_B_Q : ∀ x y, algebraMap ℚ ℂ (B_Q x y) = killingForm ℂ g ((x : tsc.h) : g) ((y : tsc.h) : g)
  B_Q_theta : ∀ x y, B_Q (θ_h_Q x) (θ_h_Q y) = B_Q x y
  H_reg : t_Q
  H_reg_ne : ∀ α : tsc.h.root, (IsKilling.rootSystem tsc.h).root'In ℚ α H_reg.1 ≠ 0

lemma exists_thetaRootData (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : ∀ x, θ (θ x) = x) (tsc : ThetaStableCartan θ) :
    Nonempty (ThetaRootData θ tsc) := by
  classical
  have : tsc.h.IsCartanSubalgebra := tsc.h_cartan
  let h := tsc.h
  let P := IsKilling.rootSystem h
  let θ_h : h ≃ₗ[ℂ] h :=
    { toFun := fun x => ⟨θ x.1, tsc.h_theta x.1 x.2⟩
      invFun := fun x => ⟨θ x.1, tsc.h_theta x.1 x.2⟩
      left_inv := fun x => Subtype.ext (hθ x.1)
      right_inv := fun x => Subtype.ext (hθ x.1)
      map_add' := fun x y => Subtype.ext (map_add θ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul θ c x.1) }
  have hθ_h_invol : ∀ x : h, θ_h (θ_h x) = x := fun x => Subtype.ext (hθ x.1)
  let θ_dual : Dual ℂ h ≃ₗ[ℂ] Dual ℂ h :=
    { toFun := fun φ => φ.comp θ_h.toLinearMap
      invFun := fun φ => φ.comp θ_h.toLinearMap
      left_inv := fun φ => by ext x; simp [hθ_h_invol]
      right_inv := fun φ => by ext x; simp [hθ_h_invol]
      map_add' := fun φ ψ => by ext x; simp
      map_smul' := fun c φ => by ext x; simp }
  have hθ_rootSpace : ∀ (α : h → ℂ) (v : g), v ∈ rootSpace h α →
      θ v ∈ rootSpace h (fun x => α (θ_h x)) := by
    intro α v hv
    rw [LieModule.mem_genWeightSpace] at hv ⊢
    intro x
    obtain ⟨k, hk⟩ := hv (θ_h x)
    refine ⟨k, ?_⟩
    have hpow : ∀ n : ℕ, ∀ w : g,
        ((toEnd ℂ h g x - α (θ_h x) • (1 : Module.End ℂ g)) ^ n) (θ w) =
        θ (((toEnd ℂ h g (θ_h x) - α (θ_h x) • (1 : Module.End ℂ g)) ^ n) w) := by
      intro n w
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ihn]
        simp only [LinearMap.sub_apply, toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply]
        change ⁅(x : g), θ _⁆ - _ = θ (⁅θ (x : g), _⁆ - _)
        rw [map_sub, map_smul, LieEquiv.map_lie, hθ]
    rw [hpow, hk, map_zero]
  have hθ_root_mem : ∀ α : h.root,
      rootSpace h (θ_dual (P.root α) : h → ℂ) ≠ ⊥ ∧ (θ_dual (P.root α) : h → ℂ) ≠ 0 := by
    intro α
    obtain ⟨v, hv, hv0⟩ := α.1.exists_ne_zero
    have hθv : θ v ∈ rootSpace h (θ_dual (P.root α) : h → ℂ) := hθ_rootSpace _ v hv
    have hθv0 : θ v ≠ 0 := fun h0 => hv0 (by have := congr_arg θ h0; rwa [hθ, map_zero] at this)
    refine ⟨fun hbot => hθv0 (by rw [hbot, LieSubmodule.mem_bot] at hθv; exact hθv), fun h0 => ?_⟩
    apply LieSubalgebra.isNonZero_coe_root α
    ext x
    have := congr_fun h0 (θ_h x)
    simpa [θ_dual, P, hθ_h_invol] using this
  let θ_rootFun : h.root → h.root := fun α =>
    ⟨⟨(θ_dual (P.root α) : h → ℂ), (hθ_root_mem α).1⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hθ_root_mem α).2⟩⟩
  have hθ_root_invol : ∀ α : h.root, θ_rootFun (θ_rootFun α) = α := by
    intro α; apply Subtype.ext; ext x
    change α.1 (θ_h (θ_h x)) = α.1 x; rw [hθ_h_invol]
  let θ_root : h.root ≃ h.root :=
    { toFun := θ_rootFun, invFun := θ_rootFun, left_inv := hθ_root_invol, right_inv := hθ_root_invol }
  have hθ_h_coroot : ∀ α : h.root, θ_h (IsKilling.coroot α.1) = IsKilling.coroot (θ_root α).1 := by
    intro α
    have hα : α.1.IsNonZero := LieSubalgebra.isNonZero_coe_root α
    obtain ⟨hh, ee, ff, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
    obtain rfl := ht.h_eq_coroot hα he hf
    have ht' : IsSl2Triple (θ (IsKilling.coroot α.1 : g)) (θ ee) (θ ff) :=
      { h_ne_zero := fun h0 => ht.h_ne_zero (by have := congr_arg θ h0; rwa [hθ, map_zero] at this)
        lie_e_f := by rw [← LieEquiv.map_lie, ht.lie_e_f]
        lie_h_e_nsmul := by rw [← LieEquiv.map_lie, ht.lie_h_e_nsmul, map_nsmul]
        lie_h_f_nsmul := by rw [← LieEquiv.map_lie, ht.lie_h_f_nsmul, map_neg, map_nsmul] }
    have he' : θ ee ∈ rootSpace h ((θ_root α).1 : h → ℂ) := hθ_rootSpace _ ee he
    have hf' : θ ff ∈ rootSpace h (-(θ_root α).1 : h → ℂ) := by
      have h1 := hθ_rootSpace _ ff hf
      convert h1 using 2
      ext x; rfl
    exact Subtype.ext (ht'.h_eq_coroot (LieSubalgebra.isNonZero_coe_root (θ_root α)) he' hf')
  have hθ_pres_coroot : ∀ x : h, x ∈ P.corootSpan ℚ → θ_h x ∈ P.corootSpan ℚ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c y _ ha =>
      change θ_h.toLinearMap (c • y) ∈ P.corootSpan ℚ
      rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c ha
    | mem z hz =>
      rcases hz with ⟨α, rfl⟩
      change θ_h (IsKilling.coroot α.1) ∈ P.corootSpan ℚ
      rw [hθ_h_coroot α]
      exact Submodule.subset_span ⟨θ_root α, rfl⟩
  have hθ_pres_root : ∀ φ : Dual ℂ h, φ ∈ P.rootSpan ℚ → θ_dual φ ∈ P.rootSpan ℚ := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c y _ ha =>
      change θ_dual.toLinearMap (c • y) ∈ P.rootSpan ℚ
      rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c ha
    | mem z hz =>
      rcases hz with ⟨α, rfl⟩
      have heq : θ_dual (P.root α) = P.root (θ_root α) := by ext x; rfl
      rw [heq]; exact Submodule.subset_span ⟨θ_root α, rfl⟩
  let θ_h_Q : P.corootSpan ℚ ≃ₗ[ℚ] P.corootSpan ℚ :=
    { toFun := fun x => ⟨θ_h x.1, hθ_pres_coroot x.1 x.2⟩
      invFun := fun x => ⟨θ_h x.1, hθ_pres_coroot x.1 x.2⟩
      left_inv := fun x => Subtype.ext (hθ_h_invol x.1)
      right_inv := fun x => Subtype.ext (hθ_h_invol x.1)
      map_add' := fun x y => Subtype.ext (map_add θ_h x.1 y.1)
      map_smul' := fun c x => Subtype.ext (LinearMap.map_smul_of_tower θ_h.toLinearMap c x.1) }
  let θ_dual_Q : P.rootSpan ℚ ≃ₗ[ℚ] P.rootSpan ℚ :=
    { toFun := fun x => ⟨θ_dual x.1, hθ_pres_root x.1 x.2⟩
      invFun := fun x => ⟨θ_dual x.1, hθ_pres_root x.1 x.2⟩
      left_inv := fun x => Subtype.ext (by ext u; simp [θ_dual, hθ_h_invol])
      right_inv := fun x => Subtype.ext (by ext u; simp [θ_dual, hθ_h_invol])
      map_add' := fun x y => Subtype.ext (map_add θ_dual x.1 y.1)
      map_smul' := fun c x => Subtype.ext (LinearMap.map_smul_of_tower θ_dual.toLinearMap c x.1) }
  let t_Q : Submodule ℚ (P.corootSpan ℚ) :=
    { carrier := {x | θ_h_Q x = x}
      zero_mem' := map_zero θ_h_Q
      add_mem' := fun {a b} ha hb => by change θ_h_Q (a + b) = a + b; rw [map_add, ha, hb]
      smul_mem' := fun c _ hx => by change θ_h_Q (c • _) = _; rw [map_smul, hx] }
  obtain ⟨B_any⟩ := RootPairing.nonempty_base P
  obtain ⟨hliR, hspR⟩ := rootSpan_rat_basis h B_any
  let bRQ : Module.Basis B_any.support ℚ (P.rootSpan ℚ) := Module.Basis.mk hliR (by rw [hspR])
  let pairQ : P.rootSpan ℚ →ₗ[ℚ] P.corootSpan ℚ →ₗ[ℚ] ℚ :=
    bRQ.constr ℚ (fun i => P.root'In ℚ i.1)
  have halg_pairQ : ∀ x y, algebraMap ℚ ℂ (pairQ x y) = (x : Dual ℂ h) (y : h) := by
    intro x y
    have hx : x ∈ Submodule.span ℚ (Set.range bRQ) := by rw [bRQ.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ha hb => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ha, hb]
    | smul c a _ ha =>
      simp only [map_smul, LinearMap.smul_apply, SetLike.val_smul, smul_eq_mul, map_mul,
        LinearMap.smul_apply, ← Rat.cast_smul_eq_qsmul ℂ, ha]
      rfl
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩
      have hb_eq : bRQ i = P.rootSpanMem ℚ i.1 := Module.Basis.mk_apply hliR (by rw [hspR]) i
      simp only [pairQ, Module.Basis.constr_basis, P.algebraMap_root'In_apply]
      rw [hb_eq]; rfl
  let B_Q : LinearMap.BilinForm ℚ (P.corootSpan ℚ) :=
    LinearMap.mk₂ ℚ (fun x y => ∑ α : h.root, P.root'In ℚ α x * P.root'In ℚ α y)
      (fun _ _ _ => by simp only [map_add, add_mul, Finset.sum_add_distrib])
      (fun _ _ _ => by simp only [map_smul, smul_eq_mul, mul_assoc, Finset.mul_sum])
      (fun _ _ _ => by simp only [map_add, mul_add, Finset.sum_add_distrib])
      (fun _ _ _ => by
        simp only [map_smul, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)
  have hB_symm : B_Q.IsSymm := ⟨fun x y => Finset.sum_congr rfl fun α _ => mul_comm _ _⟩
  have halg_BQ : ∀ x y, algebraMap ℚ ℂ (B_Q x y) = killingForm ℂ g ((x : h) : g) ((y : h) : g) := by
    intro x y
    rw [killingForm_eq_sum_roots h x.1 y.1]
    change algebraMap ℚ ℂ (∑ α : h.root, P.root'In ℚ α x * P.root'In ℚ α y) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, P.algebraMap_root'In_apply, P.algebraMap_root'In_apply]; rfl
  have hB_pos : ∀ x : P.corootSpan ℚ, x ≠ 0 → 0 < B_Q x x := by
    intro x hx
    have hnn : 0 ≤ B_Q x x := Finset.sum_nonneg fun α _ => mul_self_nonneg _
    refine lt_of_le_of_ne hnn fun h0 => hx ?_
    have hall : ∀ α : h.root, P.root'In ℚ α x = 0 := fun α => by
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun β _ => mul_self_nonneg (P.root'In ℚ β x))).mp
        h0.symm α (Finset.mem_univ α)
      exact mul_self_eq_zero.mp hsq
    apply Subtype.ext
    have hsp := RootPairing.IsRootSystem.span_root_eq_top (P := P)
    have hdual : ∀ φ : Dual ℂ h, φ x.1 = 0 := by
      intro φ
      have hφ : φ ∈ Submodule.span ℂ (Set.range P.root) := by rw [hsp]; trivial
      induction hφ using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ ha hb => simp [ha, hb]
      | smul c _ _ ha => simp [ha]
      | mem z hz =>
        rcases hz with ⟨α, rfl⟩
        have h1 : algebraMap ℚ ℂ (P.root'In ℚ α x) = 0 := by rw [hall α, map_zero]
        rw [P.algebraMap_root'In_apply] at h1; simpa [P] using h1
    exact (Module.evalEquiv ℂ h).injective
      (LinearMap.ext fun φ => by simpa [Module.evalEquiv] using hdual φ)
  have hB_nd : B_Q.Nondegenerate :=
    hB_symm.isRefl.nondegenerate_iff_separatingLeft.mpr fun x hx => by
      by_contra hx0
      exact (hB_pos x hx0).ne' (hx x)
  have hB_theta : ∀ x y, B_Q (θ_h_Q x) (θ_h_Q y) = B_Q x y := by
    intro x y
    change ∑ α : h.root, P.root'In ℚ α (θ_h_Q x) * P.root'In ℚ α (θ_h_Q y) =
      ∑ α : h.root, P.root'In ℚ α x * P.root'In ℚ α y
    refine Fintype.sum_equiv θ_root _ _ fun α => ?_
    have heq : ∀ z : P.corootSpan ℚ, P.root'In ℚ α (θ_h_Q z) = P.root'In ℚ (θ_root α) z := fun z => by
      apply FaithfulSMul.algebraMap_injective ℚ ℂ
      rw [P.algebraMap_root'In_apply, P.algebraMap_root'In_apply]; rfl
    rw [heq x, heq y]
  -- Pick H_reg ∈ t_Q on which no root vanishes
  have hfn_ne : ∀ α : h.root, (P.root'In ℚ α).comp t_Q.subtype ≠ 0 := by
    intro α h0
    obtain ⟨u, hu⟩ := tsc.no_zero_root α
    let u_h : h := ⟨(u.1 : g), tsc.t_le_h u⟩
    have hu_θ : θ_h u_h = u_h := Subtype.ext u.1.2
    have hu_sp : u_h ∈ Submodule.span ℂ (Set.range P.coroot) := by
      rw [RootPairing.IsRootSystem.span_coroot_eq_top (P := P)]; trivial
    have hvan_all : ∀ v : h, v ∈ Submodule.span ℂ (Set.range P.coroot) → α.1 (v + θ_h v) = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb =>
        rw [map_add, map_add, map_add, map_add]
        rw [map_add] at ha hb
        linear_combination ha + hb
      | smul c a _ ha => rw [map_smul, ← smul_add, map_smul, ha, smul_zero]
      | mem z hz =>
        rcases hz with ⟨β, rfl⟩
        let y : P.corootSpan ℚ := P.corootSpanMem ℚ β + θ_h_Q (P.corootSpanMem ℚ β)
        have hθ_h_Q_invol : ∀ w, θ_h_Q (θ_h_Q w) = w := fun w => Subtype.ext (hθ_h_invol w.1)
        have hy_t : y ∈ t_Q := by
          change θ_h_Q (P.corootSpanMem ℚ β + θ_h_Q (P.corootSpanMem ℚ β)) = _
          rw [map_add, hθ_h_Q_invol, add_comm]
        have hy0 := LinearMap.congr_fun h0 ⟨y, hy_t⟩
        have h1 : algebraMap ℚ ℂ (P.root'In ℚ α y) = 0 := by
          change algebraMap ℚ ℂ (((P.root'In ℚ α).comp t_Q.subtype) ⟨y, hy_t⟩) = 0
          rw [hy0, LinearMap.zero_apply, map_zero]
        rw [P.algebraMap_root'In_apply] at h1
        simpa [y, P, θ_h_Q] using h1
    have h2u : α.1 (u_h + θ_h u_h) = 0 := hvan_all u_h hu_sp
    rw [hu_θ, map_add, ← two_mul] at h2u
    exact hu ((mul_eq_zero.mp h2u).resolve_left (by norm_num : (2 : ℂ) ≠ 0))
  obtain ⟨H_reg, hH_reg⟩ := exists_forall_ne_zero_rat (fun α : h.root => (P.root'In ℚ α).comp t_Q.subtype) hfn_ne
  exact ⟨{
    θ_h := θ_h
    θ_h_coe := fun _ => rfl
    θ_h_invol := hθ_h_invol
    θ_dual := θ_dual
    θ_dual_apply := fun _ _ => rfl
    θ_root := θ_root
    θ_root_invol := hθ_root_invol
    θ_root_apply := fun _ _ => rfl
    θ_h_coroot := hθ_h_coroot
    θ_h_Q := θ_h_Q
    θ_h_Q_coe := fun _ => rfl
    θ_dual_Q := θ_dual_Q
    θ_dual_Q_coe := fun _ => rfl
    t_Q := t_Q
    mem_t_Q_iff := fun _ => Iff.rfl
    pairQ := pairQ
    algebraMap_pairQ := halg_pairQ
    B_Q := B_Q
    B_Q_symm := hB_symm
    B_Q_pos := hB_pos
    B_Q_nd := hB_nd
    algebraMap_B_Q := halg_BQ
    B_Q_theta := hB_theta
    H_reg := H_reg
    H_reg_ne := hH_reg
  }⟩

end KillingAndThetaHelpers

section LiftWeight

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
variable [Module ℚ g] [IsScalarTower ℚ ℂ g]
variable [LieAlgebra.IsSemisimple ℂ g]

lemma finite_support_of_iSupIndep_submodules {W ι : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (E : ι → Submodule ℂ W) (hind : iSupIndep E) :
    {i : ι | E i ≠ ⊥}.Finite := by
  classical
  let S := {i : ι | E i ≠ ⊥}
  have hex : ∀ i : S, ∃ v : W, v ∈ E i.1 ∧ v ≠ 0 := fun i => by
    by_contra hall; push Not at hall
    exact i.2 (eq_bot_iff.mpr fun w hw => hall w hw)
  choose v hv_mem hv_ne using hex
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff]
    intro l hl
    ext i
    have hi_mem : l i • v i ∈ E i.1 := Submodule.smul_mem _ _ (hv_mem i)
    have hrest : l i • v i ∈ ⨆ (j : ι) (_ : j ≠ i.1), E j := by
      have hsum : l i • v i = -(∑ j ∈ l.support.erase i, l j • v j) := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
        by_cases hi : i ∈ l.support
        · rw [← Finset.add_sum_erase _ _ hi] at hl
          exact eq_neg_of_add_eq_zero_left hl
        · have hl0 : l i = 0 := Finsupp.notMem_support_iff.mp hi
          rw [Finset.erase_eq_of_notMem hi, hl, neg_zero, hl0, zero_smul]
      rw [hsum]
      refine neg_mem (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_)
      have hne : j.1 ≠ i.1 := fun h => (Finset.ne_of_mem_erase hj) (Subtype.ext h)
      exact Submodule.mem_iSup_of_mem j.1 (Submodule.mem_iSup_of_mem hne (hv_mem j))
    have hdisj := hind i.1
    have hbot : l i • v i ∈ E i.1 ⊓ ⨆ (j : ι) (_ : j ≠ i.1), E j := ⟨hi_mem, hrest⟩
    rw [hdisj.eq_bot, Submodule.mem_bot, smul_eq_zero] at hbot
    exact hbot.resolve_right (hv_ne i)
  by_contra hinf
  have : Infinite S := Set.infinite_coe_iff.mpr hinf
  have h0 := hli.finrank_eq_zero_of_infinite
  obtain ⟨i₀, hi₀⟩ := Set.Infinite.nonempty hinf
  have hpos : 0 < finrank ℂ W :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v ⟨i₀, hi₀⟩, hv_ne ⟨i₀, hi₀⟩⟩
  omega

def ThetaRootData.tQToT {θ : g ≃ₗ⁅ℂ⁆ g} {tsc : ThetaStableCartan θ}
    (trd : ThetaRootData θ tsc) (x : trd.t_Q) : tsc.t :=
  let hx_k : ((x.1 : tsc.h) : g) ∈ fixSub θ := by
    change θ ((x.1 : tsc.h) : g) = ((x.1 : tsc.h) : g)
    rw [← trd.θ_h_coe, ← trd.θ_h_Q_coe, (trd.mem_t_Q_iff x.1).mp x.2]
  ⟨⟨((x.1 : tsc.h) : g), hx_k⟩, tsc.h_inter_k _ hx_k (x.1 : tsc.h).2⟩

lemma ThetaRootData.tQToT_coe_h {θ : g ≃ₗ⁅ℂ⁆ g} {tsc : ThetaStableCartan θ}
    (trd : ThetaRootData θ tsc) (x : trd.t_Q) :
    (⟨((trd.tQToT x).1 : g), tsc.t_le_h (trd.tQToT x)⟩ : tsc.h) = (x.1 : tsc.h) :=
  Subtype.ext rfl

lemma exists_highest_t_weight_of_M (θ : g ≃ₗ⁅ℂ⁆ g) (tsc : ThetaStableCartan θ)
    (trd : ThetaRootData θ tsc)
    (h_sl2 : ∀ {L W : Type} [LieRing L] [LieAlgebra ℂ L]
      [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
      [FiniteDimensional ℂ W] {h' e' f' : L}, IsSl2Triple h' e' f' →
      (⨆ μ : ℂ, (toEnd ℂ L W h').eigenspace μ) = ⊤ ∧
      (∀ c : ℂ, (toEnd ℂ L W h').HasEigenvalue c → ∃ z : ℤ, (z : ℂ) = c) ∧
      (∀ (k : ℕ) (w : W), w ≠ 0 → ⁅h', w⁆ = (k : ℂ) • w → (toEnd ℂ L W f' ^ k) w ≠ 0) ∧
      (∀ (k : ℕ) (w : W), w ≠ 0 → ⁅h', w⁆ = (-(k : ℂ)) • w → (toEnd ℂ L W e' ^ k) w ≠ 0))
    {M : Type} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (fixSub θ) M] [LieModule ℂ (fixSub θ) M]
    [LieModule.IsIrreducible ℂ (fixSub θ) M]
    {W : Type} [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [FiniteDimensional ℂ W]
    (f_emb : M →ₗ⁅ℂ, fixSub θ⁆ W) (hf_emb : Function.Injective f_emb) :
    ∃ (μ : Dual ℂ tsc.t) (m_μ : M) (lam₀Q : (IsKilling.rootSystem tsc.h).rootSpan ℚ) (q_μ : ℚ),
      m_μ ≠ 0 ∧
      (∀ x : tsc.t, ⁅x, m_μ⁆ = μ x • m_μ) ∧
      (∀ x : tsc.t, lam₀Q.1 ⟨(x.1 : g), tsc.t_le_h x⟩ = μ x) ∧
      (∀ α : tsc.h.root, ∃ z : ℤ, lam₀Q.1 (IsKilling.coroot α.1) = (z : ℂ)) ∧
      μ (trd.tQToT trd.H_reg) = (q_μ : ℂ) ∧
      (∀ μ' : Dual ℂ tsc.t, LieModule.weightSpace M (μ' : tsc.t → ℂ) ≠ ⊥ →
        ∃ q' : ℚ, μ' (trd.tQToT trd.H_reg) = (q' : ℂ) ∧ q' ≤ q_μ) := by
  classical
  have : tsc.h.IsCartanSubalgebra := tsc.h_cartan
  have : IsLieAbelian tsc.t := tsc.t_abelian
  have : FiniteDimensional ℂ M := FiniteDimensional.of_injective f_emb.toLinearMap hf_emb
  let k := fixSub θ
  let t := tsc.t
  let h := tsc.h
  let P := IsKilling.rootSystem h
  let tToH : t →ₗ[ℂ] h :=
    { toFun := fun x => ⟨(x.1 : g), tsc.t_le_h x⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  let resT : Dual ℂ h →ₗ[ℂ] Dual ℂ t :=
    { toFun := fun φ => φ.comp tToH
      map_add' := fun _ _ => by ext x; simp
      map_smul' := fun _ _ => by ext x; simp }
  obtain ⟨hW_decomp, hW_int⟩ := finiteDim_weightSpace_decomp_and_integral h h_sl2 (W := W)
  have hW_t_span : (⨆ χ : t → ℂ, LieModule.weightSpace W χ) = ⊤ := by
    apply LieSubmodule.toSubmodule_injective
    rw [LieSubmodule.top_toSubmodule, eq_top_iff, ← LieSubmodule.top_toSubmodule (R := ℂ) (L := h),
      ← hW_decomp, LieSubmodule.iSup_toSubmodule, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun lam => ?_
    refine le_trans ?_ (le_iSup (fun χ : t → ℂ => (LieModule.weightSpace W χ).toSubmodule) (resT lam : t → ℂ))
    intro w hw
    change w ∈ LieModule.weightSpace W (lam : h → ℂ) at hw
    change w ∈ LieModule.weightSpace W (resT lam : t → ℂ)
    rw [LieModule.mem_weightSpace] at hw ⊢
    intro x
    exact hw (tToH x)
  have hex_lift_W : ∀ (χ : t → ℂ) (w : W), w ≠ 0 → w ∈ LieModule.weightSpace W χ →
      ∃ lam : Dual ℂ h, LieModule.weightSpace W (lam : h → ℂ) ≠ ⊥ ∧ (resT lam : t → ℂ) = χ := by
    intro χ w hw0 hw
    have hw_top : w ∈ (⨆ lam : Dual ℂ h, LieModule.weightSpace W (lam : h → ℂ)).toSubmodule := by
      rw [hW_decomp]; trivial
    rw [LieSubmodule.iSup_toSubmodule, Submodule.mem_iSup_iff_exists_finsupp] at hw_top
    obtain ⟨c, hc_mem, rfl⟩ := hw_top
    by_contra hnone
    push Not at hnone
    let sT : Finset (t → ℂ) := c.support.image (fun lam => (resT lam : t → ℂ))
    have hχ_not : χ ∉ sT := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨lam, hlams, hlameq⟩
      have hne_bot : LieModule.weightSpace W (lam : h → ℂ) ≠ ⊥ := by
        intro hbot
        have h0 := hc_mem lam
        rw [hbot, LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at h0
        exact (Finsupp.mem_support_iff.mp hlams) h0
      exact hnone lam hne_bot hlameq
    let gT : (t → ℂ) → W := fun χ' => ∑ lam ∈ c.support.filter (fun lam => (resT lam : t → ℂ) = χ'), c lam
    have hsum_eq : c.sum (fun _ v => v) = ∑ χ' ∈ sT, gT χ' := by
      rw [Finsupp.sum]
      exact (Finset.sum_fiberwise_of_maps_to (fun lam hlam => Finset.mem_image_of_mem _ hlam) _).symm
    have hgT_mem : ∀ χ' ∈ sT, gT χ' ∈ LieModule.weightSpace W χ' := fun χ' _ =>
      Submodule.sum_mem _ fun lam hlam => by
        rw [← (Finset.mem_filter.mp hlam).2]
        change c lam ∈ LieModule.weightSpace W (resT lam : t → ℂ)
        rw [LieModule.mem_weightSpace]
        intro x
        exact (LieModule.mem_weightSpace (lam : h → ℂ) (c lam)).mp (hc_mem lam) (tToH x)
    have h0_mem : -(c.sum fun _ v => v) + ∑ χ' ∈ sT, gT χ' ∈ (⊥ : LieSubmodule ℂ t W) := by
      rw [hsum_eq, neg_add_cancel]; exact zero_mem _
    have hneg : -(c.sum fun _ v => v) ∈ (⊥ : LieSubmodule ℂ t W) :=
      mem_weightSpace_component_single (⊥ : LieSubmodule ℂ t W) sT χ
        (-(c.sum fun _ v => v)) gT hχ_not (neg_mem hw) hgT_mem h0_mem
    rw [LieSubmodule.mem_bot, neg_eq_zero] at hneg
    exact hw0 hneg
  let f_emb_t : M →ₗ⁅ℂ, t⁆ W :=
    { toFun := f_emb
      map_add' := f_emb.map_add'
      map_smul' := f_emb.map_smul'
      map_lie' := fun {x m} => f_emb.map_lie' (x := (x : k)) (m := m) }
  have hM_decomp : (⨆ μ : Dual ℂ t, LieModule.weightSpace M (μ : t → ℂ)) = ⊤ := by
    rw [eq_top_iff]
    intro m _
    have hmR : f_emb_t m ∈ f_emb_t.range := ⟨m, rfl⟩
    rw [lieSubmodule_eq_iSup_inf_weightSpace hW_t_span f_emb_t.range] at hmR
    change f_emb_t m ∈ (⨆ χ : t → ℂ, f_emb_t.range ⊓ LieModule.weightSpace W χ).toSubmodule at hmR
    rw [LieSubmodule.iSup_toSubmodule, Submodule.mem_iSup_iff_exists_finsupp] at hmR
    obtain ⟨c, hc_mem, hsum⟩ := hmR
    have hpull : ∀ χ ∈ c.support, ∃ (μ : Dual ℂ t) (mχ : M),
        mχ ∈ LieModule.weightSpace M (μ : t → ℂ) ∧ f_emb_t mχ = c χ := by
      intro χ hχ
      have hne : c χ ≠ 0 := Finsupp.mem_support_iff.mp hχ
      obtain ⟨⟨mχ, hmχ⟩, hwt⟩ := hc_mem χ
      obtain ⟨lam, _, hlameq⟩ := hex_lift_W χ (c χ) hne hwt
      refine ⟨resT lam, mχ, ?_, hmχ⟩
      rw [LieModule.mem_weightSpace]
      intro x
      apply hf_emb
      change f_emb_t ⁅x, mχ⁆ = f_emb_t (resT lam x • mχ)
      rw [f_emb_t.map_lie, map_smul, hmχ, hlameq]
      exact (LieModule.mem_weightSpace χ (c χ)).mp hwt x
    choose μFun mFun hmFun_wt hmFun_eq using hpull
    have hm_eq : m = ∑ χ : c.support, mFun χ.1 χ.2 := by
      apply hf_emb
      change f_emb_t m = f_emb_t _
      rw [map_sum, ← hsum, Finsupp.sum, ← Finset.sum_coe_sort c.support]
      exact Finset.sum_congr rfl fun χ _ => (hmFun_eq χ.1 χ.2).symm
    rw [hm_eq]
    exact Submodule.sum_mem _ fun χ _ =>
      LieSubmodule.mem_iSup_of_mem (μFun χ.1 χ.2) (hmFun_wt χ.1 χ.2)
  -- Every t-weight μ of M lifts to an integral lamQ ∈ P.rootSpan ℚ
  obtain ⟨B_any⟩ := RootPairing.nonempty_base P
  have hM_wt_lift : ∀ μ : Dual ℂ t, LieModule.weightSpace M (μ : t → ℂ) ≠ ⊥ →
      ∃ lamQ : P.rootSpan ℚ, resT lamQ.1 = μ ∧
        ∀ α : h.root, ∃ z : ℤ, lamQ.1 (IsKilling.coroot α.1) = (z : ℂ) := by
    intro μ hμ
    have hex : ∃ m : M, m ∈ LieModule.weightSpace M (μ : t → ℂ) ∧ m ≠ 0 := by
      by_contra hall; push Not at hall
      exact hμ (eq_bot_iff.mpr fun m hm => hall m hm)
    obtain ⟨m, hm_wt, hm0⟩ := hex
    have hfm_ne : f_emb m ≠ 0 := fun h0 => hm0 (hf_emb (h0.trans (map_zero f_emb).symm))
    have hfm_wt : f_emb m ∈ LieModule.weightSpace W (μ : t → ℂ) := by
      rw [LieModule.mem_weightSpace]
      intro x
      change ⁅(x : k), f_emb m⁆ = μ x • f_emb m
      rw [← f_emb.map_lie, ← map_smul]
      exact congr_arg f_emb ((LieModule.mem_weightSpace (μ : t → ℂ) m).mp hm_wt x)
    obtain ⟨lam, hlam_ne, hlam_res⟩ := hex_lift_W (μ : t → ℂ) (f_emb m) hfm_ne hfm_wt
    have hint := hW_int lam hlam_ne
    have hrat : lam ∈ P.rootSpan ℚ := mem_rootSpan_rat_of_forall_coroot_rat h B_any lam fun i _ => by
      obtain ⟨z, hz⟩ := hint i; exact ⟨(z : ℚ), by simpa using hz⟩
    exact ⟨⟨lam, hrat⟩, LinearMap.ext (congr_fun hlam_res), hint⟩
  -- The set of t-weights of M is finite and nonempty
  let S_M : Set (Dual ℂ t) := {μ | LieModule.weightSpace M (μ : t → ℂ) ≠ ⊥}
  have hS_M_fin : S_M.Finite := by
    have hind_gen : iSupIndep (fun μ : Dual ℂ t => LieModule.genWeightSpace M (μ : t → ℂ)) :=
      (LieModule.iSupIndep_genWeightSpace ℂ t M).comp DFunLike.coe_injective
    have hind_sub : iSupIndep (fun μ : Dual ℂ t => (LieModule.genWeightSpace M (μ : t → ℂ)).toSubmodule) :=
      LieSubmodule.iSupIndep_toSubmodule.mpr hind_gen
    have hind_wt : iSupIndep (fun μ : Dual ℂ t => (LieModule.weightSpace M (μ : t → ℂ)).toSubmodule) :=
      hind_sub.mono fun μ => LieModule.weightSpace_le_genWeightSpace (R := ℂ) (L := t) M (μ : t → ℂ)
    have hfin := finite_support_of_iSupIndep_submodules _ hind_wt
    exact hfin.subset fun μ hμ hbot => hμ (LieSubmodule.toSubmodule_injective hbot)
  have hS_M_ne : S_M.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ μ : Dual ℂ t, LieModule.weightSpace M (μ : t → ℂ) = ⊥ := fun μ => by
      by_contra hne
      have : μ ∈ (∅ : Set (Dual ℂ t)) := hemp ▸ hne
      exact this
    have hbot : (⊤ : LieSubmodule ℂ t M) = ⊥ := by rw [← hM_decomp]; simp [hall]
    have hbot_k : (⊤ : LieSubmodule ℂ k M) = ⊥ :=
      eq_bot_iff.mpr fun m _ => by
        have hm : m ∈ (⊥ : LieSubmodule ℂ t M) := hbot ▸ trivial
        rwa [LieSubmodule.mem_bot] at hm
    exact bot_ne_top hbot_k.symm
  -- Rational value on H_reg for each μ ∈ S_M
  have hrat_Hreg : ∀ μ : Dual ℂ t, LieModule.weightSpace M (μ : t → ℂ) ≠ ⊥ →
      ∃ q : ℚ, μ (trd.tQToT trd.H_reg) = (q : ℂ) := by
    intro μ hμ
    obtain ⟨lamQ, hres, _⟩ := hM_wt_lift μ hμ
    refine ⟨trd.pairQ lamQ trd.H_reg.1, ?_⟩
    rw [← hres]
    change lamQ.1 ⟨((trd.tQToT trd.H_reg).1 : g), tsc.t_le_h (trd.tQToT trd.H_reg)⟩ = _
    rw [trd.tQToT_coe_h, ← trd.algebraMap_pairQ]
    rfl
  let qVal : Dual ℂ t → ℚ := fun μ =>
    if hμ : LieModule.weightSpace M (μ : t → ℂ) ≠ ⊥ then (hrat_Hreg μ hμ).choose else 0
  have hqVal_spec : ∀ μ : Dual ℂ t, LieModule.weightSpace M (μ : t → ℂ) ≠ ⊥ →
      μ (trd.tQToT trd.H_reg) = (qVal μ : ℂ) := fun μ hμ => by
    simp only [qVal, dif_pos hμ]
    exact (hrat_Hreg μ hμ).choose_spec
  let S_fin : Finset (Dual ℂ t) := hS_M_fin.toFinset
  have hS_fin_ne : S_fin.Nonempty := by
    obtain ⟨μ₀, hμ₀⟩ := hS_M_ne
    exact ⟨μ₀, hS_M_fin.mem_toFinset.mpr hμ₀⟩
  obtain ⟨μ, hμ_mem, hμ_max⟩ := Finset.exists_max_image S_fin qVal hS_fin_ne
  have hμ_ne : LieModule.weightSpace M (μ : t → ℂ) ≠ ⊥ := hS_M_fin.mem_toFinset.mp hμ_mem
  have hex_m : ∃ m : M, m ∈ LieModule.weightSpace M (μ : t → ℂ) ∧ m ≠ 0 := by
    by_contra hall; push Not at hall
    exact hμ_ne (eq_bot_iff.mpr fun m hm => hall m hm)
  obtain ⟨m_μ, hm_wt, hm_ne⟩ := hex_m
  obtain ⟨lam₀Q, hlam₀_res, hlam₀_int⟩ := hM_wt_lift μ hμ_ne
  refine ⟨μ, m_μ, lam₀Q, qVal μ, hm_ne,
    (LieModule.mem_weightSpace (μ : t → ℂ) m_μ).mp hm_wt,
    fun x => by simpa [resT, tToH] using LinearMap.congr_fun hlam₀_res x,
    hlam₀_int, hqVal_spec μ hμ_ne, fun μ' hμ' => ?_⟩
  exact ⟨qVal μ', hqVal_spec μ' hμ', hμ_max μ' (hS_M_fin.mem_toFinset.mpr hμ')⟩

lemma exists_tToTs_and_s_roots (θ : g ≃ₗ⁅ℂ⁆ g) (tsc : ThetaStableCartan θ)
    (trd : ThetaRootData θ tsc)
    (h_sl2 : ∀ {L W : Type} [LieRing L] [LieAlgebra ℂ L]
      [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
      [FiniteDimensional ℂ W] {h' e' f' : L}, IsSl2Triple h' e' f' →
      (⨆ μ : ℂ, (toEnd ℂ L W h').eigenspace μ) = ⊤ ∧
      (∀ c : ℂ, (toEnd ℂ L W h').HasEigenvalue c → ∃ z : ℤ, (z : ℂ) = c) ∧
      (∀ (k : ℕ) (w : W), w ≠ 0 → ⁅h', w⁆ = (k : ℂ) • w → (toEnd ℂ L W f' ^ k) w ≠ 0) ∧
      (∀ (k : ℕ) (w : W), w ≠ 0 → ⁅h', w⁆ = (-(k : ℂ)) • w → (toEnd ℂ L W e' ^ k) w ≠ 0)) :
    ∃ (tToTs : tsc.t →ₗ[ℂ] tsc.ts) (γ_val : tsc.ts.root → ℚ),
      (∀ (x : tsc.t) (w : derivedSeries ℂ (fixSub θ) 1),
        ⁅(x.1 : fixSub θ), (w : fixSub θ)⁆ = (⁅(tToTs x : derivedSeries ℂ (fixSub θ) 1), w⁆ : fixSub θ)) ∧
      (∀ y : tsc.ts, ∃ x : tsc.t, (x.1 : fixSub θ) = (y.1 : fixSub θ) ∧ tToTs x = y) ∧
      (∀ γ : tsc.ts.root, ∃ α : tsc.h.root,
        ∀ x : tsc.t, α.1 ⟨(x.1 : g), tsc.t_le_h x⟩ = γ.1 (tToTs x)) ∧
      (∀ γ : tsc.ts.root, γ_val γ ≠ 0 ∧ γ.1 (tToTs (trd.tQToT trd.H_reg)) = (γ_val γ : ℂ)) ∧
      (∀ γ : tsc.ts.root, ∀ e ∈ rootSpace tsc.ts (γ.1 : tsc.ts → ℂ),
        ((e : derivedSeries ℂ (fixSub θ) 1) : g) ∈
          ⨆ (α : tsc.h.root) (_ : ∀ x : tsc.t, α.1 ⟨(x.1 : g), tsc.t_le_h x⟩ = γ.1 (tToTs x)),
            rootSpace tsc.h (α.1 : tsc.h → ℂ)) ∧
      (∀ γ : tsc.ts.root, ∃ (h_γ_Q : trd.t_Q) (h_γ_s : tsc.ts)
          (e_γ_s f_γ_s : derivedSeries ℂ (fixSub θ) 1),
        ((h_γ_Q.1 : tsc.h) : g) = ((h_γ_s.1 : derivedSeries ℂ (fixSub θ) 1) : g) ∧
        IsSl2Triple h_γ_s.1 e_γ_s f_γ_s ∧
        e_γ_s ∈ rootSpace tsc.ts (γ.1 : tsc.ts → ℂ) ∧
        f_γ_s ∈ rootSpace tsc.ts (-(γ.1 : tsc.ts → ℂ))) := by
  classical
  have : tsc.h.IsCartanSubalgebra := tsc.h_cartan
  have : IsLieAbelian tsc.t := tsc.t_abelian
  have : LieAlgebra.IsSemisimple ℂ (derivedSeries ℂ (fixSub θ) 1) := tsc.s_semisimple
  have : tsc.ts.IsCartanSubalgebra := tsc.ts_cartan
  let k := fixSub θ
  let s := derivedSeries ℂ k 1
  let t := tsc.t
  let h := tsc.h
  let P := IsKilling.rootSystem h
  let hcompl_sub : IsCompl (center ℂ k).toSubmodule s.toSubmodule :=
    ⟨disjoint_iff.mpr (by
      have h1 := tsc.k_compl.inf_eq_bot
      exact congr_arg LieSubmodule.toSubmodule h1),
     codisjoint_iff.mpr (by
      have h2 := tsc.k_compl.sup_eq_top
      exact congr_arg LieSubmodule.toSubmodule h2)⟩
  let projS : k →ₗ[ℂ] s.toSubmodule :=
    Submodule.projectionOnto s.toSubmodule (center ℂ k).toSubmodule hcompl_sub.symm
  have hprojS_s : ∀ w : s, projS (w : k) = ⟨(w : k), w.2⟩ := fun w =>
    Submodule.projectionOnto_apply_left hcompl_sub.symm ⟨(w : k), w.2⟩
  have hprojS_z : ∀ z ∈ center ℂ k, projS z = 0 := fun z hz =>
    Submodule.projectionOnto_apply_right hcompl_sub.symm ⟨z, hz⟩
  have hprojS_sub : ∀ x : k, x - (projS x : k) ∈ center ℂ k := by
    intro x
    have hx : x ∈ s.toSubmodule ⊔ (center ℂ k).toSubmodule := by
      rw [hcompl_sub.symm.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
    rw [map_add, hprojS_s ⟨y, hy⟩, hprojS_z z hz, add_zero]
    simpa using hz
  have hprojS_t : ∀ x : t, (⟨(projS x.1 : k), (projS x.1).2⟩ : s) ∈ tsc.ts := by
    intro x
    have hx : x.1 ∈ (center ℂ k).toSubmodule ⊔ tsc.ts.toSubmodule.map s.toSubmodule.subtype := by
      rw [← tsc.t_eq_sup]; exact x.2
    rcases Submodule.mem_sup.mp hx with ⟨z, hz, _, ⟨y, hy, rfl⟩, hzy⟩
    have hEq : (⟨(projS x.1 : k), (projS x.1).2⟩ : s) = y := Subtype.ext (by
      rw [← hzy, map_add, hprojS_z z hz, zero_add]
      exact congr_arg Subtype.val (hprojS_s y))
    rwa [hEq]
  let tToTs : t →ₗ[ℂ] tsc.ts :=
    { toFun := fun x => ⟨⟨(projS x.1 : k), (projS x.1).2⟩, hprojS_t x⟩
      map_add' := fun x y => by apply Subtype.ext; apply Subtype.ext; exact congr_arg Subtype.val (map_add projS x.1 y.1)
      map_smul' := fun c x => by apply Subtype.ext; apply Subtype.ext; exact congr_arg Subtype.val (map_smul projS c x.1) }
  have htToTs_bracket : ∀ (x : t) (w : s),
      ⁅(x.1 : k), (w : k)⁆ = (⁅(tToTs x : s), w⁆ : k) := by
    intro x w
    have hz : x.1 - ((tToTs x : s) : k) ∈ center ℂ k := hprojS_sub x.1
    have hcomm : ⁅x.1 - ((tToTs x : s) : k), (w : k)⁆ = 0 := by
      rw [← lie_skew, neg_eq_zero]
      exact hz (w : k)
    rw [sub_lie, sub_eq_zero] at hcomm
    exact hcomm
  have hts_lift : ∀ y : tsc.ts, ∃ x : t, (x.1 : k) = (y.1 : k) ∧ tToTs x = y := by
    intro y
    have hy_t : (y.1 : k) ∈ t := by
      change (y.1 : k) ∈ t.toSubmodule
      rw [tsc.t_eq_sup]
      exact Submodule.mem_sup_right ⟨y.1, y.2, rfl⟩
    refine ⟨⟨(y.1 : k), hy_t⟩, rfl, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    exact congr_arg Subtype.val (hprojS_s y.1)
  -- For each s-root γ, decompose its root vectors in g under h
  let tToH : t →ₗ[ℂ] h :=
    { toFun := fun x => ⟨(x.1 : g), tsc.t_le_h x⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  obtain ⟨hg_decomp, _⟩ := finiteDim_weightSpace_decomp_and_integral h h_sl2 (W := g)
  have hroot_decomp : ∀ (γ : tsc.ts.root) (e : s), e ∈ rootSpace tsc.ts (γ.1 : tsc.ts → ℂ) →
      ((e : s) : g) ∈
        ⨆ (α : h.root) (_ : ∀ x : t, α.1 (tToH x) = γ.1 (tToTs x)), rootSpace h (α.1 : h → ℂ) := by
    intro γ e he
    let γ_ext : t → ℂ := fun x => γ.1 (tToTs x)
    have hγ_ext_ne : γ_ext ≠ 0 := by
      intro h0
      apply LieSubalgebra.isNonZero_coe_root γ
      ext y
      obtain ⟨x, _, hxy⟩ := hts_lift y
      have := congr_fun h0 x
      simpa [γ_ext, hxy] using this
    have he_wt_t : ((e : s) : g) ∈ LieModule.weightSpace g γ_ext := by
      rw [LieModule.mem_weightSpace]
      intro x
      change ⁅((x.1 : k) : g), ((e : s) : g)⁆ = γ.1 (tToTs x) • ((e : s) : g)
      have hbr_k : ⁅(x.1 : k), (e : k)⁆ = (⁅(tToTs x : s), e⁆ : k) := htToTs_bracket x e
      have hbr_s : ⁅(tToTs x : s), e⁆ = γ.1 (tToTs x) • e :=
        IsKilling.lie_eq_smul_of_mem_rootSpace he (tToTs x)
      have h1 := congr_arg (fun z : k => (z : g)) hbr_k
      have h2 := congr_arg (fun z : s => ((z : k) : g)) hbr_s
      exact h1.trans h2
    have he_top : ((e : s) : g) ∈ (⨆ lam : Dual ℂ h, LieModule.weightSpace g (lam : h → ℂ)).toSubmodule := by
      rw [hg_decomp]; trivial
    rw [LieSubmodule.iSup_toSubmodule, Submodule.mem_iSup_iff_exists_finsupp] at he_top
    obtain ⟨c, hc_mem, hsum⟩ := he_top
    let s1 := c.support.filter (fun lam => (fun x : t => lam (tToH x)) = γ_ext)
    let s2 := c.support.filter (fun lam => (fun x : t => lam (tToH x)) ≠ γ_ext)
    have hsplit : ((e : s) : g) = (∑ lam ∈ s1, c lam) + ∑ lam ∈ s2, c lam := by
      rw [← hsum, Finsupp.sum]
      exact (Finset.sum_filter_add_sum_filter_not c.support _ _).symm
    have h1_wt : (∑ lam ∈ s1, c lam) ∈ LieModule.weightSpace g γ_ext :=
      Submodule.sum_mem _ fun lam hlam => by
        change c lam ∈ LieModule.weightSpace g γ_ext
        rw [LieModule.mem_weightSpace]; intro x
        have hEq := congr_fun (Finset.mem_filter.mp hlam).2 x
        rw [← hEq]
        exact (LieModule.mem_weightSpace (lam : h → ℂ) (c lam)).mp (hc_mem lam) (tToH x)
    have h2_zero : (∑ lam ∈ s2, c lam) = 0 := by
      let sT : Finset (t → ℂ) := s2.image (fun lam x => lam (tToH x))
      have hnot : γ_ext ∉ sT := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨lam, hlam2, hEq⟩
        exact (Finset.mem_filter.mp hlam2).2 hEq
      let gT : (t → ℂ) → g := fun χ' => ∑ lam ∈ s2.filter (fun lam => (fun x => lam (tToH x)) = χ'), c lam
      have hsum2 : (∑ lam ∈ s2, c lam) = ∑ χ' ∈ sT, gT χ' :=
        (Finset.sum_fiberwise_of_maps_to (fun lam hlam => Finset.mem_image_of_mem _ hlam) _).symm
      have hgT_mem : ∀ χ' ∈ sT, gT χ' ∈ LieModule.weightSpace g χ' := fun χ' _ =>
        Submodule.sum_mem _ fun lam hlam => by
          change c lam ∈ LieModule.weightSpace g χ'
          rw [LieModule.mem_weightSpace]; intro x
          rw [← congr_fun (Finset.mem_filter.mp hlam).2 x]
          exact (LieModule.mem_weightSpace (lam : h → ℂ) (c lam)).mp (hc_mem lam) (tToH x)
      have hmem_bot : (∑ lam ∈ s1, c lam) - ((e : s) : g) + ∑ χ' ∈ sT, gT χ' ∈ (⊥ : LieSubmodule ℂ t g) := by
        have h0 : (∑ lam ∈ s1, c lam) - ((e : s) : g) + ∑ χ' ∈ sT, gT χ' = 0 := by
          rw [← hsum2, hsplit]; abel
        rw [h0]; exact zero_mem _
      have hcomp := mem_weightSpace_component_single (⊥ : LieSubmodule ℂ t g) sT γ_ext
        ((∑ lam ∈ s1, c lam) - ((e : s) : g)) gT hnot (sub_mem h1_wt he_wt_t) hgT_mem hmem_bot
      rw [LieSubmodule.mem_bot, sub_eq_zero] at hcomp
      rw [hcomp] at hsplit
      have := eq_sub_of_add_eq' hsplit.symm
      simpa using this
    rw [hsplit, h2_zero, add_zero]
    refine Submodule.sum_mem _ fun lam hlam => ?_
    have hlam_ne0 : c lam ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hlam).1
    have hlam_res : ∀ x : t, lam (tToH x) = γ.1 (tToTs x) := congr_fun (Finset.mem_filter.mp hlam).2
    have hlam_ne : (lam : h → ℂ) ≠ 0 := fun h0 => hγ_ext_ne (funext fun x => by
      change γ.1 (tToTs x) = 0
      rw [← hlam_res x, congr_fun h0 (tToH x)]; rfl)
    have hsp_ne : rootSpace h (lam : h → ℂ) ≠ ⊥ := by
      intro hbot
      have hmem_gen : c lam ∈ rootSpace h (lam : h → ℂ) :=
        LieModule.weightSpace_le_genWeightSpace (R := ℂ) (L := h) g (lam : h → ℂ) (hc_mem lam)
      rw [hbot, LieSubmodule.mem_bot] at hmem_gen
      exact hlam_ne0 hmem_gen
    let α : h.root := ⟨⟨(lam : h → ℂ), hsp_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam_ne⟩⟩
    exact LieSubmodule.mem_iSup_of_mem α (LieSubmodule.mem_iSup_of_mem hlam_res
      (LieModule.weightSpace_le_genWeightSpace (R := ℂ) (L := h) g (lam : h → ℂ) (hc_mem lam)))
  have hex_α : ∀ γ : tsc.ts.root, ∃ α : h.root, ∀ x : t, α.1 (tToH x) = γ.1 (tToTs x) := by
    intro γ
    obtain ⟨e, he, he0⟩ := γ.1.exists_ne_zero
    have hmem := hroot_decomp γ e he
    by_contra hnone
    push Not at hnone
    have hbot : (⨆ (α : h.root) (_ : ∀ x : t, α.1 (tToH x) = γ.1 (tToTs x)),
        rootSpace h (α.1 : h → ℂ)) = ⊥ := by
      rw [eq_bot_iff]
      refine iSup_le fun α => iSup_le fun hα => ?_
      obtain ⟨x, hx⟩ := hnone α
      exact (hx (hα x)).elim
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact he0 (Subtype.ext (Subtype.ext hmem))
  choose αOf hαOf using hex_α
  let γ_val : tsc.ts.root → ℚ := fun γ => P.root'In ℚ (αOf γ) trd.H_reg.1
  have hγ_val_spec : ∀ γ : tsc.ts.root, γ_val γ ≠ 0 ∧ γ.1 (tToTs (trd.tQToT trd.H_reg)) = (γ_val γ : ℂ) := by
    intro γ
    refine ⟨trd.H_reg_ne (αOf γ), ?_⟩
    rw [← hαOf γ (trd.tQToT trd.H_reg)]
    change (αOf γ).1 ⟨((trd.tQToT trd.H_reg).1 : g), tsc.t_le_h (trd.tQToT trd.H_reg)⟩ = _
    rw [trd.tQToT_coe_h]
    have h1 := P.algebraMap_root'In_apply ℚ (αOf γ) trd.H_reg.1
    simpa [P, γ_val] using h1.symm
  -- For each s-root γ, build sl2 triple and lift h_γ to trd.t_Q
  obtain ⟨B_any⟩ := RootPairing.nonempty_base P
  have hsl2_s : ∀ γ : tsc.ts.root, ∃ (h_γ_Q : trd.t_Q) (h_γ_s : tsc.ts) (e_γ_s f_γ_s : s),
      ((h_γ_Q.1 : h) : g) = ((h_γ_s.1 : s) : g) ∧
      IsSl2Triple h_γ_s.1 e_γ_s f_γ_s ∧
      e_γ_s ∈ rootSpace tsc.ts (γ.1 : tsc.ts → ℂ) ∧
      f_γ_s ∈ rootSpace tsc.ts (-(γ.1 : tsc.ts → ℂ)) := by
    intro γ
    have hγ := LieSubalgebra.isNonZero_coe_root γ
    obtain ⟨hh, ee, ff, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hγ
    obtain rfl := ht.h_eq_coroot hγ he hf
    obtain ⟨h_γ_t, hh_t_eq, _⟩ := hts_lift (IsKilling.coroot γ.1)
    let h_γ_h : h := tToH h_γ_t
    have hh_h_coe : (h_γ_h : g) = ((IsKilling.coroot γ.1 : s) : g) := congr_arg Subtype.val hh_t_eq
    have ht_g : IsSl2Triple (h_γ_h : g) ((ee : s) : g) ((ff : s) : g) :=
      { h_ne_zero := fun h0 => ht.h_ne_zero (Subtype.ext (Subtype.ext (hh_h_coe.symm.trans h0)))
        lie_e_f := by rw [hh_h_coe]; exact congr_arg (fun z : s => ((z : k) : g)) ht.lie_e_f
        lie_h_e_nsmul := by rw [hh_h_coe]; exact congr_arg (fun z : s => ((z : k) : g)) ht.lie_h_e_nsmul
        lie_h_f_nsmul := by rw [hh_h_coe]; exact congr_arg (fun z : s => ((z : k) : g)) ht.lie_h_f_nsmul }
    have hrat_hγ : h_γ_h ∈ P.corootSpan ℚ := by
      apply mem_corootSpan_rat_of_forall_root_rat h B_any h_γ_h
      intro β _
      obtain ⟨v, hv, hv0⟩ := β.1.exists_ne_zero
      have hev : (toEnd ℂ g g (h_γ_h : g)).HasEigenvector (β.1 h_γ_h) v :=
        ⟨Module.End.mem_eigenspace_iff.mpr (IsKilling.lie_eq_smul_of_mem_rootSpace hv h_γ_h), hv0⟩
      obtain ⟨z, hz⟩ := (h_sl2 (L := g) (W := g) ht_g).2.1 _ (Module.End.hasEigenvalue_of_hasEigenvector hev)
      exact ⟨(z : ℚ), by simpa using hz.symm⟩
    let h_γ_cor : P.corootSpan ℚ := ⟨h_γ_h, hrat_hγ⟩
    have hh_γ_tQ : h_γ_cor ∈ trd.t_Q := by
      rw [trd.mem_t_Q_iff]
      apply Subtype.ext; apply Subtype.ext
      change ((trd.θ_h_Q h_γ_cor : h) : g) = (h_γ_h : g)
      rw [trd.θ_h_Q_coe, trd.θ_h_coe]
      exact h_γ_t.1.2
    exact ⟨⟨h_γ_cor, hh_γ_tQ⟩, IsKilling.coroot γ.1, ee, ff, hh_h_coe, ht, he, hf⟩
  exact ⟨tToTs, γ_val, htToTs_bracket, hts_lift, fun γ => ⟨αOf γ, hαOf γ⟩, hγ_val_spec, hroot_decomp, hsl2_s⟩

lemma exists_theta_stable_base_of_tQ (θ : g ≃ₗ⁅ℂ⁆ g) (tsc : ThetaStableCartan θ)
    (trd : ThetaRootData θ tsc)
    (H_μ : (IsKilling.rootSystem tsc.h).corootSpan ℚ) (hHμ_tQ : H_μ ∈ trd.t_Q) :
    ∃ (H_0 : trd.t_Q) (B : (IsKilling.rootSystem tsc.h).Base),
      (∀ α : tsc.h.root, B.IsPos α ↔ 0 < (IsKilling.rootSystem tsc.h).root'In ℚ α H_0.1) ∧
      (∀ α : tsc.h.root, (IsKilling.rootSystem tsc.h).root'In ℚ α H_0.1 ≠ 0) ∧
      (∀ α : tsc.h.root, 0 < (IsKilling.rootSystem tsc.h).root'In ℚ α H_0.1 →
        0 ≤ (IsKilling.rootSystem tsc.h).root'In ℚ α H_μ) ∧
      (∀ α : tsc.h.root, 0 ≤ (IsKilling.rootSystem tsc.h).root'In ℚ α H_μ →
        0 < (IsKilling.rootSystem tsc.h).root'In ℚ α trd.H_reg.1 →
        0 < (IsKilling.rootSystem tsc.h).root'In ℚ α H_0.1) ∧
      (∀ i ∈ B.support, trd.θ_root i ∈ B.support) := by
  classical
  let h := tsc.h
  let P := IsKilling.rootSystem h
  let S_nz : Finset h.root := Finset.univ.filter (fun α : h.root => P.root'In ℚ α H_μ ≠ 0)
  let M_reg : ℚ := 1 + ∑ α : h.root, |P.root'In ℚ α trd.H_reg.1|
  have hM_reg_pos : 0 < M_reg := by
    have : 0 ≤ ∑ α : h.root, |P.root'In ℚ α trd.H_reg.1| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hM_reg_gt : ∀ α : h.root, |P.root'In ℚ α trd.H_reg.1| < M_reg := fun α => by
    have hle : |P.root'In ℚ α trd.H_reg.1| ≤ ∑ β : h.root, |P.root'In ℚ β trd.H_reg.1| :=
      Finset.single_le_sum (f := fun β : h.root => |P.root'In ℚ β trd.H_reg.1|)
        (fun β _ => abs_nonneg _) (Finset.mem_univ α)
    linarith
  let ε : ℚ := if hne : S_nz.Nonempty then (S_nz.inf' hne (fun α => |P.root'In ℚ α H_μ|)) / (2 * M_reg) else 1
  have hε_pos : 0 < ε := by
    by_cases hne : S_nz.Nonempty
    · simp only [ε, dif_pos hne]
      have hmin_pos : 0 < S_nz.inf' hne (fun α => |P.root'In ℚ α H_μ|) :=
        (Finset.lt_inf'_iff hne).mpr fun α hα => abs_pos.mpr (Finset.mem_filter.mp hα).2
      exact div_pos hmin_pos (mul_pos (by norm_num) hM_reg_pos)
    · simp only [ε, dif_neg hne]; norm_num
  let H_0 : P.corootSpan ℚ := H_μ + ε • trd.H_reg.1
  have hH0_tQ : H_0 ∈ trd.t_Q := Submodule.add_mem _ hHμ_tQ (Submodule.smul_mem _ ε trd.H_reg.2)
  have hH0_val : ∀ α : h.root, P.root'In ℚ α H_0 = P.root'In ℚ α H_μ + ε * P.root'In ℚ α trd.H_reg.1 := by
    intro α; simp [H_0]
  have hH0_sign : ∀ α : h.root, P.root'In ℚ α H_0 ≠ 0 ∧
      (0 < P.root'In ℚ α H_0 → 0 ≤ P.root'In ℚ α H_μ) ∧
      (0 ≤ P.root'In ℚ α H_μ → 0 < P.root'In ℚ α trd.H_reg.1 → 0 < P.root'In ℚ α H_0) := by
    intro α
    rw [hH0_val α]
    by_cases h0 : P.root'In ℚ α H_μ = 0
    · rw [h0, zero_add]
      exact ⟨mul_ne_zero hε_pos.ne' (trd.H_reg_ne α), fun _ => le_refl 0,
        fun _ hr => mul_pos hε_pos hr⟩
    · have hα_mem : α ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ α, h0⟩
      have hne : S_nz.Nonempty := ⟨α, hα_mem⟩
      let m_min : ℚ := S_nz.inf' hne (fun β => |P.root'In ℚ β H_μ|)
      have hε_eq : ε = m_min / (2 * M_reg) := by simp [ε, hne, m_min]
      have hmin_pos : 0 < m_min :=
        (Finset.lt_inf'_iff hne).mpr fun β hβ => abs_pos.mpr (Finset.mem_filter.mp hβ).2
      have hmin_le : m_min ≤ |P.root'In ℚ α H_μ| := Finset.inf'_le _ hα_mem
      have hbound : |ε * P.root'In ℚ α trd.H_reg.1| < |P.root'In ℚ α H_μ| / 2 := by
        rw [abs_mul, abs_of_pos hε_pos, hε_eq]
        have hpos_coef : 0 < m_min / (2 * M_reg) := div_pos hmin_pos (mul_pos (by norm_num) hM_reg_pos)
        have h1 : m_min / (2 * M_reg) * |P.root'In ℚ α trd.H_reg.1| < m_min / (2 * M_reg) * M_reg :=
          mul_lt_mul_of_pos_left (hM_reg_gt α) hpos_coef
        have h2 : m_min / (2 * M_reg) * M_reg = m_min / 2 := by
          field_simp [hM_reg_pos.ne']
        linarith
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · have habs : |P.root'In ℚ α H_μ| = -P.root'In ℚ α H_μ := abs_of_neg hneg
        rw [habs] at hbound
        have hlt : P.root'In ℚ α H_μ + ε * P.root'In ℚ α trd.H_reg.1 < 0 := by
          linarith [(abs_lt.mp hbound).2]
        exact ⟨hlt.ne, fun hp => by linarith, fun hge _ => by linarith⟩
      · have habs : |P.root'In ℚ α H_μ| = P.root'In ℚ α H_μ := abs_of_pos hpos
        rw [habs] at hbound
        have hgt : 0 < P.root'In ℚ α H_μ + ε * P.root'In ℚ α trd.H_reg.1 := by
          linarith [(abs_lt.mp hbound).1]
        exact ⟨hgt.ne', fun _ => hpos.le, fun _ _ => hgt⟩
  obtain ⟨C, hcomplR⟩ := Submodule.exists_isCompl (P.rootSpan ℚ)
  let projR : Dual ℂ h →ₗ[ℚ] P.rootSpan ℚ := Submodule.projectionOnto (P.rootSpan ℚ) C hcomplR
  let f_H0 : Dual ℚ (Dual ℂ h) := (LinearMap.flip trd.pairQ H_0).comp projR
  have hf_H0_root : ∀ α : h.root, f_H0 (P.root α) = P.root'In ℚ α H_0 := fun α => by
    have hp : projR (P.root α) = P.rootSpanMem ℚ α :=
      Submodule.projectionOnto_apply_left hcomplR (P.rootSpanMem ℚ α)
    change trd.pairQ (projR (P.root α)) H_0 = P.root'In ℚ α H_0
    rw [hp]
    apply FaithfulSMul.algebraMap_injective ℚ ℂ
    rw [trd.algebraMap_pairQ, P.algebraMap_root'In_apply]; rfl
  have hf_H0_ne : ∀ α : h.root, f_H0 (P.root α) ≠ 0 := fun α => by
    rw [hf_H0_root α]; exact (hH0_sign α).1
  let := P.indexNeg
  let B : P.Base := RootPairing.Base.mk' P
    (IsAddIndecomposable.baseOf P.root (f_H0 : Dual ℂ h →+ ℚ))
    (P.linearIndepOn_root_baseOf f_H0 hf_H0_ne)
    (fun i => IsAddIndecomposable.mem_or_neg_mem_closure_baseOf P.root (f_H0 : Dual ℂ h →+ ℚ) i (hf_H0_ne i) (by simp))
  have hB_pos_iff : ∀ α : h.root, B.IsPos α ↔ 0 < P.root'In ℚ α H_0 := by
    have hfwd : ∀ α : h.root, B.IsPos α → 0 < P.root'In ℚ α H_0 := fun α hα => by
      rw [← hf_H0_root α]
      refine hα.induction_on_add (p := fun β => 0 < f_H0 (P.root β))
        (fun i hi => ?_) (fun a b c hc ha hb => ?_)
      · have hi' : i ∈ IsAddIndecomposable.baseOf P.root (f_H0 : Dual ℂ h →+ ℚ) := by
          simpa [B, RootPairing.Base.mk'] using hi
        exact hi'.1
      · have hb' : b ∈ IsAddIndecomposable.baseOf P.root (f_H0 : Dual ℂ h →+ ℚ) := by
          simpa [B, RootPairing.Base.mk'] using hb
        rw [hc, map_add]; exact add_pos ha hb'.1
    intro α
    refine ⟨hfwd α, fun hpos => ?_⟩
    rcases RootPairing.Base.IsPos.or_neg B α with h | h
    · exact h
    · exfalso
      have hneg := hfwd (-α) h
      have hroot_neg : P.root (-α) = -P.root α := by
        rw [P.indexNeg_neg, P.root_reflectionPerm, P.reflection_apply_self]
      have hneg' : P.root'In ℚ (-α) H_0 = -P.root'In ℚ α H_0 := by
        rw [← hf_H0_root (-α), ← hf_H0_root α, hroot_neg, map_neg]
      linarith
  have hf_H0_θ : ∀ α : h.root, f_H0 (P.root (trd.θ_root α)) = f_H0 (P.root α) := fun α => by
    rw [hf_H0_root, hf_H0_root]
    apply FaithfulSMul.algebraMap_injective ℚ ℂ
    rw [P.algebraMap_root'In_apply, P.algebraMap_root'In_apply]
    change (trd.θ_root α).1 H_0.1 = α.1 H_0.1
    rw [trd.θ_root_apply, ← trd.θ_h_Q_coe, (trd.mem_t_Q_iff H_0).mp hH0_tQ]
  have hθ_pres_B : ∀ i : h.root, i ∈ B.support → trd.θ_root i ∈ B.support := by
    intro i hi
    have hi' : i ∈ IsAddIndecomposable.baseOf P.root (f_H0 : Dual ℂ h →+ ℚ) := by
      simpa [B, RootPairing.Base.mk'] using hi
    have hmem : trd.θ_root i ∈ IsAddIndecomposable.baseOf P.root (f_H0 : Dual ℂ h →+ ℚ) := by
      refine ⟨by change 0 < f_H0 (P.root (trd.θ_root i)); rw [hf_H0_θ]; exact hi'.1, ?_⟩
      intro a ha b hb hab
      have hab' : P.root i = P.root (trd.θ_root a) + P.root (trd.θ_root b) := by
        ext x
        have h1 := LinearMap.congr_fun hab (trd.θ_h x)
        simp only [LinearMap.add_apply] at h1
        change i.1 x = (trd.θ_root a).1 x + (trd.θ_root b).1 x
        rw [trd.θ_root_apply, trd.θ_root_apply]
        have h2 : (trd.θ_root i).1 (trd.θ_h x) = i.1 x := by
          rw [trd.θ_root_apply, trd.θ_h_invol]
        rw [← h2]; exact h1
      have ha' : 0 < f_H0 (P.root (trd.θ_root a)) := by rw [hf_H0_θ]; exact ha
      have hb' : 0 < f_H0 (P.root (trd.θ_root b)) := by rw [hf_H0_θ]; exact hb
      rcases hi'.2 (trd.θ_root a) ha' (trd.θ_root b) hb' hab' with h0 | h0
      · left; ext x
        have := LinearMap.congr_fun h0 (trd.θ_h x)
        simpa [P, trd.θ_root_apply, trd.θ_h_invol] using this
      · right; ext x
        have := LinearMap.congr_fun h0 (trd.θ_h x)
        simpa [P, trd.θ_root_apply, trd.θ_h_invol] using this
    simpa [B, RootPairing.Base.mk'] using hmem
  exact ⟨⟨H_0, hH0_tQ⟩, B, hB_pos_iff, fun α => (hH0_sign α).1, fun α => (hH0_sign α).2.1,
    fun α => (hH0_sign α).2.2, hθ_pres_B⟩

structure WeightLiftData (θ : g ≃ₗ⁅ℂ⁆ g) (tsc : ThetaStableCartan θ)
    (M : Type) [AddCommGroup M] [Module ℂ M]
    [LieRingModule (fixSub θ) M] [LieModule ℂ (fixSub θ) M] where
  B : (IsKilling.rootSystem tsc.h).Base
  Λ : Dual ℂ tsc.h
  Λ_dom : ∀ i ∈ B.support, ∃ m : ℕ, Λ (IsKilling.coroot i.1) = (m : ℂ)
  μ : Dual ℂ tsc.t
  Λ_res : ∀ x : tsc.t, Λ ⟨(x.1 : g), tsc.t_le_h x⟩ = μ x
  m_μ : M
  m_μ_ne_zero : m_μ ≠ 0
  m_μ_weight : ∀ x : tsc.t, ⁅x, m_μ⁆ = μ x • m_μ
  H_0_t : tsc.t
  H_0_pos : ∀ i ∈ B.support, ∃ q : ℚ, 0 < q ∧ i.1 ⟨(H_0_t.1 : g), tsc.t_le_h H_0_t⟩ = (q : ℂ)
  tToTs : tsc.t →ₗ[ℂ] tsc.ts
  tToTs_bracket : ∀ (x : tsc.t) (w : derivedSeries ℂ (fixSub θ) 1),
    ⁅(x.1 : fixSub θ), (w : fixSub θ)⁆ = (⁅(tToTs x : derivedSeries ℂ (fixSub θ) 1), w⁆ : fixSub θ)
  ts_lift : ∀ y : tsc.ts, ∃ x : tsc.t, (x.1 : fixSub θ) = (y.1 : fixSub θ) ∧ tToTs x = y
  γ_val : tsc.ts.root → ℚ
  γ_val_ne : ∀ γ : tsc.ts.root, γ_val γ ≠ 0
  γ_val_neg : ∀ γ γ' : tsc.ts.root, (γ'.1 : tsc.ts → ℂ) = -(γ.1 : tsc.ts → ℂ) → γ_val γ' = -γ_val γ
  γ_val_H0 : ∀ γ : tsc.ts.root, 0 < γ_val γ →
    ∃ q : ℚ, 0 < q ∧ γ.1 (tToTs H_0_t) = (q : ℂ)
  k_pos_kills_m_μ : ∀ γ : tsc.ts.root, 0 < γ_val γ →
    ∀ e ∈ rootSpace tsc.ts (γ.1 : tsc.ts → ℂ), ⁅(e : fixSub θ), m_μ⁆ = 0
  k_pos_in_g_pos : ∀ γ : tsc.ts.root, 0 < γ_val γ →
    ∀ e ∈ rootSpace tsc.ts (γ.1 : tsc.ts → ℂ),
      ((e : derivedSeries ℂ (fixSub θ) 1) : g) ∈
        ⨆ (α : tsc.h.root) (_ : B.IsPos α), rootSpace tsc.h (α.1 : tsc.h → ℂ)

lemma exists_weightLiftData (θ : g ≃ₗ⁅ℂ⁆ g) (tsc : ThetaStableCartan θ)
    (trd : ThetaRootData θ tsc)
    (h_sl2 : ∀ {L W : Type} [LieRing L] [LieAlgebra ℂ L]
      [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
      [FiniteDimensional ℂ W] {h' e' f' : L}, IsSl2Triple h' e' f' →
      (⨆ μ : ℂ, (toEnd ℂ L W h').eigenspace μ) = ⊤ ∧
      (∀ c : ℂ, (toEnd ℂ L W h').HasEigenvalue c → ∃ z : ℤ, (z : ℂ) = c) ∧
      (∀ (k : ℕ) (w : W), w ≠ 0 → ⁅h', w⁆ = (k : ℂ) • w → (toEnd ℂ L W f' ^ k) w ≠ 0) ∧
      (∀ (k : ℕ) (w : W), w ≠ 0 → ⁅h', w⁆ = (-(k : ℂ)) • w → (toEnd ℂ L W e' ^ k) w ≠ 0))
    {M : Type} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (fixSub θ) M] [LieModule ℂ (fixSub θ) M]
    [LieModule.IsIrreducible ℂ (fixSub θ) M]
    {W : Type} [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    [FiniteDimensional ℂ W]
    (f_emb : M →ₗ⁅ℂ, fixSub θ⁆ W) (hf_emb : Function.Injective f_emb) :
    Nonempty (WeightLiftData θ tsc M) := by
  classical
  have : tsc.h.IsCartanSubalgebra := tsc.h_cartan
  have : IsLieAbelian tsc.t := tsc.t_abelian
  have : LieAlgebra.IsSemisimple ℂ (derivedSeries ℂ (fixSub θ) 1) := tsc.s_semisimple
  have : tsc.ts.IsCartanSubalgebra := tsc.ts_cartan
  have : FiniteDimensional ℂ M := FiniteDimensional.of_injective f_emb.toLinearMap hf_emb
  let k := fixSub θ
  let s := derivedSeries ℂ k 1
  let t := tsc.t
  let h := tsc.h
  let P := IsKilling.rootSystem h
  obtain ⟨μ, m_μ, lam₀Q, q_μ, hm_ne, hm_wt, hlam₀_res, hlam₀_int, hμ_Hreg, hμ_max⟩ :=
    exists_highest_t_weight_of_M θ tsc trd h_sl2 f_emb hf_emb
  obtain ⟨tToTs, γ_val, htToTs_bracket, hts_lift, hex_α, hγ_val_spec, hroot_decomp, hsl2_s⟩ :=
    exists_tToTs_and_s_roots θ tsc trd h_sl2
  -- Show positive s-roots kill m_μ
  have hk_pos_kills : ∀ γ : tsc.ts.root, 0 < γ_val γ →
      ∀ e ∈ rootSpace tsc.ts (γ.1 : tsc.ts → ℂ), ⁅(e : k), m_μ⁆ = 0 := by
    intro γ hγpos e he
    let γ_ext : Dual ℂ t := ((IsKilling.rootSystem tsc.ts).root γ).comp tToTs
    have hwt_em : ⁅(e : k), m_μ⁆ ∈ LieModule.weightSpace M ((μ + γ_ext : Dual ℂ t) : t → ℂ) := by
      rw [LieModule.mem_weightSpace]
      intro x
      change ⁅(x.1 : k), ⁅(e : k), m_μ⁆⁆ = (μ x + γ.1 (tToTs x)) • ⁅(e : k), m_μ⁆
      rw [leibniz_lie, htToTs_bracket x e]
      have hbr_k : (⁅(tToTs x : s), e⁆ : k) = γ.1 (tToTs x) • (e : k) :=
        congr_arg Subtype.val (IsKilling.lie_eq_smul_of_mem_rootSpace he (tToTs x))
      rw [hbr_k]
      change ⁅γ.1 (tToTs x) • (e : k), m_μ⁆ + ⁅(e : k), ⁅x, m_μ⁆⁆ = _
      rw [smul_lie, hm_wt x, lie_smul, add_smul, add_comm]
    by_contra hne
    have hne_bot : LieModule.weightSpace M ((μ + γ_ext : Dual ℂ t) : t → ℂ) ≠ ⊥ := by
      intro hbot; rw [hbot, LieSubmodule.mem_bot] at hwt_em; exact hne hwt_em
    obtain ⟨q', hq'eq, hq'le⟩ := hμ_max (μ + γ_ext) hne_bot
    have hval : (μ + γ_ext) (trd.tQToT trd.H_reg) = ((q_μ + γ_val γ : ℚ) : ℂ) := by
      simp only [LinearMap.add_apply, hμ_Hreg, γ_ext, LinearMap.comp_apply, Rat.cast_add]
      congr 1; exact (hγ_val_spec γ).2
    have hq_eq : q' = q_μ + γ_val γ :=
      Rat.cast_injective (α := ℂ) (hq'eq.symm.trans hval)
    linarith
  -- Symmetrized weight muTildeQ and its Killing-dual H_μ ∈ t_Q
  have hθ_dual_Q_invol : ∀ w, trd.θ_dual_Q (trd.θ_dual_Q w) = w := fun w =>
    Subtype.ext (by ext u; rw [trd.θ_dual_Q_coe, trd.θ_dual_apply, trd.θ_dual_Q_coe, trd.θ_dual_apply, trd.θ_h_invol])
  have hθ_h_Q_invol : ∀ w, trd.θ_h_Q (trd.θ_h_Q w) = w := fun w =>
    Subtype.ext (by rw [trd.θ_h_Q_coe, trd.θ_h_Q_coe, trd.θ_h_invol])
  let muTildeQ : P.rootSpan ℚ := (2⁻¹ : ℚ) • (lam₀Q + trd.θ_dual_Q lam₀Q)
  have hmuTilde_θ : trd.θ_dual_Q muTildeQ = muTildeQ := by
    simp only [muTildeQ, map_smul, map_add, hθ_dual_Q_invol]
    rw [add_comm]
  have hmuTilde_res : ∀ x : t, muTildeQ.1 ⟨(x.1 : g), tsc.t_le_h x⟩ = μ x := by
    intro x
    let xh : h := ⟨(x.1 : g), tsc.t_le_h x⟩
    have hxh_θ : trd.θ_h xh = xh := Subtype.ext (by rw [trd.θ_h_coe]; exact x.1.2)
    have h1 : (trd.θ_dual_Q lam₀Q).1 xh = μ x := by
      rw [trd.θ_dual_Q_coe, trd.θ_dual_apply, hxh_θ]
      exact hlam₀_res x
    change ((2⁻¹ : ℚ) : ℂ) * (lam₀Q.1 xh + (trd.θ_dual_Q lam₀Q).1 xh) = μ x
    rw [hlam₀_res x, h1]; push_cast; ring
  let H_μ : P.corootSpan ℚ := (trd.B_Q.toDual trd.B_Q_nd).symm (trd.pairQ muTildeQ)
  have hHμ_def : ∀ y : P.corootSpan ℚ, trd.B_Q H_μ y = trd.pairQ muTildeQ y := fun y => by
    have h1 := LinearEquiv.apply_symm_apply (trd.B_Q.toDual trd.B_Q_nd) (trd.pairQ muTildeQ)
    exact LinearMap.congr_fun h1 y
  have hHμ_tQ : H_μ ∈ trd.t_Q := by
    rw [trd.mem_t_Q_iff]
    apply (trd.B_Q.toDual trd.B_Q_nd).injective
    ext y
    change trd.B_Q (trd.θ_h_Q H_μ) y = trd.B_Q H_μ y
    have h1 : trd.B_Q (trd.θ_h_Q H_μ) y = trd.B_Q H_μ (trd.θ_h_Q y) := by
      have := trd.B_Q_theta H_μ (trd.θ_h_Q y)
      rw [hθ_h_Q_invol] at this
      exact this
    rw [h1, hHμ_def, hHμ_def]
    apply FaithfulSMul.algebraMap_injective ℚ ℂ
    rw [trd.algebraMap_pairQ, trd.algebraMap_pairQ, trd.θ_h_Q_coe, ← trd.θ_dual_apply,
      ← trd.θ_dual_Q_coe, hmuTilde_θ]
  -- Non-negativity of H_μ on positive s-roots
  have hHμ_s_nonneg : ∀ (γ : tsc.ts.root), 0 < γ_val γ →
      ∀ (α : h.root), (∀ x : t, α.1 ⟨(x.1 : g), tsc.t_le_h x⟩ = γ.1 (tToTs x)) →
        0 ≤ P.root'In ℚ α H_μ := by
    intro γ hγpos α hα_res
    obtain ⟨h_γ_Q, h_γ_s, e_γ_s, f_γ_s, hh_coe, ht_s, he_s, _⟩ := hsl2_s γ
    have ht_k : IsSl2Triple (h_γ_s.1 : k) (e_γ_s : k) (f_γ_s : k) :=
      { h_ne_zero := fun h0 => ht_s.h_ne_zero (Subtype.ext h0)
        lie_e_f := congr_arg Subtype.val ht_s.lie_e_f
        lie_h_e_nsmul := congr_arg Subtype.val ht_s.lie_h_e_nsmul
        lie_h_f_nsmul := congr_arg Subtype.val ht_s.lie_h_f_nsmul }
    have ht_g : IsSl2Triple ((h_γ_Q.1 : h) : g) ((e_γ_s : s) : g) ((f_γ_s : s) : g) :=
      { h_ne_zero := fun h0 => ht_s.h_ne_zero (Subtype.ext (Subtype.ext (hh_coe.symm.trans h0)))
        lie_e_f := by rw [hh_coe]; exact congr_arg (fun z : s => ((z : k) : g)) ht_s.lie_e_f
        lie_h_e_nsmul := by rw [hh_coe]; exact congr_arg (fun z : s => ((z : k) : g)) ht_s.lie_h_e_nsmul
        lie_h_f_nsmul := by rw [hh_coe]; exact congr_arg (fun z : s => ((z : k) : g)) ht_s.lie_h_f_nsmul }
    have hprim : ht_k.HasPrimitiveVectorWith m_μ (μ (trd.tQToT h_γ_Q)) :=
      { ne_zero := hm_ne
        lie_h := by
          have heq : (h_γ_s.1 : k) = (trd.tQToT h_γ_Q).1 :=
            Subtype.ext hh_coe.symm
          rw [heq]; exact hm_wt (trd.tQToT h_γ_Q)
        lie_e := hk_pos_kills γ hγpos e_γ_s he_s }
    obtain ⟨d, hd⟩ := hprim.exists_nat
    have hB_Hμ_hγ : trd.B_Q H_μ h_γ_Q.1 = (d : ℚ) := by
      apply FaithfulSMul.algebraMap_injective ℚ ℂ
      rw [hHμ_def, trd.algebraMap_pairQ]
      have h1 := hmuTilde_res (trd.tQToT h_γ_Q)
      rw [trd.tQToT_coe_h] at h1
      simpa [h1] using hd
    have hHμ_br : ⁅((H_μ : h) : g), ((e_γ_s : s) : g)⁆ =
        algebraMap ℚ ℂ (P.root'In ℚ α H_μ) • ((e_γ_s : s) : g) := by
      have h1 : ⁅((trd.tQToT ⟨H_μ, hHμ_tQ⟩).1 : k), (e_γ_s : k)⁆ =
          (⁅(tToTs (trd.tQToT ⟨H_μ, hHμ_tQ⟩) : s), e_γ_s⁆ : k) :=
        htToTs_bracket (trd.tQToT ⟨H_μ, hHμ_tQ⟩) e_γ_s
      have hbr_s : ⁅(tToTs (trd.tQToT ⟨H_μ, hHμ_tQ⟩) : s), e_γ_s⁆ =
          γ.1 (tToTs (trd.tQToT ⟨H_μ, hHμ_tQ⟩)) • e_γ_s :=
        IsKilling.lie_eq_smul_of_mem_rootSpace he_s (tToTs (trd.tQToT ⟨H_μ, hHμ_tQ⟩))
      have h2 : γ.1 (tToTs (trd.tQToT ⟨H_μ, hHμ_tQ⟩)) = algebraMap ℚ ℂ (P.root'In ℚ α H_μ) := by
        rw [← hα_res (trd.tQToT ⟨H_μ, hHμ_tQ⟩), trd.tQToT_coe_h, P.algebraMap_root'In_apply]
        rfl
      have h3 := (congr_arg (fun z : k => (z : g)) h1).trans (congr_arg (fun z : s => ((z : k) : g)) hbr_s)
      change ⁅((H_μ : h) : g), ((e_γ_s : s) : g)⁆ = _ at h3
      simpa [h2] using h3
    have hkill := killingForm_sl2_h_eq ht_g ((H_μ : h) : g) _ hHμ_br
    have hkillQ : 2 * trd.B_Q h_γ_Q.1 H_μ = trd.B_Q h_γ_Q.1 h_γ_Q.1 * P.root'In ℚ α H_μ := by
      apply FaithfulSMul.algebraMap_injective ℚ ℂ
      simpa only [map_mul, map_ofNat, trd.algebraMap_B_Q] using hkill
    have hhγ_ne : h_γ_Q.1 ≠ 0 := fun h0 => ht_g.h_ne_zero (by simp [h0])
    have hpos_norm : 0 < trd.B_Q h_γ_Q.1 h_γ_Q.1 := trd.B_Q_pos h_γ_Q.1 hhγ_ne
    have hsym : trd.B_Q h_γ_Q.1 H_μ = (d : ℚ) := by rw [trd.B_Q_symm.eq, hB_Hμ_hγ]
    rw [hsym] at hkillQ
    have hnn : 0 ≤ trd.B_Q h_γ_Q.1 h_γ_Q.1 * P.root'In ℚ α H_μ := by
      rw [← hkillQ]; positivity
    exact nonneg_of_mul_nonneg_right hnn hpos_norm
  obtain ⟨H_0_sub, B, hB_pos_iff, hH0_ne, hH0_le_Hμ, hH0_pos_of, hθ_pres_B⟩ :=
    exists_theta_stable_base_of_tQ θ tsc trd H_μ hHμ_tQ
  let H_0 : P.corootSpan ℚ := H_0_sub.1
  have hH0_tQ : H_0 ∈ trd.t_Q := H_0_sub.2
  let σ : B.support → B.support := fun i => ⟨trd.θ_root i.1, hθ_pres_B i.1 i.2⟩
  have hσ_invol : ∀ i : B.support, σ (σ i) = i := fun i => Subtype.ext (trd.θ_root_invol i.1)
  -- For each i ∈ B.support, n i + n (σ i) ≥ 0
  choose nVal hnVal using fun i : B.support => hlam₀_int i.1
  have hn_sum_nonneg : ∀ i : B.support, 0 ≤ nVal i + nVal (σ i) := by
    intro i
    have hi_pos : 0 < P.root'In ℚ i.1 H_0 := (hB_pos_iff i.1).mp (B.isPos_of_mem_support i.2)
    have hi_Hμ : 0 ≤ P.root'In ℚ i.1 H_μ := hH0_le_Hμ i.1 hi_pos
    have hhi_nonZero : i.1.1.IsNonZero := LieSubalgebra.isNonZero_coe_root i.1
    obtain ⟨hh, ee, ff, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hhi_nonZero
    obtain rfl := ht.h_eq_coroot hhi_nonZero he hf
    have hbr : ⁅((H_μ : h) : g), ee⁆ = algebraMap ℚ ℂ (P.root'In ℚ i.1 H_μ) • ee := by
      rw [P.algebraMap_root'In_apply]
      exact IsKilling.lie_eq_smul_of_mem_rootSpace he H_μ.1
    have hkill := killingForm_sl2_h_eq ht ((H_μ : h) : g) _ hbr
    have hkillQ : 2 * trd.B_Q (P.corootSpanMem ℚ i.1) H_μ =
        trd.B_Q (P.corootSpanMem ℚ i.1) (P.corootSpanMem ℚ i.1) * P.root'In ℚ i.1 H_μ := by
      apply FaithfulSMul.algebraMap_injective ℚ ℂ
      simp only [map_mul, map_ofNat, trd.algebraMap_B_Q]
      change 2 * killingForm ℂ g (P.coroot i.1 : g) (H_μ.1 : g) =
        killingForm ℂ g (P.coroot i.1 : g) (P.coroot i.1 : g) * algebraMap ℚ ℂ (P.root'In ℚ i.1 H_μ)
      simpa only [P, IsKilling.rootSystem_coroot_apply] using hkill
    have hcor_ne : P.corootSpanMem ℚ i.1 ≠ 0 := fun h0 => ht.h_ne_zero (by
      have h1 : ((P.corootSpanMem ℚ i.1 : h) : g) = 0 :=
        congr_arg (fun z : P.corootSpan ℚ => ((z : h) : g)) h0
      exact h1)
    have hnorm_pos : 0 < trd.B_Q (P.corootSpanMem ℚ i.1) (P.corootSpanMem ℚ i.1) :=
      trd.B_Q_pos _ hcor_ne
    have h2B_nn : 0 ≤ 2 * trd.B_Q (P.corootSpanMem ℚ i.1) H_μ := by
      rw [hkillQ]; exact mul_nonneg hnorm_pos.le hi_Hμ
    have h2B_eq : ((nVal i + nVal (σ i) : ℤ) : ℚ) = 2 * trd.B_Q (P.corootSpanMem ℚ i.1) H_μ := by
      apply FaithfulSMul.algebraMap_injective ℚ ℂ
      rw [trd.B_Q_symm.eq, hHμ_def, map_mul, map_ofNat, trd.algebraMap_pairQ]
      change (((nVal i + nVal (σ i) : ℤ) : ℚ) : ℂ) = 2 * muTildeQ.1 (IsKilling.coroot i.1.1)
      have h1 : 2 * muTildeQ.1 (IsKilling.coroot i.1.1) =
          lam₀Q.1 (IsKilling.coroot i.1.1) + lam₀Q.1 (trd.θ_h (IsKilling.coroot i.1.1)) := by
        change 2 * (((2⁻¹ : ℚ) : ℂ) * (lam₀Q.1 (IsKilling.coroot i.1.1) +
          (trd.θ_dual_Q lam₀Q).1 (IsKilling.coroot i.1.1))) = _
        rw [trd.θ_dual_Q_coe, trd.θ_dual_apply]; push_cast; ring
      rw [h1, trd.θ_h_coroot i.1, hnVal i, hnVal (σ i)]
      push_cast; ring
    have hq_nn : (0 : ℚ) ≤ ((nVal i + nVal (σ i) : ℤ) : ℚ) := h2B_eq ▸ h2B_nn
    exact_mod_cast hq_nn
  -- Choose m : B.support → ℕ with (m i : ℤ) + (m (σ i) : ℤ) = nVal i + nVal (σ i)
  let eB : B.support ≃ Fin (Fintype.card B.support) := Fintype.equivFin B.support
  let mVal : B.support → ℕ := fun i =>
    if σ i = i then (nVal i).toNat
    else if eB i < eB (σ i) then (nVal i + nVal (σ i)).toNat
    else 0
  have hmVal_sum : ∀ i : B.support, (mVal i : ℤ) + (mVal (σ i) : ℤ) = nVal i + nVal (σ i) := by
    intro i
    have hnn := hn_sum_nonneg i
    by_cases hfix : σ i = i
    · have hni : 0 ≤ nVal i := by rw [hfix] at hnn; omega
      simp only [mVal, hfix, ↓reduceIte]
      have := Int.toNat_of_nonneg hni; omega
    · have hfix' : σ (σ i) ≠ σ i := by rw [hσ_invol]; exact Ne.symm hfix
      have hne_eB : eB i ≠ eB (σ i) := fun h => hfix (eB.injective h).symm
      rcases lt_or_gt_of_ne hne_eB with hlt | hgt
      · have hnot : ¬ eB (σ i) < eB (σ (σ i)) := by rw [hσ_invol]; exact not_lt.mpr hlt.le
        simp only [mVal, hfix, hfix', hlt, hnot, ↓reduceIte, Nat.cast_zero, add_zero]
        exact Int.toNat_of_nonneg hnn
      · have hnot : ¬ eB i < eB (σ i) := not_lt.mpr hgt.le
        have hlt' : eB (σ i) < eB (σ (σ i)) := by rw [hσ_invol]; exact hgt
        simp only [mVal, hfix, hfix', hnot, hlt', ↓reduceIte, Nat.cast_zero, zero_add]
        rw [hσ_invol, add_comm (nVal (σ i))]
        exact Int.toNat_of_nonneg hnn
  -- Define Λ : Dual ℂ h via B.toCoweightBasis
  let Λ : Dual ℂ h := B.toCoweightBasis.constr ℂ (fun i => (mVal i : ℂ))
  have hΛ_cor : ∀ i : B.support, Λ (IsKilling.coroot i.1.1) = (mVal i : ℂ) := fun i => by
    rw [← IsKilling.rootSystem_coroot_apply h i.1, ← B.toCoweightBasis_apply i]
    exact B.toCoweightBasis.constr_basis (S := ℂ) (f := fun j => (mVal j : ℂ)) i
  have hΛ_sym : Λ + trd.θ_dual Λ = (2 : ℂ) • muTildeQ.1 := by
    apply B.toCoweightBasis.ext
    intro i
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, trd.θ_dual_apply,
      B.toCoweightBasis_apply, IsKilling.rootSystem_coroot_apply]
    rw [trd.θ_h_coroot i.1]
    have hσ_coe : IsKilling.coroot (trd.θ_root i.1).1 = IsKilling.coroot (σ i).1.1 := rfl
    rw [hσ_coe, hΛ_cor i, hΛ_cor (σ i)]
    have hsumC : ((mVal i : ℂ) + (mVal (σ i) : ℂ)) = ((nVal i : ℂ) + (nVal (σ i) : ℂ)) := by
      have h1 := congr_arg (Int.cast (R := ℂ)) (hmVal_sum i)
      simpa using h1
    rw [hsumC, ← hnVal i, ← hnVal (σ i)]
    change lam₀Q.1 (IsKilling.coroot i.1.1) + lam₀Q.1 (IsKilling.coroot (trd.θ_root i.1).1) =
      2 * (((2⁻¹ : ℚ) : ℂ) * (lam₀Q.1 (IsKilling.coroot i.1.1) +
        (trd.θ_dual_Q lam₀Q).1 (IsKilling.coroot i.1.1)))
    rw [trd.θ_dual_Q_coe, trd.θ_dual_apply, trd.θ_h_coroot i.1]; push_cast; ring
  have hΛ_res : ∀ x : t, Λ ⟨(x.1 : g), tsc.t_le_h x⟩ = μ x := by
    intro x
    let xh : h := ⟨(x.1 : g), tsc.t_le_h x⟩
    have hxh_θ : trd.θ_h xh = xh := Subtype.ext (by rw [trd.θ_h_coe]; exact x.1.2)
    have h1 := LinearMap.congr_fun hΛ_sym xh
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, trd.θ_dual_apply, hxh_θ] at h1
    rw [hmuTilde_res x] at h1
    have h2 : (2 : ℂ) * Λ xh = (2 : ℂ) * μ x := by linear_combination h1
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
  let H_0_t : t := trd.tQToT ⟨H_0, hH0_tQ⟩
  exact ⟨{
    B := B
    Λ := Λ
    Λ_dom := fun i hi => ⟨mVal ⟨i, hi⟩, hΛ_cor ⟨i, hi⟩⟩
    μ := μ
    Λ_res := hΛ_res
    m_μ := m_μ
    m_μ_ne_zero := hm_ne
    m_μ_weight := hm_wt
    H_0_t := H_0_t
    H_0_pos := fun i hi => ⟨P.root'In ℚ i H_0, (hB_pos_iff i).mp (B.isPos_of_mem_support hi), by
      rw [trd.tQToT_coe_h]
      have h1 := P.algebraMap_root'In_apply ℚ i H_0
      simpa [P] using h1.symm⟩
    tToTs := tToTs
    tToTs_bracket := htToTs_bracket
    ts_lift := hts_lift
    γ_val := γ_val
    γ_val_ne := fun γ => (hγ_val_spec γ).1
    γ_val_neg := fun γ γ' hneg => by
      apply Rat.cast_injective (α := ℂ)
      rw [Rat.cast_neg, ← (hγ_val_spec γ).2, ← (hγ_val_spec γ').2, hneg]; rfl
    γ_val_H0 := fun γ hγpos => by
      obtain ⟨α, hα⟩ := hex_α γ
      have hα_Hμ : 0 ≤ P.root'In ℚ α H_μ := hHμ_s_nonneg γ hγpos α hα
      have hα_Hreg : P.root'In ℚ α trd.H_reg.1 = γ_val γ := by
        apply FaithfulSMul.algebraMap_injective ℚ ℂ
        rw [P.algebraMap_root'In_apply]
        change α.1 (trd.H_reg.1 : h) = (γ_val γ : ℂ)
        rw [← trd.tQToT_coe_h trd.H_reg, hα, (hγ_val_spec γ).2]
      have hα_H0 : 0 < P.root'In ℚ α H_0 :=
        hH0_pos_of α hα_Hμ (hα_Hreg.symm ▸ hγpos)
      refine ⟨P.root'In ℚ α H_0, hα_H0, ?_⟩
      rw [← hα H_0_t, trd.tQToT_coe_h]
      have h1 := P.algebraMap_root'In_apply ℚ α H_0
      simpa [P] using h1.symm
    k_pos_kills_m_μ := hk_pos_kills
    k_pos_in_g_pos := fun γ hγpos e he => by
      have hmem := hroot_decomp γ e he
      have hle : (⨆ (α : h.root) (_ : ∀ x : t, α.1 ⟨(x.1 : g), tsc.t_le_h x⟩ = γ.1 (tToTs x)),
          rootSpace h (α.1 : h → ℂ)) ≤
          (⨆ (α : h.root) (_ : B.IsPos α), rootSpace h (α.1 : h → ℂ)) := by
        refine iSup_le fun α => iSup_le fun hα => ?_
        have hα_Hμ : 0 ≤ P.root'In ℚ α H_μ := hHμ_s_nonneg γ hγpos α hα
        have hα_Hreg : P.root'In ℚ α trd.H_reg.1 = γ_val γ := by
          apply FaithfulSMul.algebraMap_injective ℚ ℂ
          rw [P.algebraMap_root'In_apply]
          change α.1 (trd.H_reg.1 : h) = (γ_val γ : ℂ)
          rw [← trd.tQToT_coe_h trd.H_reg, hα, (hγ_val_spec γ).2]
        have hα_pos : B.IsPos α :=
          (hB_pos_iff α).mpr (hH0_pos_of α hα_Hμ (hα_Hreg.symm ▸ hγpos))
        exact le_iSup_of_le α (le_iSup_of_le hα_pos le_rfl)
      exact hle hmem
  }⟩

end LiftWeight

section MultiplicityOne

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
variable [LieAlgebra.IsSemisimple ℂ g]

lemma ueaToEnd_mem_of_mem {L V : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (h_pbw_span : ∀ {L' : Type} [LieRing L'] [LieAlgebra ℂ L'] {d : ℕ}
      (b : Module.Basis (Fin d) ℂ L'), Submodule.span ℂ (Set.range (pbwMon b)) = ⊤)
    (K : LieSubmodule ℂ L V) (v : V) (hv : v ∈ K) (u : UniversalEnvelopingAlgebra ℂ L) :
    ueaToEnd L V u v ∈ K := by
  let d := finrank ℂ L
  let b : Module.Basis (Fin d) ℂ L := Module.finBasis ℂ L
  have hu : u ∈ Submodule.span ℂ (Set.range (pbwMon b)) := by rw [h_pbw_span b]; trivial
  induction hu using Submodule.span_induction with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem K
  | add _ _ _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | smul c _ _ ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem K.toSubmodule c ha
  | mem z hz =>
    rcases hz with ⟨α, rfl⟩
    have hfold : ∀ (l : List (Fin d)) (w : V), w ∈ K →
        ueaToEnd L V (l.foldr (fun i acc => (UniversalEnvelopingAlgebra.ι ℂ (b i)) ^ (α i) * acc) 1) w ∈ K := by
      intro l
      induction l with
      | nil => intro w hw; simpa using hw
      | cons i tl ih =>
        intro w hw
        simp only [List.foldr_cons, map_mul, Module.End.mul_apply]
        have htl := ih w hw
        have hpow : ∀ n : ℕ, ∀ y : V, y ∈ K →
            ueaToEnd L V ((UniversalEnvelopingAlgebra.ι ℂ (b i)) ^ n) y ∈ K := by
          intro n
          induction n with
          | zero => intro y hy; simpa using hy
          | succ n ihn =>
            intro y hy
            rw [pow_succ', map_mul, Module.End.mul_apply, ueaToEnd_ι, toEnd_apply_apply]
            exact K.lie_mem (ihn y hy)
        exact hpow (α i) _ htl
    exact hfold (List.finRange d) v hv

lemma top_t_weightSpace_eq {θ : g ≃ₗ⁅ℂ⁆ g} {tsc : ThetaStableCartan θ}
    {M : Type} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (fixSub θ) M] [LieModule ℂ (fixSub θ) M]
    [LieModule.IsIrreducible ℂ (fixSub θ) M]
    (wld : WeightLiftData θ tsc M)
    (rep : HighestWeightRep tsc.h wld.B wld.Λ) :
    (∀ w : rep.V, (∀ x : tsc.t, ⁅x, w⁆ = wld.μ x • w) → ∃ c : ℂ, w = c • rep.v₀) ∧
    Module.finrank ℂ (M →ₗ⁅ℂ, fixSub θ⁆ rep.V) ≤ 1 := by
  classical
  let k := fixSub θ
  let t := tsc.t
  let h := tsc.h
  let V := rep.V
  let tToH : t →ₗ[ℂ] h :=
    { toFun := fun x => ⟨(x.1 : g), tsc.t_le_h x⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have htop : ∀ w : V, (∀ x : t, ⁅x, w⁆ = wld.μ x • w) → ∃ c : ℂ, w = c • rep.v₀ := by
    intro w hw
    have hw_top : w ∈ (⨆ χ : h → ℂ, LieModule.weightSpace V χ).toSubmodule := by
      rw [rep.weightSpace_span]; trivial
    rw [LieSubmodule.iSup_toSubmodule, Submodule.mem_iSup_iff_exists_finsupp] at hw_top
    obtain ⟨c, hc_mem, hsum⟩ := hw_top
    let Λf : h → ℂ := (wld.Λ : h → ℂ)
    have hne_t : ∀ χ ∈ c.support.erase Λf, (fun x : t => χ (tToH x)) ≠ (wld.μ : t → ℂ) := by
      intro χ hχ heq
      have hχ_ne : χ ≠ Λf := Finset.ne_of_mem_erase hχ
      have hχ_bot : LieModule.weightSpace V χ ≠ ⊥ := by
        intro hbot
        have h0 := hc_mem χ
        rw [hbot, LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at h0
        exact (Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase hχ)) h0
      obtain ⟨f, hf⟩ := rep.weights_le χ hχ_bot
      choose qPos hqPos_pos hqPos_eq using fun i : wld.B.support => wld.H_0_pos i.1 i.2
      have hval_eq : χ (tToH wld.H_0_t) = wld.μ wld.H_0_t := congr_fun heq wld.H_0_t
      have hval_calc : χ (tToH wld.H_0_t) =
          wld.μ wld.H_0_t - ∑ i : wld.B.support, ((f i.1 : ℚ) * qPos i : ℂ) := by
        rw [hf]
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hΛ_H0 : wld.Λ (tToH wld.H_0_t) = wld.μ wld.H_0_t := wld.Λ_res wld.H_0_t
        rw [hΛ_H0]
        congr 1
        rw [← Finset.sum_coe_sort wld.B.support]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (f i.1 : ℂ) * i.1.1 ⟨(wld.H_0_t.1 : g), tsc.t_le_h wld.H_0_t⟩ = _
        rw [hqPos_eq i]; push_cast; rfl
      have hsum_zeroC : (∑ i : wld.B.support, ((f i.1 : ℚ) * qPos i : ℂ)) = 0 := by
        rw [hval_calc] at hval_eq; linear_combination -hval_eq
      have hsum_zeroQ : (∑ i : wld.B.support, (f i.1 : ℚ) * qPos i) = 0 := by
        apply Rat.cast_injective (α := ℂ)
        simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zero] using hsum_zeroC
      have hall_zero : ∀ i ∈ wld.B.support, f i = 0 := fun i hi => by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          mul_nonneg (Nat.cast_nonneg _) (hqPos_pos j).le).mp hsum_zeroQ ⟨i, hi⟩ (Finset.mem_univ _)
        rcases mul_eq_zero.mp hterm with hfi | hqi
        · exact Nat.cast_eq_zero.mp hfi
        · exact ((hqPos_pos ⟨i, hi⟩).ne' hqi).elim
      apply hχ_ne; rw [hf]; ext x
      simp only [Λf, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_eq_self]
      exact Finset.sum_eq_zero fun i hi => by simp [hall_zero i hi]
    have hrest_mem : (∑ χ ∈ c.support.erase Λf, c χ) ∈
        ⨆ (μ' : t → ℂ) (_ : μ' ≠ (wld.μ : t → ℂ)), LieModule.genWeightSpace V μ' := by
      refine Submodule.sum_mem _ fun χ hχ => ?_
      have hwt_t : c χ ∈ LieModule.weightSpace V (fun x : t => χ (tToH x)) := by
        rw [LieModule.mem_weightSpace]
        intro x
        exact (LieModule.mem_weightSpace χ (c χ)).mp (hc_mem χ) (tToH x)
      exact LieSubmodule.mem_iSup_of_mem (fun x : t => χ (tToH x))
        (LieSubmodule.mem_iSup_of_mem (hne_t χ hχ)
          (LieModule.weightSpace_le_genWeightSpace (R := ℂ) (L := t) V _ hwt_t))
    have hcΛ_wt_t : c Λf ∈ LieModule.weightSpace V (wld.μ : t → ℂ) := by
      rw [LieModule.mem_weightSpace]
      intro x
      have h1 := (LieModule.mem_weightSpace Λf (c Λf)).mp (hc_mem Λf) (tToH x)
      simpa [Λf, tToH, wld.Λ_res x] using h1
    have hsplit : w = c Λf + ∑ χ ∈ c.support.erase Λf, c χ := by
      rw [← hsum, Finsupp.sum]
      by_cases hmem : Λf ∈ c.support
      · exact (Finset.add_sum_erase _ _ hmem).symm
      · rw [Finsupp.notMem_support_iff.mp hmem, Finset.erase_eq_of_notMem hmem, zero_add]
    have hdiff_eq : w - c Λf = ∑ χ ∈ c.support.erase Λf, c χ := (eq_sub_of_add_eq' hsplit.symm).symm
    have hdisj := (LieModule.iSupIndep_genWeightSpace ℂ t V) (wld.μ : t → ℂ)
    have hbot : w - c Λf ∈ LieModule.genWeightSpace V (wld.μ : t → ℂ) ⊓
        ⨆ (μ' : t → ℂ) (_ : μ' ≠ (wld.μ : t → ℂ)), LieModule.genWeightSpace V μ' :=
      ⟨LieModule.weightSpace_le_genWeightSpace (R := ℂ) (L := t) V _
        (sub_mem ((LieModule.mem_weightSpace (wld.μ : t → ℂ) w).mpr hw) hcΛ_wt_t),
       hdiff_eq ▸ hrest_mem⟩
    rw [hdisj.eq_bot, LieSubmodule.mem_bot, sub_eq_zero] at hbot
    rw [hbot]
    exact rep.top_weightSpace_eq (c Λf) ((LieModule.mem_weightSpace Λf (c Λf)).mp (hc_mem Λf))
  refine ⟨htop, ?_⟩
  let spanV0 : Submodule ℂ V := Submodule.span ℂ ({rep.v₀} : Set V)
  have hev_mem : ∀ φ : M →ₗ⁅ℂ, k⁆ V, φ wld.m_μ ∈ spanV0 := fun φ => by
    obtain ⟨c, hc⟩ := htop (φ wld.m_μ) fun x => by
      change ⁅(x.1 : k), φ wld.m_μ⁆ = wld.μ x • φ wld.m_μ
      rw [← φ.map_lie, ← map_smul]
      exact congr_arg φ (wld.m_μ_weight x)
    rw [hc]; exact Submodule.smul_mem spanV0 c (Submodule.subset_span rfl)
  let ev : (M →ₗ⁅ℂ, k⁆ V) →ₗ[ℂ] spanV0 :=
    { toFun := fun φ => ⟨φ wld.m_μ, hev_mem φ⟩
      map_add' := fun φ₁ φ₂ => Subtype.ext rfl
      map_smul' := fun c φ => Subtype.ext rfl }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    have h0 : φ wld.m_μ = 0 := congr_arg Subtype.val hφ
    have hker_ne : φ.ker ≠ ⊥ := by
      intro hbot
      have hm : wld.m_μ ∈ φ.ker := h0
      rw [hbot, LieSubmodule.mem_bot] at hm
      exact wld.m_μ_ne_zero hm
    have hker_top : φ.ker = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top φ.ker).resolve_left hker_ne
    ext m
    have hm : m ∈ φ.ker := hker_top ▸ trivial
    exact hm
  have : FiniteDimensional ℂ (M →ₗ⁅ℂ, k⁆ V) := FiniteDimensional.of_injective ev hev_inj
  have hle := LinearMap.finrank_le_finrank_of_injective hev_inj
  rwa [finrank_span_singleton rep.v₀_ne_zero] at hle

noncomputable def cyclicKSub {θ : g ≃ₗ⁅ℂ⁆ g} {tsc : ThetaStableCartan θ}
    {M : Type} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (fixSub θ) M] [LieModule ℂ (fixSub θ) M]
    (wld : WeightLiftData θ tsc M)
    (rep : HighestWeightRep tsc.h wld.B wld.Λ) : LieSubmodule ℂ (fixSub θ) rep.V where
  carrier := Set.range (fun u : UniversalEnvelopingAlgebra ℂ (fixSub θ) => ueaToEnd (fixSub θ) rep.V u rep.v₀)
  add_mem' := by rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩; exact ⟨u₁ + u₂, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by rintro c _ ⟨u, rfl⟩; exact ⟨c • u, by simp⟩
  lie_mem := by
    rintro x _ ⟨u, rfl⟩
    refine ⟨UniversalEnvelopingAlgebra.ι ℂ x * u, ?_⟩
    change ueaToEnd (fixSub θ) rep.V (UniversalEnvelopingAlgebra.ι ℂ x * u) rep.v₀ = _
    rw [map_mul, Module.End.mul_apply, ueaToEnd_ι, toEnd_apply_apply]

lemma cyclic_k_submodule_irred {θ : g ≃ₗ⁅ℂ⁆ g} {tsc : ThetaStableCartan θ}
    (h_weyl : ∀ {L V : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
      [LieAlgebra.IsSemisimple ℂ L] [AddCommGroup V] [Module ℂ V]
      [LieRingModule L V] [LieModule ℂ L V] [FiniteDimensional ℂ V]
      (N : LieSubmodule ℂ L V), ∃ N' : LieSubmodule ℂ L V, IsCompl N N')
    (h_pbw_span : ∀ {L' : Type} [LieRing L'] [LieAlgebra ℂ L'] {d : ℕ}
      (b : Module.Basis (Fin d) ℂ L'), Submodule.span ℂ (Set.range (pbwMon b)) = ⊤)
    {M : Type} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (fixSub θ) M] [LieModule ℂ (fixSub θ) M]
    [LieModule.IsIrreducible ℂ (fixSub θ) M]
    (wld : WeightLiftData θ tsc M)
    (rep : HighestWeightRep tsc.h wld.B wld.Λ) :
    LieModule.IsIrreducible ℂ (fixSub θ) (cyclicKSub wld rep) := by
  classical
  let k := fixSub θ
  let s := derivedSeries ℂ k 1
  have : LieAlgebra.IsSemisimple ℂ s := tsc.s_semisimple
  let t := tsc.t
  let h := tsc.h
  let V := rep.V
  let N : LieSubmodule ℂ k V := cyclicKSub wld rep
  have hv₀N : rep.v₀ ∈ N := ⟨1, by simp⟩
  let v₀N : N := ⟨rep.v₀, hv₀N⟩
  have hv₀N_ne : v₀N ≠ 0 := fun h0 => rep.v₀_ne_zero (congr_arg Subtype.val h0)
  have : Nontrivial N := ⟨⟨v₀N, 0, hv₀N_ne⟩⟩
  have htop_wt := (top_t_weightSpace_eq wld rep).1
  -- Center of k acts by scalar wld.μ on N
  have hcenter_le_t : ∀ z : k, z ∈ center ℂ k → z ∈ t := fun z hz => by
    change z ∈ t.toSubmodule; rw [tsc.t_eq_sup]; exact Submodule.mem_sup_left hz
  have hcenter_act : ∀ (z : k) (hz : z ∈ center ℂ k) (w : N),
      ⁅z, w⁆ = wld.μ ⟨z, hcenter_le_t z hz⟩ • w := by
    intro z hz w
    let zt : t := ⟨z, hcenter_le_t z hz⟩
    let Ez : LieSubmodule ℂ k V :=
      { carrier := {y : V | ⁅z, y⁆ = wld.μ zt • y}
        add_mem' := fun {a b} ha hb => by
          change ⁅z, a + b⁆ = wld.μ zt • (a + b)
          rw [lie_add, ha, hb, smul_add]
        zero_mem' := by change ⁅z, (0 : V)⁆ = wld.μ zt • (0 : V); simp
        smul_mem' := fun c y hy => by
          change ⁅z, c • y⁆ = wld.μ zt • (c • y)
          rw [lie_smul, hy, smul_comm]
        lie_mem := fun {x y} hy => by
          change ⁅z, ⁅x, y⁆⁆ = wld.μ zt • ⁅x, y⁆
          have hzx : ⁅z, x⁆ = 0 := by
            rw [← lie_skew, neg_eq_zero]
            exact hz x
          rw [leibniz_lie, hzx, zero_lie, zero_add, hy, lie_smul] }
    have hv₀Ez : rep.v₀ ∈ Ez := by
      change ⁅z, rep.v₀⁆ = wld.μ zt • rep.v₀
      have h1 := rep.v₀_weight ⟨(zt.1 : g), tsc.t_le_h zt⟩
      rwa [wld.Λ_res zt] at h1
    rcases w.2 with ⟨u, hu⟩
    apply Subtype.ext
    have hmem : ueaToEnd k V u rep.v₀ ∈ Ez := ueaToEnd_mem_of_mem h_pbw_span Ez rep.v₀ hv₀Ez u
    change ⁅z, ueaToEnd k V u rep.v₀⁆ = wld.μ zt • ueaToEnd k V u rep.v₀ at hmem
    have hcoe : (w : V) = ueaToEnd k V u rep.v₀ := hu.symm
    change ⁅z, (w : V)⁆ = wld.μ zt • (w : V)
    rw [hcoe]; exact hmem
  -- V decomposes into t-weight spaces
  have hV_t_span : (⨆ χ : t → ℂ, LieModule.weightSpace V χ) = ⊤ := by
    apply LieSubmodule.toSubmodule_injective
    rw [LieSubmodule.top_toSubmodule, eq_top_iff,
      ← LieSubmodule.top_toSubmodule (R := ℂ) (L := h), ← rep.weightSpace_span,
      LieSubmodule.iSup_toSubmodule, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ => ?_
    refine le_trans ?_ (le_iSup (fun χ' : t → ℂ => (LieModule.weightSpace V χ').toSubmodule)
      (fun x : t => χ ⟨(x.1 : g), tsc.t_le_h x⟩))
    intro w hw
    change w ∈ LieModule.weightSpace V χ at hw
    change w ∈ LieModule.weightSpace V _
    rw [LieModule.mem_weightSpace] at hw ⊢
    intro x
    exact hw ⟨(x.1 : g), tsc.t_le_h x⟩
  have : LieAlgebra.IsSemisimple ℂ s := tsc.s_semisimple
  refine LieModule.IsIrreducible.mk fun Q hQne => ?_
  -- Restrict Q to s, find s-complement by Weyl, promote to k-complement
  let Q_s : LieSubmodule ℂ s N :=
    { toSubmodule := Q.toSubmodule
      lie_mem := fun {x w} hw => Q.lie_mem (x := (x : k)) hw }
  obtain ⟨Q'_s, hcompl_s⟩ := h_weyl Q_s
  let Q' : LieSubmodule ℂ k N :=
    { toSubmodule := Q'_s.toSubmodule
      lie_mem := fun {x w} hw => by
        have hx : x ∈ (center ℂ k).toSubmodule ⊔ s.toSubmodule := by
          have htop_k := congr_arg LieSubmodule.toSubmodule tsc.k_compl.sup_eq_top
          rw [LieSubmodule.sup_toSubmodule] at htop_k
          change (center ℂ k).toSubmodule ⊔ s.toSubmodule = ⊤ at htop_k
          rw [htop_k]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨z, hz, y, hy, rfl⟩
        rw [add_lie, hcenter_act z hz w]
        exact add_mem (Submodule.smul_mem Q'_s.toSubmodule _ hw) (Q'_s.lie_mem (x := ⟨y, hy⟩) hw) }
  have hQ_sup : Q ⊔ Q' = ⊤ := by
    apply LieSubmodule.toSubmodule_injective
    rw [LieSubmodule.sup_toSubmodule, LieSubmodule.top_toSubmodule]
    exact (LieSubmodule.sup_toSubmodule Q_s Q'_s).symm.trans (congr_arg LieSubmodule.toSubmodule hcompl_s.sup_eq_top)
  have hQ_inf : Q ⊓ Q' = ⊥ := by
    apply LieSubmodule.toSubmodule_injective
    rw [LieSubmodule.inf_toSubmodule, LieSubmodule.bot_toSubmodule]
    exact (LieSubmodule.inf_toSubmodule Q_s Q'_s).symm.trans (congr_arg LieSubmodule.toSubmodule hcompl_s.inf_eq_bot)
  -- Write v₀N = q + q' and project onto V_μ^t
  have hv₀_sup : v₀N ∈ (Q ⊔ Q').toSubmodule := by rw [hQ_sup]; trivial
  rcases Submodule.mem_sup.mp hv₀_sup with ⟨q, hq, q', hq', hqq'⟩
  let Q_V : LieSubmodule ℂ t V :=
    { toSubmodule := Q.toSubmodule.map N.incl.toLinearMap
      lie_mem := fun {x v} hv => by
        rcases hv with ⟨w, hw, rfl⟩
        exact ⟨⁅(x.1 : k), w⁆, Q.lie_mem hw, rfl⟩ }
  let Q'_V : LieSubmodule ℂ t V :=
    { toSubmodule := Q'.toSubmodule.map N.incl.toLinearMap
      lie_mem := fun {x v} hv => by
        rcases hv with ⟨w, hw, rfl⟩
        exact ⟨⁅(x.1 : k), w⁆, Q'.lie_mem hw, rfl⟩ }
  have hdecomp_q : q.1 ∈ (⨆ χ : t → ℂ, LieModule.weightSpace V χ).toSubmodule := by
    rw [hV_t_span]; trivial
  have hdecomp_q' : q'.1 ∈ (⨆ χ : t → ℂ, LieModule.weightSpace V χ).toSubmodule := by
    rw [hV_t_span]; trivial
  rw [LieSubmodule.iSup_toSubmodule, Submodule.mem_iSup_iff_exists_finsupp] at hdecomp_q hdecomp_q'
  obtain ⟨a, ha_mem, ha_sum⟩ := hdecomp_q
  obtain ⟨b, hb_mem, hb_sum⟩ := hdecomp_q'
  let μf : t → ℂ := (wld.μ : t → ℂ)
  have haμ_in : a μf ∈ Q_V := by
    have hq_in : q.1 ∈ Q_V := ⟨q, hq, rfl⟩
    have hsplit : a μf + ∑ χ ∈ a.support.erase μf, a χ ∈ Q_V := by
      convert hq_in using 1
      rw [← ha_sum, Finsupp.sum]
      by_cases hm : μf ∈ a.support
      · exact Finset.add_sum_erase _ _ hm
      · rw [Finsupp.notMem_support_iff.mp hm, Finset.erase_eq_of_notMem hm, zero_add]
    exact mem_weightSpace_component_single Q_V (a.support.erase μf) μf (a μf) a
      (Finset.notMem_erase _ _) (ha_mem μf) (fun χ _ => ha_mem χ) hsplit
  have hbμ_in : b μf ∈ Q'_V := by
    have hq'_in : q'.1 ∈ Q'_V := ⟨q', hq', rfl⟩
    have hsplit : b μf + ∑ χ ∈ b.support.erase μf, b χ ∈ Q'_V := by
      convert hq'_in using 1
      rw [← hb_sum, Finsupp.sum]
      by_cases hm : μf ∈ b.support
      · exact Finset.add_sum_erase _ _ hm
      · rw [Finsupp.notMem_support_iff.mp hm, Finset.erase_eq_of_notMem hm, zero_add]
    exact mem_weightSpace_component_single Q'_V (b.support.erase μf) μf (b μf) b
      (Finset.notMem_erase _ _) (hb_mem μf) (fun χ _ => hb_mem χ) hsplit
  have hv₀_eq_sum : rep.v₀ = a μf + b μf := by
    let S := (a.support ∪ b.support).erase μf
    have h1 : q.1 = a μf + ∑ χ ∈ S, a χ := by
      rw [← ha_sum, Finsupp.sum]
      have hsub : a.support ⊆ insert μf S := fun χ hχ => by
        by_cases hμ : χ = μf
        · exact hμ ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hμ, Finset.mem_union_left _ hχ⟩)
      rw [Finset.sum_subset hsub (fun χ _ hnot => Finsupp.notMem_support_iff.mp hnot),
        Finset.sum_insert (Finset.notMem_erase _ _)]
    have h2 : q'.1 = b μf + ∑ χ ∈ S, b χ := by
      rw [← hb_sum, Finsupp.sum]
      have hsub : b.support ⊆ insert μf S := fun χ hχ => by
        by_cases hμ : χ = μf
        · exact hμ ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hμ, Finset.mem_union_right _ hχ⟩)
      rw [Finset.sum_subset hsub (fun χ _ hnot => Finsupp.notMem_support_iff.mp hnot),
        Finset.sum_insert (Finset.notMem_erase _ _)]
    have h3 : rep.v₀ = q.1 + q'.1 := (congr_arg Subtype.val hqq').symm
    have hmem_bot : (a μf + b μf - rep.v₀) + ∑ χ ∈ S, (a χ + b χ) ∈ (⊥ : LieSubmodule ℂ t V) := by
      have h0 : (a μf + b μf - rep.v₀) + ∑ χ ∈ S, (a χ + b χ) = 0 := by
        rw [Finset.sum_add_distrib, h3, h1, h2]; abel
      rw [h0]; exact zero_mem _
    have hv₀_wt : rep.v₀ ∈ LieModule.weightSpace V μf := by
      rw [LieModule.mem_weightSpace]; intro x
      have := rep.v₀_weight ⟨(x.1 : g), tsc.t_le_h x⟩
      rwa [wld.Λ_res x] at this
    have hcomp := mem_weightSpace_component_single (⊥ : LieSubmodule ℂ t V) S μf
      (a μf + b μf - rep.v₀) (fun χ => a χ + b χ) (Finset.notMem_erase _ _)
      (sub_mem (add_mem (ha_mem μf) (hb_mem μf)) hv₀_wt)
      (fun χ _ => add_mem (ha_mem χ) (hb_mem χ)) hmem_bot
    rw [LieSubmodule.mem_bot, sub_eq_zero] at hcomp
    exact hcomp.symm
  obtain ⟨c₁, hc₁⟩ := htop_wt (a μf) ((LieModule.mem_weightSpace μf (a μf)).mp (ha_mem μf))
  obtain ⟨c₂, hc₂⟩ := htop_wt (b μf) ((LieModule.mem_weightSpace μf (b μf)).mp (hb_mem μf))
  have hc_sum : c₁ + c₂ = 1 := by
    have h1 : (1 : ℂ) • rep.v₀ = (c₁ + c₂) • rep.v₀ := by
      rw [one_smul, add_smul, ← hc₁, ← hc₂, hv₀_eq_sum]
    exact (smul_left_injective ℂ rep.v₀_ne_zero h1).symm
  have hcoe_N : ∀ u : UniversalEnvelopingAlgebra ℂ k,
      (ueaToEnd k N u v₀N : V) = ueaToEnd k V u rep.v₀ := by
    intro z
    let d := finrank ℂ k
    let b_k : Module.Basis (Fin d) ℂ k := Module.finBasis ℂ k
    have hz : z ∈ Submodule.span ℂ (Set.range (pbwMon b_k)) := by rw [h_pbw_span b_k]; trivial
    induction hz using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul c _ _ ha => simp [ha]
    | mem z' hz' =>
      rcases hz' with ⟨α, rfl⟩
      have hfold : ∀ (l : List (Fin d)) (yN : N),
          (ueaToEnd k N (l.foldr (fun i acc => (UniversalEnvelopingAlgebra.ι ℂ (b_k i)) ^ (α i) * acc) 1) yN : V) =
          ueaToEnd k V (l.foldr (fun i acc => (UniversalEnvelopingAlgebra.ι ℂ (b_k i)) ^ (α i) * acc) 1) yN.1 := by
        intro l
        induction l with
        | nil => intro yN; simp
        | cons i tl ih =>
          intro yN
          simp only [List.foldr_cons, map_mul, Module.End.mul_apply]
          rw [← ih yN]
          have hpow : ∀ n : ℕ, ∀ wN : N,
              (ueaToEnd k N ((UniversalEnvelopingAlgebra.ι ℂ (b_k i)) ^ n) wN : V) =
              ueaToEnd k V ((UniversalEnvelopingAlgebra.ι ℂ (b_k i)) ^ n) wN.1 := by
            intro n
            induction n with
            | zero => intro wN; simp
            | succ n ihn =>
              intro wN
              rw [pow_succ', map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
                ueaToEnd_ι, ueaToEnd_ι, toEnd_apply_apply, toEnd_apply_apply]
              change ⁅b_k i, (ueaToEnd k N ((UniversalEnvelopingAlgebra.ι ℂ (b_k i)) ^ n) wN : V)⁆ = _
              rw [ihn wN]
          exact hpow (α i) _
      exact hfold (List.finRange d) v₀N
  by_cases hc₁0 : c₁ ≠ 0
  · have hv₀_Q : v₀N ∈ Q := by
      rcases haμ_in with ⟨w, hwQ, hwv⟩
      have hwv' : (w : V) = a μf := hwv
      have heq : v₀N = c₁⁻¹ • w := Subtype.ext (by
        change rep.v₀ = c₁⁻¹ • (w : V)
        rw [hwv', hc₁, smul_smul, inv_mul_cancel₀ hc₁0, one_smul])
      rw [heq]; exact Submodule.smul_mem Q.toSubmodule _ hwQ
    rw [eq_top_iff]
    rintro ⟨y, ⟨u, rfl⟩⟩ _
    have hmem := ueaToEnd_mem_of_mem h_pbw_span Q v₀N hv₀_Q u
    have heq : (⟨ueaToEnd k V u rep.v₀, ⟨u, rfl⟩⟩ : N) = ueaToEnd k N u v₀N :=
      Subtype.ext (hcoe_N u).symm
    rwa [heq]
  · push Not at hc₁0
    have hc₂0 : c₂ ≠ 0 := by rw [hc₁0, zero_add] at hc_sum; rw [hc_sum]; exact one_ne_zero
    have hv₀_Q' : v₀N ∈ Q' := by
      rcases hbμ_in with ⟨w, hwQ', hwv⟩
      have hwv' : (w : V) = b μf := hwv
      have heq : v₀N = c₂⁻¹ • w := Subtype.ext (by
        change rep.v₀ = c₂⁻¹ • (w : V)
        rw [hwv', hc₂, smul_smul, inv_mul_cancel₀ hc₂0, one_smul])
      rw [heq]; exact Submodule.smul_mem Q'.toSubmodule _ hwQ'
    have hQ'_top : Q' = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨y, ⟨u, rfl⟩⟩ _
      have hmem := ueaToEnd_mem_of_mem h_pbw_span Q' v₀N hv₀_Q' u
      have heq : (⟨ueaToEnd k V u rep.v₀, ⟨u, rfl⟩⟩ : N) = ueaToEnd k N u v₀N :=
        Subtype.ext (hcoe_N u).symm
      rwa [heq]
    exfalso
    apply hQne
    rw [← inf_top_eq (a := Q), ← hQ'_top, hQ_inf]

structure KOrderedBasis {θ : g ≃ₗ⁅ℂ⁆ g} {tsc : ThetaStableCartan θ}
    {M : Type} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (fixSub θ) M] [LieModule ℂ (fixSub θ) M]
    (wld : WeightLiftData θ tsc M) where
  p : ℕ
  r : ℕ
  ePos : Fin p ≃ {γ : tsc.ts.root // 0 < wld.γ_val γ}
  b_t : Module.Basis (Fin r) ℂ tsc.t
  efS : Fin p → (derivedSeries ℂ (fixSub θ) 1) × (derivedSeries ℂ (fixSub θ) 1)
  hefS_emem : ∀ a : Fin p, (efS a).1 ∈ rootSpace tsc.ts ((ePos a).1.1 : tsc.ts → ℂ)
  hfVecK_wt : ∀ a : Fin p, ∀ x : tsc.t,
    ⁅(x.1 : fixSub θ), ((efS a).2 : fixSub θ)⁆ =
      (-(ePos a).1.1 (wld.tToTs x)) • ((efS a).2 : fixSub θ)
  qPosK : Fin p → ℚ
  hqPosK_pos : ∀ a : Fin p, 0 < qPosK a
  hqPosK_eq : ∀ a : Fin p, (ePos a).1.1 (wld.tToTs wld.H_0_t) = (qPosK a : ℂ)
  bK : Module.Basis (Fin (p + r + p)) ℂ (fixSub θ)
  hbK_f : ∀ a : Fin p, bK (Fin.castAdd p (Fin.castAdd r a)) = ((efS a).2 : fixSub θ)
  hbK_h : ∀ j : Fin r, bK (Fin.castAdd p (Fin.natAdd p j)) = (b_t j : fixSub θ)
  hbK_e : ∀ a : Fin p, bK (Fin.natAdd (p + r) a) = ((efS a).1 : fixSub θ)

lemma kOrderedBasis_li {k : Type} [LieRing k] [LieAlgebra ℂ k]
    (t : LieSubalgebra ℂ k) [IsLieAbelian t]
    {p r : ℕ} (b_t : Module.Basis (Fin r) ℂ t)
    (eVecK fVecK : Fin p → k) (vK : Fin (p + r + p) → k)
    (he0 : ∀ a, eVecK a ≠ 0) (hf0 : ∀ a, fVecK a ≠ 0)
    (hvK_f : ∀ a : Fin p, vK (Fin.castAdd p (Fin.castAdd r a)) = fVecK a)
    (hvK_h : ∀ j : Fin r, vK (Fin.castAdd p (Fin.natAdd p j)) = (b_t j : k))
    (hvK_e : ∀ a : Fin p, vK (Fin.natAdd (p + r) a) = eVecK a)
    (γExt : Fin p → (t → ℂ))
    (heVecK_wt : ∀ a : Fin p, ∀ x : t, ⁅(x.1 : k), eVecK a⁆ = γExt a x • eVecK a)
    (hfVecK_wt : ∀ a : Fin p, ∀ x : t, ⁅(x.1 : k), fVecK a⁆ = (-γExt a x) • fVecK a)
    (hγExt_inj : Function.Injective γExt)
    (hγExt_ne_zero : ∀ a : Fin p, γExt a ≠ 0)
    (hγExt_ne_neg : ∀ a₁ a₂ : Fin p, γExt a₁ ≠ -γExt a₂) :
    LinearIndependent ℂ vK := by
  classical
  let d := p + r + p
  let fIdx : Fin p → Fin d := fun a => Fin.castAdd p (Fin.castAdd r a)
  let hIdx : Fin r → Fin d := fun j => Fin.castAdd p (Fin.natAdd p j)
  let eIdx : Fin p → Fin d := fun a => Fin.natAdd (p + r) a
  let hVecK : Fin r → k := fun j => (b_t j : k)
  have hhVecK_wt : ∀ j : Fin r, ∀ x : t, ⁅(x.1 : k), hVecK j⁆ = 0 := fun j x =>
    congr_arg Subtype.val (trivial_lie_zero _ _ x (b_t j))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsplit_sum : (∑ a : Fin p, c (fIdx a) • fVecK a) +
      (∑ j : Fin r, c (hIdx j) • hVecK j) +
      (∑ a : Fin p, c (eIdx a) • eVecK a) = 0 := by
    have h1 : (∑ idx : Fin d, c idx • vK idx) =
        (∑ a : Fin p, c (fIdx a) • fVecK a) +
        (∑ j : Fin r, c (hIdx j) • hVecK j) +
        (∑ a : Fin p, c (eIdx a) • eVecK a) := by
      have hfin : ∀ m n (F : Fin (m + n) → k),
          ∑ i : Fin (m + n), F i =
            (∑ i : Fin m, F (Fin.castAdd n i)) + ∑ j : Fin n, F (Fin.natAdd m j) :=
        fun m n F => Fin.sum_univ_add F
      rw [hfin (p + r) p, hfin p r]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun a _ => by rw [hvK_f]
        · exact Finset.sum_congr rfl fun j _ => by rw [hvK_h]
      · exact Finset.sum_congr rfl fun a _ => by rw [hvK_e]
    rwa [← h1]
  have hind := LieModule.iSupIndep_genWeightSpace ℂ t k
  have hle : ∀ χ : t → ℂ, LieModule.weightSpace k χ ≤ LieModule.genWeightSpace k χ :=
    LieModule.weightSpace_le_genWeightSpace (R := ℂ) (L := t) k
  have hf_zero : ∀ a : Fin p, c (fIdx a) = 0 := fun a => by
    have ha_wt : c (fIdx a) • fVecK a ∈ LieModule.genWeightSpace k (-γExt a) :=
      hle _ (Submodule.smul_mem _ _ ((LieModule.mem_weightSpace _ _).mpr (hfVecK_wt a)))
    have hrest : -(c (fIdx a) • fVecK a) ∈
        ⨆ (χ : t → ℂ) (_ : χ ≠ -γExt a), LieModule.genWeightSpace k χ := by
      have heq : -(c (fIdx a) • fVecK a) =
          (∑ a' ∈ Finset.univ.erase a, c (fIdx a') • fVecK a') +
          (∑ j : Fin r, c (hIdx j) • hVecK j) +
          (∑ b : Fin p, c (eIdx b) • eVecK b) := by
        have hzero : (c (fIdx a) • fVecK a) +
            ((∑ a' ∈ Finset.univ.erase a, c (fIdx a') • fVecK a') +
             (∑ j : Fin r, c (hIdx j) • hVecK j) +
             (∑ b : Fin p, c (eIdx b) • eVecK b)) = 0 := by
          rw [← Finset.add_sum_erase Finset.univ (fun a' => c (fIdx a') • fVecK a') (Finset.mem_univ a)] at hsplit_sum
          rw [← hsplit_sum]; abel
        exact (eq_neg_of_add_eq_zero_right hzero).symm
      rw [heq]
      refine add_mem (add_mem ?_ ?_) ?_
      · refine Submodule.sum_mem _ fun a' ha' => ?_
        have hne : -γExt a' ≠ -γExt a := fun h =>
          (Finset.ne_of_mem_erase ha') (hγExt_inj (neg_injective h))
        exact LieSubmodule.mem_iSup_of_mem (-γExt a') (LieSubmodule.mem_iSup_of_mem hne
          (hle _ (Submodule.smul_mem _ _ ((LieModule.mem_weightSpace _ _).mpr (hfVecK_wt a')))))
      · refine Submodule.sum_mem _ fun j _ => ?_
        have hne : (0 : t → ℂ) ≠ -γExt a := fun h => hγExt_ne_zero a (neg_eq_zero.mp h.symm)
        exact LieSubmodule.mem_iSup_of_mem (0 : t → ℂ) (LieSubmodule.mem_iSup_of_mem hne
          (hle _ (Submodule.smul_mem _ _ ((LieModule.mem_weightSpace _ _).mpr fun x => by
            change ⁅(x.1 : k), hVecK j⁆ = _
            rw [hhVecK_wt j x, Pi.zero_apply, zero_smul]))))
      · refine Submodule.sum_mem _ fun b _ => ?_
        exact LieSubmodule.mem_iSup_of_mem (γExt b) (LieSubmodule.mem_iSup_of_mem (hγExt_ne_neg b a)
          (hle _ (Submodule.smul_mem _ _ ((LieModule.mem_weightSpace _ _).mpr (heVecK_wt b)))))
    have hrest' : c (fIdx a) • fVecK a ∈
        ⨆ (χ : t → ℂ) (_ : χ ≠ -γExt a), LieModule.genWeightSpace k χ := by
      have h := neg_mem hrest; rwa [neg_neg] at h
    have hbot : c (fIdx a) • fVecK a ∈ LieModule.genWeightSpace k (-γExt a) ⊓
        ⨆ (χ : t → ℂ) (_ : χ ≠ -γExt a), LieModule.genWeightSpace k χ := ⟨ha_wt, hrest'⟩
    rw [(hind (-γExt a)).eq_bot, LieSubmodule.mem_bot, smul_eq_zero] at hbot
    exact hbot.resolve_right (hf0 a)
  have he_zero : ∀ a : Fin p, c (eIdx a) = 0 := fun a => by
    have ha_wt : c (eIdx a) • eVecK a ∈ LieModule.genWeightSpace k (γExt a) :=
      hle _ (Submodule.smul_mem _ _ ((LieModule.mem_weightSpace _ _).mpr (heVecK_wt a)))
    have hrest : -(c (eIdx a) • eVecK a) ∈
        ⨆ (χ : t → ℂ) (_ : χ ≠ γExt a), LieModule.genWeightSpace k χ := by
      have heq : -(c (eIdx a) • eVecK a) =
          (∑ b : Fin p, c (fIdx b) • fVecK b) +
          (∑ j : Fin r, c (hIdx j) • hVecK j) +
          (∑ a' ∈ Finset.univ.erase a, c (eIdx a') • eVecK a') := by
        have hzero : (c (eIdx a) • eVecK a) +
            ((∑ b : Fin p, c (fIdx b) • fVecK b) +
             (∑ j : Fin r, c (hIdx j) • hVecK j) +
             (∑ a' ∈ Finset.univ.erase a, c (eIdx a') • eVecK a')) = 0 := by
          rw [← Finset.add_sum_erase Finset.univ (fun b => c (eIdx b) • eVecK b) (Finset.mem_univ a)] at hsplit_sum
          rw [← hsplit_sum]; abel
        exact (eq_neg_of_add_eq_zero_right hzero).symm
      rw [heq]
      refine add_mem (add_mem ?_ ?_) ?_
      · refine Submodule.sum_mem _ fun b _ => ?_
        exact LieSubmodule.mem_iSup_of_mem (-γExt b) (LieSubmodule.mem_iSup_of_mem (Ne.symm (hγExt_ne_neg a b))
          (hle _ (Submodule.smul_mem _ _ ((LieModule.mem_weightSpace _ _).mpr (hfVecK_wt b)))))
      · refine Submodule.sum_mem _ fun j _ => ?_
        exact LieSubmodule.mem_iSup_of_mem (0 : t → ℂ) (LieSubmodule.mem_iSup_of_mem (Ne.symm (hγExt_ne_zero a))
          (hle _ (Submodule.smul_mem _ _ ((LieModule.mem_weightSpace _ _).mpr fun x => by
            change ⁅(x.1 : k), hVecK j⁆ = _
            rw [hhVecK_wt j x, Pi.zero_apply, zero_smul]))))
      · refine Submodule.sum_mem _ fun a' ha' => ?_
        have hne : γExt a' ≠ γExt a := fun h => (Finset.ne_of_mem_erase ha') (hγExt_inj h)
        exact LieSubmodule.mem_iSup_of_mem (γExt a') (LieSubmodule.mem_iSup_of_mem hne
          (hle _ (Submodule.smul_mem _ _ ((LieModule.mem_weightSpace _ _).mpr (heVecK_wt a')))))
    have hrest' : c (eIdx a) • eVecK a ∈
        ⨆ (χ : t → ℂ) (_ : χ ≠ γExt a), LieModule.genWeightSpace k χ := by
      have h := neg_mem hrest; rwa [neg_neg] at h
    have hbot : c (eIdx a) • eVecK a ∈ LieModule.genWeightSpace k (γExt a) ⊓
        ⨆ (χ : t → ℂ) (_ : χ ≠ γExt a), LieModule.genWeightSpace k χ := ⟨ha_wt, hrest'⟩
    rw [(hind (γExt a)).eq_bot, LieSubmodule.mem_bot, smul_eq_zero] at hbot
    exact hbot.resolve_right (he0 a)
  have hh_zero : ∀ j : Fin r, c (hIdx j) = 0 := by
    have hsum_h : (∑ j : Fin r, c (hIdx j) • b_t j) = 0 := by
      apply Subtype.ext
      have h1 : (∑ a : Fin p, c (fIdx a) • fVecK a) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [hf_zero a, zero_smul]
      have h2 : (∑ a : Fin p, c (eIdx a) • eVecK a) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [he_zero a, zero_smul]
      rw [h1, h2, zero_add, add_zero] at hsplit_sum
      rw [AddSubmonoidClass.coe_finsetSum]
      exact hsplit_sum
    exact Fintype.linearIndependent_iff.mp b_t.linearIndependent (fun j => c (hIdx j)) hsum_h
  intro idx
  by_cases h1 : idx.val < p
  · have : idx = fIdx ⟨idx.val, h1⟩ := Fin.ext rfl
    rw [this]; exact hf_zero _
  · by_cases h2 : idx.val < p + r
    · have : idx = hIdx ⟨idx.val - p, by omega⟩ := Fin.ext (by simp [hIdx]; omega)
      rw [this]; exact hh_zero _
    · have : idx = eIdx ⟨idx.val - (p + r), by omega⟩ := Fin.ext (by simp [eIdx]; omega)
      rw [this]; exact he_zero _

lemma exists_kOrderedBasis {θ : g ≃ₗ⁅ℂ⁆ g} {tsc : ThetaStableCartan θ}
    {M : Type} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (fixSub θ) M] [LieModule ℂ (fixSub θ) M]
    (wld : WeightLiftData θ tsc M) :
    Nonempty (KOrderedBasis wld) := by
  classical
  let k := fixSub θ
  let s := derivedSeries ℂ k 1
  have : LieAlgebra.IsSemisimple ℂ s := tsc.s_semisimple
  let t := tsc.t
  let kPosType := {γ : tsc.ts.root // 0 < wld.γ_val γ}
  let p := Fintype.card kPosType
  let r := finrank ℂ t
  let ePos : Fin p ≃ kPosType := (Fintype.equivFin kPosType).symm
  let b_t : Module.Basis (Fin r) ℂ t := Module.finBasis ℂ t
  have hsl2_kPos : ∀ a : Fin p, ∃ ef : s × s,
      ef.1 ≠ 0 ∧ ef.2 ≠ 0 ∧
      ef.1 ∈ rootSpace tsc.ts ((ePos a).1.1 : tsc.ts → ℂ) ∧
      ef.2 ∈ rootSpace tsc.ts (-((ePos a).1.1 : tsc.ts → ℂ)) := by
    intro a
    have hγ := LieSubalgebra.isNonZero_coe_root (ePos a).1
    obtain ⟨hh, ee, ff, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hγ
    refine ⟨(ee, ff), fun h0 => ht.h_ne_zero (by rw [← ht.lie_e_f, show ee = 0 from h0, zero_lie]),
      fun h0 => ht.h_ne_zero (by rw [← ht.lie_e_f, show ff = 0 from h0, lie_zero]), he, hf⟩
  choose efS hefS_e0 hefS_f0 hefS_emem hefS_fmem using hsl2_kPos
  let eVecK : Fin p → k := fun a => ((efS a).1 : k)
  let fVecK : Fin p → k := fun a => ((efS a).2 : k)
  let hVecK : Fin r → k := fun j => (b_t j : k)
  let d := p + r + p
  let fIdx : Fin p → Fin d := fun a => Fin.castAdd p (Fin.castAdd r a)
  let hIdx : Fin r → Fin d := fun j => Fin.castAdd p (Fin.natAdd p j)
  let eIdx : Fin p → Fin d := fun a => Fin.natAdd (p + r) a
  let vK : Fin d → k := fun idx =>
    if h1 : idx.val < p then fVecK ⟨idx.val, h1⟩
    else if h2 : idx.val < p + r then hVecK ⟨idx.val - p, by omega⟩
    else eVecK ⟨idx.val - (p + r), by omega⟩
  have hvK_f : ∀ a : Fin p, vK (fIdx a) = fVecK a := fun a => by
    simp only [vK, fIdx, Fin.val_castAdd, a.isLt, ↓reduceDIte, Fin.eta]
  have hvK_h : ∀ j : Fin r, vK (hIdx j) = hVecK j := fun j => by
    simp only [vK, hIdx, Fin.val_castAdd, Fin.val_natAdd]
    have h1 : ¬ (p + j.val < p) := by omega
    have h2 : p + j.val < p + r := by omega
    simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  have hvK_e : ∀ a : Fin p, vK (eIdx a) = eVecK a := fun a => by
    simp only [vK, eIdx, Fin.val_natAdd]
    have h1 : ¬ (p + r + a.val < p) := by omega
    have h2 : ¬ (p + r + a.val < p + r) := by omega
    simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  let γExt : Fin p → (t → ℂ) := fun a x => (ePos a).1.1 (wld.tToTs x)
  have heVecK_wt : ∀ a : Fin p, ∀ x : t, ⁅(x.1 : k), eVecK a⁆ = γExt a x • eVecK a := fun a x => by
    rw [wld.tToTs_bracket x (efS a).1]
    have hbr : ⁅(wld.tToTs x : s), (efS a).1⁆ = γExt a x • (efS a).1 :=
      IsKilling.lie_eq_smul_of_mem_rootSpace (hefS_emem a) (wld.tToTs x)
    exact congr_arg Subtype.val hbr
  have hfVecK_wt : ∀ a : Fin p, ∀ x : t, ⁅(x.1 : k), fVecK a⁆ = (-γExt a x) • fVecK a := fun a x => by
    rw [wld.tToTs_bracket x (efS a).2]
    have hbr : ⁅(wld.tToTs x : s), (efS a).2⁆ = (-γExt a x) • (efS a).2 :=
      IsKilling.lie_eq_smul_of_mem_rootSpace (hefS_fmem a) (wld.tToTs x)
    exact congr_arg Subtype.val hbr
  -- Distinctness of t-weights on k
  choose qPosK hqPosK_pos hqPosK_eq using fun a : Fin p => wld.γ_val_H0 (ePos a).1 (ePos a).2
  have hγExt_inj : Function.Injective γExt := fun a₁ a₂ h12 => by
    apply ePos.injective; apply Subtype.ext; apply Subtype.ext; ext y
    obtain ⟨x, _, hxy⟩ := wld.ts_lift y
    have := congr_fun h12 x
    simpa [γExt, hxy] using this
  have hγExt_ne_zero : ∀ a : Fin p, γExt a ≠ 0 := fun a h0 => by
    have := congr_fun h0 wld.H_0_t
    change (ePos a).1.1 (wld.tToTs wld.H_0_t) = 0 at this
    rw [hqPosK_eq a] at this
    exact (hqPosK_pos a).ne' (Rat.cast_eq_zero.mp this)
  have hγExt_ne_neg : ∀ a₁ a₂ : Fin p, γExt a₁ ≠ -γExt a₂ := fun a₁ a₂ h => by
    have := congr_fun h wld.H_0_t
    change (ePos a₁).1.1 (wld.tToTs wld.H_0_t) = -(ePos a₂).1.1 (wld.tToTs wld.H_0_t) at this
    rw [hqPosK_eq a₁, hqPosK_eq a₂] at this
    have hq : qPosK a₁ = -qPosK a₂ := Rat.cast_injective (α := ℂ) (by simpa using this)
    linarith [hqPosK_pos a₁, hqPosK_pos a₂]
  have hvK_li : LinearIndependent ℂ vK :=
    kOrderedBasis_li t b_t eVecK fVecK vK
      (fun a h0 => hefS_e0 a (Subtype.ext h0))
      (fun a h0 => hefS_f0 a (Subtype.ext h0))
      hvK_f hvK_h hvK_e γExt heVecK_wt hfVecK_wt hγExt_inj hγExt_ne_zero hγExt_ne_neg
  have hvK_span : Submodule.span ℂ (Set.range vK) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    have hx : x ∈ (center ℂ k).toSubmodule ⊔ s.toSubmodule := by
      have htop_k := congr_arg LieSubmodule.toSubmodule tsc.k_compl.sup_eq_top
      rw [LieSubmodule.sup_toSubmodule] at htop_k
      change (center ℂ k).toSubmodule ⊔ s.toSubmodule = ⊤ at htop_k
      rw [htop_k]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨z, hz, y, hy, rfl⟩
    have hmem_t : ∀ u : t, (u : k) ∈ Submodule.span ℂ (Set.range vK) := fun u => by
      have hu : u = ∑ j : Fin r, b_t.repr u j • b_t j := (b_t.sum_repr u).symm
      have huk : (u : k) = ∑ j : Fin r, b_t.repr u j • vK (hIdx j) := by
        have h1 := congr_arg Subtype.val hu
        rw [AddSubmonoidClass.coe_finsetSum] at h1
        exact h1.trans (Finset.sum_congr rfl fun j _ => by rw [hvK_h]; rfl)
      rw [huk]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨hIdx j, rfl⟩)
    refine add_mem (hmem_t ⟨z, by change z ∈ t.toSubmodule; rw [tsc.t_eq_sup]; exact Submodule.mem_sup_left hz⟩) ?_
    have hs_mem : ∀ ys : s, (ys : k) ∈ Submodule.span ℂ (Set.range vK) := by
      intro ys
      have hys_top : ys ∈ (⨆ χ : tsc.ts → ℂ, LieModule.genWeightSpace s χ).toSubmodule := by
        rw [LieModule.iSup_genWeightSpace_eq_top]; trivial
      rw [LieSubmodule.iSup_toSubmodule] at hys_top
      induction hys_top using Submodule.iSup_induction' with
      | zero => exact zero_mem _
      | add _ _ _ _ ha hb => exact add_mem ha hb
      | mem χ w hw =>
        by_cases hχ0 : χ = 0
        · subst hχ0
          change w ∈ rootSpace tsc.ts (0 : tsc.ts → ℂ) at hw
          rw [LieAlgebra.rootSpace_zero_eq ℂ s tsc.ts] at hw
          obtain ⟨u, hu, _⟩ := wld.ts_lift ⟨w, hw⟩
          rw [← hu]; exact hmem_t u
        · by_cases hw0 : w = 0
          · rw [hw0]; exact zero_mem _
          · have hne : rootSpace tsc.ts χ ≠ ⊥ := fun hbot => hw0 (by
              change w ∈ rootSpace tsc.ts χ at hw
              rw [hbot] at hw; exact hw)
            let γ : tsc.ts.root := ⟨⟨χ, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ0⟩⟩
            rcases lt_or_gt_of_ne (wld.γ_val_ne γ) with hneg | hpos
            · let P_s := IsKilling.rootSystem tsc.ts
              let := P_s.indexNeg
              have hneg_coe : ((-γ).1 : tsc.ts → ℂ) = -(γ.1 : tsc.ts → ℂ) := by
                have h1 : P_s.root (-γ) = -P_s.root γ := by
                  rw [P_s.indexNeg_neg, P_s.root_reflectionPerm, P_s.reflection_apply_self]
                ext u; exact LinearMap.congr_fun h1 u
              have hneg_pos : 0 < wld.γ_val (-γ) := by rw [wld.γ_val_neg γ (-γ) hneg_coe]; linarith
              let a : Fin p := ePos.symm ⟨-γ, hneg_pos⟩
              have ha_eq : (ePos a).1 = -γ := congr_arg Subtype.val (ePos.apply_symm_apply _)
              have hf_mem : (efS a).2 ∈ rootSpace tsc.ts χ := by
                have h1 := hefS_fmem a; rw [ha_eq, hneg_coe, neg_neg] at h1; exact h1
              obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨(efS a).2, hf_mem⟩
                (by simpa using hefS_f0 a)).mp (IsKilling.finrank_rootSpace_eq_one γ.1 hχ0) ⟨w, hw⟩
              have hwk : (w : k) = c • vK (fIdx a) := by
                rw [hvK_f]; exact congr_arg Subtype.val (congr_arg Subtype.val hc).symm
              rw [hwk]
              exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fIdx a, rfl⟩)
            · let a : Fin p := ePos.symm ⟨γ, hpos⟩
              have ha_eq : (ePos a).1 = γ := congr_arg Subtype.val (ePos.apply_symm_apply _)
              have he_mem : (efS a).1 ∈ rootSpace tsc.ts χ := by
                have h1 := hefS_emem a; rw [ha_eq] at h1; exact h1
              obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨(efS a).1, he_mem⟩
                (by simpa using hefS_e0 a)).mp (IsKilling.finrank_rootSpace_eq_one γ.1 hχ0) ⟨w, hw⟩
              have hwk : (w : k) = c • vK (eIdx a) := by
                rw [hvK_e]; exact congr_arg Subtype.val (congr_arg Subtype.val hc).symm
              rw [hwk]
              exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨eIdx a, rfl⟩)
    exact hs_mem ⟨y, hy⟩
  let bK : Module.Basis (Fin d) ℂ k := Module.Basis.mk hvK_li (by rw [hvK_span])
  have hbK_apply : ∀ idx, bK idx = vK idx := Module.Basis.mk_apply hvK_li (by rw [hvK_span])
  exact ⟨{
    p := p
    r := r
    ePos := ePos
    b_t := b_t
    efS := efS
    hefS_emem := hefS_emem
    hfVecK_wt := hfVecK_wt
    qPosK := qPosK
    hqPosK_pos := hqPosK_pos
    hqPosK_eq := hqPosK_eq
    bK := bK
    hbK_f := fun a => by rw [hbK_apply, hvK_f]
    hbK_h := fun j => by rw [hbK_apply, hvK_h]
    hbK_e := fun a => by rw [hbK_apply, hvK_e] }⟩

lemma ueaToEnd_mem_top_sup_other_weights {θ : g ≃ₗ⁅ℂ⁆ g} {tsc : ThetaStableCartan θ}
    (h_pbw_span : ∀ {L' : Type} [LieRing L'] [LieAlgebra ℂ L'] {d : ℕ}
      (b : Module.Basis (Fin d) ℂ L'), Submodule.span ℂ (Set.range (pbwMon b)) = ⊤)
    {M : Type} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (fixSub θ) M] [LieModule ℂ (fixSub θ) M]
    (wld : WeightLiftData θ tsc M) (kb : KOrderedBasis wld)
    {U : Type} [AddCommGroup U] [Module ℂ U]
    [LieRingModule (fixSub θ) U] [LieModule ℂ (fixSub θ) U]
    (p₀ : U)
    (hp₀_wt : ∀ x : tsc.t, ⁅x, p₀⁆ = wld.μ x • p₀)
    (hp₀_killed_e : ∀ a : Fin kb.p, ⁅((kb.efS a).1 : fixSub θ), p₀⁆ = 0)
    (u : UniversalEnvelopingAlgebra ℂ (fixSub θ)) :
    ueaToEnd (fixSub θ) U u p₀ ∈
      Submodule.span ℂ ({p₀} : Set U) ⊔
        (⨆ (χ : tsc.t → ℂ) (_ : χ ≠ (wld.μ : tsc.t → ℂ)), (LieModule.weightSpace U χ).toSubmodule) := by
  classical
  let k := fixSub θ
  let t := tsc.t
  let p := kb.p
  let r := kb.r
  let eVecK : Fin p → k := fun a => ((kb.efS a).1 : k)
  let fVecK : Fin p → k := fun a => ((kb.efS a).2 : k)
  let hVecK : Fin r → k := fun j => (kb.b_t j : k)
  let d := p + r + p
  let fIdx : Fin p → Fin d := fun a => Fin.castAdd p (Fin.castAdd r a)
  let hIdx : Fin r → Fin d := fun j => Fin.castAdd p (Fin.natAdd p j)
  let eIdx : Fin p → Fin d := fun a => Fin.natAdd (p + r) a
  let γExt : Fin p → (t → ℂ) := fun a x => (kb.ePos a).1.1 (wld.tToTs x)
  have hu : u ∈ Submodule.span ℂ (Set.range (pbwMon kb.bK)) := by rw [h_pbw_span kb.bK]; trivial
  induction hu using Submodule.span_induction with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | smul c _ _ ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha
  | mem z hz =>
    rcases hz with ⟨α, rfl⟩
    let Fpart := (List.finRange p).foldr
      (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (fVecK a)) ^ (α (fIdx a)) * acc) 1
    let Hpart := (List.finRange r).foldr
      (fun j acc => (UniversalEnvelopingAlgebra.ι ℂ (hVecK j)) ^ (α (hIdx j)) * acc) 1
    let Epart := (List.finRange p).foldr
      (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (eVecK a)) ^ (α (eIdx a)) * acc) 1
    have hsplit_mon : pbwMon kb.bK α = Fpart * Hpart * Epart := by
      unfold pbwMon
      change (List.finRange (p + r + p)).foldr _ 1 = _
      rw [finRange_eq_append (p + r) p, foldr_mul_append, finRange_eq_append p r,
        List.map_append, foldr_mul_append]
      simp_rw [List.foldr_map]
      have hF : (List.finRange p).foldr (fun a acc =>
          (UniversalEnvelopingAlgebra.ι ℂ (kb.bK (Fin.castAdd p (Fin.castAdd r a)))) ^
            (α (Fin.castAdd p (Fin.castAdd r a))) * acc) 1 = Fpart := by
        congr 1; ext a acc; rw [kb.hbK_f]
      have hH : (List.finRange r).foldr (fun j acc =>
          (UniversalEnvelopingAlgebra.ι ℂ (kb.bK (Fin.castAdd p (Fin.natAdd p j)))) ^
            (α (Fin.castAdd p (Fin.natAdd p j))) * acc) 1 = Hpart := by
        congr 1; ext j acc; rw [kb.hbK_h]
      have hE : (List.finRange p).foldr (fun a acc =>
          (UniversalEnvelopingAlgebra.ι ℂ (kb.bK (Fin.natAdd (p + r) a))) ^
            (α (Fin.natAdd (p + r) a)) * acc) 1 = Epart := by
        congr 1; ext a acc; rw [kb.hbK_e]
      rw [hF, hH, hE]
    rw [hsplit_mon, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    by_cases hE_zero : ∀ a : Fin p, α (eIdx a) = 0
    · have hE1 : Epart = 1 := by
        have : ∀ l : List (Fin p), l.foldr (fun a acc =>
            (UniversalEnvelopingAlgebra.ι ℂ (eVecK a)) ^ (α (eIdx a)) * acc) 1 = 1 := fun l => by
          induction l with
          | nil => rfl
          | cons a tl ih => simp only [List.foldr_cons, hE_zero a, pow_zero, one_mul]; exact ih
        exact this (List.finRange p)
      rw [hE1, map_one, Module.End.one_apply]
      have hH_smul : ∃ cH : ℂ, ueaToEnd k U Hpart p₀ = cH • p₀ := by
        have : ∀ l : List (Fin r), ∃ c : ℂ, ueaToEnd k U
            (l.foldr (fun j acc => (UniversalEnvelopingAlgebra.ι ℂ (hVecK j)) ^ (α (hIdx j)) * acc) 1) p₀ = c • p₀ := by
          intro l
          induction l with
          | nil => exact ⟨1, by simp⟩
          | cons j tl ih =>
            obtain ⟨c, hc⟩ := ih
            simp only [List.foldr_cons, map_mul, Module.End.mul_apply, hc, map_smul]
            have hpow : ∀ n : ℕ, ueaToEnd k U ((UniversalEnvelopingAlgebra.ι ℂ (hVecK j)) ^ n) p₀ =
                (wld.μ (kb.b_t j)) ^ n • p₀ := fun n => by
              induction n with
              | zero => simp
              | succ n ihn =>
                rw [pow_succ', map_mul, Module.End.mul_apply, ihn, map_smul, ueaToEnd_ι,
                  toEnd_apply_apply]
                change (wld.μ (kb.b_t j)) ^ n • ⁅kb.b_t j, p₀⁆ = _
                rw [hp₀_wt (kb.b_t j), smul_smul, mul_comm, pow_succ']
            refine ⟨c * (wld.μ (kb.b_t j)) ^ (α (hIdx j)), ?_⟩
            rw [hpow, smul_smul]
        exact this (List.finRange r)
      obtain ⟨cH, hcH⟩ := hH_smul
      rw [hcH, map_smul]
      by_cases hF_zero : ∀ a : Fin p, α (fIdx a) = 0
      · have hF1 : Fpart = 1 := by
          have : ∀ l : List (Fin p), l.foldr (fun a acc =>
              (UniversalEnvelopingAlgebra.ι ℂ (fVecK a)) ^ (α (fIdx a)) * acc) 1 = 1 := fun l => by
            induction l with
            | nil => rfl
            | cons a tl ih => simp only [List.foldr_cons, hF_zero a, pow_zero, one_mul]; exact ih
          exact this (List.finRange p)
        rw [hF1, map_one, Module.End.one_apply]
        exact Submodule.mem_sup_left (Submodule.smul_mem _ cH (Submodule.subset_span rfl))
      · push Not at hF_zero
        obtain ⟨a₀, ha₀⟩ := hF_zero
        have hF_wt : ueaToEnd k U Fpart p₀ ∈
            LieModule.weightSpace U ((wld.μ : t → ℂ) - ∑ a : Fin p, (α (fIdx a) : ℂ) • γExt a) := by
          have hpow_wt : ∀ (a : Fin p) (n : ℕ) (χ : t → ℂ) (v : U),
              v ∈ LieModule.weightSpace U χ →
              ueaToEnd k U ((UniversalEnvelopingAlgebra.ι ℂ (fVecK a)) ^ n) v ∈
                LieModule.weightSpace U (χ - (n : ℂ) • γExt a) := by
            intro a n
            induction n with
            | zero => intro χ v hv; simpa using hv
            | succ n ihn =>
              intro χ v hv
              rw [pow_succ', map_mul, Module.End.mul_apply, ueaToEnd_ι, toEnd_apply_apply]
              have hv' := ihn χ v hv
              rw [LieModule.mem_weightSpace] at hv' ⊢
              intro x
              change ⁅(x.1 : k), ⁅fVecK a, _⁆⁆ = _
              rw [leibniz_lie, kb.hfVecK_wt a x, smul_lie]
              have hxv := hv' x
              change ⁅(x.1 : k), _⁆ = _ at hxv
              rw [hxv, lie_smul]
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
              module
          have hfold_wt : ∀ (l : List (Fin p)),
              ueaToEnd k U
                (l.foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (fVecK a)) ^ (α (fIdx a)) * acc) 1) p₀ ∈
              LieModule.weightSpace U
                ((wld.μ : t → ℂ) - l.foldr (fun a acc => (α (fIdx a) : ℂ) • γExt a + acc) 0) := by
            intro l
            induction l with
            | nil =>
              simp only [List.foldr_nil, map_one, Module.End.one_apply, sub_zero]
              exact (LieModule.mem_weightSpace (wld.μ : t → ℂ) p₀).mpr hp₀_wt
            | cons a tl ih =>
              simp only [List.foldr_cons, map_mul, Module.End.mul_apply]
              have h1 := hpow_wt a (α (fIdx a)) _ _ ih
              convert h1 using 2
              ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          have hsum_f := foldr_add_finRange p (fun a => (α (fIdx a) : ℂ) • γExt a)
          rw [← hsum_f]
          exact hfold_wt (List.finRange p)
        have hwt_ne : ((wld.μ : t → ℂ) - ∑ a : Fin p, (α (fIdx a) : ℂ) • γExt a) ≠ (wld.μ : t → ℂ) := by
          intro hEq
          have hval := congr_fun hEq wld.H_0_t
          simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_eq_self] at hval
          have hsumC : (∑ a : Fin p, ((α (fIdx a) : ℚ) * kb.qPosK a : ℂ)) = 0 := by
            convert hval using 1
            refine Finset.sum_congr rfl fun a _ => ?_
            change ((α (fIdx a) : ℚ) * kb.qPosK a : ℂ) = (α (fIdx a) : ℂ) * (kb.ePos a).1.1 (wld.tToTs wld.H_0_t)
            rw [kb.hqPosK_eq a]; push_cast; rfl
          have hsumQ : (∑ a : Fin p, (α (fIdx a) : ℚ) * kb.qPosK a) = 0 := by
            apply Rat.cast_injective (α := ℂ)
            simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zero] using hsumC
          have hpos0 : 0 < (α (fIdx a₀) : ℚ) * kb.qPosK a₀ :=
            mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha₀)) (kb.hqPosK_pos a₀)
          have hle_sum : (α (fIdx a₀) : ℚ) * kb.qPosK a₀ ≤ ∑ a : Fin p, (α (fIdx a) : ℚ) * kb.qPosK a :=
            Finset.single_le_sum (fun a _ => mul_nonneg (Nat.cast_nonneg _) (kb.hqPosK_pos a).le) (Finset.mem_univ a₀)
          linarith
        exact Submodule.mem_sup_right (Submodule.smul_mem _ cH
          (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hwt_ne hF_wt)))
    · push Not at hE_zero
      obtain ⟨a₀, ha₀⟩ := hE_zero
      have hE0 : ueaToEnd k U Epart p₀ = 0 := by
        have hkill : ∀ (l : List (Fin p)), (∃ a ∈ l, α (eIdx a) ≠ 0) →
            ueaToEnd k U
              (l.foldr (fun a acc => (UniversalEnvelopingAlgebra.ι ℂ (eVecK a)) ^ (α (eIdx a)) * acc) 1) p₀ = 0 := by
          intro l hl
          induction l with
          | nil => rcases hl with ⟨_, hmem, _⟩; simp at hmem
          | cons a tl ih =>
            simp only [List.foldr_cons, map_mul, Module.End.mul_apply]
            by_cases htl : ∃ b ∈ tl, α (eIdx b) ≠ 0
            · rw [ih htl, map_zero]
            · push Not at htl
              have htl1 : tl.foldr (fun b acc =>
                  (UniversalEnvelopingAlgebra.ι ℂ (eVecK b)) ^ (α (eIdx b)) * acc) 1 = 1 := by
                clear ih hl
                induction tl with
                | nil => rfl
                | cons b tl' ih' =>
                  simp only [List.foldr_cons, htl b (List.mem_cons_self), pow_zero, one_mul]
                  exact ih' (fun c hc => htl c (List.mem_cons_of_mem b hc))
              rw [htl1, map_one, Module.End.one_apply]
              have ha_ne : α (eIdx a) ≠ 0 := by
                rcases hl with ⟨b, hb, hbn⟩
                rcases List.mem_cons.mp hb with rfl | hbtl
                · exact hbn
                · exact (hbn (htl b hbtl)).elim
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ha_ne
              rw [hm, pow_succ, map_mul, Module.End.mul_apply, ueaToEnd_ι, toEnd_apply_apply,
                hp₀_killed_e a, map_zero]
        exact hkill (List.finRange p) ⟨a₀, List.mem_finRange a₀, ha₀⟩
      rw [hE0, map_zero, map_zero]
      exact zero_mem _

lemma mult_one_of_highestWeightRep {θ : g ≃ₗ⁅ℂ⁆ g} {tsc : ThetaStableCartan θ}
    (h_weyl : ∀ {L V : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
      [LieAlgebra.IsSemisimple ℂ L] [AddCommGroup V] [Module ℂ V]
      [LieRingModule L V] [LieModule ℂ L V] [FiniteDimensional ℂ V]
      (N : LieSubmodule ℂ L V), ∃ N' : LieSubmodule ℂ L V, IsCompl N N')
    (h_pbw_span : ∀ {L' : Type} [LieRing L'] [LieAlgebra ℂ L'] {d : ℕ}
      (b : Module.Basis (Fin d) ℂ L'), Submodule.span ℂ (Set.range (pbwMon b)) = ⊤)
    {M : Type} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (fixSub θ) M] [LieModule ℂ (fixSub θ) M]
    [LieModule.IsIrreducible ℂ (fixSub θ) M]
    (wld : WeightLiftData θ tsc M)
    (rep : HighestWeightRep tsc.h wld.B wld.Λ) :
    Module.finrank ℂ (M →ₗ⁅ℂ, fixSub θ⁆ rep.V) = 1 := by
  classical
  let k := fixSub θ
  let s := derivedSeries ℂ k 1
  have : LieAlgebra.IsSemisimple ℂ s := tsc.s_semisimple
  let t := tsc.t
  let h := tsc.h
  let V := rep.V
  let N : LieSubmodule ℂ k V := cyclicKSub wld rep
  have hN_irred : LieModule.IsIrreducible ℂ k N := cyclic_k_submodule_irred h_weyl h_pbw_span wld rep
  have hv₀N : rep.v₀ ∈ N := ⟨1, by simp⟩
  let v₀N : N := ⟨rep.v₀, hv₀N⟩
  have hle1 : Module.finrank ℂ (M →ₗ⁅ℂ, k⁆ V) ≤ 1 := (top_t_weightSpace_eq wld rep).2
  obtain ⟨kb⟩ := exists_kOrderedBasis wld
  -- Equip M × N with diagonal k-module structure
  let : LieRingModule k (M × N) :=
    { bracket := fun x p => (⁅x, p.1⁆, ⁅x, p.2⁆)
      add_lie := fun x y p => Prod.ext (add_lie x y p.1) (add_lie x y p.2)
      lie_add := fun x p q => Prod.ext (lie_add x p.1 q.1) (lie_add x p.2 q.2)
      leibniz_lie := fun x y p => Prod.ext (leibniz_lie x y p.1) (leibniz_lie x y p.2) }
  let : LieModule ℂ k (M × N) :=
    { smul_lie := fun c x p => Prod.ext (smul_lie c x p.1) (smul_lie c x p.2)
      lie_smul := fun c x p => Prod.ext (lie_smul c x p.1) (lie_smul c x p.2) }
  -- Build cyclic diagonal submodule S_D ≤ M × N generated by p₀ = (m_μ, v₀N)
  let p₀ : M × N := (wld.m_μ, v₀N)
  have hp₀_wt : ∀ x : t, ⁅x, p₀⁆ = wld.μ x • p₀ := fun x => by
    apply Prod.ext
    · exact wld.m_μ_weight x
    · apply Subtype.ext
      change ⁅(x.1 : k), rep.v₀⁆ = wld.μ x • rep.v₀
      have h1 := rep.v₀_weight ⟨(x.1 : g), tsc.t_le_h x⟩
      rwa [wld.Λ_res x] at h1
  have hp₀_killed_e : ∀ a : Fin kb.p, ⁅((kb.efS a).1 : k), p₀⁆ = 0 := fun a => by
    apply Prod.ext
    · exact wld.k_pos_kills_m_μ (kb.ePos a).1 (kb.ePos a).2 (kb.efS a).1 (kb.hefS_emem a)
    · apply Subtype.ext
      change ⁅(((kb.efS a).1 : s) : g), rep.v₀⁆ = 0
      have hmem := wld.k_pos_in_g_pos (kb.ePos a).1 (kb.ePos a).2 (kb.efS a).1 (kb.hefS_emem a)
      let Kann : Submodule ℂ g :=
        { carrier := {x : g | ⁅x, rep.v₀⁆ = 0}
          add_mem' := fun {x y} hx hy => by change ⁅x + y, rep.v₀⁆ = 0; rw [add_lie, hx, hy, add_zero]
          zero_mem' := by change ⁅(0 : g), rep.v₀⁆ = 0; exact zero_lie _
          smul_mem' := fun c x hx => by change ⁅c • x, rep.v₀⁆ = 0; rw [smul_lie, hx, smul_zero] }
      have hle : (⨆ (α : h.root) (_ : wld.B.IsPos α), (rootSpace h (α.1 : h → ℂ)).toSubmodule) ≤ Kann :=
        iSup_le fun α => iSup_le fun hα e he => rep.v₀_killed_pos α hα e he
      have hmem' : (((kb.efS a).1 : s) : g) ∈
          ⨆ (α : h.root) (_ : wld.B.IsPos α), (rootSpace h (α.1 : h → ℂ)).toSubmodule := by
        have h1 : (((kb.efS a).1 : s) : g) ∈
            (⨆ (α : h.root) (_ : wld.B.IsPos α), rootSpace h (α.1 : h → ℂ)).toSubmodule := hmem
        simp_rw [LieSubmodule.iSup_toSubmodule] at h1
        exact h1
      exact hle hmem'
  let S_D : LieSubmodule ℂ k (M × N) :=
    { carrier := Set.range (fun u : UniversalEnvelopingAlgebra ℂ k => ueaToEnd k (M × N) u p₀)
      add_mem' := by rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩; exact ⟨u₁ + u₂, by simp⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by rintro c _ ⟨u, rfl⟩; exact ⟨c • u, by simp⟩
      lie_mem := by
        rintro x _ ⟨u, rfl⟩
        refine ⟨UniversalEnvelopingAlgebra.ι ℂ x * u, ?_⟩
        change ueaToEnd k (M × N) (UniversalEnvelopingAlgebra.ι ℂ x * u) p₀ = _
        rw [map_mul, Module.End.mul_apply, ueaToEnd_ι, toEnd_apply_apply] }
  have hp₀_mem : p₀ ∈ S_D := ⟨1, by simp⟩
  -- Key PBW claim: S_D ∩ (M × N)_μ^t = ℂ ∙ p₀
  have hSD_top_wt : ∀ w ∈ S_D, (∀ x : t, ⁅x, w⁆ = wld.μ x • w) → ∃ c : ℂ, w = c • p₀ := by
    rintro _ ⟨u, rfl⟩ hw_wt
    have hu_in := ueaToEnd_mem_top_sup_other_weights h_pbw_span wld kb p₀ hp₀_wt hp₀_killed_e u
    rcases Submodule.mem_sup.mp hu_in with ⟨w₁, hw₁, w₂, hw₂, hsum⟩
    rw [Submodule.mem_span_singleton] at hw₁
    obtain ⟨c, rfl⟩ := hw₁
    have hle_gen : ∀ χ : t → ℂ, (LieModule.weightSpace (M × N) χ).toSubmodule ≤
        (LieModule.genWeightSpace (M × N) χ).toSubmodule :=
      LieModule.weightSpace_le_genWeightSpace (R := ℂ) (L := t) (M × N)
    have hw₂_gen : w₂ ∈ ⨆ (χ : t → ℂ) (_ : χ ≠ (wld.μ : t → ℂ)),
        (LieModule.genWeightSpace (M × N) χ).toSubmodule :=
      (iSup₂_mono fun χ _ => hle_gen χ) hw₂
    have hw₂_eq : w₂ = ueaToEnd k (M × N) u p₀ - c • p₀ := eq_sub_of_add_eq' hsum
    have hw₂_μ : w₂ ∈ (LieModule.genWeightSpace (M × N) (wld.μ : t → ℂ)).toSubmodule := by
      rw [hw₂_eq]
      exact hle_gen _ (sub_mem ((LieModule.mem_weightSpace _ _).mpr hw_wt)
        (Submodule.smul_mem _ c ((LieModule.mem_weightSpace _ _).mpr hp₀_wt)))
    have hdisj := (LieModule.iSupIndep_genWeightSpace ℂ t (M × N)) (wld.μ : t → ℂ)
    have hdisj_sub : Disjoint (LieModule.genWeightSpace (M × N) (wld.μ : t → ℂ)).toSubmodule
        (⨆ (χ : t → ℂ) (_ : χ ≠ (wld.μ : t → ℂ)), (LieModule.genWeightSpace (M × N) χ).toSubmodule) := by
      have : ∀ χ, (⨆ (_ : χ ≠ (wld.μ : t → ℂ)), LieModule.genWeightSpace (M × N) χ).toSubmodule =
          ⨆ (_ : χ ≠ (wld.μ : t → ℂ)), (LieModule.genWeightSpace (M × N) χ).toSubmodule := fun _ =>
        LieSubmodule.iSup_toSubmodule _
      simp_rw [← this, ← LieSubmodule.iSup_toSubmodule]
      rw [disjoint_iff, ← LieSubmodule.inf_toSubmodule, hdisj.eq_bot]
      rfl
    have hbot : w₂ ∈ (LieModule.genWeightSpace (M × N) (wld.μ : t → ℂ)).toSubmodule ⊓
        ⨆ (χ : t → ℂ) (_ : χ ≠ (wld.μ : t → ℂ)), (LieModule.genWeightSpace (M × N) χ).toSubmodule :=
      ⟨hw₂_μ, hw₂_gen⟩
    rw [hdisj_sub.eq_bot, Submodule.mem_bot] at hbot
    refine ⟨c, ?_⟩
    change ueaToEnd (fixSub θ) (M × N) u p₀ = c • p₀
    rw [← hsum, hbot, add_zero]
  -- Projections π₁ : S_D → M and π₂ : S_D → N
  let π₁ : S_D →ₗ⁅ℂ, k⁆ M :=
    { toFun := fun x => x.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  let π₂ : S_D →ₗ⁅ℂ, k⁆ N :=
    { toFun := fun x => x.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  have hπ₁_surj : Function.Surjective π₁ := by
    have hr_ne : π₁.range ≠ ⊥ := by
      intro hbot
      have hm : wld.m_μ ∈ π₁.range := ⟨⟨p₀, hp₀_mem⟩, rfl⟩
      rw [hbot, LieSubmodule.mem_bot] at hm
      exact wld.m_μ_ne_zero hm
    have hr_top : π₁.range = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top π₁.range).resolve_left hr_ne
    intro m
    have hm : m ∈ π₁.range := hr_top ▸ trivial
    exact hm
  have hπ₁_inj : Function.Injective π₁ := by
    rw [← LieModuleHom.ker_eq_bot]
    by_contra hker_ne
    let K₂ : LieSubmodule ℂ k N := π₁.ker.map π₂
    have hK₂_ne : K₂ ≠ ⊥ := by
      intro hbot
      have hex : ∃ x : S_D, x ∈ π₁.ker ∧ x ≠ 0 := by
        by_contra hall; push Not at hall
        exact hker_ne (eq_bot_iff.mpr fun x hx => hall x hx)
      obtain ⟨x, hxker, hxne⟩ := hex
      have hx1 : x.1.1 = 0 := hxker
      have hx2 : x.1.2 ∈ K₂ := ⟨x, hxker, rfl⟩
      rw [hbot, LieSubmodule.mem_bot] at hx2
      exact hxne (Subtype.ext (Prod.ext hx1 hx2))
    have hK₂_top : K₂ = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K₂).resolve_left hK₂_ne
    have hv₀_K₂ : v₀N ∈ K₂ := hK₂_top ▸ trivial
    rcases hv₀_K₂ with ⟨x, hxker, hx2⟩
    have hx_eq : x.1 = (0, v₀N) := Prod.ext hxker hx2
    have hx_wt : ∀ u : t, ⁅u, x.1⁆ = wld.μ u • x.1 := fun u => by
      rw [hx_eq]
      apply Prod.ext
      · change ⁅(u.1 : k), (0 : M)⁆ = wld.μ u • (0 : M)
        rw [lie_zero, smul_zero]
      · apply Subtype.ext
        change ⁅(u.1 : k), rep.v₀⁆ = wld.μ u • rep.v₀
        have h1 := rep.v₀_weight ⟨(u.1 : g), tsc.t_le_h u⟩
        rwa [wld.Λ_res u] at h1
    obtain ⟨c, hc⟩ := hSD_top_wt x.1 x.2 hx_wt
    rw [hx_eq] at hc
    have hc1 : (0 : M) = c • wld.m_μ := congr_arg Prod.fst hc
    have hc0 : c = 0 := (smul_eq_zero.mp hc1.symm).resolve_right wld.m_μ_ne_zero
    have hc2 : v₀N = c • v₀N := congr_arg Prod.snd hc
    rw [hc0, zero_smul] at hc2
    exact rep.v₀_ne_zero (congr_arg Subtype.val hc2)
  let eFun := Equiv.ofBijective π₁ ⟨hπ₁_inj, hπ₁_surj⟩
  let e₁ : S_D ≃ₗ⁅ℂ, k⁆ M :=
    { toFun := π₁
      invFun := eFun.symm
      left_inv := eFun.left_inv
      right_inv := eFun.right_inv
      map_add' := π₁.map_add'
      map_smul' := π₁.map_smul'
      map_lie' := π₁.map_lie' }
  let φ : M →ₗ⁅ℂ, k⁆ V := (N.incl.comp π₂).comp e₁.symm.toLieModuleHom
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hm : φ wld.m_μ = 0 := by rw [h0]; rfl
    have he1 : e₁ ⟨p₀, hp₀_mem⟩ = wld.m_μ := rfl
    have hsym : e₁.symm wld.m_μ = ⟨p₀, hp₀_mem⟩ := by rw [← he1, e₁.symm_apply_apply]
    have hv : φ wld.m_μ = rep.v₀ := by
      change (π₂ (e₁.symm wld.m_μ) : V) = rep.v₀
      rw [hsym]; rfl
    rw [hv] at hm
    exact rep.v₀_ne_zero hm
  have hge1 : 1 ≤ Module.finrank ℂ (M →ₗ⁅ℂ, k⁆ V) := by
    have hφ_inj : Function.Injective φ := by
      rw [← LieModuleHom.ker_eq_bot]
      have hker_ne_top : φ.ker ≠ ⊤ := fun htop => hφ_ne (by
        ext m; have hm : m ∈ φ.ker := htop ▸ trivial; exact hm)
      exact (IsSimpleOrder.eq_bot_or_eq_top φ.ker).resolve_right hker_ne_top
    have : FiniteDimensional ℂ (M →ₗ⁅ℂ, k⁆ V) := by
      have hfin_hom : FiniteDimensional ℂ (M →ₗ[ℂ] V) := by
        have : FiniteDimensional ℂ M := FiniteDimensional.of_injective φ.toLinearMap hφ_inj
        infer_instance
      exact FiniteDimensional.of_injective
        ({ toFun := LieModuleHom.toLinearMap
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : (M →ₗ⁅ℂ, k⁆ V) →ₗ[ℂ] (M →ₗ[ℂ] V))
        (fun f₁ f₂ h12 => by ext m; exact LinearMap.congr_fun h12 m)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨φ, hφ_ne⟩
  exact le_antisymm hle1 hge1

end MultiplicityOne

section SubsingletonCase

lemma main_of_subsingleton (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [Subsingleton g] (θ : g ≃ₗ⁅ℂ⁆ g)
    (M : Type) [AddCommGroup M] [Module ℂ M]
    [LieRingModule (fixSub θ) M] [LieModule ℂ (fixSub θ) M]
    (hM_irred : LieModule.IsIrreducible ℂ (fixSub θ) M) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : LieRingModule g V)
      (_ : LieModule ℂ g V), FiniteDimensional ℂ V ∧ LieModule.IsIrreducible ℂ g V ∧
      Module.finrank ℂ (M →ₗ⁅ℂ, fixSub θ⁆ V) = 1 := by
  let instLRM : LieRingModule g ℂ :=
    { bracket := fun _ _ => 0
      add_lie := fun _ _ _ => (add_zero 0).symm
      lie_add := fun _ _ _ => (add_zero 0).symm
      leibniz_lie := fun _ _ _ => (add_zero 0).symm }
  let instLM : LieModule ℂ g ℂ :=
    { smul_lie := fun _ _ _ => (smul_zero _).symm
      lie_smul := fun _ _ _ => (smul_zero _).symm }
  have hC_irred : LieModule.IsIrreducible ℂ g ℂ :=
    LieModule.IsIrreducible.mk fun Q hQne => by
      have hex : ∃ c : ℂ, c ∈ Q ∧ c ≠ 0 := by
        by_contra hall; push Not at hall
        exact hQne (eq_bot_iff.mpr fun c hc => hall c hc)
      obtain ⟨c, hcQ, hc0⟩ := hex
      rw [eq_top_iff]; intro z _
      have hz : z = (z * c⁻¹) • c := by simp [mul_assoc, inv_mul_cancel₀ hc0]
      rw [hz]; exact Submodule.smul_mem Q.toSubmodule _ hcQ
  have hsub_k : Subsingleton (fixSub θ) := inferInstance
  have hex_m₀ : ∃ m₀ : M, m₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have htop_bot : (⊤ : LieSubmodule ℂ (fixSub θ) M) = ⊥ :=
      eq_bot_iff.mpr fun m _ => by rw [LieSubmodule.mem_bot]; exact hall m
    exact bot_ne_top htop_bot.symm
  obtain ⟨m₀, hm₀⟩ := hex_m₀
  let S : LieSubmodule ℂ (fixSub θ) M :=
    { toSubmodule := Submodule.span ℂ ({m₀} : Set M)
      lie_mem := fun {x m} _ => by
        rw [Subsingleton.elim x 0, zero_lie]; exact zero_mem (Submodule.span ℂ ({m₀} : Set M)) }
  have hS_ne : S ≠ ⊥ := fun hbot => hm₀ (by
    have h1 : m₀ ∈ S := Submodule.subset_span rfl
    rwa [hbot, LieSubmodule.mem_bot] at h1)
  have hS_top : S = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top S).resolve_left hS_ne
  have hsub_top : Submodule.span ℂ ({m₀} : Set M) = ⊤ := congr_arg LieSubmodule.toSubmodule hS_top
  have hM_fin1 : Module.finrank ℂ M = 1 := by
    rw [← finrank_top ℂ M, ← hsub_top, finrank_span_singleton hm₀]
  have : FiniteDimensional ℂ M := by
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ M) :=
      hsub_top ▸ FiniteDimensional.span_of_finite ℂ (Set.finite_singleton m₀)
    exact Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℂ M) ≃ₗ[ℂ] M)
  let eHom : (M →ₗ⁅ℂ, fixSub θ⁆ ℂ) ≃ₗ[ℂ] Dual ℂ M :=
    { toFun := fun φ => φ.toLinearMap
      invFun := fun ψ =>
        { toLinearMap := ψ
          map_lie' := fun {x m} => by
            change ψ ⁅x, m⁆ = ⁅x, ψ m⁆
            rw [Subsingleton.elim x 0, zero_lie, map_zero, zero_lie] }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨ℂ, inferInstance, inferInstance, instLRM, instLM, inferInstance, hC_irred, ?_⟩
  rw [eHom.finrank_eq, Subspace.dual_finrank_eq, hM_fin1]

end SubsingletonCase

end OMA_Mult1

theorem OMA.solution : type_of% @OMA.S_mo_511833.main := by
  intro g _ _ _ _ θ hθ M _ _ _ _ hM_irred ⟨W, _, _, _, _, _, f_emb, hf_emb⟩
  by_cases hsub : Subsingleton g
  · exact OMA_Mult1.main_of_subsingleton g θ M hM_irred
  · clear hsub
    let : Module ℚ g := Module.compHom g (algebraMap ℚ ℂ)
    let : IsScalarTower ℚ ℂ g := ⟨fun q c x => by
      change (q • c) • x = (algebraMap ℚ ℂ q) • (c • x)
      rw [Algebra.smul_def, mul_smul]⟩
    obtain ⟨tsc⟩ := OMA_Cartan.exists_theta_stable_cartan θ hθ
    obtain ⟨trd⟩ := OMA_Mult1.exists_thetaRootData θ hθ tsc
    obtain ⟨wld⟩ := OMA_Mult1.exists_weightLiftData θ tsc trd
      (fun ht => OMA_Work.isSl2Triple_toEnd_h_diag_and_int_eigs ht) f_emb hf_emb
    obtain ⟨rep⟩ := OMA_HWM.exists_highestWeightRep tsc.h
      (fun b => OMA_PBW.pbwMonomial_linearIndependent b)
      (fun b => OMA_PBW.pbwMonomial_span_eq_top b)
      (fun ht => OMA_Work.isSl2Triple_toEnd_h_diag_and_int_eigs ht)
      wld.B wld.Λ wld.Λ_dom
    exact ⟨rep.V, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance,
      OMA_Mult1.mult_one_of_highestWeightRep
        (fun N => OMA_Work.exists_isCompl_of_isSemisimple N)
        (fun b => OMA_PBW.pbwMonomial_span_eq_top b) wld rep⟩
