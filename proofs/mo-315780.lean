import OMAStatements.S_mo_315780

/-!
# Every irreducible character of a finite p-group has a genuine complement

Source: https://mathoverflow.net/questions/315780
Credit: @Cameron-Lyons
Related argument: Zhi-Lin Zhang, arXiv:2611.03541, Lemma 2.1, on
restriction norms along a normal series. See also the discussion of
vanishing in John Murray's original question.

* Partition the irreducibles by equality of their normalized restrictions
  to a normal subgroup N. Weight each character by its squared degree.
  A weighted block sum recovers the common normalized character on N,
  extended by zero off N. This follows from the character expansion and
  the fact that overlapping restrictions have the same normalization.
* At a prime-index step N < H the block stays intact or splits into
  smaller blocks of equal weight, each one p-th of the old weight.
  In the former case the character vanishes on the new layer.
* Given a fixed irreducible t, construct an ordinary character agreeing
  on the support of t with k times such an extended character for i.
  The invariant is that the product of the two block weights divides
  the square of k times the degree of t. When both blocks split, it
  forces p to divide k, so we can sum lifts with parameter k/p.
  At the trivial subgroup this gives the required regular product.
-/

namespace RegularComplement
open CategoryTheory Module Representation
open scoped MonoidAlgebra
noncomputable section
open Classical

section
/-- Index the character table by the character functions themselves. -/
def irrSet (G : Type) [Group G] : Set (G → ℂ) :=
  {f | ∃ V : FDRep ℂ G, Simple V ∧ f = V.character}

abbrev Ir (G : Type) [Group G] := ↥(irrSet G)

variable {G : Type} [Group G]

def rep (i : Ir G) : FDRep ℂ G := i.property.choose
def χ (i : Ir G) : G → ℂ := i.val
def d (i : Ir G) : ℕ := finrank ℂ (rep i)

lemma simple (i : Ir G) : Simple (rep i) := i.property.choose_spec.1
lemma realization (i : Ir G) : χ i = (rep i).character := i.property.choose_spec.2
lemma ev_one (i : Ir G) : χ i 1 = d i := by rw [realization,FDRep.char_one]; rfl
lemma invariant (i : Ir G) (g h : G) : χ i (h * g * h⁻¹) = χ i g := by
  rw [realization,FDRep.char_conj]

variable [Fintype G]

lemma card_ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'

lemma orth (i j : Ir G) :
    ∑ g, χ i g * χ j g⁻¹ = if i = j then (Nat.card G : ℂ) else 0 := by
  have : Simple (rep i) := simple i
  have : Simple (rep j) := simple j
  rw [realization,realization]
  split
  · rename_i h
    subst j
    exact (FDRep.simple_iff_char_is_norm_one _).mp (simple _)
  · rename_i h
    have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero card_ne
    have hn : ¬ Nonempty (rep i ≅ rep j) := by
      rintro ⟨e⟩
      exact h (Subtype.ext ((realization i).trans ((FDRep.char_iso e).trans (realization j).symm)))
    have he := FDRep.char_orthonormal (rep i) (rep j)
    rw [if_neg hn] at he
    exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero card_ne)

lemma dpos (i : Ir G) : 0 < d i := by
  by_contra! h
  have ht : Subsingleton (rep i) := finrank_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have hz (g : G) : χ i g = 0 := by
    rw [realization,FDRep.character,Subsingleton.elim ((rep i).ρ g) 0,map_zero]
  have hh := orth i i
  simp only [hz,zero_mul,Finset.sum_const_zero] at hh
  exact card_ne hh.symm

lemma dne (i : Ir G) : (d i : ℂ) ≠ 0 := by exact_mod_cast (dpos i).ne'

end

section
variable {G : Type} [Group G] [Fintype G]

lemma independent : LinearIndependent ℂ (χ (G := G)) := by
  rw [linearIndependent_iff']
  intro s a h i hi
  have hz (g : G) : ∑ j ∈ s, a j * χ j g = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun h g
  have ht : (∑ j ∈ s, a j * (∑ g, χ j g * χ i g⁻¹)) = 0 := by
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,hz,zero_mul,Finset.sum_const_zero]
  simp only [orth,mul_ite,mul_zero,Finset.sum_ite_eq',if_pos hi] at ht
  exact (mul_eq_zero.mp ht).resolve_right card_ne

instance irFinite : Fintype (Ir G) := @Fintype.ofFinite _ independent.finite

def act (i : Ir G) : Representation ℂ G (rep i) := (rep i).ρ

omit [Fintype G] in
lemma char_act (i : Ir G) : (act i).character = χ i := (realization i).symm

lemma ir_orth (i : Ir G) :
    ∑ g, (act i).character g * (act i).character g⁻¹ = (Nat.card G : ℂ) :=
  (FDRep.simple_iff_char_is_norm_one (rep i)).mp (simple i)

lemma equiv_rank {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V}
    (h : ∑ g, ρ.character g * ρ.character g⁻¹ = (Nat.card G : ℂ)) :
    finrank ℂ (IntertwiningMap ρ ρ) = 1 := by
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero card_ne
  have h' := ρ.card_inv_mul_sum_char_mul_char_eq_finrank ρ
  rw [h,inv_mul_cancel₀ card_ne] at h'
  exact_mod_cast h'.symm

end

section
variable {G : Type} [Group G] [Fintype G]

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

lemma schur {ρ : Representation ℂ G V}
    (h : ∑ g, ρ.character g * ρ.character g⁻¹ = (Nat.card G : ℂ))
    (T : End ℂ V) (hc : ∀ g, T * ρ g = ρ g * T) :
    T = (LinearMap.trace ℂ V T / (finrank ℂ V : ℂ)) • (1 : End ℂ V) := by
  have hn : 0 < finrank ℂ V := by
    by_contra! hz
    have : Subsingleton V := finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
    have he (g : G) : ρ.character g = 0 := by
      rw [Representation.character,Subsingleton.elim (ρ g) 0,map_zero]
    simp only [he,zero_mul,Finset.sum_const_zero] at h
    exact card_ne h.symm
  have : Nontrivial V := nontrivial_of_finrank_pos hn
  have hn' : IntertwiningMap.id ρ ≠ 0 := by
    intro he
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact hv (DFunLike.congr_fun he v)
  obtain ⟨c,hc'⟩ := (finrank_eq_one_iff_of_nonzero' _ hn').mp (equiv_rank h)
    (⟨T,hc⟩ : IntertwiningMap ρ ρ)
  have he : T = c • (1 : End ℂ V) := congrArg IntertwiningMap.toLinearMap hc'.symm
  have hd : (finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [he,map_smul,LinearMap.trace_one,smul_eq_mul,mul_div_cancel_right₀ _ hd]

def central (f : G → ℂ) : Prop := ∀ g h : G, f (h*g*h⁻¹) = f g

lemma class_sum {ρ : Representation ℂ G V}
    (h : ∑ g, ρ.character g * ρ.character g⁻¹ = (Nat.card G : ℂ))
    {f : G → ℂ} (hf : central f) :
    ∑ g, f g • ρ g = ((∑ g, f g * ρ.character g) / finrank ℂ V) • (1 : End ℂ V) := by
  have hcomm (a : G) : (∑ g, f g • ρ g) * ρ a = ρ a * (∑ g, f g • ρ g) := by
    rw [Finset.sum_mul,Finset.mul_sum,← (MulAut.conj a).toEquiv.sum_comp
      (fun g => (f g • ρ g) * ρ a)]
    refine Finset.sum_congr rfl fun g _ => ?_
    change (f (a*g*a⁻¹) • ρ (a*g*a⁻¹)) * ρ a = _
    rw [hf,smul_mul_assoc,mul_smul_comm,← map_mul,← map_mul,inv_mul_cancel_right]
  simpa only [map_sum,map_smul,smul_eq_mul,Representation.character]
    using schur h _ hcomm

end

section
variable {G : Type} [Group G] [Fintype G]

lemma integer_value (i : Ir G) (g : G) : IsIntegral ℤ (χ i g) := by
  rw [← char_act,Representation.character,
    End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply IsIntegral.multiset_sum
  intro z hz
  have he := ((End.hasEigenvalue_iff_isRoot_charpoly (act i g) z).mpr
    (Polynomial.isRoot_of_mem_roots hz)).pow (Nat.card G)
  rw [← map_pow,pow_card_eq_one',map_one] at he
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  have hh : z ^ Nat.card G = 1 := by
    apply smul_left_injective ℂ hv.2
    change z ^ Nat.card G • v = (1:ℂ) • v
    rw [← hv.apply_eq_smul,one_smul]
    rfl
  apply IsIntegral.of_pow (n := Nat.card G) Nat.card_pos
  rw [hh]
  exact isIntegral_one

lemma central_relation (i : Ir G) (y : G) :
    (Nat.card G : ℂ) / d i * χ i y = ∑ g, χ i g⁻¹ * χ i (g*y) := by
  have hf : central (fun g => χ i g⁻¹) := by
    intro g h
    change χ i (h*g*h⁻¹)⁻¹ = χ i g⁻¹
    rw [show (h*g*h⁻¹)⁻¹ = h*g⁻¹*h⁻¹ by group,invariant]
  have he := class_sum (ir_orth i) hf
  have hs : ∑ g, χ i g⁻¹ * (act i).character g = (Nat.card G : ℂ) := by
    simp_rw [char_act,mul_comm (χ i _⁻¹)]
    simpa using orth i i
  rw [hs] at he
  have h := congrArg (fun T => LinearMap.trace ℂ (rep i) (T * act i y)) he.symm
  have ht (w : G) : LinearMap.trace ℂ (rep i) (act i w) = χ i w := congrFun (char_act i) w
  simpa only [Finset.sum_mul,smul_mul_assoc,one_mul,map_sum,map_smul,smul_eq_mul,
    ← map_mul,ht,d] using h

end

section
variable {G : Type} [Group G] [Fintype G]

lemma integral_ratio (i : Ir G) : IsIntegral ℤ ((Nat.card G : ℂ) / d i) := by
  let R := integralClosure ℤ ℂ
  let M := Submodule.span R (Set.range (χ i))
  have hM (g) : χ i g ∈ M := Submodule.subset_span (Set.mem_range_self g)
  have hn : M ≠ ⊥ := by
    intro h
    have hl := hM 1
    rw [h,Submodule.mem_bot,ev_one] at hl
    exact dne i hl
  apply isIntegral_trans (A := R)
  apply isIntegral_of_smul_mem_submodule M hn (Submodule.fg_span (Set.finite_range _))
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g,rfl⟩ := hy
    rw [smul_eq_mul,central_relation]
    exact M.sum_mem (fun a _ => M.smul_mem (⟨χ i a⁻¹,integer_value i _⟩ : R) (hM (a*g)))
  | zero => rw [smul_zero]; exact M.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact M.add_mem hx hy
  | smul a x _ hx =>
    rw [smul_comm]
    exact M.smul_mem a hx

lemma degree_dvd (i : Ir G) : d i ∣ Nat.card G := by
  have hq : IsIntegral ℤ ((Nat.card G : ℚ) / d i) := by
    apply IsIntegral.tower_bot (algebraMap ℚ ℂ).injective
    rw [map_div₀,map_natCast,map_natCast]
    exact integral_ratio i
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have hd : (d i : ℚ) ≠ 0 := by exact_mod_cast (dpos i).ne'
  rw [eq_div_iff hd,mul_comm] at hm
  apply Int.natCast_dvd_natCast.mp
  refine ⟨m,?_⟩
  change (d i : ℚ) * (m : ℚ) = (Nat.card G : ℚ) at hm
  exact_mod_cast hm.symm

end

section
variable {G : Type} [Group G] [Fintype G]

/-- In the regular module, the simple submodules span everything. -/
lemma faithful_simples (a : ℂ[G])
    (h : ∀ (I : Submodule ℂ[G] ℂ[G]), IsSimpleModule ℂ[G] I →
      (ofModule (k := ℂ) (G := G) I).asAlgebraHom a = 0) : a = 0 := by
  have h0 : a ∈ (⊤ : Submodule ℂ[G] ℂ[G]).annihilator := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top,sSup_eq_iSup',Submodule.annihilator_iSup]
    apply Ideal.mem_iInf.mpr
    rintro ⟨I,hI⟩
    apply Submodule.mem_annihilator.mpr
    intro y hy
    let e := RestrictScalars.addEquiv ℂ ℂ[G] I
    have he := LinearMap.congr_fun (h I hI) (e.symm ⟨y,hy⟩)
    rw [ofModule_asAlgebraHom_apply_apply,LinearMap.zero_apply] at he
    have ht : a • (⟨y,hy⟩ : I) = 0 := by
      apply e.symm.injective
      rw [map_zero]
      simpa only [e,AddEquiv.apply_symm_apply] using he
    exact congrArg Subtype.val ht
  simpa using Submodule.mem_annihilator.mp h0 1 Submodule.mem_top

lemma restricted_finite (I : Submodule ℂ[G] ℂ[G]) :
    Module.Finite ℂ (RestrictScalars ℂ ℂ[G] I) := by
  let e := RestrictScalars.addEquiv ℂ ℂ[G] I
  let f : RestrictScalars ℂ ℂ[G] I →ₗ[ℂ] I :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun a v => by
        change e (a • v) = a • e v
        rw [show e (a • v) = algebraMap ℂ ℂ[G] a • e v from rfl,IsScalarTower.algebraMap_smul] }
  exact Module.Finite.of_injective f e.injective

end

section
variable {G : Type} [Group G] [Fintype G]

def coeff (f : G → ℂ) (i : Ir G) := ∑ g, f g * χ i g⁻¹

lemma ir_of_simple {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [IsIrreducible ρ] :
    ρ.character ∈ irrSet G := by
  refine ⟨FDRep.of ρ,(FDRep.simple_iff_char_is_norm_one _).mpr ?_,rfl⟩
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero card_ne
  have hh := ρ.card_inv_mul_sum_char_mul_char_eq_finrank ρ
  rw [IsIrreducible.finrank_intertwiningMap_self,Nat.cast_one] at hh
  exact (inv_mul_eq_one₀ card_ne).mp hh |>.symm

lemma vanishing_operator {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    {f : G → ℂ} (hu : central (fun g => f g⁻¹)) (hz : ∀ i, coeff f i = 0) :
    ρ.asAlgebraHom (∑ g, f g⁻¹ • MonoidAlgebra.of ℂ G g) = 0 := by
  let u (g : G) := f g⁻¹
  let i : Ir G := ⟨ρ.character,ir_of_simple ρ⟩
  have ht : ∑ g, u g * ρ.character g = 0 := by
    rw [← Equiv.sum_comp (Equiv.inv G) (fun g => u g * ρ.character g)]
    simpa only [Equiv.inv_apply,u,inv_inv,coeff,χ,i] using hz i
  have he : ∑ g, ρ.character g * ρ.character g⁻¹ = (Nat.card G : ℂ) := by
    simpa only [χ,i] using (show ∑ g, χ i g * χ i g⁻¹ = (Nat.card G : ℂ) by
      simpa using orth i i)
  change ρ.asAlgebraHom (∑ g, u g • MonoidAlgebra.of ℂ G g) = 0
  simp only [map_sum,map_smul,asAlgebraHom_of]
  rw [class_sum he (show central u from hu),ht,zero_div,zero_smul]

lemma separate {f : G → ℂ} (hf : central f) (hz : ∀ i, coeff f i = 0) :
    ∀ g, f g = 0 := by
  let u (g : G) := f g⁻¹
  have hu : central u := by
    intro g h
    unfold u
    rw [show (h*g*h⁻¹)⁻¹ = h*g⁻¹*h⁻¹ by group,hf]
  let a := ∑ g, u g • MonoidAlgebra.of ℂ G g
  have ha : a = 0 := by
    apply faithful_simples
    intro I hI
    exact @vanishing_operator G _ _ (RestrictScalars ℂ ℂ[G] I) _
      (RestrictScalars.module ℂ ℂ[G] I) (restricted_finite I)
      (ofModule (k := ℂ) (G := G) I)
      ((isSimpleModule_iff_irreducible_ofModule (k := ℂ) (G := G) I).mp hI) f hu hz
  intro g
  have hh := congrArg (fun b : ℂ[G] => b.coeff g⁻¹) ha
  simpa [a,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_smul,Finsupp.smul_apply,Finsupp.single_apply,u] using hh

end

section
variable {G : Type} [Group G] [Fintype G]

/-- Fourier inversion for conjugacy invariant functions. -/
lemma expansion {f : G → ℂ} (hc : central f) (g : G) :
    (Nat.card G : ℂ) * f g = ∑ i : Ir G, coeff f i * χ i g := by
  let u (x : G) := (Nat.card G : ℂ) * f x - ∑ i : Ir G, coeff f i * χ i x
  have hu : central u := by
    intro x y
    unfold u
    simp_rw [hc x y,invariant]
  apply sub_eq_zero.mp
  refine separate hu ?_ g
  intro j
  have hs : ∑ x, (∑ i : Ir G, coeff f i * χ i x) * χ j x⁻¹ =
      coeff f j * Nat.card G := by
    simp_rw [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,orth]
    simp
  change ∑ x, ((Nat.card G : ℂ) * f x - ∑ i : Ir G, coeff f i * χ i x) * χ j x⁻¹ = 0
  simp_rw [sub_mul,Finset.sum_sub_distrib,hs,mul_assoc,← Finset.mul_sum]
  rw [mul_comm,coeff,sub_self]

/-- The average of a conjugacy orbit is scalar in a simple representation. -/
lemma orbit_sum (i : Ir G) (g : G) :
    (∑ y : G, act i (y*g*y⁻¹)) =
      ((Nat.card G : ℂ) * χ i g / d i) • (1 : End ℂ (rep i)) := by
  let T := ∑ y : G, act i (y*g*y⁻¹)
  have hT (x : G) : T * act i x = act i x * T := by
    unfold T
    rw [Finset.sum_mul,Finset.mul_sum,← Equiv.sum_comp (Equiv.mulLeft x)
      (fun y => act i (y*g*y⁻¹) * act i x)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_mulLeft,← map_mul]
    congr 1
    group
  have ht : LinearMap.trace ℂ (rep i) T = (Nat.card G : ℂ) * χ i g := by
    have hl (w : G) : LinearMap.trace ℂ (rep i) (act i w) = χ i w := congrFun (char_act i) w
    simp only [T,map_sum,hl,invariant]
    simp
  have hh := schur (ir_orth i) T hT
  rw [ht] at hh
  exact hh

end

section
variable {G : Type} [Group G] [Fintype G]

def normalized (i : Ir G) (g : G) := χ i g / d i

lemma norm_one (i : Ir G) : normalized i 1 = 1 := by
  rw [normalized,ev_one,div_self (dne i)]

def res (N : Subgroup G) (i : Ir G) : Representation ℂ N (rep i) :=
  (act i).comp N.subtype

def mult (N : Subgroup G) (i j : Ir G) := finrank ℂ (IntertwiningMap (res N j) (res N i))

/-- An intertwiner for the restrictions also intertwines the averages
of the conjugates of every element of the normal subgroup. -/
lemma overlap {N : Subgroup G} (hn : N.Normal) {i j : Ir G} (h : mult N i j ≠ 0) :
    ∀ g ∈ N, normalized i g = normalized j g := by
  obtain ⟨F,hF⟩ := (finrank_pos_iff_exists_ne_zero (R := ℂ)
    (M := IntertwiningMap (res N j) (res N i))).mp (Nat.pos_of_ne_zero h)
  obtain ⟨v,hv⟩ : ∃ v, F v ≠ 0 := by
    by_contra! ht
    apply hF
    exact DFunLike.ext _ _ fun v => ht v
  intro g hg
  have he : (∑ y : G, act i (y*g*y⁻¹)) (F v) =
      F ((∑ y : G, act j (y*g*y⁻¹)) v) := by
    rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
    exact Finset.sum_congr rfl fun y _ => (F.isIntertwining (res N j) (res N i) ⟨_,hn.conj_mem g hg y⟩ v).symm
  rw [orbit_sum,orbit_sum,LinearMap.smul_apply,LinearMap.smul_apply,
    End.one_apply,End.one_apply,map_smul] at he
  have h' := smul_left_injective ℂ hv he
  simp only [mul_div_assoc] at h'
  exact mul_left_cancel₀ card_ne h'

omit [Fintype G] in
lemma mult_mono {N H : Subgroup G} (hle : N ≤ H) (i : Ir G) :
    mult H i i ≤ mult N i i := by
  let F : IntertwiningMap (res H i) (res H i) →ₗ[ℂ] IntertwiningMap (res N i) (res N i) :=
    { toFun := fun f => ⟨f.toLinearMap,fun n => f.isIntertwining' ⟨_,hle n.property⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearMap.finrank_le_finrank_of_injective (f := F)
    (fun a b h => by
      have hh := congrArg IntertwiningMap.toLinearMap h
      exact IntertwiningMap.ext hh)

end

section
variable {G : Type} [Group G] [Fintype G]

def cut (N : Subgroup G) (i : Ir G) (g : G) : ℂ :=
  if g ∈ N then normalized i g else 0

omit [Fintype G] in
lemma cut_central {N : Subgroup G} (hn : N.Normal) (i : Ir G) :
    central (cut N i) := by
  intro g h
  unfold cut normalized
  rw [invariant,hn.mem_comm_iff,inv_mul_cancel_left]

lemma cut_one (N : Subgroup G) (i : Ir G) : cut N i 1 = 1 := by
  rw [cut,if_pos N.one_mem,norm_one]

lemma cut_coeff (N : Subgroup G) (i j : Ir G) :
    coeff (cut N i) j = ∑ g : N, normalized i g * χ j (g.val)⁻¹ := by
  unfold coeff cut
  simp_rw [ite_mul,zero_mul,← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) (fun g => normalized i g * χ j g⁻¹)

lemma cut_mult (N : Subgroup G) (i j : Ir G) :
    coeff (cut N i) j * d i = (Nat.card N : ℂ) * mult N i j := by
  let : Invertible (Nat.card N : ℂ) := invertibleOfNonzero card_ne
  have hh := (res N j).card_inv_mul_sum_char_mul_char_eq_finrank (res N i)
  have hm := congrArg (fun c : ℂ => (Nat.card N : ℂ) * c) hh
  rw [mul_inv_cancel_left₀ card_ne] at hm
  rw [cut_coeff,Finset.sum_mul]
  refine Eq.trans ?_ hm
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_right_comm,normalized,div_mul_cancel₀ _ (dne _),← char_act,← char_act]
  rfl

def selfCoeff (N : Subgroup G) (i : Ir G) :=
  ∑ g : N, normalized i g * normalized i g.val⁻¹

def block (N : Subgroup G) (i : Ir G) : Finset (Ir G) :=
  Finset.univ.filter (fun j => ∀ g ∈ N, normalized i g = normalized j g)

lemma in_block {N : Subgroup G} {i j : Ir G} : j ∈ block N i ↔
    ∀ g ∈ N, normalized i g = normalized j g := by simp [block]

lemma coeff_in (N : Subgroup G) (i j : Ir G) (hj : j ∈ block N i) :
    coeff (cut N i) j = selfCoeff N i * d j := by
  rw [cut_coeff,selfCoeff,Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_assoc,(in_block.mp hj) _ (N.inv_mem g.property)]
  simp only [normalized,div_mul_cancel₀ _ (dne j)]

lemma coeff_out {N : Subgroup G} (hn : N.Normal) (i j : Ir G) (hj : j ∉ block N i) :
    coeff (cut N i) j = 0 := by
  have hz : mult N i j = 0 := by
    by_contra h
    exact hj (in_block.mpr (overlap hn h))
  apply mul_right_cancel₀ (dne i)
  rw [cut_mult,hz,Nat.cast_zero,mul_zero,zero_mul]

end

section
variable {G : Type} [Group G] [Fintype G]

def mass (N : Subgroup G) (i : Ir G) := ∑ j ∈ block N i, (d j)^2
def profile (N : Subgroup G) (i : Ir G) (g : G) := ∑ j ∈ block N i, (d j : ℂ) * χ j g

lemma self_mem (N : Subgroup G) (i : Ir G) : i ∈ block N i :=
  in_block.mpr fun _ _ => rfl

lemma block_eq {N : Subgroup G} {i j : Ir G} (hj : j ∈ block N i) :
    block N j = block N i := by
  ext k
  rw [in_block,in_block]
  exact ⟨fun h g hg => ((in_block.mp hj) g hg).trans (h g hg),
    fun h g hg => ((in_block.mp hj) g hg).symm.trans (h g hg)⟩

lemma decrease {N H : Subgroup G} (h : N ≤ H) (i : Ir G) : block H i ⊆ block N i :=
  fun _ h' => in_block.mpr fun g hg => in_block.mp h' g (h hg)

lemma mass_le {N H : Subgroup G} (h : N ≤ H) (i : Ir G) : mass H i ≤ mass N i :=
  Finset.sum_le_sum_of_subset (decrease h i)

lemma degree_square_le (N : Subgroup G) (i : Ir G) : (d i)^2 ≤ mass N i :=
  Finset.single_le_sum (f := fun j => (d j)^2) (fun _ _ => Nat.zero_le _) (self_mem N i)

lemma mass_pos (N : Subgroup G) (i : Ir G) : 0 < mass N i :=
  (pow_pos (dpos i) _).trans_le (degree_square_le N i)

lemma mass_ne (N : Subgroup G) (i : Ir G) : (mass N i : ℂ) ≠ 0 := by
  exact_mod_cast (mass_pos N i).ne'

lemma profile_one (N : Subgroup G) (i : Ir G) : profile N i 1 = mass N i := by
  simp [profile,mass,ev_one,sq]

lemma scaled {N : Subgroup G} (hn : N.Normal) (i : Ir G) (g : G) :
    (Nat.card G : ℂ) * cut N i g = selfCoeff N i * profile N i g := by
  rw [expansion (cut_central hn i),profile,Finset.mul_sum]
  apply Eq.trans (Finset.sum_subset (Finset.subset_univ (block N i)) _).symm
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [coeff_in _ _ _ hj,mul_assoc]
  · intro j _ hj
    rw [coeff_out hn i j hj,zero_mul]

lemma scale_value {N : Subgroup G} (hn : N.Normal) (i : Ir G) :
    (Nat.card G : ℂ) = selfCoeff N i * mass N i := by
  simpa only [cut_one,mul_one,profile_one] using scaled hn i 1

lemma profile_cut {N : Subgroup G} (hn : N.Normal) (i : Ir G) (g : G) :
    profile N i g = (mass N i : ℂ) * cut N i g := by
  have hn' : selfCoeff N i ≠ 0 := by
    intro h
    exact card_ne ((scale_value hn i).trans (by rw [h,zero_mul]))
  apply mul_left_cancel₀ hn'
  rw [← scaled hn i,← mul_assoc,← scale_value hn i]

end

section
variable {G : Type} [Group G] [Fintype G]

lemma mass_relation {N : Subgroup G} (hn : N.Normal) (i : Ir G) :
    mass N i * (Nat.card N * mult N i i) = Nat.card G * (d i)^2 := by
  have he : (mass N i : ℂ) * (↑(Nat.card N) * ↑(mult N i i)) =
      (Nat.card G : ℂ) * (d i : ℂ)^2 := by
    rw [← cut_mult,coeff_in N i i (self_mem _ _),scale_value hn i]
    ring
  exact_mod_cast he

lemma top_mass (i : Ir G) : mass ⊤ i = (d i)^2 := by
  have h : (block (⊤ : Subgroup G) i) = {i} := by
    ext j
    rw [Finset.mem_singleton]
    refine ⟨?_,fun h => h.symm ▸ self_mem _ _⟩
    intro hj
    by_contra h
    have he : ∑ g, normalized j g * χ i g⁻¹ = 0 := by
      simp_rw [normalized,div_mul_eq_mul_div,← Finset.sum_div]
      rw [orth,if_neg h,zero_div]
    have hu (g : G) : normalized j g = normalized i g := (in_block.mp hj g (Subgroup.mem_top _)).symm
    simp_rw [hu,normalized,div_mul_eq_mul_div,← Finset.sum_div,orth] at he
    rw [if_true] at he
    exact div_ne_zero (card_ne (G := G)) (dne i) he
  simp [mass,h]

lemma bot_mass (i : Ir G) : mass ⊥ i = Nat.card G := by
  have h0 (N : Subgroup G) (h : N = ⊥) : selfCoeff N i = 1 := by
    have he : ∀ g : N, (g : G) = 1 := fun g => Subgroup.mem_bot.mp (h ▸ g.property)
    unfold selfCoeff
    simp_rw [he,inv_one,norm_one,one_mul]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_eq_nat_card,h,Subgroup.card_bot,one_smul]
  have h : selfCoeff ⊥ i = 1 := h0 _ rfl
  have hh := scale_value (N := ⊥) inferInstance i
  rw [h,one_mul] at hh
  exact_mod_cast hh.symm

lemma mass_divides {N : Subgroup G} (hn : N.Normal) (i : Ir G) :
    mass N i ∣ Nat.card G ^ 3 := by
  have h : mass N i ∣ Nat.card G * (d i)^2 := ⟨_,(mass_relation hn i).symm⟩
  rw [show Nat.card G ^ 3 = Nat.card G * Nat.card G ^ 2 by ring]
  exact h.trans
    (mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd (degree_dvd i) 2))

end

section
variable {G : Type} [Group G] [Fintype G]

variable {p : ℕ} [Fact p.Prime]

lemma normal_line (hp : IsPGroup p G) [Nontrivial G] :
    ∃ L : Subgroup G, L.Normal ∧ Nat.card L = p := by
  have : Nontrivial (Subgroup.center G) := hp.center_nontrivial
  have hd : p ∣ Nat.card (Subgroup.center G) :=
    (hp.to_subgroup _).card_eq_or_dvd.resolve_left
      (ne_of_gt Finite.one_lt_card)
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hd
  let L := (Subgroup.zpowers x).map (Subgroup.center G).subtype
  refine ⟨L,⟨?_⟩,?_⟩
  · intro y hy g
    have he := Subgroup.mem_center_iff.mp (Subgroup.map_subtype_le (Subgroup.zpowers x) hy) g
    rwa [he,mul_inv_cancel_right]
  · unfold L
    rw [Subgroup.card_map_of_injective (Subgroup.center G).subtype_injective,
      Nat.card_zpowers,hx]

lemma normal_step (hp : IsPGroup p G) (N : Subgroup G) [N.Normal] (hne : N ≠ ⊤) :
    ∃ H : Subgroup G, H.Normal ∧ N < H ∧ Nat.card H = p * Nat.card N := by
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hne
  obtain ⟨L,hL,hl⟩ := normal_line (hp.to_quotient N)
  let H := L.comap (QuotientGroup.mk' N)
  have hle : N ≤ H := by
    intro n hn
    show QuotientGroup.mk' N n ∈ L
    have hh : n ∈ (QuotientGroup.mk' N).ker := by rwa [QuotientGroup.ker_mk']
    rw [MonoidHom.mem_ker.mp hh]
    exact L.one_mem
  have hh : H.index = L.index := L.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
  have he : Nat.card H = p * Nat.card N := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < L.index by rw [L.index_eq_card]; exact Nat.card_pos)
    calc
      Nat.card H * L.index = Nat.card G := by rw [← hh,H.card_mul_index]
      _ = p * Nat.card N * L.index := by
        rw [mul_right_comm,← hl,L.card_mul_index,← N.index_eq_card,N.index_mul_card]
  refine ⟨H,inferInstance,lt_of_le_of_ne hle ?_,he⟩
  intro h
  have hn : Nat.card N < Nat.card H := by
    rw [he]
    exact lt_mul_of_one_lt_left Nat.card_pos (Fact.out : p.Prime).one_lt
  exact hn.ne (congrArg (fun K : Subgroup G => Nat.card K) h)

end

section
variable {G : Type} [Group G] [Fintype G]

variable {p : ℕ} [Fact p.Prime] {N H : Subgroup G}

lemma dpow (hp : IsPGroup p G) (hn : N.Normal) (i : Ir G) : ∃ a : ℕ, mass N i = p^a := by
  obtain ⟨n,h⟩ := IsPGroup.iff_card.mp hp
  have hd := mass_divides hn i
  rw [h,← pow_mul] at hd
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
  exact ⟨k,hk⟩

lemma degree_square_dvd (hp : IsPGroup p G) (hn : N.Normal) (i : Ir G) :
    (d i)^2 ∣ mass N i := by
  obtain ⟨n,h⟩ := IsPGroup.iff_card.mp hp
  have hd := degree_dvd i
  rw [h] at hd
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
  obtain ⟨a,ha⟩ := dpow hp hn i
  have hl := degree_square_le N i
  rw [hk,← pow_mul,ha] at hl ⊢
  exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hl)

omit [Fact p.Prime] in
lemma mass_bound (hn : N.Normal) (hh : H.Normal) (le : N ≤ H)
    (size : Nat.card H = p * Nat.card N) (i : Ir G) : mass N i ≤ p * mass H i := by
  have hpos : 0 < Nat.card N * mult N i i := by
    have h : 0 < mass N i * (Nat.card N * mult N i i) := by
      rw [mass_relation hn i]
      exact Nat.mul_pos Nat.card_pos (pow_pos (dpos i) _)
    exact Nat.pos_of_ne_zero fun h' => by rw [h',mul_zero] at h; exact lt_irrefl 0 h
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [mass_relation hn i,← mass_relation hh i,size]
  calc
    _ ≤ mass H i * (p * Nat.card N * mult N i i) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (mult_mono le i))
    _ = _ := by ring

lemma mass_eq_or (hp : IsPGroup p G) (hn : N.Normal) (hh : H.Normal)
    (le : N ≤ H) (size : Nat.card H = p * Nat.card N) (i : Ir G) :
    mass N i = mass H i ∨ mass N i = p * mass H i := by
  obtain ⟨a,ha⟩ := dpow hp hn i
  obtain ⟨b,hb⟩ := dpow hp hh i
  have h₁ := mass_le le i
  have h₂ := mass_bound hn hh le size i
  have h := (Fact.out : p.Prime).one_lt
  rw [ha,hb,Nat.pow_le_pow_iff_right h] at h₁
  rw [ha,hb,← pow_succ',Nat.pow_le_pow_iff_right h] at h₂
  rw [ha,hb,← pow_succ']
  rcases (show a = b ∨ a = b + 1 by omega) with he | he
  · left; rw [he]
  · right; rw [he]

end

section
variable {G : Type} [Group G] [Fintype G]

variable {N H : Subgroup G}

lemma same_mass {i j : Ir G} (hj : j ∈ block N i) : mass N j = mass N i := by
  rw [mass,mass,block_eq hj]

lemma equal_block (le : N ≤ H) {i : Ir G} (e : mass N i = mass H i) :
    block H i = block N i := by
  refine Finset.Subset.antisymm (decrease le i) ?_
  intro j hj
  by_contra h
  have sub : insert j (block H i) ⊆ block N i := Finset.insert_subset hj (decrease le i)
  have hh := Finset.sum_le_sum_of_subset (f := fun x => (d x)^2) sub
  rw [Finset.sum_insert h] at hh
  change (d j)^2 + mass H i ≤ mass N i at hh
  rw [e] at hh
  exact (lt_add_of_pos_left _ (pow_pos (dpos j) 2)).not_ge hh

lemma equal_cut (hn : N.Normal) (hh : H.Normal) (le : N ≤ H)
    {i : Ir G} (e : mass N i = mass H i) (g : G) : cut H i g = cut N i g := by
  apply mul_left_cancel₀ (mass_ne H i)
  rw [← profile_cut hh,← e,← profile_cut hn,profile,profile,equal_block le e]

lemma vanish (hn : N.Normal) (hh : H.Normal) (le : N ≤ H)
    {i : Ir G} (e : mass N i = mass H i) (g : G) (hg : g ∈ H) (hg' : g ∉ N) :
    χ i g = 0 := by
  have h := equal_cut hn hh le e g
  rw [cut,if_pos hg,cut,if_neg hg',normalized] at h
  exact (div_eq_zero_iff.mp h).resolve_right (dne i)

lemma split_mass {p : ℕ} [Fact p.Prime] (hp : IsPGroup p G)
    (hn : N.Normal) (hh : H.Normal) (le : N ≤ H) (size : Nat.card H = p * Nat.card N)
    {i j : Ir G} (split : mass N i = p * mass H i) (hj : j ∈ block N i) :
    mass H j = mass H i := by
  have e := same_mass hj
  rcases mass_eq_or hp hn hh le size j with he | he
  · have hi : i ∈ block H j := by rw [equal_block le he,block_eq hj]; exact self_mem _ _
    have h : mass N i = mass H i := e.symm.trans (he.trans (same_mass hi).symm)
    exact ((lt_mul_of_one_lt_left (mass_pos H i) (Fact.out : p.Prime).one_lt).ne
      (h.symm.trans split)).elim
  · exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (he.symm.trans (e.trans split))

end

section
variable {G : Type} [Group G] [Fintype G]

variable {N H : Subgroup G}

def parts (N H : Subgroup G) (i : Ir G) := (block N i).image (block H)

def pick (i : Ir G) (B : Finset (Ir G)) : Ir G :=
  if h : B.Nonempty then h.choose else i

lemma pick_mem {i : Ir G} {B : Finset (Ir G)} (hb : B ∈ parts N H i) :
    pick i B ∈ B := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  have he : (block H j).Nonempty := ⟨_,self_mem _ _⟩
  rw [pick,dif_pos he]
  exact he.choose_spec

lemma pick_block (le : N ≤ H) {i : Ir G} {B : Finset (Ir G)} (hb : B ∈ parts N H i) :
    pick i B ∈ block N i ∧ block H (pick i B) = B := by
  have h := pick_mem hb
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  exact ⟨(block_eq hj) ▸ decrease le j h,block_eq h⟩

lemma fiber (le : N ≤ H) {i : Ir G} {B : Finset (Ir G)} (hb : B ∈ parts N H i) :
    (block N i).filter (fun j => block H j = B) = block H (pick i B) := by
  obtain ⟨hp,he⟩ := pick_block le hb
  ext k
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_,hk⟩
    rw [he,← hk]
    exact self_mem _ _
  · intro hk
    rw [← block_eq hp]
    exact ⟨decrease le _ hk,(block_eq hk).trans he⟩

lemma profile_sum (le : N ≤ H) (i : Ir G) (g : G) :
    ∑ B ∈ parts N H i, profile H (pick i B) g = profile N i g := by
  have ht : ∀ j ∈ block N i, block H j ∈ parts N H i :=
    fun _ hj => Finset.mem_image_of_mem _ hj
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to ht (fun j => (d j : ℂ) * χ j g))
  refine Finset.sum_congr rfl fun B hb => ?_
  rw [fiber le hb,profile]

lemma average {p : ℕ} [Fact p.Prime] (hp : IsPGroup p G)
    (hn : N.Normal) (hh : H.Normal) (le : N ≤ H) (size : Nat.card H = p * Nat.card N)
    {i : Ir G} (split : mass N i = p * mass H i) (g : G) :
    ∑ B ∈ parts N H i, cut H (pick i B) g = (p : ℂ) * cut N i g := by
  apply mul_left_cancel₀ (mass_ne H i)
  calc
    _ = ∑ B ∈ parts N H i, profile H (pick i B) g := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hb => ?_
      rw [profile_cut hh,split_mass hp hn hh le size split (pick_block le hb).1]
    _ = _ := by rw [profile_sum le,profile_cut hn,split,Nat.cast_mul]; ring

end

section
variable {G : Type} [Group G] [Fintype G]

/-- The scalar specifies the degree. Only values on the support of the fixed
character matter, so a lift may have arbitrary values at its zeros. -/
def LiftAt (N : Subgroup G) (t i : Ir G) (k : ℕ) : Prop :=
  ∃ β ∈ AddSubmonoid.closure (irrSet G), ∀ g, χ t g * β g = χ t g * (k : ℂ) * cut N i g

def Condition (N : Subgroup G) (t i : Ir G) (k : ℕ) : Prop :=
  mass N i * mass N t ∣ (k * d t)^2

lemma lift_top (t i : Ir G) (k : ℕ) (h : Condition ⊤ t i k) :
    LiftAt ⊤ t i k := by
  rw [Condition,top_mass,top_mass,mul_pow] at h
  have hd := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    ((Nat.mul_dvd_mul_iff_right (pow_pos (dpos t) 2)).mp h)
  obtain ⟨n,rfl⟩ := hd
  refine ⟨n • χ i,AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure i.property) n,?_⟩
  intro g
  rw [Pi.smul_apply,nsmul_eq_mul,Nat.cast_mul,cut,if_pos (Subgroup.mem_top g),normalized]
  field_simp [dne i]

variable {N H : Subgroup G} {t i : Ir G} {k : ℕ}

lemma lift_stable (hn : N.Normal) (hh : H.Normal) (le : N ≤ H)
    (e : mass N t = mass H t ∨ mass N i = mass H i) (l : LiftAt H t i k) :
    LiftAt N t i k := by
  obtain ⟨β,hb,h⟩ := l
  refine ⟨β,hb,fun g => ?_⟩
  rw [h]
  rcases e with ht | hi
  · by_cases hg : g ∈ N
    · rw [cut,if_pos (le hg),cut,if_pos hg]
    by_cases hg' : g ∈ H
    · rw [vanish hn hh le ht g hg' hg,zero_mul,zero_mul,zero_mul]
    · rw [cut,if_neg hg',cut,if_neg hg]
  · rw [equal_cut hn hh le hi]

variable {p : ℕ} [Fact p.Prime]

lemma lift_split (hp : IsPGroup p G) (hn : N.Normal) (hh : H.Normal)
    (le : N ≤ H) (size : Nat.card H = p * Nat.card N)
    (hi : mass N i = p * mass H i)
    (l : ∀ B ∈ parts N H i, LiftAt H t (pick i B) k) :
    LiftAt N t i (p * k) := by
  unfold LiftAt at l
  choose! β hb he using l
  refine ⟨∑ B ∈ parts N H i, β B,AddSubmonoid.sum_mem _ hb,fun g => ?_⟩
  rw [Finset.sum_apply,Finset.mul_sum]
  calc
    _ = ∑ B ∈ parts N H i, χ t g * (k : ℂ) * cut H (pick i B) g :=
      Finset.sum_congr rfl fun B h => he B h g
    _ = _ := by
      rw [← Finset.mul_sum,average hp hn hh le size hi,Nat.cast_mul]
      ring

end

section
variable {G : Type} [Group G] [Fintype G]

variable {p : ℕ} [Fact p.Prime] {N H : Subgroup G}

lemma lower_mass_dvd (hp : IsPGroup p G) (hn : N.Normal) (hh : H.Normal)
    (le : N ≤ H) (size : Nat.card H = p * Nat.card N) (i : Ir G) :
    mass H i ∣ mass N i := by
  rcases mass_eq_or hp hn hh le size i with h | h
  · rw [h]
  · rw [h]; exact dvd_mul_left _ _

lemma lower_condition (hp : IsPGroup p G) (hn : N.Normal) (hh : H.Normal)
    (le : N ≤ H) (size : Nat.card H = p * Nat.card N) {t i : Ir G} {k : ℕ}
    (h : Condition N t i k) : Condition H t i k :=
  (mul_dvd_mul (lower_mass_dvd hp hn hh le size i)
    (lower_mass_dvd hp hn hh le size t)).trans h

lemma split_condition (hp : IsPGroup p G) (hh : H.Normal)
    {t i : Ir G} {k : ℕ} (hi : mass N i = p * mass H i) (ht : mass N t = p * mass H t)
    (h : Condition N t i k) : ∃ m : ℕ, k = p * m ∧ Condition H t i m := by
  unfold Condition at h
  rw [hi,ht,mul_mul_mul_comm,← sq] at h
  have hd : p^2 * (d t)^2 ∣ (k * d t)^2 :=
    (mul_dvd_mul (dvd_refl _) ((degree_square_dvd hp hh t).trans (dvd_mul_left _ _))).trans h
  rw [mul_pow,Nat.mul_dvd_mul_iff_right (pow_pos (dpos t) 2),
    Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)] at hd
  obtain ⟨m,rfl⟩ := hd
  refine ⟨m,rfl,?_⟩
  rw [mul_assoc p m,mul_pow,Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : p.Prime).pos 2)] at h
  exact h

lemma lift_step (hp : IsPGroup p G) (hn : N.Normal) (hh : H.Normal)
    (le : N ≤ H) (size : Nat.card H = p * Nat.card N) (t : Ir G)
    (ih : ∀ i k, Condition H t i k → LiftAt H t i k) (i : Ir G) (k : ℕ)
    (h : Condition N t i k) : LiftAt N t i k := by
  have hl := ih i k (lower_condition hp hn hh le size h)
  rcases mass_eq_or hp hn hh le size t with ht | ht
  · exact lift_stable hn hh le (Or.inl ht) hl
  rcases mass_eq_or hp hn hh le size i with hi | hi
  · exact lift_stable hn hh le (Or.inr hi) hl
  obtain ⟨m,rfl,hc⟩ := split_condition hp hh hi ht h
  apply lift_split hp hn hh le size hi
  intro B hb
  apply ih
  rw [Condition,split_mass hp hn hh le size hi (pick_block le hb).1]
  exact hc

theorem all_lift (hp : IsPGroup p G) (t : Ir G) (N : Subgroup G) (hn : N.Normal)
    (i : Ir G) (k : ℕ) (h : Condition N t i k) : LiftAt N t i k := by
  generalize he : Nat.card G - Nat.card N = n
  induction n using Nat.strong_induction_on generalizing N i k with
  | h n ih =>
    by_cases ht : N = ⊤
    · subst N
      exact lift_top t i k h
    obtain ⟨H,hh,hl,hs⟩ := normal_step hp N ht
    apply lift_step hp hn hh hl.le hs t _ i k h
    intro j m h'
    have hlt : Nat.card N < Nat.card H := by
      rw [hs]
      exact lt_mul_of_one_lt_left Nat.card_pos (Fact.out : p.Prime).one_lt
    have hu := H.card_le_card_group
    exact ih (Nat.card G - Nat.card H) (by omega) H hh j m h' rfl

end

section
variable {G : Type} [Group G] [Fintype G]

variable {p : ℕ} [Fact p.Prime]

/-- A genuine character suffices. -/
theorem complement (hp : IsPGroup p G) (t : Ir G) :
    ∃ β ∈ AddSubmonoid.closure (irrSet G),
      ∀ g, χ t g * β g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  obtain ⟨k,hk⟩ := degree_dvd t
  have hc : Condition ⊥ t t k := by rw [Condition,bot_mass,mul_comm k,← hk,sq]
  obtain ⟨β,hb,he⟩ := all_lift hp t ⊥ inferInstance t k hc
  refine ⟨β,hb,fun g => ?_⟩
  rw [he]
  by_cases hg : g = 1
  · subst g
    rw [if_pos rfl,ev_one,cut_one,mul_one,Fintype.card_eq_nat_card,hk,Nat.cast_mul]
  · rw [cut,if_neg (mt Subgroup.mem_bot.mp hg),if_neg hg,mul_zero]

end

end
end RegularComplement

theorem OMA.solution : type_of% @OMA.S_mo_315780.main := by
  intro p G _ _ hp hG V hV
  have : Fact p.Prime := ⟨hp⟩
  let t : RegularComplement.Ir G := ⟨V.character,V,hV,rfl⟩
  obtain ⟨β,hb,he⟩ := RegularComplement.complement hG t
  have hl : AddSubmonoid.closure (RegularComplement.irrSet G) ≤
      (AddSubgroup.closure (RegularComplement.irrSet G)).toAddSubmonoid :=
    AddSubmonoid.closure_le.mpr AddSubgroup.subset_closure
  exact ⟨β,hl hb,he⟩
