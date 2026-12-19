import OMAStatements.S_mo_495803

open MonoidAlgebra
open scoped BigOperators

universe u

private abbrev GroupAlgebra (G : Type u) := MonoidAlgebra ℂ G

private abbrev RepSpace (G : Type u) [Group G]
    (J : Submodule (GroupAlgebra G) (GroupAlgebra G)) :=
  RestrictScalars ℂ (GroupAlgebra G) J

private noncomputable def characterSum {G : Type u} [Group G] (g : G) (ω : ℂ) :
    GroupAlgebra G :=
  ∑ i ∈ Finset.range (orderOf g), single (g ^ i) (ω ^ i)

private theorem coefficient_power {G : Type u} [Group G] (g : G) (ω : ℂ)
    {i : ℕ} (hi : i < orderOf g) :
    (characterSum g ω).coeff (g ^ i) = ω ^ i := by
  classical
  rw [characterSum, coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    have hp : g ^ j ≠ g ^ i := fun h => hji
      (pow_injOn_Iio_orderOf (Finset.mem_range.mp hj) hi h)
    simp [hp]
  · intro hn
    exact (hn (Finset.mem_range.mpr hi)).elim

private theorem coefficient_off {G : Type u} [Group G] (g x : G) (ω : ℂ)
    (hx : x ∉ Subgroup.zpowers g) :
    (characterSum g ω).coeff x = 0 := by
  classical
  rw [characterSum, coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi : g ^ i ≠ x := fun h => hx (h ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers g) i)
  simp [hi]

private theorem characterSum_fixed {G : Type u} [Group G] [Finite G]
    (g : G) {ω : ℂ} (hω : IsPrimitiveRoot ω (orderOf g)) :
    (ω • of ℂ G g) * characterSum g ω = characterSum g ω := by
  have hterm (i : ℕ) :
      (ω • of ℂ G g) * single (g ^ i) (ω ^ i) =
        (single (g ^ (i+1)) (ω ^ (i+1)) : GroupAlgebra G) := by
    change (ω • (single g 1 : GroupAlgebra G)) * _ = _
    rw [smul_mul_assoc, single_mul_single, one_mul, smul_single, smul_eq_mul,
      pow_succ' g, pow_succ' ω]
  simp_rw [characterSum, Finset.mul_sum, hterm]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos g).ne'
  rw [hm, Finset.sum_range_succ (f := fun i => single (g ^ (i+1)) (ω ^ (i+1))),
    Finset.sum_range_succ' (f := fun i => single (g ^ i) (ω ^ i))]
  have hg₁ := pow_orderOf_eq_one g
  have hω₁ := hω.pow_eq_one
  rw [hm] at hg₁ hω₁
  simp [hg₁, hω₁, add_comm]

private theorem simple_detect {G : Type u} [Group G] [Finite G]
    [NeZero (Nat.card G : ℂ)] {c : GroupAlgebra G} (hc : c ≠ 0) :
    ∃ J : Submodule (GroupAlgebra G) (GroupAlgebra G),
      IsSimpleModule (GroupAlgebra G) J ∧ ∃ y ∈ J, c * y ≠ 0 := by
  let A := GroupAlgebra G
  let S := {J : Submodule A A | IsSimpleModule A J}
  have htop : (⨆ J : S, J.val) = ⊤ := by
    rw [← sSup_eq_iSup']
    exact IsSemisimpleModule.sSup_simples_eq_top A A
  have hmem : (1 : A) ∈ ⨆ J : S, J.val := by rw [htop]; trivial
  by_contra! h
  have hz := Submodule.iSup_induction (fun J : S => J.val)
    (motive := fun y : A => c * y = 0) hmem
    (fun J y hy => h J.val J.property y hy) (by simp)
    (by intro y z hy hz; simp [mul_add, hy, hz])
  exact hc (by simpa using hz)

private theorem positive_dimension {V : Type u} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] {v : V} (hv : v ≠ 0) : 0 < Module.finrank ℂ V :=
  Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v, hv⟩

theorem OMA.solution : type_of% @OMA.S_mo_495803.main := by
  classical
  intro G _ _ _ g hH
  let A := GroupAlgebra G
  let : Fintype G := Fintype.ofFinite G
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := G)).ne'⟩
  let ω := Complex.exp (2 * Real.pi * Complex.I / (orderOf g : ℂ))
  have hω : IsPrimitiveRoot ω (orderOf g) := Complex.isPrimitiveRoot_exp _ (orderOf_pos g).ne'
  let e := characterSum g ω
  obtain ⟨h,hh⟩ : ∃ h : G, h * g * h⁻¹ ∉ Subgroup.zpowers g := by
    by_contra! hn
    apply hH
    constructor
    rintro x ⟨j,rfl⟩ k
    rw [← conj_zpow]
    exact (Subgroup.zpowers g).zpow_mem (hn k) j
  have hgne : g ≠ 1 := by
    rintro rfl
    simp at hh
  have hn₁ : 1 < orderOf g := by
    have hn := orderOf_pos g
    by_contra! hle
    exact hgne (orderOf_eq_one_iff.mp (by omega))
  have hnonzero : e.coeff g ≠ 0 := by
    have hx : e.coeff g = ω := by simpa only [pow_one] using coefficient_power g ω hn₁
    rw [hx]
    exact hω.ne_zero (orderOf_pos g).ne'
  let t : A := of ℂ G h
  have hcomm : t * e - e * t ≠ 0 := by
    intro heq
    have he := congrArg (fun r : A => r.coeff (h*g)) (sub_eq_zero.mp heq)
    change (single h 1 * e).coeff (h*g) = (e * single h 1).coeff (h*g) at he
    simp only [coeff_single_mul_apply, coeff_mul_single_apply, inv_mul_cancel_left,
      one_mul, mul_one] at he
    exact hnonzero (he.trans (coefficient_off g _ ω hh))
  obtain ⟨J, hsimple, y, hyJ, hy⟩ := simple_detect hcomm
  let spaceModule := RestrictScalars.module ℂ (GroupAlgebra G) J
  let ρ : Representation ℂ G (RepSpace G J) := Representation.ofModule J
  let incl : (RepSpace G J) →ₗ[ℂ] A :=
    { toFun := fun x => (show J from x).val
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        change algebraMap ℂ A c * (show J from x).val = c • (show J from x).val
        rw [Algebra.smul_def] }
  have hincl : Function.Injective incl := fun _ _ he => Subtype.ext he
  have finiteSpace : Module.Finite ℂ (RepSpace G J) := Module.Finite.of_injective incl hincl
  have hρ := (Representation.isSimpleModule_iff_irreducible_ofModule
    (k := ℂ) (G := G) J).mp hsimple
  let v : (RepSpace G J) := (⟨y,hyJ⟩ : J)
  have hv : v ≠ 0 := by
    intro hz
    have : y = 0 := congrArg incl hz
    exact hy (by simp [this])
  have hvpos : 0 < Module.finrank ℂ (RepSpace G J) :=
    @positive_dimension (RepSpace G J) _ spaceModule finiteSpace v hv
  have hdim : 2 ≤ Module.finrank ℂ (RepSpace G J) := by
    by_contra! hlt
    have h₁ : Module.finrank ℂ (RepSpace G J) = 1 := by omega
    let w₁ : (RepSpace G J) := (⟨e * y, J.smul_mem e hyJ⟩ : J)
    let w₂ : (RepSpace G J) := (⟨t * y, J.smul_mem t hyJ⟩ : J)
    obtain ⟨a,ha⟩ := @exists_smul_eq_of_finrank_eq_one ℂ (RepSpace G J) _ _ spaceModule h₁ v hv w₁
    obtain ⟨b,hb⟩ := @exists_smul_eq_of_finrank_eq_one ℂ (RepSpace G J) _ _ spaceModule h₁ v hv w₂
    have hₐ := congrArg incl ha
    have hᵦ := congrArg incl hb
    rw [map_smul] at hₐ hᵦ
    change a • y = e*y at hₐ
    change b • y = t*y at hᵦ
    apply hy
    rw [sub_mul, mul_assoc, mul_assoc, ← hₐ, ← hᵦ,
      mul_smul_comm, mul_smul_comm, ← hₐ, ← hᵦ, smul_smul, smul_smul, mul_comm a b, sub_self]
  have hwitness : ∃ z ∈ J, e * z ≠ 0 := by
    by_contra! hzero
    apply hy
    rw [sub_mul, mul_assoc, mul_assoc, hzero y hyJ, mul_zero,
      hzero (t*y) (J.smul_mem t hyJ), sub_self]
  obtain ⟨z,hzJ,hz⟩ := hwitness
  have hpow (i : ℕ) : (ω • of ℂ G g)^i * e = e := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_assoc, ih]; exact characterSum_fixed g hω
  refine ⟨RepSpace G J, _, _, finiteSpace, ρ, hρ, hdim, ?_⟩
  intro x hx hkernel
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hx)
  let w : (RepSpace G J) := (⟨e*z, J.smul_mem e hzJ⟩ : J)
  have hfix : (of ℂ G (g^i)) * (e*z) = e*z := by
    have h := congrArg (fun f : (RepSpace G J) →ₗ[ℂ] (RepSpace G J) => incl (f w)) hkernel
    exact h
  have hs := congrArg (fun q : A => q*z) (hpow i)
  rw [smul_pow, ← map_pow, smul_mul_assoc, smul_mul_assoc, mul_assoc, hfix] at hs
  have hone : ω^i = 1 := smul_left_injective ℂ hz (by simpa using hs)
  have hdvd := (hω.pow_eq_one_iff_dvd i).mp hone
  have hi0 := Nat.eq_zero_of_dvd_of_lt hdvd (Finset.mem_range.mp hi)
  subst i
  simp
