import OMAStatements.S_mo_317033
import Mathlib

namespace OMA.Pf_mo_317033

open OMA.S_mo_317033 Matrix

/-! ### Part 1: Laurent series over `F_3` -/

/-- The uniformiser `X` of `F_3((X))`. -/
noncomputable def X : kE := HahnSeries.single (1 : ℤ) (1 : ZMod 3)

lemma sq_coeff (x : kE) (hx : x ≠ 0) :
    ∃ (m : ℤ) (c : ZMod 3), c ≠ 0 ∧ (x * x).coeff (m + m) = c * c ∧
      ∀ i : ℤ, i < m + m → (x * x).coeff i = 0 := by
  have hc : x.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hx
  have hcc : x.leadingCoeff * x.leadingCoeff ≠ 0 := mul_ne_zero hc hc
  refine ⟨x.order, x.leadingCoeff, hc, HahnSeries.coeff_mul_order_add_order x x, ?_⟩
  intro i hi
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul_of_ne_zero hcc]
  exact hi

lemma X_mul_coeff (y : kE) (i : ℤ) : (X * y).coeff (i + 1) = y.coeff i := by
  unfold X
  rw [HahnSeries.coeff_single_mul_add, one_mul]

lemma X_mul_coeff' (y : kE) (i : ℤ) : (X * y).coeff i = y.coeff (i - 1) := by
  have := X_mul_coeff y (i - 1)
  rwa [sub_add_cancel] at this

lemma neg_one_coeff (i : ℤ) : (-1 : kE).coeff i = if i = 0 then -1 else 0 := by
  rw [HahnSeries.coeff_neg, HahnSeries.coeff_one]
  split_ifs <;> simp

lemma zmod3_sq (c : ZMod 3) : c * c ≠ -1 := by
  revert c; decide

lemma X_ne_zero : X ≠ 0 := by
  unfold X
  simp

/-- `-1` is not a norm from `F_3((X))(√X)`. -/
lemma no_norm (a b : kE) : a * a - X * (b * b) ≠ -1 := by
  intro h
  have hcoef : ∀ i : ℤ, (a * a).coeff i - (b * b).coeff (i - 1) = if i = 0 then -1 else 0 := by
    intro i
    rw [← neg_one_coeff, ← h, HahnSeries.coeff_sub, X_mul_coeff']
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have := hcoef 0
      simp [ha, hb] at this
    · obtain ⟨n, d, hd, hd1, hd2⟩ := sq_coeff b hb
      have := hcoef (n + n + 1)
      have hne : n + n + 1 ≠ 0 := by omega
      rw [if_neg hne, add_sub_cancel_right, hd1] at this
      simp [ha] at this
      exact hd this
  · obtain ⟨m, c, hc, hc1, hc2⟩ := sq_coeff a ha
    by_cases hb : b = 0
    · have := hcoef (m + m)
      rw [hc1] at this
      simp only [hb, mul_zero, HahnSeries.coeff_zero, sub_zero] at this
      split_ifs at this
      · exact zmod3_sq c this
      · exact hc (mul_self_eq_zero.mp this)
    · obtain ⟨n, d, hd, hd1, hd2⟩ := sq_coeff b hb
      rcases lt_or_gt_of_ne (show m + m ≠ n + n + 1 by omega) with hlt | hgt
      · have := hcoef (m + m)
        rw [hc1, hd2 _ (by omega), sub_zero] at this
        split_ifs at this
        · exact zmod3_sq c this
        · exact hc (mul_self_eq_zero.mp this)
      · have := hcoef (n + n + 1)
        have hne : n + n + 1 ≠ 0 := by omega
        rw [if_neg hne, add_sub_cancel_right, hd1, hc2 _ hgt, zero_sub, neg_eq_zero] at this
        exact hd (mul_self_eq_zero.mp this)

/-- `X` is not a square in `F_3((X))`. -/
lemma X_not_sq (a : kE) : a * a ≠ X := by
  intro h
  have h1 : a * a - X * ((1 : kE) * 1) = 0 := by rw [h]; ring
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact X_ne_zero h.symm
  obtain ⟨m, c, hc, hc1, hc2⟩ := sq_coeff a ha
  have e1 : (a * a).coeff 1 = 1 := by
    rw [h]; unfold X; simp
  have e2 : ∀ i : ℤ, i ≠ 1 → (a * a).coeff i = 0 := by
    intro i hi
    rw [h]; unfold X
    exact HahnSeries.coeff_single_of_ne hi
  have : m + m = 1 := by
    by_contra hne
    have := e2 _ hne
    rw [hc1] at this
    exact hc (mul_self_eq_zero.mp this)
  omega

/-! ### Part 2: the matrices `J` and `-1` in `GL_2(F_3)` -/

/-- `GL_2(F_3)`. -/
abbrev GL2 : Type := Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)

/-- The matrix `J = [[0, 1], [-1, 0]]`, of order four. -/
def J : GL2 :=
  ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], by decide, by decide⟩

/-- `Z = J * J`, which is the scalar matrix `-1`. -/
def Z : GL2 := J * J

lemma Z_val : (Z : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![-1, 0; 0, -1] := by
  unfold Z J
  decide

lemma Z_mul_Z : Z * Z = 1 := by
  apply Units.ext
  rw [Units.val_mul, Z_val]
  decide

lemma Z_ne_one : Z ≠ 1 := by
  intro h
  have := congrArg (fun g : GL2 => (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0) h
  simp only [Z_val] at this
  revert this
  decide

lemma units_zmod3 (u : (ZMod 3)ˣ) : u = 1 ∨ u = -1 := by
  revert u; decide

lemma scalar_neg_one : Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : (ZMod 3)ˣ) = Z := by
  apply Units.ext
  rw [Z_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.scalar]

lemma center_cases (z : GL2) (hz : z ∈ Subgroup.center GL2) : z = 1 ∨ z = Z := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨u, rfl⟩ := hz
  rcases units_zmod3 u with rfl | rfl
  · left; exact map_one _
  · right; exact scalar_neg_one

lemma Z_mem_center : Z ∈ Subgroup.center GL2 := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨-1, scalar_neg_one⟩

lemma J_not_mem_center : J ∉ Subgroup.center GL2 := by
  intro h
  have h1 : J = 1 := by
    rcases center_cases J h with h | h
    · exact h
    · have : J * J = J * 1 := by rw [mul_one]; exact h.symm
      exact (mul_left_cancel this)
  have := congrArg (fun g : GL2 => (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1) h1
  revert this
  unfold J
  decide

lemma JZ_sq : J * Z * (J * Z) = Z := by
  have : J * Z * (J * Z) = Z * (Z * Z) := by unfold Z; group
  rw [this, Z_mul_Z, mul_one]

/-! ### Part 3: Galois theory of `F_3((X))` -/

/-- The separable closure of `k_E`. -/
abbrev Ω : Type := SeparableClosure kE

/-- The image of `X` in the separable closure. -/
noncomputable def XΩ : Ω := algebraMap kE Ω X

lemma three_eq_zero : (3 : Ω) = 0 := by
  have h : (3 : kE) = 0 := by
    have h3 : (3 : ZMod 3) = 0 := by decide
    have : (3 : kE) = algebraMap (ZMod 3) kE 3 := (map_ofNat (algebraMap (ZMod 3) kE) 3).symm
    rw [this, h3, map_zero]
  have : (3 : Ω) = algebraMap kE Ω 3 := (map_ofNat (algebraMap kE Ω) 3).symm
  rw [this, h, map_zero]

lemma two_ne_zero_Ω : (2 : Ω) ≠ 0 := by
  intro h
  have : (1 : Ω) = 0 := by linear_combination three_eq_zero - h
  exact one_ne_zero this

lemma XΩ_ne_zero : XΩ ≠ 0 := by
  unfold XΩ
  intro h
  rw [← map_zero (algebraMap kE Ω)] at h
  exact X_ne_zero ((algebraMap kE Ω).injective h)

lemma gal_XΩ (g : G) : g XΩ = XΩ := g.commutes X

section fixed_root

variable (s : Ω) (hs : s * s = XΩ)
include hs

lemma s_ne_zero : s ≠ 0 := by
  rintro rfl
  rw [mul_zero] at hs
  exact XΩ_ne_zero hs.symm

lemma neg_s_ne : -s ≠ s := by
  intro h
  have : (2 : Ω) * s = 0 := by linear_combination -h
  rcases mul_eq_zero.mp this with h | h
  · exact two_ne_zero_Ω h
  · exact s_ne_zero s hs h

lemma gal_s (g : G) : g s = s ∨ g s = -s := by
  have h : g s * g s = s * s := by rw [← map_mul, hs, gal_XΩ]
  have : (g s - s) * (g s + s) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · left; exact sub_eq_zero.mp h
  · right; exact eq_neg_of_add_eq_zero_left h

lemma exists_sigma : ∃ σ : G, σ s = -s := by
  by_contra hcon
  push Not at hcon
  have hfix : ∀ g : G, g s = s := fun g => (gal_s s hs g).resolve_right (hcon g)
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed s).mpr hfix
  have : algebraMap kE Ω (a * a) = algebraMap kE Ω X := by
    rw [map_mul, ha, hs]; rfl
  exact X_not_sq a ((algebraMap kE Ω).injective this)

/-- The heart of the argument: a lift would produce a cyclic quartic extension containing
`k_E(√X)`, hence an element of norm `-1`, which does not exist. -/
theorem no_lift (ψ : G →* GL2) (hopen : IsOpen (ψ.ker : Set G))
    (h1 : ∀ g : G, g s = s → ψ g ∈ Subgroup.center GL2)
    (h2 : ∀ g : G, g s = -s → ∃ z ∈ Subgroup.center GL2, ψ g = J * z) : False := by
  have hs0 : s ≠ 0 := s_ne_zero s hs
  obtain ⟨σ, hσ⟩ := exists_sigma s hs
  obtain ⟨z, hz, hψσ⟩ := h2 σ hσ
  -- the square of `σ` is sent to `-1`
  have hψh0 : ψ (σ * σ) = Z := by
    rw [map_mul, hψσ]
    rcases center_cases z hz with rfl | rfl
    · rw [mul_one]; rfl
    · exact JZ_sq
  obtain ⟨h0, hh0⟩ : ∃ h0 : G, h0 = σ * σ := ⟨_, rfl⟩
  rw [← hh0] at hψh0
  have hσσ : ∀ x : Ω, σ (σ x) = h0 x := by
    intro x; rw [hh0]; rfl
  -- an element fixed by the kernel of `ψ` and moved by `h0`
  have hNclosed : IsClosed (ψ.ker : Set G) := ψ.ker.isClosed_of_isOpen hopen
  have hfix := InfiniteGalois.fixingSubgroup_fixedField (⟨ψ.ker, hNclosed⟩ : ClosedSubgroup G)
  have hh0N : h0 ∉ ψ.ker := by
    rw [MonoidHom.mem_ker, hψh0]; exact Z_ne_one
  have hθ : ∃ θ : Ω, (∀ n : G, ψ n = 1 → n θ = θ) ∧ h0 θ ≠ θ := by
    by_contra hcon
    push Not at hcon
    apply hh0N
    have hmem : h0 ∈ (IntermediateField.fixedField ψ.ker).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro θ hθ
      rw [IntermediateField.mem_fixedField_iff] at hθ
      exact hcon θ (fun n hn => hθ n (MonoidHom.mem_ker.mpr hn))
    rw [hfix] at hmem
    exact hmem
  obtain ⟨θ, hθN, hθ0⟩ := hθ
  obtain ⟨t, ht⟩ : ∃ t : Ω, t = θ - h0 θ := ⟨_, rfl⟩
  have ht0 : t ≠ 0 := by rw [ht]; exact sub_ne_zero.mpr (Ne.symm hθ0)
  have hN_h0θ : ∀ n : G, ψ n = 1 → n (h0 θ) = h0 θ := by
    intro n hn
    have e : n * h0 = h0 * (h0⁻¹ * n * h0) := by group
    have hc : ψ (h0⁻¹ * n * h0) = 1 := by
      rw [map_mul, map_mul, hn, mul_one, map_inv, inv_mul_cancel]
    have e' := congrArg (fun f : G => f θ) e
    simp only [AlgEquiv.mul_apply] at e'
    have hc' := hθN _ hc
    simp only [AlgEquiv.mul_apply] at hc'
    rw [e', hc']
  have ht1 : ∀ n : G, ψ n = 1 → n t = t := by
    intro n hn
    rw [ht, map_sub, hθN n hn, hN_h0θ n hn]
  have h0h0 : h0 (h0 θ) = θ := by
    have := hθN (h0 * h0) (by rw [map_mul, hψh0, Z_mul_Z])
    simpa only [AlgEquiv.mul_apply] using this
  have h0t : h0 t = -t := by
    rw [ht, map_sub, h0h0]; ring
  have htZ : ∀ h : G, ψ h = Z → h t = -t := by
    intro h hh
    have e : h = h0 * (h0⁻¹ * h) := by group
    have hn : ψ (h0⁻¹ * h) = 1 := by
      rw [map_mul, map_inv, hψh0, hh, inv_mul_cancel]
    have e' := congrArg (fun f : G => f t) e
    simp only [AlgEquiv.mul_apply] at e'
    have hn' := ht1 _ hn
    simp only [AlgEquiv.mul_apply] at hn'
    rw [e', hn', h0t]
  -- the character of the stabiliser of `s` is invariant under conjugation by `σ`
  have hconj : ∀ h : G, h s = s →
      (h t = t ∧ h (σ t) = σ t) ∨ (h t = -t ∧ h (σ t) = -σ t) := by
    intro h hh
    have hzc := h1 h hh
    have e : h * σ = σ * (σ⁻¹ * h * σ) := by group
    have hψc : ψ (σ⁻¹ * h * σ) = ψ h := by
      rw [map_mul, map_mul, map_inv, mul_assoc]
      have := Subgroup.mem_center_iff.mp hzc (ψ σ)
      rw [← this, ← mul_assoc, inv_mul_cancel, one_mul]
    have e' := congrArg (fun f : G => f t) e
    simp only [AlgEquiv.mul_apply] at e'
    rcases center_cases _ hzc with h1' | hZ
    · left
      refine ⟨ht1 h h1', ?_⟩
      have hc' := ht1 _ (hψc.trans h1')
      simp only [AlgEquiv.mul_apply] at hc'
      rw [e', hc']
    · right
      refine ⟨htZ h hZ, ?_⟩
      have hc' := htZ _ (hψc.trans hZ)
      simp only [AlgEquiv.mul_apply] at hc'
      rw [e', hc', map_neg]
  have hσt0 : σ t ≠ 0 := by
    intro h
    rw [← map_zero σ] at h
    exact ht0 (σ.injective h)
  obtain ⟨γ, hγ⟩ : ∃ γ : Ω, γ = σ t / t := ⟨_, rfl⟩
  have hγH : ∀ h : G, h s = s → h γ = γ := by
    intro h hh
    rw [hγ, map_div₀]
    rcases hconj h hh with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b, neg_div_neg_eq]
  have hσγ : σ γ = -t / σ t := by
    rw [hγ, map_div₀, hσσ, h0t]
  have hprod : γ * σ γ = -1 := by
    rw [hσγ, hγ]
    field_simp
  have hinv : σ⁻¹ (-s) = s := by
    have : (σ⁻¹ * σ) s = s := by rw [inv_mul_cancel]; rfl
    simpa only [AlgEquiv.mul_apply, hσ] using this
  have hall : ∀ g : G, (g γ = γ ∧ g (σ γ) = σ γ ∧ g s = s) ∨
      (g γ = σ γ ∧ g (σ γ) = γ ∧ g s = -s) := by
    intro g
    rcases gal_s s hs g with hg | hg
    · left
      refine ⟨hγH g hg, ?_, hg⟩
      have e : g * σ = σ * (σ⁻¹ * g * σ) := by group
      have hc : (σ⁻¹ * g * σ) s = s := by
        simp only [AlgEquiv.mul_apply]
        rw [hσ, map_neg, hg, hinv]
      have e' := congrArg (fun f : G => f γ) e
      simp only [AlgEquiv.mul_apply] at e'
      have hc' := hγH _ hc; simp only [AlgEquiv.mul_apply] at hc'; rw [e', hc']
    · right
      refine ⟨?_, ?_, hg⟩
      · have e : g = σ * (σ⁻¹ * g) := by group
        have hc : (σ⁻¹ * g) s = s := by
          simp only [AlgEquiv.mul_apply]
          rw [hg, hinv]
        have e' := congrArg (fun f : G => f γ) e
        simp only [AlgEquiv.mul_apply] at e'
        have hc' := hγH _ hc; simp only [AlgEquiv.mul_apply] at hc'; rw [e', hc']
      · have hc : (g * σ) s = s := by
          simp only [AlgEquiv.mul_apply]
          rw [hσ, map_neg, hg, neg_neg]
        have := hγH _ hc
        simpa only [AlgEquiv.mul_apply] using this
  -- trace-like and anti-trace-like combinations descend to `k_E`
  have hp : ∀ g : G, g (γ + σ γ) = γ + σ γ := by
    intro g
    rcases hall g with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [map_add, a, b]
    · rw [map_add, a, b, add_comm]
  have hm : ∀ g : G, g ((γ - σ γ) / s) = (γ - σ γ) / s := by
    intro g
    rcases hall g with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [map_div₀, map_sub, a, b, c]
    · rw [map_div₀, map_sub, a, b, c]
      field_simp
      ring
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hp
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hm
  obtain ⟨m, hmdef⟩ : ∃ m : Ω, m = (γ - σ γ) / s := ⟨_, rfl⟩
  rw [← hmdef] at hb
  have hms : m * s = γ - σ γ := by rw [hmdef]; exact div_mul_cancel₀ _ hs0
  have key : (γ + σ γ) * (γ + σ γ) - XΩ * (m * m) = -1 := by
    rw [← hs]
    linear_combination 4 * hprod - three_eq_zero - (m * s + (γ - σ γ)) * hms
  have hfin : algebraMap kE Ω (a * a - X * (b * b)) = algebraMap kE Ω (-1) := by
    rw [map_sub, map_mul, map_mul, map_mul, ha, hb, map_neg, map_one]
    exact key
  exact no_norm a b ((algebraMap kE Ω).injective hfin)

end fixed_root

end OMA.Pf_mo_317033

open OMA.S_mo_317033 OMA.Pf_mo_317033 in
open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_317033.main := by
  have : NeZero (2 : Ω) := ⟨two_ne_zero_Ω⟩
  obtain ⟨s, hs'⟩ := IsSepClosed.exists_eq_mul_self XΩ
  have hs : s * s = XΩ := hs'.symm
  have hJJ : Matrix.ProjGenLinGroup.mk J * Matrix.ProjGenLinGroup.mk J = 1 := by
    rw [← map_mul]
    exact Matrix.ProjGenLinGroup.mk_eq_one.mpr Z_mem_center
  have hJ1 : Matrix.ProjGenLinGroup.mk J ≠ 1 := fun h =>
    J_not_mem_center (Matrix.ProjGenLinGroup.mk_eq_one.mp h)
  have hneg : -s ≠ s := neg_s_ne s hs
  let φ : G →* Matrix.ProjGenLinGroup (Fin 2) (ZMod 3) :=
    { toFun := fun g => if g s = s then 1 else Matrix.ProjGenLinGroup.mk J
      map_one' := by simp
      map_mul' := by
        intro g h
        simp only [AlgEquiv.mul_apply]
        rcases gal_s s hs h with hh | hh <;> rcases gal_s s hs g with hg | hg
        · simp [hh, hg]
        · simp [hh, hg, hneg]
        · simp [hh, hg, hneg]
        · simp [hh, hg, hneg, hJJ] }
  have hφ : ∀ g : G, φ g = if g s = s then 1 else Matrix.ProjGenLinGroup.mk J := fun g => rfl
  refine ⟨φ, ?_, ?_⟩
  · have hker : (φ.ker : Set G) = (MulAction.stabilizer G s : Set G) := by
      ext g
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, MulAction.mem_stabilizer_iff,
        AlgEquiv.smul_def, hφ]
      constructor
      · intro h
        by_contra hne
        rw [if_neg hne] at h
        exact hJ1 h
      · intro h
        rw [if_pos h]
    rw [hker]
    exact stabilizer_isOpen_of_isIntegral s
  · rintro ⟨ψ, hopen, hψ⟩
    refine no_lift s hs ψ hopen ?_ ?_
    · intro g hg
      have := hψ g
      rw [hφ, if_pos hg] at this
      exact Matrix.ProjGenLinGroup.mk_eq_one.mp this
    · intro g hg
      have := hψ g
      rw [hφ, if_neg (by rw [hg]; exact hneg)] at this
      obtain ⟨z, hz, hzz⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff'.mp this.symm
      exact ⟨z, hz, hzz.symm⟩
