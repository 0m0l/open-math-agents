import OMAStatements.S_mo_284465

open OMA.S_mo_284465

namespace OMA.P_mo_284465

open CategoryTheory groupCohomology

abbrev Q8 : Type := QuaternionGroup 2

def qIdx : Q8 → Fin 8
  | .a i => ⟨i.val, Nat.lt_trans (ZMod.val_lt i) (by decide)⟩
  | .xa i => ⟨4 + i.val, by have := ZMod.val_lt i; omega⟩

def hx : Q8 → ZMod 2
  | .a _ => 0
  | .xa _ => 1

def hy : Q8 → ZMod 2
  | .a i => if i.val % 2 = 0 then 0 else 1
  | .xa i => if i.val % 2 = 0 then 0 else 1

def hz (g : Q8) : ZMod 2 := hx g + hy g

lemma hx_mul (a b : Q8) : hx (a * b) = hx a + hx b := by
  revert a b; decide

lemma hy_mul (a b : Q8) : hy (a * b) = hy a + hy b := by
  revert a b; decide

lemma hz_mul (a b : Q8) : hz (a * b) = hz a + hz b := by
  simp [hz, hx_mul, hy_mul]; ring

lemma comm_dichotomy (a b : Q8) (h : a * b = b * a) :
    (hx a = 0 ∧ hx b = 0) ∨ (hy a = 0 ∧ hy b = 0) ∨ (hz a = 0 ∧ hz b = 0) := by
  revert a b h; decide

def cobYX (a b : Q8) : ZMod 2 :=
  if Nat.testBit 2490688903115969024 (8 * (qIdx a).val + (qIdx b).val) then 1 else 0

def cobZX (a b : Q8) : ZMod 2 :=
  if Nat.testBit 5809819784781557760 (8 * (qIdx a).val + (qIdx b).val) then 1 else 0

lemma cobYX_eq (g₁ g₂ g₃ : Q8) :
    hx g₁ * hx g₂ * hy g₃ =
      hy g₁ * hy g₂ * hx g₃ +
        (cobYX g₂ g₃ - cobYX (g₁ * g₂) g₃ + cobYX g₁ (g₂ * g₃) - cobYX g₁ g₂) := by
  revert g₁ g₂ g₃; decide +kernel

lemma cobZX_eq (g₁ g₂ g₃ : Q8) :
    hx g₁ * hx g₂ * hy g₃ =
      hz g₁ * hz g₂ * hx g₃ +
        (cobZX g₂ g₃ - cobZX (g₁ * g₂) g₃ + cobZX g₁ (g₂ * g₃) - cobZX g₁ g₂) := by
  revert g₁ g₂ g₃; decide +kernel

noncomputable def half : ZMod 2 →+ AddCircle (1 : ℝ) where
  toFun x := if x = 0 then 0 else ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  map_zero' := by simp
  map_add' x y := by
    rcases (by revert x; decide : x = 0 ∨ x = 1) with rfl | rfl <;>
      rcases (by revert y; decide : y = 0 ∨ y = 1) with rfl | rfl
    · simp
    · simp
    · simp
    · have h1 : (1 : ZMod 2) ≠ 0 := by decide
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      simp only [h1, ↓reduceIte, h2]
      rw [← AddCircle.coe_add]
      norm_num [AddCircle.coe_period]

lemma half_one_ne_zero : half 1 ≠ 0 := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [half, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h1, ↓reduceIte]
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  have h2 : (n : ℝ) = 1 / 2 := by simpa using hn
  have h3 : (2 * n : ℝ) = 1 := by linarith
  have h4 : (2 * n : ℤ) = 1 := by exact_mod_cast h3
  omega

def omega0 (g : Fin 3 → Q8) : ZMod 2 :=
  hx (g 0) * hx (g 1) * hy (g 2)

noncomputable def omega (g : Fin 3 → Q8) : AddCircle (1 : ℝ) :=
  half (omega0 g)

lemma contractNth_zero {α : Type*} (f : α → α → α) (g : Fin 4 → α) :
    Fin.contractNth 0 f g = ![f (g 0) (g 1), g 2, g 3] := by
  ext i; fin_cases i <;> rfl

lemma contractNth_one {α : Type*} (f : α → α → α) (g : Fin 4 → α) :
    Fin.contractNth 1 f g = ![g 0, f (g 1) (g 2), g 3] := by
  ext i; fin_cases i <;> rfl

lemma contractNth_two {α : Type*} (f : α → α → α) (g : Fin 4 → α) :
    Fin.contractNth 2 f g = ![g 0, g 1, f (g 2) (g 3)] := by
  ext i; fin_cases i <;> rfl

lemma contractNth_three {α : Type*} (f : α → α → α) (g : Fin 4 → α) :
    Fin.contractNth 3 f g = ![g 0, g 1, g 2] := by
  ext i; fin_cases i <;> rfl

lemma contractNth2_zero {α : Type*} (f : α → α → α) (g : Fin 3 → α) :
    Fin.contractNth 0 f g = ![f (g 0) (g 1), g 2] := by
  ext i; fin_cases i <;> rfl

lemma contractNth2_one {α : Type*} (f : α → α → α) (g : Fin 3 → α) :
    Fin.contractNth 1 f g = ![g 0, f (g 1) (g 2)] := by
  ext i; fin_cases i <;> rfl

lemma contractNth2_two {α : Type*} (f : α → α → α) (g : Fin 3 → α) :
    Fin.contractNth 2 f g = ![g 0, g 1] := by
  ext i; fin_cases i <;> rfl

lemma omega_is_cocycle :
    inhomogeneousCochains.d (trivialU1 Q8) 3 omega = 0 := by
  ext g
  simp [inhomogeneousCochains.d_hom_apply, Representation.trivial_apply,
    Fin.sum_univ_four, contractNth_zero, contractNth_one, contractNth_two, contractNth_three,
    omega, omega0, hx_mul, hy_mul, ← map_neg, ← map_add]
  convert map_zero half
  · have htwo : (2 : ZMod 2) = 0 := by decide
    ring_nf
    simp [htwo]
  · rfl

noncomputable def alphaCocycle : cocycles (trivialU1 Q8) 3 :=
  cocyclesMk omega omega_is_cocycle

noncomputable def alpha : groupCohomology (trivialU1 Q8) 3 :=
  groupCohomology.π (trivialU1 Q8) 3 alphaCocycle

lemma d2_apply {G : Type} [Group G] (f : (Fin 2 → G) → AddCircle (1 : ℝ)) (g : Fin 3 → G) :
    inhomogeneousCochains.d (trivialU1 G) 2 f g =
      f ![g 1, g 2] - f ![g 0 * g 1, g 2] + f ![g 0, g 1 * g 2] - f ![g 0, g 1] := by
  simp only [inhomogeneousCochains.d_hom_apply, Representation.trivial_apply,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, pow_one,
    neg_smul, one_smul, even_two, Even.neg_pow, one_pow,
    show (-1 : ℤ) ^ 3 = -1 by decide,
    contractNth2_zero, contractNth2_one, contractNth2_two]
  have hsucc : (fun i : Fin 2 => g i.succ) = ![g 1, g 2] := by
    ext i; fin_cases i <;> rfl
  rw [hsucc]
  abel

lemma sc_homologyπ_eq_zero {R : Type*} [Ring R] {S : ShortComplex (ModuleCat R)} {x : S.cycles}
    (hx : S.homologyπ x = 0) : ∃ f : S.X₁, S.f f = S.iCycles x := by
  have h1 : S.moduleCatLeftHomologyData.π (S.moduleCatCyclesIso.hom x) = 0 := by
    have hpi : S.moduleCatHomologyIso.hom (S.homologyπ x) = 0 := by
      rw [hx]; exact map_zero _
    have hcomp := LinearMap.ext_iff.mp (ModuleCat.hom_ext_iff.mp
      (ShortComplex.π_moduleCatCyclesIso_hom S)) x
    dsimp at hcomp
    rw [← hcomp]
    exact hpi
  let y : LinearMap.ker S.g.hom := S.moduleCatCyclesIso.hom x
  have hmem : y ∈ LinearMap.range S.moduleCatToCycles := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact h1
  rcases hmem with ⟨f, hf⟩
  refine ⟨f, ?_⟩
  have hi : (S.moduleCatToCycles f : S.X₂) = (y : S.X₂) :=
    congrArg Subtype.val hf
  have hcompi := LinearMap.ext_iff.mp (ModuleCat.hom_ext_iff.mp
    (ShortComplex.moduleCatCyclesIso_hom_i S)) x
  dsimp at hcompi
  exact hi.trans hcompi

lemma alpha_ne_zero : alpha ≠ 0 := by
  intro hzero
  let K := inhomogeneousCochains (trivialU1 Q8)
  have hx0 : (K.sc' 2 3 4).homologyπ ((K.cyclesIsoSc' 2 3 4 (by simp) (by simp)).hom alphaCocycle) = 0 := by
    have hcomp := LinearMap.ext_iff.mp (ModuleCat.hom_ext_iff.mp
      (K.π_homologyIsoSc'_hom 2 3 4 (by simp) (by simp))) alphaCocycle
    dsimp at hcomp
    have hpi : (K.homologyIsoSc' 2 3 4 (by simp) (by simp)).hom (K.homologyπ 3 alphaCocycle) = 0 := by
      rw [show K.homologyπ 3 alphaCocycle = alpha from rfl, hzero]
      exact map_zero _
    rw [← hcomp]
    exact hpi
  obtain ⟨f, hf⟩ := sc_homologyπ_eq_zero hx0
  let f' : (Fin 2 → Q8) → AddCircle (1 : ℝ) := f
  have hf' : inhomogeneousCochains.d (trivialU1 Q8) 2 f' = omega := by
    have hi := LinearMap.ext_iff.mp (ModuleCat.hom_ext_iff.mp
      (K.cyclesIsoSc'_hom_iCycles 2 3 4 (by simp) (by simp))) alphaCocycle
    dsimp at hi
    have hom_eq : iCocycles (trivialU1 Q8) 3 (cocyclesMk omega omega_is_cocycle) = omega :=
      iCocycles_mk (A := trivialU1 Q8) omega omega_is_cocycle
    have hf'' : (K.sc' 2 3 4).f f = K.iCycles 3 alphaCocycle := hf.trans hi
    change K.d 2 3 f' = iCocycles (trivialU1 Q8) 3 (cocyclesMk omega omega_is_cocycle) at hf''
    rw [← hom_eq, ← inhomogeneousCochains.d_def]
    exact hf''
  let qi : Q8 := .a 1
  let qj : Q8 := .xa 0
  let qk : Q8 := .xa 3
  have hij : qi * qj = qk := by decide
  have hjk : qj * qk = qi := by decide
  have hki : qk * qi = qj := by decide
  have e1 : omega ![qi, qj, qk] = inhomogeneousCochains.d (trivialU1 Q8) 2 f' ![qi, qj, qk] :=
    (congrFun hf' ![qi, qj, qk]).symm
  have e2 : omega ![qj, qk, qi] = inhomogeneousCochains.d (trivialU1 Q8) 2 f' ![qj, qk, qi] :=
    (congrFun hf' ![qj, qk, qi]).symm
  have e3 : omega ![qk, qi, qj] = inhomogeneousCochains.d (trivialU1 Q8) 2 f' ![qk, qi, qj] :=
    (congrFun hf' ![qk, qi, qj]).symm
  have hsum_d :
      inhomogeneousCochains.d (trivialU1 Q8) 2 f' ![qi, qj, qk] +
        inhomogeneousCochains.d (trivialU1 Q8) 2 f' ![qj, qk, qi] +
          inhomogeneousCochains.d (trivialU1 Q8) 2 f' ![qk, qi, qj] = 0 := by
    rw [d2_apply, d2_apply, d2_apply]
    simp [hij, hjk, hki]
    abel
  have hsum_om :
      omega ![qi, qj, qk] + omega ![qj, qk, qi] + omega ![qk, qi, qj] = half 1 := by
    have h01 : omega0 ![qi, qj, qk] = 0 := by decide
    have h02 : omega0 ![qj, qk, qi] = 1 := by decide
    have h03 : omega0 ![qk, qi, qj] = 0 := by decide
    simp only [omega, h01, h02, h03, map_zero, zero_add, add_zero]
  have hcontra : half 1 = 0 := by
    rw [← hsum_om, e1, e2, e3, hsum_d]
  exact half_one_ne_zero hcontra

def eta (n : ℤ) : ZMod 2 := ((n * (n - 1) / 2 : ℤ) : ZMod 2)

lemma eta_add (a b : ℤ) : eta (a + b) - eta a - eta b = (a : ZMod 2) * (b : ZMod 2) := by
  have hev : ∀ k : ℤ, (k * (k - 1)) % 2 = 0 := by
    intro k
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · have : 2 ∣ k := Int.dvd_of_emod_eq_zero h
      exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left this (k - 1))
    · have : 2 ∣ k - 1 := by omega
      exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right this k)
  have hdvd : ∀ k : ℤ, 2 * (k * (k - 1) / 2) = k * (k - 1) :=
    fun k => Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (hev k))
  have hint : (a + b) * (a + b - 1) / 2 - a * (a - 1) / 2 - b * (b - 1) / 2 = a * b := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    have h1 := hdvd (a + b)
    have h2 := hdvd a
    have h3 := hdvd b
    linarith [show (a + b) * (a + b - 1) - a * (a - 1) - b * (b - 1) = 2 * (a * b) by ring]
  have hcast := congrArg (Int.cast : ℤ → ZMod 2) hint
  simpa [eta, Int.cast_sub, Int.cast_mul] using hcast

lemma hom_zpow {G : Type*} [Group G] (u : G → ZMod 2) (hu : ∀ x y, u (x * y) = u x + u y) :
    (∀ x, u (x⁻¹) = - u x) ∧ (∀ x (n : ℤ), u (x ^ n) = (n : ZMod 2) * u x) := by
  have hu1 : u 1 = 0 := by
    have := hu 1 1
    rw [mul_one] at this
    exact add_eq_left.mp this.symm
  have hinv : ∀ x, u (x⁻¹) = - u x := by
    intro x
    have := hu x x⁻¹
    rw [mul_inv_cancel, hu1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  refine ⟨hinv, fun x n => ?_⟩
  induction n using Int.induction_on with
  | zero => simp [hu1]
  | succ k ih =>
    rw [zpow_add_one, hu, ih, Int.cast_add, Int.cast_one]
    ring
  | pred k ih =>
    rw [zpow_sub_one, hu, ih, hinv, Int.cast_sub, Int.cast_one]
    ring

lemma pullback_vanishes_aux {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (φ : MappingTorusGroup γ →* Q8)
    (u v : Q8 → ZMod 2)
    (hu : ∀ x y, u (x * y) = u x + u y)
    (hv : ∀ x y, v (x * y) = v x + v y)
    (c : Q8 → Q8 → ZMod 2)
    (hc : ∀ g₁ g₂ g₃, hx g₁ * hx g₂ * hy g₃ =
      u g₁ * u g₂ * v g₃ + (c g₂ g₃ - c (g₁ * g₂) g₃ + c g₁ (g₂ * g₃) - c g₁ g₂))
    (h0 : u (φ (SemidirectProduct.inl (Multiplicative.ofAdd ![1, 0]))) = 0)
    (h1 : u (φ (SemidirectProduct.inl (Multiplicative.ofAdd ![0, 1]))) = 0) :
    pullbackH3 φ alpha = 0 := by
  have huz := (hom_zpow u hu).2
  have hu_left : ∀ x : Multiplicative (Fin 2 → ℤ), u (φ (SemidirectProduct.inl x)) = 0 := by
    intro x
    have hx_decomp : x =
        Multiplicative.ofAdd ![1, 0] ^ x.toAdd 0 * Multiplicative.ofAdd ![0, 1] ^ x.toAdd 1 := by
      apply Multiplicative.toAdd.injective
      ext i
      fin_cases i <;> simp [toAdd_mul, toAdd_zpow]
    rw [hx_decomp]
    simp only [map_mul, map_zpow, hu, huz, h0, h1, mul_zero, add_zero]
  let c₀ : ZMod 2 := u (φ (SemidirectProduct.inr (Multiplicative.ofAdd 1)))
  have hu_all : ∀ g : MappingTorusGroup γ, u (φ g) = (g.right.toAdd : ZMod 2) * c₀ := by
    intro g
    have hg : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
      SemidirectProduct.mk_eq_inl_mul_inr g.right g.left
    have hgr : g.right = Multiplicative.ofAdd (1 : ℤ) ^ g.right.toAdd := by
      apply Multiplicative.toAdd.injective
      simp [toAdd_zpow]
    calc
      u (φ g) = u (φ (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right)) := by rw [← hg]
      _ = u (φ (SemidirectProduct.inl g.left)) + u (φ (SemidirectProduct.inr g.right)) := by
            rw [map_mul, hu]
      _ = u (φ (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ) ^ g.right.toAdd))) := by
            rw [hu_left, zero_add, ← hgr]
      _ = (g.right.toAdd : ZMod 2) * c₀ := by
            rw [map_zpow, map_zpow, huz]
  let resHom : Rep.res φ (trivialU1 Q8) ⟶ trivialU1 (MappingTorusGroup γ) :=
    Rep.ofHom ⟨LinearMap.id, fun _ => by simp⟩
  let h₂ : (Fin 2 → MappingTorusGroup γ) → AddCircle (1 : ℝ) := fun g =>
    half (c (φ (g 0)) (φ (g 1)) + c₀ * eta (g 0).right.toAdd * v (φ (g 1)))
  have hd : (cochainsMap φ resHom).f 3 omega =
      (inhomogeneousCochains (trivialU1 (MappingTorusGroup γ))).d 2 3 h₂ := by
    ext g
    rw [inhomogeneousCochains.d_def, d2_apply]
    change half (hx (φ (g 0)) * hx (φ (g 1)) * hy (φ (g 2))) =
      h₂ ![g 1, g 2] - h₂ ![g 0 * g 1, g 2] + h₂ ![g 0, g 1 * g 2] - h₂ ![g 0, g 1]
    rw [hc (φ (g 0)) (φ (g 1)) (φ (g 2))]
    dsimp only [h₂]
    have hmul_r : (g 0 * g 1).right.toAdd = (g 0).right.toAdd + (g 1).right.toAdd := rfl
    have hc0_all : ∀ z : ZMod 2, z ^ 2 = z := by decide
    have hc0 := hc0_all c₀
    have htwo : (2 : ZMod 2) = 0 := by decide
    have hm1 : (-1 : ZMod 2) = 1 := by decide
    have hneg_all : ∀ z : ZMod 2, -z = z := by decide
    have heta := eta_add (g 0).right.toAdd (g 1).right.toAdd
    have heta' : eta ((g 0).right.toAdd + (g 1).right.toAdd) =
        eta (g 0).right.toAdd + eta (g 1).right.toAdd +
          ((g 0).right.toAdd : ZMod 2) * ((g 1).right.toAdd : ZMod 2) := by
      linear_combination heta
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← map_sub, ← map_add, ← map_sub]
    congr 1
    rw [φ.map_mul, φ.map_mul, hmul_r, hu_all, hu_all, hv, heta']
    ring_nf
    rw [hc0]
    simp only [htwo, hm1, mul_zero, zero_mul, add_zero, zero_add, hneg_all]
  have heq : cocyclesMap φ resHom 3 alphaCocycle =
      toCocycles (trivialU1 (MappingTorusGroup γ)) 2 3 h₂ := by
    apply (ModuleCat.mono_iff_injective (iCocycles (trivialU1 (MappingTorusGroup γ)) 3)).1 inferInstance
    change iCocycles _ 3 (cocyclesMap φ resHom 3 alphaCocycle) = iCocycles _ 3 (toCocycles _ 2 3 h₂)
    have hto := LinearMap.ext_iff.mp (ModuleCat.hom_ext_iff.mp
      ((inhomogeneousCochains (trivialU1 (MappingTorusGroup γ))).toCycles_i 2 3)) h₂
    dsimp at hto
    have hi := LinearMap.ext_iff.mp (ModuleCat.hom_ext_iff.mp
      (HomologicalComplex.cyclesMap_i (cochainsMap φ resHom) 3)) alphaCocycle
    dsimp at hi
    rw [hto, hi]
    change ((cochainsMap φ resHom).f 3) (iCocycles (trivialU1 Q8) 3 alphaCocycle) =
      (inhomogeneousCochains (trivialU1 (MappingTorusGroup γ))).d 2 3 h₂
    rw [show alphaCocycle = cocyclesMk omega omega_is_cocycle from rfl, iCocycles_mk]
    exact hd
  have hpi : pullbackH3 φ alpha =
      (groupCohomology.π (trivialU1 (MappingTorusGroup γ)) 3)
        (cocyclesMap φ resHom 3 alphaCocycle) := by
    have hm := LinearMap.ext_iff.mp (ModuleCat.hom_ext_iff.mp
      (groupCohomology.π_map φ resHom 3)) alphaCocycle
    exact hm
  rw [hpi, heq]
  have htc := LinearMap.ext_iff.mp (ModuleCat.hom_ext_iff.mp
    ((inhomogeneousCochains (trivialU1 (MappingTorusGroup γ))).toCycles_comp_homologyπ 2 3)) h₂
  exact htc

lemma pullback_vanishes (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (φ : MappingTorusGroup γ →* Q8) :
    pullbackH3 φ alpha = 0 := by
  let g₀ := φ (SemidirectProduct.inl (Multiplicative.ofAdd ![1, 0]))
  let g₁ := φ (SemidirectProduct.inl (Multiplicative.ofAdd ![0, 1]))
  have hcomm : g₀ * g₁ = g₁ * g₀ := by
    simp only [g₀, g₁, ← map_mul]
    congr 2
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    ext i; fin_cases i <;> simp [add_comm]
  rcases comm_dichotomy g₀ g₁ hcomm with ⟨hx0, hx1⟩ | ⟨hy0, hy1⟩ | ⟨hz0, hz1⟩
  · exact pullback_vanishes_aux φ hx hy hx_mul hy_mul (fun _ _ => 0)
      (fun a b c => by ring) hx0 hx1
  · exact pullback_vanishes_aux φ hy hx hy_mul hx_mul cobYX cobYX_eq hy0 hy1
  · exact pullback_vanishes_aux φ hz hx hz_mul hx_mul cobZX cobZX_eq hz0 hz1

end OMA.P_mo_284465

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284465.main) := by
  intro hmain
  have h := hmain OMA.P_mo_284465.Q8 OMA.P_mo_284465.alpha 0 (fun γ φ => by
    simp [OMA.P_mo_284465.pullback_vanishes])
  exact OMA.P_mo_284465.alpha_ne_zero h
