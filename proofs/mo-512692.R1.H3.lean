import OMAReductions.R_mo_512692_R1

namespace MO512692Q32

open OMA.S_mo_512692 MvPolynomial

section
variable {K : Type*} [Field K]

noncomputable def fp {d : ℕ} (f : BinaryForm K d) : MvPolynomial (Fin 2) K :=
  ∑ j : Fin (d + 1), C (f j) * X 0 ^ j.val * X 1 ^ (d - j.val)

noncomputable def compForm {d : ℕ} (f : BinaryForm K d) (A Z : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 2) K :=
  ∑ j : Fin (d + 1), C (f j) * A ^ j.val * Z ^ (d - j.val)

theorem ev_fp {R : Type*} [Field R] (σ : K →+* R) {d : ℕ} (f : BinaryForm K d) (x z : R) :
    eval₂ σ ![x, z] (fp f) = evalForm σ f x z := by
  simp [fp, evalForm, eval₂_sum]

theorem ev_comp {R : Type*} [Field R] (σ : K →+* R) {d : ℕ} (f : BinaryForm K d)
    (A Z : MvPolynomial (Fin 2) K) (v : Fin 2 → R) :
    eval₂ σ v (compForm f A Z) = evalForm σ f (eval₂ σ v A) (eval₂ σ v Z) := by
  simp [compForm, evalForm, eval₂_sum]

theorem transfer (P : MvPolynomial (Fin 2) K)
    (h : ∀ x z : AlgebraicClosure K, eval₂ (algebraMap K (AlgebraicClosure K)) ![x, z] P = 0)
    {L : Type*} [Field L] (σ : K →+* L) (x z : L) : eval₂ σ ![x, z] P = 0 := by
  have h1 : MvPolynomial.map (algebraMap K (AlgebraicClosure K)) P = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [MvPolynomial.eval_map, map_zero]
    have hv : v = ![v 0, v 1] := by
      ext i; fin_cases i <;> rfl
    rw [hv]
    exact h (v 0) (v 1)
  have h2 : P = 0 := by
    apply MvPolynomial.map_injective (algebraMap K (AlgebraicClosure K))
      (algebraMap K (AlgebraicClosure K)).injective
    rw [h1, map_zero]
  rw [h2, eval₂_zero]

theorem ev_lin {R : Type*} [Field R] (τ : K →+* R) (a b : K) (x z : R) :
    eval₂ τ ![x, z] (C a * X 0 + C b * X 1) = τ a * x + τ b * z := by
  simp

noncomputable def E1p (M N : Model K) (a b c d u : K) (r : BinaryForm K 3) : MvPolynomial (Fin 2) K :=
  compForm N.h (C a * X 0 + C b * X 1) (C c * X 0 + C d * X 1) - (C u * fp M.h - 2 * fp r)

noncomputable def E2p (M N : Model K) (a b c d u : K) (r : BinaryForm K 3) : MvPolynomial (Fin 2) K :=
  compForm N.f (C a * X 0 + C b * X 1) (C c * X 0 + C d * X 1) -
    (C u ^ 2 * fp M.f + fp r ^ 2 + compForm N.h (C a * X 0 + C b * X 1) (C c * X 0 + C d * X 1) * fp r)

theorem ev_E1 {R : Type*} [Field R] (τ : K →+* R) (M N : Model K) (a b c d u : K)
    (r : BinaryForm K 3) (x z : R) : eval₂ τ ![x, z] (E1p M N a b c d u r) =
      evalForm τ N.h (τ a * x + τ b * z) (τ c * x + τ d * z) -
        (τ u * evalForm τ M.h x z - 2 * evalForm τ r x z) := by
  simp only [E1p, eval₂_sub, eval₂_mul, eval₂_C, ev_comp, ev_fp, ev_lin]
  simp

theorem ev_E2 {R : Type*} [Field R] (τ : K →+* R) (M N : Model K) (a b c d u : K)
    (r : BinaryForm K 3) (x z : R) : eval₂ τ ![x, z] (E2p M N a b c d u r) =
      evalForm τ N.f (τ a * x + τ b * z) (τ c * x + τ d * z) -
        ((τ u) ^ 2 * evalForm τ M.f x z + (evalForm τ r x z) ^ 2 +
          evalForm τ N.h (τ a * x + τ b * z) (τ c * x + τ d * z) * evalForm τ r x z) := by
  simp only [E2p, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, ev_comp, ev_fp]
  simp

end

section
variable {K L : Type*} [Field K] [Field L]

theorem hom {d : ℕ} (σ : K →+* L) (f : BinaryForm K d) (l x z : L) :
    evalForm σ f (l * x) (l * z) = l ^ d * evalForm σ f x z := by
  unfold evalForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val ≤ d := Nat.lt_succ_iff.mp j.isLt
  have : l ^ d = l ^ j.val * l ^ (d - j.val) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [this, mul_pow, mul_pow]
  ring

noncomputable def F (σ : K →+* L) (M : Model K) (x z : L) : ℕ :=
  Nat.card {y : L // equation σ M x z y = 0}

theorem F_scale (σ : K →+* L) (M : Model K) (l x z : L) (hl : l ≠ 0) :
    F σ M (l * x) (l * z) = F σ M x z := by
  unfold F
  apply Nat.card_congr
  have hl3 : l ^ 3 ≠ 0 := pow_ne_zero 3 hl
  refine
    { toFun := fun y => ⟨y.1 / l ^ 3, ?_⟩
      invFun := fun y => ⟨l ^ 3 * y.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rcases y with ⟨t, this⟩
    unfold equation at this ⊢
    rw [hom, hom] at this
    field_simp
    linear_combination this
  · rcases y with ⟨t, this⟩
    unfold equation at this ⊢
    rw [hom, hom]
    linear_combination l ^ 6 * this
  · intro y; ext; simp only; field_simp
  · intro y; ext; simp only; field_simp

theorem F_iso (σ : K →+* L) (M N : Model K) (u : K) (hu : u ≠ 0) (s x z x' z' : L)
    (h1 : evalForm σ N.h x' z' = σ u * evalForm σ M.h x z - 2 * s)
    (h2 : evalForm σ N.f x' z' =
      (σ u) ^ 2 * evalForm σ M.f x z + s ^ 2 + evalForm σ N.h x' z' * s) :
    F σ N x' z' = F σ M x z := by
  unfold F
  apply Nat.card_congr
  have hu' : σ u ≠ 0 := (map_ne_zero σ).mpr hu
  refine
    { toFun := fun y => ⟨(y.1 - s) / σ u, ?_⟩
      invFun := fun y => ⟨σ u * y.1 + s, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rcases y with ⟨t, this⟩
    unfold equation at this ⊢
    rw [h2, h1] at this
    field_simp
    linear_combination this
  · rcases y with ⟨t, this⟩
    unfold equation at this ⊢
    rw [h2, h1]
    linear_combination (σ u) ^ 2 * this
  · intro y; ext; simp only; field_simp; ring
  · intro y; ext; simp only; field_simp; ring

def rep (o : Option L) : L × L :=
  match o with
  | none => (1, 0)
  | some x => (x, 1)

def phi (σ : K →+* L) (a b c d : K) (v : L × L) : L × L :=
  (σ a * v.1 + σ b * v.2, σ c * v.1 + σ d * v.2)

open Classical in
noncomputable def nrm (w : L × L) : Option L :=
  if w.2 = 0 then none else some (w.1 / w.2)

theorem pointCount_eq [Fintype L] (σ : K →+* L) (M : Model K) :
    pointCount σ M = ∑ o : Option L, F σ M (rep o).1 (rep o).2 := by
  rw [Fintype.sum_option]
  unfold pointCount F rep
  simp only
  ring

theorem count_iso [Fintype L] (σ : K →+* L) (M N : Model K) (hMN : Isomorphic M N) :
    pointCount σ M = pointCount σ N := by
  obtain ⟨a, b, c, d, u, hdet, hu, r, hid⟩ := hMN
  have t1 := transfer (E1p M N a b c d u r)
    (fun x z => by rw [ev_E1]; exact sub_eq_zero.mpr (hid x z).1) σ
  have t2 := transfer (E2p M N a b c d u r)
    (fun x z => by rw [ev_E2]; exact sub_eq_zero.mpr (hid x z).2) σ
  let φ := phi σ a b c d
  have hdet' : σ a * σ d - σ b * σ c ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]; exact (map_ne_zero σ).mpr hdet
  have hFφ : ∀ v : L × L, F σ N (φ v).1 (φ v).2 = F σ M v.1 v.2 := by
    intro v
    have e1 := t1 v.1 v.2
    have e2 := t2 v.1 v.2
    rw [ev_E1] at e1; rw [ev_E2] at e2
    exact F_iso σ M N u hu (evalForm σ r v.1 v.2) v.1 v.2 _ _ (sub_eq_zero.mp e1) (sub_eq_zero.mp e2)
  have φinj : ∀ v w : L × L, φ v = φ w → v = w := by
    intro v w h
    simp only [φ, phi, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have k1 : (σ a * σ d - σ b * σ c) * (v.1 - w.1) = 0 := by linear_combination σ d * h1 - σ b * h2
    have k2 : (σ a * σ d - σ b * σ c) * (v.2 - w.2) = 0 := by linear_combination σ a * h2 - σ c * h1
    rcases mul_eq_zero.mp k1 with k1 | k1; · exact absurd k1 hdet'
    rcases mul_eq_zero.mp k2 with k2 | k2; · exact absurd k2 hdet'
    exact Prod.ext (sub_eq_zero.mp k1) (sub_eq_zero.mp k2)
  have rep_ne : ∀ o : Option L, rep o ≠ (0, 0) := by
    intro o; cases o <;> simp [rep]
  have φ0 : φ (0, 0) = (0, 0) := by simp [φ, phi]
  let τ : Option L → Option L := fun o => nrm (φ (rep o))
  have hscale : ∀ o : Option L, ∃ l : L, l ≠ 0 ∧ φ (rep o) = (l * (rep (τ o)).1, l * (rep (τ o)).2) := by
    intro o
    have hne : φ (rep o) ≠ (0, 0) := fun h => rep_ne o (φinj _ _ (h.trans φ0.symm))
    simp only [τ, nrm]
    by_cases hz : (φ (rep o)).2 = 0
    · rw [if_pos hz]
      have hx : (φ (rep o)).1 ≠ 0 := fun hx => hne (Prod.ext hx hz)
      refine ⟨(φ (rep o)).1, hx, Prod.ext ?_ ?_⟩
      · show (φ (rep o)).1 = (φ (rep o)).1 * 1; ring
      · show (φ (rep o)).2 = (φ (rep o)).1 * 0; rw [hz]; ring
    · rw [if_neg hz]
      refine ⟨(φ (rep o)).2, hz, Prod.ext ?_ ?_⟩
      · show (φ (rep o)).1 = (φ (rep o)).2 * ((φ (rep o)).1 / (φ (rep o)).2); field_simp
      · show (φ (rep o)).2 = (φ (rep o)).2 * 1; ring
  have hτ : Function.Injective τ := by
    intro o1 o2 h
    obtain ⟨l1, hl1, e1⟩ := hscale o1
    obtain ⟨l2, hl2, e2⟩ := hscale o2
    rw [h] at e1
    have : φ (rep o1) = φ ((l1 / l2) * (rep o2).1, (l1 / l2) * (rep o2).2) := by
      rw [e1]
      have hφ : ∀ (m : L) (v : L × L), φ (m * v.1, m * v.2) = (m * (φ v).1, m * (φ v).2) := by
        intro m v; simp only [φ, phi, Prod.mk.injEq]; constructor <;> ring
      rw [hφ, e2]
      simp only [Prod.mk.injEq]
      constructor <;> field_simp
    have h' := φinj _ _ this
    set μ := l1 / l2
    cases o1 with
    | none =>
      cases o2 with
      | none => rfl
      | some x2 =>
        simp only [rep, Prod.mk.injEq] at h'
        obtain ⟨k1, k2⟩ := h'
        rw [mul_one] at k2; rw [← k2, zero_mul] at k1; exact absurd k1 one_ne_zero
    | some x1 =>
      cases o2 with
      | none =>
        simp only [rep, Prod.mk.injEq] at h'
        obtain ⟨_, k2⟩ := h'
        rw [mul_zero] at k2; exact absurd k2 one_ne_zero
      | some x2 =>
        simp only [rep, Prod.mk.injEq] at h'
        obtain ⟨k1, k2⟩ := h'
        rw [mul_one] at k2; rw [← k2, one_mul] at k1; rw [k1]
  have hbij : Function.Bijective τ := Finite.injective_iff_bijective.mp hτ
  rw [pointCount_eq, pointCount_eq]
  calc ∑ o : Option L, F σ M (rep o).1 (rep o).2
      = ∑ o : Option L, F σ N (φ (rep o)).1 (φ (rep o)).2 := by
        apply Finset.sum_congr rfl; intro o _; exact (hFφ (rep o)).symm
    _ = ∑ o : Option L, F σ N (rep (τ o)).1 (rep (τ o)).2 := by
        apply Finset.sum_congr rfl; intro o _
        obtain ⟨l, hl, e⟩ := hscale o
        rw [e]; exact F_scale σ N l _ _ hl
    _ = ∑ o : Option L, F σ N (rep o).1 (rep o).2 :=
        hbij.sum_comp (fun o => F σ N (rep o).1 (rep o).2)

theorem H2 : ∀ (p : ℕ) [Fact p.Prime] {L : Type} [Field L] [Fintype L] (ι : ZMod p →+* L)
    (M N : Model (ZMod p)), Isomorphic M N →
    pointCount (RingHom.id (ZMod p)) M = pointCount (RingHom.id (ZMod p)) N ∧
      pointCount ι M = pointCount ι N := by
  intro p _ L _ _ ι M N h
  exact ⟨count_iso _ M N h, count_iso ι M N h⟩

end

end MO512692Q32

namespace MO512692H1Q32

open OMA.S_mo_512692

section
variable {K : Type*} [Field K]

def sqf (c : K) (h : BinaryForm K 3) (f : BinaryForm K 6) : BinaryForm K 6 :=
  ![f 0 + c ^ 2 * (h 0 * h 0),
    f 1 + c ^ 2 * (2 * h 0 * h 1),
    f 2 + c ^ 2 * (2 * h 0 * h 2 + h 1 * h 1),
    f 3 + c ^ 2 * (2 * h 0 * h 3 + 2 * h 1 * h 2),
    f 4 + c ^ 2 * (2 * h 1 * h 3 + h 2 * h 2),
    f 5 + c ^ 2 * (2 * h 2 * h 3),
    f 6 + c ^ 2 * (h 3 * h 3)]

variable {L : Type*} [Field L] (ι : K →+* L) (c : K) (h : BinaryForm K 3) (f : BinaryForm K 6)

theorem ev_sqf (x z : L) :
    evalForm ι (sqf c h f) x z = evalForm ι f x z + (ι c) ^ 2 * (evalForm ι h x z) ^ 2 := by
  simp only [evalForm, sqf, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [map_add, map_mul, map_pow, map_ofNat]
  ring

theorem dx_sqf (x : L) :
    derivativeX ι (sqf c h f) x 1 =
      derivativeX ι f x 1 + 2 * (ι c) ^ 2 * evalForm ι h x 1 * derivativeX ι h x 1 := by
  simp only [derivativeX, evalForm, sqf, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [map_add, map_mul, map_pow, map_ofNat]
  ring

theorem dz_sqf (z : L) :
    derivativeZ ι (sqf c h f) 1 z =
      derivativeZ ι f 1 z + 2 * (ι c) ^ 2 * evalForm ι h 1 z * derivativeZ ι h 1 z := by
  simp only [derivativeZ, evalForm, sqf, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [map_add, map_mul, map_pow, map_ofNat]
  ring

theorem ev_zero (x z : L) : evalForm ι (0 : BinaryForm K 3) x z = 0 := by simp [evalForm]
theorem dx_zero (x z : L) : derivativeX ι (0 : BinaryForm K 3) x z = 0 := by simp [derivativeX]
theorem dz_zero (x z : L) : derivativeZ ι (0 : BinaryForm K 3) x z = 0 := by simp [derivativeZ]

theorem ev_smul (x z : L) : evalForm ι (fun j => c * h j) x z = ι c * evalForm ι h x z := by
  simp only [evalForm, Finset.mul_sum, map_mul]
  apply Finset.sum_congr rfl; intro j _; ring

end

theorem H1 : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ M : Model (ZMod p), IsSmooth M →
    ∃ f : BinaryForm (ZMod p) 6,
      IsSmooth (⟨0, f⟩ : Model (ZMod p)) ∧ Isomorphic M ⟨0, f⟩ := by
  intro p hp hp2 M hM
  set c : ZMod p := (2 : ZMod p)⁻¹
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
  have hc : 2 * c = 1 := mul_inv_cancel₀ h2
  set ι := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have hc' : 2 * ι c = 1 := by
    have := congrArg ι hc
    simpa [map_mul, map_ofNat] using this
  refine ⟨sqf c M.h M.f, ?_, ?_⟩
  · obtain ⟨hM1, hM2⟩ := hM
    constructor
    · intro x y hy
      simp only [equation, ev_zero, ev_sqf] at hy
      set hh := evalForm ι M.h x 1
      have hyM : equation ι M x 1 (y - ι c * hh) = 0 := by
        unfold equation
        linear_combination hy + (ι c * hh ^ 2 - hh * y) * hc'
      by_contra hcon
      rw [not_or, not_not, not_not, ev_zero, dx_zero, dx_sqf] at hcon
      obtain ⟨hcon1, hcon2⟩ := hcon
      have hy0 : y = 0 := by linear_combination ι c * hcon1 - y * hc'
      rcases hM1 x (y - ι c * hh) hyM with hA | hB
      · exact hA (by linear_combination hcon1 - hh * hc')
      · apply hB
        linear_combination hcon2 + derivativeX ι M.h x 1 * hy0 + ι c * hh * derivativeX ι M.h x 1 * hc'
    · intro x y hy
      simp only [equation, ev_zero, ev_sqf] at hy
      set hh := evalForm ι M.h 1 x
      have hyM : equation ι M 1 x (y - ι c * hh) = 0 := by
        unfold equation
        linear_combination hy + (ι c * hh ^ 2 - hh * y) * hc'
      by_contra hcon
      rw [not_or, not_not, not_not, ev_zero, dz_zero, dz_sqf] at hcon
      obtain ⟨hcon1, hcon2⟩ := hcon
      have hy0 : y = 0 := by linear_combination ι c * hcon1 - y * hc'
      rcases hM2 x (y - ι c * hh) hyM with hA | hB
      · exact hA (by linear_combination hcon1 - hh * hc')
      · apply hB
        linear_combination hcon2 + derivativeZ ι M.h 1 x * hy0 + ι c * hh * derivativeZ ι M.h 1 x * hc'
  · refine ⟨1, 0, 0, 1, 1, by simp, one_ne_zero, fun j => c * M.h j, ?_⟩
    intro x z
    dsimp only
    simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add, one_pow]
    rw [ev_zero, ev_smul, ev_sqf]
    constructor
    · linear_combination evalForm ι M.h x z * hc'
    · ring

end MO512692H1Q32

namespace MO512692H3Q32

open OMA.S_mo_512692

section
variable {K : Type*} [Field K]

def comp (f : BinaryForm K 6) (a b c d : K) : BinaryForm K 6 :=
  ![(f 0 * d ^ 6 +
      f 1 * b * d ^ 5 +
      f 2 * b ^ 2 * d ^ 4 +
      f 3 * b ^ 3 * d ^ 3 +
      f 4 * b ^ 4 * d ^ 2 +
      f 5 * b ^ 5 * d +
      f 6 * b ^ 6),
    (6 * f 0 * c * d ^ 5 +
      5 * f 1 * b * c * d ^ 4 +
      f 1 * a * d ^ 5 +
      4 * f 2 * b ^ 2 * c * d ^ 3 +
      2 * f 2 * a * b * d ^ 4 +
      3 * f 3 * b ^ 3 * c * d ^ 2 +
      3 * f 3 * a * b ^ 2 * d ^ 3 +
      2 * f 4 * b ^ 4 * c * d +
      4 * f 4 * a * b ^ 3 * d ^ 2 +
      f 5 * b ^ 5 * c +
      5 * f 5 * a * b ^ 4 * d +
      6 * f 6 * a * b ^ 5),
    (15 * f 0 * c ^ 2 * d ^ 4 +
      10 * f 1 * b * c ^ 2 * d ^ 3 +
      5 * f 1 * a * c * d ^ 4 +
      6 * f 2 * b ^ 2 * c ^ 2 * d ^ 2 +
      8 * f 2 * a * b * c * d ^ 3 +
      f 2 * a ^ 2 * d ^ 4 +
      3 * f 3 * b ^ 3 * c ^ 2 * d +
      9 * f 3 * a * b ^ 2 * c * d ^ 2 +
      3 * f 3 * a ^ 2 * b * d ^ 3 +
      f 4 * b ^ 4 * c ^ 2 +
      8 * f 4 * a * b ^ 3 * c * d +
      6 * f 4 * a ^ 2 * b ^ 2 * d ^ 2 +
      5 * f 5 * a * b ^ 4 * c +
      10 * f 5 * a ^ 2 * b ^ 3 * d +
      15 * f 6 * a ^ 2 * b ^ 4),
    (20 * f 0 * c ^ 3 * d ^ 3 +
      10 * f 1 * b * c ^ 3 * d ^ 2 +
      10 * f 1 * a * c ^ 2 * d ^ 3 +
      4 * f 2 * b ^ 2 * c ^ 3 * d +
      12 * f 2 * a * b * c ^ 2 * d ^ 2 +
      4 * f 2 * a ^ 2 * c * d ^ 3 +
      f 3 * b ^ 3 * c ^ 3 +
      9 * f 3 * a * b ^ 2 * c ^ 2 * d +
      9 * f 3 * a ^ 2 * b * c * d ^ 2 +
      f 3 * a ^ 3 * d ^ 3 +
      4 * f 4 * a * b ^ 3 * c ^ 2 +
      12 * f 4 * a ^ 2 * b ^ 2 * c * d +
      4 * f 4 * a ^ 3 * b * d ^ 2 +
      10 * f 5 * a ^ 2 * b ^ 3 * c +
      10 * f 5 * a ^ 3 * b ^ 2 * d +
      20 * f 6 * a ^ 3 * b ^ 3),
    (15 * f 0 * c ^ 4 * d ^ 2 +
      5 * f 1 * b * c ^ 4 * d +
      10 * f 1 * a * c ^ 3 * d ^ 2 +
      f 2 * b ^ 2 * c ^ 4 +
      8 * f 2 * a * b * c ^ 3 * d +
      6 * f 2 * a ^ 2 * c ^ 2 * d ^ 2 +
      3 * f 3 * a * b ^ 2 * c ^ 3 +
      9 * f 3 * a ^ 2 * b * c ^ 2 * d +
      3 * f 3 * a ^ 3 * c * d ^ 2 +
      6 * f 4 * a ^ 2 * b ^ 2 * c ^ 2 +
      8 * f 4 * a ^ 3 * b * c * d +
      f 4 * a ^ 4 * d ^ 2 +
      10 * f 5 * a ^ 3 * b ^ 2 * c +
      5 * f 5 * a ^ 4 * b * d +
      15 * f 6 * a ^ 4 * b ^ 2),
    (6 * f 0 * c ^ 5 * d +
      f 1 * b * c ^ 5 +
      5 * f 1 * a * c ^ 4 * d +
      2 * f 2 * a * b * c ^ 4 +
      4 * f 2 * a ^ 2 * c ^ 3 * d +
      3 * f 3 * a ^ 2 * b * c ^ 3 +
      3 * f 3 * a ^ 3 * c ^ 2 * d +
      4 * f 4 * a ^ 3 * b * c ^ 2 +
      2 * f 4 * a ^ 4 * c * d +
      5 * f 5 * a ^ 4 * b * c +
      f 5 * a ^ 5 * d +
      6 * f 6 * a ^ 5 * b),
    (f 0 * c ^ 6 +
      f 1 * a * c ^ 5 +
      f 2 * a ^ 2 * c ^ 4 +
      f 3 * a ^ 3 * c ^ 3 +
      f 4 * a ^ 4 * c ^ 2 +
      f 5 * a ^ 5 * c +
      f 6 * a ^ 6)]

def scaleF (t : K) (f : BinaryForm K 6) : BinaryForm K 6 := fun j => t * f j

variable {L : Type*} [Field L] (σ : K →+* L)

theorem ev_comp (f : BinaryForm K 6) (a b c d : K) (x z : L) :
    evalForm σ (comp f a b c d) x z =
      evalForm σ f (σ a * x + σ b * z) (σ c * x + σ d * z) := by
  simp only [evalForm, comp, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [map_add, map_mul, map_pow, map_ofNat]
  ring

theorem dx_comp (f : BinaryForm K 6) (a b c d : K) (x z : L) :
    derivativeX σ (comp f a b c d) x z =
      σ a * derivativeX σ f (σ a * x + σ b * z) (σ c * x + σ d * z) +
      σ c * derivativeZ σ f (σ a * x + σ b * z) (σ c * x + σ d * z) := by
  simp only [derivativeX, derivativeZ, comp, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [map_add, map_mul, map_pow, map_ofNat]
  ring

theorem dz_comp (f : BinaryForm K 6) (a b c d : K) (x z : L) :
    derivativeZ σ (comp f a b c d) x z =
      σ b * derivativeX σ f (σ a * x + σ b * z) (σ c * x + σ d * z) +
      σ d * derivativeZ σ f (σ a * x + σ b * z) (σ c * x + σ d * z) := by
  simp only [derivativeX, derivativeZ, comp, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [map_add, map_mul, map_pow, map_ofNat]
  ring

theorem euler (f : BinaryForm K 6) (x z : L) :
    x * derivativeX σ f x z + z * derivativeZ σ f x z = 6 * evalForm σ f x z := by
  simp only [derivativeX, derivativeZ, evalForm, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  ring

theorem hom_ev (f : BinaryForm K 6) (l x z : L) :
    evalForm σ f (l * x) (l * z) = l ^ 6 * evalForm σ f x z := by
  simp only [evalForm, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  ring

theorem hom_dx (f : BinaryForm K 6) (l x z : L) :
    derivativeX σ f (l * x) (l * z) = l ^ 5 * derivativeX σ f x z := by
  simp only [derivativeX, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  ring

theorem hom_dz (f : BinaryForm K 6) (l x z : L) :
    derivativeZ σ f (l * x) (l * z) = l ^ 5 * derivativeZ σ f x z := by
  simp only [derivativeZ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  ring

theorem ev_scale (t : K) (f : BinaryForm K 6) (x z : L) :
    evalForm σ (scaleF t f) x z = σ t * evalForm σ f x z := by
  simp only [evalForm, scaleF, Finset.mul_sum, map_mul]
  apply Finset.sum_congr rfl; intro j _; ring

theorem dx_scale (t : K) (f : BinaryForm K 6) (x z : L) :
    derivativeX σ (scaleF t f) x z = σ t * derivativeX σ f x z := by
  simp only [derivativeX, scaleF, Finset.mul_sum, map_mul]
  apply Finset.sum_congr rfl; intro j _; ring

theorem dz_scale (t : K) (f : BinaryForm K 6) (x z : L) :
    derivativeZ σ (scaleF t f) x z = σ t * derivativeZ σ f x z := by
  simp only [derivativeZ, scaleF, Finset.mul_sum, map_mul]
  apply Finset.sum_congr rfl; intro j _; ring

end

end MO512692H3Q32

namespace MO512692H3Q32

open OMA.S_mo_512692 Polynomial

section
variable {K : Type*} [Field K]


@[simp] theorem ev0 {L : Type*} [Field L] (σ : K →+* L) (x z : L) :
    evalForm σ (0 : BinaryForm K 3) x z = 0 := by simp [evalForm]
@[simp] theorem dx0 {L : Type*} [Field L] (σ : K →+* L) (x z : L) :
    derivativeX σ (0 : BinaryForm K 3) x z = 0 := by simp [derivativeX]
@[simp] theorem dz0 {L : Type*} [Field L] (σ : K →+* L) (x z : L) :
    derivativeZ σ (0 : BinaryForm K 3) x z = 0 := by simp [derivativeZ]

def Good (f : BinaryForm K 6) : Prop :=
  ∀ x z : (AlgebraicClosure K), (x ≠ 0 ∨ z ≠ 0) → evalForm (algebraMap K (AlgebraicClosure K)) f x z = 0 →
    derivativeX (algebraMap K (AlgebraicClosure K)) f x z ≠ 0 ∨ derivativeZ (algebraMap K (AlgebraicClosure K)) f x z ≠ 0

theorem smooth_good (f : BinaryForm K 6) (h : IsSmooth (⟨0, f⟩ : Model K)) : Good f := by
  obtain ⟨h1, h2⟩ := h
  intro x z hxz hf
  by_cases hz : z = 0
  · have hx : x ≠ 0 := by
      rcases hxz with h | h
      · exact h
      · exact absurd hz h
    subst hz
    have e : evalForm (algebraMap K (AlgebraicClosure K)) f 1 0 = 0 := by
      have := hom_ev (algebraMap K (AlgebraicClosure K)) f x 1 0
      rw [mul_one, mul_zero, hf] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hx)
    have hq : equation (algebraMap K (AlgebraicClosure K)) (⟨0, f⟩ : Model K) 1 0 0 = 0 := by
      simp only [equation]; simp [e]
    rcases h2 0 0 hq with h | h
    · simp at h
    · right
      have h' : derivativeZ (algebraMap K (AlgebraicClosure K)) f 1 0 ≠ 0 := by simpa using h
      have := hom_dz (algebraMap K (AlgebraicClosure K)) f x 1 0
      rw [mul_one, mul_zero] at this
      rw [this]
      exact mul_ne_zero (pow_ne_zero _ hx) h'
  · have e : evalForm (algebraMap K (AlgebraicClosure K)) f (x / z) 1 = 0 := by
      have := hom_ev (algebraMap K (AlgebraicClosure K)) f z (x / z) 1
      rw [mul_one, mul_div_cancel₀ _ hz, hf] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hz)
    have hq : equation (algebraMap K (AlgebraicClosure K)) (⟨0, f⟩ : Model K) (x / z) 1 0 = 0 := by
      simp only [equation]; simp [e]
    rcases h1 (x / z) 0 hq with h | h
    · simp at h
    · left
      have h' : derivativeX (algebraMap K (AlgebraicClosure K)) f (x / z) 1 ≠ 0 := by simpa using h
      have := hom_dx (algebraMap K (AlgebraicClosure K)) f z (x / z) 1
      rw [mul_one, mul_div_cancel₀ _ hz] at this
      rw [this]
      exact mul_ne_zero (pow_ne_zero _ hz) h'

theorem good_smooth (h2 : (2 : (AlgebraicClosure K)) ≠ 0) (f : BinaryForm K 6) (hg : Good f) :
    IsSmooth (⟨0, f⟩ : Model K) := by
  constructor
  · intro x y hy
    simp only [equation] at hy
    simp only [ev0, zero_mul, add_zero] at hy
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    obtain ⟨hc1, hc2⟩ := hc
    simp only [ev0, add_zero] at hc1
    simp only [dx0, zero_mul, zero_sub, neg_eq_zero] at hc2
    have hy0 : y = 0 := (mul_eq_zero.mp hc1).resolve_left h2
    have hf : evalForm (algebraMap K (AlgebraicClosure K)) f x 1 = 0 := by rw [hy0] at hy; linear_combination -hy
    have he := euler (algebraMap K (AlgebraicClosure K)) f x 1
    rcases hg x 1 (Or.inr one_ne_zero) hf with h | h
    · exact h hc2
    · apply h; linear_combination he - x * hc2 + 6 * hf
  · intro z y hy
    simp only [equation] at hy
    simp only [ev0, zero_mul, add_zero] at hy
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    obtain ⟨hc1, hc2⟩ := hc
    simp only [ev0, add_zero] at hc1
    simp only [dz0, zero_mul, zero_sub, neg_eq_zero] at hc2
    have hy0 : y = 0 := (mul_eq_zero.mp hc1).resolve_left h2
    have hf : evalForm (algebraMap K (AlgebraicClosure K)) f 1 z = 0 := by rw [hy0] at hy; linear_combination -hy
    have he := euler (algebraMap K (AlgebraicClosure K)) f 1 z
    rcases hg 1 z (Or.inl one_ne_zero) hf with h | h
    · apply h; linear_combination he - z * hc2 + 6 * hf
    · exact h hc2

theorem good_comp (f : BinaryForm K 6) (hg : Good f) (a b c d t : K) (hdet : a * d - b * c ≠ 0)
    (ht : t ≠ 0) : Good (scaleF t (comp f a b c d)) := by
  intro x z hxz hF
  rw [ev_scale, ev_comp] at hF
  have ht' : (algebraMap K (AlgebraicClosure K)) t ≠ 0 := (_root_.map_ne_zero _).mpr ht
  have hdet' : (algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d - (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]; exact (_root_.map_ne_zero _).mpr hdet
  have hf := (mul_eq_zero.mp hF).resolve_left ht'
  have hXZ : (algebraMap K (AlgebraicClosure K)) a * x + (algebraMap K (AlgebraicClosure K)) b * z ≠ 0 ∨ (algebraMap K (AlgebraicClosure K)) c * x + (algebraMap K (AlgebraicClosure K)) d * z ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    obtain ⟨e1, e2⟩ := hc
    have k1 : ((algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d - (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c) * x = 0 := by
      linear_combination (algebraMap K (AlgebraicClosure K)) d * e1 - (algebraMap K (AlgebraicClosure K)) b * e2
    have k2 : ((algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d - (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c) * z = 0 := by
      linear_combination (algebraMap K (AlgebraicClosure K)) a * e2 - (algebraMap K (AlgebraicClosure K)) c * e1
    rcases hxz with h | h
    · exact h ((mul_eq_zero.mp k1).resolve_left hdet')
    · exact h ((mul_eq_zero.mp k2).resolve_left hdet')
  have hgd := hg _ _ hXZ hf
  rw [dx_scale, dx_comp, dz_scale, dz_comp]
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  obtain ⟨e1, e2⟩ := hc
  set X := (algebraMap K (AlgebraicClosure K)) a * x + (algebraMap K (AlgebraicClosure K)) b * z
  set Z := (algebraMap K (AlgebraicClosure K)) c * x + (algebraMap K (AlgebraicClosure K)) d * z
  have e1' := (mul_eq_zero.mp e1).resolve_left ht'
  have e2' := (mul_eq_zero.mp e2).resolve_left ht'
  have k1 : ((algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d - (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c) * derivativeX (algebraMap K (AlgebraicClosure K)) f X Z = 0 := by
    linear_combination (algebraMap K (AlgebraicClosure K)) d * e1' - (algebraMap K (AlgebraicClosure K)) c * e2'
  have k2 : ((algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d - (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c) * derivativeZ (algebraMap K (AlgebraicClosure K)) f X Z = 0 := by
    linear_combination (algebraMap K (AlgebraicClosure K)) a * e2' - (algebraMap K (AlgebraicClosure K)) b * e1'
  rcases hgd with h | h
  · exact h ((mul_eq_zero.mp k1).resolve_left hdet')
  · exact h ((mul_eq_zero.mp k2).resolve_left hdet')

end

end MO512692H3Q32

namespace MO512692H3Q32

open OMA.S_mo_512692 Polynomial

section
variable {K : Type*} [Field K]


noncomputable def P (f : BinaryForm K 6) : (AlgebraicClosure K)[X] := ∑ j : Fin 7, C ((algebraMap K (AlgebraicClosure K)) (f j)) * X ^ (j : ℕ)

theorem evalP (f : BinaryForm K 6) (x : (AlgebraicClosure K)) : (P f).eval x = evalForm (algebraMap K (AlgebraicClosure K)) f x 1 := by
  simp [P, evalForm, eval_finset_sum]

theorem derivP (f : BinaryForm K 6) (x : (AlgebraicClosure K)) :
    (derivative (P f)).eval x = derivativeX (algebraMap K (AlgebraicClosure K)) f x 1 := by
  simp [P, derivativeX, Fin.sum_univ_succ]
  ring

theorem coeffP (f : BinaryForm K 6) (n : ℕ) :
    (P f).coeff n = ∑ j : Fin 7, if n = (j : ℕ) then (algebraMap K (AlgebraicClosure K)) (f j) else 0 := by
  simp [P, finset_sum_coeff, coeff_C_mul, coeff_X_pow]

theorem coeffP6 (f : BinaryForm K 6) : (P f).coeff 6 = (algebraMap K (AlgebraicClosure K)) (f 6) := by
  rw [coeffP, Finset.sum_eq_single (6 : Fin 7)]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h; apply hj; exact Fin.ext h.symm
  · simp

theorem coeffP5 (f : BinaryForm K 6) : (P f).coeff 5 = (algebraMap K (AlgebraicClosure K)) (f 5) := by
  rw [coeffP, Finset.sum_eq_single (5 : Fin 7)]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h; apply hj; exact Fin.ext h.symm
  · simp

theorem natDegP (f : BinaryForm K 6) : (P f).natDegree ≤ 6 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := j.isLt; omega)

theorem natDegP5 (f : BinaryForm K 6) (h6 : f 6 = 0) : (P f).natDegree ≤ 5 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeffP]
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with h
  · have : j = 6 := Fin.ext (by have := j.isLt; simp; omega)
    subst this; simp [h6]
  · rfl

theorem ev10 (f : BinaryForm K 6) : evalForm (algebraMap K (AlgebraicClosure K)) f 1 0 = (algebraMap K (AlgebraicClosure K)) (f 6) := by
  simp [evalForm, Fin.sum_univ_succ]

theorem dx10 (f : BinaryForm K 6) : derivativeX (algebraMap K (AlgebraicClosure K)) f 1 0 = 6 * (algebraMap K (AlgebraicClosure K)) (f 6) := by
  simp [derivativeX, Fin.sum_univ_succ]
  left; norm_num

theorem dz10 (f : BinaryForm K 6) : derivativeZ (algebraMap K (AlgebraicClosure K)) f 1 0 = (algebraMap K (AlgebraicClosure K)) (f 5) := by
  simp [derivativeZ, Fin.sum_univ_succ]

noncomputable def rep (o : Option (AlgebraicClosure K)) : (AlgebraicClosure K) × (AlgebraicClosure K) :=
  match o with
  | none => (1, 0)
  | some x => (x, 1)

open Classical in
noncomputable def R (f : BinaryForm K 6) : Finset (Option (AlgebraicClosure K)) :=
  (if f 6 = 0 then {none} else ∅) ∪ (P f).roots.toFinset.image some

theorem P_ne (f : BinaryForm K 6) (hg : Good f) : P f ≠ 0 := by
  intro h0
  have e0 : evalForm (algebraMap K (AlgebraicClosure K)) f 0 1 = 0 := by rw [← evalP, h0, eval_zero]
  have e1 : derivativeX (algebraMap K (AlgebraicClosure K)) f 0 1 = 0 := by rw [← derivP, h0, derivative_zero, eval_zero]
  have he := euler (algebraMap K (AlgebraicClosure K)) f 0 1
  rcases hg 0 1 (Or.inr one_ne_zero) e0 with h | h
  · exact h e1
  · apply h; linear_combination he + 6 * e0

theorem mem_R (f : BinaryForm K 6) (hg : Good f) (o : Option (AlgebraicClosure K)) :
    o ∈ R f ↔ evalForm (algebraMap K (AlgebraicClosure K)) f (rep o).1 (rep o).2 = 0 := by
  classical
  have hP := P_ne f hg
  cases o with
  | none =>
    simp only [R, rep, ev10, Finset.mem_union, Finset.mem_image]
    rw [map_eq_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective]
    constructor
    · rintro (h | ⟨x, _, hx⟩)
      · by_contra h6; rw [if_neg h6] at h; simp at h
      · exact absurd hx (Option.some_ne_none x)
    · intro h6; left; rw [if_pos h6]; simp
  | some x =>
    simp only [R, rep, Finset.mem_union, Finset.mem_image, Multiset.mem_toFinset]
    constructor
    · rintro (h | ⟨y, hy, hxy⟩)
      · split_ifs at h <;> simp at h
      · cases hxy
        rw [mem_roots hP, IsRoot.def, evalP] at hy; exact hy
    · intro h; right; exact ⟨x, by rw [mem_roots hP, IsRoot.def, evalP]; exact h, rfl⟩

theorem card_R (f : BinaryForm K 6) : (R f).card ≤ 6 := by
  classical
  unfold R
  have h1 : ((P f).roots.toFinset.image some).card ≤ (P f).natDegree :=
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  by_cases h6 : f 6 = 0
  · rw [if_pos h6]
    have := natDegP5 f h6
    calc _ ≤ ({none} : Finset (Option (AlgebraicClosure K))).card + _ := Finset.card_union_le _ _
      _ ≤ 6 := by simp; omega
  · rw [if_neg h6]
    have := natDegP f
    calc _ ≤ (∅ : Finset (Option (AlgebraicClosure K))).card + _ := Finset.card_union_le _ _
      _ ≤ 6 := by simp; omega

theorem three_R (f : BinaryForm K 6) (hg : Good f) : 2 < (R f).card := by
  classical
  have hP := P_ne f hg
  have hsep : (P f).Separable := by
    rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := (AlgebraicClosure K)) (K := (AlgebraicClosure K))]
    intro a
    simp only [coe_aeval_eq_eval, evalP, derivP]
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    obtain ⟨e0, e1⟩ := hc
    have he := euler (algebraMap K (AlgebraicClosure K)) f a 1
    rcases hg a 1 (Or.inr one_ne_zero) e0 with h | h
    · exact h e1
    · apply h; linear_combination he - a * e1 + 6 * e0
  have hcard : ((P f).roots.toFinset.image some).card = (P f).natDegree := by
    rw [Finset.card_image_of_injective _ (Option.some_injective _),
      Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree]
  have hdeg : 5 ≤ (P f).natDegree := by
    by_cases h6 : f 6 = 0
    · have h5 : (algebraMap K (AlgebraicClosure K)) (f 5) ≠ 0 := by
        have e0 : evalForm (algebraMap K (AlgebraicClosure K)) f 1 0 = 0 := by rw [ev10, h6, map_zero]
        rcases hg 1 0 (Or.inl one_ne_zero) e0 with h | h
        · exact absurd (by rw [dx10, h6, map_zero, mul_zero]) h
        · rwa [dz10] at h
      exact le_natDegree_of_ne_zero (by rw [coeffP5]; exact h5)
    · have : (algebraMap K (AlgebraicClosure K)) (f 6) ≠ 0 := (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr h6
      have := le_natDegree_of_ne_zero (p := P f) (n := 6) (by rw [coeffP6]; exact this)
      omega
  have : ((P f).roots.toFinset.image some).card ≤ (R f).card :=
    Finset.card_le_card Finset.subset_union_right
  omega

end

end MO512692H3Q32

namespace MO512692H3Q32

open OMA.S_mo_512692

section
variable {K : Type*} [Field K]


noncomputable def lin (a b c d : K) (w : (AlgebraicClosure K) × (AlgebraicClosure K)) : (AlgebraicClosure K) × (AlgebraicClosure K) :=
  ((algebraMap K (AlgebraicClosure K)) a * w.1 + (algebraMap K (AlgebraicClosure K)) b * w.2, (algebraMap K (AlgebraicClosure K)) c * w.1 + (algebraMap K (AlgebraicClosure K)) d * w.2)

open Classical in
noncomputable def nrm (w : (AlgebraicClosure K) × (AlgebraicClosure K)) : Option (AlgebraicClosure K) := if w.2 = 0 then none else some (w.1 / w.2)

noncomputable def act (a b c d : K) (o : Option (AlgebraicClosure K)) : Option (AlgebraicClosure K) := nrm (lin a b c d (rep o))

def NZ (w : (AlgebraicClosure K) × (AlgebraicClosure K)) : Prop := w.1 ≠ 0 ∨ w.2 ≠ 0

theorem rep_nz (o : Option (AlgebraicClosure K)) : NZ (rep o) := by
  cases o <;> simp [NZ, rep]

theorem det_ne {a b c d : K} (hdet : a * d - b * c ≠ 0) : (algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d - (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c ≠ 0 := by
  rw [← map_mul, ← map_mul, ← map_sub]; exact (_root_.map_ne_zero _).mpr hdet

theorem lin_nz {a b c d : K} (hdet : a * d - b * c ≠ 0) {w : (AlgebraicClosure K) × (AlgebraicClosure K)} (hw : NZ w) :
    NZ (lin a b c d w) := by
  have hd := det_ne hdet
  by_contra hc
  simp only [NZ, lin, not_or, not_not] at hc
  obtain ⟨e1, e2⟩ := hc
  have k1 : ((algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d - (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c) * w.1 = 0 := by linear_combination (algebraMap K (AlgebraicClosure K)) d * e1 - (algebraMap K (AlgebraicClosure K)) b * e2
  have k2 : ((algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d - (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c) * w.2 = 0 := by linear_combination (algebraMap K (AlgebraicClosure K)) a * e2 - (algebraMap K (AlgebraicClosure K)) c * e1
  rcases hw with h | h
  · exact h ((mul_eq_zero.mp k1).resolve_left hd)
  · exact h ((mul_eq_zero.mp k2).resolve_left hd)

theorem nrm_scale {w : (AlgebraicClosure K) × (AlgebraicClosure K)} (hw : NZ w) :
    ∃ l : (AlgebraicClosure K), l ≠ 0 ∧ w.1 = l * (rep (nrm w)).1 ∧ w.2 = l * (rep (nrm w)).2 := by
  unfold nrm
  by_cases h : w.2 = 0
  · rw [if_pos h]
    have h1 : w.1 ≠ 0 := by rcases hw with h' | h'; exact h'; exact absurd h h'
    exact ⟨w.1, h1, by simp [rep], by simp [rep, h]⟩
  · rw [if_neg h]
    exact ⟨w.2, h, by simp only [rep]; field_simp, by simp [rep]⟩

theorem act_scale {a b c d : K} (hdet : a * d - b * c ≠ 0) (o : Option (AlgebraicClosure K)) :
    ∃ l : (AlgebraicClosure K), l ≠ 0 ∧ (algebraMap K (AlgebraicClosure K)) a * (rep o).1 + (algebraMap K (AlgebraicClosure K)) b * (rep o).2 = l * (rep (act a b c d o)).1 ∧
      (algebraMap K (AlgebraicClosure K)) c * (rep o).1 + (algebraMap K (AlgebraicClosure K)) d * (rep o).2 = l * (rep (act a b c d o)).2 :=
  nrm_scale (lin_nz hdet (rep_nz o))

theorem ev_act (f : BinaryForm K 6) (a b c d t : K) (hdet : a * d - b * c ≠ 0) (ht : t ≠ 0)
    (o : Option (AlgebraicClosure K)) :
    evalForm (algebraMap K (AlgebraicClosure K)) (scaleF t (comp f a b c d)) (rep o).1 (rep o).2 = 0 ↔
      evalForm (algebraMap K (AlgebraicClosure K)) f (rep (act a b c d o)).1 (rep (act a b c d o)).2 = 0 := by
  rw [ev_scale, ev_comp]
  obtain ⟨l, hl, e1, e2⟩ := act_scale hdet o
  rw [e1, e2, hom_ev]
  have ht' : (algebraMap K (AlgebraicClosure K)) t ≠ 0 := (_root_.map_ne_zero _).mpr ht
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h ht'
    · exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hl)
  · intro h; rw [h]; ring

theorem act_inj {a b c d : K} (hdet : a * d - b * c ≠ 0) {o1 o2 : Option (AlgebraicClosure K)}
    (h : act a b c d o1 = act a b c d o2) : o1 = o2 := by
  obtain ⟨l1, hl1, e1, e2⟩ := act_scale hdet o1
  obtain ⟨l2, hl2, f1, f2⟩ := act_scale hdet o2
  rw [← h] at f1 f2
  set s := rep (act a b c d o1)
  set m := l1 / l2
  have hm : l1 = m * l2 := by simp only [m]; field_simp
  have hd := det_ne hdet
  have k1 : ((algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d - (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c) * ((rep o1).1 - m * (rep o2).1) = 0 := by
    linear_combination (algebraMap K (AlgebraicClosure K)) d * e1 - (algebraMap K (AlgebraicClosure K)) b * e2 - m * ((algebraMap K (AlgebraicClosure K)) d * f1 - (algebraMap K (AlgebraicClosure K)) b * f2) +
      ((algebraMap K (AlgebraicClosure K)) d * s.1 - (algebraMap K (AlgebraicClosure K)) b * s.2) * hm
  have k2 : ((algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d - (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c) * ((rep o1).2 - m * (rep o2).2) = 0 := by
    linear_combination (algebraMap K (AlgebraicClosure K)) a * e2 - (algebraMap K (AlgebraicClosure K)) c * e1 - m * ((algebraMap K (AlgebraicClosure K)) a * f2 - (algebraMap K (AlgebraicClosure K)) c * f1) +
      ((algebraMap K (AlgebraicClosure K)) a * s.2 - (algebraMap K (AlgebraicClosure K)) c * s.1) * hm
  have q1 := sub_eq_zero.mp ((mul_eq_zero.mp k1).resolve_left hd)
  have q2 := sub_eq_zero.mp ((mul_eq_zero.mp k2).resolve_left hd)
  cases o1 with
  | none =>
    cases o2 with
    | none => rfl
    | some y => simp [rep] at q1 q2; rw [← q2] at q1; simp at q1
  | some x =>
    cases o2 with
    | none => simp [rep] at q2
    | some y => simp [rep] at q1 q2; rw [← q2, one_mul] at q1; rw [q1]

theorem cross_act {a b c d a' b' c' d' : K} (hdet : a * d - b * c ≠ 0)
    (hdet' : a' * d' - b' * c' ≠ 0) (o : Option (AlgebraicClosure K))
    (h : act a b c d o = act a' b' c' d' o) :
    (lin a b c d (rep o)).1 * (lin a' b' c' d' (rep o)).2 -
      (lin a b c d (rep o)).2 * (lin a' b' c' d' (rep o)).1 = 0 := by
  obtain ⟨l1, _, e1, e2⟩ := act_scale hdet o
  obtain ⟨l2, _, f1, f2⟩ := act_scale hdet' o
  rw [h] at e1 e2
  simp only [lin]
  rw [e1, e2, f1, f2]; ring

theorem two_roots {L : Type*} [Field L] {D E x1 x2 : L} (hx : x1 ≠ x2)
    (h1 : D * x1 - E = 0) (h2 : D * x2 - E = 0) : D = 0 ∧ E = 0 := by
  have : D * (x1 - x2) = 0 := by linear_combination h1 - h2
  have hD := (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hx)
  refine ⟨hD, ?_⟩
  rw [hD] at h1; linear_combination -h1

theorem three_roots {L : Type*} [Field L] {A D E x1 x2 x3 : L} (h12 : x1 ≠ x2) (h13 : x1 ≠ x3)
    (h23 : x2 ≠ x3) (h1 : A * x1 ^ 2 + D * x1 - E = 0) (h2 : A * x2 ^ 2 + D * x2 - E = 0)
    (h3 : A * x3 ^ 2 + D * x3 - E = 0) : A = 0 ∧ D = 0 ∧ E = 0 := by
  have k1 : (x1 - x2) * (A * (x1 + x2) + D) = 0 := by linear_combination h1 - h2
  have k2 : (x1 - x3) * (A * (x1 + x3) + D) = 0 := by linear_combination h1 - h3
  have m1 := (mul_eq_zero.mp k1).resolve_left (sub_ne_zero.mpr h12)
  have m2 := (mul_eq_zero.mp k2).resolve_left (sub_ne_zero.mpr h13)
  have k3 : A * (x2 - x3) = 0 := by linear_combination m1 - m2
  have hA := (mul_eq_zero.mp k3).resolve_right (sub_ne_zero.mpr h23)
  rw [hA] at h1 h2
  refine ⟨hA, two_roots h12 (by linear_combination h1) (by linear_combination h2)⟩

theorem quad3 {A D E : (AlgebraicClosure K)} {o1 o2 o3 : Option (AlgebraicClosure K)} (h12 : o1 ≠ o2) (h13 : o1 ≠ o3)
    (h23 : o2 ≠ o3)
    (hq : ∀ o, o = o1 ∨ o = o2 ∨ o = o3 →
      A * (rep o).1 ^ 2 + D * (rep o).1 * (rep o).2 - E * (rep o).2 ^ 2 = 0) :
    A = 0 ∧ D = 0 ∧ E = 0 := by
  have q1 := hq o1 (Or.inl rfl)
  have q2 := hq o2 (Or.inr (Or.inl rfl))
  have q3 := hq o3 (Or.inr (Or.inr rfl))
  cases o1 with
  | none =>
    cases o2 with
    | none => exact absurd rfl h12
    | some x2 =>
      cases o3 with
      | none => exact absurd rfl h13
      | some x3 =>
        simp [rep] at q1 q2 q3
        rw [q1] at q2 q3
        have hx : x2 ≠ x3 := fun h => h23 (congrArg some h)
        exact ⟨q1, two_roots hx (by linear_combination q2) (by linear_combination q3)⟩
  | some x1 =>
    cases o2 with
    | none =>
      cases o3 with
      | none => exact absurd rfl h23
      | some x3 =>
        simp [rep] at q1 q2 q3
        rw [q2] at q1 q3
        have hx : x1 ≠ x3 := fun h => h13 (congrArg some h)
        exact ⟨q2, two_roots hx (by linear_combination q1) (by linear_combination q3)⟩
    | some x2 =>
      cases o3 with
      | none =>
        simp [rep] at q1 q2 q3
        rw [q3] at q1 q2
        have hx : x1 ≠ x2 := fun h => h12 (congrArg some h)
        exact ⟨q3, two_roots hx (by linear_combination q1) (by linear_combination q2)⟩
      | some x3 =>
        simp [rep] at q1 q2 q3
        exact three_roots (fun h => h12 (congrArg some h)) (fun h => h13 (congrArg some h))
          (fun h => h23 (congrArg some h)) (by linear_combination q1) (by linear_combination q2)
          (by linear_combination q3)

theorem rigid {a b c d a' b' c' d' : K} (hdet : a * d - b * c ≠ 0)
    (hdet' : a' * d' - b' * c' ≠ 0) {o1 o2 o3 : Option (AlgebraicClosure K)} (h12 : o1 ≠ o2) (h13 : o1 ≠ o3)
    (h23 : o2 ≠ o3)
    (h : ∀ o, o = o1 ∨ o = o2 ∨ o = o3 → act a b c d o = act a' b' c' d' o) :
    ∃ l : K, a' = l * a ∧ b' = l * b ∧ c' = l * c ∧ d' = l * d := by
  set C11 := (algebraMap K (AlgebraicClosure K)) d * (algebraMap K (AlgebraicClosure K)) a' - (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c'
  set C12 := (algebraMap K (AlgebraicClosure K)) d * (algebraMap K (AlgebraicClosure K)) b' - (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) d'
  set C21 := (algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) c' - (algebraMap K (AlgebraicClosure K)) c * (algebraMap K (AlgebraicClosure K)) a'
  set C22 := (algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d' - (algebraMap K (AlgebraicClosure K)) c * (algebraMap K (AlgebraicClosure K)) b'
  obtain ⟨hA, hD, hE⟩ := quad3 (A := C21) (D := C22 - C11) (E := C12) h12 h13 h23 (by
    intro o ho
    have := cross_act hdet hdet' o (h o ho)
    simp only [lin] at this
    linear_combination this)
  have hd := det_ne hdet
  set μ := C11 / ((algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d - (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c)
  have hμ : C11 = μ * ((algebraMap K (AlgebraicClosure K)) a * (algebraMap K (AlgebraicClosure K)) d - (algebraMap K (AlgebraicClosure K)) b * (algebraMap K (AlgebraicClosure K)) c) := by simp only [μ]; field_simp
  have ea : (algebraMap K (AlgebraicClosure K)) a' = μ * (algebraMap K (AlgebraicClosure K)) a := by
    apply mul_left_cancel₀ hd
    linear_combination (algebraMap K (AlgebraicClosure K)) b * hA + (algebraMap K (AlgebraicClosure K)) a * hμ
  have eb : (algebraMap K (AlgebraicClosure K)) b' = μ * (algebraMap K (AlgebraicClosure K)) b := by
    apply mul_left_cancel₀ hd
    linear_combination (algebraMap K (AlgebraicClosure K)) a * hE + (algebraMap K (AlgebraicClosure K)) b * hD + (algebraMap K (AlgebraicClosure K)) b * hμ
  have ec : (algebraMap K (AlgebraicClosure K)) c' = μ * (algebraMap K (AlgebraicClosure K)) c := by
    apply mul_left_cancel₀ hd
    linear_combination (algebraMap K (AlgebraicClosure K)) d * hA + (algebraMap K (AlgebraicClosure K)) c * hμ
  have ed : (algebraMap K (AlgebraicClosure K)) d' = μ * (algebraMap K (AlgebraicClosure K)) d := by
    apply mul_left_cancel₀ hd
    linear_combination (algebraMap K (AlgebraicClosure K)) c * hE + (algebraMap K (AlgebraicClosure K)) d * hD + (algebraMap K (AlgebraicClosure K)) d * hμ
  have inj := (algebraMap K (AlgebraicClosure K)).injective
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc; rw [not_or, not_not, not_not] at hc
    apply hdet; rw [hc.1, hc.2]; ring
  rcases hab with ha | hb
  · have hl : (algebraMap K (AlgebraicClosure K)) (a' / a) = μ := by
      rw [map_div₀, ea]; field_simp [(_root_.map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr ha]
    refine ⟨a' / a, ?_, ?_, ?_, ?_⟩ <;> apply inj <;> rw [map_mul, hl]
    exacts [ea, eb, ec, ed]
  · have hl : (algebraMap K (AlgebraicClosure K)) (b' / b) = μ := by
      rw [map_div₀, eb]; field_simp [(_root_.map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr hb]
    refine ⟨b' / b, ?_, ?_, ?_, ?_⟩ <;> apply inj <;> rw [map_mul, hl]
    exacts [ea, eb, ec, ed]

end

end MO512692H3Q32

namespace MO512692H3Q32

open OMA.S_mo_512692

theorem comp_smul {K : Type*} [Field K] (f : BinaryForm K 6) (l a b c d : K) :
    comp f (l * a) (l * b) (l * c) (l * d) = scaleF (l ^ 6) (comp f a b c d) := by
  funext k; fin_cases k <;> simp [comp, scaleF] <;> ring

theorem iso_F {K : Type*} [Field K] (f : BinaryForm K 6) (a b c d t : K)
    (hdet : a * d - b * c ≠ 0) (ht : t ≠ 0) :
    Isomorphic (⟨0, scaleF (t ^ 2) (comp f a b c d)⟩ : Model K) ⟨0, f⟩ := by
  refine ⟨a, b, c, d, t⁻¹, hdet, inv_ne_zero ht, 0, ?_⟩
  intro x z
  dsimp only
  have h0 : ∀ (x z : AlgebraicClosure K),
      evalForm (algebraMap K (AlgebraicClosure K)) (0 : BinaryForm K 3) x z = 0 := fun x z => ev0 _ x z
  simp only [h0]
  rw [ev_scale, ev_comp]
  have ht' : algebraMap K (AlgebraicClosure K) t ≠ 0 := (_root_.map_ne_zero _).mpr ht
  constructor
  · ring
  · rw [map_inv₀, map_pow]; field_simp; ring

theorem weil_of_iso {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] (ι : K →+* L)
    (a₁ a₂ : ℤ) {M N : Model K} (h : Isomorphic M N) (hw : HasWeilCoefficients ι a₁ a₂ M) :
    HasWeilCoefficients ι a₁ a₂ N := by
  obtain ⟨h1, h2⟩ := hw
  refine ⟨?_, ?_⟩
  · rw [← MO512692Q32.count_iso _ M N h]; exact h1
  · rw [← MO512692Q32.count_iso ι M N h]; exact h2

theorem detGL {K : Type*} [Field K] (g : GL (Fin 2) K) :
    g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 ≠ 0 := by
  have := ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
  rwa [Matrix.det_fin_two] at this

theorem triples_card {α : Type*} [DecidableEq α] (s : Finset α) (hs : s.card ≤ 6) :
    (s.biUnion fun a => (s.erase a).biUnion fun b =>
      ((s.erase a).erase b).image fun c => (a, b, c)).card ≤ 120 := by
  calc _ ≤ ∑ a ∈ s, ((s.erase a).biUnion fun b =>
          ((s.erase a).erase b).image fun c => (a, b, c)).card := Finset.card_biUnion_le
    _ ≤ ∑ a ∈ s, ∑ b ∈ s.erase a, (((s.erase a).erase b).image fun c => (a, b, c)).card :=
        Finset.sum_le_sum fun a _ => Finset.card_biUnion_le
    _ ≤ ∑ a ∈ s, ∑ b ∈ s.erase a, (s.card - 2) := by
        apply Finset.sum_le_sum; intro a ha; apply Finset.sum_le_sum; intro b hb
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
    _ = s.card * ((s.card - 1) * (s.card - 2)) := by
        rw [Finset.sum_congr rfl (g := fun a => (s.card - 1) * (s.card - 2))]
        · simp
        · intro a ha; simp [Finset.card_erase_of_mem ha]
    _ ≤ 120 := by
        generalize s.card = n at hs ⊢
        interval_cases n <;> norm_num

end MO512692H3Q32

namespace MO512692H3Q32

open OMA.S_mo_512692

theorem weil_of_iso' {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] (ι : K →+* L)
    (a₁ a₂ : ℤ) {M N : Model K} (h : Isomorphic N M) (hw : HasWeilCoefficients ι a₁ a₂ M) :
    HasWeilCoefficients ι a₁ a₂ N := by
  obtain ⟨h1, h2⟩ := hw
  refine ⟨?_, ?_⟩
  · rw [MO512692Q32.count_iso _ N M h]; exact h1
  · rw [MO512692Q32.count_iso ι N M h]; exact h2

section
variable {p : ℕ} [hp : Fact p.Prime]


def Psi (f₀ : BinaryForm (ZMod p) 6) (x : GL (Fin 2) (ZMod p) × (ZMod p)ˣ) : BinaryForm (ZMod p) 6 :=
  scaleF ((x.2 : (ZMod p)) ^ 2) (comp f₀ (x.1.val 0 0) (x.1.val 0 1) (x.1.val 1 0) (x.1.val 1 1))

noncomputable def actg (g : GL (Fin 2) (ZMod p)) (o : Option (AlgebraicClosure (ZMod p))) : Option (AlgebraicClosure (ZMod p)) :=
  act (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1) o

theorem F_ne (F : BinaryForm (ZMod p) 6) (hg : Good F) : F ≠ 0 := by
  intro h0
  apply P_ne F hg
  simp [P, h0]

open Classical in
theorem inner_bound (f₀ : BinaryForm (ZMod p) 6) (F : BinaryForm (ZMod p) 6) (hgF : Good F)
    (r1 r2 r3 : Option (AlgebraicClosure (ZMod p))) (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (tr : Option (AlgebraicClosure (ZMod p)) × Option (AlgebraicClosure (ZMod p)) × Option (AlgebraicClosure (ZMod p))) :
    (Finset.univ.filter fun x : GL (Fin 2) (ZMod p) × (ZMod p)ˣ =>
      Psi f₀ x = F ∧ (actg x.1 r1, actg x.1 r2, actg x.1 r3) = tr).card ≤ (p - 1) * 2 := by
  classical
  set Φ := Finset.univ.filter fun x : GL (Fin 2) (ZMod p) × (ZMod p)ˣ =>
      Psi f₀ x = F ∧ (actg x.1 r1, actg x.1 r2, actg x.1 r3) = tr
  rcases Finset.eq_empty_or_nonempty Φ with he | ⟨x1, hx1⟩
  · rw [he]; simp
  have hx1' := (Finset.mem_filter.mp hx1).2
  have hrel : ∀ x ∈ Φ, ∃ l : (ZMod p), x.1.val 0 0 = l * x1.1.val 0 0 ∧ x.1.val 0 1 = l * x1.1.val 0 1 ∧
      x.1.val 1 0 = l * x1.1.val 1 0 ∧ x.1.val 1 1 = l * x1.1.val 1 1 := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have e := hx'.2.trans hx1'.2.symm
    simp only [Prod.mk.injEq] at e
    apply rigid (detGL x1.1) (detGL x.1) h12 h13 h23
    rintro o (rfl | rfl | rfl)
    · exact e.1.symm
    · exact e.2.1.symm
    · exact e.2.2.symm
  let lam : GL (Fin 2) (ZMod p) × (ZMod p)ˣ → (ZMod p) := fun x =>
    if h : ∃ l : (ZMod p), x.1.val 0 0 = l * x1.1.val 0 0 ∧ x.1.val 0 1 = l * x1.1.val 0 1 ∧
      x.1.val 1 0 = l * x1.1.val 1 0 ∧ x.1.val 1 1 = l * x1.1.val 1 1 then Classical.choose h
    else 0
  have hlam : ∀ x ∈ Φ, x.1.val 0 0 = lam x * x1.1.val 0 0 ∧ x.1.val 0 1 = lam x * x1.1.val 0 1 ∧
      x.1.val 1 0 = lam x * x1.1.val 1 0 ∧ x.1.val 1 1 = lam x * x1.1.val 1 1 := by
    intro x hx
    have h := hrel x hx
    simp only [lam, dif_pos h]
    exact Classical.choose_spec h
  have hlam0 : ∀ x ∈ Φ, lam x ≠ 0 := by
    intro x hx h0
    have := detGL x.1
    obtain ⟨e1, e2, e3, e4⟩ := hlam x hx
    rw [e1, e2, e3, e4, h0] at this
    simp at this
  have hsq : ∀ x ∈ Φ, ((x.2 : (ZMod p)) * lam x ^ 3) ^ 2 = (x1.2 : (ZMod p)) ^ 2 := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    obtain ⟨e1, e2, e3, e4⟩ := hlam x hx
    have hF := hx'.1.trans hx1'.1.symm
    unfold Psi at hF
    rw [e1, e2, e3, e4, comp_smul] at hF
    set C1 := comp f₀ (x1.1.val 0 0) (x1.1.val 0 1) (x1.1.val 1 0) (x1.1.val 1 1)
    have hC1 : C1 ≠ 0 := by
      intro h0
      apply F_ne F hgF
      rw [← hx1'.1]
      unfold Psi
      funext k
      simp only [scaleF]
      change _ * C1 k = 0
      rw [h0]; simp
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hC1
    have := congrFun hF k
    simp only [scaleF] at this
    have h' : ((x.2 : (ZMod p)) ^ 2 * lam x ^ 6 - (x1.2 : (ZMod p)) ^ 2) * C1 k = 0 := by
      linear_combination this
    have := sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hk)
    linear_combination this
  let ψ : GL (Fin 2) (ZMod p) × (ZMod p)ˣ → (ZMod p) × Bool := fun x => (lam x, decide ((x.2 : (ZMod p)) * lam x ^ 3 = x1.2))
  have hcardT : ((Finset.univ.filter fun l : (ZMod p) => l ≠ 0) ×ˢ (Finset.univ : Finset Bool)).card =
      (p - 1) * 2 := by
    rw [Finset.card_product, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [ZMod.card]
  rw [← hcardT]
  apply Finset.card_le_card_of_injOn ψ
  · intro x hx
    have hx' : x ∈ Φ := by simpa using hx
    simp [ψ, hlam0 x hx', _root_.em]
  · intro x hx y hy hxy
    have hx : x ∈ Φ := by simpa using hx
    have hy : y ∈ Φ := by simpa using hy
    simp only [ψ, Prod.mk.injEq] at hxy
    obtain ⟨hl, hb⟩ := hxy
    obtain ⟨a1, a2, a3, a4⟩ := hlam x hx
    obtain ⟨b1, b2, b3, b4⟩ := hlam y hy
    have hg : x.1 = y.1 := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue]; rw [a1, b1, hl]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]; rw [a2, b2, hl]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]; rw [a3, b3, hl]
      · simp only [Fin.mk_one, Fin.isValue]; rw [a4, b4, hl]
    have hu : (x.2 : (ZMod p)) * lam x ^ 3 = (y.2 : (ZMod p)) * lam y ^ 3 := by
      have hb' := decide_eq_decide.mp hb
      by_cases h1 : (x.2 : (ZMod p)) * lam x ^ 3 = x1.2
      · rw [h1, hb'.mp h1]
      · have h2 : ¬ (y.2 : (ZMod p)) * lam y ^ 3 = x1.2 := fun h => h1 (hb'.mpr h)
        rw [(sq_eq_sq_iff_eq_or_eq_neg.mp (hsq x hx)).resolve_left h1,
          (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq y hy)).resolve_left h2]
    have hu' : (x.2 : (ZMod p)) = y.2 := by
      rw [hl] at hu
      exact mul_right_cancel₀ (pow_ne_zero 3 (hlam0 y hy)) hu
    exact Prod.ext hg (Units.ext hu')

end

end MO512692H3Q32

namespace MO512692H3Q32

open OMA.S_mo_512692

section
variable {p : ℕ} [hp : Fact p.Prime]


open Classical in
theorem fiber (f₀ : BinaryForm (ZMod p) 6) (hg0 : Good f₀) (F : BinaryForm (ZMod p) 6) :
    (Finset.univ.filter fun x : GL (Fin 2) (ZMod p) × (ZMod p)ˣ => Psi f₀ x = F).card ≤ 240 * (p - 1) := by
  set Φ := Finset.univ.filter fun x : GL (Fin 2) (ZMod p) × (ZMod p)ˣ => Psi f₀ x = F
  rcases Finset.eq_empty_or_nonempty Φ with he | ⟨x0, hx0⟩
  · rw [he]; simp
  have hF : Psi f₀ x0 = F := (Finset.mem_filter.mp hx0).2
  have hgF : Good F := hF ▸ good_comp f₀ hg0 _ _ _ _ _ (detGL x0.1) (pow_ne_zero 2 x0.2.ne_zero)
  obtain ⟨r1, r2, r3, m1, m2, m3, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp (three_R F hgF)
  set s := R f₀
  set U := s.biUnion fun a => (s.erase a).biUnion fun b =>
    ((s.erase a).erase b).image fun c => (a, b, c)
  let T := fun x : GL (Fin 2) (ZMod p) × (ZMod p)ˣ => (actg x.1 r1, actg x.1 r2, actg x.1 r3)
  have hmaps : ∀ x ∈ Φ, T x ∈ U := by
    intro x hx
    have hxF : Psi f₀ x = F := (Finset.mem_filter.mp hx).2
    have hin : ∀ r ∈ R F, actg x.1 r ∈ s := by
      intro r hr
      rw [mem_R F hgF, ← hxF] at hr
      unfold Psi at hr
      rw [ev_act f₀ _ _ _ _ _ (detGL x.1) (pow_ne_zero 2 x.2.ne_zero)] at hr
      exact (mem_R f₀ hg0 _).mpr hr
    have inj : ∀ {o1 o2}, actg x.1 o1 = actg x.1 o2 → o1 = o2 :=
      fun h => act_inj (detGL x.1) h
    exact Finset.mem_biUnion.mpr ⟨_, hin r1 m1, Finset.mem_biUnion.mpr ⟨_,
      Finset.mem_erase.mpr ⟨fun h => h12 (inj h).symm, hin r2 m2⟩,
      Finset.mem_image.mpr ⟨_, Finset.mem_erase.mpr ⟨fun h => h23 (inj h).symm,
        Finset.mem_erase.mpr ⟨fun h => h13 (inj h).symm, hin r3 m3⟩⟩, rfl⟩⟩⟩
  have hb := Finset.card_le_mul_card_image_of_maps_to hmaps ((p - 1) * 2) (fun tr _ => by
    have := inner_bound f₀ F hgF r1 r2 r3 h12 h13 h23 tr
    rw [Finset.filter_filter]; exact this)
  have hU : U.card ≤ 120 := triples_card s (card_R f₀)
  calc Φ.card ≤ (p - 1) * 2 * U.card := hb
    _ ≤ (p - 1) * 2 * 120 := Nat.mul_le_mul_left _ hU
    _ = 240 * (p - 1) := by ring

end

theorem H3 : ∀ (p : ℕ) [Fact p.Prime] {L : Type} [Field L] [Fintype L]
    (ι : ZMod p →+* L), Fintype.card L = p ^ 2 → p ≠ 2 →
    ∀ (a₁ a₂ : ℤ),
    let C := Quot fun M N : WeilModels ι a₁ a₂ => Isomorphic M.val N.val
    let reps := fun (c : C) => {f : BinaryForm (ZMod p) 6 // ∃ h :
      IsSmooth (⟨0, f⟩ : Model (ZMod p)) ∧ HasWeilCoefficients ι a₁ a₂ ⟨0, f⟩,
      Quot.mk _ (⟨⟨0, f⟩, h⟩ : WeilModels ι a₁ a₂) = c}
    ∀ c : C,
      (p ^ 2 - 1) * (p ^ 2 - p) ≤ 240 * Nat.card (reps c) := by
  intro p hp L _ _ ι hcard hp2 a₁ a₂ C reps c
  classical
  obtain ⟨M, rfl⟩ := Quot.exists_rep c
  obtain ⟨f₀, hs0, hi0⟩ := MO512692H1Q32.H1 p hp2 M.1 M.2.1
  have hw0 : HasWeilCoefficients ι a₁ a₂ (⟨0, f₀⟩ : Model (ZMod p)) :=
    weil_of_iso ι a₁ a₂ hi0 M.2.2
  have hq0 : Quot.mk (fun M N : WeilModels ι a₁ a₂ => Isomorphic M.val N.val)
      (⟨⟨0, f₀⟩, hs0, hw0⟩ : WeilModels ι a₁ a₂) = Quot.mk _ M :=
    (Quot.sound (r := fun M N : WeilModels ι a₁ a₂ => Isomorphic M.val N.val) (a := M)
      (b := ⟨⟨0, f₀⟩, hs0, hw0⟩) hi0).symm
  have hg0 : Good f₀ := smooth_good f₀ hs0
  have h2 : (2 : AlgebraicClosure (ZMod p)) ≠ 0 := by
    have h2' : (2 : ZMod p) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
    have := (_root_.map_ne_zero (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).mpr h2'
    rwa [map_ofNat] at this
  have hmem : ∀ x : GL (Fin 2) (ZMod p) × (ZMod p)ˣ,
      ∃ h : IsSmooth (⟨0, Psi f₀ x⟩ : Model (ZMod p)) ∧
        HasWeilCoefficients ι a₁ a₂ ⟨0, Psi f₀ x⟩,
      Quot.mk (fun M N : WeilModels ι a₁ a₂ => Isomorphic M.val N.val)
        (⟨⟨0, Psi f₀ x⟩, h⟩ : WeilModels ι a₁ a₂) = Quot.mk _ M := by
    intro x
    have hiso := iso_F f₀ _ _ _ _ _ (detGL x.1) x.2.ne_zero
    have hh : IsSmooth (⟨0, Psi f₀ x⟩ : Model (ZMod p)) ∧
        HasWeilCoefficients ι a₁ a₂ ⟨0, Psi f₀ x⟩ :=
      ⟨good_smooth h2 _ (good_comp f₀ hg0 _ _ _ _ _ (detGL x.1)
        (pow_ne_zero 2 x.2.ne_zero)), weil_of_iso' ι a₁ a₂ hiso hw0⟩
    refine ⟨hh, ?_⟩
    exact (Quot.sound (r := fun M N : WeilModels ι a₁ a₂ => Isomorphic M.val N.val)
      (a := ⟨⟨0, Psi f₀ x⟩, hh⟩) (b := ⟨⟨0, f₀⟩, hs0, hw0⟩) hiso).trans hq0
  set S := (Finset.univ : Finset (GL (Fin 2) (ZMod p) × (ZMod p)ˣ))
  have hS : S.card = (p ^ 2 - 1) * (p ^ 2 - p) * (p - 1) := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card_units p, ← Nat.card_eq_fintype_card,
      Matrix.card_GL_field, ZMod.card, Fin.prod_univ_two]
    simp
  have himg : (S.image (Psi f₀)).card ≤ Nat.card (reps (Quot.mk _ M)) := by
    let j : (S.image (Psi f₀)) → reps (Quot.mk _ M) := fun F =>
      ⟨F.1, by
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp F.2
        rw [← hx]; exact hmem x⟩
    have hj : Function.Injective j := by
      intro F G h
      have := congrArg Subtype.val h
      exact Subtype.ext this
    have : Finite (reps (Quot.mk _ M)) := Subtype.finite
    calc (S.image (Psi f₀)).card = Nat.card (S.image (Psi f₀)) := (Nat.card_eq_finsetCard _).symm
      _ ≤ _ := Nat.card_le_card_of_injective j hj
  have hfib := Finset.card_le_mul_card_image S (240 * (p - 1)) (fun F _ => fiber f₀ hg0 F)
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  rw [hS] at hfib
  have key : (p ^ 2 - 1) * (p ^ 2 - p) * (p - 1) ≤
      (240 * Nat.card (reps (Quot.mk _ M))) * (p - 1) := by
    calc _ ≤ 240 * (p - 1) * (S.image (Psi f₀)).card := hfib
      _ ≤ 240 * (p - 1) * Nat.card (reps (Quot.mk _ M)) := Nat.mul_le_mul_left _ himg
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right key hp1

end MO512692H3Q32

theorem OMA.solution : OMA.R_mo_512692_R1.H3 :=
  MO512692H3Q32.H3
