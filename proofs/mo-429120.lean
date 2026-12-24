import OMAStatements.S_mo_429120
import Mathlib

/-!
Proof of `OMA.S_mo_429120.main` (double cover of `ℙ²` by the smooth quadric surface
`Q : x² + y² + z² - w² = 0` branched over the conic `C : x² + y² + z² = 0`, from
Jason Starr's comments [3] and [6] on https://mathoverflow.net/q/429120).
-/

namespace MO429120Aux

open OMA.S_mo_429120

private lemma exists_sq_eq {k : Type*} [Field k] [IsAlgClosed k] (a : k) :
    ∃ s : k, s ^ 2 = a := by
  have hd : (Polynomial.X ^ 2 - Polynomial.C a : Polynomial k).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2) a]
    norm_num
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨s, ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hs
  exact hs

private lemma q3_smul {k : Type*} [CommRing k] (c : k) (x : Fin 3 → k) :
    q3 (c • x) = c ^ 2 * q3 x := by
  simp only [q3, Pi.smul_apply, smul_eq_mul]; ring

private lemma q4_smul {k : Type*} [CommRing k] (c : k) (p : Fin 4 → k) :
    q4 (c • p) = c ^ 2 * q4 p := by
  simp only [q4, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot3_smul {k : Type*} [CommRing k] (c : k) (a x : Fin 3 → k) :
    dot3 a (c • x) = c * dot3 a x := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

private lemma proj3_smul {k : Type*} [CommRing k] (c : k) (p : Fin 4 → k) :
    proj3 (c • p) = c • proj3 p := by
  ext i; fin_cases i <;> simp [proj3]

private lemma rep_eq_smul_of_mk {k : Type*} [Field k] {n : ℕ}
    {x : Fin n → k} (hx : x ≠ 0) :
    ∃ u : kˣ, (u : k) • x = (Projectivization.mk k x hx).rep := by
  have h := (Projectivization.mk_eq_mk_iff k (Projectivization.mk k x hx).rep x
    (Projectivization.rep_nonzero _) hx).mp (Projectivization.mk_rep _)
  obtain ⟨u, hu⟩ := h
  exact ⟨u, hu⟩

private lemma mem_conicP2_mk {k : Type*} [Field k] {x : Fin 3 → k} (hx : x ≠ 0) :
    Projectivization.mk k x hx ∈ conicP2 k ↔ q3 x = 0 := by
  obtain ⟨u, hu⟩ := rep_eq_smul_of_mk hx
  change q3 (Projectivization.mk k x hx).rep = 0 ↔ q3 x = 0
  rw [← hu, q3_smul, mul_eq_zero]
  simp [pow_ne_zero 2 u.ne_zero]

private lemma mem_quadricP3_mk {k : Type*} [Field k] {p : Fin 4 → k} (hp : p ≠ 0) :
    Projectivization.mk k p hp ∈ quadricP3 k ↔ q4 p = 0 := by
  obtain ⟨u, hu⟩ := rep_eq_smul_of_mk hp
  change q4 (Projectivization.mk k p hp).rep = 0 ↔ q4 p = 0
  rw [← hu, q4_smul, mul_eq_zero]
  simp [pow_ne_zero 2 u.ne_zero]

private lemma mem_lineP2_mk {k : Type*} [Field k] (a : Fin 3 → k) {x : Fin 3 → k} (hx : x ≠ 0) :
    Projectivization.mk k x hx ∈ lineP2 a ↔ dot3 a x = 0 := by
  obtain ⟨u, hu⟩ := rep_eq_smul_of_mk hx
  change dot3 a (Projectivization.mk k x hx).rep = 0 ↔ dot3 a x = 0
  rw [← hu, dot3_smul, mul_eq_zero]
  simp [u.ne_zero]

private lemma mem_projLine3_mk {k : Type*} [Field k] (W : Submodule k (Fin 4 → k))
    {p : Fin 4 → k} (hp : p ≠ 0) :
    Projectivization.mk k p hp ∈ projLine3 W ↔ p ∈ W := by
  obtain ⟨u, hu⟩ := rep_eq_smul_of_mk hp
  change (Projectivization.mk k p hp).rep ∈ W ↔ p ∈ W
  rw [← hu]
  exact ⟨fun h => by simpa [Units.smul_def] using W.smul_mem (u⁻¹ : kˣ).1 h,
         fun h => W.smul_mem u.1 h⟩

private lemma piQ_mk {k : Type*} [Field k] {p : Fin 4 → k} (hp : p ≠ 0)
    (hq : Projectivization.mk k p hp ∈ quadricP3 k) (hpr : proj3 p ≠ 0) :
    piQ (Projectivization.mk k p hp) hq = Projectivization.mk k (proj3 p) hpr := by
  obtain ⟨u, hu⟩ := rep_eq_smul_of_mk hp
  unfold piQ
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨u, ?_⟩
  rw [← hu, proj3_smul]; rfl

private lemma piQ_mem_lineP2 {k : Type*} [Field k] (a : Fin 3 → k)
    (q : Projectivization k (Fin 4 → k)) (hq : q ∈ quadricP3 k) :
    piQ q hq ∈ lineP2 a ↔ dot3 a (proj3 q.rep) = 0 := by
  exact mem_lineP2_mk a _

private lemma proj3_ne_zero_of_q4 {k : Type*} [Field k] {p : Fin 4 → k}
    (hp : p ≠ 0) (hq4 : q4 p = 0) : proj3 p ≠ 0 := by
  intro h0
  apply hp
  have h00 : p 0 = 0 := by simpa [proj3] using congr_fun h0 0
  have h01 : p 1 = 0 := by simpa [proj3] using congr_fun h0 1
  have h02 : p 2 = 0 := by simpa [proj3] using congr_fun h0 2
  have h3sq : p 3 ^ 2 = 0 := by simp only [q4, h00, h01, h02] at hq4; linear_combination -hq4
  have h03 : p 3 = 0 := sq_eq_zero_iff.mp h3sq
  ext i; fin_cases i <;> assumption

private lemma mk_eq_of_smul {k : Type*} [Field k] {n : ℕ}
    {x y : Fin n → k} (hx : x ≠ 0) (hy : y ≠ 0) {c : k} (hc : c ≠ 0) (h : c • x = y) :
    Projectivization.mk k y hy = Projectivization.mk k x hx := by
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 c hc, h⟩

private lemma finrank_span_two {k : Type*} [Field k] {n : ℕ}
    {v₁ v₂ : Fin n → k} (hli : ∀ c₁ c₂ : k, c₁ • v₁ + c₂ • v₂ = 0 → c₁ = 0 ∧ c₂ = 0) :
    Module.finrank k (Submodule.span k ({v₁, v₂} : Set (Fin n → k))) = 2 := by
  have hrange : Set.range ![v₁, v₂] = ({v₁, v₂} : Set (Fin n → k)) := by
    ext x; simp [Fin.exists_fin_two, eq_comm]; tauto
  rw [← hrange]
  have hind : LinearIndependent k ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    obtain ⟨h0, h1⟩ := hli (g 0) (g 1) hg
    intro i; fin_cases i <;> assumption
  simpa using finrank_span_eq_card hind

/-- Coordinate permutation on `Fin 3 → k` induced by `Equiv.swap i 2`. -/
private def swap3 {k : Type*} [Field k] (σ : Equiv.Perm (Fin 3)) :
    (Fin 3 → k) ≃ₗ[k] (Fin 3 → k) where
  toFun x j := x (σ j)
  invFun x j := x (σ⁻¹ j)
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def swap4 {k : Type*} [Field k] (σ : Equiv.Perm (Fin 3)) :
    (Fin 4 → k) ≃ₗ[k] (Fin 4 → k) where
  toFun p i := if h : i.1 < 3 then p (σ ⟨i.1, h⟩).castSucc else p 3
  invFun p i := if h : i.1 < 3 then p (σ⁻¹ ⟨i.1, h⟩).castSucc else p 3
  left_inv p := by
    ext i
    by_cases h : i.1 < 3
    · have hs : (σ⁻¹ ⟨i.1, h⟩).castSucc.1 < 3 := (σ⁻¹ ⟨i.1, h⟩).isLt
      simp only [dif_pos h, dif_pos hs]
      have : σ (σ⁻¹ ⟨i.1, h⟩) = ⟨i.1, h⟩ := σ.apply_symm_apply _
      have : (σ (σ⁻¹ ⟨i.1, h⟩)).castSucc = i := by
        rw [this]; exact Fin.ext rfl
      exact congrArg p this
    · have hi3 : i = 3 := Fin.ext (by omega)
      subst hi3; simp
  right_inv p := by
    ext i
    by_cases h : i.1 < 3
    · have hs : (σ ⟨i.1, h⟩).castSucc.1 < 3 := (σ ⟨i.1, h⟩).isLt
      simp only [dif_pos h, dif_pos hs]
      have : σ⁻¹ (σ ⟨i.1, h⟩) = ⟨i.1, h⟩ := σ.symm_apply_apply _
      have : (σ⁻¹ (σ ⟨i.1, h⟩)).castSucc = i := by
        rw [this]; exact Fin.ext rfl
      exact congrArg p this
    · have hi3 : i = 3 := Fin.ext (by omega)
      subst hi3; simp
  map_add' p q := by ext i; by_cases h : i.1 < 3 <;> simp [h]
  map_smul' r p := by ext i; by_cases h : i.1 < 3 <;> simp [h]

private lemma swap_preserves_all {k : Type*} [Field k] (i j : Fin 3) :
    let σ := Equiv.swap i j
    (∀ x : Fin 3 → k, q3 (swap3 σ x) = q3 x) ∧
    (∀ p : Fin 4 → k, q4 (swap4 σ p) = q4 p) ∧
    (∀ a x : Fin 3 → k, dot3 (swap3 σ a) (swap3 σ x) = dot3 a x) ∧
    (∀ p : Fin 4 → k, proj3 (swap4 σ p) = swap3 σ (proj3 p)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x; fin_cases i <;> fin_cases j <;> simp [q3, swap3, Equiv.swap_apply_def] <;> ring
  · intro p; fin_cases i <;> fin_cases j <;> simp [q4, swap4, Equiv.swap_apply_def] <;> ring
  · intro a x; fin_cases i <;> fin_cases j <;> simp [dot3, swap3, Equiv.swap_apply_def] <;> ring
  · intro p; ext r
    fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [proj3, swap3, swap4, Equiv.swap_apply_def]

/-- Linear equivalence `k³ ≃ₗ[k] {p ∈ k⁴ | dot3 a (proj3 p) = 0}` when `a 2 ≠ 0`. -/
private noncomputable def planeEquiv {k : Type*} [Field k] {a : Fin 3 → k} (ha2 : a 2 ≠ 0) :
    (Fin 3 → k) ≃ₗ[k] planeSub a where
  toFun v :=
    ⟨![a 2 * v 0, a 2 * v 1, -(a 0 * v 0 + a 1 * v 1), a 2 * v 2], by
      change dot3 a (proj3 ![a 2 * v 0, a 2 * v 1, -(a 0 * v 0 + a 1 * v 1), a 2 * v 2]) = 0
      simp [dot3, proj3]; ring⟩
  invFun p := ![p.1 0 / a 2, p.1 1 / a 2, p.1 3 / a 2]
  left_inv v := by ext i; fin_cases i <;> simp [ha2]
  right_inv p := by
    apply Subtype.ext
    ext i
    have hp : a 0 * p.1 0 + a 1 * p.1 1 + a 2 * p.1 2 = 0 := p.2
    fin_cases i
    · simp; field_simp [ha2]
    · simp; field_simp [ha2]
    · simp; field_simp [ha2]; linear_combination -hp
    · simp; field_simp [ha2]
  map_add' u v := by
    apply Subtype.ext; ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by
    apply Subtype.ext; ext i; fin_cases i <;> simp <;> ring

private lemma deg_le_one_expand {k : Type*} [CommRing k] (p : MvPolynomial (Fin 3) k)
    (hp : p.totalDegree ≤ 1) :
    p = MvPolynomial.C (p.coeff 0) +
        MvPolynomial.C (p.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
        MvPolynomial.C (p.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 +
        MvPolynomial.C (p.coeff (Finsupp.single 2 1)) * MvPolynomial.X 2 := by
  ext m
  have hsum : ∀ i : Fin 3,
      MvPolynomial.coeff m (MvPolynomial.C (p.coeff (Finsupp.single i 1)) * MvPolynomial.X i) =
        if Finsupp.single i 1 = m then p.coeff (Finsupp.single i 1) else 0 := by
    intro i
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
    split_ifs <;> simp
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C, hsum]
  by_cases hm : m.sum (fun _ e => e) ≤ 1
  · have htot : m 0 + m 1 + m 2 ≤ 1 := by
      have := hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at this
      exact this
    have h012 :
        (m = 0) ∨ (m = Finsupp.single 0 1) ∨ (m = Finsupp.single 1 1) ∨
        (m = Finsupp.single 2 1) := by
      by_cases c0 : m 0 = 0
      · by_cases c1 : m 1 = 0
        · by_cases c2 : m 2 = 0
          · left; ext i; fin_cases i <;> assumption
          · right; right; right
            ext i; fin_cases i <;> simp [Finsupp.single_apply] <;> omega
        · right; right; left
          ext i; fin_cases i <;> simp [Finsupp.single_apply] <;> omega
      · right; left
        ext i; fin_cases i <;> simp [Finsupp.single_apply] <;> omega
    have hne : ∀ i j : Fin 3, i ≠ j → Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := by
      intro i j hij h
      have := congrArg (fun f : Fin 3 →₀ ℕ => f i) h
      simp [Finsupp.single_apply, hij] at this
    have hne0 : ∀ i : Fin 3, (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro i h
      have := congrArg (fun f : Fin 3 →₀ ℕ => f i) h
      simp [Finsupp.single_apply] at this
    rcases h012 with rfl | rfl | rfl | rfl
    · simp [hne0]
    · simp only [hne0, (hne0 0).symm, (hne 0 1 (by decide)).symm, (hne 0 2 (by decide)).symm,
        ↓reduceIte, add_zero, zero_add]
    · simp only [hne0, (hne0 1).symm, (hne 1 0 (by decide)).symm, (hne 1 2 (by decide)).symm,
        ↓reduceIte, add_zero, zero_add]
    · simp only [hne0, (hne0 2).symm, (hne 2 0 (by decide)).symm, (hne 2 1 (by decide)).symm,
        ↓reduceIte, add_zero, zero_add]
  · have hzero : p.coeff m = 0 := by
      by_contra hc
      have hm_mem : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hc
      have hle : m.sum (fun _ e => e) ≤ p.totalDegree :=
        Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e) hm_mem
      omega
    have h0 : (0 : Fin 3 →₀ ℕ) ≠ m := fun h => by
      subst h; exact hm (by simp)
    have hi : ∀ i : Fin 3, Finsupp.single i (1 : ℕ) ≠ m := fun i h => by
      subst h; exact hm (by simp)
    simp [hzero, h0, hi]

/-- Irreducibility of `A u² + 2B uv + C v² - c w²` when `c ≠ 0` and `AC - B² ≠ 0` (`char k ≠ 2`). -/
private lemma irreducible_conic {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (A B C c : k) (hc : c ≠ 0) (hdisc : A * C - B ^ 2 ≠ 0) :
    let F : MvPolynomial (Fin 3) k :=
      MvPolynomial.C A * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (2 * B) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C C * MvPolynomial.X 1 ^ 2 -
      MvPolynomial.C c * MvPolynomial.X 2 ^ 2
    Irreducible F := by
  intro F
  have hF_eval : ∀ v : Fin 3 → k,
      MvPolynomial.eval v F = A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2 - c * v 2 ^ 2 := by
    intro v; simp [F]
  have hF_not_unit : ¬ IsUnit F := by
    intro hu
    have h0 := hu.map (MvPolynomial.eval 0)
    rw [hF_eval 0] at h0
    simp at h0
  have hF_ne : F ≠ 0 := by
    intro h0
    have := hF_eval ![0, 0, 1]
    rw [h0, map_zero] at this
    simp at this; exact hc this
  have hF_hom : F.IsHomogeneous 2 := by
    dsimp only [F]
    refine MvPolynomial.IsHomogeneous.sub ?_ ?_
    · refine MvPolynomial.IsHomogeneous.add ?_ ?_
      · refine MvPolynomial.IsHomogeneous.add ?_ ?_
        · exact ((MvPolynomial.isHomogeneous_X k (0 : Fin 3)).pow 2).C_mul A
        · simpa using ((MvPolynomial.isHomogeneous_X k (0 : Fin 3)).C_mul (2 * B)).mul
            (MvPolynomial.isHomogeneous_X k (1 : Fin 3))
      · exact ((MvPolynomial.isHomogeneous_X k (1 : Fin 3)).pow 2).C_mul C
    · exact ((MvPolynomial.isHomogeneous_X k (2 : Fin 3)).pow 2).C_mul c
  have hF_deg : F.totalDegree = 2 := by
    apply le_antisymm hF_hom.totalDegree_le
    by_contra hlt; push_neg at hlt
    have hex := deg_le_one_expand F (by omega : F.totalDegree ≤ 1)
    have ev0 := congrArg (MvPolynomial.eval ![0, 0, 0]) hex
    have ev1 := congrArg (MvPolynomial.eval ![0, 0, 1]) hex
    have evm := congrArg (MvPolynomial.eval ![0, 0, -1]) hex
    rw [hF_eval] at ev0 ev1 evm
    simp at ev0 ev1 evm
    exact mul_ne_zero h2 hc (by linear_combination 2 * ev0 - ev1 - evm)
  refine ⟨hF_not_unit, ?_⟩
  intro g h hgh
  have hg_ne : g ≠ 0 := fun h0 => hF_ne (by rw [hgh, h0, zero_mul])
  have hh_ne : h ≠ 0 := fun h0 => hF_ne (by rw [hgh, h0, mul_zero])
  have hdeg_add : g.totalDegree + h.totalDegree = 2 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hg_ne hh_ne, ← hgh, hF_deg]
  by_cases hg0 : g.totalDegree = 0
  · left
    have hg_eq : g = MvPolynomial.C (g.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hg0
    rw [hg_eq]
    have hc0 : g.coeff 0 ≠ 0 := fun hz => hg_ne (by rw [hg_eq, hz, map_zero])
    exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
  · by_cases hh0 : h.totalDegree = 0
    · right
      have hh_eq : h = MvPolynomial.C (h.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hh0
      rw [hh_eq]
      have hc0 : h.coeff 0 ≠ 0 := fun hz => hh_ne (by rw [hh_eq, hz, map_zero])
      exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
    · exfalso
      have hg1 : g.totalDegree = 1 := by omega
      have hh1 : h.totalDegree = 1 := by omega
      let g0 := g.coeff 0; let g1 := g.coeff (Finsupp.single 0 1)
      let g2 := g.coeff (Finsupp.single 1 1); let g3 := g.coeff (Finsupp.single 2 1)
      let h0 := h.coeff 0; let h1 := h.coeff (Finsupp.single 0 1)
      let h2_ := h.coeff (Finsupp.single 1 1); let h3 := h.coeff (Finsupp.single 2 1)
      have hg_ex : g = MvPolynomial.C g0 + MvPolynomial.C g1 * MvPolynomial.X 0 +
          MvPolynomial.C g2 * MvPolynomial.X 1 + MvPolynomial.C g3 * MvPolynomial.X 2 :=
        deg_le_one_expand g hg1.le
      have hh_ex : h = MvPolynomial.C h0 + MvPolynomial.C h1 * MvPolynomial.X 0 +
          MvPolynomial.C h2_ * MvPolynomial.X 1 + MvPolynomial.C h3 * MvPolynomial.X 2 :=
        deg_le_one_expand h hh1.le
      have hprod_eval : ∀ v : Fin 3 → k,
          A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2 - c * v 2 ^ 2 =
            (g0 + g1 * v 0 + g2 * v 1 + g3 * v 2) *
            (h0 + h1 * v 0 + h2_ * v 1 + h3 * v 2) := by
        intro v
        have := congrArg (MvPolynomial.eval v) hgh
        rw [hF_eval, map_mul, hg_ex, hh_ex] at this
        simpa using this
      -- Extract all 10 coefficients cleanly by evaluating at tiny points!
      have e0 := hprod_eval ![0, 0, 0]; simp at e0
      have e_lin : g0 = 0 ∧ h0 = 0 := by
        have h1p := hprod_eval ![1, 0, 0]; simp at h1p
        have h1m := hprod_eval ![-1, 0, 0]; simp at h1m
        have h2p := hprod_eval ![0, 1, 0]; simp at h2p
        have h2m := hprod_eval ![0, -1, 0]; simp at h2m
        have h3p := hprod_eval ![0, 0, 1]; simp at h3p
        have h3m := hprod_eval ![0, 0, -1]; simp at h3m
        have hg1h0 : g1 * h0 + g0 * h1 = 0 :=
          (mul_eq_zero.mp (show 2 * (g1 * h0 + g0 * h1) = 0 by linear_combination h1m - h1p)).resolve_left h2
        have hg2h0 : g2 * h0 + g0 * h2_ = 0 :=
          (mul_eq_zero.mp (show 2 * (g2 * h0 + g0 * h2_) = 0 by linear_combination h2m - h2p)).resolve_left h2
        have hg3h0 : g3 * h0 + g0 * h3 = 0 :=
          (mul_eq_zero.mp (show 2 * (g3 * h0 + g0 * h3) = 0 by linear_combination h3m - h3p)).resolve_left h2
        rcases e0 with hg0z | hh0z
        · refine ⟨hg0z, ?_⟩
          simp only [hg0z, zero_mul, add_zero] at hg1h0 hg2h0 hg3h0
          by_contra hh0nz
          have hg1z := (mul_eq_zero.mp hg1h0).resolve_right hh0nz
          have hg2z := (mul_eq_zero.mp hg2h0).resolve_right hh0nz
          have hg3z := (mul_eq_zero.mp hg3h0).resolve_right hh0nz
          have : g = 0 := by rw [hg_ex, hg0z, hg1z, hg2z, hg3z]; simp
          exact hg_ne this
        · refine ⟨?_, hh0z⟩
          simp only [hh0z, mul_zero, zero_add] at hg1h0 hg2h0 hg3h0
          by_contra hg0nz
          have hh1z := (mul_eq_zero.mp hg1h0).resolve_left hg0nz
          have hh2z := (mul_eq_zero.mp hg2h0).resolve_left hg0nz
          have hh3z := (mul_eq_zero.mp hg3h0).resolve_left hg0nz
          have : h = 0 := by rw [hh_ex, hh0z, hh1z, hh2z, hh3z]; simp
          exact hh_ne this
      obtain ⟨hg0z, hh0z⟩ := e_lin
      have e_sq : ∀ v : Fin 3 → k,
          A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2 - c * v 2 ^ 2 =
            (g1 * v 0 + g2 * v 1 + g3 * v 2) * (h1 * v 0 + h2_ * v 1 + h3 * v 2) := by
        intro v; simpa [hg0z, hh0z] using hprod_eval v
      have eA := e_sq ![1, 0, 0]; simp at eA
      have eC := e_sq ![0, 1, 0]; simp at eC
      have ec := e_sq ![0, 0, 1]; simp at ec
      have eB := e_sq ![1, 1, 0]; simp at eB
      have e02 := e_sq ![1, 0, 1]; simp at e02
      have e12 := e_sq ![0, 1, 1]; simp at e12
      have h2B : 2 * B = g1 * h2_ + g2 * h1 := by linear_combination eB - eA - eC
      have hg02 : g1 * h3 + g3 * h1 = 0 := by linear_combination -e02 + eA + ec
      have hg12 : g2 * h3 + g3 * h2_ = 0 := by linear_combination -e12 + eC + ec
      have hg3_ne : g3 ≠ 0 := fun hz => hc (by rw [hz, zero_mul] at ec; exact neg_eq_zero.mp ec)
      have hdet0 : g1 * h2_ - g2 * h1 = 0 := by
        have : g3 * (g1 * h2_ - g2 * h1) = 0 := by
          linear_combination g1 * hg12 - g2 * hg02
        exact (mul_eq_zero.mp this).resolve_left hg3_ne
      have h4disc : 4 * (A * C - B ^ 2) = 0 := by
        have hstep : 4 * (A * C - B ^ 2) = 4 * A * C - (2 * B) ^ 2 := by ring
        rw [hstep, eA, eC, h2B]
        linear_combination -(g1 * h2_ - g2 * h1) * hdet0
      have h4ne : (4 : k) ≠ 0 := by
        have : (4 : k) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      exact hdisc ((mul_eq_zero.mp h4disc).resolve_left h4ne)

set_option maxHeartbeats 800000 in
/-- The main geometric classification for a line `L_a` with `a 2 ≠ 0`. -/
private lemma line_class_a2 {k : Type*} [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (a : Fin 3 → k) (ha2 : a 2 ≠ 0) :
    let P_dual : Prop := q3 a = 0
    let P_tan : Prop := ∃! p : Projectivization k (Fin 3 → k),
      p ∈ conicP2 k ∧ p ∈ lineP2 a
    let P_lift : Prop := ∃ W : Submodule k (Fin 4 → k),
      Module.finrank k W = 2 ∧
      projLine3 W ⊆ quadricP3 k ∧
      (∀ q ∈ projLine3 W, dot3 a (proj3 q.rep) = 0) ∧
      (∀ p ∈ lineP2 a, ∃ q ∈ projLine3 W, ∃ hq : q ∈ quadricP3 k, piQ q hq = p)
    let P_two : Prop := ∃ W₁ W₂ : Submodule k (Fin 4 → k),
      Module.finrank k W₁ = 2 ∧
      Module.finrank k W₂ = 2 ∧
      W₁ ≠ W₂ ∧
      (∀ q : Projectivization k (Fin 4 → k),
        (∃ hq : q ∈ quadricP3 k, piQ q hq ∈ lineP2 a) ↔
          q ∈ projLine3 W₁ ∨ q ∈ projLine3 W₂)
    (P_dual ↔ P_tan) ∧
    (P_tan ↔ P_lift) ∧
    (P_lift ↔ P_two) ∧
    (¬ P_tan →
      ∃ (φ : (Fin 3 → k) ≃ₗ[k] planeSub a)
        (F : MvPolynomial (Fin 3) k),
        F.IsHomogeneous 2 ∧
        Irreducible F ∧
        (∀ v : Fin 3 → k, MvPolynomial.eval v F = 0 ↔ q4 (φ v).1 = 0) ∧
        (∀ v : Fin 3 → k,
          (∀ i : Fin 3, MvPolynomial.eval v (MvPolynomial.pderiv (R := k) i F) = 0) → v = 0)) := by
  intro P_dual P_tan P_lift P_two
  let ψ := planeEquiv ha2
  let A : k := a 2 ^ 2 + a 0 ^ 2
  let B : k := a 0 * a 1
  let C : k := a 2 ^ 2 + a 1 ^ 2
  let c : k := a 2 ^ 2
  have hc_ne : c ≠ 0 := pow_ne_zero 2 ha2
  have hdisc_eq : A * C - B ^ 2 = c * q3 a := by
    simp only [A, B, C, c, q3]; ring
  have hq4_ψ : ∀ v : Fin 3 → k,
      q4 (ψ v).1 = A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2 - c * v 2 ^ 2 := by
    intro v; simp [ψ, planeEquiv, q4, A, B, C, c]; ring
  have hq3_ψ : ∀ v : Fin 3 → k,
      q3 (proj3 (ψ v).1) = A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2 := by
    intro v; simp [ψ, planeEquiv, q3, proj3, A, B, C]; ring
  have h_pt_of_p : ∀ p : Projectivization k (Fin 3 → k), p ∈ lineP2 a →
      ∃ u v : k, (u ≠ 0 ∨ v ≠ 0) ∧ p.rep = proj3 (ψ ![u, v, 0]).1 := by
    intro p hp
    have hdp : dot3 a p.rep = 0 := hp
    refine ⟨p.rep 0 / a 2, p.rep 1 / a 2, ?_, ?_⟩
    · by_contra h0
      push_neg at h0
      have h00 : p.rep 0 = 0 := (div_eq_zero_iff.mp h0.1).resolve_right ha2
      have h01 : p.rep 1 = 0 := (div_eq_zero_iff.mp h0.2).resolve_right ha2
      have h02 : p.rep 2 = 0 := by
        simp only [dot3, h00, h01, mul_zero, zero_add] at hdp
        exact (mul_eq_zero.mp hdp).resolve_left ha2
      exact p.rep_nonzero (by ext i; fin_cases i <;> assumption)
    · ext i
      have hdp' : a 0 * p.rep 0 + a 1 * p.rep 1 + a 2 * p.rep 2 = 0 := hdp
      fin_cases i
      · simp [ψ, planeEquiv, proj3, mul_div_cancel₀ _ ha2]
      · simp [ψ, planeEquiv, proj3, mul_div_cancel₀ _ ha2]
      · simp [ψ, planeEquiv, proj3]; field_simp [ha2]; linear_combination hdp'
  have h_two_to_lift : P_two → P_lift := by
    rintro ⟨W₁, W₂, hdim1, _, _, hiff⟩
    refine ⟨W₁, hdim1, ?_, ?_, ?_⟩
    · intro q hq
      exact ((hiff q).mpr (Or.inl hq)).1
    · intro q hq
      obtain ⟨hqQ, hqL⟩ := (hiff q).mpr (Or.inl hq)
      exact (piQ_mem_lineP2 a q hqQ).mp hqL
    · intro p hp
      let H : Submodule k (Fin 3 → k) :=
        { carrier := { x | dot3 a x = 0 }
          zero_mem' := by simp [dot3]
          add_mem' := fun hx hy => by simp [dot3] at hx hy ⊢; linear_combination hx + hy
          smul_mem' := fun r x hx => by simp [dot3] at hx ⊢; linear_combination r * hx }
      have hdimH : Module.finrank k H = 2 := by
        let dotL : (Fin 3 → k) →ₗ[k] k :=
          { toFun := dot3 a
            map_add' := fun x y => by simp [dot3]; ring
            map_smul' := fun r x => by simp [dot3]; ring }
        have hker : LinearMap.ker dotL = H := by ext x; rfl
        have hsurj : Function.Surjective dotL := fun r =>
          ⟨![0, 0, r / a 2], by simp [dotL, dot3]; field_simp [ha2]⟩
        have hrk := LinearMap.finrank_range_add_finrank_ker dotL
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
          hker, Module.finrank_pi k] at hrk
        simp at hrk; omega
      let prL : W₁ →ₗ[k] H :=
        { toFun := fun v => ⟨proj3 v.1, by
            by_cases hv : v.1 = 0
            · simp [hv, proj3, H, dot3]
            · have hqW : Projectivization.mk k v.1 hv ∈ projLine3 W₁ :=
                (mem_projLine3_mk W₁ hv).mpr v.2
              obtain ⟨hqQ, hqL⟩ := (hiff _).mpr (Or.inl hqW)
              have hpr := proj3_ne_zero_of_q4 hv ((mem_quadricP3_mk hv).mp hqQ)
              rw [piQ_mk hv hqQ hpr, mem_lineP2_mk] at hqL
              exact hqL⟩
          map_add' := fun u v => by apply Subtype.ext; ext i; fin_cases i <;> simp [proj3]
          map_smul' := fun r v => by apply Subtype.ext; ext i; fin_cases i <;> simp [proj3] }
      have hpr_inj : Function.Injective prL := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        by_contra hv0
        have hv1 : v.1 ≠ 0 := fun h => hv0 (Subtype.ext h)
        have hqW : Projectivization.mk k v.1 hv1 ∈ projLine3 W₁ :=
          (mem_projLine3_mk W₁ hv1).mpr v.2
        have hqQ : Projectivization.mk k v.1 hv1 ∈ quadricP3 k :=
          ((hiff _).mpr (Or.inl hqW)).1
        exact proj3_ne_zero_of_q4 hv1 ((mem_quadricP3_mk hv1).mp hqQ) (congrArg Subtype.val hv)
      have hpr_surj : Function.Surjective prL :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdim1, hdimH])).mp hpr_inj
      obtain ⟨⟨v, hvW⟩, hv_eq⟩ := hpr_surj ⟨p.rep, hp⟩
      have hvp : proj3 v = p.rep := congrArg Subtype.val hv_eq
      have hv0 : v ≠ 0 := fun h => p.rep_nonzero (by rw [← hvp, h]; ext i; fin_cases i <;> simp [proj3])
      have hqW : Projectivization.mk k v hv0 ∈ projLine3 W₁ := (mem_projLine3_mk W₁ hv0).mpr hvW
      have hqQ : Projectivization.mk k v hv0 ∈ quadricP3 k := ((hiff _).mpr (Or.inl hqW)).1
      refine ⟨Projectivization.mk k v hv0, hqW, hqQ, ?_⟩
      have hpr := proj3_ne_zero_of_q4 hv0 ((mem_quadricP3_mk hv0).mp hqQ)
      rw [piQ_mk hv0 hqQ hpr]
      exact ((Projectivization.mk_eq_mk_iff k (proj3 v) p.rep hpr p.rep_nonzero).mpr
        ⟨1, by simpa using hvp.symm⟩).trans p.mk_rep
  -- Split into tangent (q3 a = 0) and non-tangent (q3 a ≠ 0)
  by_cases hdual : q3 a = 0
  · have hAC : A * C = B ^ 2 := by linear_combination hdisc_eq + c * hdual
    have hAC_ne : A ≠ 0 ∨ C ≠ 0 := by
      by_contra h0; push_neg at h0
      have hB0 : B = 0 := sq_eq_zero_iff.mp (by rw [← hAC, h0.1, zero_mul])
      rcases mul_eq_zero.mp hB0 with ha0 | ha1
      · exact hc_ne (by simpa [A, c, ha0] using h0.1)
      · exact hc_ne (by simpa [C, c, ha1] using h0.2)
    have hPtan : P_tan := by
      rcases hAC_ne with hA | hC
      · let x₀ : Fin 3 → k := proj3 (ψ ![-B, A, 0]).1
        have hx0_ne : x₀ ≠ 0 := by
          intro h0
          have h1 : a 2 * A = 0 := by simpa [x₀, ψ, planeEquiv, proj3] using congr_fun h0 1
          exact mul_ne_zero ha2 hA h1
        refine ⟨Projectivization.mk k x₀ hx0_ne, ?_, ?_⟩
        · refine ⟨(mem_conicP2_mk hx0_ne).mpr ?_, (mem_lineP2_mk a hx0_ne).mpr ?_⟩
          · rw [show x₀ = proj3 (ψ ![-B, A, 0]).1 from rfl, hq3_ψ]
            simp; linear_combination A * hAC
          · exact (ψ ![-B, A, 0]).2
        · intro p ⟨hpC, hpL⟩
          obtain ⟨u, v, huv, hp_rep⟩ := h_pt_of_p p hpL
          have hq : A * u ^ 2 + 2 * B * u * v + C * v ^ 2 = 0 := by
            have := hpC; change q3 p.rep = 0 at this
            rw [hp_rep, hq3_ψ] at this; simpa using this
          have hlin : A * u + B * v = 0 := sq_eq_zero_iff.mp (by linear_combination A * hq - v ^ 2 * hAC)
          have hv_ne : v ≠ 0 := by
            intro hv0; simp [hv0] at hlin
            exact huv.elim (fun hu0 => hu0 (hlin.resolve_left hA)) (fun hv => hv hv0)
          have hvec : (v / A) • ![-B, A, 0] = ![u, v, 0] := by
            ext i; fin_cases i
            · simp; field_simp [hA]; linear_combination -hlin
            · simp; field_simp [hA]
            · simp
          rw [← p.mk_rep]
          have hpr_rep : p.rep = (v / A) • x₀ := by
            rw [hp_rep]
            change proj3 (ψ ![u, v, 0]).1 = (v / A) • proj3 (ψ ![-B, A, 0]).1
            rw [← proj3_smul, ← Submodule.coe_smul_of_tower, ← map_smul, hvec]
          exact (Projectivization.mk_eq_mk_iff k p.rep x₀ p.rep_nonzero hx0_ne).mpr
            ⟨Units.mk0 (v / A) (div_ne_zero hv_ne hA), hpr_rep.symm⟩
      · let x₀ : Fin 3 → k := proj3 (ψ ![C, -B, 0]).1
        have hx0_ne : x₀ ≠ 0 := by
          intro h0
          have h1 : a 2 * C = 0 := by simpa [x₀, ψ, planeEquiv, proj3] using congr_fun h0 0
          exact mul_ne_zero ha2 hC h1
        refine ⟨Projectivization.mk k x₀ hx0_ne, ?_, ?_⟩
        · refine ⟨(mem_conicP2_mk hx0_ne).mpr ?_, (mem_lineP2_mk a hx0_ne).mpr ?_⟩
          · rw [show x₀ = proj3 (ψ ![C, -B, 0]).1 from rfl, hq3_ψ]
            simp; linear_combination C * hAC
          · exact (ψ ![C, -B, 0]).2
        · intro p ⟨hpC, hpL⟩
          obtain ⟨u, v, huv, hp_rep⟩ := h_pt_of_p p hpL
          have hq : A * u ^ 2 + 2 * B * u * v + C * v ^ 2 = 0 := by
            have := hpC; change q3 p.rep = 0 at this
            rw [hp_rep, hq3_ψ] at this; simpa using this
          have hlin : B * u + C * v = 0 := sq_eq_zero_iff.mp (by linear_combination C * hq - u ^ 2 * hAC)
          have hu_ne : u ≠ 0 := by
            intro hu0; simp [hu0] at hlin
            exact huv.elim (fun hu => hu hu0) (fun hv0 => hv0 (hlin.resolve_left hC))
          have hvec : (u / C) • ![C, -B, 0] = ![u, v, 0] := by
            ext i; fin_cases i
            · simp; field_simp [hC]
            · simp; field_simp [hC]; linear_combination -hlin
            · simp
          rw [← p.mk_rep]
          have hpr_rep : p.rep = (u / C) • x₀ := by
            rw [hp_rep]
            change proj3 (ψ ![u, v, 0]).1 = (u / C) • proj3 (ψ ![C, -B, 0]).1
            rw [← proj3_smul, ← Submodule.coe_smul_of_tower, ← map_smul, hvec]
          exact (Projectivization.mk_eq_mk_iff k p.rep x₀ p.rep_nonzero hx0_ne).mpr
            ⟨Units.mk0 (u / C) (div_ne_zero hu_ne hC), hpr_rep.symm⟩
    have hPtwo : P_two := by
      rcases hAC_ne with hA | hC
      · obtain ⟨s, hs⟩ := exists_sq_eq (A * c)
        have hs_ne : s ≠ 0 := fun h0 => mul_ne_zero hA hc_ne (by rw [← hs, h0]; ring)
        let e₁ : Fin 3 → k := ![-B, A, 0]
        let ep : Fin 3 → k := ![s, 0, A]
        let em : Fin 3 → k := ![-s, 0, A]
        let v₁ := (ψ e₁).1; let vp := (ψ ep).1; let vm := (ψ em).1
        let W₁ : Submodule k (Fin 4 → k) := Submodule.span k {v₁, vp}
        let W₂ : Submodule k (Fin 4 → k) := Submodule.span k {v₁, vm}
        have hψ_inj : Function.Injective (fun v : Fin 3 → k => (ψ v).1) :=
          fun u v h => ψ.injective (Subtype.ext h)
        have hW1_dim : Module.finrank k W₁ = 2 := finrank_span_two fun c₁ c₂ h => by
          have : c₁ • e₁ + c₂ • ep = 0 := hψ_inj (by
            change (ψ (c₁ • e₁ + c₂ • ep)).1 = (ψ 0).1
            simp only [map_add, map_smul, map_zero, Submodule.coe_add, Submodule.coe_smul_of_tower]
            exact h)
          have h2c : c₂ * A = 0 := by simpa [e₁, ep] using congr_fun this 2
          have hc2 : c₂ = 0 := (mul_eq_zero.mp h2c).resolve_right hA
          have h1c : c₁ * A = 0 := by simpa [e₁, ep, hc2] using congr_fun this 1
          exact ⟨(mul_eq_zero.mp h1c).resolve_right hA, hc2⟩
        have hW2_dim : Module.finrank k W₂ = 2 := finrank_span_two fun c₁ c₂ h => by
          have : c₁ • e₁ + c₂ • em = 0 := hψ_inj (by
            change (ψ (c₁ • e₁ + c₂ • em)).1 = (ψ 0).1
            simp only [map_add, map_smul, map_zero, Submodule.coe_add, Submodule.coe_smul_of_tower]
            exact h)
          have h2c : c₂ * A = 0 := by simpa [e₁, em] using congr_fun this 2
          have hc2 : c₂ = 0 := (mul_eq_zero.mp h2c).resolve_right hA
          have h1c : c₁ * A = 0 := by simpa [e₁, em, hc2] using congr_fun this 1
          exact ⟨(mul_eq_zero.mp h1c).resolve_right hA, hc2⟩
        have hmem_W1 : ∀ v : Fin 3 → k,
            (ψ v).1 ∈ W₁ ↔ A * v 0 + B * v 1 - s * v 2 = 0 := by
          intro v; constructor
          · intro hv
            rcases Submodule.mem_span_pair.mp hv with ⟨c₁, c₂, hc⟩
            have hv_eq : c₁ • e₁ + c₂ • ep = v := hψ_inj (by
              change (ψ (c₁ • e₁ + c₂ • ep)).1 = (ψ v).1
              simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower]
              exact hc)
            rw [← hv_eq]; simp [e₁, ep]; ring
          · intro hv
            refine Submodule.mem_span_pair.mpr ⟨v 1 / A, v 2 / A, ?_⟩
            change ((v 1 / A) • ψ e₁ + (v 2 / A) • ψ ep).1 = (ψ v).1
            rw [← map_smul, ← map_smul, ← map_add]
            congr 2; ext i; fin_cases i
            · simp [e₁, ep]; field_simp [hA]; linear_combination -hv
            · simp [e₁, ep]; field_simp [hA]
            · simp [e₁, ep]; field_simp [hA]
        have hmem_W2 : ∀ v : Fin 3 → k,
            (ψ v).1 ∈ W₂ ↔ A * v 0 + B * v 1 + s * v 2 = 0 := by
          intro v; constructor
          · intro hv
            rcases Submodule.mem_span_pair.mp hv with ⟨c₁, c₂, hc⟩
            have hv_eq : c₁ • e₁ + c₂ • em = v := hψ_inj (by
              change (ψ (c₁ • e₁ + c₂ • em)).1 = (ψ v).1
              simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower]
              exact hc)
            rw [← hv_eq]; simp [e₁, em]; ring
          · intro hv
            refine Submodule.mem_span_pair.mpr ⟨v 1 / A, v 2 / A, ?_⟩
            change ((v 1 / A) • ψ e₁ + (v 2 / A) • ψ em).1 = (ψ v).1
            rw [← map_smul, ← map_smul, ← map_add]
            congr 2; ext i; fin_cases i
            · simp [e₁, em]; field_simp [hA]; linear_combination -hv
            · simp [e₁, em]; field_simp [hA]
            · simp [e₁, em]; field_simp [hA]
        have hWne : W₁ ≠ W₂ := by
          intro heq
          have hmem : vp ∈ W₂ := heq ▸ Submodule.subset_span (by simp)
          have h0 := (hmem_W2 ep).mp hmem
          simp [ep] at h0
          exact mul_ne_zero (mul_ne_zero h2 hA) hs_ne (by linear_combination h0)
        refine ⟨W₁, W₂, hW1_dim, hW2_dim, hWne, ?_⟩
        intro q
        have hdot_W1 : ∀ p ∈ W₁, dot3 a (proj3 p) = 0 := fun p hp => by
          rcases Submodule.mem_span_pair.mp hp with ⟨c₁, c₂, rfl⟩
          have := (ψ (c₁ • e₁ + c₂ • ep)).2
          simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower] at this
          exact this
        have hdot_W2 : ∀ p ∈ W₂, dot3 a (proj3 p) = 0 := fun p hp => by
          rcases Submodule.mem_span_pair.mp hp with ⟨c₁, c₂, rfl⟩
          have := (ψ (c₁ • e₁ + c₂ • em)).2
          simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower] at this
          exact this
        constructor
        · rintro ⟨hqQ, hqL⟩
          have hd : dot3 a (proj3 q.rep) = 0 := (piQ_mem_lineP2 a q hqQ).mp hqL
          let v := ψ.symm ⟨q.rep, hd⟩
          have hv_eq : (ψ v).1 = q.rep := congrArg Subtype.val (ψ.apply_symm_apply ⟨q.rep, hd⟩)
          have hq4 : q4 (ψ v).1 = 0 := by rw [hv_eq]; exact hqQ
          rw [hq4_ψ] at hq4
          have hfac : (A * v 0 + B * v 1 - s * v 2) * (A * v 0 + B * v 1 + s * v 2) = 0 := by
            linear_combination A * hq4 - v 1 ^ 2 * hAC - v 2 ^ 2 * hs
          rcases mul_eq_zero.mp hfac with hf1 | hf2
          · left; change q.rep ∈ W₁; rw [← hv_eq]; exact (hmem_W1 v).mpr hf1
          · right; change q.rep ∈ W₂; rw [← hv_eq]; exact (hmem_W2 v).mpr hf2
        · intro hmem
          rcases hmem with h1 | h2m
          · have hd := hdot_W1 q.rep h1
            let v := ψ.symm ⟨q.rep, hd⟩
            have hv_eq : (ψ v).1 = q.rep := congrArg Subtype.val (ψ.apply_symm_apply ⟨q.rep, hd⟩)
            have hf1 := (hmem_W1 v).mp (by rw [hv_eq]; exact h1)
            have hqQ : q ∈ quadricP3 k := by
              change q4 q.rep = 0; rw [← hv_eq, hq4_ψ]
              have : A * (A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2 - c * v 2 ^ 2) = 0 := by
                linear_combination (A * v 0 + B * v 1 + s * v 2) * hf1 + v 1 ^ 2 * hAC + v 2 ^ 2 * hs
              exact (mul_eq_zero.mp this).resolve_left hA
            exact ⟨hqQ, (piQ_mem_lineP2 a q hqQ).mpr hd⟩
          · have hd := hdot_W2 q.rep h2m
            let v := ψ.symm ⟨q.rep, hd⟩
            have hv_eq : (ψ v).1 = q.rep := congrArg Subtype.val (ψ.apply_symm_apply ⟨q.rep, hd⟩)
            have hf2 := (hmem_W2 v).mp (by rw [hv_eq]; exact h2m)
            have hqQ : q ∈ quadricP3 k := by
              change q4 q.rep = 0; rw [← hv_eq, hq4_ψ]
              have : A * (A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2 - c * v 2 ^ 2) = 0 := by
                linear_combination (A * v 0 + B * v 1 - s * v 2) * hf2 + v 1 ^ 2 * hAC + v 2 ^ 2 * hs
              exact (mul_eq_zero.mp this).resolve_left hA
            exact ⟨hqQ, (piQ_mem_lineP2 a q hqQ).mpr hd⟩
      · obtain ⟨s, hs⟩ := exists_sq_eq (C * c)
        have hs_ne : s ≠ 0 := fun h0 => mul_ne_zero hC hc_ne (by rw [← hs, h0]; ring)
        let e₁ : Fin 3 → k := ![C, -B, 0]
        let ep : Fin 3 → k := ![0, s, C]
        let em : Fin 3 → k := ![0, -s, C]
        let v₁ := (ψ e₁).1; let vp := (ψ ep).1; let vm := (ψ em).1
        let W₁ : Submodule k (Fin 4 → k) := Submodule.span k {v₁, vp}
        let W₂ : Submodule k (Fin 4 → k) := Submodule.span k {v₁, vm}
        have hψ_inj : Function.Injective (fun v : Fin 3 → k => (ψ v).1) :=
          fun u v h => ψ.injective (Subtype.ext h)
        have hW1_dim : Module.finrank k W₁ = 2 := finrank_span_two fun c₁ c₂ h => by
          have : c₁ • e₁ + c₂ • ep = 0 := hψ_inj (by
            change (ψ (c₁ • e₁ + c₂ • ep)).1 = (ψ 0).1
            simp only [map_add, map_smul, map_zero, Submodule.coe_add, Submodule.coe_smul_of_tower]
            exact h)
          have h2c : c₂ * C = 0 := by simpa [e₁, ep] using congr_fun this 2
          have hc2 : c₂ = 0 := (mul_eq_zero.mp h2c).resolve_right hC
          have h0c : c₁ * C = 0 := by simpa [e₁, ep, hc2] using congr_fun this 0
          exact ⟨(mul_eq_zero.mp h0c).resolve_right hC, hc2⟩
        have hW2_dim : Module.finrank k W₂ = 2 := finrank_span_two fun c₁ c₂ h => by
          have : c₁ • e₁ + c₂ • em = 0 := hψ_inj (by
            change (ψ (c₁ • e₁ + c₂ • em)).1 = (ψ 0).1
            simp only [map_add, map_smul, map_zero, Submodule.coe_add, Submodule.coe_smul_of_tower]
            exact h)
          have h2c : c₂ * C = 0 := by simpa [e₁, em] using congr_fun this 2
          have hc2 : c₂ = 0 := (mul_eq_zero.mp h2c).resolve_right hC
          have h0c : c₁ * C = 0 := by simpa [e₁, em, hc2] using congr_fun this 0
          exact ⟨(mul_eq_zero.mp h0c).resolve_right hC, hc2⟩
        have hmem_W1 : ∀ v : Fin 3 → k,
            (ψ v).1 ∈ W₁ ↔ B * v 0 + C * v 1 - s * v 2 = 0 := by
          intro v; constructor
          · intro hv
            rcases Submodule.mem_span_pair.mp hv with ⟨c₁, c₂, hc⟩
            have hv_eq : c₁ • e₁ + c₂ • ep = v := hψ_inj (by
              change (ψ (c₁ • e₁ + c₂ • ep)).1 = (ψ v).1
              simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower]
              exact hc)
            rw [← hv_eq]; simp [e₁, ep]; ring
          · intro hv
            refine Submodule.mem_span_pair.mpr ⟨v 0 / C, v 2 / C, ?_⟩
            change ((v 0 / C) • ψ e₁ + (v 2 / C) • ψ ep).1 = (ψ v).1
            rw [← map_smul, ← map_smul, ← map_add]
            congr 2; ext i; fin_cases i
            · simp [e₁, ep]; field_simp [hC]
            · simp [e₁, ep]; field_simp [hC]; linear_combination -hv
            · simp [e₁, ep]; field_simp [hC]
        have hmem_W2 : ∀ v : Fin 3 → k,
            (ψ v).1 ∈ W₂ ↔ B * v 0 + C * v 1 + s * v 2 = 0 := by
          intro v; constructor
          · intro hv
            rcases Submodule.mem_span_pair.mp hv with ⟨c₁, c₂, hc⟩
            have hv_eq : c₁ • e₁ + c₂ • em = v := hψ_inj (by
              change (ψ (c₁ • e₁ + c₂ • em)).1 = (ψ v).1
              simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower]
              exact hc)
            rw [← hv_eq]; simp [e₁, em]; ring
          · intro hv
            refine Submodule.mem_span_pair.mpr ⟨v 0 / C, v 2 / C, ?_⟩
            change ((v 0 / C) • ψ e₁ + (v 2 / C) • ψ em).1 = (ψ v).1
            rw [← map_smul, ← map_smul, ← map_add]
            congr 2; ext i; fin_cases i
            · simp [e₁, em]; field_simp [hC]
            · simp [e₁, em]; field_simp [hC]; linear_combination -hv
            · simp [e₁, em]; field_simp [hC]
        have hWne : W₁ ≠ W₂ := by
          intro heq
          have hmem : vp ∈ W₂ := heq ▸ Submodule.subset_span (by simp)
          have h0 := (hmem_W2 ep).mp hmem
          simp [ep] at h0
          exact mul_ne_zero (mul_ne_zero h2 hC) hs_ne (by linear_combination h0)
        refine ⟨W₁, W₂, hW1_dim, hW2_dim, hWne, ?_⟩
        intro q
        have hdot_W1 : ∀ p ∈ W₁, dot3 a (proj3 p) = 0 := fun p hp => by
          rcases Submodule.mem_span_pair.mp hp with ⟨c₁, c₂, rfl⟩
          have := (ψ (c₁ • e₁ + c₂ • ep)).2
          simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower] at this
          exact this
        have hdot_W2 : ∀ p ∈ W₂, dot3 a (proj3 p) = 0 := fun p hp => by
          rcases Submodule.mem_span_pair.mp hp with ⟨c₁, c₂, rfl⟩
          have := (ψ (c₁ • e₁ + c₂ • em)).2
          simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower] at this
          exact this
        constructor
        · rintro ⟨hqQ, hqL⟩
          have hd : dot3 a (proj3 q.rep) = 0 := (piQ_mem_lineP2 a q hqQ).mp hqL
          let v := ψ.symm ⟨q.rep, hd⟩
          have hv_eq : (ψ v).1 = q.rep := congrArg Subtype.val (ψ.apply_symm_apply ⟨q.rep, hd⟩)
          have hq4 : q4 (ψ v).1 = 0 := by rw [hv_eq]; exact hqQ
          rw [hq4_ψ] at hq4
          have hfac : (B * v 0 + C * v 1 - s * v 2) * (B * v 0 + C * v 1 + s * v 2) = 0 := by
            linear_combination C * hq4 - v 0 ^ 2 * hAC - v 2 ^ 2 * hs
          rcases mul_eq_zero.mp hfac with hf1 | hf2
          · left; change q.rep ∈ W₁; rw [← hv_eq]; exact (hmem_W1 v).mpr hf1
          · right; change q.rep ∈ W₂; rw [← hv_eq]; exact (hmem_W2 v).mpr hf2
        · intro hmem
          rcases hmem with h1 | h2m
          · have hd := hdot_W1 q.rep h1
            let v := ψ.symm ⟨q.rep, hd⟩
            have hv_eq : (ψ v).1 = q.rep := congrArg Subtype.val (ψ.apply_symm_apply ⟨q.rep, hd⟩)
            have hf1 := (hmem_W1 v).mp (by rw [hv_eq]; exact h1)
            have hqQ : q ∈ quadricP3 k := by
              change q4 q.rep = 0; rw [← hv_eq, hq4_ψ]
              have : C * (A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2 - c * v 2 ^ 2) = 0 := by
                linear_combination (B * v 0 + C * v 1 + s * v 2) * hf1 + v 0 ^ 2 * hAC + v 2 ^ 2 * hs
              exact (mul_eq_zero.mp this).resolve_left hC
            exact ⟨hqQ, (piQ_mem_lineP2 a q hqQ).mpr hd⟩
          · have hd := hdot_W2 q.rep h2m
            let v := ψ.symm ⟨q.rep, hd⟩
            have hv_eq : (ψ v).1 = q.rep := congrArg Subtype.val (ψ.apply_symm_apply ⟨q.rep, hd⟩)
            have hf2 := (hmem_W2 v).mp (by rw [hv_eq]; exact h2m)
            have hqQ : q ∈ quadricP3 k := by
              change q4 q.rep = 0; rw [← hv_eq, hq4_ψ]
              have : C * (A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2 - c * v 2 ^ 2) = 0 := by
                linear_combination (B * v 0 + C * v 1 - s * v 2) * hf2 + v 0 ^ 2 * hAC + v 2 ^ 2 * hs
              exact (mul_eq_zero.mp this).resolve_left hC
            exact ⟨hqQ, (piQ_mem_lineP2 a q hqQ).mpr hd⟩
    have hPlift : P_lift := h_two_to_lift hPtwo
    exact ⟨⟨fun _ => hPtan, fun _ => hdual⟩,
           ⟨fun _ => hPlift, fun _ => hPtan⟩,
           ⟨fun _ => hPtwo, fun _ => hPlift⟩,
           fun hnt => (hnt hPtan).elim⟩
  · -- Non-tangent case: q3 a ≠ 0
    have hdisc_ne : A * C - B ^ 2 ≠ 0 := by
      rw [hdisc_eq]; exact mul_ne_zero hc_ne hdual
    have hnot_tan : ¬ P_tan := by
      rintro ⟨p₀, _, huniq⟩
      by_cases hA : A = 0
      · have hB_ne : B ≠ 0 := fun hB => hdisc_ne (by simp [hA, hB])
        let x1 := proj3 (ψ ![1, 0, 0]).1
        let x2 := proj3 (ψ ![-C, 2 * B, 0]).1
        have hx1 : x1 ≠ 0 := fun h0 => ha2 (by simpa [x1, ψ, planeEquiv, proj3] using congr_fun h0 0)
        have hx2 : x2 ≠ 0 := fun h0 =>
          mul_ne_zero (mul_ne_zero ha2 h2) hB_ne (by
            have := congr_fun h0 1
            change a 2 * (2 * B) = 0 at this; linear_combination this)
        have h1 : Projectivization.mk k x1 hx1 = p₀ := huniq _ ⟨
          (mem_conicP2_mk hx1).mpr (by rw [show x1 = proj3 (ψ ![1, 0, 0]).1 from rfl, hq3_ψ]; simp [hA]),
          (mem_lineP2_mk a hx1).mpr (ψ ![1, 0, 0]).2⟩
        have h2p : Projectivization.mk k x2 hx2 = p₀ := huniq _ ⟨
          (mem_conicP2_mk hx2).mpr (by rw [show x2 = proj3 (ψ ![-C, 2 * B, 0]).1 from rfl, hq3_ψ]; simp [hA]; ring),
          (mem_lineP2_mk a hx2).mpr (ψ ![-C, 2 * B, 0]).2⟩
        obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff k x1 x2 hx1 hx2).mp (h1.trans h2p.symm)
        have hc2 : (u : k) * (a 2 * (2 * B)) = 0 := by
          simpa [x1, x2, ψ, planeEquiv, proj3, Units.smul_def, smul_eq_mul] using congr_fun hu 1
        exact mul_ne_zero (mul_ne_zero ha2 h2) hB_ne (by linear_combination Or.resolve_left (mul_eq_zero.mp hc2) u.ne_zero)
      · obtain ⟨t, ht⟩ := exists_sq_eq (B ^ 2 - A * C)
        have ht_ne : t ≠ 0 := fun h0 => hdisc_ne (by rw [h0, zero_pow (by norm_num)] at ht; linear_combination ht)
        let x1 := proj3 (ψ ![-B + t, A, 0]).1
        let x2 := proj3 (ψ ![-B - t, A, 0]).1
        have hx1 : x1 ≠ 0 := fun h0 =>
          mul_ne_zero ha2 hA (by simpa [x1, ψ, planeEquiv, proj3] using congr_fun h0 1)
        have hx2 : x2 ≠ 0 := fun h0 =>
          mul_ne_zero ha2 hA (by simpa [x2, ψ, planeEquiv, proj3] using congr_fun h0 1)
        have h1 : Projectivization.mk k x1 hx1 = p₀ := huniq _ ⟨
          (mem_conicP2_mk hx1).mpr (by
            rw [show x1 = _ from rfl, hq3_ψ]; simp
            exact (mul_eq_zero.mp (show A * (A * (-B + t) ^ 2 + 2 * B * (-B + t) * A + C * A ^ 2) = 0
              by linear_combination A ^ 2 * ht)).resolve_left hA),
          (mem_lineP2_mk a hx1).mpr (ψ ![-B + t, A, 0]).2⟩
        have h2p : Projectivization.mk k x2 hx2 = p₀ := huniq _ ⟨
          (mem_conicP2_mk hx2).mpr (by
            rw [show x2 = _ from rfl, hq3_ψ]; simp
            exact (mul_eq_zero.mp (show A * (A * (-B - t) ^ 2 + 2 * B * (-B - t) * A + C * A ^ 2) = 0
              by linear_combination A ^ 2 * ht)).resolve_left hA),
          (mem_lineP2_mk a hx2).mpr (ψ ![-B - t, A, 0]).2⟩
        obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff k x1 x2 hx1 hx2).mp (h1.trans h2p.symm)
        have hc0 : (u : k) * (a 2 * (-B - t)) = a 2 * (-B + t) := by
          simpa [x1, x2, ψ, planeEquiv, proj3, Units.smul_def, smul_eq_mul] using congr_fun hu 0
        have hc1 : (u : k) * (a 2 * A) = a 2 * A := by
          simpa [x1, x2, ψ, planeEquiv, proj3, Units.smul_def, smul_eq_mul] using congr_fun hu 1
        have hu1 : (u : k) = 1 :=
          mul_right_cancel₀ (mul_ne_zero ha2 hA) (by simpa using hc1)
        rw [hu1, one_mul] at hc0
        exact mul_ne_zero (mul_ne_zero ha2 h2) ht_ne (by linear_combination -hc0)
    have hnot_lift : ¬ P_lift := by
      rintro ⟨W, hWdim, hWQ, hWL, _⟩
      let inc : Submodule k (planeSub a) :=
        { carrier := {p | p.1 ∈ W}
          zero_mem' := W.zero_mem
          add_mem' := fun hx hy => W.add_mem hx hy
          smul_mem' := fun r _ hx => W.smul_mem r hx }
      let U : Submodule k (Fin 3 → k) := inc.map ψ.symm.toLinearMap
      have hU_mem : ∀ v : Fin 3 → k, v ∈ U ↔ (ψ v).1 ∈ W := by
        intro v; simp [U, inc]
      have hU_dim : Module.finrank k U = 2 := by
        have hinc_eq : Module.finrank k inc = Module.finrank k W := by
          let f : inc →ₗ[k] W :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          let g : W →ₗ[k] inc :=
            { toFun := fun w => ⟨⟨w.1, by
                by_cases hw : w.1 = 0
                · simp [hw, proj3, dot3]
                · have hqW := (mem_projLine3_mk W hw).mpr w.2
                  have hqQ := hWQ hqW
                  have hpr := proj3_ne_zero_of_q4 hw ((mem_quadricP3_mk hw).mp hqQ)
                  have hL := (piQ_mem_lineP2 a _ hqQ).mpr (hWL _ hqW)
                  rw [piQ_mk hw hqQ hpr, mem_lineP2_mk] at hL
                  exact hL⟩, w.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          exact (LinearEquiv.ofLinearMap f g (by ext; rfl) (by ext; rfl)).finrank_eq
        have := (ψ.symm.submoduleMap inc).symm.finrank_eq
        rw [this, hinc_eq, hWdim]
      have hU_iso : ∀ v ∈ U, A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2 - c * v 2 ^ 2 = 0 := by
        intro v hv
        rw [← hq4_ψ]
        by_cases hv0 : (ψ v).1 = 0
        · simp [hv0, q4]
        · exact (mem_quadricP3_mk hv0).mp (hWQ ((mem_projLine3_mk W hv0).mpr ((hU_mem v).mp hv)))
      let mLin : (Fin 3 → k) →ₗ[k] (Fin 3 → k) :=
        { toFun := fun v => ![A * v 0 + B * v 1, B * v 0 + C * v 1, -c * v 2]
          map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
      have hm_inj : Function.Injective mLin := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have h0 : A * v 0 + B * v 1 = 0 := by simpa [mLin] using congr_fun hv 0
        have h1 : B * v 0 + C * v 1 = 0 := by simpa [mLin] using congr_fun hv 1
        have h2v : -c * v 2 = 0 := by simpa [mLin] using congr_fun hv 2
        have hv0 : v 0 = 0 :=
          (mul_eq_zero.mp (show (A * C - B ^ 2) * v 0 = 0 by linear_combination C * h0 - B * h1)).resolve_left hdisc_ne
        have hv1 : v 1 = 0 :=
          (mul_eq_zero.mp (show (A * C - B ^ 2) * v 1 = 0 by linear_combination A * h1 - B * h0)).resolve_left hdisc_ne
        have hv2 : v 2 = 0 := (mul_eq_zero.mp h2v).resolve_left (neg_ne_zero.mpr hc_ne)
        ext i; fin_cases i <;> assumption
      let bU := Module.finBasisOfFinrankEq k U hU_dim
      let x1 : Fin 3 → k := (bU 0).1
      let x2 : Fin 3 → k := (bU 1).1
      have hli : ∀ r1 r2 : k, r1 • x1 + r2 • x2 = 0 → r1 = 0 ∧ r2 = 0 := by
        intro r1 r2 hr
        have hsub : r1 • bU 0 + r2 • bU 1 = 0 := Subtype.ext hr
        have := Fintype.linearIndependent_iff.mp bU.linearIndependent ![r1, r2]
          (by simpa [Fin.sum_univ_two] using hsub)
        exact ⟨this 0, this 1⟩
      let ev : (Fin 3 → k) →ₗ[k] (Fin 2 → k) :=
        { toFun := fun w => ![x1 0 * w 0 + x1 1 * w 1 + x1 2 * w 2,
                              x2 0 * w 0 + x2 1 * w 1 + x2 2 * w 2]
          map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
      have hsub_ker : U.map mLin ≤ LinearMap.ker ev := by
        rintro _ ⟨y, hy, rfl⟩
        have hpol : ∀ x ∈ U, x 0 * mLin y 0 + x 1 * mLin y 1 + x 2 * mLin y 2 = 0 := by
          intro x hx
          have hxy := hU_iso (x + y) (U.add_mem hx hy)
          have hxx := hU_iso x hx
          have hyy := hU_iso y hy
          have h2dot : 2 * (x 0 * mLin y 0 + x 1 * mLin y 1 + x 2 * mLin y 2) = 0 := by
            simp only [mLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at *
            linear_combination hxy - hxx - hyy
          exact (mul_eq_zero.mp h2dot).resolve_left h2
        rw [LinearMap.mem_ker]
        ext i; fin_cases i
        · exact hpol x1 (bU 0).2
        · exact hpol x2 (bU 1).2
      have hminor :
          x1 0 * x2 1 - x1 1 * x2 0 ≠ 0 ∨
          x1 0 * x2 2 - x1 2 * x2 0 ≠ 0 ∨
          x1 1 * x2 2 - x1 2 * x2 1 ≠ 0 := by
        by_contra h0; push_neg at h0
        have hx1_ne : x1 ≠ 0 := fun hx => by
          have := (hli 1 0 (by simp [hx])).1; exact one_ne_zero this
        have hex : ∃ i : Fin 3, x1 i ≠ 0 := by
          by_contra h; push_neg at h; exact hx1_ne (funext h)
        rcases hex with ⟨i, hi⟩
        have h01 : x1 0 * x2 1 - x1 1 * x2 0 = 0 := h0.1
        have h02 : x1 0 * x2 2 - x1 2 * x2 0 = 0 := h0.2.1
        have h12 : x1 1 * x2 2 - x1 2 * x2 1 = 0 := h0.2.2
        have hdep : (x2 i) • x1 + (-x1 i) • x2 = 0 := by
          ext j
          fin_cases i <;> fin_cases j <;> simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
            Pi.zero_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          · ring
          · linear_combination -h01
          · linear_combination -h02
          · linear_combination h01
          · ring
          · linear_combination -h12
          · linear_combination h02
          · linear_combination h12
          · ring
        exact hi (neg_eq_zero.mp (hli _ _ hdep).2)
      have hev_surj : Function.Surjective ev := by
        intro r
        rcases hminor with d01 | d02 | d12
        · let Δ := x1 0 * x2 1 - x1 1 * x2 0
          have hΔ : Δ ≠ 0 := d01
          refine ⟨![(x2 1 * r 0 - x1 1 * r 1) / Δ,
                    (-x2 0 * r 0 + x1 0 * r 1) / Δ, 0], ?_⟩
          ext i; fin_cases i <;>
            (simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, Fin.zero_eta,
              Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
             field_simp [hΔ]; dsimp only [Δ]; ring)
        · let Δ := x1 0 * x2 2 - x1 2 * x2 0
          have hΔ : Δ ≠ 0 := d02
          refine ⟨![(x2 2 * r 0 - x1 2 * r 1) / Δ, 0,
                    (-x2 0 * r 0 + x1 0 * r 1) / Δ], ?_⟩
          ext i; fin_cases i <;>
            (simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, Fin.zero_eta,
              Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
             field_simp [hΔ]; dsimp only [Δ]; ring)
        · let Δ := x1 1 * x2 2 - x1 2 * x2 1
          have hΔ : Δ ≠ 0 := d12
          refine ⟨![0, (x2 2 * r 0 - x1 2 * r 1) / Δ,
                    (-x2 1 * r 0 + x1 1 * r 1) / Δ], ?_⟩
          ext i; fin_cases i <;>
            (simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, Fin.zero_eta,
              Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
             field_simp [hΔ]; dsimp only [Δ]; ring)
      have hker_dim : Module.finrank k (LinearMap.ker ev) = 1 := by
        have hrk := LinearMap.finrank_range_add_finrank_ker ev
        rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_pi k,
          Module.finrank_pi k] at hrk
        simp at hrk; omega
      have hmap_dim : Module.finrank k (U.map mLin) = 2 := by
        let f : U →ₗ[k] U.map mLin :=
          { toFun := fun x => ⟨mLin x.1, ⟨x.1, x.2, rfl⟩⟩
            map_add' := fun x y => Subtype.ext (mLin.map_add x.1 y.1)
            map_smul' := fun r x => Subtype.ext (mLin.map_smul r x.1) }
        have hf : Function.Bijective f :=
          ⟨fun x y h => Subtype.ext (hm_inj (congrArg Subtype.val h)),
           fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
        exact (LinearEquiv.ofBijective f hf).symm.finrank_eq.trans hU_dim
      have hle : Module.finrank k (U.map mLin) ≤ Module.finrank k (LinearMap.ker ev) :=
        Submodule.finrank_mono hsub_ker
      omega
    have hnot_two : ¬ P_two := fun ht => hnot_lift (h_two_to_lift ht)
    -- Construct the irreducible smooth plane conic polynomial F
    refine ⟨⟨fun h => (hdual h).elim, fun h => (hnot_tan h).elim⟩,
            ⟨fun h => (hnot_tan h).elim, fun h => (hnot_lift h).elim⟩,
            ⟨fun h => (hnot_lift h).elim, fun h => (hnot_two h).elim⟩,
            fun _ => ?_⟩
    let F : MvPolynomial (Fin 3) k :=
      MvPolynomial.C A * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (2 * B) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C C * MvPolynomial.X 1 ^ 2 -
      MvPolynomial.C c * MvPolynomial.X 2 ^ 2
    refine ⟨ψ, F, ?_, irreducible_conic h2 A B C c hc_ne hdisc_ne, ?_, ?_⟩
    · dsimp only [F]
      refine MvPolynomial.IsHomogeneous.sub ?_ ?_
      · refine MvPolynomial.IsHomogeneous.add ?_ ?_
        · refine MvPolynomial.IsHomogeneous.add ?_ ?_
          · exact ((MvPolynomial.isHomogeneous_X k (0 : Fin 3)).pow 2).C_mul A
          · simpa using ((MvPolynomial.isHomogeneous_X k (0 : Fin 3)).C_mul (2 * B)).mul
              (MvPolynomial.isHomogeneous_X k (1 : Fin 3))
        · exact ((MvPolynomial.isHomogeneous_X k (1 : Fin 3)).pow 2).C_mul C
      · exact ((MvPolynomial.isHomogeneous_X k (2 : Fin 3)).pow 2).C_mul c
    · intro v; rw [hq4_ψ]; simp [F]
    · intro v hv
      have h0 := hv 0; have h1 := hv 1; have h2p := hv 2
      have hp2z : ∀ j : Fin 3, MvPolynomial.pderiv (R := k) j (2 : MvPolynomial (Fin 3) k) = 0 :=
        fun j => by
          rw [show (2 : MvPolynomial (Fin 3) k) = MvPolynomial.C (2 : k) from (map_ofNat _ 2).symm,
            MvPolynomial.pderiv_C]
      simp only [F, map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow, hp2z,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply,
        map_mul, map_pow, map_zero, map_one, map_ofNat,
        MvPolynomial.eval_C, MvPolynomial.eval_X,
        Fin.isValue, Fin.reduceEq, ↓reduceIte,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, pow_one] at h0 h1 h2p
      have hp0 : A * v 0 + B * v 1 = 0 :=
        (mul_eq_zero.mp (show 2 * (A * v 0 + B * v 1) = 0 by linear_combination h0)).resolve_left h2
      have hp1 : B * v 0 + C * v 1 = 0 :=
        (mul_eq_zero.mp (show 2 * (B * v 0 + C * v 1) = 0 by linear_combination h1)).resolve_left h2
      have hp2 : c * v 2 = 0 :=
        (mul_eq_zero.mp (show (-2 : k) * (c * v 2) = 0 by linear_combination h2p)).resolve_left
          (neg_ne_zero.mpr h2)
      have hv0 : v 0 = 0 :=
        (mul_eq_zero.mp (show (A * C - B ^ 2) * v 0 = 0 by linear_combination C * hp0 - B * hp1)).resolve_left hdisc_ne
      have hv1 : v 1 = 0 :=
        (mul_eq_zero.mp (show (A * C - B ^ 2) * v 1 = 0 by linear_combination A * hp1 - B * hp0)).resolve_left hdisc_ne
      have hv2 : v 2 = 0 := (mul_eq_zero.mp hp2).resolve_left hc_ne
      ext i; fin_cases i <;> assumption

private lemma main_proof : type_of% @OMA.S_mo_429120.main := by
  intro k _ _ h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. C is nonempty
  · obtain ⟨i, hi⟩ := exists_sq_eq (-1 : k)
    let x : Fin 3 → k := ![1, i, 0]
    have hx : x ≠ 0 := fun h0 => one_ne_zero (α := k) (by simpa [x] using congr_fun h0 0)
    exact ⟨Projectivization.mk k x hx, (mem_conicP2_mk hx).mpr (by simp [q3, x, hi])⟩
  -- 2. C is smooth
  · intro x h0 h1 h2x
    ext i; fin_cases i
    · exact (mul_eq_zero.mp h0).resolve_left h2
    · exact (mul_eq_zero.mp h1).resolve_left h2
    · exact (mul_eq_zero.mp h2x).resolve_left h2
  -- 3. Q is smooth
  · intro p h0 h1 h2p h3p
    ext i; fin_cases i
    · exact (mul_eq_zero.mp h0).resolve_left h2
    · exact (mul_eq_zero.mp h1).resolve_left h2
    · exact (mul_eq_zero.mp h2p).resolve_left h2
    · exact (mul_eq_zero.mp (neg_eq_zero.mp h3p)).resolve_left h2
  -- 4. π is surjective onto ℙ²
  · intro p
    obtain ⟨w, hw⟩ := exists_sq_eq (q3 p.rep)
    let v : Fin 4 → k := ![p.rep 0, p.rep 1, p.rep 2, w]
    have hv : v ≠ 0 := fun h0 => p.rep_nonzero (by
      ext i; fin_cases i
      · exact congr_fun h0 0
      · exact congr_fun h0 1
      · exact congr_fun h0 2)
    have hq4 : q4 v = 0 := by simp [q4, v, q3] at hw ⊢; linear_combination -hw
    have hqQ : Projectivization.mk k v hv ∈ quadricP3 k := (mem_quadricP3_mk hv).mpr hq4
    refine ⟨Projectivization.mk k v hv, hqQ, ?_⟩
    have hpr : proj3 v = p.rep := by ext i; fin_cases i <;> simp [proj3, v]
    have hpr_ne : proj3 v ≠ 0 := by rw [hpr]; exact p.rep_nonzero
    rw [piQ_mk hv hqQ hpr_ne]
    exact ((Projectivization.mk_eq_mk_iff k (proj3 v) p.rep hpr_ne p.rep_nonzero).mpr
      ⟨1, by simpa using hpr.symm⟩).trans p.mk_rep
  -- 5. Double cover fibers: 1 point over C, 2 distinct points outside C
  · intro p
    constructor
    · intro hpC
      let v : Fin 4 → k := ![p.rep 0, p.rep 1, p.rep 2, 0]
      have hv : v ≠ 0 := fun h0 => p.rep_nonzero (by
        ext i; fin_cases i
        · exact congr_fun h0 0
        · exact congr_fun h0 1
        · exact congr_fun h0 2)
      have hq4 : q4 v = 0 := by
        have : q3 p.rep = 0 := hpC
        simp [q4, v, q3] at this ⊢; exact this
      have hqQ : Projectivization.mk k v hv ∈ quadricP3 k := (mem_quadricP3_mk hv).mpr hq4
      refine ⟨Projectivization.mk k v hv, ⟨hqQ, ?_⟩, ?_⟩
      · have hpr : proj3 v = p.rep := by ext i; fin_cases i <;> simp [proj3, v]
        have hpr_ne : proj3 v ≠ 0 := by rw [hpr]; exact p.rep_nonzero
        rw [piQ_mk hv hqQ hpr_ne]
        exact ((Projectivization.mk_eq_mk_iff k (proj3 v) p.rep hpr_ne p.rep_nonzero).mpr
          ⟨1, by simpa using hpr.symm⟩).trans p.mk_rep
      · rintro q ⟨hqQ', hpi⟩
        have hmk : Projectivization.mk k (proj3 q.rep) _ = Projectivization.mk k p.rep p.rep_nonzero :=
          hpi.trans p.mk_rep.symm
        obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff k (proj3 q.rep) p.rep _ p.rep_nonzero).mp hmk
        have hq3_0 : q3 (proj3 q.rep) = 0 := by
          rw [← hu, Units.smul_def, q3_smul, show q3 p.rep = 0 from hpC, mul_zero]
        have hq3v : q.rep 3 = 0 := sq_eq_zero_iff.mp (by
          have h4 : q4 q.rep = 0 := hqQ'
          have h3' : q.rep 0 ^ 2 + q.rep 1 ^ 2 + q.rep 2 ^ 2 = 0 := hq3_0
          simp only [q4] at h4; linear_combination -h4 + h3')
        rw [← q.mk_rep]
        exact (Projectivization.mk_eq_mk_iff k q.rep v q.rep_nonzero hv).mpr
          ⟨u, by ext i; fin_cases i
                 · simpa [v, proj3] using congr_fun hu 0
                 · simpa [v, proj3] using congr_fun hu 1
                 · simpa [v, proj3] using congr_fun hu 2
                 · simp [v, hq3v]⟩
    · intro hpNC
      obtain ⟨w, hw⟩ := exists_sq_eq (q3 p.rep)
      have hw_ne : w ≠ 0 := fun h0 => hpNC (by change q3 p.rep = 0; rw [← hw, h0]; ring)
      let v1 : Fin 4 → k := ![p.rep 0, p.rep 1, p.rep 2, w]
      let v2 : Fin 4 → k := ![p.rep 0, p.rep 1, p.rep 2, -w]
      have hv1 : v1 ≠ 0 := fun h0 => p.rep_nonzero (by
        ext i; fin_cases i
        · exact congr_fun h0 0
        · exact congr_fun h0 1
        · exact congr_fun h0 2)
      have hv2 : v2 ≠ 0 := fun h0 => p.rep_nonzero (by
        ext i; fin_cases i
        · exact congr_fun h0 0
        · exact congr_fun h0 1
        · exact congr_fun h0 2)
      have hqQ1 : Projectivization.mk k v1 hv1 ∈ quadricP3 k :=
        (mem_quadricP3_mk hv1).mpr (by simp [q4, v1, q3] at hw ⊢; linear_combination -hw)
      have hqQ2 : Projectivization.mk k v2 hv2 ∈ quadricP3 k :=
        (mem_quadricP3_mk hv2).mpr (by simp [q4, v2, q3] at hw ⊢; linear_combination -hw)
      have hpi1 : piQ (Projectivization.mk k v1 hv1) hqQ1 = p := by
        have hpr : proj3 v1 = p.rep := by ext i; fin_cases i <;> simp [proj3, v1]
        have hpr_ne : proj3 v1 ≠ 0 := by rw [hpr]; exact p.rep_nonzero
        rw [piQ_mk hv1 hqQ1 hpr_ne]
        exact ((Projectivization.mk_eq_mk_iff k (proj3 v1) p.rep hpr_ne p.rep_nonzero).mpr
          ⟨1, by simpa using hpr.symm⟩).trans p.mk_rep
      have hpi2 : piQ (Projectivization.mk k v2 hv2) hqQ2 = p := by
        have hpr : proj3 v2 = p.rep := by ext i; fin_cases i <;> simp [proj3, v2]
        have hpr_ne : proj3 v2 ≠ 0 := by rw [hpr]; exact p.rep_nonzero
        rw [piQ_mk hv2 hqQ2 hpr_ne]
        exact ((Projectivization.mk_eq_mk_iff k (proj3 v2) p.rep hpr_ne p.rep_nonzero).mpr
          ⟨1, by simpa using hpr.symm⟩).trans p.mk_rep
      refine ⟨Projectivization.mk k v1 hv1, Projectivization.mk k v2 hv2, ?_, ?_⟩
      · intro heq
        obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff k v1 v2 hv1 hv2).mp heq
        have hex : ∃ i : Fin 3, p.rep i ≠ 0 := by
          by_contra h; push_neg at h; exact p.rep_nonzero (funext h)
        rcases hex with ⟨i, hi⟩
        have hui : (u : k) * p.rep i = p.rep i := by
          fin_cases i
          · exact congr_fun hu 0
          · exact congr_fun hu 1
          · exact congr_fun hu 2
        have hu1 : (u : k) = 1 := mul_right_cancel₀ hi (by simpa using hui)
        have hu3 : (u : k) * (-w) = w := congr_fun hu 3
        rw [hu1, one_mul] at hu3
        exact mul_ne_zero h2 hw_ne (by linear_combination -hu3)
      · intro q; constructor
        · rintro ⟨hqQ', hpi⟩
          have hmk : Projectivization.mk k (proj3 q.rep) _ = Projectivization.mk k p.rep p.rep_nonzero :=
            hpi.trans p.mk_rep.symm
          obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff k (proj3 q.rep) p.rep _ p.rep_nonzero).mp hmk
          have hq3_val : q.rep 3 ^ 2 = ((u : k) * w) ^ 2 := by
            have h4 : q4 q.rep = 0 := hqQ'
            have h3e : q3 (proj3 q.rep) = (u : k) ^ 2 * q3 p.rep := by
              rw [← hu, Units.smul_def, q3_smul]
            have h3e' : q.rep 0 ^ 2 + q.rep 1 ^ 2 + q.rep 2 ^ 2 = (u : k) ^ 2 * w ^ 2 := by
              simpa only [q3, proj3, hw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h3e
            simp only [q4] at h4; linear_combination -h4 + h3e'
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq3_val with hw1 | hw2
          · left; rw [← q.mk_rep]
            exact (Projectivization.mk_eq_mk_iff k q.rep v1 q.rep_nonzero hv1).mpr
              ⟨u, by ext i; fin_cases i
                     · simpa [v1, proj3] using congr_fun hu 0
                     · simpa [v1, proj3] using congr_fun hu 1
                     · simpa [v1, proj3] using congr_fun hu 2
                     · simpa [v1, Units.smul_def, smul_eq_mul] using hw1.symm⟩
          · right; rw [← q.mk_rep]
            exact (Projectivization.mk_eq_mk_iff k q.rep v2 q.rep_nonzero hv2).mpr
              ⟨u, by ext i; fin_cases i
                     · simpa [v2, proj3] using congr_fun hu 0
                     · simpa [v2, proj3] using congr_fun hu 1
                     · simpa [v2, proj3] using congr_fun hu 2
                     · simpa [v2, Units.smul_def, smul_eq_mul] using hw2.symm⟩
        · rintro (rfl | rfl)
          · exact ⟨hqQ1, hpi1⟩
          · exact ⟨hqQ2, hpi2⟩
  -- 6. Line classification via coordinate swap reducing to `a 2 ≠ 0`
  · intro a ha
    have hex : ∃ i : Fin 3, a i ≠ 0 := by
      by_contra h; push_neg at h; exact ha (funext h)
    rcases hex with ⟨idx, hidx⟩
    let σ := Equiv.swap idx 2
    let e3 := swap3 (k := k) σ
    let e4 := swap4 (k := k) σ
    obtain ⟨hq3s, hq4s, hdots, hprojs⟩ := swap_preserves_all (k := k) idx 2
    let a' := e3 a
    have ha'2 : a' 2 ≠ 0 := by simpa [a', e3, swap3, σ] using hidx
    have hbase := line_class_a2 h2 a' ha'2
    -- Induced bijections on ℙ² and ℙ³
    let fP2 : Projectivization k (Fin 3 → k) ≃ Projectivization k (Fin 3 → k) :=
      { toFun := Projectivization.map e3.toLinearMap e3.injective
        invFun := Projectivization.map e3.symm.toLinearMap e3.symm.injective
        left_inv := fun p => by
          conv_lhs => rw [← p.mk_rep]
          rw [Projectivization.map_mk, Projectivization.map_mk]
          exact ((Projectivization.mk_eq_mk_iff k _ _ _ _).mpr ⟨1, by simp⟩).trans p.mk_rep
        right_inv := fun p => by
          conv_lhs => rw [← p.mk_rep]
          rw [Projectivization.map_mk, Projectivization.map_mk]
          exact ((Projectivization.mk_eq_mk_iff k _ _ _ _).mpr ⟨1, by simp⟩).trans p.mk_rep }
    let fP3 : Projectivization k (Fin 4 → k) ≃ Projectivization k (Fin 4 → k) :=
      { toFun := Projectivization.map e4.toLinearMap e4.injective
        invFun := Projectivization.map e4.symm.toLinearMap e4.symm.injective
        left_inv := fun q => by
          conv_lhs => rw [← q.mk_rep]
          rw [Projectivization.map_mk, Projectivization.map_mk]
          exact ((Projectivization.mk_eq_mk_iff k _ _ _ _).mpr ⟨1, by simp⟩).trans q.mk_rep
        right_inv := fun q => by
          conv_lhs => rw [← q.mk_rep]
          rw [Projectivization.map_mk, Projectivization.map_mk]
          exact ((Projectivization.mk_eq_mk_iff k _ _ _ _).mpr ⟨1, by simp⟩).trans q.mk_rep }
    have hfP2_conic : ∀ p, fP2 p ∈ conicP2 k ↔ p ∈ conicP2 k := by
      intro p
      have hmk : fP2 p = Projectivization.mk k (e3 p.rep)
          (fun h => p.rep_nonzero (e3.injective (by simpa using h))) := by
        change Projectivization.map e3.toLinearMap e3.injective p = _
        conv_lhs => rw [← p.mk_rep]
        rw [Projectivization.map_mk]; rfl
      rw [hmk, mem_conicP2_mk]
      change q3 (e3 p.rep) = 0 ↔ q3 p.rep = 0
      rw [hq3s]
    have hfP2_line : ∀ p, fP2 p ∈ lineP2 a' ↔ p ∈ lineP2 a := by
      intro p
      have hmk : fP2 p = Projectivization.mk k (e3 p.rep)
          (fun h => p.rep_nonzero (e3.injective (by simpa using h))) := by
        change Projectivization.map e3.toLinearMap e3.injective p = _
        conv_lhs => rw [← p.mk_rep]
        rw [Projectivization.map_mk]; rfl
      rw [hmk, mem_lineP2_mk]
      change dot3 (e3 a) (e3 p.rep) = 0 ↔ dot3 a p.rep = 0
      rw [hdots]
    have hfP3_quad : ∀ q, fP3 q ∈ quadricP3 k ↔ q ∈ quadricP3 k := by
      intro q
      have hmk : fP3 q = Projectivization.mk k (e4 q.rep)
          (fun h => q.rep_nonzero (e4.injective (by simpa using h))) := by
        change Projectivization.map e4.toLinearMap e4.injective q = _
        conv_lhs => rw [← q.mk_rep]
        rw [Projectivization.map_mk]; rfl
      rw [hmk, mem_quadricP3_mk]
      change q4 (e4 q.rep) = 0 ↔ q4 q.rep = 0
      rw [hq4s]
    have hfP3_line : ∀ (W : Submodule k (Fin 4 → k)) q,
        fP3 q ∈ projLine3 (W.map e4.toLinearMap) ↔ q ∈ projLine3 W := by
      intro W q
      have hmk : fP3 q = Projectivization.mk k (e4 q.rep)
          (fun h => q.rep_nonzero (e4.injective (by simpa using h))) := by
        change Projectivization.map e4.toLinearMap e4.injective q = _
        conv_lhs => rw [← q.mk_rep]
        rw [Projectivization.map_mk]; rfl
      rw [hmk, mem_projLine3_mk]
      change e4 q.rep ∈ W.map e4.toLinearMap ↔ q.rep ∈ W
      constructor
      · rintro ⟨w, hw, heq⟩; rwa [show q.rep = w from e4.injective heq.symm]
      · intro h; exact ⟨q.rep, h, rfl⟩
    have hfP3_piQ : ∀ q (hq : q ∈ quadricP3 k),
        piQ (fP3 q) ((hfP3_quad q).mpr hq) = fP2 (piQ q hq) := by
      intro q hq
      have hq' : fP3 q ∈ quadricP3 k := (hfP3_quad q).mpr hq
      have hq_mk : fP3 q = Projectivization.mk k (e4 q.rep)
          (fun h => q.rep_nonzero (e4.injective (by simpa using h))) := by
        change Projectivization.map e4.toLinearMap e4.injective q = _
        conv_lhs => rw [← q.mk_rep]
        rw [Projectivization.map_mk]; rfl
      have hpr_ne : proj3 q.rep ≠ 0 := proj3_ne_zero_of_q4 q.rep_nonzero hq
      have hpr'_ne : proj3 (e4 q.rep) ≠ 0 := by
        rw [hprojs]; exact fun h => hpr_ne (e3.injective (by simpa using h))
      have hLHS : piQ (fP3 q) hq' = Projectivization.mk k (proj3 (e4 q.rep)) hpr'_ne := by
        have hq4_e : Projectivization.mk k (e4 q.rep)
            (fun h => q.rep_nonzero (e4.injective (by simpa using h))) ∈ quadricP3 k :=
          (mem_quadricP3_mk _).mpr ((hq4s q.rep).trans hq)
        have heq : piQ (fP3 q) hq' = piQ (Projectivization.mk k (e4 q.rep)
            (fun h => q.rep_nonzero (e4.injective (by simpa using h)))) hq4_e := by
          congr 1
        exact heq.trans (piQ_mk _ hq4_e hpr'_ne)
      have hRHS : fP2 (piQ q hq) = Projectivization.mk k (e3 (proj3 q.rep))
          (fun h => hpr_ne (e3.injective (by simpa using h))) := by
        change Projectivization.map e3.toLinearMap e3.injective (Projectivization.mk k (proj3 q.rep) hpr_ne) = _
        rw [Projectivization.map_mk]; rfl
      rw [hLHS, hRHS, Projectivization.mk_eq_mk_iff]
      exact ⟨1, by simpa using (hprojs q.rep).symm⟩
    have hP_dual_eq : q3 a = 0 ↔ q3 a' = 0 := by rw [hq3s]
    have hP_tan_eq : (∃! p, p ∈ conicP2 k ∧ p ∈ lineP2 a) ↔
        (∃! p', p' ∈ conicP2 k ∧ p' ∈ lineP2 a') := by
      constructor
      · rintro ⟨p, hp, hu⟩
        exact ⟨fP2 p, ⟨(hfP2_conic p).mpr hp.1, (hfP2_line p).mpr hp.2⟩,
          fun p' hp' => by
            have := hu (fP2.symm p') ⟨(hfP2_conic _).mp (by simpa using hp'.1),
              (hfP2_line _).mp (by simpa using hp'.2)⟩
            simpa using congrArg fP2 this⟩
      · rintro ⟨p', hp', hu'⟩
        exact ⟨fP2.symm p', ⟨(hfP2_conic _).mp (by simpa using hp'.1),
            (hfP2_line _).mp (by simpa using hp'.2)⟩,
          fun p hp => by
            have := hu' (fP2 p) ⟨(hfP2_conic p).mpr hp.1, (hfP2_line p).mpr hp.2⟩
            simpa using congrArg fP2.symm this⟩
    have hmap_back : ∀ W' : Submodule k (Fin 4 → k),
        (W'.map e4.symm.toLinearMap).map e4.toLinearMap = W' := by
      intro W'; ext v; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
      · intro hv; exact ⟨e4.symm v, ⟨v, hv, rfl⟩, by simp⟩
    have hP_lift_eq :
        (∃ W : Submodule k (Fin 4 → k),
          Module.finrank k W = 2 ∧
          projLine3 W ⊆ quadricP3 k ∧
          (∀ q ∈ projLine3 W, dot3 a (proj3 q.rep) = 0) ∧
          (∀ p ∈ lineP2 a, ∃ q ∈ projLine3 W, ∃ hq : q ∈ quadricP3 k, piQ q hq = p)) ↔
        (∃ W' : Submodule k (Fin 4 → k),
          Module.finrank k W' = 2 ∧
          projLine3 W' ⊆ quadricP3 k ∧
          (∀ q' ∈ projLine3 W', dot3 a' (proj3 q'.rep) = 0) ∧
          (∀ p' ∈ lineP2 a', ∃ q' ∈ projLine3 W', ∃ hq' : q' ∈ quadricP3 k, piQ q' hq' = p')) := by
      constructor
      · rintro ⟨W, hdim, hsub, hdot, hsurj⟩
        refine ⟨W.map e4.toLinearMap, (e4.submoduleMap W).symm.finrank_eq.trans hdim, ?_, ?_, ?_⟩
        · intro q' hq'
          have hq : fP3.symm q' ∈ projLine3 W := (hfP3_line W (fP3.symm q')).mp (by simpa using hq')
          have hqQ : fP3.symm q' ∈ quadricP3 k := hsub hq
          have : fP3 (fP3.symm q') ∈ quadricP3 k := (hfP3_quad _).mpr hqQ
          simpa using this
        · intro q' hq'
          have hq : fP3.symm q' ∈ projLine3 W := (hfP3_line W (fP3.symm q')).mp (by simpa using hq')
          have hqQ : fP3.symm q' ∈ quadricP3 k := hsub hq
          have hpi := hfP3_piQ (fP3.symm q') hqQ
          have hL : piQ (fP3.symm q') hqQ ∈ lineP2 a := (piQ_mem_lineP2 a _ hqQ).mpr (hdot _ hq)
          have hL' : fP2 (piQ (fP3.symm q') hqQ) ∈ lineP2 a' := (hfP2_line _).mpr hL
          rw [← hpi] at hL'
          exact (piQ_mem_lineP2 a' q' (by simpa using (hfP3_quad _).mpr hqQ)).mp (by simpa using hL')
        · intro p' hp'
          obtain ⟨q, hqW, hqQ, hpi⟩ := hsurj (fP2.symm p') ((hfP2_line _).mp (by simpa using hp'))
          refine ⟨fP3 q, (hfP3_line W q).mpr hqW, (hfP3_quad q).mpr hqQ, ?_⟩
          rw [hfP3_piQ q hqQ, hpi]; simp
      · rintro ⟨W', hdim, hsub, hdot, hsurj⟩
        refine ⟨W'.map e4.symm.toLinearMap, (e4.symm.submoduleMap W').symm.finrank_eq.trans hdim, ?_, ?_, ?_⟩
        · intro q hq
          have hq' : fP3 q ∈ projLine3 W' := by
            have := (hfP3_line (W'.map e4.symm.toLinearMap) q).mpr hq
            rwa [hmap_back] at this
          exact (hfP3_quad q).mp (hsub hq')
        · intro q hq
          have hq' : fP3 q ∈ projLine3 W' := by
            have := (hfP3_line (W'.map e4.symm.toLinearMap) q).mpr hq
            rwa [hmap_back] at this
          have hqQ' : fP3 q ∈ quadricP3 k := hsub hq'
          have hqQ : q ∈ quadricP3 k := (hfP3_quad q).mp hqQ'
          have hL' : piQ (fP3 q) hqQ' ∈ lineP2 a' := (piQ_mem_lineP2 a' _ hqQ').mpr (hdot _ hq')
          rw [hfP3_piQ q hqQ] at hL'
          exact (piQ_mem_lineP2 a q hqQ).mp ((hfP2_line _).mp hL')
        · intro p hp
          obtain ⟨q', hq'W, hq'Q, hpi'⟩ := hsurj (fP2 p) ((hfP2_line p).mpr hp)
          refine ⟨fP3.symm q', ?_, (hfP3_quad _).mp (by simpa using hq'Q), ?_⟩
          · have := (hfP3_line (W'.map e4.symm.toLinearMap) (fP3.symm q')).symm
            rw [hmap_back] at this; exact this.mpr (by simpa using hq'W)
          · apply fP2.injective
            rw [← hfP3_piQ]; simpa using hpi'
    have hP_two_eq :
        (∃ W₁ W₂ : Submodule k (Fin 4 → k),
          Module.finrank k W₁ = 2 ∧ Module.finrank k W₂ = 2 ∧ W₁ ≠ W₂ ∧
          (∀ q, (∃ hq : q ∈ quadricP3 k, piQ q hq ∈ lineP2 a) ↔
            q ∈ projLine3 W₁ ∨ q ∈ projLine3 W₂)) ↔
        (∃ W₁' W₂' : Submodule k (Fin 4 → k),
          Module.finrank k W₁' = 2 ∧ Module.finrank k W₂' = 2 ∧ W₁' ≠ W₂' ∧
          (∀ q', (∃ hq' : q' ∈ quadricP3 k, piQ q' hq' ∈ lineP2 a') ↔
            q' ∈ projLine3 W₁' ∨ q' ∈ projLine3 W₂')) := by
      constructor
      · rintro ⟨W₁, W₂, d1, d2, hne, hiff⟩
        refine ⟨W₁.map e4.toLinearMap, W₂.map e4.toLinearMap,
          (e4.submoduleMap W₁).symm.finrank_eq.trans d1,
          (e4.submoduleMap W₂).symm.finrank_eq.trans d2, ?_, ?_⟩
        · intro heq; apply hne; ext v
          constructor
          · intro hv
            have h1 : e4 v ∈ W₂.map e4.toLinearMap := heq ▸ ⟨v, hv, rfl⟩
            rcases h1 with ⟨w, hw, hwv⟩; rwa [e4.injective hwv.symm]
          · intro hv
            have h1 : e4 v ∈ W₁.map e4.toLinearMap := heq.symm ▸ ⟨v, hv, rfl⟩
            rcases h1 with ⟨w, hw, hwv⟩; rwa [e4.injective hwv.symm]
        · intro q'
          have h1 := hfP3_line W₁ (fP3.symm q')
          have h2l := hfP3_line W₂ (fP3.symm q')
          simp only [Equiv.apply_symm_apply] at h1 h2l
          rw [h1, h2l, ← hiff (fP3.symm q')]
          constructor
          · rintro ⟨hq', hL'⟩
            have hq : fP3.symm q' ∈ quadricP3 k := (hfP3_quad _).mp (by simpa using hq')
            refine ⟨hq, (hfP2_line _).mp ?_⟩
            rw [← hfP3_piQ]; simpa using hL'
          · rintro ⟨hq, hL⟩
            refine ⟨by simpa using (hfP3_quad _).mpr hq, ?_⟩
            have := (hfP2_line _).mpr hL
            rw [← hfP3_piQ] at this; simpa using this
      · rintro ⟨W₁', W₂', d1, d2, hne, hiff⟩
        refine ⟨W₁'.map e4.symm.toLinearMap, W₂'.map e4.symm.toLinearMap,
          (e4.symm.submoduleMap W₁').symm.finrank_eq.trans d1,
          (e4.symm.submoduleMap W₂').symm.finrank_eq.trans d2, ?_, ?_⟩
        · intro heq; apply hne; ext v
          constructor
          · intro hv
            have h1 : e4.symm v ∈ W₂'.map e4.symm.toLinearMap := heq ▸ ⟨v, hv, rfl⟩
            rcases h1 with ⟨w, hw, hwv⟩; rwa [e4.symm.injective hwv.symm]
          · intro hv
            have h1 : e4.symm v ∈ W₁'.map e4.symm.toLinearMap := heq.symm ▸ ⟨v, hv, rfl⟩
            rcases h1 with ⟨w, hw, hwv⟩; rwa [e4.symm.injective hwv.symm]
        · intro q
          have h1' : fP3 q ∈ projLine3 W₁' ↔ q ∈ projLine3 (W₁'.map e4.symm.toLinearMap) := by
            have := hfP3_line (W₁'.map e4.symm.toLinearMap) q; rwa [hmap_back] at this
          have h2' : fP3 q ∈ projLine3 W₂' ↔ q ∈ projLine3 (W₂'.map e4.symm.toLinearMap) := by
            have := hfP3_line (W₂'.map e4.symm.toLinearMap) q; rwa [hmap_back] at this
          rw [← h1', ← h2', ← hiff (fP3 q)]
          constructor
          · rintro ⟨hq, hL⟩
            exact ⟨(hfP3_quad q).mpr hq, by rw [hfP3_piQ q hq]; exact (hfP2_line _).mpr hL⟩
          · rintro ⟨hq', hL'⟩
            have hq := (hfP3_quad q).mp hq'
            rw [hfP3_piQ q hq] at hL'
            exact ⟨hq, (hfP2_line _).mp hL'⟩
    refine ⟨hP_dual_eq.trans (hbase.1.trans hP_tan_eq.symm),
            hP_tan_eq.trans (hbase.2.1.trans hP_lift_eq.symm),
            hP_lift_eq.trans (hbase.2.2.1.trans hP_two_eq.symm),
            fun hnt => ?_⟩
    obtain ⟨φ', F, hhom, hirr, hzero, hsm⟩ := hbase.2.2.2 (fun ht' => hnt (hP_tan_eq.mpr ht'))
    let eH : planeSub a' ≃ₗ[k] planeSub a :=
      { toFun := fun p => ⟨e4.symm p.1, by
          change dot3 a (proj3 (e4.symm p.1)) = 0
          have h1 := hdots a (proj3 (e4.symm p.1))
          have h2p : proj3 (e4 (e4.symm p.1)) = e3 (proj3 (e4.symm p.1)) := hprojs (e4.symm p.1)
          rw [show e4 (e4.symm p.1) = p.1 from e4.apply_symm_apply p.1] at h2p
          rw [← h1]; change dot3 (e3 a) (e3 (proj3 (e4.symm p.1))) = 0
          rw [← h2p]; exact p.2⟩
        invFun := fun p => ⟨e4 p.1, by
          change dot3 (e3 a) (proj3 (e4 p.1)) = 0
          rw [hprojs, hdots]; exact p.2⟩
        left_inv := fun p => Subtype.ext (e4.apply_symm_apply p.1)
        right_inv := fun p => Subtype.ext (e4.symm_apply_apply p.1)
        map_add' := fun _ _ => Subtype.ext (map_add e4.symm _ _)
        map_smul' := fun r _ => Subtype.ext (map_smul e4.symm r _) }
    refine ⟨φ'.trans eH, F, hhom, hirr, ?_, hsm⟩
    intro v
    rw [hzero v]
    change q4 (φ' v).1 = 0 ↔ q4 (e4.symm (φ' v).1) = 0
    have := hq4s (e4.symm (φ' v).1)
    rw [show e4 (e4.symm (φ' v).1) = (φ' v).1 from e4.apply_symm_apply _] at this
    rw [this]

end MO429120Aux

theorem OMA.solution : type_of% @OMA.S_mo_429120.main :=
  MO429120Aux.main_proof
