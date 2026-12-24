import OMAStatements.S_mo_55856
import Mathlib

open CongruenceSubgroup Filter MatrixGroups

namespace OMA.X55856

open OMA.S_mo_55856

noncomputable section

/-! ## The Shimura character `g ↦ d² mod 11` on `Γ₀(11)`

Its values lie in the subgroup of squares of `(ℤ/11)ˣ`, of order `5`; it is the monodromy of
the unramified degree-`5` Shimura covering of `X₀(11)`. -/

/-- square of the lower right entry modulo 11 -/
def phi : Gamma0 11 →* ZMod 11 := (powMonoidHom 2).comp (Gamma0Map 11)

def psi : Gamma0 11 →* (ZMod 11)ˣ := phi.toHomUnits

theorem psi_val (g : Gamma0 11) :
    ((psi g : (ZMod 11)ˣ) : ZMod 11) = ((g.1 1 1 : ℤ) : ZMod 11) ^ 2 := rfl

theorem ad_one (g : Gamma0 11) :
    ((g.1 0 0 : ℤ) : ZMod 11) * ((g.1 1 1 : ℤ) : ZMod 11) = 1 := by
  have hdet := g.1.2
  rw [Matrix.det_fin_two] at hdet
  have hc : ((g.1 1 0 : ℤ) : ZMod 11) = 0 := Gamma0_mem.mp g.2
  have h2 : (((g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 : ℤ)) : ZMod 11) = 1 := by
    rw [hdet]; simp
  push_cast at h2
  rw [hc, mul_zero, sub_zero] at h2
  exact h2

theorem zmod_trace : ∀ a d : ZMod 11, a * d = 1 →
    (a + d = -2 ∨ a + d = -1 ∨ a + d = 0 ∨ a + d = 1 ∨ a + d = 2) → d ^ 2 = 1 := by
  decide

theorem zmod_pow10 : ∀ a d : ZMod 11, a * d = 1 → (d ^ 2) ^ 5 = 1 := by
  decide

theorem psi_eq_one {g : Gamma0 11} (h : ((g.1 1 1 : ℤ) : ZMod 11) ^ 2 = 1) : psi g = 1 := by
  ext
  rw [psi_val, h]
  rfl

theorem psi_pow5 (g : Gamma0 11) : psi g ^ 5 = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, psi_val]
  exact zmod_pow10 _ _ (ad_one g)

/-- Elements with `|trace| ≤ 2` lie in the kernel. -/
theorem fixes_le : Subgroup.normalClosure (FixesPointOrCusp 11) ≤ psi.ker := by
  apply Subgroup.normalClosure_le_normal
  intro g hg
  have h : |(g : Matrix (Fin 2) (Fin 2) ℤ).trace| ≤ 2 := hg
  rw [Matrix.trace_fin_two] at h
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  apply psi_eq_one
  apply zmod_trace _ _ (ad_one g)
  have h' := abs_le.mp h
  have hcases : g.1 0 0 + g.1 1 1 = -2 ∨ g.1 0 0 + g.1 1 1 = -1 ∨ g.1 0 0 + g.1 1 1 = 0 ∨
      g.1 0 0 + g.1 1 1 = 1 ∨ g.1 0 0 + g.1 1 1 = 2 := by
    have := h'.1; have := h'.2
    omega
  rcases hcases with hc | hc | hc | hc | hc <;>
  · have := congrArg (fun z : ℤ => (z : ZMod 11)) hc
    push_cast at this
    rw [this]
    norm_num

/-- The character on `π₁(X₀(11))`. -/
def psi1 : PiOneX0 11 →* (ZMod 11)ˣ := QuotientGroup.lift _ psi fixes_le

/-- The character on `H₁(X₀(11), ℤ)`. -/
def psi2 : HomologyZ 11 →* (ZMod 11)ˣ := Abelianization.lift psi1

theorem psi2_pow5 (x : HomologyZ 11) : psi2 x ^ 5 = 1 := by
  induction x using QuotientGroup.induction_on with
  | H y =>
  induction y using QuotientGroup.induction_on with
  | H g =>
  exact psi_pow5 g

theorem range_le : (powMonoidHom 5 : HomologyZ 11 →* HomologyZ 11).range ≤ psi2.ker := by
  rintro _ ⟨x, rfl⟩
  rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
  exact psi2_pow5 x

/-- The character on `H₁(X₀(11), 𝔽₅)`. -/
def psibar : HomologyModP 11 5 →* (ZMod 11)ˣ := QuotientGroup.lift _ psi2 range_le

theorem psibar_classOf (g : Gamma0 11) : psibar (classOf 11 5 g) = psi g := rfl

/-! ## Every twisted cycle pairs trivially with the Shimura character -/

theorem exists_lift (D i : ℕ) (h : Nat.Coprime D (11 * i)) :
    ∃ g : Gamma0 11, (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = i ∧
      (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = D := by
  have hc : IsCoprime (D : ℤ) ((11 * i : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  obtain ⟨x, y, hxy⟩ := hc
  push_cast at hxy
  have hdet : (!![x, (i : ℤ); -y * 11, (D : ℤ)]).det = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination hxy
  let M : SL(2, ℤ) := ⟨!![x, (i : ℤ); -y * 11, (D : ℤ)], hdet⟩
  refine ⟨⟨M, ?_⟩, ?_, ?_⟩
  · apply Gamma0_mem.mpr
    simp only [M]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    have : (11 : ZMod 11) = 0 := by decide
    simp [this]
  · rfl
  · rfl

theorem matrixToCusp_spec (D i : ℕ) (h : Nat.Coprime D (11 * i)) :
    (matrixToCusp 11 D i : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = i ∧
      (matrixToCusp 11 D i : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = D :=
  Classical.epsilon_spec (exists_lift D i h)

theorem psi_dep (g h : Gamma0 11) (hgh : g.val 1 1 = h.val 1 1) : psi g = psi h := by
  ext
  rw [psi_val, psi_val, hgh]

theorem prod_zpow_neg {G : Type*} [CommGroup G] (u : G) (f : ℕ → ℤ) (s : Finset ℕ) :
    ∏ i ∈ s, u ^ (-(f i)) = u ^ (-(∑ i ∈ s, f i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, neg_add, zpow_add]

theorem sum_range_char (D : ℕ) (hD : 1 < D) (χ : DirichletCharacter ℤ D) (hχ : χ ≠ 1) :
    ∑ i ∈ Finset.range D, χ (i : ZMod D) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i => χ (i : ZMod (m + 1)))]
  have h2 := MulChar.sum_eq_zero_of_ne_one hχ
  rw [← h2]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  exact Fin.cast_val_eq_self x

theorem psibar_twist (D : ℕ) (hD : 1 < D) (hD11 : Nat.Coprime D 11)
    (χ : DirichletCharacter ℤ D) (hχ : χ ≠ 1) : psibar (twistCycle 11 5 D χ) = 1 := by
  classical
  set u := psi (matrixToCusp 11 D 1) with hu
  have hfac : ∀ i : ℕ, psibar (classOf 11 5 (matrixToCusp 11 D i)) ^ (-(χ (i : ZMod D)))
      = u ^ (-(χ (i : ZMod D))) := by
    intro i
    by_cases h0 : χ (i : ZMod D) = 0
    · rw [h0]; simp
    · have hunit : IsUnit (i : ZMod D) := by
        by_contra hn
        exact h0 (MulChar.map_nonunit χ hn)
      have hci : Nat.Coprime i D := (ZMod.isUnit_iff_coprime i D).mp hunit
      have hcop : Nat.Coprime D (11 * i) := Nat.Coprime.mul_right hD11 hci.symm
      have hcop1 : Nat.Coprime D (11 * 1) := by simpa using hD11
      rw [psibar_classOf, hu]
      congr 1
      apply psi_dep
      rw [(matrixToCusp_spec D i hcop).2, (matrixToCusp_spec D 1 hcop1).2]
  unfold twistCycle
  rw [map_prod]
  simp only [map_zpow]
  rw [Finset.prod_congr rfl (fun i _ => hfac i), prod_zpow_neg u (fun i => χ (i : ZMod D)),
    sum_range_char D hD χ hχ]
  simp

/-! ## A class the Shimura character does not kill -/

def M0 : SL(2, ℤ) := ⟨!![6, 1; 11, 2], by rw [Matrix.det_fin_two_of]; norm_num⟩

def g0 : Gamma0 11 :=
  ⟨M0, by
    apply Gamma0_mem.mpr
    decide⟩

theorem psibar_g0 : psibar (classOf 11 5 g0) ≠ 1 := by
  rw [psibar_classOf]
  intro h
  have := congrArg (fun z : (ZMod 11)ˣ => (z : ZMod 11)) h
  simp only [psi_val, Units.val_one] at this
  revert this
  decide

theorem twist_ne (B : ℕ) (x : TwistsUpTo 11 B) :
    twistCycle 11 5 x.1.1 x.1.2 ≠ classOf 11 5 g0 := by
  intro h
  obtain ⟨_, hD, hcop, _, _, hχ⟩ := x.2
  have := psibar_twist x.1.1 hD hcop x.1.2 hχ
  rw [h] at this
  exact psibar_g0 this

/-! ## `H₁(X₀(11), 𝔽₅)` is finite -/

theorem sl2z_fg : Group.FG SL(2, ℤ) :=
  Group.fg_iff.mpr ⟨{ModularGroup.S, ModularGroup.T},
    SpecialLinearGroup.SL2Z_generators, Set.toFinite _⟩

instance : NeZero (11 : ℕ) := ⟨by norm_num⟩

theorem h1_finite : Finite (HomologyModP 11 5) := by
  haveI := sl2z_fg
  haveI : Group.FG (Gamma0 11) := Subgroup.fg_of_index_ne_zero (Gamma0 11)
  haveI : Group.FG (PiOneX0 11) :=
    Group.fg_of_surjective (f := QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  haveI : Group.FG (HomologyZ 11) :=
    Group.fg_of_surjective (f := Abelianization.of) (fun x =>
      QuotientGroup.induction_on x (fun a => ⟨a, rfl⟩))
  haveI : Group.FG (HomologyModP 11 5) :=
    Group.fg_of_surjective (f := QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  apply CommGroup.finite_of_fg_isMulTorsion
  intro x
  induction x using QuotientGroup.induction_on with | H a => ?_
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨5, by norm_num, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact ⟨a, rfl⟩

/-! ## The equidistribution claim fails for `N = 11`, `p = 5` -/

theorem disproof' : ¬ ∀ (N p : ℕ), 1 ≤ N → p.Prime → ∀ a : HomologyModP N p,
      Tendsto (fun B : ℕ => proportion N p B a) atTop
        (nhds (1 / (Nat.card (HomologyModP N p) : ℝ))) := by
  intro h
  have ht := h 11 5 (by norm_num) (by norm_num) (classOf 11 5 g0)
  have hz : (fun B : ℕ => proportion 11 5 B (classOf 11 5 g0)) = fun _ => 0 := by
    funext B
    have : IsEmpty {x : TwistsUpTo 11 B // twistCycle 11 5 x.1.1 x.1.2 = classOf 11 5 g0} :=
      ⟨fun x => twist_ne B x.1 x.2⟩
    unfold proportion
    rw [Nat.card_of_isEmpty]
    simp
  rw [hz] at ht
  have heq := tendsto_nhds_unique ht tendsto_const_nhds
  haveI := h1_finite
  have hpos : 0 < Nat.card (HomologyModP 11 5) := Nat.card_pos
  have : (0 : ℝ) < 1 / (Nat.card (HomologyModP 11 5) : ℝ) := by
    apply div_pos one_pos
    exact_mod_cast hpos
  linarith

end

end OMA.X55856

theorem OMA.solution : type_of% @OMA.S_mo_55856.main := OMA.X55856.disproof'
