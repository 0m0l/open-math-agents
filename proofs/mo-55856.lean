import OMAStatements.S_mo_55856
import Mathlib
-- Credit: @pankajarm

open CongruenceSubgroup Filter MatrixGroups

namespace OMA.X55856

open OMA.S_mo_55856

noncomputable section

/-- square of the lower right entry modulo 11, as a unit -/
def phi : Gamma0 11 →* ZMod 11 := (powMonoidHom 2).comp (Gamma0Map 11)

def psi : Gamma0 11 →* (ZMod 11)ˣ := phi.toHomUnits

theorem psi_val (g : Gamma0 11) : ((psi g : (ZMod 11)ˣ) : ZMod 11) = ((g.1 1 1 : ℤ) : ZMod 11) ^ 2 := rfl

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

theorem relations_le : relations 11 5 ≤ psi.ker := by
  apply Subgroup.normalClosure_le_normal
  rintro g (h | ⟨a, b, rfl⟩ | ⟨a, rfl⟩)
  · apply psi_eq_one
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
  · rw [SetLike.mem_coe, MonoidHom.mem_ker]
    simp only [map_mul, map_inv]
    rw [mul_comm (psi a) (psi b)]
    group
  · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
    ext
    rw [Units.val_pow_eq_pow_val, psi_val]
    exact zmod_pow10 _ _ (ad_one a)

def psibar : H1 11 5 →* (ZMod 11)ˣ := QuotientGroup.lift _ psi relations_le

theorem psibar_mk (g : Gamma0 11) : psibar (QuotientGroup.mk g) = psi g := rfl

theorem exists_lift (D i : ℕ) (h : Nat.Coprime D (11 * i)) :
    ∃ g : Gamma0 11, g.val 0 1 = (i : ℤ) ∧ g.val 1 1 = (D : ℤ) := by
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

theorem liftCusp_spec (D i : ℕ) (h : Nat.Coprime D (11 * i)) :
    (liftCusp 11 D i).val 0 1 = (i : ℤ) ∧ (liftCusp 11 D i).val 1 1 = (D : ℤ) :=
  Classical.epsilon_spec (exists_lift D i h)

theorem psi_dep (g h : Gamma0 11) (hgh : g.val 1 1 = h.val 1 1) : psi g = psi h := by
  ext
  rw [psi_val, psi_val, hgh]

theorem list_prod_zpow {G : Type*} [CommGroup G] (u : G) (f : ℕ → ℤ) (l : List ℕ) :
    (l.map fun i => u ^ (-(f i))).prod = u ^ (-(l.map f).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, neg_add, zpow_add]

theorem list_sum_range (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

theorem sum_range_char (D : ℕ) (hD : 1 < D) (χ : DirichletCharacter ℤ D) (hχ : χ ≠ 1) :
    ((List.range D).map fun i : ℕ => χ (i : ZMod D)).sum = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
  have h1 : ((List.range (m + 1)).map fun i : ℕ => χ (i : ZMod (m + 1))).sum =
      ∑ i ∈ Finset.range (m + 1), χ (i : ZMod (m + 1)) := by
    exact list_sum_range _ _
  rw [h1, ← Fin.sum_univ_eq_sum_range (fun i => χ (i : ZMod (m + 1)))]
  have h2 := MulChar.sum_eq_zero_of_ne_one hχ
  rw [← h2]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  exact Fin.cast_val_eq_self x

theorem psibar_special (D : ℕ) (hD : 1 < D) (hD11 : Nat.Coprime D 11)
    (χ : DirichletCharacter ℤ D) (hχ : χ ≠ 1) : psibar (special 11 5 D χ) = 1 := by
  classical
  set u := psi (liftCusp 11 D 1) with hu
  have hfac : ∀ i : ℕ, psibar (QuotientGroup.mk (liftCusp 11 D i) : H1 11 5) ^ (-(χ (i : ZMod D)))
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
      rw [psibar_mk, hu]
      congr 1
      apply psi_dep
      rw [(liftCusp_spec D i hcop).2, (liftCusp_spec D 1 hcop1).2]
  unfold special
  rw [map_list_prod, List.map_map]
  have : (psibar ∘ fun i => (QuotientGroup.mk (liftCusp 11 D i) : H1 11 5) ^ (-(χ (i : ZMod D))))
      = fun i : ℕ => u ^ (-(χ (i : ZMod D))) := by
    funext i
    simp only [Function.comp_apply, map_zpow]
    exact hfac i
  rw [this, list_prod_zpow u (fun i => χ (i : ZMod D)), sum_range_char D hD χ hχ]
  simp

def M0 : SL(2, ℤ) := ⟨!![6, 1; 11, 2], by rw [Matrix.det_fin_two_of]; norm_num⟩

def g0 : Gamma0 11 :=
  ⟨M0, by
    apply Gamma0_mem.mpr
    decide⟩

theorem psibar_g0 : psibar (QuotientGroup.mk g0) ≠ 1 := by
  rw [psibar_mk]
  intro h
  have := congrArg (fun z : (ZMod 11)ˣ => (z : ZMod 11)) h
  simp only [psi_val, Units.val_one] at this
  revert this
  decide

theorem special_ne (B : ℕ) (x : family 11 B) :
    special 11 5 x.val.1 x.val.2 ≠ QuotientGroup.mk g0 := by
  intro h
  have := psibar_special x.val.1 x.2.1 x.2.2.2.1 x.val.2 x.2.2.2.2.2.2
  rw [h] at this
  exact psibar_g0 this

theorem sl2z_fg : Group.FG SL(2, ℤ) :=
  Group.fg_iff.mpr ⟨{ModularGroup.S, ModularGroup.T},
    SpecialLinearGroup.SL2Z_generators, Set.toFinite _⟩

instance : NeZero (11 : ℕ) := ⟨by norm_num⟩

theorem h1_finite : Finite (H1 11 5) := by
  haveI := sl2z_fg
  haveI : Group.FG (Gamma0 11) := Subgroup.fg_of_index_ne_zero (Gamma0 11)
  haveI : Group.FG (H1 11 5) :=
    Group.fg_of_surjective (f := QuotientGroup.mk' (relations 11 5))
      (QuotientGroup.mk'_surjective _)
  letI inst : CommGroup (H1 11 5) :=
    { (inferInstance : Group (H1 11 5)) with
      mul_comm := by
        intro x y
        induction x using QuotientGroup.induction_on with | H a => ?_
        induction y using QuotientGroup.induction_on with | H b => ?_
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        apply Subgroup.subset_normalClosure
        right; left
        refine ⟨b⁻¹, a⁻¹, ?_⟩
        group }
  apply CommGroup.finite_of_fg_isMulTorsion
  intro x
  induction x using QuotientGroup.induction_on with | H a => ?_
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨5, by norm_num, ?_⟩
  change ((QuotientGroup.mk a : H1 11 5) ^ 5) = 1
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  apply Subgroup.subset_normalClosure
  right; right
  exact ⟨a, rfl⟩

theorem disproof' : ¬ (∀ (N p : ℕ), 0 < N → p.Prime → ∀ a : H1 N p,
    Tendsto (fun B : ℕ =>
      (Nat.card {x : family N B // special N p x.val.1 x.val.2 = a} : ℝ) /
        (Nat.card (family N B) : ℝ))
      atTop (nhds (1 / (Nat.card (H1 N p) : ℝ)))) := by
  intro h
  have ht := h 11 5 (by norm_num) (by norm_num) (QuotientGroup.mk g0)
  have hz : (fun B : ℕ =>
      (Nat.card {x : family 11 B // special 11 5 x.val.1 x.val.2 = QuotientGroup.mk g0} : ℝ) /
        (Nat.card (family 11 B) : ℝ)) = fun _ => 0 := by
    funext B
    have : IsEmpty {x : family 11 B // special 11 5 x.val.1 x.val.2 = QuotientGroup.mk g0} :=
      ⟨fun x => special_ne B x.1 x.2⟩
    rw [Nat.card_of_isEmpty]
    simp
  rw [hz] at ht
  have heq := tendsto_nhds_unique ht tendsto_const_nhds
  haveI := h1_finite
  have hpos : 0 < Nat.card (H1 11 5) := Nat.card_pos
  have : (0 : ℝ) < 1 / (Nat.card (H1 11 5) : ℝ) := by
    apply div_pos one_pos
    exact_mod_cast hpos
  linarith

end

end OMA.X55856

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55856.main) := OMA.X55856.disproof'
