import OMAStatements.S_mo_288103
import Mathlib

namespace OMA.P288103
open scoped RealInnerProductSpace

abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

def Af (x : E4) : E4 := WithLp.toLp 2 ![x 1, x 2, x 3, -x 0]
def Ai (x : E4) : E4 := WithLp.toLp 2 ![-x 3, x 0, x 1, x 2]

noncomputable def A : E4 ≃ₗᵢ[ℝ] E4 where
  toFun := Af
  invFun := Ai
  map_add' x y := by
    ext i; fin_cases i <;> simp [Af] <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp [Af]
  left_inv x := by
    ext i; fin_cases i <;> simp [Af, Ai]
  right_inv x := by
    ext i; fin_cases i <;> simp [Af, Ai]
  norm_map' x := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Af, Fin.sum_univ_four]
    ring

lemma A_apply (x : E4) : A x = WithLp.toLp 2 ![x 1, x 2, x 3, -x 0] := rfl

lemma A4 (x : E4) : (A ^ 4) x = -x := by
  have : A ^ 4 = A * A * A * A := by simp [pow_succ]
  rw [this]
  ext i; fin_cases i <;> simp [A_apply]

lemma A8 : A ^ 8 = 1 := by
  ext x : 1
  have : A ^ 8 = A ^ 4 * A ^ 4 := by rw [← pow_add]
  rw [this, LinearIsometryEquiv.coe_mul, Function.comp_apply, A4, A4, neg_neg]
  rfl

lemma fix_pow (g : E4 ≃ₗᵢ[ℝ] E4) (x : E4) (h : g x = x) (m : ℕ) : (g ^ m) x = x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply, h, ih]

lemma A_pow_red (t r : ℕ) (h : r = 8 * t + 4) : A ^ r = A ^ 4 := by
  rw [h, pow_add, pow_mul, A8, one_pow, one_mul]

lemma mem_gamma (g : E4 ≃ₗᵢ[ℝ] E4) (hg : g ∈ Subgroup.zpowers A) :
    ∃ r : ℕ, r < 8 ∧ g = A ^ r := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  refine ⟨(k % 8).toNat, by omega, ?_⟩
  rw [zpow_eq_zpow_emod' k A8]
  rw [← zpow_natCast]
  congr 1
  push_cast
  omega

lemma free (r : ℕ) (hr : r < 8) (x : E4) (hx : (A ^ r) x = x) (h0 : r ≠ 0) : x = 0 := by
  have h4 : (A ^ 4) x = x := by
    interval_cases r
    · omega
    · have := fix_pow _ x hx 4; rwa [← pow_mul, A_pow_red 0 _ rfl] at this
    · have := fix_pow _ x hx 2; rwa [← pow_mul] at this
    · have := fix_pow _ x hx 4; rwa [← pow_mul, A_pow_red 1 _ rfl] at this
    · exact hx
    · have := fix_pow _ x hx 4; rwa [← pow_mul, A_pow_red 2 _ rfl] at this
    · have := fix_pow _ x hx 2; rwa [← pow_mul, A_pow_red 1 _ rfl] at this
    · have := fix_pow _ x hx 4; rwa [← pow_mul, A_pow_red 3 _ rfl] at this
  rw [A4] at h4
  have : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 1 [← h4]; simp
  exact (smul_eq_zero.mp this).resolve_left (by norm_num)

noncomputable def e1 : E4 := WithLp.toLp 2 ![1, 0, 0, 0]
noncomputable def pp : E4 := WithLp.toLp 2 ![1/2, 1/2, 1/2, 1/2]

lemma e1_norm : ‖e1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [e1, Fin.sum_univ_four]

lemma pp_norm : ‖pp‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [pp, Fin.sum_univ_four]
  norm_num

lemma e1_orbit (r : ℕ) (hr : r < 8) (h0 : r ≠ 0) : ⟪e1, (A ^ r) e1⟫ ≤ 0 := by
  interval_cases r
  · omega
  all_goals
    simp only [pow_succ, pow_zero, one_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    simp [A_apply, e1, PiLp.inner_apply, Fin.sum_univ_four]

lemma pp_inner : ⟪pp, A pp⟫ = 1 / 2 := by
  simp [A_apply, pp, PiLp.inner_apply, Fin.sum_univ_four]
  norm_num

end OMA.P288103

open OMA.P288103 in
open scoped RealInnerProductSpace in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288103.main) := by
  intro H
  have hA1 : A ≠ 1 := by
    intro h
    have := congrArg (fun g => (g e1) 0) h
    simp [A_apply, e1] at this
  have hne : Subgroup.zpowers A ≠ ⊥ := by
    intro h
    have : A ∈ Subgroup.zpowers A := Subgroup.mem_zpowers A
    rw [h, Subgroup.mem_bot] at this
    exact hA1 this
  have hfin : ((Subgroup.zpowers A : Set (E4 ≃ₗᵢ[ℝ] E4))).Finite := by
    apply (Set.finite_range (fun r : Fin 8 => A ^ (r : ℕ))).subset
    intro g hg
    obtain ⟨r, hr, rfl⟩ := mem_gamma g hg
    exact ⟨⟨r, hr⟩, rfl⟩
  have hfree : ∀ g ∈ Subgroup.zpowers A, ∀ p ∈ Metric.sphere (0 : E4) 1, g p = p → g = 1 := by
    intro g hg p hp hgp
    obtain ⟨r, hr, rfl⟩ := mem_gamma g hg
    by_cases h0 : r = 0
    · subst h0; rfl
    · have := free r hr p hgp h0
      rw [this] at hp; simp at hp
  have key := H 3 (by norm_num) (Subgroup.zpowers A) hne hfin hfree e1
    (by rw [mem_sphere_zero_iff_norm]; exact e1_norm) pp
    (by rw [mem_sphere_zero_iff_norm]; exact pp_norm)
  have hbdd : BddBelow {d : ℝ | ∃ g ∈ Subgroup.zpowers A, g ≠ 1 ∧ d = Real.arccos ⟪pp, g pp⟫} :=
    ⟨0, fun d ⟨g, _, _, hd⟩ => hd ▸ Real.arccos_nonneg _⟩
  have h1 : OMA.S_mo_288103.r (Subgroup.zpowers A) pp < Real.pi / 2 := by
    refine lt_of_le_of_lt (csInf_le hbdd ⟨A, Subgroup.mem_zpowers A, hA1, rfl⟩) ?_
    rw [Real.arccos_lt_pi_div_two, pp_inner]; norm_num
  have h2 : Real.pi / 2 ≤ OMA.S_mo_288103.r (Subgroup.zpowers A) e1 := by
    refine le_csInf ?_ ?_
    · exact ⟨Real.arccos ⟪e1, A e1⟫, ⟨A, Subgroup.mem_zpowers A, hA1, rfl⟩⟩
    rintro d ⟨g, hg, hg1, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_gamma g hg
    have h0 : r ≠ 0 := by rintro rfl; exact hg1 (pow_zero A)
    rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos (e1_orbit r hr h0)
  linarith
