import OMAStatements.S_mo_190705

open OMA.S_mo_190705

namespace OMA.P_mo_190705

def Hs (d : ℕ) (F : Type) [Group F] (φ : F →* MulAut (Torus d)) (m : ℕ) :
    Subgroup (SemidirectProduct (Torus d) F φ) where
  carrier := {g | g.left ^ m = 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, SemidirectProduct.mul_left] at *
    rw [mul_pow, ← map_pow, hb, map_one, ha, one_mul]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, SemidirectProduct.inv_left] at *
    rw [← map_pow, inv_pow, ha, inv_one, map_one]

theorem tor_finite (d m : ℕ) (hm : 0 < m) : {t : Torus d | t ^ m = 1}.Finite := by
  have hpi : (Set.pi Set.univ fun _ : Fin d => {u : AddCircle (1:ℝ) | m • u = 0}).Finite :=
    Set.Finite.pi fun _ => AddCircle.finite_torsion (1:ℝ) hm
  refine (hpi.image Multiplicative.ofAdd).subset ?_
  intro t ht
  refine ⟨Multiplicative.toAdd t, ?_, rfl⟩
  intro i _
  have h := congrArg Multiplicative.toAdd (show t ^ m = 1 from ht)
  rw [toAdd_pow, toAdd_one] at h
  simpa using congrFun h i

theorem H_finite (d : ℕ) (F : Type) [Group F] [Finite F] (φ : F →* MulAut (Torus d))
    (m : ℕ) (hm : 0 < m) : Finite (Hs d F φ m) := by
  have := (tor_finite d m hm).to_subtype
  refine Finite.of_injective (fun h : Hs d F φ m =>
    ((⟨h.val.left, h.prop⟩ : {t : Torus d | t ^ m = 1}), h.val.right)) ?_
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  exact Subtype.ext (SemidirectProduct.ext (congrArg Subtype.val hab.1) hab.2)

theorem approx (m : ℕ) (hm : 0 < m) (x : AddCircle (1:ℝ)) :
    ∃ y : AddCircle (1:ℝ), m • y = 0 ∧ dist y x < 1 / (m:ℝ) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨(((⌊r * m⌋ : ℤ) : ℝ) / m : ℝ), ?_, ?_⟩
  · rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨⌊r * m⌋, ?_⟩
    rw [nsmul_eq_mul]
    field_simp
    simp
  · rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    refine lt_of_le_of_lt (QuotientAddGroup.norm_mk_le_norm) ?_
    have h1 : ((⌊r * m⌋ : ℤ) : ℝ) ≤ r * m := Int.floor_le _
    have h2 : r * m < ((⌊r * m⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have heq : ((⌊r * m⌋ : ℤ) : ℝ) / m - r = (((⌊r * m⌋ : ℤ) : ℝ) - r * m) / m := by
      field_simp
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hm']
    apply div_lt_div_of_pos_right _ hm'
    rw [abs_sub_lt_iff]
    constructor <;> linarith

end OMA.P_mo_190705

theorem OMA.solution : type_of% @OMA.S_mo_190705.main := by
  intro d F _ _ φ
  refine ⟨fun n => OMA.P_mo_190705.Hs d F φ (2 ^ n), ?_, ?_, ?_⟩
  · intro a b hab g hg
    obtain ⟨k, hk⟩ := pow_dvd_pow 2 hab
    show g.left ^ 2 ^ b = 1
    rw [hk, pow_mul, show g.left ^ 2 ^ a = 1 from hg, one_pow]
  · intro n
    exact OMA.P_mo_190705.H_finite d F φ (2 ^ n) (by positivity)
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
    refine ⟨N, fun n hn g => ?_⟩
    choose y hy using fun i =>
      OMA.P_mo_190705.approx (2 ^ n) (by positivity) (Multiplicative.toAdd g.left i)
    refine ⟨⟨⟨Multiplicative.ofAdd y, g.right⟩, ?_⟩, rfl, ?_⟩
    · show (Multiplicative.ofAdd y) ^ 2 ^ n = 1
      apply Multiplicative.toAdd.injective
      funext i
      simp [toAdd_pow, (hy i).1]
    · show dist y (Multiplicative.toAdd g.left) < ε
      rw [dist_pi_lt_iff hε]
      intro i
      calc dist (y i) (Multiplicative.toAdd g.left i) < 1 / ((2 ^ n : ℕ) : ℝ) := (hy i).2
        _ ≤ 1 / (2:ℝ) ^ N := by
          push_cast
          exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by norm_num) hn)
        _ = (1/2:ℝ) ^ N := by rw [one_div_pow]
        _ < ε := hN
