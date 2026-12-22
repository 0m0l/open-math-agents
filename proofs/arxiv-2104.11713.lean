import OMAStatements.S_arxiv_2104_11713
import Mathlib

open scoped BigOperators

theorem OMA.zpow_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℤ) (L : ℂˣ) :
    ∏ i ∈ s, L ^ f i = L ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]

theorem OMA.part2_aux (n : ℕ) (a : Fin (n + 1) → ℕ) (b₀ : ℤ) (b : Fin (n + 1) → ℤ)
    (m : Fin (n + 1) → ℤ) (hm : ∀ i, b₀ = b i + m i * a i) :
    OMA.S_arxiv_2104_11713.CharacterWeight a b₀ b (b₀ - ∑ i, m i) := by
  intro t₀ t h
  set L := t₀ * ∏ j, t j with hL
  have key : ∀ i, t i ^ b i = t i ^ b₀ * L ^ (-m i) := by
    intro i
    have hb : b i = b₀ - (a i : ℤ) * m i := by linarith [hm i]
    rw [hb, zpow_sub, zpow_mul, zpow_natCast, h i, zpow_neg]
  rw [Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib, Finset.prod_zpow,
    OMA.zpow_sum_aux, ← mul_assoc, ← mul_zpow, ← hL, ← zpow_add, Finset.sum_neg_distrib,
    ← sub_eq_add_neg]

theorem OMA.part1_aux (n : ℕ) (a : Fin (n + 1) → ℕ) (ha : ∀ i, 2 ≤ a i) (b₀ : ℤ)
    (b : Fin (n + 1) → ℤ) (u : ℤ) (hu : OMA.S_arxiv_2104_11713.CharacterWeight a b₀ b u)
    (i : Fin (n + 1)) : (a i : ℤ) ∣ b₀ - b i := by
  have hpos : a i ≠ 0 := by have := ha i; omega
  have hζ := Complex.isPrimitiveRoot_exp (a i) hpos
  set η : ℂˣ := (hζ.isUnit hpos).unit
  have hη : IsPrimitiveRoot η (a i) := hζ.isUnit_unit hpos
  have hprod : ∏ j, Pi.mulSingle i η j = η := Fintype.prod_pi_mulSingle' i η
  have := hu η⁻¹ (Pi.mulSingle i η) (by
    intro j
    rw [hprod, inv_mul_cancel]
    by_cases hj : j = i
    · subst hj; simp [hη.pow_eq_one]
    · simp [Pi.mulSingle_eq_of_ne hj])
  rw [hprod, inv_mul_cancel, one_zpow] at this
  rw [Fintype.prod_eq_single i (fun j hj => by simp [Pi.mulSingle_eq_of_ne hj])] at this
  simp only [Pi.mulSingle_eq_same] at this
  rw [inv_zpow', ← zpow_add] at this
  have h2 := (hη.zpow_eq_one_iff_dvd _).1 this
  have h3 : -b₀ + b i = -(b₀ - b i) := by ring
  rw [h3, dvd_neg] at h2
  exact h2

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11713.main := by
  intro n a ha b₀ b
  refine ⟨⟨fun ⟨u, hu⟩ i => OMA.part1_aux n a ha b₀ b u hu i, fun h => ?_⟩,
    fun m hm => OMA.part2_aux n a b₀ b m hm⟩
  refine ⟨_, OMA.part2_aux n a b₀ b (fun i => (b₀ - b i) / a i) (fun i => ?_)⟩
  have := Int.ediv_mul_cancel (h i)
  linarith
