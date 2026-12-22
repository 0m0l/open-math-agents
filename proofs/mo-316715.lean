import OMAStatements.S_mo_316715

open OMA.S_mo_316715

namespace OMA.P_mo_316715

lemma pair_x (x y : ℂ) (i j : ℕ) (hne : i ≠ j)
    (hi : y = i * x + (i : ℂ)^2) (hj : y = j * x + (j : ℂ)^2) :
    x + (i : ℂ) + j = 0 := by
  have hp : ((i : ℂ) - j) * (x + (i : ℂ) + j) = 0 := by
    linear_combination hj - hi
  apply (mul_eq_zero.mp hp).resolve_left
  intro hz
  apply hne
  exact_mod_cast sub_eq_zero.mp hz

lemma no_triple (p : Plane) (i j k : ℕ) (hi : p ∈ fixedLine i)
    (hj : p ∈ fixedLine j) (hk : p ∈ fixedLine k) :
    i = j ∨ i = k ∨ j = k := by
  by_cases hij : i = j
  · exact Or.inl hij
  cases p with
  | inl p =>
    obtain ⟨x, y⟩ := p
    by_cases hik : i = k
    · exact Or.inr (Or.inl hik)
    right
    right
    have h₁ := pair_x x y i j hij hi hj
    have h₂ := pair_x x y i k hik hi hk
    have he : (j : ℂ) = k := by linear_combination h₁ - h₂
    exact_mod_cast he
  | inr d =>
    change d = some (i : ℂ) at hi
    change d = some (j : ℂ) at hj
    have he := Option.some.inj (hi.symm.trans hj)
    exact False.elim (hij (by exact_mod_cast he))

def point (x : ℂ) (y : ℕ) : Plane := Sum.inl (x, y)

lemma point_injective (x : ℂ) : Function.Injective (point x) := by
  intro a b h
  have he : (a : ℂ) = b := congrArg Prod.snd (Sum.inl.inj h)
  exact_mod_cast he

lemma half_inter (χ : Set Plane → ℤ)
    (hχ : ∀ s : Finset Plane, χ (s : Set Plane) = s.card) :
    χ (fixed ∩ moving (1 / 2)) = 7 := by
  classical
  let f : ℕ → Plane := fun i => point 0 (i ^ 2)
  have hz : (2 : ℂ) * (1 / 2) - 1 = 0 := by norm_num
  have hs : fixed ∩ moving (1 / 2) = ↑((Finset.range 7).image f) := by
    ext p
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨i, hi, hp⟩, hm⟩
      cases p with
      | inl p =>
        obtain ⟨x, y⟩ := p
        change x = 2 * (1 / 2) - 1 at hm
        rw [hz] at hm
        subst x
        change y = (i : ℂ) * 0 + (i : ℂ)^2 at hp
        exact ⟨i, hi, by simp [f, point, hp]⟩
      | inr d =>
        change d = some (i : ℂ) at hp
        change d = none at hm
        simp [hm] at hp
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, hi, ?_⟩, ?_⟩
      · change (↑(i ^ 2) : ℂ) = (i : ℂ) * 0 + (i : ℂ)^2
        simp
      · exact hz.symm
  have hf : Function.Injective f :=
    (point_injective 0).comp (Nat.pow_left_strictMono (n := 2) (by decide)).injective
  rw [hs, hχ, Finset.card_image_of_injective _ hf, Finset.card_range]
  rfl

lemma zero_inter (χ : Set Plane → ℤ)
    (hχ : ∀ s : Finset Plane, χ (s : Set Plane) = s.card) :
    χ (fixed ∩ moving 0) = 6 := by
  classical
  let f : ℕ → Plane := fun j => point (-1) (j * (j + 1))
  have hz : (2 : ℂ) * 0 - 1 = -1 := by simp
  have hs : fixed ∩ moving 0 = ↑((Finset.range 6).image f) := by
    ext p
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨i, hi, hp⟩, hm⟩
      cases p with
      | inl p =>
        obtain ⟨x, y⟩ := p
        change x = 2 * 0 - 1 at hm
        rw [hz] at hm
        subst x
        change y = (i : ℂ) * (-1) + (i : ℂ)^2 at hp
        cases i with
        | zero => exact ⟨0, by decide, by norm_num [f, point, hp]⟩
        | succ j =>
          refine ⟨j, by omega, ?_⟩
          apply congrArg (fun z : ℂ => (Sum.inl (-1, z) : Plane))
          push_cast
          simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one] at hp
          linear_combination -hp
      | inr d =>
        change d = some (i : ℂ) at hp
        change d = none at hm
        simp [hm] at hp
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨j + 1, by omega, ?_⟩, ?_⟩
      · change (↑(j * (j + 1)) : ℂ) =
          (↑(j + 1) : ℂ) * (-1) + (↑(j + 1) : ℂ)^2
        push_cast
        ring
      · exact hz.symm
  have hm : StrictMono (fun j : ℕ => j * (j + 1)) := by
    intro a b hab
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hab (Nat.succ_pos a))
      (Nat.mul_le_mul_left b (Nat.succ_le_succ hab.le))
  have hf : Function.Injective f := (point_injective (-1)).comp hm.injective
  rw [hs, hχ, Finset.card_image_of_injective _ hf, Finset.card_range]
  rfl

end OMA.P_mo_316715

open OMA.P_mo_316715

theorem OMA.solution : type_of% @OMA.S_mo_316715.main := by
  refine ⟨no_triple, by simp, by norm_num [norm_div, Complex.norm_two], ?_⟩
  intro χ b hχ hm hu hc he
  have h₀ := zero_inter χ hχ
  have h₁ := half_inter χ hχ
  have hdiff : euler b (1 / 2) = euler b 0 + 1 := by
    linarith [hm 0, hm (1 / 2), hu 0, hu (1 / 2), hc 0, hc (1 / 2),
      he 0, he (1 / 2)]
  refine ⟨hdiff, ?_⟩
  intro h
  unfold euler at hdiff
  rw [h 0, h 1, h 2, h 3, h 4] at hdiff
  omega
