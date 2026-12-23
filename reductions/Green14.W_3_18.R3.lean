import FormalConjectures.GreensOpenProblems.«14»

-- Credit: @bigdegenenergy.
namespace OMA.R_Green14_W_3_18_R3

open Set

/-- With at most 16 red points, one of the first 17 disjoint blocks of size 18 is blue. -/
def H1 : Prop :=
  ∀ c : Icc (1 : ℕ) 312 → Fin 2,
    Nat.card {x : Icc (1 : ℕ) 312 // c x = 0} ≤ 16 →
    ∃ j : Fin 17, ∀ x, 18 * j.val + 1 ≤ x.val → x.val ≤ 18 * j.val + 18 → c x = 1

/-- The remaining upper-bound case: there are at least 17 red points. -/
def H2 : Prop :=
  ∀ c : Icc (1 : ℕ) 312 → Fin 2,
    17 ≤ Nat.card {x : Icc (1 : ℕ) 312 // c x = 0} →
    (∃ s : Finset (Icc (1 : ℕ) 312), ({(x : ℕ) | x ∈ s}).IsAPOfLength 3 ∧
      ∀ x ∈ s, c x = 0) ∨
    (∃ s : Finset (Icc (1 : ℕ) 312), ({(x : ℕ) | x ∈ s}).IsAPOfLength 18 ∧
      ∀ x ∈ s, c x = 1)

/-- Lower-bound certificate: a coloring on 1 through 311 avoiding both types of AP. -/
def H3 : Prop :=
  ∃ c : Icc (1 : ℕ) 311 → Fin 2,
    ¬ ((∃ s : Finset (Icc (1 : ℕ) 311), ({(x : ℕ) | x ∈ s}).IsAPOfLength 3 ∧
          ∀ x ∈ s, c x = 0) ∨
        (∃ s : Finset (Icc (1 : ℕ) 311), ({(x : ℕ) | x ∈ s}).IsAPOfLength 18 ∧
          ∀ x ∈ s, c x = 1))

theorem sparse_case : H1 := by
  classical
  intro c hc
  by_contra h
  have hcolors : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have hits : ∀ j : Fin 17, ∃ x : Icc (1 : ℕ) 312,
      18 * j.val + 1 ≤ x.val ∧ x.val ≤ 18 * j.val + 18 ∧ c x = 0 := by
    intro j
    by_contra hj
    apply h
    refine ⟨j, ?_⟩
    intro x hlo hhi
    rcases hcolors (c x) with hr | hb
    · exact (hj ⟨x, hlo, hhi, hr⟩).elim
    · exact hb
  choose x hlo hhi hred using hits
  let f : Fin 17 → {y : Icc (1 : ℕ) 312 // c y = 0} := fun j => ⟨x j, hred j⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : (x i).val = (x j).val := congrArg (fun y => y.val.val) hij
    apply Fin.ext
    have hi₁ := hlo i
    have hi₂ := hhi i
    have hj₁ := hlo j
    have hj₂ := hhi j
    omega
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fin] at hcard
  omega

lemma blue_block_ap (c : Icc (1 : ℕ) 312 → Fin 2) (j : Fin 17)
    (hb : ∀ x, 18 * j.val + 1 ≤ x.val → x.val ≤ 18 * j.val + 18 → c x = 1) :
    ∃ s : Finset (Icc (1 : ℕ) 312), ({(x : ℕ) | x ∈ s}).IsAPOfLength 18 ∧
      ∀ x ∈ s, c x = 1 := by
  let a : ℕ := 18 * j.val + 1
  have hj := j.isLt
  let f : Fin 18 → Icc (1 : ℕ) 312 := fun i => ⟨a + i.val, by
    have hi := i.isLt
    change 1 ≤ a + i.val ∧ a + i.val ≤ 312
    dsimp [a]
    omega⟩
  let g : Fin 18 → ℕ := fun i => a + i.val
  let s := Finset.univ.image f
  have hs : {(x : ℕ) | x ∈ s} = Set.range g := by
    ext n
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩
  have hg : Function.Injective g := by
    intro i k hik
    apply Fin.ext
    change a + i.val = a + k.val at hik
    omega
  refine ⟨s, ?_, ?_⟩
  · rw [hs]
    refine ⟨a, 1, ?_, ?_⟩
    · rw [← ENat.card_congr (Equiv.ofInjective g hg), ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]
      rfl
    · ext n
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, by exact_mod_cast i.isLt, by simp [g, nsmul_eq_mul]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, by exact_mod_cast hi⟩, by simp [g, nsmul_eq_mul]⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    apply hb
    · change 18 * j.val + 1 ≤ a + i.val
      dsimp [a]
      omega
    · change a + i.val ≤ 18 * j.val + 18
      have hi := i.isLt
      dsimp [a]
      omega

/-- An interval inclusion transports a monochromatic AP without changing its natural values. -/
lemma lift_progression {m n : ℕ} (hmn : m ≤ n) (c : Icc (1 : ℕ) n → Fin 2)
    {k : ℕ∞} {b : Fin 2}
    (h : ∃ s : Finset (Icc (1 : ℕ) m), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, c ⟨x.val, ⟨x.property.1, x.property.2.trans hmn⟩⟩ = b) :
    ∃ t : Finset (Icc (1 : ℕ) n), ({(x : ℕ) | x ∈ t}).IsAPOfLength k ∧
      ∀ x ∈ t, c x = b := by
  let f : Icc (1 : ℕ) m → Icc (1 : ℕ) n :=
    fun x => ⟨x.val, ⟨x.property.1, x.property.2.trans hmn⟩⟩
  obtain ⟨s, hs, hc⟩ := h
  have he : {(x : ℕ) | x ∈ s.image f} = {(x : ℕ) | x ∈ s} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨f y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, rfl⟩
  refine ⟨s.image f, he.symm ▸ hs, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact hc y hy

lemma guarantee_mono {m n : ℕ} (hmn : m ≤ n)
    (hm : m ∈ Green14.mixedMonoAPGuaranteeSet 3 18) :
    n ∈ Green14.mixedMonoAPGuaranteeSet 3 18 := by
  change (∀ c : Icc (1 : ℕ) n → Fin 2, _)
  intro c
  rcases hm (fun x => c ⟨x.val, ⟨x.property.1, x.property.2.trans hmn⟩⟩) with hr | hb
  · exact Or.inl (lift_progression hmn c hr)
  · exact Or.inr (lift_progression hmn c hb)

theorem main : H1 → H2 → H3 → type_of% @Green14.W_3_18 := by
  intro h1 h2 h3
  have h312 : 312 ∈ Green14.mixedMonoAPGuaranteeSet 3 18 := by
    change (∀ c : Icc (1 : ℕ) 312 → Fin 2, _)
    intro c
    by_cases h : Nat.card {x : Icc (1 : ℕ) 312 // c x = 0} ≤ 16
    · obtain ⟨j, hj⟩ := h1 c h
      exact Or.inr (blue_block_ap c j hj)
    · exact h2 c (by omega)
  have h311 : 311 ∉ Green14.mixedMonoAPGuaranteeSet 3 18 := by
    obtain ⟨c, hc⟩ := h3
    exact fun h => hc (h c)
  have inf_mem := Nat.sInf_mem ⟨312, h312⟩
  unfold Green14.W
  apply le_antisymm (Nat.sInf_le h312)
  by_contra h
  exact h311 (guarantee_mono (by omega) inf_mem)

end OMA.R_Green14_W_3_18_R3
