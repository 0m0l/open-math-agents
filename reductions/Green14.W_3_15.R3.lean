import FormalConjectures.GreensOpenProblems.«14»

/-! A short-period reduction for the mixed van der Waerden number `W 3 15`. -/

-- Credit: @bigdegenenergy
namespace OMA.R_Green14_W_3_15_R3

open Set

/-- The upper bound for colourings invariant under a positive shift of at most 72. -/
def H1 : Prop :=
  ∀ c : Icc (1 : ℕ) 218 → Fin 2,
    (∃ p : ℕ, 0 < p ∧ p ≤ 72 ∧
      ∀ x y : Icc (1 : ℕ) 218, y.val = x.val + p → c y = c x) →
    (∃ s : Finset (Icc 1 218), ({(x : ℕ) | x ∈ s}).IsAPOfLength 3 ∧
      ∀ x ∈ s, c x = 0) ∨
    (∃ s : Finset (Icc 1 218), ({(x : ℕ) | x ∈ s}).IsAPOfLength 15 ∧
      ∀ x ∈ s, c x = 1)

/-- The remaining upper bound, restricted to colourings with no such short period. -/
def H2 : Prop :=
  ∀ c : Icc (1 : ℕ) 218 → Fin 2,
    (¬ ∃ p : ℕ, 0 < p ∧ p ≤ 72 ∧
      ∀ x y : Icc (1 : ℕ) 218, y.val = x.val + p → c y = c x) →
    (∃ s : Finset (Icc 1 218), ({(x : ℕ) | x ∈ s}).IsAPOfLength 3 ∧
      ∀ x ∈ s, c x = 0) ∨
    (∃ s : Finset (Icc 1 218), ({(x : ℕ) | x ∈ s}).IsAPOfLength 15 ∧
      ∀ x ∈ s, c x = 1)

/-- A lower-bound certificate: a colouring of the shorter interval avoiding both APs. -/
def H3 : Prop :=
  ∃ c : Icc (1 : ℕ) 217 → Fin 2,
    (¬ ∃ s : Finset (Icc 1 217), ({(x : ℕ) | x ∈ s}).IsAPOfLength 3 ∧
      ∀ x ∈ s, c x = 0) ∧
    (¬ ∃ s : Finset (Icc 1 217), ({(x : ℕ) | x ∈ s}).IsAPOfLength 15 ∧
      ∀ x ∈ s, c x = 1)

lemma progression {N k a d : ℕ} {c : Icc (1 : ℕ) N → Fin 2} {b : Fin 2}
    (hd : 0 < d) (f : Fin k → Icc (1 : ℕ) N)
    (hf : ∀ i, (f i).val = a + i.val * d) (hc : ∀ i, c (f i) = b) :
    ∃ s : Finset (Icc (1 : ℕ) N), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, c x = b := by
  classical
  let s := Finset.univ.image f
  have hr : {(x : ℕ) | x ∈ s} = range (fun i : Fin k => a + i.val * d) := by
    ext x
    change (∃ y : Icc (1 : ℕ) N, y ∈ s ∧ y.val = x) ↔
      ∃ i : Fin k, a + i.val * d = x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨i, (hf i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hf i⟩
  refine ⟨s, ⟨a, d, ?_, ?_⟩, ?_⟩
  · rw [hr]
    have hinj : Function.Injective (fun i : Fin k => a + i.val * d) := by
      intro i j hij
      exact Fin.ext ((Nat.mul_left_inj (Nat.ne_of_gt hd)).mp (Nat.add_left_cancel hij))
    rw [← ENat.card_congr (Equiv.ofInjective _ hinj)]
    simp [ENat.card_eq_coe_fintype_card]
  · rw [hr]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, ENat.natCast_lt_natCast.mpr i.isLt, by simp [nsmul_eq_mul]⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, ENat.natCast_lt_natCast.mp hj⟩, by simp [nsmul_eq_mul]⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hc i

theorem short_period : H1 := by
  classical
  intro c ⟨p, hp, hp72, hperiod⟩
  by_cases hred : ∃ x : Icc (1 : ℕ) 218, x.val ≤ p ∧ c x = 0
  · obtain ⟨x, hxp, hx⟩ := hred
    have hxlo : 1 ≤ x.val := x.property.1
    let f (i : Fin 3) : Icc (1 : ℕ) 218 := ⟨x.val + i.val * p, by
      have hi : i.val ≤ 2 := by omega
      have hm : i.val * p ≤ 2 * p := Nat.mul_le_mul_right p hi
      exact ⟨by omega, by omega⟩⟩
    left
    apply progression hp f (fun _ => rfl)
    have hf0 : f 0 = x := Subtype.ext (by simp [f])
    have hf1 : c (f 1) = c (f 0) := hperiod _ _ (by simp [f])
    have hf2 : c (f 2) = c (f 1) := hperiod _ _ (by simp [f, two_mul, Nat.add_assoc])
    intro i
    fin_cases i
    · exact (congrArg c hf0).trans hx
    · exact hf1.trans ((congrArg c hf0).trans hx)
    · exact hf2.trans (hf1.trans ((congrArg c hf0).trans hx))
  · have hblue : ∀ n : ℕ, ∀ x : Icc (1 : ℕ) 218, x.val = n → c x = 1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro x hx
        by_cases hle : x.val ≤ p
        · have hnz : c x ≠ 0 := fun hz => hred ⟨x, hle, hz⟩
          have htwo (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
          exact (htwo (c x)).resolve_left hnz
        · have hxhi : x.val ≤ 218 := x.property.2
          let y : Icc (1 : ℕ) 218 := ⟨x.val - p, by exact ⟨by omega, by omega⟩⟩
          have hy : y.val < n := by dsimp [y]; omega
          have heq : x.val = y.val + p := by dsimp [y]; omega
          exact (hperiod y x heq).trans (ih y.val hy y rfl)
    let f (i : Fin 15) : Icc (1 : ℕ) 218 := ⟨1 + i.val, by
      have hi := i.isLt
      exact ⟨by omega, by omega⟩⟩
    right
    exact progression (a := 1) (d := 1) (by decide) f
      (fun i => by simp [f]) (fun i => hblue _ (f i) rfl)

private lemma upward {k r M N : ℕ} (hle : M ≤ N)
    (hM : M ∈ Green14.mixedMonoAPGuaranteeSet k r) :
    N ∈ Green14.mixedMonoAPGuaranteeSet k r := by
  intro c
  let e : Icc (1 : ℕ) M ↪ Icc (1 : ℕ) N :=
    ⟨fun x => ⟨x.val, x.property.1, x.property.2.trans hle⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : Icc (1 : ℕ) N => z.val) h)⟩
  have liftAP (l : ℕ∞) (b : Fin 2)
      (h : ∃ s : Finset (Icc 1 M), ({(x : ℕ) | x ∈ s}).IsAPOfLength l ∧
        ∀ x ∈ s, c (e x) = b) :
      ∃ t : Finset (Icc 1 N), ({(x : ℕ) | x ∈ t}).IsAPOfLength l ∧
        ∀ x ∈ t, c x = b := by
    obtain ⟨s, hs, hcolor⟩ := h
    have heq : {(x : ℕ) | x ∈ s.map e} = {(x : ℕ) | x ∈ s} := by
      ext x
      change (∃ y : Icc (1 : ℕ) N, y ∈ s.map e ∧ y.val = x) ↔
        ∃ y : Icc (1 : ℕ) M, y ∈ s ∧ y.val = x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨e z, Finset.mem_map.mpr ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨s.map e, heq.symm ▸ hs, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact hcolor x hx
  exact (hM (fun x => c (e x))).imp (liftAP k 0) (liftAP r 1)

theorem main : H1 → H2 → H3 → type_of% @Green14.W_3_15 := by
  classical
  intro h1 h2 h3
  have h218 : 218 ∈ Green14.mixedMonoAPGuaranteeSet 3 15 := by
    intro c
    by_cases hp : ∃ p : ℕ, 0 < p ∧ p ≤ 72 ∧
      ∀ x y : Icc (1 : ℕ) 218, y.val = x.val + p → c y = c x
    · exact h1 c hp
    · exact h2 c hp
  have h217 : 217 ∉ Green14.mixedMonoAPGuaranteeSet 3 15 := by
    intro hg
    obtain ⟨c, hr, hb⟩ := h3
    exact (hg c).elim hr hb
  change sInf (Green14.mixedMonoAPGuaranteeSet 3 15) = 218
  apply le_antisymm (Nat.sInf_le h218)
  by_contra! hlt
  exact h217 (upward (by omega) (Nat.sInf_mem ⟨218, h218⟩))

end OMA.R_Green14_W_3_15_R3
