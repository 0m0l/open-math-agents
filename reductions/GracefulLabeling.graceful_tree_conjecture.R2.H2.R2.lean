import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R2

-- Reduction GracefulLabeling.graceful_tree_conjecture.R2.H2.R2 of step GracefulLabeling.graceful_tree_conjecture.R2.H2
-- Credit: @bravehon8690

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H2_R2


/-- Obtain bounded multiplicity without asking for any specific support size. -/
def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    let m := T.edgeFinset.card
    let width (f : V → ℕ) : Sym2 V → ℕ :=
      Sym2.lift ⟨fun u v => Nat.dist (f u) (f v), fun u v => Nat.dist_comm (f u) (f v)⟩
    let counts (f : V → ℕ) := ∀ j a : ℕ, a=1 ∨ a=2 ∨ a=3 ∨ a=6 ∨ a=m/6^j →
      (T.edgeFinset.filter (fun e => 6^j*a ∣ width f e)).card = m/(6^j*a)
    let W (f : V → ℕ) := T.edgeFinset.val.map (width f)
    let good (f : V → ℕ) := Function.Injective f ∧ (∀ x, f x ≤ m) ∧ counts f ∧
      ∀ d, (W f).count d ≤ 2
    (∃ f : V → ℕ, Function.Injective f ∧ (∀ x, f x ≤ m) ∧ counts f) →
    ∃ f, good f

/-- Within the bounded multiplicity class, improve the support by at least one
when two distinct values occur twice. The other widths may change freely. -/
def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    let m := T.edgeFinset.card
    let width (f : V → ℕ) : Sym2 V → ℕ :=
      Sym2.lift ⟨fun u v => Nat.dist (f u) (f v), fun u v => Nat.dist_comm (f u) (f v)⟩
    let counts (f : V → ℕ) := ∀ j a : ℕ, a=1 ∨ a=2 ∨ a=3 ∨ a=6 ∨ a=m/6^j →
      (T.edgeFinset.filter (fun e => 6^j*a ∣ width f e)).card = m/(6^j*a)
    let W (f : V → ℕ) := T.edgeFinset.val.map (width f)
    let good (f : V → ℕ) := Function.Injective f ∧ (∀ x, f x ≤ m) ∧ counts f ∧
      ∀ d, (W f).count d ≤ 2
    ∀ f, good f → ∀ a b, a ≠ b → (W f).count a = 2 → (W f).count b = 2 →
      ∃ g, good g ∧ (W f).toFinset.card < (W g).toFinset.card

lemma account (s : Multiset ℕ) (I : Finset ℕ) (size : s.card = I.card)
    (inside : s.toFinset ⊆ I) (cap : ∀ d, s.count d ≤ 2)
    (unique : ∀ a b, a ≠ b → s.count a = 2 → s.count b = 2 → False) :
    I ⊆ s.toFinset ∨ ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ s + {b} = I.val + {a} := by
  let D := s.toFinset
  have hs : D.val ≤ s := Multiset.dedup_le s
  have hi : D.val ≤ I.val := Finset.val_le_iff.mpr inside
  let E := s - D.val
  have split : E + D.val = s := Multiset.sub_add_cancel hs
  have double : ∀ x ∈ E, x ∈ D ∧ s.count x = 2 ∧ E.count x = 1 := by
    intro x hx
    have hx' : x ∈ D := Multiset.mem_toFinset.mpr (by rw [← split]; exact Multiset.mem_add.mpr (.inl hx))
    have h := congrArg (Multiset.count x) split
    rw [Multiset.count_add] at h
    have h₁ := Multiset.one_le_count_iff_mem.mpr hx
    have h₂ := Multiset.one_le_count_iff_mem.mpr (show x ∈ D.val from hx')
    have h₃ := cap x
    exact ⟨hx', by omega, by omega⟩
  by_cases h : I ⊆ D
  · exact Or.inl h
  right
  have lt := Finset.card_lt_card (show D ⊂ I from ⟨inside, h⟩)
  have pos : 0 < E.card := by
    rw [show E = s - D.val from rfl, Multiset.card_sub hs, size, Finset.card_val]
    omega
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp pos
  obtain ⟨ad, atw, ae⟩ := double a ha
  have one : E = {a} := by
    apply Multiset.ext.mpr
    intro x
    by_cases eq : x = a
    · subst x; simpa using ae
    have nx : x ∉ E := fun hx => unique x a eq (double x hx).2.1 atw
    simp [Multiset.count_eq_zero_of_notMem nx, eq]
  have miss : (I.val - D.val).card = 1 := by
    rw [Multiset.card_sub hi, Finset.card_val I, ← size, ← Multiset.card_sub hs]
    change E.card = 1
    rw [one]
    simp
  obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp miss
  have bi : {b} + D.val = I.val := hb ▸ Multiset.sub_add_cancel hi
  have mem : b ∈ I := by
    change b ∈ I.val
    rw [← bi]
    simp
  have bn : b ∉ D := by
    intro hd
    have hcount := congrArg (Multiset.count b) bi
    simp only [Multiset.count_add, Multiset.count_singleton_self] at hcount
    have lb := Multiset.one_le_count_iff_mem.mpr (show b ∈ D.val from hd)
    have ub := Multiset.nodup_iff_count_le_one.mp I.nodup b
    omega
  refine ⟨a, inside ad, b, mem, fun eq => bn (eq ▸ ad), ?_⟩
  rw [← split, one, ← bi]
  ac_rfl

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R2.H2 := by
  intro h₁ h₂ V inst dec T rel tree m width counts initial
  classical
  let W (f : V → ℕ) := T.edgeFinset.val.map (width f)
  let good (f : V → ℕ) := Function.Injective f ∧ (∀ x, f x ≤ m) ∧ counts f ∧
      ∀ d, (W f).count d ≤ 2
  let P (n : ℕ) := ∃ f, good f ∧ m - (W f).toFinset.card = n
  obtain ⟨f, hf⟩ := h₁ T tree initial
  have ex : ∃ n, P n := ⟨_, f, hf, rfl⟩
  obtain ⟨g, hg, hn⟩ := Nat.find_spec ex
  have sz (u : V → ℕ) : (W u).card = m := by simp [W, m]
  have unique : ∀ a b, a ≠ b → (W g).count a = 2 → (W g).count b = 2 → False := by
    intro a b ne ha hb
    obtain ⟨u, hu, gain⟩ := h₂ T tree g hg a b ne ha hb
    change (W g).toFinset.card < (W u).toFinset.card at gain
    have le := Nat.find_min' ex (show P (m - (W u).toFinset.card) from ⟨u, hu, rfl⟩)
    have ub := Multiset.toFinset_card_le (W u)
    rw [sz] at ub
    omega
  obtain ⟨inj, bound, prot, cap⟩ := hg
  refine ⟨g, inj, bound, prot, ?_⟩
  have inside : (W g).toFinset ⊆ Finset.Icc 1 m := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hd)
    induction e using Sym2.inductionOn with
    | _ x y =>
      have adj := T.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      change Nat.dist (g x) (g y) ∈ Finset.Icc 1 m
      refine Finset.mem_Icc.mpr ⟨Nat.dist_pos_of_ne (inj.ne adj.ne), ?_⟩
      have := bound x
      have := bound y
      unfold Nat.dist
      omega
  rcases account (W g) _ (by rw [sz, Nat.card_Icc]; omega) inside cap unique with full | defect
  · left
    intro d hd
    obtain ⟨e, he, eq⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp (full hd))
    induction e using Sym2.inductionOn with
    | _ x y => exact ⟨x, y, T.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he), eq⟩
  · exact Or.inr defect

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H2_R2
