import OMAStatements.S_mo_234054

open OMA.S_mo_234054 MvPolynomial

namespace OMA_Helpers

lemma sum_one (A : StableMap 2 2) : ∑ i, A.deg i = 1 := by
  have h := A.total
  omega

lemma size_one (A : StableMap 2 2) : A.n = 1 := by
  classical
  have h : (∑ _i : Fin A.n, (3 : ℕ)) ≤
      ∑ i, (A.G.degree i + 3 * A.deg i) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : A.deg i = 0
    · have h' := A.stable i hi
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, A.G.card_neighborSet_eq_degree] at h'
      omega
    · omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_one,
    A.G.sum_degrees_eq_twice_card_edges] at h
  have he := A.tree.card_edgeFinset
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h he
  omega

lemma deg_one (A : StableMap 2 2) (i : Fin A.n) : A.deg i = 1 := by
  have hn := size_one A
  have : Subsingleton (Fin A.n) := by rw [hn]; infer_instance
  have h := sum_one A
  rw [Finset.sum_eq_single i (fun j _ hj => (hj (Subsingleton.elim j i)).elim)
    (by simp)] at h
  exact h

def base : StableMap 2 2 where
  n := 1
  G := ⊥
  tree := SimpleGraph.IsTree.of_subsingleton
  node := fun _ _ => none
  distinct := by
    intro i j _ k _ _
    exact Subsingleton.elim _ _
  f := fun _ => id
  deg := fun _ => 1
  morphism := by
    intro i
    refine ⟨X 0, X 1, isHomogeneous_X _ _, isHomogeneous_X _ _, ?_⟩
    intro x y h
    simpa using h
  glue := by simp
  stable := by simp
  total := by simp

lemma iso_base (A : StableMap 2 2) : Isomorphic A base := by
  have hn := size_one A
  have : Subsingleton (Fin A.n) := by rw [hn]; infer_instance
  let e : Fin A.n ≃ Fin base.n := finCongr hn
  have noEdge : ∀ i j, ¬ A.G.Adj i j := fun i j h => h.ne (Subsingleton.elim i j)
  let σ : A.G ≃g base.G :=
    { toEquiv := e
      map_rel_iff' := by
        intro i j
        simp [base, noEdge] }
  refine ⟨σ, A.f, ?_, ?_, ?_⟩
  · intro i
    simpa only [deg_one] using A.morphism i
  · intro i j h
    exact (noEdge i j h).elim
  · intro i x
    rfl

lemma unique_class : Subsingleton (Moduli 2 2) := by
  constructor
  intro a b
  induction a using Quot.inductionOn with
  | h A =>
    induction b using Quot.inductionOn with
    | h B => exact (Quot.sound (iso_base A)).trans (Quot.sound (iso_base B)).symm

lemma linear_eval {p : MvPolynomial (Fin 2) ℂ} (hp : p.IsHomogeneous 1)
    (x y : ℂ) : eval ![x, y] p = x * eval ![1, 0] p + y * eval ![0, 1] p := by
  have h := (mem_homogeneousSubmodule 1 p).mpr hp
  rw [homogeneousSubmodule_one_eq_span_X] at h
  clear hp
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    fin_cases i <;> simp
  | zero => simp
  | add p q _ _ hp hq => simp only [map_add, hp, hq]; ring
  | smul a p _ hp => simp only [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, hp]; ring

lemma proportional {a b c d : ℂ} (hcd : c ≠ 0 ∨ d ≠ 0)
    (h : proj a b = proj c d) : ∃ t : ℂ, a = t * c ∧ b = t * d := by
  by_cases hd : d = 0
  · subst d
    have hc : c ≠ 0 := hcd.resolve_right (not_not.mpr rfl)
    have hb : b = 0 := by
      by_contra hb
      simp [proj, hb] at h
    exact ⟨a / c, (div_mul_cancel₀ _ hc).symm, by simp [hb]⟩
  · have hb : b ≠ 0 := by
      intro hb
      simp [proj, hd, hb] at h
    have he : a / b = c / d := by simpa [proj, hb, hd] using h
    refine ⟨b / d, ?_, (div_mul_cancel₀ _ hd).symm⟩
    rw [div_mul_eq_mul_div, eq_div_iff hd, mul_comm b]
    exact (div_eq_div_iff hb hd).mp he

lemma repr_line (z : Line) : ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ z = proj x y := by
  cases z with
  | none => exact ⟨1, 0, Or.inl one_ne_zero, by simp [proj]⟩
  | some z => exact ⟨z, 1, Or.inr one_ne_zero, by simp [proj]⟩

lemma injective {f : Line → Line} (hf : HasDegree f 1) : Function.Injective f := by
  obtain ⟨p, q, hp, hq, h⟩ := hf
  intro z w he
  obtain ⟨x, y, hxy, rfl⟩ := repr_line z
  obtain ⟨u, v, huv, rfl⟩ := repr_line w
  obtain ⟨_, hx⟩ := h x y hxy
  obtain ⟨hu, hw⟩ := h u v huv
  rw [hx, hw] at he
  obtain ⟨t, ht, ht'⟩ := proportional hu he
  have vanish (r : MvPolynomial (Fin 2) ℂ) (hr : r.IsHomogeneous 1)
      (e : eval ![x, y] r = t * eval ![u, v] r) :
      eval ![x - t * u, y - t * v] r = 0 := by
    rw [linear_eval hr x y, linear_eval hr u v] at e
    rw [linear_eval hr]
    linear_combination e
  have eqs : x - t * u = 0 ∧ y - t * v = 0 := by
    by_contra hne
    have hn : x - t * u ≠ 0 ∨ y - t * v ≠ 0 := not_and_or.mp hne
    exact (h _ _ hn).1.elim (fun h₁ => h₁ (vanish p hp ht))
      (fun h₂ => h₂ (vanish q hq ht'))
  rw [sub_eq_zero.mp eqs.1, sub_eq_zero.mp eqs.2] at hxy ⊢
  have ht0 : t ≠ 0 := by
    intro ht0
    simp [ht0] at hxy
  simp [proj, ht0, mul_div_mul_left _ _ ht0]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_234054.main := by
  have : Nonempty (Moduli 2 2) := ⟨Quot.mk Isomorphic base⟩
  have : Subsingleton (Moduli 2 2) := unique_class
  refine ⟨2, 2, by decide, by decide, inferInstance, inferInstance, ?_⟩
  intro τ
  have : IrreducibleSpace (Moduli 2 2) := { toNonempty := inferInstance }
  refine ⟨Set.univ, by simp [irreducibleComponents_eq_singleton],
    fun A _ => size_one A, Set.univ, isOpen_univ, by simp, ?_⟩
  intro A _ i
  have hf := A.morphism i
  rw [deg_one] at hf
  exact ⟨∅, Set.finite_empty, (OMA_Helpers.injective hf).injOn⟩
