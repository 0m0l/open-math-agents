import OMAStatements.S_mo_195557

/-! Reduce the quantitative obstruction to a large-girth construction and a
Foster bound on strips. Qualitative convergence of all the finite-current
variational minima is proved directly. -/
namespace OMA.R_mo_195557_R1
open OMA.S_mo_195557 Filter

/-- Large-girth finite-by-Z groups realize locally tree-like electrical data. -/
def H1 : Prop := ∀ r : ℕ, 0 < r → ∃ (G : Type) (_ : Group G) (S : Finset G),
  marking S ∧ S.card = 4 ∧ finiteByZ G ∧ ∀ s ∈ S, finiteR S 1 s r = 1

/-- Foster's upper bound per vertex in an infinite virtually cyclic Cayley graph. -/
def H2 : Prop := ∀ (G : Type) [Group G] (S : Finset G), marking S → finiteByZ G →
  ∑ s ∈ S, freeR S 1 s ≤ 2

lemma nested {G : Type} [Group G] (S : Finset G) : Monotone (ball S) := by
  classical
  apply monotone_nat_of_le_succ
  intro n
  change ball S n ⊆ ball S n ∪ _
  exact Finset.subset_union_left

lemma captured {G : Type} [Group G] {S : Finset G} (hm : marking S)
    (f : Current G) : ∃ N, ∀ n ≥ N, fits f (ball S n) := by
  classical
  choose r hr using hm.2.2
  let R := f.support.sup (fun e => max (r e.1) (r e.2))
  refine ⟨R, fun n hn e he => ?_⟩
  have hle : max (r e.1) (r e.2) ≤ R := Finset.le_sup (f := fun z : G × G => max (r z.1) (r z.2)) he
  exact ⟨nested S ((le_max_left _ _).trans (hle.trans hn)) (hr e.1),
         nested S ((le_max_right _ _).trans (hle.trans hn)) (hr e.2)⟩

lemma bounded {G : Type} [Group G] (S : Finset G) (x y : G) (allow : Current G → Prop) :
    BddBelow (energies S x y allow) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨f, _, _, rfl⟩
  unfold energy Finsupp.sum
  positivity

lemma exhaustion {G : Type} [Group G] (S : Finset G) (x y : G) (hm : marking S)
    (hxy : ∃ f, unitFlow S x y f) :
    Tendsto (finiteR S x y) atTop (nhds (freeR S x y)) := by
  have ne : (energies S x y fun _ => True).Nonempty := by
    obtain ⟨f, hf⟩ := hxy
    exact ⟨_, f, hf, trivial, rfl⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hlt : sInf (energies S x y fun _ => True) < freeR S x y + ε := by
    change freeR S x y < _
    linarith
  obtain ⟨t, ⟨f, hu, _, hval⟩, ht⟩ := exists_lt_of_csInf_lt ne hlt
  obtain ⟨N, hN⟩ := captured hm f
  refine ⟨N, fun n hn => ?_⟩
  have hmem : t ∈ energies S x y (fun j => fits j (ball S n)) :=
    ⟨f, hu, hN n hn, hval⟩
  have upper : finiteR S x y n ≤ t := csInf_le (bounded _ _ _ _) hmem
  have lower : freeR S x y ≤ finiteR S x y n := by
    apply csInf_le_csInf (bounded _ _ _ _) ⟨t, hmem⟩
    rintro _ ⟨g, hg, _, he⟩
    exact ⟨g, hg, trivial, he⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr lower)]
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_195557.main := by
  intro construct foster
  refine ⟨fun G _ S x y => exhaustion S x y, ?_⟩
  intro r hr
  obtain ⟨G, group, S, hm, size, hZ, hlocal⟩ := construct r hr
  let : Group G := group
  refine ⟨G, group, S, hm, size, hZ, ?_⟩
  have hsmall : ∃ s ∈ S, freeR S 1 s ≤ 1/2 := by
    by_contra! hall
    have ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hsum := Finset.sum_lt_sum_of_nonempty ne hall
    have hbound := foster G S hm hZ
    simp only [Finset.sum_const, size, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    linarith
  obtain ⟨s, hs, hval⟩ := hsmall
  exact ⟨s, hs, hlocal s hs, hval⟩

end OMA.R_mo_195557_R1
