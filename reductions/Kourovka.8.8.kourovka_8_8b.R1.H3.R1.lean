import OMAReductions.R_Kourovka_8_8_kourovka_8_8b_R1

/-!
# Pairwise common powers and strict chains of roots

Credit: @MacChan1203

The construction only asks for common bases two elements at a time.
If no single base works, enumerate the group and absorb the next element
and a witness to strict growth at each stage. Conjugating the new base
makes the old base a literal power, so the resulting cyclic subgroups
are nested inside the group itself. The two obstruction questions are
separated by the absence of mixed orders in a directed example.
-/

namespace OMA.R_Kourovka_8_8_kourovka_8_8b_R1_H3_R1

/-- Construct one nonabelian finite presentation where any two elements
are separately conjugate to powers of a common, pair-dependent base. -/
def H1 : Prop :=
  ∃ (d : ℕ) (R : Finset (FreeGroup (Fin d))),
    let G := FreeGroup (Fin d) ⧸ Subgroup.normalClosure (R : Set (FreeGroup (Fin d)))
    (∃ x y : G, x * y ≠ y * x) ∧
    ∀ x y : G, ∃ b : G, (∃ m : ℤ, IsConj x (b ^ m)) ∧ (∃ n : ℤ, IsConj y (b ^ n))

/-- Exclude a conjugacy-covering chain of strictly growing cyclic groups
in the finitely presented torsion case. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], Group.IsFinitelyPresented G →
    (∃ x y : G, x * y ≠ y * x) → (∀ x : G, IsOfFinOrder x) →
    ∀ a : ℕ → G, (∀ i, ∃ k : ℤ, a (i+1) ^ k = a i) →
      (∀ i, ¬ ∃ k : ℤ, IsConj (a (i+1)) (a i ^ k)) →
      ∃ x : G, ∀ i, ¬ ∃ k : ℤ, IsConj x (a i ^ k)

/-- The corresponding obstruction for torsion-free groups, where
the nontrivial terms of the chain generate infinite cyclic subgroups. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G], Group.IsFinitelyPresented G →
    (∃ x y : G, x * y ≠ y * x) → (∀ x : G, IsOfFinOrder x → x = 1) →
    ∀ a : ℕ → G, (∀ i, ∃ k : ℤ, a (i+1) ^ k = a i) →
      (∀ i, ¬ ∃ k : ℤ, IsConj (a (i+1)) (a i ^ k)) →
      ∃ x : G, ∀ i, ¬ ∃ k : ℤ, IsConj x (a i ^ k)

lemma power_trans {G : Type} [Group G] {x y z : G}
    (h : ∃ i : ℤ, IsConj x (y ^ i)) (k : ∃ j : ℤ, IsConj y (z ^ j)) :
    ∃ m : ℤ, IsConj x (z ^ m) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  obtain ⟨c, hc⟩ := isConj_iff.mp hj
  refine ⟨j * i, hi.trans (isConj_iff.mpr ⟨c, ?_⟩)⟩
  rw [← conj_zpow, hc, zpow_mul]

lemma order_split {G : Type} [Group G]
    (pairs : ∀ x y : G, ∃ b : G, (∃ m : ℤ, IsConj x (b ^ m)) ∧
      (∃ n : ℤ, IsConj y (b ^ n))) :
    (∀ x : G, IsOfFinOrder x) ∨ (∀ x : G, IsOfFinOrder x → x = 1) := by
  classical
  by_cases h : ∀ x : G, IsOfFinOrder x
  · exact Or.inl h
  obtain ⟨x, hx⟩ := not_forall.mp h
  right
  intro y hy
  obtain ⟨b, ⟨m, hm⟩, ⟨n, hn⟩⟩ := pairs x y
  by_cases hz : n = 0
  · simpa [hz] using hn
  obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_zpow_eq_one.mp (hn.isOfFinOrder hy)
  have hb : IsOfFinOrder b :=
    isOfFinOrder_iff_zpow_eq_one.mpr ⟨n * k, mul_ne_zero hz hk, by rwa [zpow_mul]⟩
  exact (hx (hm.symm.isOfFinOrder hb.zpow)).elim

lemma strict_chain {G : Type} [Group G] [Countable G]
    (pairs : ∀ x y : G, ∃ b : G, (∃ m : ℤ, IsConj x (b ^ m)) ∧
      (∃ n : ℤ, IsConj y (b ^ n)))
    (noTop : ¬ ∃ b : G, ∀ x : G, ∃ k : ℤ, IsConj x (b ^ k)) :
    ∃ a : ℕ → G, (∀ i, ∃ k : ℤ, a (i+1) ^ k = a i) ∧
      (∀ i, ¬ ∃ k : ℤ, IsConj (a (i+1)) (a i ^ k)) ∧
      ∀ x : G, ∃ i, ∃ k : ℤ, IsConj x (a i ^ k) := by
  classical
  let P (x y : G) := ∃ k : ℤ, IsConj x (y ^ k)
  obtain ⟨e, he⟩ := exists_surjective_nat G
  have step : ∀ (i : ℕ) (x : G), ∃ y : G,
      (∃ k : ℤ, y ^ k = x) ∧ ¬ P y x ∧ P (e i) y := by
    intro i x
    obtain ⟨w, hw⟩ := not_forall.mp (show ¬ ∀ w, P w x from fun h => noTop ⟨x,h⟩)
    obtain ⟨u, hu, he'⟩ := pairs w (e i)
    obtain ⟨v, ⟨k, hk⟩, hv⟩ := pairs x u
    obtain ⟨c, hc⟩ := isConj_iff.mp hk.symm
    let y := c * v * c⁻¹
    have h : P v y := ⟨1, by rw [zpow_one]; exact isConj_iff.mpr ⟨c,rfl⟩⟩
    have hy : P u y := power_trans hv h
    refine ⟨y, ⟨k, by dsimp [y]; rwa [conj_zpow]⟩, ?_, power_trans he' hy⟩
    exact fun hxy => hw (power_trans (power_trans hu hy) hxy)
  choose f hf using step
  let a : ℕ → G := Nat.rec 1 f
  refine ⟨a, fun i => (hf i (a i)).1, fun i => (hf i (a i)).2.1, ?_⟩
  intro x
  obtain ⟨i, rfl⟩ := he x
  exact ⟨i+1, (hf i (a i)).2.2⟩

theorem main : H1 → H2 → H3 → OMA.R_Kourovka_8_8_kourovka_8_8b_R1.H3 := by
  classical
  rintro ⟨d, R, nc, pairs⟩ torsion torsionFree
  let N := Subgroup.normalClosure (R : Set (FreeGroup (Fin d)))
  let G := FreeGroup (Fin d) ⧸ N
  let q := QuotientGroup.mk' N
  have fp : Group.IsFinitelyPresented G :=
    ⟨d, q, QuotientGroup.mk'_surjective _, by
      rw [show q.ker = N from QuotientGroup.ker_mk' _]
      exact ⟨_, R.finite_toSet, rfl⟩⟩
  have onto : Function.Surjective (fun w : List (Fin d × Bool) => q (FreeGroup.mk w)) := by
    intro x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨w⟩ := v
    exact ⟨w,rfl⟩
  letI : Countable G := onto.countable
  have top : ∃ b : G, ∀ x : G, ∃ k : ℤ, IsConj x (b ^ k) := by
    by_contra h
    obtain ⟨a, roots, strict, cover⟩ := strict_chain pairs h
    have gap : ∃ x : G, ∀ i, ¬ ∃ k : ℤ, IsConj x (a i ^ k) := by
      rcases order_split pairs with ht | ht
      · exact torsion G fp nc ht a roots strict
      · exact torsionFree G fp nc ht a roots strict
    obtain ⟨x, hx⟩ := gap
    obtain ⟨i, hi⟩ := cover x
    exact hx i hi
  obtain ⟨b, hb⟩ := top
  obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective N b
  let c : Σ n : ℕ, FreeGroup (Fin n) × Finset (FreeGroup (Fin n)) := ⟨d,u,R⟩
  refine ⟨{c}, fun _ _ _ => ⟨c, Finset.mem_singleton_self _, nc, ?_⟩⟩
  intro w _
  change ∃ k : ℤ, IsConj (q (FreeGroup.mk w)) (q u ^ k)
  change q u = b at hu
  rw [hu]
  exact hb _

end OMA.R_Kourovka_8_8_kourovka_8_8b_R1_H3_R1
