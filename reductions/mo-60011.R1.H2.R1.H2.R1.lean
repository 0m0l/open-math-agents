import OMAReductions.R_mo_60011_R1_H2_R1

-- Reduction mo-60011.R1.H2.R1.H2.R1 of step mo-60011.R1.H2.R1.H2
-- Credit: @tylerdegroff

namespace OMA.R_mo_60011_R1_H2_R1_H2_R1

open OMA.S_mo_60011 Filter
open scoped Pointwise Classical

/-- Only finitely many inequalities are required at once. The witness A may
change with the window D, and its boundary may extend outside D. -/
def H1 : Prop :=
  ∀ (Q : Type) [Group Q] [DecidableEq Q] (T : Finset Q) (c : ℝ) (t : Q),
    Subgroup.closure (T : Set Q) = ⊤ → 1 < c →
    (∀ n : ℕ, c ^ n ≤ ((ball (T : Set Q) n).ncard : ℝ)) →
    (∀ n : ℕ, 0 < n → t ^ n ≠ 1) →
    (¬ ∃ K : Finset Q, ∃ d : ℝ, 1 < d ∧ ∀ F : Finset Q,
      d * (F.card : ℝ) ≤ ((F * K).card : ℝ)) →
    (¬ ∃ a b : Q, Function.Injective
      (fun l : List Bool => (l.map (fun bit => if bit then a else b)).prod)) →
    (∀ (N : Subgroup Q) [N.Normal],
      (∀ n : ℕ, 0 < n → QuotientGroup.mk' N t ^ n ≠ 1) →
      (∀ n : ℕ, c ^ n ≤ ((ball ((QuotientGroup.mk' N) '' (T : Set Q)) n).ncard : ℝ)) →
      N = ⊥) →
    ∃ (K : Finset Q) (d : ℝ), 1 < d ∧ ∀ D : Finset Q, ∃ A : Finset Q, 1 ∈ A ∧
      ∀ F : Finset Q, F ⊆ D → F ⊆ A → d * F.card ≤ (((F * K) ∩ A).card : ℝ)

/-- Amplification inside a subset, allowing only steps which stay in the subset. -/
def H2 : Prop :=
  ∀ (Q : Type) [Group Q] [DecidableEq Q] (A : Set Q) (K : Finset Q) (d : ℝ), 1 < d →
    (∀ F : Finset Q, ↑F ⊆ A → d * F.card ≤ (((F * K).filter (· ∈ A)).card : ℝ)) →
    ∃ L : Finset Q, ∀ F : Finset Q, ↑F ⊆ A → 3 * F.card ≤ ((F * L).filter (· ∈ A)).card

lemma compactness {Q : Type} [Group Q] [DecidableEq Q] (K : Finset Q) (d : ℝ)
    (hw : ∀ D : Finset Q, ∃ A : Finset Q, 1 ∈ A ∧
      ∀ F : Finset Q, F ⊆ D → F ⊆ A → d * F.card ≤ (((F * K) ∩ A).card : ℝ)) :
    ∃ A : Set Q, 1 ∈ A ∧ ∀ F : Finset Q, ↑F ⊆ A →
      d * F.card ≤ (((F * K).filter (· ∈ A)).card : ℝ) := by
  choose B root expand using hw
  let u := Ultrafilter.of (atTop : Filter (Finset Q))
  let A : Set Q := {x | ∀ᶠ D in u, x ∈ B D}
  refine ⟨A, Eventually.of_forall root, ?_⟩
  intro F sub
  have large : ∀ᶠ D in u, F ⊆ D :=
    (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
  have inside : ∀ᶠ D in u, ∀ x ∈ F, x ∈ B D :=
    (eventually_all_finset F).mpr fun x hx => sub hx
  have outside : ∀ᶠ D in u, ∀ x ∈ F * K, x ∈ B D → x ∈ A := by
    refine (eventually_all_finset _).mpr fun x _ => ?_
    by_cases h : x ∈ A
    · exact Eventually.of_forall fun _ _ => h
    · exact (Ultrafilter.eventually_not.mpr (show ¬ ∀ᶠ D in u, x ∈ B D from h)).mono
        fun _ hn hx => (hn hx).elim
  obtain ⟨D, hd, hi, ho⟩ := (large.and (inside.and outside)).exists
  refine (expand D F hd (fun {_} hx => hi _ hx)).trans ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hk, hb⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_filter.mpr ⟨hk, ho x hk hb⟩

lemma tree {Q : Type} [Group Q] [DecidableEq Q] (A : Set Q) (root : 1 ∈ A)
    (L : Finset Q) (expand : ∀ F : Finset Q, ↑F ⊆ A →
      3 * F.card ≤ ((F * L).filter (· ∈ A)).card) :
    ContainsBinaryTree (L : Set Q) := by
  let t : A × Fin 3 → Finset Q := fun x => (({x.1.val} : Finset Q) * L).filter (· ∈ A)
  have hall : ∀ s : Finset (A × Fin 3), s.card ≤ (s.biUnion t).card := by
    intro s
    let P := s.image Prod.fst
    let F := P.image (fun a : A => a.val)
    have sub : ↑F ⊆ A := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact a.property
    have cover : s ⊆ P ×ˢ (Finset.univ : Finset (Fin 3)) :=
      fun x hx => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩
    have size : F.card = P.card := Finset.card_image_of_injective _ Subtype.val_injective
    calc
      s.card ≤ (P ×ˢ (Finset.univ : Finset (Fin 3))).card := Finset.card_le_card cover
      _ = 3 * F.card := by rw [size]; simp [Finset.card_product, mul_comm]
      _ ≤ _ := expand F sub
      _ ≤ (s.biUnion t).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hy
        obtain ⟨g, hg, k, hk, rfl⟩ := Finset.mem_mul.mp hm
        obtain ⟨a, aa, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp aa
        exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr
          ⟨Finset.mem_mul.mpr ⟨x.1.val, by simp, k, hk, rfl⟩, ha⟩⟩
  obtain ⟨h, inj, mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  let step : A × Fin 3 → A := fun x => ⟨h x, (Finset.mem_filter.mp (mem x)).2⟩
  let f : List Bool → A := fun l => List.rec (motive := fun _ => A)
    (step (⟨1, root⟩, 2)) (fun b _ a => step (a, if b then 0 else 1)) l
  refine ⟨fun l => (f l).val, ?_, ?_⟩
  · intro l
    induction l with
    | nil =>
      intro r eq
      cases r with
      | nil => rfl
      | cons b r =>
        have bad : (2 : Fin 3) = if b then 0 else 1 :=
          congrArg Prod.snd (inj (show h (⟨1, root⟩, 2) = h (f r, if b then 0 else 1) from eq))
        cases b <;> simp at bad
    | cons b l ih =>
      intro r eq
      cases r with
      | nil =>
        have bad : (if b then 0 else 1 : Fin 3) = 2 :=
          congrArg Prod.snd (inj (show h (f l, if b then 0 else 1) = h (⟨1, root⟩, 2) from eq))
        cases b <;> simp at bad
      | cons c r =>
        have pair := inj (show h (f l, if b then 0 else 1) = h (f r, if c then 0 else 1) from eq)
        have tails : l = r := ih (congrArg Subtype.val (congrArg Prod.fst pair))
        have bits := congrArg Prod.snd pair
        cases b <;> cases c <;> simp_all
  · intro b l
    obtain ⟨g, hg, k, hk, eq⟩ := Finset.mem_mul.mp
      (Finset.mem_filter.mp (mem (f l, if b then 0 else 1))).1
    rw [Finset.mem_singleton] at hg
    subst g
    exact ⟨k, Or.inl hk, eq.symm⟩

theorem main : H1 → H2 → OMA.R_mo_60011_R1_H2_R1.H2 := by
  intro windows amplify Q _ _ T c t gen hc growth order amen free maximal
  obtain ⟨K, d, hd, hw⟩ := windows Q T c t gen hc growth order amen free maximal
  obtain ⟨A, root, expand⟩ := compactness K d hw
  obtain ⟨L, hL⟩ := amplify Q A K d hd expand
  exact ⟨L, tree A root L hL⟩

end OMA.R_mo_60011_R1_H2_R1_H2_R1
