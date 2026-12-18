import OMAStatements.S_mo_316921

/-! Credit: @bigdegenenergy.
The small-cardinality case holds even without commutativity. The remaining
hypothesis is restricted to cardinalities at least four. -/

namespace OMA.R_mo_316921_R2

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], 1 < Fintype.card G → ∀ A : Finset G,
    0 < A.card → A.card ≤ 3 → A.card + 1 < (Fintype.card G).minFac →
      ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
        Function.Injective (fun k : Fin A.card => a k ^ ((k : ℕ) + 1))

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], 1 < Fintype.card G → ∀ A : Finset G,
    4 ≤ A.card → A.card + 1 < (Fintype.card G).minFac →
      ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
        Function.Injective (fun k : Fin A.card => a k ^ ((k : ℕ) + 1))

section SmallCardinality

private theorem finThreeRemaining :
    ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by
  decide

private theorem permThreeExt {σ τ : Equiv.Perm (Fin 3)} {r s : Fin 3}
    (hrs : r ≠ s) (hr : σ r = τ r) (hs : σ s = τ s) : σ = τ := by
  apply Equiv.ext
  intro i
  by_cases hir : i = r
  · simpa [hir] using hr
  by_cases his : i = s
  · simpa [his] using hs
  apply finThreeRemaining (σ r) (σ s) (σ i) (τ i)
  · exact fun h => hrs (σ.injective h)
  · exact fun h => hir (σ.injective h)
  · exact fun h => his (σ.injective h)
  · rw [hr]
    exact fun h => hir (τ.injective h)
  · rw [hs]
    exact fun h => his (τ.injective h)

-- A repeated color in an array with injective rows and columns can spoil
-- only one transversal: two cells of that color force the permutation.
private theorem rainbowThree {α : Type} (f : Fin 3 → Fin 3 → α)
    (hrow : ∀ i, Function.Injective (f i))
    (hcol : ∀ j, Function.Injective (fun i => f i j)) :
    ∃ σ : Equiv.Perm (Fin 3), Function.Injective (fun i => f i (σ i)) := by
  classical
  by_contra h
  have hbad (σ : Equiv.Perm (Fin 3)) :
      ∃ i j : Fin 3, i ≠ j ∧ f i (σ i) = f j (σ j) := by
    have hn : ¬ Function.Injective (fun i => f i (σ i)) := fun hi => h ⟨σ, hi⟩
    simp only [Function.Injective, not_forall, _root_.not_imp] at hn
    obtain ⟨i, j, he, hne⟩ := hn
    exact ⟨i, j, hne, he⟩
  choose r s hrs heq using hbad
  let w (σ : Equiv.Perm (Fin 3)) (b : Bool) : Fin 3 := if b then s σ else r σ
  have hw (σ : Equiv.Perm (Fin 3)) : Function.Injective (w σ) := by
    intro b c hbc
    cases b <;> cases c <;> first | rfl | simp [w, hrs σ, (hrs σ).symm] at hbc
  have hcolor (σ : Equiv.Perm (Fin 3)) (b : Bool) :
      f (w σ b) (σ (w σ b)) = f (r σ) (σ (r σ)) := by
    cases b <;> simp [w, ← heq σ]
  have hcomplete (σ : Equiv.Perm (Fin 3)) (i j : Fin 3)
      (hc : f i j = f (r σ) (σ (r σ))) : j = σ i := by
    have hcs := hc.trans (heq σ)
    by_cases hir : i = r σ
    · subst i
      exact hrow _ hc
    by_cases his : i = s σ
    · subst i
      exact hrow _ hcs
    apply finThreeRemaining (σ (r σ)) (σ (s σ)) j (σ i)
    · exact fun h' => hrs σ (σ.injective h')
    · intro hj
      rw [hj] at hc
      exact hir (hcol _ hc)
    · intro hj
      rw [hj] at hcs
      exact his (hcol _ hcs)
    · exact fun h' => hir (σ.injective h')
    · exact fun h' => his (σ.injective h')
  -- If every transversal were bad, its two chosen offending cells would
  -- give an injection from twelve marked permutations into nine cells.
  let cell : Equiv.Perm (Fin 3) × Bool → Fin 3 × Fin 3 :=
    fun ⟨σ, b⟩ => (w σ b, σ (w σ b))
  have hi : Function.Injective cell := by
    rintro ⟨σ, b⟩ ⟨τ, c⟩ hp
    have hh := congrArg (fun p : Fin 3 × Fin 3 => f p.1 p.2) hp
    change f (w σ b) (σ (w σ b)) = f (w τ c) (τ (w τ c)) at hh
    rw [hcolor σ b, hcolor τ c] at hh
    have hστ : τ = σ := permThreeExt (hrs τ)
      (hcomplete σ (r τ) (τ (r τ)) hh.symm)
      (hcomplete σ (s τ) (τ (s τ)) ((heq τ).symm.trans hh.symm))
    subst τ
    exact Prod.ext rfl (hw σ (congrArg Prod.fst hp))
  have hcard := Fintype.card_le_of_injective cell hi
  norm_num [Fintype.card_prod, Fintype.card_perm, Nat.factorial] at hcard

private theorem injectiveTwo {α : Type} {f : Fin 2 → α} (h01 : f 0 ≠ f 1) :
    Function.Injective f := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h01 h).elim | exact (h01 h.symm).elim

private theorem injectiveThree {α : Type} {f : Fin 3 → α}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) : Function.Injective f := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (h01 h).elim | exact (h01 h.symm).elim
    | exact (h02 h).elim | exact (h02 h.symm).elim
    | exact (h12 h).elim | exact (h12 h.symm).elim

private theorem pairChoice {G : Type} [Group G] {x y : G} (hxy : x ≠ y)
    (hcube : Function.Injective (fun x : G => x ^ (3 : ℕ))) :
    x ≠ y ^ (2 : ℕ) ∨ y ≠ x ^ (2 : ℕ) := by
  by_cases h : x = y ^ (2 : ℕ)
  · right
    intro hy
    have h4 : y ^ (4 : ℕ) = y := by
      calc
        y ^ (4 : ℕ) = (y ^ (2 : ℕ)) ^ (2 : ℕ) := pow_mul y 2 2
        _ = y := by rw [← h, ← hy]
    have h3 : y ^ (3 : ℕ) = 1 := by
      apply mul_right_cancel (b := y)
      rw [← pow_succ, one_mul]
      exact h4
    have hy1 : y = 1 := hcube (by simpa only [one_pow] using h3)
    exact hxy (by simp [h, hy1])
  · exact Or.inl h

private theorem powerColumn {G : Type} [Group G] {x : G} (hx : x ≠ 1)
    (hsq : Function.Injective (fun x : G => x ^ (2 : ℕ))) :
    Function.Injective (fun i : Fin 3 => x ^ ((i : ℕ) + 1)) := by
  apply injectiveThree
  · change x ^ (1 : ℕ) ≠ x ^ (2 : ℕ)
    intro h
    apply hx
    apply mul_left_cancel (a := x)
    simpa only [pow_two, pow_one, mul_one] using h.symm
  · change x ^ (1 : ℕ) ≠ x ^ (3 : ℕ)
    intro h
    apply hx
    apply hsq
    change x ^ (2 : ℕ) = (1 : G) ^ (2 : ℕ)
    rw [one_pow]
    apply mul_right_cancel (b := x)
    rw [← pow_succ, one_mul]
    simpa only [pow_one] using h.symm
  · change x ^ (2 : ℕ) ≠ x ^ (3 : ℕ)
    intro h
    apply hx
    apply mul_left_cancel (a := x ^ (2 : ℕ))
    rw [← pow_succ, mul_one]
    exact h.symm

private theorem twoOrder {G : Type} [Group G] {a : Fin 2 → G}
    (ha : Function.Injective a)
    (hcube : Function.Injective (fun x : G => x ^ (3 : ℕ))) :
    ∃ σ : Equiv.Perm (Fin 2), Function.Injective (fun k => a (σ k) ^ ((k : ℕ) + 1)) := by
  have h01 : a 0 ≠ a 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (ha h)
  rcases pairChoice h01 hcube with h | h
  · refine ⟨Equiv.refl _, injectiveTwo ?_⟩
    change a 0 ^ (1 : ℕ) ≠ a 1 ^ (2 : ℕ)
    simpa only [pow_one] using h
  · refine ⟨Equiv.swap 0 1, injectiveTwo ?_⟩
    change a (Equiv.swap 0 1 0) ^ (1 : ℕ) ≠ a (Equiv.swap 0 1 1) ^ (2 : ℕ)
    simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right, pow_one] using h

private theorem threeOrder {G : Type} [Group G] {a : Fin 3 → G}
    (ha : Function.Injective a)
    (hsq : Function.Injective (fun x : G => x ^ (2 : ℕ)))
    (hcube : Function.Injective (fun x : G => x ^ (3 : ℕ))) :
    ∃ σ : Equiv.Perm (Fin 3), Function.Injective (fun k => a (σ k) ^ ((k : ℕ) + 1)) := by
  classical
  by_cases hid : ∃ i, a i = 1
  · obtain ⟨i, hi⟩ := hid
    let τ := Equiv.swap (2 : Fin 3) i
    let b : Fin 3 → G := fun j => a (τ j)
    have hb : Function.Injective b := ha.comp τ.injective
    have hb2 : b 2 = 1 := by simpa [b, τ] using hi
    have h01 : b 0 ≠ b 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hb h)
    have h0 : b 0 ≠ 1 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hb (h.trans hb2.symm))
    have h1 : b 1 ≠ 1 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hb (h.trans hb2.symm))
    have h0sq : b 0 ^ (2 : ℕ) ≠ 1 := fun h => h0 (hsq (by simpa only [one_pow] using h))
    have h1sq : b 1 ^ (2 : ℕ) ≠ 1 := fun h => h1 (hsq (by simpa only [one_pow] using h))
    rcases pairChoice h01 hcube with h | h
    · refine ⟨τ, injectiveThree ?_ ?_ ?_⟩
      · change b 0 ^ (1 : ℕ) ≠ b 1 ^ (2 : ℕ)
        simpa only [pow_one] using h
      · change b 0 ^ (1 : ℕ) ≠ b 2 ^ (3 : ℕ)
        simpa only [pow_one, hb2, one_pow] using h0
      · change b 1 ^ (2 : ℕ) ≠ b 2 ^ (3 : ℕ)
        simpa only [hb2, one_pow] using h1sq
    · let ρ := Equiv.swap (0 : Fin 3) 1
      have hρ2 : ρ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      refine ⟨ρ.trans τ, injectiveThree ?_ ?_ ?_⟩
      · change b (ρ 0) ^ (1 : ℕ) ≠ b (ρ 1) ^ (2 : ℕ)
        simpa only [ρ, Equiv.swap_apply_left, Equiv.swap_apply_right, pow_one] using h
      · change b (ρ 0) ^ (1 : ℕ) ≠ b (ρ 2) ^ (3 : ℕ)
        rw [hρ2]
        simpa only [ρ, Equiv.swap_apply_left, pow_one, hb2, one_pow] using h1
      · change b (ρ 1) ^ (2 : ℕ) ≠ b (ρ 2) ^ (3 : ℕ)
        rw [hρ2]
        simpa only [ρ, Equiv.swap_apply_right, hb2, one_pow] using h0sq
  · apply rainbowThree (fun i j => a j ^ ((i : ℕ) + 1))
    · intro i
      fin_cases i
      · change Function.Injective (fun j => a j ^ (1 : ℕ))
        simpa only [pow_one] using ha
      · exact hsq.comp ha
      · exact hcube.comp ha
    · exact fun j => powerColumn (fun h => hid ⟨j, h⟩) hsq

private theorem liftOrder {G : Type} [Group G] {A : Finset G} {n : ℕ} (hn : A.card = n)
    (h : ∃ e : Fin n ≃ ↥A,
      Function.Injective (fun k : Fin n => (e k : G) ^ ((k : ℕ) + 1))) :
    ∃ a : Fin A.card → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun k : Fin A.card => a k ^ ((k : ℕ) + 1)) := by
  subst n
  obtain ⟨e, he⟩ := h
  refine ⟨fun k => (e k : G), Subtype.val_injective.comp e.injective, ?_, he⟩
  ext g
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).property
  · intro hg
    exact ⟨e.symm ⟨g, hg⟩, congrArg Subtype.val (e.apply_symm_apply ⟨g, hg⟩)⟩

/-- The small-cardinality case for arbitrary finite groups. -/
theorem smallCase : H1 := by
  intro G _ _ _ A hpos hsmall hbound
  classical
  have hcases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  rcases hcases with h | h | h
  · apply liftOrder h
    exact ⟨(A.equivFinOfCardEq h).symm, fun _ _ _ => Subsingleton.elim _ _⟩
  · apply liftOrder h
    let e := (A.equivFinOfCardEq h).symm
    have hc : (Nat.card G).Coprime 3 := by
      rw [Nat.card_eq_fintype_card]
      exact Nat.coprime_of_lt_minFac (by decide) (by omega)
    obtain ⟨σ, hσ⟩ := twoOrder (Subtype.val_injective.comp e.injective) hc.pow_left_bijective.1
    exact ⟨σ.trans e, hσ⟩
  · apply liftOrder h
    let e := (A.equivFinOfCardEq h).symm
    have hs : (Nat.card G).Coprime 2 := by
      rw [Nat.card_eq_fintype_card]
      exact Nat.coprime_of_lt_minFac (by decide) (by omega)
    have hc : (Nat.card G).Coprime 3 := by
      rw [Nat.card_eq_fintype_card]
      exact Nat.coprime_of_lt_minFac (by decide) (by omega)
    obtain ⟨σ, hσ⟩ := threeOrder (Subtype.val_injective.comp e.injective)
      hs.pow_left_bijective.1 hc.pow_left_bijective.1
    exact ⟨σ.trans e, hσ⟩

end SmallCardinality

theorem main : H1 → H2 → type_of% @OMA.S_mo_316921.main := by
  intro h1 h2 G _ _ hG A hA hp
  by_cases hn : A.card ≤ 3
  · exact h1 G hG A hA hn hp
  · exact h2 G hG A (by omega) hp

end OMA.R_mo_316921_R2
