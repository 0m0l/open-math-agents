import OMAReductions.R_mo_243113_R1
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Credit: @bigdegenenergy. -/

open OMA.S_mo_243113 (projLimRing)

private theorem exists_injective_tail (R : ℕ → Type) [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] [∀ i, IsPrincipalIdealRing (R i)]
    (φ : ∀ i : ℕ, R (i + 1) →+* R i) (hs : ∀ i, Function.Surjective (φ i)) :
    ∃ k, ∀ j, k ≤ j → Function.Injective (φ j) := by
  classical
  have hprime (j : ℕ) : (RingHom.ker (φ j)).IsPrime := RingHom.ker_isPrime (φ j)
  have hmax (j : ℕ) (h : (RingHom.ker (φ j)).IsMaximal) :
      (⊥ : Ideal (R j)).IsMaximal := by
    letI := h
    have hm := Ideal.IsMaximal.map_of_surjective_of_ker_le (hs j)
      (le_rfl : RingHom.ker (φ j) ≤ RingHom.ker (φ j))
    rwa [(Ideal.map_eq_bot_iff_le_ker (φ j)).2 le_rfl] at hm
  have hker (j : ℕ) (h : (⊥ : Ideal (R (j + 1))).IsMaximal) :
      RingHom.ker (φ j) = ⊥ :=
    (h.eq_of_le (hprime j).ne_top bot_le).symm
  by_cases hex : ∃ k, ¬ (⊥ : Ideal (R k)).IsMaximal
  · obtain ⟨k, hk⟩ := hex
    have hn (j : ℕ) (hj : k ≤ j) : ¬ (⊥ : Ideal (R j)).IsMaximal := by
      induction j, hj using Nat.le_induction with
      | base => exact hk
      | succ j hj ih =>
        intro h
        apply ih
        apply hmax j
        rw [hker j h]
        exact h
    refine ⟨k, fun j hj => (RingHom.injective_iff_ker_eq_bot (φ j)).2 ?_⟩
    by_contra hne
    letI := hprime j
    exact hn j hj (hmax j (IsPrime.to_maximal_ideal hne))
  · push_neg at hex
    exact ⟨0, fun j _ => (RingHom.injective_iff_ker_eq_bot (φ j)).2 (hker j (hex (j + 1)))⟩

private theorem compatible_lift (R : ℕ → Type) [∀ i, CommRing (R i)]
    (φ : ∀ i : ℕ, R (i + 1) →+* R i) (hs : ∀ i, Function.Surjective (φ i))
    (k : ℕ) (a : R k) : ∃ x : projLimRing R φ, x.val k = a := by
  classical
  choose s hs' using hs
  let up (j : ℕ) (h : k ≤ j) : R j :=
    Nat.leRec (motive := fun j _ => R j) a (fun {i} _ b => s i b) h
  let down (j : ℕ) (h : j ≤ k) : R j :=
    Nat.decreasingInduction (motive := fun j _ => R j) (fun i _ b => φ i b) a h
  have hup : up k (le_refl k) = a := Nat.leRec_self ..
  have hdown : down k (le_refl k) = a := Nat.decreasingInduction_self ..
  let x (j : ℕ) : R j := if h : k ≤ j then up j h else down j (by omega)
  have hxup (j : ℕ) (h : k ≤ j) : x j = up j h := dif_pos h
  have hxdown (j : ℕ) (h : j ≤ k) : x j = down j h := by
    by_cases h' : k ≤ j
    · have hjk : j = k := le_antisymm h h'
      subst j
      rw [hxup k h', hup, hdown]
    · exact dif_neg h'
  refine ⟨⟨x, ?_⟩, (hxup k (le_refl k)).trans hup⟩
  intro j
  change φ j (x (j + 1)) = x j
  by_cases h : k ≤ j
  · rw [hxup j h, hxup (j + 1) (by omega)]
    dsimp only [up]
    rw [Nat.leRec_succ _ _ h]
    exact hs' j (up j h)
  · have h' : j + 1 ≤ k := by omega
    rw [hxdown j (by omega), hxdown (j + 1) h']
    exact (Nat.decreasingInduction_succ_left _ _ h' (by omega)).symm

private theorem limit_equiv_of_injective_tail (R : ℕ → Type) [∀ i, CommRing (R i)]
    (φ : ∀ i : ℕ, R (i + 1) →+* R i) (hs : ∀ i, Function.Surjective (φ i))
    (k : ℕ) (hi : ∀ j, k ≤ j → Function.Injective (φ j)) :
    Nonempty (projLimRing R φ ≃+* R k) := by
  let ev : projLimRing R φ →+* R k :=
    { toFun := fun x => x.val k
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨RingEquiv.ofBijective ev ⟨?_, compatible_lift R φ hs k⟩⟩
  intro x y hxy
  change x.val k = y.val k at hxy
  have hx (j : ℕ) : φ j (x.val (j + 1)) = x.val j := x.property j
  have hy (j : ℕ) : φ j (y.val (j + 1)) = y.val j := y.property j
  apply Subtype.ext
  funext j
  rcases le_total k j with hj | hj
  · induction j, hj using Nat.le_induction with
    | base => exact hxy
    | succ j hj ih => exact hi j hj (by rw [hx, hy, ih])
  · refine Nat.decreasingInduction (motive := fun j _ => x.val j = y.val j)
      (fun i _ e => ?_) hxy hj
    rw [← hx i, ← hy i, e]

theorem OMA.solution : OMA.R_mo_243113_R1.H1 := by
  intro R _ φ hpid hs
  letI (i : ℕ) : IsDomain (R i) := (hpid i).1
  letI (i : ℕ) : IsPrincipalIdealRing (R i) := (hpid i).2
  obtain ⟨k, hk⟩ := exists_injective_tail R φ hs
  exact ⟨k, limit_equiv_of_injective_tail R φ hs k hk⟩
