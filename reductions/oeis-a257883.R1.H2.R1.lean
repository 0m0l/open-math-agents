import OMAReductions.R_oeis_a257883_R1

/-!
# A density obstruction for skipped negative differences

A skipped difference −r turns every fresh lower target m=x(i)−r into a
strict overshoot x(i+1)<m. Both the new endpoints and the overshoot sizes
are pairwise distinct. Accounting also for the distinct target positions
bounds how many inversions can fit in any window with a filled lower prefix.
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_oeis_a257883_R1_H2_R1
open OMA.S_oeis_a257883 Finset
open scoped Classical

/-- Remaining sparse case, phrased solely through the order of terms:
find a lower future target at distance r whose successor does not overshoot. -/
def H1 : Prop := ∀ a d r : ℤ, 0 ≤ a → 0 ≤ d → 0 < r →
    (∀ (F : Finset ℕ) (L M : ℤ), F.Nonempty →
      (∀ i ∈ F, 0 < x a d i-r ∧ x a d i-r ≤ M ∧
        (∀ j ≤ i, x a d j ≠ x a d i-r) ∧
        ∀ t : ℤ, 0 < t → t ≤ L → ∃ j ≤ i, x a d j=t) →
      3*(F.card : ℤ)+1 ≤ 2*(M-L)) →
    ∃ i j : ℕ, i < j ∧ 0 < x a d j ∧ x a d i=x a d j+r ∧ x a d j ≤ x a d (i+1)

/-- A missing difference forces all windows to satisfy the density bound. -/
def H2 : Prop := ∀ a d r : ℤ, 0 ≤ a → 0 ≤ d → 0 < r →
    (∀ n, y a d n ≠ -r) →
    ∀ (F : Finset ℕ) (L M : ℤ), F.Nonempty →
      (∀ i ∈ F, 0 < x a d i-r ∧ x a d i-r ≤ M ∧
        (∀ j ≤ i, x a d j ≠ x a d i-r) ∧
        ∀ t : ℤ, 0 < t → t ≤ L → ∃ j ≤ i, x a d j=t) →
      3*(F.card : ℤ)+1 ≤ 2*(M-L)

-- The least-step, history and injectivity preliminaries below are
-- reproduced from the imported OEIS A257883 R1 reduction, where they are private.
theorem least_step (A D : List ℤ) :
    IsLeast {h : ℤ | -A.headD 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A} (step A D) := by
  let S : Set ℤ := {h | -A.headD 0 < h ∧ h ∉ D ∧ A.headD 0 + h ∉ A}
  obtain ⟨b, hb⟩ := A.finite_toSet.bddAbove
  obtain ⟨c, hc⟩ := D.finite_toSet.bddAbove
  let u := max (-A.headD 0) (max c (b - A.headD 0)) + 1
  have hu : -A.headD 0 < u ∧ c < u ∧ b < A.headD 0 + u := by dsimp [u]; omega
  have hne : S.Nonempty := ⟨u, hu.1, fun h => (not_le_of_gt hu.2.1) (hc h),
    fun h => (not_le_of_gt hu.2.2) (hb h)⟩
  have hl : BddBelow S := ⟨-A.headD 0, fun _ h => h.1.le⟩
  exact ⟨Int.csInf_mem hne hl, fun _ ht => csInf_le hl ht⟩

theorem history (a d : ℤ) (n : ℕ) (z : ℤ) :
    (z ∈ (state a d n).1 ↔ ∃ i ≤ n, x a d i = z) ∧
    (z ∈ (state a d n).2 ↔ ∃ i ≤ n, y a d i = z) := by
  induction n with
  | zero => simp [state, x, y, eq_comm]
  | succ n ih =>
    constructor
    · change (z ∈ x a d (n+1) :: (state a d n).1) ↔ _
      rw [List.mem_cons, ih.1, eq_comm (a := z)]
      constructor
      · rintro (h | ⟨i, hi, he⟩)
        · exact ⟨_, le_rfl, h⟩
        · exact ⟨i, by omega, he⟩
      · rintro ⟨i, hi, he⟩
        rcases Nat.eq_or_lt_of_le hi with rfl | h
        · exact Or.inl he
        · exact Or.inr ⟨i, by omega, he⟩
    · change (z ∈ y a d (n+1) :: (state a d n).2) ↔ _
      rw [List.mem_cons, ih.2, eq_comm (a := z)]
      constructor
      · rintro (h | ⟨i, hi, he⟩)
        · exact ⟨_, le_rfl, h⟩
        · exact ⟨i, by omega, he⟩
      · rintro ⟨i, hi, he⟩
        rcases Nat.eq_or_lt_of_le hi with rfl | h
        · exact Or.inl he
        · exact Or.inr ⟨i, by omega, he⟩

theorem next_eq (a d : ℤ) (n : ℕ) : x a d (n+1) = x a d n + y a d (n+1) := rfl

theorem next_spec (a d : ℤ) (n : ℕ) :
    0 < x a d (n+1) ∧ x a d (n+1) ∉ (state a d n).1 ∧
    y a d (n+1) ∉ (state a d n).2 := by
  have h := (least_step (state a d n).1 (state a d n).2).1
  change -x a d n < y a d (n+1) ∧ y a d (n+1) ∉ _ ∧ x a d n + y a d (n+1) ∉ _ at h
  rw [next_eq]
  exact ⟨by omega, h.2.2, h.2.1⟩

private theorem no_repeat {f : ℕ → ℤ} (h : ∀ n i, i ≤ n → f i ≠ f (n+1)) :
    Function.Injective f := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact False.elim (h n i (by omega) hij)
  · exact heq
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact False.elim (h n j (by omega) hij.symm)

theorem injective_terms (a d : ℤ) : Function.Injective (x a d) :=
  no_repeat fun n i hi h => (next_spec a d n).2.1 ((history a d n _).1.mpr ⟨i, hi, h⟩)

theorem injective_steps (a d : ℤ) : Function.Injective (y a d) :=
  no_repeat fun n i hi h => (next_spec a d n).2.2 ((history a d n _).2.mpr ⟨i, hi, h⟩)

/-- A skipped negative step must give a strict overshoot if its positive
target has not been visited. -/
theorem overshoot {a d r : ℤ} {i : ℕ} (absent : ∀ n ≤ i+1, y a d n ≠ -r)
    (pos : 0 < x a d i-r) (fresh : ∀ j ≤ i, x a d j ≠ x a d i-r) :
    x a d (i+1) < x a d i-r := by
  have newD : -r ∉ (state a d i).2 := by
    intro h
    obtain ⟨j,hj,e⟩ := (history a d i _).2.mp h
    exact absent j (by omega) e
  have newA : x a d i-r ∉ (state a d i).1 := by
    intro h
    obtain ⟨j,hj,e⟩ := (history a d i _).1.mp h
    exact fresh j hj e
  have hle : y a d (i+1) ≤ -r := (least_step (state a d i).1 (state a d i).2).2
    ⟨by change -x a d i < -r; omega,newD,by change x a d i + -r ∉ (state a d i).1; simpa [sub_eq_add_neg] using newA⟩
  have := absent (i+1) le_rfl
  rw [next_eq]; omega

/-- Distinct positive integers cost at least the triangular number. -/
theorem triangle (S : Finset ℤ) (h : ∀ v ∈ S, 0 < v) :
    (S.card : ℤ)*(S.card+1) ≤ 2*∑ v ∈ S, v := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert v S gt ih =>
    have new : v∉S := fun a => (lt_irrefl v) (gt v a)
    have vpos := h v (mem_insert_self v S)
    have pos (s) (hs : s∈S) := h s (mem_insert_of_mem hs)
    have sub : S ⊆ Icc 1 (v-1) := by
      intro s hs
      exact mem_Icc.mpr ⟨pos s hs,by have := gt s hs; omega⟩
    have card : (S.card : ℤ) ≤ v-1 := by
      have hh : (S.card : ℤ) ≤ ((Icc 1 (v-1)).card : ℤ) := by exact_mod_cast card_le_card sub
      rw [Int.card_Icc_of_le _ _ (by omega)] at hh
      omega
    simp only [card_insert_of_notMem new,Nat.cast_add,Nat.cast_one,sum_insert new]
    nlinarith [ih pos]

/-- Three independent injective coordinates of constant sum produce the
2/3 packing obstruction. -/
theorem three_coordinates {F : Finset ℕ} (hne : F.Nonempty) (u v w : ℕ → ℤ) {C : ℤ}
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (pos : ∀ i ∈ F, 0<u i ∧ 0<v i ∧ 0<w i) (sum : ∀ i ∈ F, u i+v i+w i=C) :
    3*((F.card : ℤ)+1) ≤ 2*C := by
  have one (f : ℕ → ℤ) (inj : Function.Injective f) (hp : ∀ i ∈ F, 0 < f i) :
      (F.card : ℤ)*(F.card+1) ≤ 2*∑ i ∈ F, f i := by
    have h := triangle (F.image f) (by
      intro z hz; obtain ⟨i,hi,rfl⟩ := mem_image.mp hz; exact hp i hi)
    rwa [card_image_of_injective _ inj,sum_image (fun i _ j _ h => inj h)] at h
  have a := one u hu fun i hi => (pos i hi).1
  have b := one v hv fun i hi => (pos i hi).2.1
  have c := one w hw fun i hi => (pos i hi).2.2
  have eq : (∑ i ∈ F, u i)+(∑ i ∈ F, v i)+(∑ i ∈ F, w i)=F.card*C := by
    rw [←sum_add_distrib,←sum_add_distrib]
    calc
      _ = ∑ _i ∈ F, C := sum_congr rfl sum
      _ = _ := by simp
  have mul : (F.card : ℤ)*(3*(F.card+1)) ≤ F.card*(2*C) := by nlinarith only [a,b,c,eq]
  exact le_of_mul_le_mul_left mul (by exact_mod_cast card_pos.mpr hne : (0 : ℤ) < F.card)

theorem main : H1 → H2 → OMA.R_oeis_a257883_R1.H2 := by
  intro sparse bound a d ha hd z hz
  by_contra! missing
  have absent : ∀ n, y a d n ≠ -(-z) := by simpa using missing
  have size := bound a d (-z) ha hd (by omega) absent
  obtain ⟨i,j,hij,pos,shift,noOvershoot⟩ := sparse a d (-z) ha hd (by omega) size
  have fresh (k : ℕ) (hk : k ≤ i) : x a d k ≠ x a d i-(-z) := by
    intro eq
    have := injective_terms a d (show x a d k=x a d j by omega)
    omega
  have := overshoot (fun n _ => absent n) (by omega : 0<x a d i-(-z)) fresh
  omega

end OMA.R_oeis_a257883_R1_H2_R1
