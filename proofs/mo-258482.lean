import OMAStatements.S_mo_258482
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210W1.P258482

open OMA.S_mo_258482

variable {R : Type} [Ring R]

theorem rl_zero {m k : Nat} {g : (Fin m → R) → (Fin k → R)} (hg : IsRightLin g)
    (v : Fin m → R) (hv : ∀ x, v x = 0) (j : Fin k) : g v j = 0 := by
  have e : v = fun x => v x * 0 := funext fun x => by simp [hv]
  rw [e, hg.2]; simp

theorem vec_empty {m : Nat} (h : m = 0) (v : Fin m → R) : ∀ x, v x = 0 :=
  fun x => absurd x.2 (by omega)

theorem rl_sum {m k : Nat} {g : (Fin m → R) → (Fin k → R)} (hg : IsRightLin g)
    (w : Fin m → R) (j : Fin k) :
    g w j = ∑ x, g (fun y => if y = x then 1 else 0) j * w x := by
  classical
  have key : ∀ S : Finset (Fin m),
      g (fun y => if y ∈ S then w y else 0) j =
        ∑ x ∈ S, g (fun y => if y = x then 1 else 0) j * w x := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using rl_zero hg (fun _ => (0 : R)) (fun _ => rfl) j
    | insert x S hx ih =>
      rw [Finset.sum_insert hx, ← ih, ← hg.2, ← hg.1]
      congr 1
      funext y
      by_cases hy : y = x
      · subst hy; simp [hx]
      · simp [hy]
  have := key Finset.univ
  simpa using this

theorem ideal_sum {I : R → Prop} (hI : IsLeftIdeal I) {ι : Type} (S : Finset ι) (c : ι → R)
    (hc : ∀ x ∈ S, I (c x)) : I (∑ x ∈ S, c x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hI.1
  | insert x S hx ih =>
    rw [Finset.sum_insert hx]
    exact hI.2.1 _ _ (hc x (Finset.mem_insert_self x S))
      (ih fun y hy => hc y (Finset.mem_insert_of_mem hy))

/-- The chain map used for part 1. -/
def F1 (n : Int → Nat) (a k : Int) : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + k)) → R) :=
  fun i v j => if h : i = a ∧ (j : ℕ) = 0 ∧ 0 < n i then v ⟨0, h.2.2⟩ else 0

theorem F1_lin (n : Int → Nat) (a k : Int) (i : Int) : IsRightLin (F1 (R := R) n a k i) := by
  constructor
  · intro u v j
    simp only [F1]
    split_ifs <;> simp
  · intro u r j
    simp only [F1]
    split_ifs <;> simp

theorem part1 (I : R → Prop) (n : Int → Nat)
    (d : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 1)) → R)) (a b : Int)
    (hI : IsLeftIdeal I) (hC : IsComplex n d) (hM : IsMinimal I n d) (hB : IsBoundedIn n a b)
    (ha : 0 < n a) (hb : 0 < n b) (hab : a < b) :
    ∃ f : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + (b - a))) → R),
      IsChainMap n d (b - a) f ∧ ¬ IsNullHomotopic n d (b - a) f := by
  refine ⟨F1 n a (b - a), ⟨F1_lin n a (b - a), ?_⟩, ?_⟩
  · intro i v j
    by_cases hi : i = a
    · subst hi
      have h0 : n (i + 1 + (b - i)) = 0 := hB _ (Or.inr (by omega))
      have := j.2
      omega
    · have hz : ∀ x, F1 n a (b - a) i v x = 0 := fun x => by
        simp only [F1]; rw [dif_neg (by tauto)]
      have lhs : castVec (congrArg n (Int.add_right_comm i (b - a) 1))
          (d (i + (b - a)) (F1 n a (b - a) i v)) j = 0 := rl_zero (hC.1 _) _ hz _
      rw [lhs]
      simp only [F1]
      split_ifs with h
      · have hni : n i = 0 := hB _ (Or.inl (by omega))
        exact (rl_zero (hC.1 i) v (vec_empty hni v) _).symm
      · rfl
  · rintro ⟨s, hs, hrel⟩
    have hk : n (a + (b - a)) = n b := by congr 1; omega
    let e0 : Fin (n a) → R := fun x => if (x : ℕ) = 0 then 1 else 0
    let j0 : Fin (n (a + (b - a))) := ⟨0, by rw [hk]; exact hb⟩
    have h := hrel a e0 j0
    have hl : F1 n a (b - a) a e0 j0 = 1 := by
      simp [F1, e0, j0, ha]
    rw [hl] at h
    apply hI.2.2.2
    rw [h]
    apply hI.2.1
    · exact hM _ _ _
    · simp only [castVec]
      rw [rl_sum (hs (a + 1))]
      apply ideal_sum hI
      intro x _
      exact hI.2.2.1 _ _ (hM _ _ _)

theorem part2 (I : R → Prop) (n : Int → Nat)
    (d : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 1)) → R)) (a b : Int)
    (hI : IsLeftIdeal I) (hC : IsComplex n d) (hM : IsMinimal I n d) (hB : IsBoundedIn n a b)
    (ha : 0 < n a) (hb : 0 < n b) (hab : a ≤ b) (hT : IsTilting n d) : a = b := by
  by_contra hne
  obtain ⟨f, hf, hnf⟩ := part1 I n d a b hI hC hM hB ha hb (lt_of_le_of_ne hab hne)
  exact hnf (hT (b - a) (by omega) f hf)

theorem part3 (I : R → Prop) (n : Int → Nat)
    (d : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 1)) → R)) (a b : Int)
    (hI : IsLeftIdeal I) (hC : IsComplex n d) (hM : IsMinimal I n d) (hB : IsBoundedIn n a b)
    (ha : 0 < n a) (hb : 0 < n b) (hab : a ≤ b) (hT : IsTilting n d) (h1 : n a = 1) :
    (∀ f : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R),
          IsNullHomotopic n d 0 f →
          ∀ i : Int, ∀ v : Fin (n i) → R, ∀ j : Fin (n (i + 0)), f i v j = 0) ∧
        ∃ ev : (∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R)) → R,
        ∃ sc : R → (∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R)),
          (∀ r : R, IsChainMap n d 0 (sc r)) ∧
          (∀ r : R, ev (sc r) = r) ∧
          (∀ f : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R),
            IsChainMap n d 0 f →
            ∀ i : Int, ∀ v : Fin (n i) → R, ∀ j : Fin (n (i + 0)),
              f i v j = sc (ev f) i v j) ∧
          ev (fun i v => castVec (congrArg n (Int.add_zero i).symm) v) = 1 ∧
          (∀ f g : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R),
            ev (fun i v j => f i v j + g i v j) = ev f + ev g) ∧
          (∀ f g : ∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R),
            IsChainMap n d 0 g →
            ev (fun i v => g i (castVec (congrArg n (Int.add_zero i)) (f i v))) =
              ev g * ev f) := by
  have hab' := part2 I n d a b hI hC hM hB ha hb hab hT
  subst hab'
  have hz : ∀ i, i ≠ a → n i = 0 := fun i hi => hB i (by omega)
  have ha0 : n (a + 0) = 1 := by simpa using h1
  refine ⟨?_, ?_⟩
  · rintro f ⟨s, hs, hrel⟩ i v j
    rw [hrel i v j]
    by_cases hi : i = a
    · subst hi
      simp only [castVec]
      rw [rl_zero (hC.1 _) _ (vec_empty (hz _ (by omega)) _),
        rl_zero (hs _) _ (vec_empty (hz _ (by omega)) _)]
      simp
    · have := j.2
      have h0 : n (i + 0) = 0 := by simpa using hz i hi
      omega
  · let ev : (∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R)) → R :=
      fun f => f a (fun _ => 1) ⟨0, by omega⟩
    let sc : R → (∀ i : Int, (Fin (n i) → R) → (Fin (n (i + 0)) → R)) :=
      fun r i v j => r * castVec (congrArg n (Int.add_zero i).symm) v j
    refine ⟨ev, sc, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      refine ⟨fun i => ⟨fun u v j => by simp [sc, castVec, mul_add],
        fun u r' j => by simp [sc, castVec, mul_assoc]⟩, ?_⟩
      intro i v j
      by_cases hi : i + 1 = a
      · have hni : n i = 0 := hz i (by omega)
        have hni0 : n (i + 0) = 0 := by simpa using hni
        have hl : castVec (congrArg n (Int.add_right_comm i 0 1)) (d (i + 0) (sc r i v)) j = 0 :=
          rl_zero (hC.1 _) _ (vec_empty hni0 _) _
        rw [hl]
        simp only [sc, castVec]
        rw [rl_zero (hC.1 i) v (vec_empty hni v)]
        simp
      · have := j.2
        have h0 : n (i + 1 + 0) = 0 := by simpa using hz (i + 1) hi
        omega
    · intro r
      simp [ev, sc, castVec]
    · intro f hf i v j
      by_cases hi : i = a
      · subst hi
        have hv : v = fun x => (fun _ => (1 : R)) x * v ⟨0, by omega⟩ := by
          funext x
          have : x = ⟨0, by omega⟩ := Fin.ext (by have := x.2; omega)
          rw [this]; simp
        have e1 : f i v j = f i (fun x => (fun _ => (1 : R)) x * v ⟨0, by omega⟩) j :=
          congrArg (fun w => f i w j) hv
        rw [e1, (hf.1 i).2]
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by have := j.2; omega)
        rw [hj]
        simp [ev, sc, castVec]
      · have := j.2
        have h0 : n (i + 0) = 0 := by simpa using hz i hi
        omega
    · simp [ev, castVec]
    · intro f g
      rfl
    · intro f g hg
      simp only [ev]
      have hw : castVec (congrArg n (Int.add_zero a)) (f a (fun _ => 1)) =
          fun x => (fun _ => (1 : R)) x * f a (fun _ => 1) ⟨0, by omega⟩ := by
        funext x
        simp only [castVec, one_mul]
        congr 1
        exact Fin.ext (by have := x.2; simp; omega)
      rw [hw, (hg.1 a).2]

end OMA.X210W1.P258482

open OMA.X210W1.P258482 in
theorem OMA.solution : type_of% @OMA.S_mo_258482.main := by
  intro R _ I n d a b hI hC hM hB ha hb
  exact ⟨fun hab => part1 I n d a b hI hC hM hB ha hb hab,
    fun hab hT => part2 I n d a b hI hC hM hB ha hb hab hT,
    fun hab hT h1 => part3 I n d a b hI hC hM hB ha hb hab hT h1⟩
