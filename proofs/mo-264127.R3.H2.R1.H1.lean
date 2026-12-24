import OMAReductions.R_mo_264127_R3_H2_R1

-- Credit: @Deldor14
/- Insert the image together with the small vertex, even if it is already present.
The unused part of each large rate gives an insertion on the large side alone. -/

open Finset
open scoped Classical

namespace NestedRates

variable {I X : Type}

noncomputable def push (L : Finset I) (r : I → ℕ) (p : I → X) (x : X) : ℕ :=
  ∑ i ∈ L, if p i = x then r i else 0

lemma total [Fintype X] (L : Finset I) (r : I → ℕ) (p : I → X) :
    ∑ x, push L r p x = ∑ i ∈ L, r i := by
  unfold push
  rw [sum_comm]
  simp

lemma integrate [Fintype X] (L : Finset I) (r : I → ℕ) (p : I → X) (f : X → ℤ) :
    ∑ x, (push L r p x : ℤ) * f x = ∑ i ∈ L, (r i : ℤ) * f (p i) := by
  simp only [push, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  simp

lemma support (L : Finset I) (r : I → ℕ) (p : I → X) (P : X → Prop)
    (h : ∀ i ∈ L, P (p i)) (x : X) (hne : push L r p x ≠ 0) : P x := by
  by_contra hn
  apply hne
  apply sum_eq_zero
  intro i hi
  exact if_neg (fun e : p i = x => hn (e ▸ h i hi))

lemma dominated (L : Finset I) (r : I → ℕ) (p : I → X) (hp : Function.Injective p)
    (q : X → ℕ) (h : ∀ i, r i ≤ q (p i)) (x : X) : push L r p x ≤ q x := by
  unfold push
  by_cases hx : ∃ i ∈ L, p i = x
  · obtain ⟨i, hi, rfl⟩ := hx
    rw [sum_eq_single_of_mem i hi (fun j _ hji => if_neg (fun eq : p j = p i => hji (hp eq))), if_pos rfl]
    exact h i
  · rw [sum_eq_zero (fun i hi => if_neg (fun he => hx ⟨i, hi, he⟩))]
    exact Nat.zero_le _

lemma bound [Fintype I] (L : Finset I) (r : I → ℕ)
    (h : ∀ i, r i ≤ Fintype.card I) : ∑ i ∈ L, r i ≤ Fintype.card I ^ 2 := by
  calc
    _ ≤ ∑ _i ∈ L, Fintype.card I := sum_le_sum fun i _ => h i
    _ = L.card * Fintype.card I := by simp
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (card_le_univ _)

end NestedRates

open NestedRates

theorem OMA.solution : OMA.R_mo_264127_R3_H2_R1.H1 := by
  classical
  unfold OMA.R_mo_264127_R3_H2_R1.H1
  intro A B _ _ K G e he hadj S D
  let U (s : S) := s.val.1
  let V (s : S) := s.val.2
  let L (s : S) := univ \ U s
  let J (s : S) := univ \ V s
  let r (s : S) (a : A) := ((U s).filter fun i => K.Adj i a).card
  let q (s : S) (b : B) := ((V s).filter fun i => G.Adj i b).card
  let m (s : S) := push (L s) (r s) e
  have hm (s : S) (b : B) : m s b ≤ q s b := by
    apply dominated _ _ _ he
    intro a
    apply card_le_card_of_injOn e
    · intro u hu
      obtain ⟨hu, h⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨s.property u hu, hadj _ _ h⟩
    · exact he.injOn
  let rem (s : S) (b : B) := q s b - m s b
  let left (s : S) (a : A) : S :=
    ⟨(insert a (U s), insert (e a) (V s)), by
      intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (s.property i h)⟩
  let right (s : S) (b : B) : S :=
    ⟨(U s, insert b (V s)), fun i hi => mem_insert_of_mem (s.property i hi)⟩
  let w (s t : S) := push (L s) (r s) (left s) t + push (J s) (rem s) (right s) t
  refine ⟨w, ?_, ?_, ?_⟩
  · intro s
    simp only [w, sum_add_distrib, total]
    have h₁ := bound (L s) (r s) (fun _ => card_le_univ _)
    have h₂ := bound (J s) (rem s) (fun b =>
      (Nat.sub_le (q s b) (m s b)).trans (card_le_univ _))
    have hc := Fintype.card_le_of_injective e he
    nlinarith
  · intro s t ht
    let P (x : S) := (U s).card + (V s).card < (U x).card + (V x).card
    by_cases h : push (L s) (r s) (left s) t = 0
    · refine support (J s) (rem s) (right s) P ?_ t (by simpa [w, h] using ht)
      intro b hb
      change (U s).card + (V s).card < (U s).card + (insert b (V s)).card
      rw [card_insert_of_notMem (mem_sdiff.mp hb).2]
      omega
    · refine support (L s) (r s) (left s) P ?_ t h
      intro a ha
      change (U s).card + (V s).card < (insert a (U s)).card + (insert (e a) (V s)).card
      rw [card_insert_of_notMem (mem_sdiff.mp ha).2]
      have := card_le_card (subset_insert (e a) (V s))
      omega
  · intro s f g
    let df (a : A) := f (insert a (U s)) - f (U s)
    let dg (b : B) := g (insert b (V s)) - g (V s)
    let h (t : S) := (f (U t) - g (V t)) - (f (U s) - g (V s))
    have hleft (a : A) : h (left s a) = df a - dg (e a) := by
      dsimp [h, df, dg, U, V, left]
      ring
    have hright (b : B) : h (right s b) = -dg b := by
      dsimp [h, dg, U, V, right]
      ring
    have balance : (∑ b ∈ J s, (q s b : ℤ) * dg b) =
        (∑ a ∈ L s, (r s a : ℤ) * dg (e a)) + ∑ b ∈ J s, (rem s b : ℤ) * dg b := by
      rw [← integrate (L s) (r s) e dg]
      have cut : (∑ b ∈ J s, (m s b : ℤ) * dg b) = ∑ b, (m s b : ℤ) * dg b := by
        apply sum_subset (subset_univ _)
        intro b _ hb
        have hmem : b ∈ V s := by simpa [J] using hb
        simp [dg, insert_eq_of_mem hmem]
      change _ = (∑ b, (m s b : ℤ) * dg b) + _
      rw [← cut, ← sum_add_distrib]
      apply sum_congr rfl
      intro b _
      rw [← add_mul, show (m s b : ℤ) + (rem s b : ℤ) = q s b by
        rw [← Nat.cast_add, Nat.add_sub_of_le (hm s b)]]
    change (∑ a ∈ L s, (r s a : ℤ) * df a) - (∑ b ∈ J s, (q s b : ℤ) * dg b) =
      ∑ t, (w s t : ℤ) * h t
    rw [balance]
    simp only [w, Nat.cast_add, add_mul, sum_add_distrib, integrate, hleft, hright,
      mul_sub, sum_sub_distrib, mul_neg, sum_neg_distrib]
    ring
