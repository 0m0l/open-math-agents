import OMAReductions.R_Erdos425_erdos_425_parts_ii_R2

-- Reduction Erdos425.erdos_425.parts.ii.R2.H2.R2 of step Erdos425.erdos_425.parts.ii.R2.H2
-- Credit: @Rahpaka

/- Work at powers of two only. The two estimates have no prime-counting
   term. In the second, each large prime fibre used has a second member.
   Singleton fibres must be charged at the original n, before rounding. -/
namespace OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R2
open Filter Finset

/-- Smooth layer at a dyadic endpoint. -/
def H1 : Prop := ∀ r : ℕ, 1 ≤ r → ∃ C : ℕ, ∀ᶠ N : ℕ in atTop,
  (∃ k : ℕ, N = 2 ^ k) → ∀ A : Finset ℕ, A ⊆ Icc 1 N →
  Erdos425.RProductsDistinct r A →
  (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → p ^ 2 ≤ N) →
  A.card ^ (2 * r) ≤ C * N ^ (r + 1)

/-- Repeated large prime fibres at a dyadic endpoint. -/
def H2 : Prop := ∀ r : ℕ, 1 ≤ r → ∃ C : ℕ, ∀ᶠ N : ℕ in atTop,
  (∃ k : ℕ, N = 2 ^ k) → ∀ A : Finset ℕ, A ⊆ Icc 1 N →
  Erdos425.RProductsDistinct r A →
  (∀ a ∈ A, ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ N < p ^ 2 ∧ ∃ b ∈ A, b ≠ a ∧ p ∣ b) →
  A.card ^ (2 * r) ≤ C * N ^ (r + 1)

theorem main : H1 → H2 → OMA.R_Erdos425_erdos_425_parts_ii_R2.H2 := by
  classical
  intro h1 h2 r hr
  obtain ⟨C, hC⟩ := h1 r hr
  obtain ⟨D, hD⟩ := h2 r hr
  obtain ⟨t, ht⟩ := eventually_atTop.1 (hC.and hD)
  refine ⟨2 ^ (2*r) * (C+D) * 2 ^ (r+1), eventually_atTop.2 ⟨max t 2, ?_⟩⟩
  intro n hn A hA hR
  have hn2 : 1 < n := by omega
  let N := 2 ^ Nat.clog 2 n
  have lo : n ≤ N := Nat.le_pow_clog (by decide) n
  have hi : N ≤ 2 * n := by
    have h := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hn2
    have pos := Nat.clog_pos (b := 2) (by decide) hn2
    calc N = 2 ^ (Nat.clog 2 n).pred * 2 := by
           rw [← pow_succ, show (Nat.clog 2 n).pred + 1 = Nat.clog 2 n from Nat.succ_pred_eq_of_pos pos]
         _ ≤ 2 * n := by omega
  have dy : ∃ k : ℕ, N = 2 ^ k := ⟨_, rfl⟩
  have sub (B : Finset ℕ) (hb : B ⊆ A) : B ⊆ Icc 1 N := by
    intro a ha
    obtain ⟨u,v⟩ := mem_Icc.mp (hA (hb ha))
    exact mem_Icc.mpr ⟨u, v.trans lo⟩
  have mono (B : Finset ℕ) (hb : B ⊆ A) : Erdos425.RProductsDistinct r B := by
    intro S T hS hT
    exact hR (hS.trans hb) (hT.trans hb)
  let P := fun a : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ N < p ^ 2
  let B := A.filter P
  let S := A.filter (fun a => ¬ P a)
  have sb : S ⊆ A := filter_subset _ _
  have hs := (ht N (by omega)).1 dy S (sub S sb) (mono S sb) (by
    intro a ha p hp hd
    exact le_of_not_gt fun h => (mem_filter.mp ha).2 ⟨p,hp,hd,h⟩)
  have ex : ∀ a ∈ B, ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ N < p ^ 2 :=
    fun _ h => (mem_filter.mp h).2
  choose! f hf using ex
  let Q := fun a => ∃ b ∈ B, b ≠ a ∧ f b = f a
  let R := B.filter Q
  let U := B.filter (fun a => ¬ Q a)
  have rb : R ⊆ A := (filter_subset _ B).trans (filter_subset _ _)
  have hd := (ht N (by omega)).2 dy R (sub R rb) (mono R rb) (by
    intro a ha
    obtain ⟨ha',b,hb,ne,eq⟩ := mem_filter.mp ha
    obtain ⟨pr,dv,lt⟩ := hf a ha'
    exact ⟨f a,pr,dv,lt,b,mem_filter.mpr ⟨hb,a,ha',ne.symm,eq.symm⟩,ne,
      eq ▸ (hf b hb).2.1⟩)
  have hu : U.card ≤ Nat.primeCounting n := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    apply card_le_card_of_injOn f
    · intro a ha
      have hb : a ∈ B := (mem_filter.mp ha).1
      obtain ⟨l,u⟩ := mem_Icc.mp (hA (mem_filter.mp hb).1)
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_of_dvd l (hf a hb).2.1).trans u)), (hf a hb).1⟩
    · intro a ha b hb eq
      exact by_contra fun h => (mem_filter.mp ha).2 ⟨b,(mem_filter.mp hb).1,Ne.symm h,eq.symm⟩
  have split₁ : B.card + S.card = A.card := card_filter_add_card_filter_not P
  have split₂ : R.card + U.card = B.card := card_filter_add_card_filter_not Q
  have small : A.card - Nat.primeCounting n ≤ 2 * max S.card R.card := by omega
  have bound : (max S.card R.card) ^ (2*r) ≤ (C+D) * N ^ (r+1) := by
    rw [add_mul]
    rcases le_total S.card R.card with h|h
    · rw [max_eq_right h]; exact hd.trans (Nat.le_add_left _ _)
    · rw [max_eq_left h]; exact hs.trans (Nat.le_add_right _ _)
  calc
    _ ≤ (2 * max S.card R.card) ^ (2*r) := Nat.pow_le_pow_left small _
    _ = 2 ^ (2*r) * (max S.card R.card) ^ (2*r) := mul_pow _ _ _
    _ ≤ 2 ^ (2*r) * ((C+D) * (2*n) ^ (r+1)) :=
      Nat.mul_le_mul_left _ (bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)))
    _ = _ := by rw [mul_pow]; ring

end OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R2
