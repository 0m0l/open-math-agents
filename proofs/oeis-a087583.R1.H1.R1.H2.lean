import OMAReductions.R_oeis_a087583_R1_H1_R1

namespace A587
open OMA.S_oeis_a087583

def a587c (k : ℕ) : ℕ :=
  [2, 3, 5, 11, 7, 29, 37, 103, 59, 271, 19, 107, 349, 127, 359, 157].getD k 0

instance a587dec (a : ℕ → ℕ) (n p : ℕ) : Decidable (eligible a n p) := by
  unfold eligible IsPalindrome; infer_instance

lemma a587_tr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ k ≤ n, a k = b k) (p : ℕ) :
    eligible a n p ↔ eligible b n p := by
  have h1 : usedPrimes a n = usedPrimes b n :=
    Finset.image_congr fun k hk => h k (by simp at hk; omega)
  have h2 : usedDiffs a n = usedDiffs b n :=
    Finset.image_congr fun k hk => by
      simp at hk; simp only [h k (by omega), h (k+1) (by omega)]
  simp only [eligible, h1, h2, h n le_rfl]

lemma a587_ad {x y : ℕ} (h : y ≤ x) : absDiff x y = x - y := by
  unfold absDiff; omega

def a587F (n : ℕ) : Prop :=
  (eligible a587c n (a587c (n+1)) ∧ a587c (n+1) < a587c n ∧
    ∀ p < a587c n, a587c (n+1) ≤ p → eligible a587c n p → p = a587c (n+1)) ∨
  ((∀ p < a587c n, ¬ eligible a587c n p) ∧ a587c n < a587c (n+1) ∧
    eligible a587c n (a587c (n+1)) ∧
    ∀ p < a587c (n+1) + 1, a587c n < p → eligible a587c n p → p = a587c (n+1))

instance (n : ℕ) : Decidable (a587F n) := by unfold a587F; infer_instance

lemma a587_all : ∀ n < 15, a587F n := by decide +kernel

theorem a587_H2 : OMA.R_oeis_a087583_R1_H1_R1.H2 := by
  intro a h0 H
  have key : ∀ m ≤ 15, ∀ k ≤ m, a k = a587c k := by
    intro m
    induction m with
    | zero => intro _ k hk; obtain rfl : k = 0 := by omega
              simpa [a587c] using h0
    | succ m ih =>
      intro hm k hk
      have ih' := ih (by omega)
      rcases Nat.lt_or_ge k (m+1) with hk' | hk'
      · exact ih' k (by omega)
      obtain rfl : k = m + 1 := by omega
      obtain ⟨he, hd, hu⟩ := H m (by omega)
      have tr := a587_tr ih'
      have hx := ih' m le_rfl
      rw [tr] at he
      rcases a587_all m (by omega) with ⟨ey, lt, uq⟩ | ⟨nd, lt, ey, uq⟩
      · have pd : prefersDown a m := ⟨_, (tr _).2 ey, by rw [hx]; exact lt⟩
        obtain ⟨l1, l2⟩ := hd pd
        have := l2 _ ((tr _).2 ey) (by rw [hx]; exact lt)
        rw [hx] at l1 this
        rw [a587_ad l1.le, a587_ad lt.le] at this
        exact uq _ l1 (by omega) he
      · have npd : ¬ prefersDown a m := by
          rintro ⟨p, ep, lp⟩; rw [hx] at lp; exact nd p lp ((tr _).1 ep)
        obtain ⟨l1, l2⟩ := hu npd
        have := l2 _ ((tr _).2 ey)
        rw [hx] at l1
        exact uq _ (by omega) l1 he
  have e := fun k (hk : k ≤ 15) => key 15 le_rfl k hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [e _ (by norm_num)] <;> rfl
end A587

theorem OMA.solution : OMA.R_oeis_a087583_R1_H1_R1.H2 := A587.a587_H2
