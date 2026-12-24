import OMAReductions.R_oeis_a257879_R1

-- Reduction oeis-a257879.R1.H1.R2 of step oeis-a257879.R1.H1
-- Credit: @a458312

/-!
A quantitative obstruction to missing a site under Kimberling's Rule 1.
The seed is included among used differences and excluded from the count of moves.
The polynomial estimate in H1 holds without any assumption of a missing site.
H2 is a finite matching estimate. Together they show that a permanent omission
forces a surplus of falls of order at least n^(1/9) on all long prefixes.
Thus H3 only asks for sparse returns of one count below an explicit threshold.

The matching idea is due to @Cameron-Lyons (A257879 LTS notes, Dec 13).
See also @JJYYY-JJY for qualitative negative coverage in A257876, the bounds of
@sunidhiashtekar and @PythonProgrammer77, and the density route of @Qwert-ly.
-/

namespace OMA.R_oeis_a257879_R1_H1_R2

open OMA.S_oeis_a257879

/-- All negative lengths up to H have appeared by a polynomial deadline. -/
def H1 : Prop :=
  ∀ (a : ℕ) (d : ℤ) (H h n : ℕ), 1 ≤ h → h ≤ H → (5000*H^4 + 80*a)*H^5 ≤ n →
    -(h : ℤ) ∈ (state a d n).2

/-- If a positive site is missed, charge all rises and the first r moves'
falls against distinct negative labels or the few small origins. -/
def H2 : Prop :=
  ∀ (a : ℕ) (d : ℤ) (m n r : ℕ), 1 ≤ m → r ≤ n →
    (∀ i ≤ n, aSeq a d (i+1) ≠ m) →
    (∀ b : ℕ, 1 ≤ b → b ≤ max a (2*r+1) → -(b : ℤ) ∈ (state a d n).2) →
    2*n + r ≤ 4*((Finset.range n).filter (fun i =>
      (state a d (i+1)).1.getD 0 0 < (state a d i).1.getD 0 0)).card + 3*m + 6

/-- At arbitrarily large scales r, some prefix after the deadline has
at most r/4 more falls than rises. -/
def H3 : Prop :=
  ∀ (a : ℕ) (d : ℤ) (B : ℕ), ∃ n r : ℕ, B ≤ r ∧ r ≤ n ∧
    (5000*(max a (2*r+1))^4 + 80*a)*(max a (2*r+1))^5 ≤ n ∧
    8*((Finset.range n).filter (fun i =>
      (state a d (i+1)).1.getD 0 0 < (state a d i).1.getD 0 0)).card ≤ 4*n + r

theorem main : H1 → H2 → H3 → OMA.R_oeis_a257879_R1.H1 := by
  intro h1 h2 h3 a d m hm
  by_cases hz : m = 0
  · have ha : a = 0 := by omega
    refine ⟨1, le_rfl, ?_⟩
    rw [hz, ha]
    unfold aSeq
    rw [OMA.R_oeis_a257879_R1.fst_getD_le 0 d 0 1 (1-1) (by omega) (by omega)]
    rfl
  obtain ⟨n,r,hl,hr,ht,hc⟩ := h3 a d (6*m+13)
  by_contra hn
  have miss : ∀ i ≤ n, aSeq a d (i+1) ≠ m :=
    fun i _ he => hn ⟨i+1,by omega,he⟩
  have := h2 a d m n r (by omega) hr miss
    (fun b hb hu => h1 a d _ b n hb hu ht)
  omega

end OMA.R_oeis_a257879_R1_H1_R2
