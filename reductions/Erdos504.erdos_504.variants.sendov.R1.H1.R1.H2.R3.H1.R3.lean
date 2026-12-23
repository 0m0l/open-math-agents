import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3
import Mathlib

-- Reduction Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R3.H1.R3 of step Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R3.H1
-- Credit: @jangsa

/-
# The weighted Sendov bound: sparse stars and necessary coverage inequalities

Put K = 2n-1 and U = 2^(n-3). We replace the power-set maxima by actual
independent sets S of spare line classes. The Boolean cube at a vertex
represents all orientations of its spare lines. No choice of signs for
one vertex can destroy the separation from a different vertex.

The key estimate, localCaps, bounds the weight of *all* vertices seeing
some direction in a directed window of one, two, or three ticks by 2U,
3U, or 4U, respectively. The witnesses need not use a common endpoint.
In particular, a counterexample leaves weight greater than U outside
any two directions, and outside any three successive directions.
A vertex of weight above U forces a narrow star, which gives the desired
bound. The base case n = 4 follows by packing two kinds of short arcs.
Two-level counting also settles every instance with at most five centers.

The two remaining problems have n ≥ 5. In the first there is a distinguished
center with at most four incident directions and weight U. In the second
all weights are at most U/2 and there are at least eleven centers.
Counting the centers of weight U/2 twice gives at least 21. The fiveWindow
inequality leaves more than U/2 outside each directed five-tick window.
In particular no one center can see all its neighbors in five ticks.

The mathematical starting points are S. Hiseman, Erdős #504, second band,
Sections 4 and 5 (especially Theorem 5.2), and the two extreme grades
in his notes, following Ezio99. The proofs here work with signed sets.
https://github.com/SeanHiseman/erdos504-sendov-substitution
https://github.com/Ezio99/sendov-second-band
-/


namespace Sendov504

/-- A bucket of two consecutive directions contributes a single sign bit. -/
lemma pairBound {X : Type} [Fintype X] {m b K : ℕ}
    (h : 2*m+b ≤ K) (A : X → ℕ → Prop)
    (hsep : ∀ x y, x ≠ y → ∃ i < 2*m,
      (A x (i+b) ∧ A y (i+b+K)) ∨ (A y (i+b) ∧ A x (i+b+K)))
    (hgap : ∀ x i j, i < K → j < K → A x i → A x (j+K) → i+2 ≤ j ∨ j+2 ≤ i) :
    Fintype.card X ≤ 2 ^ m := by
  classical
  let code : X → Fin m → Bool := fun x t =>
    decide (∃ i < 2*m, i / 2 = t.val ∧ A x (i+b))
  have diff (x y : X) (i : ℕ) (hi : i < 2*m)
      (hx : A x (i+b)) (hy : A y (i+b+K)) : code x ≠ code y := by
    intro he
    let t : Fin m := ⟨i / 2, by omega⟩
    have hy' : code y t = true := by
      rw [← he]
      exact decide_eq_true ⟨i, hi, rfl, hx⟩
    obtain ⟨j, hj, hjt, hjx⟩ := of_decide_eq_true hy'
    change j / 2 = i / 2 at hjt
    have := hgap y (j+b) (i+b) (by omega) (by omega) hjx hy
    omega
  have hinj : Function.Injective code := by
    intro x y he
    by_contra hxy
    obtain ⟨i, hi, hxy' | hyx'⟩ := hsep x y hxy
    · exact diff x y i hi hxy'.1 hxy'.2 he
    · exact diff y x i hi hyx'.1 hyx'.2 he.symm
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    Fintype.card_le_of_injective code hinj

/-- The narrow-center partition of S. Hiseman, round 6. The first group
sees a positive 2 and uses separating labels in [4,K-2]. The remaining
points use separating labels in [3,K-1]. -/
lemma narrowBound {X : Type} [Fintype X] {n K : ℕ} (hn : 4 ≤ n) (hK : K = 2*n-1)
    (A : X → ℕ → Prop)
    (hsep : ∀ x y, x ≠ y → ∃ i < K, (A x i ∧ A y (i+K)) ∨ (A y i ∧ A x (i+K)))
    (hgap : ∀ x i j, i < K → j < K → A x i → A x (j+K) → i+2 ≤ j ∨ j+2 ≤ i)
    (hwrap : ∀ x, A x K → ¬ A x (K-1+K))
    (hnb : ∀ x, A x K ∨ A x (1+K)) :
    Fintype.card X ≤ 2 ^ (n-2) + 2 ^ (n-3) := by
  classical
  have low (x : X) (i : ℕ) (hi : i < K) (hx : A x i) : 2 ≤ i := by
    rcases hnb x with h0 | h1
    · have := hgap x i 0 hi (by omega) hx (by simpa using h0)
      omega
    · have := hgap x i 1 hi (by omega) hx h1
      omega
  have small (x y : X) (i : ℕ) (hi : i < K)
      (hp : A y 2) (hx : A x i) (hy : A y (i+K)) : 4 ≤ i ∧ i < K-1 := by
    have := low x i hi hx
    have := hgap y 2 i (by omega) hi hp hy
    rcases hnb y with h0 | h1
    · have hne : i ≠ K-1 := fun he => hwrap y h0 (he ▸ hy)
      omega
    · have := hgap y 2 1 (by omega) (by omega) hp h1
      omega
  have hP : Fintype.card {x // A x 2} ≤ 2 ^ (n-3) := by
    apply pairBound (b := 4) (K := K) (by omega) (fun x => A x.val)
      _ (fun x => hgap x.val)
    intro x y hxy
    obtain ⟨i, hi, h | h⟩ := hsep x.val y.val (fun e => hxy (Subtype.ext e))
    · have := small _ _ i hi y.property h.1 h.2
      exact ⟨i-4, by omega, Or.inl (by simpa only [Nat.sub_add_cancel this.1] using h)⟩
    · have := small _ _ i hi x.property h.1 h.2
      exact ⟨i-4, by omega, Or.inr (by simpa only [Nat.sub_add_cancel this.1] using h)⟩
  have hQ : Fintype.card {x // ¬ A x 2} ≤ 2 ^ (n-2) := by
    apply pairBound (b := 3) (K := K) (by omega) (fun x => A x.val)
      _ (fun x => hgap x.val)
    intro x y hxy
    obtain ⟨i, hi, h | h⟩ := hsep x.val y.val (fun e => hxy (Subtype.ext e))
    · have hne : i ≠ 2 := fun he => x.property (he ▸ h.1)
      have := low _ i hi h.1
      have h3 : 3 ≤ i := by omega
      exact ⟨i-3, by omega, Or.inl (by simpa only [Nat.sub_add_cancel h3] using h)⟩
    · have hne : i ≠ 2 := fun he => y.property (he ▸ h.1)
      have := low _ i hi h.1
      have h3 : 3 ≤ i := by omega
      exact ⟨i-3, by omega, Or.inr (by simpa only [Nat.sub_add_cancel h3] using h)⟩
  rw [Fintype.card_subtype_compl (fun x => A x 2)] at hQ
  omega

end Sendov504
namespace Sendov504

/-- After excluding one class, extend the interval through the seam.
Direction K represents the opposite sign of class 0. -/
lemma windowBound {X : Type} [Fintype X] {n K : ℕ} (hn : 4 ≤ n) (hK : K = 2*n-1)
    (A : X → ℕ → Prop)
    (hsep : ∀ x y, x ≠ y → ∃ i < K, (A x i ∧ A y (i+K)) ∨ (A y i ∧ A x (i+K)))
    (hgap : ∀ x i j, i < K → j < K → A x i → A x (j+K) → i+2 ≤ j ∨ j+2 ≤ i)
    (hwrap : ∀ x, A x K → ¬ A x (K-1+K))
    (hwrap' : ∀ x, A x 0 → ¬ A x (K-1))
    (hnb : ∀ x, A x K ∨ A x (1+K) ∨ A x (2+K)) :
    Fintype.card X ≤ 2 ^ (n-1) := by
  have skip (x : X) : ¬ A x 1 := by
    intro hx
    rcases hnb x with h0 | h1 | h2
    · have := hgap x 1 0 (by omega) (by omega) hx (by simpa using h0)
      omega
    · have := hgap x 1 1 (by omega) (by omega) hx h1
      omega
    · have := hgap x 1 2 (by omega) (by omega) hx h2
      omega
  let B : X → ℕ → Prop := fun x t =>
    if t ≤ K then A x t else if t ≤ 2*K then A x (t-1) else A x 0
  have pos (x : X) (i : ℕ) (hi : i ≤ K) : B x i = A x i := by
    simp only [B, if_pos hi]
  have neg (x : X) (i : ℕ) (hi : i < K) : B x (i+(K+1)) = A x (i+K) := by
    simp only [B, if_neg (show ¬ i+(K+1) ≤ K by omega),
      if_pos (show i+(K+1) ≤ 2*K by omega), show i+(K+1)-1 = i+K by omega]
  have last (x : X) : B x (K+(K+1)) = A x 0 := by
    simp only [B, if_neg (show ¬ K+(K+1) ≤ K by omega),
      if_neg (show ¬ K+(K+1) ≤ 2*K by omega)]
  apply pairBound (b := 2) (K := K+1) (by omega) B
  · intro x y hxy
    obtain ⟨i, hi, h⟩ := hsep x y hxy
    by_cases hz : i = 0
    · subst i
      refine ⟨K-2, by omega, ?_⟩
      rw [Nat.sub_add_cancel (by omega : 2 ≤ K), pos x K le_rfl, pos y K le_rfl, last, last]
      rw [zero_add] at h
      exact h.symm.imp And.symm And.symm
    · have hne : i ≠ 1 := by
        intro he
        subst i
        exact h.elim (fun h' => skip x h'.1) (fun h' => skip y h'.1)
      refine ⟨i-2, by omega, ?_⟩
      rw [Nat.sub_add_cancel (by omega : 2 ≤ i), pos x i hi.le, pos y i hi.le, neg x i hi, neg y i hi]
      exact h
  · intro x i j hi hj hx hy
    rw [pos x i (by omega)] at hx
    by_cases he : j = K
    · subst j
      rw [last] at hy
      have hne : i ≠ K-1 := fun h => hwrap' x hy (h ▸ hx)
      have hne' : i ≠ K := by
        intro h
        subst i
        have := hgap x 0 0 (by omega) (by omega) hy (by simpa using hx)
        omega
      omega
    · rw [neg x j (by omega)] at hy
      by_cases he' : i = K
      · subst i
        have hne : j ≠ K-1 := fun h => hwrap x hx (h ▸ hy)
        omega
      · exact hgap x i j (by omega) (by omega) hx hy

/-- A common negative ray excludes both adjacent classes as separating labels. -/
lemma singleRayBound {X : Type} [Fintype X] {n K : ℕ} (hn : 4 ≤ n) (hK : K = 2*n-1)
    (A : X → ℕ → Prop)
    (hsep : ∀ x y, x ≠ y → ∃ i < K, (A x i ∧ A y (i+K)) ∨ (A y i ∧ A x (i+K)))
    (hgap : ∀ x i j, i < K → j < K → A x i → A x (j+K) → i+2 ≤ j ∨ j+2 ≤ i)
    (hwrap : ∀ x, A x K → ¬ A x (K-1+K))
    (hnb : ∀ x, A x K) :
    Fintype.card X ≤ 2 ^ (n-2) := by
  have range (x y : X) (i : ℕ) (hi : i < K) (hx : A x i) (hy : A y (i+K)) :
      2 ≤ i ∧ i < K-1 := by
    have := hgap x i 0 hi (by omega) hx (by simpa using hnb x)
    have hne : i ≠ K-1 := fun he => hwrap y (hnb y) (he ▸ hy)
    omega
  apply pairBound (b := 2) (K := K) (by omega) A _ hgap
  intro x y hxy
  obtain ⟨i, hi, h | h⟩ := hsep x y hxy
  · have := range x y i hi h.1 h.2
    exact ⟨i-2, by omega, Or.inl (by simpa only [Nat.sub_add_cancel this.1] using h)⟩
  · have := range y x i hi h.1 h.2
    exact ⟨i-2, by omega, Or.inr (by simpa only [Nat.sub_add_cancel this.1] using h)⟩

end Sendov504

namespace Sendov504

lemma indepCard {n K : ℕ} (hn : 4 ≤ n) (hK : K = 2*n-1) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i < K)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K)) :
    S.card ≤ n-1 := by
  let f : ℕ → ℕ := fun i => if i+1 < K then i+1 else 0
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro i hi j hj hij
    have := hs i hi
    have := hs j hj
    dsimp [f] at hij
    split_ifs at hij <;> omega
  have hd : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    intro i hi hit
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hit
    have hjk := hs j hj
    have hne : f j ≠ j := by dsimp [f]; split <;> omega
    have hgap := (le_min_iff.mp (h _ hi _ hj hne)).1
    have heq : (f j + K - j) % K = 1 := by
      dsimp [f]
      split
      · rw [show j+1+K-j = 1+K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [show 0+K-j = 1 by omega, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsub : S ∪ S.image f ⊆ Finset.range K := by
    intro i hi
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hi with h₁ | h₂
    · exact hs i h₁
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h₂
      dsimp [f]
      split <;> omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  omega

lemma insertSpare {K : ℕ} (S : Finset ℕ) (hs : ∀ i ∈ S, i < K)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K))
    {a : ℕ} (ha : a < K) (hsa : ∀ i ∈ S, 2 ≤ min ((i+K-a)%K) ((a+K-i)%K)) :
    (insert a S).card = S.card + 1 ∧
    (∀ i ∈ insert a S, i < K) ∧
    (∀ i ∈ insert a S, ∀ j ∈ insert a S, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K)) := by
  have hna : a ∉ S := by
    intro ht
    have ht' := hsa a ht
    rw [show a+K-a = K by omega, Nat.mod_self, min_self] at ht'
    omega
  refine ⟨Finset.card_insert_of_notMem hna, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ha
    · exact hs i hi
  · intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact False.elim (hij rfl)
      · rw [min_comm]
        exact hsa _ hj
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hsa _ hiS
      · exact h _ hiS _ hj hij

lemma singleSpare {n K : ℕ} (hn : 4 ≤ n) (hK : K = 2*n-1) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i < K)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K))
    {a : ℕ} (ha : a < K) (hsa : ∀ i ∈ S, 2 ≤ min ((i+K-a)%K) ((a+K-i)%K)) :
    S.card ≤ n-2 := by
  obtain ⟨hc, hs', h'⟩ := insertSpare S hs h ha hsa
  have := indepCard hn hK _ hs' h'
  omega

lemma doubleSpare {n K : ℕ} (hn : 4 ≤ n) (hK : K = 2*n-1) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i < K)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K))
    {a : ℕ} (ha : a < K) (hsa : ∀ i ∈ S, 2 ≤ min ((i+K-a)%K) ((a+K-i)%K))
    {b : ℕ} (hb : b < K) (hsb : ∀ i ∈ S, 2 ≤ min ((i+K-b)%K) ((b+K-i)%K))
    (hab : 2 ≤ min ((a+K-b)%K) ((b+K-a)%K)) :
    S.card ≤ n-3 := by
  obtain ⟨hc, hs', h'⟩ := insertSpare S hs h ha hsa
  have hsb' : ∀ i ∈ insert a S, 2 ≤ min ((i+K-b)%K) ((b+K-i)%K) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hab
    · exact hsb _ hi
  have := singleSpare hn hK _ hs' h' hb hsb'
  omega

end Sendov504

namespace Sendov504

lemma circleResidue {k a b : ℕ} (ha : a < k) (hb : b < k) :
    (b + k - a) % k = if a ≤ b then b - a else b + k - a := by
  split
  · rw [show b + k - a = b - a + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

lemma halfResidue {K a : ℕ} (ha : a < 2*K) :
    a % K = if a < K then a else a - K := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · calc
      a % K = (a - K + K) % K := by rw [Nat.sub_add_cancel (by omega)]
      _ = a - K := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma nearRays {K a b : ℕ} (ha : a < 2*K) (hb : b < 2*K)
    (hang : a+K+2 ≤ b ∨ b+K+2 ≤ a ∨ (a+2 ≤ b+K ∧ b+2 ≤ a+K))
    (hnear : ¬ 2 ≤ min ((a%K+K-b%K)%K) ((b%K+K-a%K)%K)) :
    (a ≤ b+1 ∧ b ≤ a+1) ∨ a+2*K ≤ b+1 ∨ b+2*K ≤ a+1 := by
  have h₁ := Nat.mod_lt a (show 0 < K by omega)
  have h₂ := Nat.mod_lt b (show 0 < K by omega)
  rw [circleResidue h₂ h₁, circleResidue h₁ h₂, halfResidue ha, halfResidue hb] at hnear
  split_ifs at hnear <;> omega

lemma largeSpare {n K : ℕ} (hn : 4 ≤ n) (hK : K = 2*n-1) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i < K)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K))
    (R : Finset ℕ) (hr : ∀ a ∈ R, a < 2*K)
    (hang : ∀ a ∈ R, ∀ b ∈ R, a+K+2 ≤ b ∨ b+K+2 ≤ a ∨ (a+2 ≤ b+K ∧ b+2 ≤ a+K))
    (hav : ∀ a ∈ R, ∀ i ∈ S, 2 ≤ min ((i+K-a%K)%K) ((a%K+K-i)%K))
    (hbig : n-3 < S.card) : ∃ c < 2*K, ∀ a ∈ R, (a+2*K-c)%(2*K) ≤ 1 := by
  have hd (a : ℕ) (ha : a ∈ R) (b : ℕ) (hb : b ∈ R) :
      (a ≤ b+1 ∧ b ≤ a+1) ∨ a+2*K ≤ b+1 ∨ b+2*K ≤ a+1 := by
    apply nearRays (hr a ha) (hr b hb) (hang a ha b hb)
    intro hfar
    have hk : 0 < K := by omega
    exact (not_le_of_gt hbig)
      (doubleSpare hn hK S hs h (Nat.mod_lt a hk) (hav a ha) (Nat.mod_lt b hk) (hav b hb) hfar)
  rcases R.eq_empty_or_nonempty with h₀ | ⟨x, hx⟩
  · exact ⟨0, by omega, by simp [h₀]⟩
  have hx' := hr x hx
  by_cases hgood : ∀ a ∈ R, (a+2*K-x)%(2*K) ≤ 1
  · exact ⟨x, hx', hgood⟩
  push Not at hgood
  obtain ⟨y, hy, hyx⟩ := hgood
  have hy' := hr y hy
  have hxy := hd x hx y hy
  rw [circleResidue hx' hy'] at hyx
  refine ⟨y, hy', ?_⟩
  intro z hz
  have hz' := hr z hz
  have hxz := hd x hx z hz
  have hyz := hd y hy z hz
  rw [circleResidue hy' hz']
  split_ifs at hyx ⊢ <;> omega

end Sendov504

namespace Sendov504

/-- The occupied line classes and their successors fit in the five spaces
left by the spare lines and their successors. At least one successor is
new, giving the cardinality part of Hiseman's Lemma 5.5. -/
lemma fewRays {n K : ℕ} (hn : 4 ≤ n) (hK : K = 2*n-1) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i < K)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K))
    (R : Finset ℕ) (hr : ∀ a ∈ R, a < 2*K)
    (hang : ∀ a ∈ R, ∀ b ∈ R, a+K+2 ≤ b ∨ b+K+2 ≤ a ∨ (a+2 ≤ b+K ∧ b+2 ≤ a+K))
    (hav : ∀ a ∈ R, ∀ i ∈ S, 2 ≤ min ((i+K-a%K)%K) ((a%K+K-i)%K))
    (heq : S.card = n-3) : R.card ≤ 4 := by
  let D := R.image (fun a => a%K)
  have hD (a : ℕ) (ha : a ∈ D) : a < K := by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact Nat.mod_lt _ (by omega)
  have hdcard : D.card = R.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    change a%K = b%K at hab
    rw [halfResidue (hr a ha), halfResidue (hr b hb)] at hab
    have := hang a ha b hb
    split_ifs at hab <;> omega
  let f (a : ℕ) := if a+1 < K then a+1 else 0
  have hf (a : ℕ) : f a < K := by dsimp [f]; split <;> omega
  have hgap (a b : ℕ) (ha : a < K) (hb : b < K)
      (hfar : 2 ≤ min ((a+K-b)%K) ((b+K-a)%K)) :
      a ≠ b ∧ f a ≠ b ∧ a ≠ f b ∧ f a ≠ f b := by
    rw [circleResidue hb ha, circleResidue ha hb, le_min_iff] at hfar
    dsimp [f]
    split_ifs at hfar ⊢ <;> (try simp only [not_false_eq_true, and_true]) <;> omega
  have hsep (i : ℕ) (hi : i ∈ S) (a : ℕ) (ha : a ∈ D) :
      i ≠ a ∧ f i ≠ a ∧ i ≠ f a ∧ f i ≠ f a := by
    apply hgap i a (hs _ hi) (hD _ ha)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact hav b hb i hi
  have him : (S.image f).card = S.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    by_contra hne
    exact (hgap i j (hs _ hi) (hs _ hj) (h _ hi _ hj hne)).2.2.2 he
  have hd : Disjoint S (S.image f) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨j, hj, e⟩ := Finset.mem_image.mp hj
    by_cases he : i = j
    · have := hs _ hj
      dsimp [f] at e
      split at e <;> omega
    exact (hgap i j (hs _ hi) (hs _ hj) (h _ hi _ hj he)).2.2.1 e.symm
  have hdisj : Disjoint (S ∪ S.image f) (D ∪ D.image f) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    rcases Finset.mem_union.mp hi with h₁ | h₂
    · rcases Finset.mem_union.mp hi' with h₃ | h₄
      · exact (hsep i h₁ i h₃).1 rfl
      · obtain ⟨a, ha, e⟩ := Finset.mem_image.mp h₄
        exact (hsep i h₁ a ha).2.2.1 e.symm
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h₂
      rcases Finset.mem_union.mp hi' with h₃ | h₄
      · exact (hsep j hj _ h₃).2.1 rfl
      · obtain ⟨a, ha, e⟩ := Finset.mem_image.mp h₄
        exact (hsep j hj a ha).2.2.2 e.symm
  have hsub : (S ∪ S.image f) ∪ (D ∪ D.image f) ⊆ Finset.range K := by
    intro i hi
    rw [Finset.mem_range]
    simp only [Finset.mem_union, Finset.mem_image] at hi
    rcases hi with (h₁ | ⟨a, _, rfl⟩) | (h₂ | ⟨a, _, rfl⟩)
    · exact hs _ h₁
    · exact hf a
    · exact hD _ h₂
    · exact hf a
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hd, him,
    Finset.card_range] at hcard
  by_contra! hlarge
  have hall : D ∪ D.image f ⊆ D := by
    have he : D = D ∪ D.image f := Finset.eq_of_subset_of_card_le
      Finset.subset_union_left (by omega)
    exact le_of_eq he.symm
  have hstep (i : ℕ) (hi : i ∈ D) : f i ∈ D :=
    hall (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
  have hdne : D.Nonempty := Finset.card_pos.mp (by omega)
  have hzero : 0 ∈ D := by
    have hm := hstep _ (D.max'_mem hdne)
    have hb := D.le_max' _ hm
    dsimp [f] at hm hb
    split_ifs at hm hb
    · omega
    · exact hm
  have hfull (i : ℕ) (hi : i < K) : i ∈ D := by
    induction i with
    | zero => exact hzero
    | succ i ih =>
      have := hstep i (ih (by omega))
      simpa only [f, if_pos hi] using this
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  exact (hsep i hi i (hfull _ (hs _ hi))).1 rfl

end Sendov504
namespace Sendov504

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3 (tw_mod)

/-- The unsigned line of a ray. -/
lemma lineCases {K a : ℕ} (ha : a < 2*K) : a = a%K ∨ a = a%K + K := by
  by_cases h : a < K
  · exact Or.inl (Nat.mod_eq_of_lt h).symm
  · have h' : (a-K)%K = a-K := Nat.mod_eq_of_lt (by omega)
    rw [show a = (a-K)+K by omega, Nat.add_mod_right, h']
    exact Or.inr rfl

/-- A spare line can receive either orientation without creating a forbidden angle. -/
lemma spareAngle {K i j a b : ℕ} (hi : i < K) (hj : j < K)
    (ha : a = i ∨ a = i+K) (hb : b = j ∨ b = j+K)
    (h : 2 ≤ min ((i+K-j)%K) ((j+K-i)%K)) :
    a+K+2 ≤ b ∨ b+K+2 ≤ a ∨ (a+2 ≤ b+K ∧ b+2 ≤ a+K) := by
  rw [tw_mod hj hi, tw_mod hi hj, le_min_iff] at h
  split_ifs at h <;> omega

/-- Rotation of any family of signed codes with antipodal separation. -/
lemma rotateCodes {X : Type} {K c : ℕ} (hc : c < 2*K) (B : X → ℕ → Prop)
    (hlim : ∀ x a, B x a → a < 2*K)
    (hsep : ∀ x y, x ≠ y → ∃ a b, B x a ∧ B y b ∧ (a+K=b ∨ b+K=a))
    (hang : ∀ x a b, B x a → B x b →
      a+K+2 ≤ b ∨ b+K+2 ≤ a ∨ (a+2 ≤ b+K ∧ b+2 ≤ a+K)) :
    ∃ A : X → ℕ → Prop,
      (∀ x y, x ≠ y → ∃ i < K, (A x i ∧ A y (i+K)) ∨ (A y i ∧ A x (i+K))) ∧
      (∀ x i j, i < K → j < K → A x i → A x (j+K) → i+2 ≤ j ∨ j+2 ≤ i) ∧
      (∀ x, A x K → ¬ A x (K-1+K)) ∧
      (∀ x, A x 0 → ¬ A x (K-1)) ∧
      (∀ x a, B x a → (a+2*K-c)%(2*K) < K → A x ((a+2*K-c)%(2*K)+K)) := by
  let f (a : ℕ) := (a+2*K-c)%(2*K)
  let g (a : ℕ) := if f a < K then f a + K else f a - K
  have spec (a : ℕ) (ha : a < 2*K) :
      g a < 2*K ∧ (g a + c = a + K ∨ g a + c + K = a ∨ g a + c = a + 3*K) := by
    simp only [g, f, tw_mod hc ha]
    split_ifs <;> omega
  let A : X → ℕ → Prop := fun x t => ∃ a, B x a ∧ g a = t
  have valid (x : X) (i j : ℕ) (hi : A x i) (hj : A x j) :
      i+K+2 ≤ j ∨ j+K+2 ≤ i ∨ (i+2 ≤ j+K ∧ j+2 ≤ i+K) := by
    obtain ⟨a, ha, rfl⟩ := hi
    obtain ⟨b, hb, rfl⟩ := hj
    have la := hlim x a ha
    have lb := hlim x b hb
    have sa := spec a la
    have sb := spec b lb
    have := hang x a b ha hb
    omega
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨a, b, ha, hb, hab⟩ := hsep x y hxy
    have sa := spec a (hlim x a ha)
    have sb := spec b (hlim y b hb)
    have ax : A x (g a) := ⟨a, ha, rfl⟩
    have ay : A y (g b) := ⟨b, hb, rfl⟩
    rcases (show g a + K = g b ∨ g b + K = g a by omega) with e | e
    · exact ⟨g a, by omega, Or.inl ⟨ax, e.symm ▸ ay⟩⟩
    · exact ⟨g b, by omega, Or.inr ⟨ay, e.symm ▸ ax⟩⟩
  · intro x i j hi hj hx hy
    have := valid x _ _ hx hy
    omega
  · intro x hx hy
    have := valid x _ _ hx hy
    omega
  · intro x hx hy
    have := valid x _ _ hx hy
    omega
  · intro x a ha h
    exact ⟨a, ha, if_pos h⟩

/-- Expand each vertex independently. Actual rays are retained, and each spare
line is given a sign by its coordinate in a Boolean cube. -/
lemma expand {N K : ℕ} (hk : 2 ≤ K) (P Q : Finset (Fin N)) (hQ : Q ⊆ P)
    (d : Fin N → Fin N → ℕ) (S : Fin N → Finset ℕ)
    (hd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2*K)
    (hop : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (hang : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, y ≠ x → z ≠ x →
      d x y+K+2 ≤ d x z ∨ d x z+K+2 ≤ d x y ∨ (d x y+2 ≤ d x z+K ∧ d x z+2 ≤ d x y+K))
    (hS : ∀ x ∈ P, ∀ i ∈ S x, i < K ∧
      (∀ y ∈ P, y ≠ x → 2 ≤ min ((i+K-d x y%K)%K) ((d x y%K+K-i)%K)) ∧
      (∀ j ∈ S x, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K))) :
    ∃ B : (Σ x : Q, (↥(S x.val) → Bool)) → ℕ → Prop,
      (∀ x a, B x a → a < 2*K) ∧
      (∀ x y, x ≠ y → ∃ a b, B x a ∧ B y b ∧ (a+K=b ∨ b+K=a)) ∧
      (∀ x a b, B x a → B x b →
        a+K+2 ≤ b ∨ b+K+2 ≤ a ∨ (a+2 ≤ b+K ∧ b+2 ≤ a+K)) ∧
      (∀ x v, v ∈ P → v ≠ x.1.val → B x (d x.1.val v)) := by
  let X := Σ x : Q, (↥(S x.val) → Bool)
  let tag (x : X) (i : ↥(S x.1.val)) := if x.2 i then i.val else i.val + K
  let B (x : X) (a : ℕ) := (∃ y ∈ P, y ≠ x.1.val ∧ a = d x.1.val y) ∨
    ∃ i : ↥(S x.1.val), a = tag x i
  have hx (x : X) : x.1.val ∈ P := hQ x.1.property
  have tagSpec (x : X) (i : ↥(S x.1.val)) : tag x i = i.val ∨ tag x i = i.val + K := by
    dsimp [tag]
    split <;> simp
  have cross (x : X) (i : ↥(S x.1.val)) (y : Fin N) (hy : y ∈ P) (hne : y ≠ x.1.val) :=
    spareAngle (hS _ (hx x) _ i.property).1 (Nat.mod_lt (d x.1.val y) (by
      have := hd _ (hx x) y hy
      omega)) (tagSpec x i) (lineCases (hd _ (hx x) y hy))
      ((hS _ (hx x) _ i.property).2.1 _ hy hne)
  refine ⟨B, ?_, ?_, ?_, fun x v hv hne => Or.inl ⟨v, hv, hne, rfl⟩⟩
  · intro x a ha
    rcases ha with ⟨y, hy, _, rfl⟩ | ⟨i, rfl⟩
    · exact hd _ (hx x) _ hy
    · have := (hS _ (hx x) _ i.property).1
      have := tagSpec x i
      omega
  · intro x y hne
    by_cases h : x.1.val = y.1.val
    · have he : x.1 = y.1 := Subtype.ext h
      obtain ⟨v, f⟩ := x
      obtain ⟨w, g⟩ := y
      change v = w at he
      subst w
      have hfg : f ≠ g := fun h => hne (by rw [h])
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hfg
      refine ⟨_, _, Or.inr ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩, ?_⟩
      have opp (l r : Bool) (hne : l ≠ r) (t : ℕ) :
          (if l then t else t+K) + K = (if r then t else t+K) ∨
          (if r then t else t+K) + K = (if l then t else t+K) := by
        cases l <;> cases r <;> simp at hne ⊢
      exact opp (f i) (g i) hi i.val
    · exact ⟨_, _, Or.inl ⟨_, hx y, Ne.symm h, rfl⟩, Or.inl ⟨_, hx x, h, rfl⟩,
        (hop _ (hx x) _ (hx y) h).symm⟩
  · intro x a b ha hb
    rcases ha with ⟨y, hy, hne, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases hb with ⟨z, hz, hne', rfl⟩ | ⟨j, rfl⟩
    · exact hang _ (hx x) y hy z hz hne hne'
    · have := cross x j y hy hne
      omega
    · exact cross x i z hz hne'
    · by_cases e : i = j
      · subst j
        have := (hS _ (hx x) _ i.property).1
        have := hd _ (hx x) _ (hx x)
        omega
      · exact spareAngle (hS _ (hx x) _ i.property).1 (hS _ (hx x) _ j.property).1
          (tagSpec x i) (tagSpec x j)
          ((hS _ (hx x) _ i.property).2.2 _ j.property (fun h => e (Subtype.ext h)))

end Sendov504
namespace Sendov504

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3 (tw_mod)

/-- Weighted packing in a directed interval of length one, two or three.
The incident ray witnessing membership may have a different endpoint for each
vertex. No common pivot or auxiliary geometric realization is needed. -/
lemma localCaps {n N K : ℕ} (hn : 4 ≤ n) (hK : K = 2*n-1)
    (P : Finset (Fin N)) (d : Fin N → Fin N → ℕ) (S : Fin N → Finset ℕ)
    (hd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2*K)
    (hop : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (hang : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, y ≠ x → z ≠ x →
      d x y+K+2 ≤ d x z ∨ d x z+K+2 ≤ d x y ∨ (d x y+2 ≤ d x z+K ∧ d x z+2 ≤ d x y+K))
    (hS : ∀ x ∈ P, ∀ i ∈ S x, i < K ∧
      (∀ y ∈ P, y ≠ x → 2 ≤ min ((i+K-d x y%K)%K) ((d x y%K+K-i)%K)) ∧
      (∀ j ∈ S x, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K))) :
    ∀ Q ⊆ P, ∀ c < 2*K, ∀ t ≤ 2,
      (∀ x ∈ Q, ∃ y ∈ P, y ≠ x ∧ (d x y+2*K-c)%(2*K) ≤ t) →
      ∑ x ∈ Q, 2 ^ (S x).card ≤ (t+2) * 2 ^ (n-3) := by
  intro Q hQ c hc t ht h
  obtain ⟨B, hlim, hsep, ha, he⟩ := expand (by omega : 2 ≤ K) P Q hQ d S hd hop hang hS
  obtain ⟨A, hs, hg, hw, hw', hr⟩ := rotateCodes hc B hlim hsep ha
  let X := Σ x : Q, (↥(S x.val) → Bool)
  have hits (x : X) : ∃ i ≤ t, A x (i+K) := by
    obtain ⟨y, hy, hne, hi⟩ := h _ x.1.property
    exact ⟨_, hi, hr _ _ (he x y hy hne) (by omega)⟩
  have hcX : Fintype.card X = ∑ x ∈ Q, 2 ^ (S x).card := by
    dsimp [X]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Q.sum_attach (fun x => 2 ^ (S x).card)
  rw [← hcX]
  have hp : 2^(n-2) = 2 * 2^(n-3) := by
    rw [show n-2 = n-3+1 by omega, pow_succ, Nat.mul_comm]
  have hp' : 2^(n-1) = 4 * 2^(n-3) := by
    rw [show n-1 = n-2+1 by omega, pow_succ, hp]
    omega
  interval_cases t
  · have hb : ∀ x, A x K := by
      intro x
      obtain ⟨i, hi, hi'⟩ := hits x
      simpa only [show i = 0 by omega, zero_add] using hi'
    have hu : Fintype.card X ≤ 2^(n-2) := singleRayBound hn hK A hs hg hw hb
    omega
  · have hb : ∀ x, A x K ∨ A x (1+K) := by
      intro x
      obtain ⟨i, hi, hi'⟩ := hits x
      interval_cases i
      · exact Or.inl (by simpa only [zero_add] using hi')
      · exact Or.inr hi'
    have hu : Fintype.card X ≤ 2^(n-2)+2^(n-3) := narrowBound hn hK A hs hg hw hb
    omega
  · have hb : ∀ x, A x K ∨ A x (1+K) ∨ A x (2+K) := by
      intro x
      obtain ⟨i, hi, hi'⟩ := hits x
      interval_cases i
      · exact Or.inl (by simpa only [zero_add] using hi')
      · exact Or.inr (Or.inl hi')
      · exact Or.inr (Or.inr hi')
    have hu : Fintype.card X ≤ 2^(n-1) := windowBound hn hK A hs hg hw hw' hb
    omega

/-- Extract one maximizing set of spare lines per vertex. -/
lemma chooseSpare {K N : ℕ} (P : Finset (Fin N)) (d : Fin N → Fin N → ℕ) :
    ∃ S : Fin N → Finset ℕ, (∀ x ∈ P, ∀ i ∈ S x, i < K ∧
      (∀ y ∈ P, y ≠ x → 2 ≤ min ((i+K-d x y%K)%K) ((d x y%K+K-i)%K)) ∧
      (∀ j ∈ S x, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K))) ∧
    (∀ v, ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
        2 ≤ min ((i+K-d v w%K)%K) ((d v w%K+K-i)%K))).powerset.filter
        (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K))).sup
        Finset.card) = (S v).card) := by
  let F (v : Fin N) := (((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
        2 ≤ min ((i+K-d v w%K)%K) ((d v w%K+K-i)%K))).powerset.filter
        (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K)))
  have h (v : Fin N) := (F v).exists_mem_eq_sup (show (F v).Nonempty from
    ⟨∅, by simp [F]⟩) Finset.card
  choose S hm he using h
  refine ⟨S, ?_, he⟩
  intro x _ i hi
  obtain ⟨hs, hi'⟩ := Finset.mem_filter.mp (hm x)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_powerset.mp hs hi)
  exact ⟨Finset.mem_range.mp h1, h2, hi' _ hi⟩

/-- A triangle turn in the allowed range excludes a pair of almost opposite rays. -/
lemma angleOfTurn {K a b c : ℕ} (hb : b < 2*K) (hc : c < 2*K)
    (hopp : c+K = a ∨ a+K = c)
    (ht : 2 ≤ (b+2*K-c)%(2*K)) (hu : (b+2*K-c)%(2*K)+2 ≤ 2*K) :
    a+K+2 ≤ b ∨ b+K+2 ≤ a ∨ (a+2 ≤ b+K ∧ b+2 ≤ a+K) := by
  rw [tw_mod hc hb] at ht hu
  split_ifs at ht hu <;> omega

end Sendov504

namespace Sendov504

lemma twoLevel {n N : ℕ} (hn : 4 ≤ n) (P : Finset (Fin N)) (S : Fin N → Finset ℕ)
    (h : ∀ x ∈ P, (S x).card ≤ n-3)
    (hh : P.card + (P.filter (fun x => (S x).card = n-3)).card ≤ 10) :
    ∑ x ∈ P, 2 ^ (S x).card ≤ 2 ^ (n-1) + 2 ^ (n-3) := by
  have hb : 2 ^ (n-3) = 2 * (2:ℕ) ^ (n-4) := by
    rw [show n-3 = n-4+1 by omega, pow_succ, mul_comm]
  have hc : 2 ^ (n-1) = 8 * (2:ℕ) ^ (n-4) := by
    rw [show n-1 = n-4+3 by omega, pow_add, mul_comm, show (2:ℕ)^3 = 8 by decide]
  calc
    _ ≤ ∑ x ∈ P, (2 ^ (n-4) + if (S x).card = n-3 then 2 ^ (n-4) else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      have := h x hx
      split
      · next he => rw [he, hb, two_mul]
      · rw [add_zero]
        exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = (P.card + (P.filter (fun x => (S x).card = n-3)).card) * 2 ^ (n-4) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, add_mul]
    _ ≤ 10 * 2 ^ (n-4) := Nat.mul_le_mul_right _ hh
    _ = _ := by rw [hb, hc]; omega

end Sendov504
namespace Sendov504

/-- Necessary inequalities for a violation. Coverage of all but weight U by
two arbitrary directions or by any three successive ones is already enough.
Here U is 2^(n-3). -/
lemma spread {n N K : ℕ} (hn : 4 ≤ n)
    (P : Finset (Fin N)) (d : Fin N → Fin N → ℕ) (S : Fin N → Finset ℕ)
    (hcap : ∀ Q ⊆ P, ∀ c < 2*K, ∀ t ≤ 2,
      (∀ x ∈ Q, ∃ y ∈ P, y ≠ x ∧ (d x y+2*K-c)%(2*K) ≤ t) →
      ∑ x ∈ Q, 2 ^ (S x).card ≤ (t+2) * 2 ^ (n-3))
    (hbad : ¬ ∑ x ∈ P, 2 ^ (S x).card ≤ 2 ^ (n-1) + 2 ^ (n-3)) :
    (∀ c < 2*K, ∀ t ≤ 2, (3-t) * 2^(n-3) <
      ∑ x ∈ P.filter (fun x => ∀ y ∈ P, y ≠ x → t < (d x y+2*K-c)%(2*K)), 2^(S x).card) ∧
    (∀ a < 2*K, ∀ b < 2*K, 2^(n-3) <
      ∑ x ∈ P.filter (fun x => ∀ y ∈ P, y ≠ x → d x y ≠ a ∧ d x y ≠ b), 2^(S x).card) := by
  let w (x : Fin N) := 2 ^ (S x).card
  have hp : 2^(n-1) = 4 * 2^(n-3) := by
    rw [show n-1 = n-3+2 by omega, pow_add, Nat.mul_comm, show (2:ℕ)^2 = 4 by decide]
  change ¬ P.sum w ≤ _ at hbad
  have hfixed (Q : Finset (Fin N)) (hq : Q ⊆ P) (c : ℕ) (hc : c < 2*K)
      (h : ∀ x ∈ Q, ∃ y ∈ P, y ≠ x ∧ d x y = c) : Q.sum w ≤ 2 * 2^(n-3) := by
    apply hcap Q hq c hc 0 (by decide)
    intro x hx
    obtain ⟨y, hy, hne, he⟩ := h _ hx
    exact ⟨y, hy, hne, by rw [he, Nat.add_sub_cancel_left, Nat.mod_self]⟩
  constructor
  · intro c hc t ht
    let f (x : Fin N) := ∀ y ∈ P, y ≠ x → t < (d x y+2*K-c)%(2*K)
    have hsum : (P.filter f).sum w + (P.filter (fun x => ¬ f x)).sum w = P.sum w :=
      P.sum_filter_add_sum_filter_not f w
    have hrest : (P.filter (fun x => ¬ f x)).sum w ≤ (t+2) * 2^(n-3) := by
      apply hcap _ (Finset.filter_subset _ _) c hc t ht
      intro x hx
      have hh := (Finset.mem_filter.mp hx).2
      dsimp only [f] at hh
      push Not at hh
      exact hh
    change (3-t) * 2^(n-3) < (P.filter f).sum w
    have he : (3-t) * 2^(n-3) + (t+2) * 2^(n-3) = 5 * 2^(n-3) := by
      rw [← Nat.add_mul, show 3-t+(t+2) = 5 by omega]
    omega
  · intro a ha b hb
    let f (x : Fin N) := ∀ y ∈ P, y ≠ x → d x y ≠ a ∧ d x y ≠ b
    let g (x : Fin N) := ∃ y ∈ P, y ≠ x ∧ d x y = a
    let Q := P.filter (fun x => ¬ f x)
    have hQ : Q ⊆ P := Finset.filter_subset _ _
    have hA : (Q.filter g).sum w ≤ 2 * 2^(n-3) :=
      hfixed _ ((Finset.filter_subset _ _).trans hQ) a ha (fun _ hx => (Finset.mem_filter.mp hx).2)
    have hB : (Q.filter (fun x => ¬ g x)).sum w ≤ 2 * 2^(n-3) := by
      apply hfixed _ ((Finset.filter_subset _ _).trans hQ) b hb
      intro x hx
      obtain ⟨hx', hg⟩ := Finset.mem_filter.mp hx
      have hf := (Finset.mem_filter.mp hx').2
      by_contra hn'
      apply hf
      intro y hy hne
      exact ⟨fun e => hg ⟨y, hy, hne, e⟩, fun e => hn' ⟨y, hy, hne, e⟩⟩
    have h1 : (P.filter f).sum w + Q.sum w = P.sum w := P.sum_filter_add_sum_filter_not f w
    have h2 : (Q.filter g).sum w + (Q.filter (fun x => ¬ g x)).sum w = Q.sum w :=
      Q.sum_filter_add_sum_filter_not g w
    change 2^(n-3) < (P.filter f).sum w
    omega

/-- Weight strictly above 2^(n-3) forces a narrow star. Its own weight
is at most 2^(n-2), leaving just the sharp two-direction estimate. -/
lemma maxSpare {n N K : ℕ} (hn : 4 ≤ n) (hK : K = 2*n-1)
    (P : Finset (Fin N)) (d : Fin N → Fin N → ℕ) (S : Fin N → Finset ℕ)
    (hP : 2 ≤ P.card)
    (hd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2*K)
    (hop : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (hang : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, y ≠ x → z ≠ x →
      d x y+K+2 ≤ d x z ∨ d x z+K+2 ≤ d x y ∨ (d x y+2 ≤ d x z+K ∧ d x z+2 ≤ d x y+K))
    (hS : ∀ x ∈ P, ∀ i ∈ S x, i < K ∧
      (∀ y ∈ P, y ≠ x → 2 ≤ min ((i+K-d x y%K)%K) ((d x y%K+K-i)%K)) ∧
      (∀ j ∈ S x, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K)))
    (hcap : ∀ Q ⊆ P, ∀ c < 2*K, ∀ t ≤ 2,
      (∀ x ∈ Q, ∃ y ∈ P, y ≠ x ∧ (d x y+2*K-c)%(2*K) ≤ t) →
      ∑ x ∈ Q, 2 ^ (S x).card ≤ (t+2) * 2 ^ (n-3))
    (hbad : ¬ ∑ x ∈ P, 2 ^ (S x).card ≤ 2 ^ (n-1) + 2 ^ (n-3)) :
    ∀ v ∈ P, (S v).card ≤ n-3 ∧
      ((S v).card = n-3 → ((P.erase v).image (d v)).card ≤ 4) := by
  intro v hv
  have hs := fun i hi => (hS v hv i hi).1
  have hi := fun i hi => (hS v hv i hi).2.2
  obtain ⟨u, hu, hne⟩ := Finset.exists_mem_ne hP v
  have hsingle := singleSpare hn hK (S v) hs hi (Nat.mod_lt (d v u) (by omega : 0 < K))
    (fun i h => (hS v hv i h).2.1 u hu hne)
  let R := (P.erase v).image (d v)
  have hr (a : ℕ) (ha : a ∈ R) : a < 2*K := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact hd _ hv _ (Finset.mem_erase.mp hx).2
  have ha (a : ℕ) (h1 : a ∈ R) (b : ℕ) (h2 : b ∈ R) :
      a+K+2 ≤ b ∨ b+K+2 ≤ a ∨ (a+2 ≤ b+K ∧ b+2 ≤ a+K) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨hxv, hxp⟩ := Finset.mem_erase.mp hx
    obtain ⟨hyv, hyp⟩ := Finset.mem_erase.mp hy
    exact hang v hv x hxp y hyp hxv hyv
  have hav (a : ℕ) (ha' : a ∈ R) (i : ℕ) (hit : i ∈ S v) :
      2 ≤ min ((i+K-a%K)%K) ((a%K+K-i)%K) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha'
    exact (hS v hv i hit).2.1 _ (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
  refine ⟨?_, fewRays hn hK (S v) hs hi R hr ha hav⟩
  by_contra! hbig
  obtain ⟨c, hc, hclose⟩ := largeSpare hn hK (S v) hs hi R hr ha hav hbig
  let b := if c < K then c+K else c-K
  have hb : b < 2*K := by dsimp [b]; split <;> omega
  have hrest : ∑ x ∈ P.erase v, 2 ^ (S x).card ≤ 3 * 2^(n-3) := by
    apply hcap _ (Finset.erase_subset _ _) b hb 1 (by decide)
    intro x hx
    obtain ⟨hxv, hxp⟩ := Finset.mem_erase.mp hx
    refine ⟨v, hv, Ne.symm hxv, ?_⟩
    have ht := hclose _ (Finset.mem_image_of_mem (d v) hx)
    have h1 := hd v hv x hxp
    have h2 := hd x hxp v hv
    have hrev := hop v hv x hxp (Ne.symm hxv)
    rw [circleResidue hc h1] at ht
    rw [circleResidue hb h2]
    dsimp [b]
    split_ifs at ht ⊢ <;> omega
  have hadd := P.sum_erase_add (fun x => 2 ^ (S x).card) hv
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) hsingle
  rw [show n-2 = n-3+1 by omega, pow_succ] at hw
  rw [show n-1 = n-3+2 by omega, pow_add, show (2:ℕ)^2 = 4 by decide] at hbad
  omega

end Sendov504

namespace Sendov504

/- The two short arcs below are the grade-one and top-grade templates at K = 7.
See S. Hiseman, ROUND11, § Two grades for arbitrary K,
https://github.com/SeanHiseman/erdos504-sendov-substitution/blob/main/notes/ROUND11.md .
We choose arcs directly using the occurrence of gaps two or three. -/

lemma rayArc (R : ℕ → Prop) (hlim : ∀ a, R a → a < 14)
    (hang : ∀ a b, R a → R b →
      a+7+2 ≤ b ∨ b+7+2 ≤ a ∨ (a+2 ≤ b+7 ∧ b+2 ≤ a+7)) :
    (∃ c < 14, ∀ a, R a → (a+14-c)%14 ≤ 5) ∨
    (∃ c < 14, ∀ a, R a → (3*a+14-c)%14 ≤ 3) := by
  classical
  by_cases hne : ∃ a, R a
  swap
  · exact Or.inl ⟨0, by decide, fun a ha => False.elim (hne ⟨a, ha⟩)⟩
  have arc (F : ℕ → ℕ) (c k : ℕ) (hk : k ≤ 5)
      (hf : ∀ a, R a → F a < 42)
      (hdiam : ∀ a b, R a → R b → (F a+42-F b)%14 ≤ k ∨ (F b+42-F a)%14 ≤ k)
      (hw : ∀ a, R a → (F a+45-c)%14 ≤ 8) (hc : c < 42) :
      ∃ t < 14, ∀ a, R a → (F a+14-t)%14 ≤ k := by
    have hex : ∃ j, ∃ a, R a ∧ (F a+45-c)%14 = j := by
      obtain ⟨a, ha⟩ := hne
      exact ⟨_, a, ha, rfl⟩
    obtain ⟨b, hb, hmin⟩ := Nat.find_spec hex
    refine ⟨F b % 14, Nat.mod_lt _ (by decide), ?_⟩
    intro a ha
    have hm := Nat.find_min' hex (show ∃ u, R u ∧ (F u+45-c)%14 = (F a+45-c)%14 from ⟨a, ha, rfl⟩)
    have ha' := hf a ha
    have hb' := hf b hb
    have hmod := hdiam a b ha hb
    have hsmall := hw a ha
    omega
  by_cases hpair : ∃ a b, R a ∧ R b ∧ ((b+14-a)%14 = 2 ∨ (b+14-a)%14 = 3)
  · obtain ⟨a,b,ha,hb,hab⟩ := hpair
    left
    apply arc (fun u => u) a 5 (by decide) (fun u hu => by have := hlim u hu; omega)
      _ _ (by have := hlim a ha; omega)
    · intro i j hi hj
      have := hlim i hi
      have := hlim j hj
      have := hang i j hi hj
      omega
    · intro i hi
      have := hlim a ha
      have := hlim b hb
      have := hlim i hi
      have := hang i a hi ha
      have := hang i b hi hb
      omega
  · right
    obtain ⟨c, hc⟩ := hne
    have diam (a b : ℕ) (ha : R a) (hb : R b) :
        (3*a+42-3*b)%14 ≤ 3 ∨ (3*b+42-3*a)%14 ≤ 3 := by
      have h₁ : ¬ ((b+14-a)%14 = 2 ∨ (b+14-a)%14 = 3) :=
        fun h => hpair ⟨a, b, ha, hb, h⟩
      have h₂ : ¬ ((a+14-b)%14 = 2 ∨ (a+14-b)%14 = 3) :=
        fun h => hpair ⟨b, a, hb, ha, h⟩
      have := hlim a ha
      have := hlim b hb
      have := hang a b ha hb
      have hsmall : ∀ t : Fin 28, ¬ (t.val%14 = 2 ∨ t.val%14 = 3) →
          ¬ ((28-t.val)%14 = 2 ∨ (28-t.val)%14 = 3) →
          (t.val ≤ 5 ∨ 23 ≤ t.val ∨ (9 ≤ t.val ∧ t.val ≤ 19)) →
          (3*(28-t.val))%14 ≤ 3 ∨ (3*t.val)%14 ≤ 3 := by decide
      have hsub : a+14-b = 28-(b+14-a) := by omega
      rw [hsub] at h₂
      rw [show 3*a+42-3*b = 3*(28-(b+14-a)) by omega,
        show 3*b+42-3*a = 3*(b+14-a) by omega]
      exact hsmall ⟨b+14-a, by omega⟩ h₁ h₂ (by simp only; omega)
    apply arc (fun a => 3*a) (3*c) 3 (by decide) (fun a ha => by have := hlim a ha; omega)
      diam _ (by have := hlim c hc; omega)
    intro a ha
    have := hlim a ha
    have := hlim c hc
    rcases diam a c ha hc with h | h
    · rw [show 3*a+45-3*c = (3*a+42-3*c)+3 by omega, Nat.add_mod]
      omega
    · have hw : ((3*c+42-3*a)+(3*a+45-3*c))%14 = 3 := by
        rw [show (3*c+42-3*a)+(3*a+45-3*c) = 87 by omega]
      rw [Nat.add_mod] at hw
      omega

lemma rayArcPack {X : Type} [Fintype X] (B : X → ℕ → Prop)
    (hsep : ∀ x y, x ≠ y → ∃ a b, B x a ∧ B y b ∧ (a+7=b ∨ b+7=a))
    (F : ℕ → ℕ) (hf : ∀ a b, a+7=b ∨ b+7=a →
      F a + 7 = F b ∨ F b + 7 = F a ∨ F a + 21 = F b ∨ F b + 21 = F a)
    (d k : ℕ) (hd : d+k = 7) (h : ∀ x, ∃ c < 14, ∀ a, B x a → (F a+14-c)%14 ≤ k) :
    Fintype.card X * d ≤ 14 := by
  classical
  choose c hc hA using h
  let f : X × Fin d → Fin 14 := fun p => ⟨(c p.1+p.2.val)%14, Nat.mod_lt _ (by decide)⟩
  have hI : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    have he' : (c x+i.val)%14 = (c y+j.val)%14 := congrArg Fin.val he
    have hx := hc x
    have hy := hc y
    by_cases hxy : x = y
    · subst y
      have : i = j := Fin.ext (by omega)
      rw [this]
    obtain ⟨a,b,ha,hb,hopp⟩ := hsep x y hxy
    have := hf a b hopp
    have := hA x a ha
    have := hA y b hb
    omega
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hI

lemma fourCap {X : Type} [Fintype X] (B : X → ℕ → Prop)
    (hlim : ∀ x a, B x a → a < 2*7)
    (hsep : ∀ x y, x ≠ y → ∃ a b, B x a ∧ B y b ∧ (a+7=b ∨ b+7=a))
    (hang : ∀ x a b, B x a → B x b →
      a+7+2 ≤ b ∨ b+7+2 ≤ a ∨ (a+2 ≤ b+7 ∧ b+2 ≤ a+7)) :
    Fintype.card X ≤ 10 := by
  classical
  let P := fun x => ∃ c < 14, ∀ a, B x a → (a+14-c)%14 ≤ 5
  have h₁ : Fintype.card {x // P x} * 2 ≤ 14 :=
    rayArcPack (fun x => B x.val)
      (fun x y h => hsep _ _ (fun he => h (Subtype.ext he)))
      (fun a => a) (by intros; omega) 2 5 rfl (fun x => x.property)
  have h₂ : Fintype.card {x // ¬ P x} * 4 ≤ 14 :=
    rayArcPack (fun x => B x.val)
      (fun x y h => hsep _ _ (fun he => h (Subtype.ext he)))
      (fun a => 3*a) (by intros; omega) 4 3 rfl
      (fun x => (rayArc _ (hlim x.val) (hang x.val)).resolve_left x.property)
  rw [Fintype.card_subtype_compl P] at h₂
  omega

end Sendov504

namespace Sendov504

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3 (tw_mod)

/-- Pair a consecutive interval of separating lines in [1,K]. At the last
line reverse the two signs on line zero. -/
lemma pairedArc {X : Type} {K : ℕ} (A : X → ℕ → Prop)
    (hs : ∀ x y, x ≠ y → ∃ i < K, (A x i ∧ A y (i+K)) ∨ (A y i ∧ A x (i+K)))
    (hg : ∀ x i j, i < K → j < K → A x i → A x (j+K) → i+2 ≤ j ∨ j+2 ≤ i)
    (hw : ∀ x, A x K → ¬A x (K-1+K))
    (hw' : ∀ x, A x 0 → ¬A x (K-1))
    (S : Finset X) (b m : ℕ) (hk : 1 ≤ K) (hb : b+2*m ≤ K+1)
    (arc : ∀ x ∈ S, ∀ y ∈ S, ∀ i < K, A x i → A y (i+K) →
      (b ≤ i ∧ i < b+2*m) ∨ (i = 0 ∧ b ≤ K ∧ K < b+2*m)) :
    S.card ≤ 2^m := by
  let B (x : S) (t : ℕ) :=
    if t ≤ K then A x.val t else if t ≤ 2*K then A x.val (t-1) else A x.val 0
  have pos (x : S) (i : ℕ) (hi : i ≤ K) : B x i = A x.val i := by
    simp only [B, if_pos hi]
  have neg (x : S) (i : ℕ) (hi : i < K) : B x (i+(K+1)) = A x.val (i+K) := by
    simp only [B, if_neg (show ¬ i+(K+1) ≤ K by omega),
      if_pos (show i+(K+1) ≤ 2*K by omega), show i+(K+1)-1 = i+K by omega]
  have last (x : S) : B x (K+(K+1)) = A x.val 0 := by
    simp only [B, if_neg (show ¬ K+(K+1) ≤ K by omega),
      if_neg (show ¬ K+(K+1) ≤ 2*K by omega)]
  rw [← Fintype.card_coe]
  apply pairBound (K := K+1) (b := b) (by omega) B
  · intro x y hxy
    obtain ⟨i, hi, h⟩ := hs x.val y.val (fun e => hxy (Subtype.ext e))
    have ha := h.elim (fun h' => arc _ x.property _ y.property i hi h'.1 h'.2)
      (fun h' => arc _ y.property _ x.property i hi h'.1 h'.2)
    rcases ha with ⟨lo, up⟩ | ⟨rfl, lo, up⟩
    · refine ⟨i-b, by omega, ?_⟩
      rw [Nat.sub_add_cancel lo, pos x i hi.le, pos y i hi.le, neg x i hi, neg y i hi]
      exact h
    · refine ⟨K-b, by omega, ?_⟩
      rw [Nat.sub_add_cancel lo, pos x K le_rfl, pos y K le_rfl, last, last]
      rw [zero_add] at h
      exact h.symm.imp And.symm And.symm
  · intro x i j hi hj hx hy
    rw [pos x i (by omega)] at hx
    by_cases he : j = K
    · subst j
      rw [last] at hy
      have hne : i ≠ K-1 := fun h => hw' x.val hy (h ▸ hx)
      have hne' : i ≠ K := by
        intro h
        subst i
        have := hg x.val 0 0 (by omega) (by omega) hy (by simpa using hx)
        omega
      omega
    · rw [neg x j (by omega)] at hy
      by_cases he' : i = K
      · subst i
        have hne : j ≠ K-1 := fun h => hw x.val hx (h ▸ hy)
        omega
      · exact hg x.val i j (by omega) (by omega) hx hy

/-- Five possible incoming directions. Each of four groups has a short
interval containing all of its separating lines. -/
lemma fiveSigned {X : Type} [Fintype X] {n K : ℕ} (hn : 5 ≤ n) (hK : K = 2*n-1)
    (A : X → ℕ → Prop)
    (hs : ∀ x y, x ≠ y → ∃ i < K, (A x i ∧ A y (i+K)) ∨ (A y i ∧ A x (i+K)))
    (hg : ∀ x i j, i < K → j < K → A x i → A x (j+K) → i+2 ≤ j ∨ j+2 ≤ i)
    (hw : ∀ x, A x K → ¬A x (K-1+K))
    (hw' : ∀ x, A x 0 → ¬A x (K-1))
    (tags : ∀ x, ∃ t ≤ 4, A x (t+K)) :
    Fintype.card X ≤ 9 * 2^(n-4) := by
  classical
  let Z (x : X) := ∀ i < K, A x i → i = 0 ∨ 4 ≤ i
  let L (x : X) := (∀ i < K, A x i → i ≤ 2 ∨ 5 ≤ i) ∧
    (∀ i < K, A x (i+K) → 3 ≤ i)
  let R (x : X) := (∀ i < K, A x i → 2 ≤ i) ∧
    (∀ i < K, A x (i+K) → i ≤ 1 ∨ 5 ≤ i)
  let D (x : X) := (∀ i < K, A x i → (1 ≤ i ∧ i ≤ 3) ∨ 6 ≤ i) ∧
    (∀ i < K, A x (i+K) → (i = 0 ∨ 4 ≤ i) ∧ i < K-1)
  have cover (x : X) : Z x ∨ L x ∨ R x ∨ D x := by
    obtain ⟨t, ht, h⟩ := tags x
    have far (i : ℕ) (hi : i < K) (p : A x i) := hg x i t hi (by omega) p h
    by_cases p1 : A x 1
    · have := far 1 (by omega) p1
      refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · intro i hi p
        have := far i hi p
        omega
      · intro i hi q
        have := hg x 1 i (by omega) hi p1 q
        omega
    by_cases p3 : A x 3
    · have := far 3 (by omega) p3
      refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
      · intro i hi p
        have := far i hi p
        omega
      · intro i hi q
        have := hg x 3 i (by omega) hi p3 q
        omega
    by_cases p2 : A x 2
    · have := far 2 (by omega) p2
      have avoid (i : ℕ) (hi : i < K) (q : A x (i+K)) := hg x 2 i (by omega) hi p2 q
      rcases (show t = 0 ∨ t = 4 by omega) with rfl | rfl
      · by_cases q4 : A x (4+K)
        · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
          · intro i hi p
            have := far i hi p
            have := hg x i 4 hi (by omega) p q4
            omega
          · intro i hi q
            have := avoid i hi q
            have hne : i ≠ K-1 := fun e => hw x (by simpa using h) (e ▸ q)
            omega
        · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
          · intro i hi p
            have := far i hi p
            omega
          · intro i hi q
            have := avoid i hi q
            have hne : i ≠ 4 := fun e => q4 (e ▸ q)
            omega
      · by_cases q0 : A x K
        · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
          · intro i hi p
            have := far i hi p
            have := hg x i 0 hi (by omega) p (by simpa using q0)
            omega
          · intro i hi q
            have := avoid i hi q
            have hne : i ≠ K-1 := fun e => hw x q0 (e ▸ q)
            omega
        · refine Or.inr (Or.inl ⟨?_, ?_⟩)
          · intro i hi p
            have := far i hi p
            omega
          · intro i hi q
            have := avoid i hi q
            have hne : i ≠ 0 := by
              rintro rfl
              exact q0 (by simpa using q)
            omega
    · left
      intro i _ p
      have h1 : i ≠ 1 := fun e => p1 (e ▸ p)
      have h2 : i ≠ 2 := fun e => p2 (e ▸ p)
      have h3 : i ≠ 3 := fun e => p3 (e ▸ p)
      omega
  let F (g : X → Prop) := Finset.univ.filter g
  have ofF (g : X → Prop) {x : X} (hx : x ∈ F g) : g x := (Finset.mem_filter.mp hx).2
  have hZ : (F Z).card ≤ 2^(n-2) := by
    apply pairedArc A hs hg hw hw' (F Z) 4 _ (by omega) (by omega)
    intro x hx y hy i hi p q
    have := ofF Z hx i hi p
    omega
  have hL : (F L).card ≤ 2^(n-3) := by
    apply pairedArc A hs hg hw hw' (F L) 5 _ (by omega) (by omega)
    intro x hx y hy i hi p q
    have := (ofF L hx).1 i hi p
    have := (ofF L hy).2 i hi q
    omega
  have hR : (F R).card ≤ 2^(n-3) := by
    apply pairedArc A hs hg hw hw' (F R) 5 _ (by omega) (by omega)
    intro x hx y hy i hi p q
    have := (ofF R hx).1 i hi p
    have := (ofF R hy).2 i hi q
    omega
  have hD : (F D).card ≤ 2^(n-4) := by
    apply pairedArc A hs hg hw hw' (F D) 6 _ (by omega) (by omega)
    intro x hx y hy i hi p q
    have := (ofF D hx).1 i hi p
    have := (ofF D hy).2 i hi q
    omega
  have hall : Finset.univ = F Z ∪ (F L ∪ (F R ∪ F D)) := by
    ext x
    simpa only [F, Finset.mem_univ, Finset.mem_filter, true_and, Finset.mem_union, true_iff]
      using cover x
  have hcard := Finset.card_union_le (F Z) (F L ∪ (F R ∪ F D))
  rw [← hall, Finset.card_univ] at hcard
  have := Finset.card_union_le (F L) (F R ∪ F D)
  have := Finset.card_union_le (F R) (F D)
  rw [show n-2 = n-4+2 by omega, pow_add] at hZ
  rw [show n-3 = n-4+1 by omega, pow_succ] at hL hR
  omega

/-- Any collection of centers each sending some ray into a given five-tick
window has total weight at most nine half-units. -/
lemma fiveWindow {n N K : ℕ} (hn : 5 ≤ n) (hK : K = 2*n-1)
    (P : Finset (Fin N)) (d : Fin N → Fin N → ℕ) (S : Fin N → Finset ℕ)
    (hd : ∀ x ∈ P, ∀ y ∈ P, d x y < 2*K)
    (hop : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (hang : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, y ≠ x → z ≠ x →
      d x y+K+2 ≤ d x z ∨ d x z+K+2 ≤ d x y ∨ (d x y+2 ≤ d x z+K ∧ d x z+2 ≤ d x y+K))
    (hS : ∀ x ∈ P, ∀ i ∈ S x, i < K ∧
      (∀ y ∈ P, y ≠ x → 2 ≤ min ((i+K-d x y%K)%K) ((d x y%K+K-i)%K)) ∧
      (∀ j ∈ S x, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K))) :
    ∀ Q ⊆ P, ∀ c < 2*K,
      (∀ x ∈ Q, ∃ y ∈ P, y ≠ x ∧ (d x y+2*K-c)%(2*K) ≤ 4) →
      ∑ x ∈ Q, 2 ^ (S x).card ≤ 9 * 2 ^ (n-4) := by
  intro Q hQ c hc h
  obtain ⟨B, hlim, hsep, ha, he⟩ := expand (by omega : 2 ≤ K) P Q hQ d S hd hop hang hS
  obtain ⟨A, hs, hg, hw, hw', hr⟩ := rotateCodes hc B hlim hsep ha
  let X := Σ x : Q, (↥(S x.val) → Bool)
  have hits (x : X) : ∃ i ≤ 4, A x (i+K) := by
    obtain ⟨y, hy, hne, hi⟩ := h _ x.1.property
    exact ⟨_, hi, hr _ _ (he x y hy hne) (by omega)⟩
  have hcX : Fintype.card X = ∑ x ∈ Q, 2 ^ (S x).card := by
    dsimp [X]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Q.sum_attach (fun x => 2 ^ (S x).card)
  rw [← hcX]
  exact fiveSigned hn hK A hs hg hw hw' hits

lemma lightCount {n N : ℕ} (hn : 5 ≤ n) (P : Finset (Fin N)) (S : Fin N → Finset ℕ)
    (h : ∀ x ∈ P, (S x).card ≤ n-4)
    (hh : P.card + (P.filter (fun x => (S x).card = n-4)).card ≤ 20) :
    ∑ x ∈ P, 2 ^ (S x).card ≤ 2 ^ (n-1) + 2 ^ (n-3) := by
  have hb : 2 ^ (n-4) = 2 * (2:ℕ) ^ (n-5) := by
    rw [show n-4 = n-5+1 by omega, pow_succ, mul_comm]
  have hc : 2 ^ (n-1) = 16 * (2:ℕ) ^ (n-5) := by
    rw [show n-1 = n-5+4 by omega, pow_add, mul_comm, show (2:ℕ)^4 = 16 by decide]
  have hd : 2 ^ (n-3) = 4 * (2:ℕ) ^ (n-5) := by
    rw [show n-3 = n-5+2 by omega, pow_add, mul_comm, show (2:ℕ)^2 = 4 by decide]
  calc
    _ ≤ ∑ x ∈ P, (2 ^ (n-5) + if (S x).card = n-4 then 2 ^ (n-5) else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      have := h x hx
      split
      · next he => rw [he, hb, two_mul]
      · rw [add_zero]
        exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = (P.card + (P.filter (fun x => (S x).card = n-4)).card) * 2 ^ (n-5) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, add_mul]
    _ ≤ 20 * 2 ^ (n-5) := Nat.mul_le_mul_right _ hh
    _ = _ := by rw [hd, hc]; omega

end Sendov504

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R3

open Sendov504

/-- A center of weight U. Bound the rest of the configuration by 4U. -/
def H1 : Prop :=
  ∀ {n K N : ℕ}, 5 ≤ n → K = 2*n-1 →
    ∀ (P : Finset (Fin N)) (d : Fin N → Fin N → ℕ) (S : Fin N → Finset ℕ), 6 ≤ P.card →
    (∀ x ∈ P, ∀ y ∈ P, d x y < 2*K) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      let t (a b : ℕ) := (b+2*K-a)%(2*K)
      let u := t (d x y) (d y z)
      let v := t (d y z) (d z x)
      let w := t (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u+2 ≤ 2*K ∧ K ≤ v ∧ v+2 ≤ 2*K ∧ K ≤ w ∧ w+2 ≤ 2*K)) →
    (∀ T ⊆ P, 2 ≤ T.card → T.card < P.card →
      ∃ z ∈ P, z ∉ T ∧ ∃ x ∈ T, ∃ y ∈ T, d x z ≠ d y z) →
    (∀ x ∈ P, ∀ i ∈ S x, i < K ∧
      (∀ y ∈ P, y ≠ x → 2 ≤ min ((i+K-d x y%K)%K) ((d x y%K+K-i)%K)) ∧
      (∀ j ∈ S x, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K))) →
    (∀ c < 2*K, ∀ t ≤ 2, (3-t) * 2^(n-3) <
      ∑ x ∈ P.filter (fun x => ∀ y ∈ P, y ≠ x → t < (d x y+2*K-c)%(2*K)), 2^(S x).card) →
    (∀ a < 2*K, ∀ b < 2*K, 2^(n-3) <
      ∑ x ∈ P.filter (fun x => ∀ y ∈ P, y ≠ x → d x y ≠ a ∧ d x y ≠ b), 2^(S x).card) →
    (∀ x ∈ P, (S x).card ≤ n-3) →
    11 ≤ P.card + (P.filter (fun x => (S x).card = n-3)).card →
    ∀ v ∈ P, (S v).card = n-3 →
    ((P.erase v).image (d v)).card ≤ 4 →
    ∑ x ∈ P.erase v, 2^(S x).card ≤ 2^(n-1)

/-- Every center has weight at most U/2. -/
def H2 : Prop :=
  ∀ {n K N : ℕ}, 5 ≤ n → K = 2*n-1 →
    ∀ (P : Finset (Fin N)) (d : Fin N → Fin N → ℕ) (S : Fin N → Finset ℕ), 11 ≤ P.card →
    (∀ x ∈ P, ∀ y ∈ P, d x y < 2*K) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      let t (a b : ℕ) := (b+2*K-a)%(2*K)
      let u := t (d x y) (d y z)
      let v := t (d y z) (d z x)
      let w := t (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u+2 ≤ 2*K ∧ K ≤ v ∧ v+2 ≤ 2*K ∧ K ≤ w ∧ w+2 ≤ 2*K)) →
    (∀ T ⊆ P, 2 ≤ T.card → T.card < P.card →
      ∃ z ∈ P, z ∉ T ∧ ∃ x ∈ T, ∃ y ∈ T, d x z ≠ d y z) →
    (∀ x ∈ P, ∀ i ∈ S x, i < K ∧
      (∀ y ∈ P, y ≠ x → 2 ≤ min ((i+K-d x y%K)%K) ((d x y%K+K-i)%K)) ∧
      (∀ j ∈ S x, i ≠ j → 2 ≤ min ((i+K-j)%K) ((j+K-i)%K))) →
    (∀ c < 2*K, ∀ t ≤ 2, (3-t) * 2^(n-3) <
      ∑ x ∈ P.filter (fun x => ∀ y ∈ P, y ≠ x → t < (d x y+2*K-c)%(2*K)), 2^(S x).card) →
    (∀ a < 2*K, ∀ b < 2*K, 2^(n-3) <
      ∑ x ∈ P.filter (fun x => ∀ y ∈ P, y ≠ x → d x y ≠ a ∧ d x y ≠ b), 2^(S x).card) →
    (∀ x ∈ P, (S x).card ≤ n-4) →
    21 ≤ P.card + (P.filter (fun x => (S x).card = n-4)).card →
    (∀ c < 2*K, 2^(n-4) <
      ∑ x ∈ P.filter (fun x => ∀ y ∈ P, y ≠ x → 4 < (d x y+2*K-c)%(2*K)), 2^(S x).card) →
    ∑ x ∈ P, 2^(S x).card ≤ 2^(n-1) + 2^(n-3)

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3.H1 := by
  intro heavy light n N hn d P hP hd hop ht hprime
  let K := 2*n-1
  have hk : 7 ≤ K := by dsimp [K]; omega
  obtain ⟨S, hS, he⟩ := chooseSpare (K := K) P d
  suffices h : ∑ v ∈ P, 2 ^ (S v).card ≤ 2^(n-1) + 2^(n-3) by
    refine le_trans (Finset.sum_le_sum ?_) h
    intro v _
    exact Nat.pow_le_pow_right (by decide) (he v).le
  have hang (x : Fin N) (hx : x ∈ P) (y : Fin N) (hy : y ∈ P) (z : Fin N) (hz : z ∈ P)
      (hyx : y ≠ x) (hzx : z ≠ x) :
      d x y+K+2 ≤ d x z ∨ d x z+K+2 ≤ d x y ∨ (d x y+2 ≤ d x z+K ∧ d x z+2 ≤ d x y+K) := by
    by_cases hyz : y = z
    · subst z
      omega
    have hturn := ht y hy x hx z hz hyx (Ne.symm hzx) hyz
    have hbounds : 2 ≤ (d x z+2*K-d y x)%(2*K) ∧ (d x z+2*K-d y x)%(2*K)+2 ≤ 2*K := by
      rcases hturn with hh | hh
      · exact ⟨hh.1, by have h : (d x z+2*K-d y x)%(2*K) ≤ K := hh.2.1; omega⟩
      · exact ⟨le_trans (by omega : 2 ≤ K) hh.1, hh.2.1⟩
    exact angleOfTurn (hd x hx z hz) (hd y hy x hx) (hop x hx y hy (Ne.symm hyx))
      hbounds.1 hbounds.2
  by_cases h4 : n = 4
  · subst n
    obtain ⟨B, hlim, hsep, ha, _⟩ := expand (by decide : 2 ≤ 7) P P (by exact fun _ h => h)
      d S hd hop hang hS
    have h := fourCap B hlim hsep ha
    rw [Fintype.card_sigma] at h
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h
    rw [← P.sum_attach (fun x => 2 ^ (S x).card)]
    exact h
  have hn5 : 5 ≤ n := by omega
  by_contra hbad
  have hc := localCaps hn (rfl : K = 2*n-1) P d S hd hop hang hS
  have hm := maxSpare hn (rfl : K = 2*n-1) P d S hP hd hop hang hS hc hbad
  have hmax := fun x hx => (hm x hx).1
  obtain ⟨hw, hp⟩ := spread hn P d S hc hbad
  have hcount : 11 ≤ P.card + (P.filter (fun x => (S x).card = n-3)).card := by
    by_contra! h
    exact hbad (twoLevel hn P S hmax (by omega))
  by_cases hs : ∃ v ∈ P, (S v).card = n-3
  · obtain ⟨v, hv, hsat⟩ := hs
    have hsize : 6 ≤ P.card := by
      have := P.card_filter_le (fun x => (S x).card = n-3)
      omega
    have hrest := heavy hn5 (rfl : K = 2*n-1) P d S hsize hd hop ht hprime hS hw hp hmax hcount
      v hv hsat ((hm v hv).2 hsat)
    apply hbad
    rw [← P.sum_erase_add (fun x => 2 ^ (S x).card) hv, hsat]
    exact Nat.add_le_add_right hrest _
  · have hempty : P.filter (fun x => (S x).card = n-3) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v hv
      exact hs ⟨v, Finset.mem_filter.mp hv⟩
    rw [hempty, Finset.card_empty, add_zero] at hcount
    have hl : ∀ v ∈ P, (S v).card ≤ n-4 := by
      intro v hv
      have := hmax v hv
      have hne : (S v).card ≠ n-3 := fun e => hs ⟨v, hv, e⟩
      omega
    have h21 : 21 ≤ P.card + (P.filter (fun x => (S x).card = n-4)).card := by
      by_contra! h
      exact hbad (lightCount hn5 P S hl (by omega))
    apply hbad
    apply light hn5 (rfl : K = 2*n-1) P d S hcount hd hop ht hprime hS hw hp hl h21
    intro c hc
    let f (x : Fin N) := ∀ y ∈ P, y ≠ x → 4 < (d x y+2*K-c)%(2*K)
    let w (x : Fin N) := 2 ^ (S x).card
    have hsum : (P.filter f).sum w + (P.filter (fun x => ¬ f x)).sum w = P.sum w :=
      P.sum_filter_add_sum_filter_not f w
    have hrest : (P.filter (fun x => ¬ f x)).sum w ≤ 9 * 2^(n-4) := by
      apply fiveWindow hn5 (rfl : K = 2*n-1) P d S hd hop hang hS _ (Finset.filter_subset _ _) c hc
      intro x hx
      have hh := (Finset.mem_filter.mp hx).2
      dsimp only [f] at hh
      push Not at hh
      exact hh
    change ¬ P.sum w ≤ _ at hbad
    change 2^(n-4) < (P.filter f).sum w
    rw [show n-1 = n-4+3 by omega, show n-3 = n-4+1 by omega, pow_add, pow_succ] at hbad
    omega

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R3
