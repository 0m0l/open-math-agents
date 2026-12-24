import OMAStatements.S_mo_479618

-- Problem: Randomized Pascal's triangle, mo-479618
-- Credit: @0thomas

/- A sufficient pointwise test on individual nonnegative real sequences.
On a finite interval we can stop at the peak of the current row, or
wait and consider the children in the next, shorter interval.

H1 asks for a strict improvement over stopping immediately, only on
sparse sequences with tails on both sides. H2 is a simultaneous doubling
estimate which gives the product condition. A separate power argument
gives the summability condition. Repeated runs of heads give the condition
on the two tails. The two hypotheses
involve only the finite recursion and its explicit product weights.

Compactness makes the strict improvement uniform. Maximizing over all
intervals and discounting for their length then gives a potential with
positive geometric drift. This gives the limit along all prefix lengths.
No monotonicity of the recurrence in its inputs is needed. -/

namespace OMA.R_mo_479618_R3
open Finset

/-- Can one improve on immediate stopping for a sparse normalized peak?
The product condition is forced if the independent trials in the second
hypothesis do not already pay more than one. The power sum condition
follows separately from the convexity estimate for a grandchild. The last condition rules
out gaps or small neighbors on either side by repeated runs of heads. -/
def H1 : Prop :=
  ∀ (p : ℝ), 0 < p → p ≤ 1 →
    ∀ (x : ℤ → ℝ), x 0 = 1 → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
    (∀ (s : Finset ℤ) (k : ℤ → ℕ),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → a+2 ≤ b ∨ b+2 ≤ a) →
      (∀ a ∈ s, 2 ≤ (2:ℝ)^(k a) * x a) →
      1/2 ≤ ∏ a ∈ s, (1-p^(2*k a))) →
    (∀ (s : Finset ℤ) (k : ℕ),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → a+2 ≤ b ∨ b+2 ≤ a) →
      1 < 2^k * p^2 * (2-p) →
      (2^k * p^2 * (2-p) - 1) * (∑ a ∈ s, x a^k) ≤ 2*8^k) →
    (∀ (a : ℤ) (K m : ℕ) (s : ℝ), 0 ≤ s →
      ((∀ j : ℤ, j < a → a ≤ j+↑(m*K) → x j ≤ s) ∨
       (∀ j : ℤ, a < j → j ≤ a+↑(m*K) → x j ≤ s)) →
      (K:ℝ)*(x a-(2^(m*K)-1)*s)*(1-(1-p^K)^m) ≤ 1) →
    ∀ W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ,
      (∀ z, W 0 z = z 0) →
      (∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
        (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
          W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|))) →
      ∃ n : ℕ, 1 < W (n+n) (fun i => x ((i.val:ℤ)-n))

/-- A finite simultaneous doubling estimate. Each starting site can have a
different target time. Separation by two suffices, even for overlapping cones. -/
def H2 : Prop :=
  ∀ (p : ℝ), 0 < p → p ≤ 1 →
    ∀ W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ,
      (∀ z, W 0 z = z 0) →
      (∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
        (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
          W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|))) →
      ∀ (B : ℝ), 0 ≤ B → ∀ (d : ℕ) (x : Fin (d+1) → ℝ), (∀ j, 0 ≤ x j) →
      ∀ (s : Finset ℤ) (i : ℤ → Fin (d+1)) (k : ℤ → ℕ),
        (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
          (i a).val + 2 ≤ (i b).val ∨ (i b).val + 2 ≤ (i a).val) →
        (∀ a ∈ s, k a ≤ (i a).val ∧ (i a).val + k a ≤ d) →
        (∀ a ∈ s, B ≤ 2^(k a) * x (i a)) →
        B * (1 - ∏ a ∈ s, (1-p^(2*k a))) ≤ W d x

end OMA.R_mo_479618_R3

namespace PascalPeaks
open Finset

theorem prob_total (p : ℝ) (I : Type) [Fintype I] [DecidableEq I] :
    (∑ c : I → Bool, ∏ i, if c i then p else 1-p) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun _ b => if b then p else 1-p)]
  simp

theorem prob_nonneg {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) {I : Type} [Fintype I]
    (c : I → Bool) : 0 ≤ ∏ i, if c i then p else 1-p := by
  apply prod_nonneg
  intro i _
  split
  · exact hp
  · exact sub_nonneg.mpr hq

/-- Marginalization of a Bernoulli product onto an arbitrary injection. -/
theorem marginal (p : ℝ) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (u : I → J) (hu : Function.Injective u) (f : (I → Bool) → ℝ) :
    (∑ c : J → Bool, (∏ i, if c i then p else 1-p) * f (c ∘ u)) =
    ∑ a : I → Bool, (∏ i, if a i then p else 1-p) * f a := by
  classical
  let w : Bool → ℝ := fun b => if b then p else 1-p
  have cell (a : I → Bool) :
      (∑ c : J → Bool, if c ∘ u = a then (∏ j, w (c j)) else 0) = ∏ i, w (a i) := by
    let F (j : J) (b : Bool) := if ∀ i, u i = j → b = a i then w b else 0
    have point (c : J → Bool) :
        (if c ∘ u = a then (∏ j, w (c j)) else 0) = ∏ j, F j (c j) := by
      by_cases h : c ∘ u = a
      · rw [if_pos h]
        apply prod_congr rfl
        intro j _
        exact (if_pos (show ∀ i, u i = j → c j = a i from
          fun i e => by rw [← e]; exact congrFun h i) : F j (c j) = w (c j)).symm
      rw [if_neg h]
      obtain ⟨i,hi⟩ : ∃ i, c (u i) ≠ a i := by
        by_contra hn
        exact h (funext fun i => by by_contra hne; exact hn ⟨i,hne⟩)
      exact (prod_eq_zero (mem_univ (u i)) (show F (u i) (c (u i)) = 0 from
        if_neg fun H => hi (H i rfl))).symm
    simp_rw [point]
    rw [← Fintype.prod_sum (κ := fun _ : J => Bool) F]
    have present (i : I) : (∑ b, F (u i) b) = w (a i) := by
      have e (b : Bool) : F (u i) b = if b = a i then w b else 0 := by
        simp only [F, hu.eq_iff, forall_eq]
      simp_rw [e]
      simp
    have absent (j : J) (hj : j ∉ univ.image u) : (∑ b, F j b) = 1 := by
      have hn (i : I) : u i ≠ j := fun e => hj (mem_image.mpr ⟨i,mem_univ _,e⟩)
      simp [F,hn,w]
    rw [← prod_subset (subset_univ (univ.image u)) (fun j _ hj => absent j hj),
        prod_image hu.injOn]
    exact prod_congr rfl (fun i _ => present i)
  change (∑ c : J → Bool, (∏ j, w (c j)) * f (c ∘ u)) =
    ∑ a : I → Bool, (∏ i, w (a i)) * f a
  simp_rw [← cell, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  simp [ite_mul]

end PascalPeaks

namespace PascalPeaks
open Finset

/-- The finite optimal stopping value exists by backwards recursion.
A parent interval with d+1 entries loses one entry each time we wait. -/
theorem window_exists (p : ℝ) :
    ∃ W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ,
    (∀ x, W 0 x = x 0) ∧
    ∀ d x, W (d+1) x = max (univ.sup' univ_nonempty x)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
        W d (fun i => if e i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ|)) := by
  let W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ := Nat.rec
    (motive := fun d => (Fin (d+1) → ℝ) → ℝ) (fun x => x 0)
    (fun d prev x => max (univ.sup' univ_nonempty x)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
        prev (fun i => if e i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ|)))
  exact ⟨W,fun _ => rfl,fun _ _ => rfl⟩

section
variable {p : ℝ} {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ}
    (h0 : ∀ x, W 0 x = x 0)
    (he : ∀ d x, W (d+1) x = max (univ.sup' univ_nonempty x)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
        W d (fun i => if e i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ|)))
include h0 he

theorem window_cont (d : ℕ) : Continuous (W d) := by
  induction d with
  | zero =>
    rw [show W 0 = (fun x => x 0) from funext h0]
    exact continuous_apply _
  | succ d ih =>
    change Continuous (fun x => W (d+1) x)
    simp_rw [he d]
    refine Continuous.max ?_ (continuous_finsetSum _ ?_)
    · exact Continuous.finset_sup'_apply (f := fun (i : Fin (d+2)) (x : Fin (d+2) → ℝ) => x i)
        univ_nonempty (fun i _ => continuous_apply i)
    · intro e _
      apply continuous_const.mul
      apply ih.comp
      apply continuous_pi
      intro i
      have h1 : Continuous (fun x : Fin (d+2) → ℝ => x i.castSucc) := continuous_apply _
      have h2 : Continuous (fun x : Fin (d+2) → ℝ => x i.succ) := continuous_apply _
      by_cases hi : e i = true
      · simp only [if_pos hi]
        exact h1.add h2
      · simp only [if_neg hi]
        exact (h1.sub h2).abs

theorem window_scale (d : ℕ) (a : ℝ) (ha : 0 ≤ a) (x : Fin (d+1) → ℝ) :
    W d (fun i => a * x i) = a * W d x := by
  induction d with
  | zero => rw [h0, h0]
  | succ d ih =>
    have scale : univ.sup' univ_nonempty (fun i => a * x i) = a * univ.sup' univ_nonempty x := by
      apply le_antisymm
      · exact sup'_le _ _ (fun i hi => mul_le_mul_of_nonneg_left (le_sup' x hi) ha)
      · obtain ⟨i,hi,hxi⟩ := exists_mem_eq_sup' univ_nonempty x
        rw [hxi]
        exact le_sup' (fun j => a * x j) hi
    rw [he, he, scale, mul_max_of_nonneg _ _ ha, mul_sum]
    congr 1
    apply sum_congr rfl
    intro e _
    rw [mul_left_comm, ← ih]
    congr 2
    funext i
    split
    · rw [mul_add]
    · rw [← mul_sub, abs_mul, abs_of_nonneg ha]

theorem window_upper (hp : 0 ≤ p) (hq : p ≤ 1) (d : ℕ)
    (x : Fin (d+1) → ℝ) (B : ℝ) (hB : 0 ≤ B) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ B) :
    W d x ≤ 2^d * B := by
  induction d generalizing B with
  | zero => simpa only [h0, pow_zero, one_mul] using (hx 0).2
  | succ d ih =>
    rw [he]
    apply max_le
    · apply sup'_le
      intro i _
      exact (hx i).2.trans (le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num)))
    calc
      _ ≤ ∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) * (2^d * (2*B)) := by
        apply sum_le_sum
        intro e _
        apply mul_le_mul_of_nonneg_left _ (prob_nonneg hp hq e)
        apply ih _ _ (by linarith)
        intro i
        have h1 := hx i.castSucc
        have h2 := hx i.succ
        split
        · constructor <;> linarith
        · exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith, by linarith⟩⟩
      _ = _ := by rw [← sum_mul, prob_total, one_mul, pow_succ, mul_assoc]

end
end PascalPeaks

namespace PascalPeaks
open Finset Filter
open scoped Topology

/-- The profitable interval and the strict margin may initially depend on
the entire normalized row. Compactness makes the margin uniform. -/
theorem finite_cover {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ}
    (hc : ∀ d, Continuous (W d))
    (win : ∀ x : ℤ → ℝ, x 0 = 1 → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      ∃ n : ℕ, 1 < W (n+n) (fun i => x ((i.val:ℤ)-n))) :
    ∃ (T : ℕ) (c : ℝ), 1 < c ∧
      ∀ x : ℤ → ℝ, x 0 = 1 → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
        ∃ n : ℕ, n+n ≤ T ∧ c^(n+n) < W (n+n) (fun i => x ((i.val:ℤ)-n)) := by
  classical
  let K : Set (ℤ → ℝ) := (Set.univ.pi (fun _ => Set.Icc (0:ℝ) 1)) ∩ {x | x 0 = 1}
  have hK : IsCompact K := (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
    (isClosed_eq (continuous_apply 0) continuous_const)
  let J := ℕ × Set.Ioi (1:ℝ)
  let U (j : J) := {x : ℤ → ℝ | j.2.val ^ (j.1+j.1) <
    W (j.1+j.1) (fun i => x ((i.val:ℤ)-j.1))}
  have ho (j : J) : IsOpen (U j) := by
    apply isOpen_lt continuous_const
    exact (hc _).comp (continuous_pi fun _ => continuous_apply _)
  have hall : K ⊆ ⋃ j : J, U j := by
    intro x hx
    obtain ⟨n, hn⟩ := win x hx.2 (fun i => hx.1 i (Set.mem_univ _))
    have hpow : Tendsto (fun a : ℝ => a^(n+n)) (𝓝[>] 1) (𝓝 (1:ℝ)) := by
      have ht : Continuous (fun a : ℝ => a^(n+n)) := continuous_id.pow _
      simpa only [one_pow] using (ht.continuousWithinAt
        (x := (1:ℝ)) (s := Set.Ioi 1)).tendsto
    obtain ⟨c,hw,hc1⟩ := ((hpow.eventually_lt_const hn).and self_mem_nhdsWithin).exists
    exact Set.mem_iUnion.mpr ⟨(n,⟨c,hc1⟩),hw⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U ho hall
  have cover (x : ℤ → ℝ) (hx : x 0 = 1) (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
      ∃ j ∈ s, x ∈ U j := by
    have hk : x ∈ K := ⟨fun i _ => hb i,hx⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hk)
    obtain ⟨him,hxU⟩ := Set.mem_iUnion.mp hi
    exact ⟨i,him,hxU⟩
  obtain ⟨j,hj,_⟩ := cover (fun _ => 1) rfl (fun _ => ⟨zero_le_one,le_rfl⟩)
  have hne : s.Nonempty := ⟨j,hj⟩
  let c := s.inf' hne (fun i => i.2.val)
  have h1 : 1 < c := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' hne (fun i => i.2.val)
    unfold c
    rw [hi]
    exact i.2.property
  refine ⟨s.sup (fun i => i.1+i.1), c, h1, ?_⟩
  intro x hx hb
  obtain ⟨i,hi,hxi⟩ := cover x hx hb
  have hle : c ≤ i.2.val := inf'_le (fun i : J => i.2.val) hi
  refine ⟨i.1,le_sup (f := fun i : J => i.1+i.1) hi,?_⟩
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by linarith : 0 ≤ c) hle (i.1+i.1)) hxi

end PascalPeaks

namespace PascalPeaks
open Finset OMA.S_mo_479618

theorem real_combine (e : Bool) (a b : ℕ) :
    (combine e a b : ℝ) = if e then (a:ℝ)+b else |(a:ℝ)-b| := by
  cases e
  · simp only [combine, Bool.false_eq_true, if_false, Nat.dist]
    rcases le_total a b with h|h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)), neg_sub]
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · simp [combine]

theorem get_le_total (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ l.sum := by
  induction l generalizing i with
  | nil => simp [List.getD_eq_getElem?_getD]
  | cons a l ih =>
    cases i with
    | zero => simp [List.getD_eq_getElem?_getD]
    | succ i =>
      have h := ih i
      simpa [List.getD_eq_getElem?_getD] using h.trans (Nat.le_add_left l.sum a)

section
variable {T : ℕ} {X : List ℕ → ℕ → ℝ}
    (hX : ∀ l j, X l j = if T ≤ j then (l.getD (j-T) 0:ℝ) else 0)
    {A : (n : ℕ) → List ℕ → (Fin (n+2) → Bool) → List ℕ}
    (hA : ∀ n l s, A n l s = List.ofFn (fun j : Fin (n+2) =>
      if j.val=0 ∨ j.val=n+1 then 1 else
      combine (s j) (l.getD (j.val-1) 0) (l.getD j.val 0)))

include hX in
theorem pad_bounds (l : List ℕ) (i : ℕ) : 0 ≤ X l i ∧ X l i ≤ (l.sum:ℝ) := by
  rw [hX]
  split
  · exact ⟨Nat.cast_nonneg _,by exact_mod_cast get_le_total l (i-T)⟩
  · exact ⟨le_rfl,Nat.cast_nonneg _⟩

include hA in
theorem advance_get (n : ℕ) (l : List ℕ) (s : Fin (n+2) → Bool) (j : ℕ) (hj : j < n+2) :
    (A n l s).getD j 0 =
      if j=0 ∨ j=n+1 then 1 else combine (s ⟨j,hj⟩) (l.getD (j-1) 0) (l.getD j 0) := by
  rw [hA, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hj), List.getElem_ofFn]

/- Padding the updated row is exactly the same as updating on the padded
line. The coins outside the interior can be assigned arbitrarily. -/
include hX hA in
theorem pad_step (n : ℕ) (l : List ℕ) (s : Fin (n+2) → Bool)
    (hl : l.length=n+1) (hL : l.getD 0 0=1) (hR : l.getD n 0=1)
    (t : ℕ) (e : Bool) (agree : ∀ i : Fin (n+2), T+i.val=t+1 → s i=e) :
    X (A n l s) (t+1) =
      if e then X l t + X l (t+1) else |X l t - X l (t+1)| := by
  simp only [hX]
  by_cases low : t+1 < T
  · simp [show ¬T ≤ t+1 by omega, show ¬T ≤ t by omega]
  by_cases eq : t+1 = T
  · simp [-List.getD_eq_getElem?_getD, show T ≤ t+1 by omega, show ¬T ≤ t by omega, show t+1-T=0 by omega,
      advance_get hA n l s 0 (by omega),hL]
  have ht : T ≤ t := by omega
  simp only [if_pos ht, if_pos (show T ≤ t+1 by omega)]
  by_cases hi : t+1-T < n+2
  · rw [advance_get hA n l s _ hi]
    by_cases ed : t+1-T=n+1
    · simp [-List.getD_eq_getElem?_getD, ed, show t-T=n by omega, hR, List.getD_eq_default l 0 (show l.length ≤ n+1 by omega)]
    · rw [if_neg (by omega), agree _ (by simp; omega), show t+1-T-1=t-T by omega,
        real_combine]
  · have he : (A n l s).length=n+2 := by simp [hA]
    simp [-List.getD_eq_getElem?_getD, List.getD_eq_default (A n l s) 0 (show (A n l s).length ≤ t+1-T by omega),
      List.getD_eq_default l 0 (show l.length ≤ t-T by omega),
      List.getD_eq_default l 0 (show l.length ≤ t+1-T by omega)]

end
end PascalPeaks

namespace PascalPeaks
open Finset OMA.S_mo_479618

/-- Maximize over the starting position and the time available. -/
theorem envelope_exists (W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ)
    (X : List ℕ → ℕ → ℝ) (T : ℕ) {c : ℝ} (hc : 1 < c) :
    ∃ G : ℕ → List ℕ → ℝ, ∀ n l,
      (∀ j, j ≤ n+T → ∀ d, d ≤ T →
        W d (fun i => X l (j+i.val)) ≤ c^d * G n l) ∧
      ∃ j ≤ n+T, ∃ d ≤ T, W d (fun i => X l (j+i.val)) = c^d * G n l := by
  let v (n : ℕ) (l : List ℕ) (a : Fin (n+T+1) × Fin (T+1)) :=
    W a.2.val (fun i => X l (a.1.val+i.val)) / c^a.2.val
  let G (n : ℕ) (l : List ℕ) := univ.sup' univ_nonempty (v n l)
  have hc' : 0 < c := by linarith
  refine ⟨G,fun n l => ⟨?_,?_⟩⟩
  · intro j hj d hd
    rw [mul_comm]
    apply (div_le_iff₀ (pow_pos hc' d)).mp
    exact le_sup' (v n l) (mem_univ (⟨j,by omega⟩,⟨d,by omega⟩))
  · obtain ⟨⟨j,d⟩,_,hv⟩ := exists_mem_eq_sup' univ_nonempty (v n l)
    refine ⟨j.val,by omega,d.val,by omega,?_⟩
    rw [mul_comm]
    exact (div_eq_iff (pow_ne_zero d.val hc'.ne')).mp hv.symm

end PascalPeaks

namespace PascalPeaks
open Finset OMA.S_mo_479618

theorem pad_peak {T : ℕ} {X : List ℕ → ℕ → ℝ}
    (hX : ∀ l j, X l j = if T ≤ j then (l.getD (j-T) 0:ℝ) else 0)
    (n : ℕ) (l : List ℕ) (hl : l.length=n+1) (hL : l.getD 0 0=1) :
    ∃ u : ℕ, T ≤ u ∧ u ≤ n+T ∧ 1 ≤ X l u ∧ ∀ i, X l i ≤ X l u := by
  let f (i : Fin (n+T+1)) := X l i.val
  obtain ⟨u,_,hu⟩ := exists_mem_eq_sup' univ_nonempty f
  have hb (i : ℕ) (hi : i ≤ n+T) : X l i ≤ X l u.val :=
    (le_sup' f (mem_univ (⟨i,by omega⟩ : Fin (n+T+1)))).trans_eq hu
  have ht : X l T = 1 := by rw [hX, if_pos le_rfl, Nat.sub_self, hL, Nat.cast_one]
  have hu1 : 1 ≤ X l u.val := ht.symm.trans_le (hb T (by omega))
  have htu : T ≤ u.val := by
    by_contra h
    rw [hX, if_neg h] at hu1
    norm_num at hu1
  refine ⟨u.val,htu,by omega,hu1,?_⟩
  intro i
  by_cases hi : i ≤ n+T
  · exact hb i hi
  · rw [hX l i, if_pos (show T ≤ i by omega),
      List.getD_eq_default l 0 (show l.length ≤ i-T by omega), Nat.cast_zero]
    exact zero_le_one.trans hu1

section
variable {T : ℕ} {X : List ℕ → ℕ → ℝ}
    (hX : ∀ l j, X l j = if T ≤ j then (l.getD (j-T) 0:ℝ) else 0)
    {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ} {c : ℝ} (hc : 1 < c)
    {G : ℕ → List ℕ → ℝ}
    (hG : ∀ n l,
      (∀ j, j ≤ n+T → ∀ d, d ≤ T →
        W d (fun i => X l (j+i.val)) ≤ c^d * G n l) ∧
      ∃ j ≤ n+T, ∃ d ≤ T, W d (fun i => X l (j+i.val)) = c^d * G n l)

include hX hc hG

/-- The window paying more than the peak can be found by centering at any
highest point, then scaling the entire profile by its height. -/
theorem above_peak
    (scale : ∀ d (a : ℝ), 0 ≤ a → ∀ x : Fin (d+1) → ℝ,
      W d (fun i => a * x i) = a * W d x)
    (win : ∀ x : ℤ → ℝ, x 0 = 1 → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
        ∃ r : ℕ, r+r ≤ T ∧ c^(r+r) < W (r+r) (fun i => x ((i.val:ℤ)-r)))
    (n : ℕ) (l : List ℕ) (hl : l.length=n+1) (hL : l.getD 0 0=1) :
    1 < G n l ∧ ∀ i, X l i < G n l := by
  obtain ⟨u,htu,hun,hu,hb⟩ := pad_peak hX n l hl hL
  let M := X l u
  have hM : 0 < M := zero_lt_one.trans_le hu
  let x (z : ℤ) := X l ((u:ℤ)+z).toNat / M
  have hx : x 0 = 1 := by
    unfold x
    rw [add_zero, Int.toNat_natCast]
    exact div_self hM.ne'
  have hxx (z : ℤ) : 0 ≤ x z ∧ x z ≤ 1 :=
    ⟨div_nonneg (pad_bounds hX l _).1 hM.le, (div_le_one hM).mpr (hb _)⟩
  obtain ⟨r,hr,hwin⟩ := win x hx hxx
  let j := u-r
  have eq : (fun i : Fin (r+r+1) => M * x ((i.val:ℤ)-r)) =
      (fun i => X l (j+i.val)) := by
    funext i
    unfold x
    rw [show ((u:ℤ) + ((i.val:ℤ) - r)).toNat = j+i.val by dsimp [j]; omega,
      mul_div_cancel₀ _ hM.ne']
  have hh : c^(r+r) * M < c^(r+r) * G n l := by
    rw [mul_comm _ M]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hwin hM)
    rw [← scale _ M hM.le, eq]
    exact (hG n l).1 j (by dsimp [j]; omega) _ hr
  have hgt : X l u < G n l := lt_of_mul_lt_mul_left hh (by positivity)
  exact ⟨hu.trans_lt hgt,fun i => (hb i).trans_lt hgt⟩

theorem envelope_bound (ub : ∀ d (x : Fin (d+1) → ℝ) (B : ℝ), 0 ≤ B →
    (∀ i, 0 ≤ x i ∧ x i ≤ B) → W d x ≤ 2^d * B)
    (n : ℕ) (l : List ℕ) : G n l ≤ 2^T * (l.sum:ℝ) := by
  obtain ⟨j,_,d,hd,eq⟩ := (hG n l).2
  have H : c^d * G n l ≤ 2^T * (l.sum:ℝ) := by
    rw [← eq]
    apply (ub d _ (l.sum:ℝ) (Nat.cast_nonneg _) (fun i => pad_bounds hX l _)).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) (Nat.cast_nonneg _)
  by_cases h : 0 ≤ G n l
  · exact (le_mul_of_one_le_left h (one_le_pow₀ hc.le)).trans H
  · exact (le_of_not_ge h).trans (by positivity)

end
end PascalPeaks

namespace PascalPeaks
open Finset OMA.S_mo_479618

section
variable {T : ℕ} {X : List ℕ → ℕ → ℝ}
    (hX : ∀ l j, X l j = if T ≤ j then (l.getD (j-T) 0:ℝ) else 0)
    {A : (n : ℕ) → List ℕ → (Fin (n+2) → Bool) → List ℕ}
    (hA : ∀ n l s, A n l s = List.ofFn (fun j : Fin (n+2) =>
      if j.val=0 ∨ j.val=n+1 then 1 else
      combine (s j) (l.getD (j.val-1) 0) (l.getD j.val 0)))
    {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ} {c : ℝ}
    {G : ℕ → List ℕ → ℝ}
    (hG : ∀ n l,
      (∀ j, j ≤ n+T → ∀ d, d ≤ T →
        W d (fun i => X l (j+i.val)) ≤ c^d * G n l) ∧
      ∃ j ≤ n+T, ∃ d ≤ T, W d (fun i => X l (j+i.val)) = c^d * G n l)
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)

include hX hA hG hp hq

/-- Both a local window and the next full row are marginals of the same
padded coin row. Their intersection requires no independence assumption. -/
theorem continuation (n : ℕ) (l : List ℕ) (hl : l.length=n+1)
    (hL : l.getD 0 0=1) (hR : l.getD n 0=1)
    (j : ℕ) (hj : j ≤ n+T) (d : ℕ) (hd : d ≤ T) :
    let x (i : Fin (d+2)) := X l (j+i.val)
    (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
        W d (fun i => if e i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ|)) ≤
      c^d * ∑ s : Fin (n+2) → Bool, (∏ i, if s i then p else 1-p) * G (n+1) (A n l s) := by
  intro x
  let N := n+T+T+3
  let u (i : Fin (n+2)) : Fin N := ⟨T+i.val,by unfold N; omega⟩
  let v (i : Fin (d+1)) : Fin N := ⟨j+i.val+1,by unfold N; omega⟩
  have hu : Function.Injective u := by
    intro i a h
    have hi : T+i.val = T+a.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  have hv : Function.Injective v := by
    intro i a h
    have hi : j+i.val+1 = j+a.val+1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  let F (e : Fin (d+1) → Bool) := W d (fun i =>
    if e i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ|)
  rw [← marginal p v hv F, ← marginal p u hu (fun s => G (n+1) (A n l s)), mul_sum]
  apply sum_le_sum
  intro e _
  rw [mul_left_comm (c^d)]
  apply mul_le_mul_of_nonneg_left _ (prob_nonneg hp hq e)
  have eq (i : Fin (d+1)) :
      (if (e ∘ v) i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ|) =
        X (A n l (e ∘ u)) (j+1+i.val) := by
    have hag (a : Fin (n+2)) (h : T+a.val=j+i.val+1) : (e ∘ u) a = (e ∘ v) i :=
      congrArg e (Fin.ext h)
    rw [show j+1+i.val=j+i.val+1 by omega, pad_step hX hA n l (e ∘ u) hl hL hR _ _ hag]
    simp only [x, Fin.val_castSucc, Fin.val_succ, Nat.add_assoc]
  unfold F
  simp_rw [eq]
  exact (hG (n+1) _).1 (j+1) (by omega) d hd

/-- At the maximizing window, stopping would pay strictly too little.
Waiting one row therefore increases the potential in expectation. -/
theorem peak_step (hc : 1 < c)
    (h0 : ∀ x, W 0 x = x 0)
    (he : ∀ d x, W (d+1) x = max (univ.sup' univ_nonempty x)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
        W d (fun i => if e i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ|)))
    (n : ℕ) (l : List ℕ) (hl : l.length=n+1)
    (hL : l.getD 0 0=1) (hR : l.getD n 0=1)
    (hstrict : ∀ i, X l i < G n l) (hpos : 1 < G n l) :
    c * G n l ≤ ∑ s : Fin (n+2) → Bool,
      (∏ i, if s i then p else 1-p) * G (n+1) (A n l s) := by
  obtain ⟨j,hj,d,hd,hw⟩ := (hG n l).2
  have gap (i : ℕ) : X l i < c^d * G n l :=
    (hstrict i).trans_le (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hc.le))
  cases d with
  | zero =>
    rw [h0] at hw
    exact False.elim ((gap _).ne hw)
  | succ d =>
    let x (i : Fin (d+2)) := X l (j+i.val)
    have above : univ.sup' univ_nonempty x < c^(d+1) * G n l := by
      obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty x
      rw [hi]
      exact gap _
    rw [he] at hw
    have hs := continuation hX hA hG hp hq n l hl hL hR j hj d (Nat.le_of_succ_le hd)
    have wait := (le_max_iff.mp hw.symm.le).resolve_left (not_le_of_gt above)
    apply le_of_mul_le_mul_left _ (pow_pos (by linarith : 0 < c) d)
    rw [← mul_assoc, ← pow_succ]
    exact wait.trans hs

end
end PascalPeaks

namespace PascalPeaks
open Finset OMA.S_mo_479618

/-- Build a single one-row growth inequality from the pointwise stopping tests.
All the estimates are uniform in the width and the location of the row. -/
theorem drift_of_windows {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (win : ∀ W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ,
      (∀ x, W 0 x = x 0) →
      (∀ d x, W (d+1) x = max (univ.sup' univ_nonempty x)
        (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
          W d (fun i => if e i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ|))) →
      ∀ x : ℤ → ℝ, x 0 = 1 → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
        ∃ n : ℕ, 1 < W (n+n) (fun i => x ((i.val:ℤ)-n))) :
    let A (n : ℕ) (l : List ℕ) (s : Fin (n+2) → Bool) :=
      List.ofFn (fun j : Fin (n+2) => if j.val=0 ∨ j.val=n+1 then 1 else
        combine (s j) (l.getD (j.val-1) 0) (l.getD j.val 0))
    ∃ (c B : ℝ) (G : ℕ → List ℕ → ℝ), 1 < c ∧ 0 < B ∧ 1 ≤ G 0 [1] ∧
      (∀ n l, G n l ≤ B*(l.sum:ℝ)) ∧
      ∀ (n : ℕ) (l : List ℕ), l.length=n+1 → l.getD 0 0=1 → l.getD n 0=1 →
        c * G n l ≤ ∑ s : Fin (n+2) → Bool,
          (∏ i, if s i then p else 1-p) * G (n+1) (A n l s) := by
  intro A
  obtain ⟨W,h0,he⟩ := window_exists p
  obtain ⟨T,c,hc,hw⟩ := finite_cover (window_cont h0 he) (win W h0 he)
  let X (l : List ℕ) (j : ℕ) : ℝ := if T ≤ j then (l.getD (j-T) 0:ℝ) else 0
  have hX (l : List ℕ) (j : ℕ) :
      X l j = if T ≤ j then (l.getD (j-T) 0:ℝ) else 0 := rfl
  obtain ⟨G,hG⟩ := envelope_exists W X T hc
  have high := above_peak hX hc hG (window_scale h0 he) hw
  refine ⟨c,2^T,G,hc,by positivity,(high 0 [1] rfl rfl).1.le,
    envelope_bound hX hc hG (window_upper h0 he hp hq),?_⟩
  intro n l hl hL hR
  have h := high n l hl hL
  exact peak_step (A := A) hX (fun _ _ _ => rfl) hG hp hq hc h0 he n l hl hL hR h.2 h.1

end PascalPeaks

namespace PascalPeaks
open Finset

/- The two-head observation uses the larger outer parent, as in the
amplification argument for the randomized Pascal triangle in
https://github.com/Oceanswave/open-math-agents/blob/1e0dd960f5cb8e9b023049a2381549ca1764c3ff/research/randomized-pascal/growth/sample-paths.md
Here we need simultaneous choices for many sites with different target times. -/
section
variable {D : (d : ℕ) → (Fin (d+2) → ℝ) → (Fin (d+1) → Bool) → Fin (d+1) → ℝ}
    (hD : ∀ d x e i, D d x e i =
      if e i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ|)
include hD

theorem child_nonneg {d : ℕ} {x : Fin (d+2) → ℝ} (hx : ∀ i, 0 ≤ x i)
    (e : Fin (d+1) → Bool) (i : Fin (d+1)) : 0 ≤ D d x e i := by
  rw [hD]
  split
  · exact add_nonneg (hx _) (hx _)
  · exact abs_nonneg _

theorem double_choice {d : ℕ} {x : Fin (d+3) → ℝ} (hx : ∀ i, 0 ≤ x i)
    (j : Fin (d+1)) :
    ∃ i : Fin (d+2), (i.val=j.val ∨ i.val=j.val+1) ∧
      ∀ (e : Fin (d+2) → Bool) (f : Fin (d+1) → Bool), e i=true → f j=true →
        2 * x j.castSucc.succ ≤ D d (D (d+1) x e) f j := by
  have hc : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
  have hl := hx j.castSucc.castSucc
  have hr := hx j.succ.succ
  rcases le_total (x j.castSucc.castSucc) (x j.succ.succ) with h|h
  · refine ⟨j.succ,Or.inr rfl,?_⟩
    intro e f he hf
    rw [hD,if_pos hf,hD,hD,if_pos he,hc]
    split
    · linarith
    · linarith [neg_le_abs (x j.castSucc.castSucc - x j.castSucc.succ)]
  · refine ⟨j.castSucc,Or.inl rfl,?_⟩
    intro e f he hf
    rw [hD,if_pos hf,hD,hD,if_pos he,hc]
    split
    · linarith
    · linarith [le_abs_self (x j.castSucc.succ - x j.succ.succ)]

end

section
variable {p : ℝ} {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ}
    {D : (d : ℕ) → (Fin (d+2) → ℝ) → (Fin (d+1) → Bool) → Fin (d+1) → ℝ}
    (he : ∀ d x, W (d+1) x = max (univ.sup' univ_nonempty x)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) * W d (D d x e)))
include he

theorem stop (h0 : ∀ x, W 0 x = x 0)
    {d : ℕ} (x : Fin (d+1) → ℝ) (i : Fin (d+1)) : x i ≤ W d x := by
  cases d with
  | zero => rw [h0, show i = 0 by omega]
  | succ d => rw [he]; exact (le_sup' x (mem_univ i)).trans (le_max_left _ _)

theorem wait_one (d : ℕ) (x : Fin (d+2) → ℝ) :
    (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) * W d (D d x e))
    ≤ W (d+1) x := by
  rw [he]
  exact le_max_right _ _

end
end PascalPeaks

namespace PascalEnergy
open PascalPeaks Finset

/-- An explicit two-point convexity inequality for the two choices of which
first coin is heads. -/
theorem balanced (k : ℕ) {u v x : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (h : 2*x ≤ u+v) : 2*x^k ≤ u^k+v^k := by
  have ht := (convexOn_pow (𝕜 := ℝ) k).2
    (show u ∈ Set.Ici 0 from hu) (show v ∈ Set.Ici 0 from hv)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at ht
  have hl := pow_le_pow_left₀ hx (show x ≤ 1/2*u+1/2*v by linarith) k
  linarith

/-- Pointwise lower bound for the moment of the central grandchild.
Only outcomes with a final head contribute to this estimate. -/
theorem moment {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {a x b : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hb : 0 ≤ b) (k : ℕ)
    (Y : Bool → Bool → Bool → ℝ)
    (hY : ∀ l r s, Y l r s =
      let u := if l then a + x else |a - x|
      let v := if r then x + b else |x - b|
      if s then u + v else |u - v|) :
    (2^k * p^2 * (2-p)) * x^k ≤
      p * (p * (p * Y true true true ^ k + (1-p) * Y true true false ^ k) +
        (1-p) * (p * Y true false true ^ k + (1-p) * Y true false false ^ k)) +
      (1-p) * (p * (p * Y false true true ^ k + (1-p) * Y false true false ^ k) +
        (1-p) * (p * Y false false true ^ k + (1-p) * Y false false false ^ k)) := by
  have nn (l r s) : 0 ≤ Y l r s := by
    rw [hY]
    dsimp only
    split
    · exact add_nonneg (by split <;> positivity) (by split <;> positivity)
    · exact abs_nonneg _
  have two : (2*x)^k ≤ Y true true true ^ k := by
    apply pow_le_pow_left₀ (by positivity)
    simp [hY]
    linarith
  have one : 2 * (2*x)^k ≤ Y true false true ^ k + Y false true true ^ k := by
    refine balanced k (nn ..) (nn ..) (by positivity) ?_
    simp [hY]
    linarith [le_abs_self (x-b),neg_le_abs (a-x)]
  have hn (l r s) : 0 ≤ (1-p)*(Y l r s)^k := mul_nonneg (sub_nonneg.mpr hq) (pow_nonneg (nn ..) _)
  have hh := sub_nonneg.mpr hq
  have pp := pow_nonneg hp 2
  have ff := pow_nonneg (nn false false true) k
  have ht := mul_le_mul_of_nonneg_left two (pow_nonneg hp 3)
  have ho := mul_le_mul_of_nonneg_left one (mul_nonneg pp hh)
  rw [mul_pow] at ht ho
  linarith only [ht,ho,
    mul_nonneg pp (hn true true false),
    mul_nonneg (mul_nonneg hp hh) (hn true false false),
    mul_nonneg (mul_nonneg hp hh) (hn false true false),
    mul_nonneg (pow_nonneg hh 2) (hn false false false),
    mul_nonneg (mul_nonneg (pow_nonneg hh 2) hp) ff]

end PascalEnergy

namespace PascalEnergy
open PascalPeaks Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/091b27e927cbbb9a88f4441219470243967a4669/proofs/Green27.green_27.lower.lean#L1663-L1674 (via LTS Wiki)
theorem factor {I : Type} [Fintype I] [DecidableEq I]
    (p : ℝ) (g : I → Bool → ℝ) :
    (∑ e : I → Bool, (∏ i, if e i then p else 1-p) * ∏ i, g i (e i)) =
      ∏ i, (p * g i true + (1-p) * g i false) := by
  simp_rw [← prod_mul_distrib]
  let f (i : I) (b : Bool) := (if b then p else 1-p) * g i b
  rw [← Fintype.prod_sum (κ := fun _ => Bool) f]
  apply prod_congr rfl
  intro i _
  simp [f]

theorem individual {I : Type} [Fintype I] [DecidableEq I] (p : ℝ) {n : ℕ}
    (u : I → Fin n) (hu : Function.Injective u) (g : I → Bool → ℝ) :
    (∑ e : Fin n → Bool, (∏ i, if e i then p else 1-p) * ∏ i, g i (e (u i))) =
      ∏ i, (p * g i true + (1-p) * g i false) := by
  exact (marginal p u hu (fun e => ∏ i, g i (e i))).trans (factor p g)

theorem paired {I : Type} [Fintype I] [DecidableEq I] (p : ℝ) {n : ℕ}
    (u v : I → Fin n) (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ a b, u a ≠ v b) (g : I → Bool → Bool → ℝ) :
    (∑ e : Fin n → Bool, (∏ i, if e i then p else 1-p) * ∏ i, g i (e (u i)) (e (v i))) =
      ∏ i, (p * (p * g i true true + (1-p) * g i true false) +
        (1-p) * (p * g i false true + (1-p) * g i false false)) := by
  let w := Sum.elim u v
  have hw : Function.Injective w := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (hu h)
    · exact False.elim (huv a b h)
    · exact False.elim (huv b a h.symm)
    · exact congrArg Sum.inr (hv h)
  let f (e : I ⊕ I → Bool) := ∏ i, g i (e (.inl i)) (e (.inr i))
  refine (marginal p w hw f).trans ?_
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow I I Bool).symm,
    Fintype.sum_prod_type]
  simp only [f,Fintype.prod_sum_type,Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr,mul_assoc]
  change (∑ a : I → Bool, ∑ b : I → Bool, (∏ i, if a i then p else 1-p) *
    ((∏ i, if b i then p else 1-p) * ∏ i, g i (a i) (b i))) = _
  conv_lhs =>
    arg 2
    ext a
    rw [← mul_sum, factor p (fun i b => g i (a i) b)]
  exact factor p (fun i b => p * g i b true + (1-p) * g i b false)

theorem triples {I : Type} [Fintype I] [DecidableEq I] (p : ℝ) {n : ℕ}
    (j : I → Fin (n+1)) (sep : ∀ a b, a ≠ b →
      (j a).val + 2 ≤ (j b).val ∨ (j b).val + 2 ≤ (j a).val)
    (g : I → Bool → Bool → Bool → ℝ) :
    (∑ e : Fin (n+2) → Bool, (∏ i, if e i then p else 1-p) *
      ∑ f : Fin (n+1) → Bool, (∏ i, if f i then p else 1-p) *
        ∏ i, g i (e (j i).castSucc) (e (j i).succ) (f (j i))) =
      ∏ i, (p * (p * (p * g i true true true + (1-p)*g i true true false) +
        (1-p)*(p*g i true false true + (1-p)*g i true false false)) +
      (1-p) * (p * (p * g i false true true + (1-p)*g i false true false) +
        (1-p)*(p*g i false false true + (1-p)*g i false false false))) := by
  have hj : Function.Injective j := by
    intro a b h
    by_contra hne
    have := sep a b hne
    rw [h] at this
    omega
  let u (i : I) := (j i).castSucc
  let v (i : I) := (j i).succ
  have hu : Function.Injective u := fun _ _ h => hj (Fin.ext (congrArg (fun q : Fin (n+2) => q.val) h))
  have hv : Function.Injective v := by
    intro a b h
    apply hj
    have he : (j a).val + 1 = (j b).val + 1 := congrArg Fin.val h
    omega
  have huv (a b : I) : u a ≠ v b := by
    intro h
    have he : (j a).val = (j b).val + 1 := congrArg Fin.val h
    by_cases eq : a = b
    · subst b
      omega
    have := sep a b eq
    omega
  conv_lhs =>
    arg 2
    ext e
    rw [individual p j hj (fun i b => g i (e (j i).castSucc) (e (j i).succ) b)]
  exact paired p u v hu hv huv (fun i a b => p*g i a b true + (1-p)*g i a b false)

end PascalEnergy

namespace PascalEnergy
open Real

theorem exp_majorant {x M : ℝ} (hx : 0 ≤ x) (hM : x ≤ M) :
    exp (-x) ≤ 1 - x/(1+M) := by
  have hm := hx.trans hM
  have h : (exp x)⁻¹ ≤ 1 / (1+x) := by
    rw [← one_div]
    apply one_div_le_one_div_of_le (by positivity : 0 < 1+x)
    simpa [add_comm] using add_one_le_exp x
  rw [exp_neg]
  refine h.trans ?_
  calc
    _ = 1 - x/(1+x) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_left hx (by positivity) (by linarith)) _

theorem exp_majorant_scaled {x M c : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hM : x ≤ M) :
    exp (-c*x) ≤ 1 - (c/(1+c*M))*x := by
  rw [neg_mul,div_mul_eq_mul_div]
  exact exp_majorant (mul_nonneg hc.le hx) (mul_le_mul_of_nonneg_left hM hc.le)

/-- On an interval bounded above by M, replacing c by b in the failure
probability gives a uniform multiplicative improvement in the success value. -/
theorem boost {x M b c : ℝ} (hc : 0 < c) (hb : c < b) (hx : 0 ≤ x) (hm : x ≤ M) :
    (1+(b-c)*exp (-b*M)/c)*(1-exp (-c*x)) ≤ 1-exp (-b*x) := by
  have ht : 1-exp (-c*x) ≤ c*x := by
    linarith [add_one_le_exp (-c*x)]
  have ep : exp (-b*M) ≤ exp (-b*x) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm (by linarith))
  have add : exp (-b*x) * ((b-c)*x+1) ≤ exp (-c*x) := by
    apply (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos (-b*x)).le).trans
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  have hd : 0 ≤ (b-c)*exp (-b*M)/c :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) (exp_pos _).le) hc.le
  have comp : (b-c)*exp (-b*M)/c * (1-exp (-c*x)) ≤ (b-c)*x*exp (-b*x) := by
    apply (mul_le_mul_of_nonneg_left ht hd).trans
    rw [← mul_assoc, div_mul_cancel₀ _ hc.ne', mul_right_comm]
    exact mul_le_mul_of_nonneg_left ep (mul_nonneg (sub_nonneg.mpr hb.le) hx)
  linarith only [comp,add]

theorem bernoulli_bound {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) {c L x y : ℝ}
    {a b : ℝ} (ha : a ≤ c-L*x) (hb : b ≤ c-L*y) :
    p*a+(1-p)*b ≤ c-L*(p*x+(1-p)*y) := by
  linarith only [mul_le_mul_of_nonneg_left ha hp,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hq)]

end PascalEnergy

namespace PascalEnergy
open PascalPeaks Real Finset

theorem cell_exp {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {a x b : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hb : 0 ≤ b) (k : ℕ)
    (Y : Bool → Bool → Bool → ℝ)
    (hY : ∀ l r s, Y l r s =
      let u := if l then a + x else |a - x|
      let v := if r then x + b else |x - b|
      if s then u + v else |u - v|)
    (hl : ∀ l r s, 0 ≤ Y l r s ∧ Y l r s ≤ 8) {c : ℝ} (hc : 0 < c) :
    let g := fun l r s => exp (-c*Y l r s^k)
    p * (p * (p * g true true true + (1-p) * g true true false) +
        (1-p) * (p * g true false true + (1-p) * g true false false)) +
      (1-p) * (p * (p * g false true true + (1-p) * g false true false) +
        (1-p) * (p * g false false true + (1-p) * g false false false))
      ≤ exp (-(c/(1+c*8^k) * (2^k * p^2 * (2-p))) * x^k) := by
  intro g
  have gu (l r s) : g l r s ≤ 1 - (c/(1+c*8^k))*Y l r s^k :=
    exp_majorant_scaled hc (pow_nonneg (hl l r s).1 _)
      (pow_le_pow_left₀ (hl l r s).1 (hl l r s).2 _)
  have bound (l r) := bernoulli_bound hp hq (gu l r true) (gu l r false)
  have next (l) := bernoulli_bound hp hq (bound l true) (bound l false)
  refine (bernoulli_bound hp hq (next true) (next false)).trans ?_
  have ht := moment hp hq ha hx hb k Y hY
  apply (sub_le_sub_left (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ c/(1+c*8^k))) (1:ℝ)).trans
  apply le_trans _ (add_one_le_exp _)
  exact le_of_eq (by ring)

theorem pair_bound {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 2) (hy : 0 ≤ y ∧ y ≤ 2) (e : Bool) :
    let z := if e then x+y else |x-y|
    0 ≤ z ∧ z ≤ 4 := by
  dsimp only
  split
  · constructor <;> linarith
  · exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem many_exp {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) {n : ℕ} (k : ℕ)
    (j : I → Fin (n+1)) (sep : ∀ a b, a ≠ b →
      (j a).val + 2 ≤ (j b).val ∨ (j b).val + 2 ≤ (j a).val)
    {x : Fin (n+3) → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    {D : (d : ℕ) → (Fin (d+2) → ℝ) → (Fin (d+1) → Bool) → Fin (d+1) → ℝ}
    (hD : ∀ d z e i, D d z e i =
      if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|)
    {c : ℝ} (hc : 0 < c) :
    (∑ e : Fin (n+2) → Bool, (∏ i, if e i then p else 1-p) *
      ∑ f : Fin (n+1) → Bool, (∏ i, if f i then p else 1-p) *
        exp (-c * ∑ i, D n (D (n+1) x e) f (j i)^k)) ≤
      exp (-(c/(1+c*8^k) * (2^k*p^2*(2-p))) * ∑ i, x (j i).castSucc.succ ^ k) := by
  let Y (i : I) (l r s : Bool) :=
    let u := if l then x (j i).castSucc.castSucc + x (j i).castSucc.succ
                    else |x (j i).castSucc.castSucc - x (j i).castSucc.succ|
    let v := if r then x (j i).castSucc.succ + x (j i).succ.succ
                    else |x (j i).castSucc.succ - x (j i).succ.succ|
    if s then u + v else |u - v|
  have hl (i : I) (l r s : Bool) : 0 ≤ Y i l r s ∧ Y i l r s ≤ 8 := by
    have h1 := pair_bound (hx (j i).castSucc.castSucc) (hx (j i).castSucc.succ) l
    have h2 := pair_bound (hx (j i).castSucc.succ) (hx (j i).succ.succ) r
    dsimp [Y] at *
    split
    · constructor <;> linarith
    · exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have cell (i : I) := cell_exp hp hq (hx (j i).castSucc.castSucc).1
    (hx (j i).castSucc.succ).1 (hx (j i).succ.succ).1 k (Y i) (fun _ _ _ => rfl) (hl i) hc
  let g := fun i l r s => exp (-c*Y i l r s^k)
  have hchild (e : Fin (n+2) → Bool) (f : Fin (n+1) → Bool) (i : I) :
      exp (-c * D n (D (n+1) x e) f (j i) ^ k) =
        g i (e (j i).castSucc) (e (j i).succ) (f (j i)) := by
    simp only [hD]
    rfl
  simp_rw [mul_sum,Real.exp_sum,hchild,← mul_sum]
  rw [triples p j sep g]
  apply prod_le_prod _ (fun i _ => cell i)
  intro i _
  have := sub_nonneg.mpr hq
  dsimp only
  positivity

end PascalEnergy

namespace PascalEnergy
open PascalPeaks Real Finset

theorem avg_affine {I : Type} [Fintype I] [DecidableEq I] (p w : ℝ)
    (z : (I → Bool) → ℝ) :
    2*(1-∑ e : I → Bool, (∏ i, if e i then p else 1-p) * z e) - w =
    ∑ e : I → Bool, (∏ i, if e i then p else 1-p) * (2*(1-z e) - w) := by
  have h (a b : ℝ) : a*(2*(1-b)-w) = 2*a - 2*(a*b) - a*w := by ring
  simp only [h, sum_sub_distrib, ← sum_mul, ← mul_sum,prob_total]
  ring

theorem scale_step {u v w a y : ℝ} (ha : 1 < a) (hy : 0 ≤ y)
    (hu : a * (1-u) ≤ 1-v) (hb : 2*(1-v) - w ≤ y) :
    2*(1-u) - w * a⁻¹ ≤ y := by
  have ha0 : 0 < a := by linarith
  apply le_of_mul_le_mul_left _ ha0
  have h : a*(w*a⁻¹) = w := by rw [mul_left_comm,mul_inv_cancel₀ ha0.ne',mul_one]
  linarith [mul_le_mul_of_nonneg_right ha.le hy]

/-- With enough time, the value can approach the exponential transform of
the sum of powers. Each chosen site has one descendant in each round. -/
theorem power_window {I : Type} [Fintype I] [DecidableEq I]
    {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ}
    {D : (d : ℕ) → (Fin (d+2) → ℝ) → (Fin (d+1) → Bool) → Fin (d+1) → ℝ}
    (hD : ∀ d z e i, D d z e i =
      if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|)
    (h0 : ∀ x, W 0 x = x 0)
    (he : ∀ d x, W (d+1) x = max (univ.sup' univ_nonempty x)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) * W d (D d x e)))
    (k : ℕ) {c b : ℝ} (hc : 0 < c)
    (hb : b = c/(1+c*8^k) * (2^k*p^2*(2-p))) (hcb : c < b)
    (d m : ℕ) (x : Fin (d+1) → ℝ) (hx : ∀ i, 0 ≤ x i)
    (i : I → Fin (d+1)) (sep : ∀ a b, a ≠ b →
      (i a).val + 2 ≤ (i b).val ∨ (i b).val + 2 ≤ (i a).val)
    (room : ∀ a, m ≤ (i a).val ∧ (i a).val+m ≤ d)
    (time : m+m ≤ d) :
    let M : ℝ := Fintype.card I * (2:ℝ)^k
    let A := 1+(b-c)*exp (-b*M)/c
    2*(1-exp (-c * ∑ a, x (i a)^k)) - 2*A⁻¹^m ≤ W d x := by
  intro M A
  have hA : 1 < A := lt_add_of_pos_right 1
    (div_pos (mul_pos (sub_pos.mpr hcb) (exp_pos _)) hc)
  induction m generalizing d with
  | zero =>
    have := (hx 0).trans (stop he h0 x 0)
    rw [pow_zero]
    linarith [exp_pos (-c * ∑ a, x (i a)^k)]
  | succ m ih =>
    by_cases mx : ∃ i, 2 ≤ x i
    · obtain ⟨v,hv⟩ := mx
      have hu := hv.trans (stop he h0 x v)
      have hA0 : 0 < A := by linarith
      have ht : 0 ≤ A⁻¹^(m+1) := by positivity
      linarith [exp_pos (-c * ∑ a, x (i a)^k)]
    obtain ⟨n,rfl⟩ : ∃ n, d = n+2 := ⟨d-2,by omega⟩
    let j (a : I) : Fin (n+1) := ⟨(i a).val-1,by have := room a; omega⟩
    have hj (a : I) : (j a).val+1 = (i a).val := by
      have := room a
      dsimp [j]
      omega
    have hsep : ∀ a b, a ≠ b →
        (j a).val+2 ≤ (j b).val ∨ (j b).val+2 ≤ (j a).val := by
      intro a b h
      have e := sep a b h
      have h1 := hj a
      have h2 := hj b
      omega
    have hr (a : I) : m ≤ (j a).val ∧ (j a).val+m ≤ n := by
      have := room a
      have := hj a
      omega
    have hx' (a) : 0 ≤ x a ∧ x a ≤ 2 := ⟨hx a,le_of_not_gt fun h => mx ⟨a,h.le⟩⟩
    have hest := many_exp hp hq k j hsep hx' hD hc
    have hi (a : I) : (j a).castSucc.succ = i a := Fin.ext (hj a)
    simp_rw [hi,← hb] at hest
    let Z := ∑ a, x (i a)^k
    have hz : 0 ≤ Z := sum_nonneg fun a _ => pow_nonneg (hx _) _
    have hm : Z ≤ M := by
      have hs : Z ≤ ∑ _a : I, (2:ℝ)^k :=
        sum_le_sum fun a _ => pow_le_pow_left₀ (hx _) (hx' _).2 _
      simpa [M] using hs
    rw [pow_succ,← mul_assoc 2]
    apply scale_step hA ((hx 0).trans (stop he h0 x 0)) (boost hc hcb hz hm)
    apply le_trans _ (wait_one he (n+1) x)
    have mon : Antitone (fun v : ℝ => 2*(1-v) - 2*A⁻¹^m) := by
      intro a b h
      dsimp only
      linarith
    refine (mon hest).trans ?_
    dsimp only
    rw [avg_affine]
    apply sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left _ (prob_nonneg hp hq e)
    apply le_trans _ (wait_one he n (D (n+1) x e))
    rw [avg_affine]
    apply sum_le_sum
    intro f _
    apply mul_le_mul_of_nonneg_left _ (prob_nonneg hp hq f)
    exact ih n _ (child_nonneg hD (child_nonneg hD hx e) f) j hsep hr (by omega)

end PascalEnergy

namespace PascalEnergy
open Real Finset Filter

/-- Any row for which no centered interval pays more than one has
uniformly bounded power sums. No summability is assumed. -/
theorem power_sum_bound {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ}
    (h0 : ∀ z, W 0 z = z 0)
    (he : ∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
        W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|)))
    (x : ℤ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (fail : ∀ n : ℕ, W (n+n) (fun i => x ((i.val:ℤ)-n)) ≤ 1)
    (s : Finset ℤ) (k : ℕ)
    (sep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a+2 ≤ b ∨ b+2 ≤ a)
    (hL : 1 < 2^k * p^2 * (2-p)) :
    (2^k * p^2 * (2-p) - 1) * (∑ a ∈ s, x a^k) ≤ 2*8^k := by
  classical
  let L := 2^k * p^2 * (2-p)
  let c := (L-1) / (2*8^k)
  let b := c/(1+c*8^k)*L
  have hl : 0 < L-1 := sub_pos.mpr hL
  have hc : 0 < c := div_pos hl (by positivity)
  have hb : c < b := by
    unfold b
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    apply mul_lt_mul_of_pos_left _ hc
    have h : c*8^k = (L-1)/2 := by unfold c; field_simp
    linarith
  let M := (Fintype.card s:ℝ)*2^k
  let A := 1+(b-c)*exp (-b*M)/c
  have ha : 1 < A := lt_add_of_pos_right 1
    (div_pos (mul_pos (sub_pos.mpr hb) (exp_pos _)) hc)
  let Z := ∑ a ∈ s, x a^k
  by_contra! h
  have gz : 1 < c*Z := by
    unfold c
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity),one_mul]
    exact h
  have small : exp (-c*Z) < 1/2 := by
    rw [neg_mul,exp_neg,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [add_one_le_exp (c*Z)])
  have ha0 := zero_lt_one.trans ha
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr ha0.le) (inv_lt_one_of_one_lt₀ ha)).eventually_lt_const
    (show 0 < 1/2 - exp (-c*Z) by linarith)).exists
  let n := (s.sup Int.natAbs)+m
  have nz (a : s) : (a.val).natAbs + m ≤ n :=
    Nat.add_le_add_right (le_sup (f := Int.natAbs) a.property) m
  let i (a : s) : Fin (n+n+1) := ⟨(a.val + (n:ℤ)).toNat,by have := nz a; omega⟩
  have hi (a : s) : ((i a).val:ℤ)-n = a.val := by
    have := nz a
    dsimp [i]
    omega
  have hsep (a v : s) (hne : a ≠ v) :
      (i a).val + 2 ≤ (i v).val ∨ (i v).val + 2 ≤ (i a).val := by
    have := sep a a.property v v.property (fun h => hne (Subtype.ext h))
    have h1 := hi a
    have h2 := hi v
    omega
  have hr (a : s) : m ≤ (i a).val ∧ (i a).val+m ≤ n+n := by
    have := hi a
    have := nz a
    omega
  let y (i : Fin (n+n+1)) := x ((i.val:ℤ)-n)
  let D (d : ℕ) (x : Fin (d+2) → ℝ) (e : Fin (d+1) → Bool) (i : Fin (d+1)) :=
    if e i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ|
  have ht := power_window (D := D) hp hq (fun _ _ _ _ => rfl)
    h0 he k hc (b := b) rfl hb (n+n) m y (fun _ => hx _) i hsep hr (by unfold n; omega)
  have eq : (∑ a : s, y (i a)^k) = Z := by
    simp only [y,hi]
    exact sum_coe_sort s (fun a => x a^k)
  change 2*(1-exp (-c * ∑ a : s, y (i a)^k)) - 2*A⁻¹^m ≤ W (n+n) y at ht
  rw [eq] at ht
  have hu : W (n+n) y ≤ 1 := fail n
  linarith only [ht,hu,hm]

end PascalEnergy

namespace PascalEdge
open PascalPeaks PascalEnergy Finset

theorem single_coin (p U V : ℝ) {n : ℕ} (i : Fin n) :
    (∑ e : Fin n → Bool, (∏ j, if e j then p else 1-p) *
        (if e i then U else V)) = p*U + (1-p)*V := by
  simpa using individual p (fun _ : Unit => i)
    (fun a b _ => Subsingleton.elim a b) (fun _ b => if b then U else V)

/-- A bound on the incoming heights for one step, keeping a reserve for the
remaining steps. Only the finite segment that can reach the column matters. -/
theorem reserve {D : (d : ℕ) → (Fin (d+2) → ℝ) → (Fin (d+1) → Bool) → Fin (d+1) → ℝ}
    (hD : ∀ d x e i, D d x e i =
      if e i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ|)
    {d t : ℕ} {x : Fin (d+3) → ℝ} (hx : ∀ i, 0 ≤ x i)
    (i : Fin (d+1)) (e : Fin (d+2) → Bool)
    {s h : ℝ} (hs : 0 ≤ s) (hh : h+(2^(t+1)-1)*s ≤ x i.succ.castSucc)
    (hl : ∀ j : Fin (d+3), j.val < i.val+1 → i.val+1 ≤ j.val+(t+1) → x j ≤ s) :
    h + (2^t-1)*(2*s) ≤ D (d+1) x e i.castSucc ∧
    (∀ j : Fin (d+2), j.val < i.val → i.val ≤ j.val+t → D (d+1) x e j ≤ 2*s) ∧
    (e i.succ = true → x i.succ.succ + h ≤ D (d+1) x e i.succ) := by
  have hi := hl i.castSucc.castSucc (by simp) (by simp)
  have ht' := hx i.castSucc.castSucc
  have eq : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  have hh' : h ≤ x i.succ.castSucc := by
    have ha : (1:ℝ) ≤ 2^(t+1) := one_le_pow₀ (by norm_num)
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha) hs)) hh
  refine ⟨?_,?_,?_⟩
  · rw [hD,eq]
    rw [pow_succ] at hh
    split
    · linarith
    · linarith [neg_le_abs (x i.castSucc.castSucc - x i.succ.castSucc)]
  · intro j hj hj'
    have al := hl j.castSucc (by simp only [Fin.val_castSucc]; omega)
      (by simp only [Fin.val_castSucc]; omega)
    have ar := hl j.succ (by simp only [Fin.val_succ]; omega)
      (by simp only [Fin.val_succ]; omega)
    rw [hD]
    split
    · linarith
    · exact abs_le.mpr ⟨by linarith [hx j.castSucc], by linarith [hx j.succ]⟩
  · intro he
    rw [hD,if_pos he]
    linarith

end PascalEdge

namespace PascalEdge
open PascalPeaks Finset

section
variable {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ}
    {D : (d : ℕ) → (Fin (d+2) → ℝ) → (Fin (d+1) → Bool) → Fin (d+1) → ℝ}
    (hD : ∀ d x e i, D d x e i =
      if e i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ|)
    (h0 : ∀ z, W 0 z = z 0)
    (he : ∀ d x, W (d+1) x = max (univ.sup' univ_nonempty x)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) * W d (D d x e)))
include hp hq hD h0 he

/-- Try for r heads in one column. After the first failure we can fall back
on any guarantee for the next t steps, here denoted by V. -/
theorem one_block (h B V : ℝ) (t : ℕ)
    (prev : ∀ (d : ℕ) (x : Fin (d+2) → ℝ), (∀ i, 0 ≤ x i) →
      ∀ (i : Fin (d+1)), t ≤ i.val → ∀ s : ℝ, 0 ≤ s →
        h+(2^t-1)*s ≤ x i.castSucc →
        (∀ j : Fin (d+2), j.val < i.val → i.val ≤ j.val+t → x j ≤ s) →
        V ≤ W (d+1) x)
    (r d : ℕ) (x : Fin (d+2) → ℝ) (hx : ∀ i, 0 ≤ x i)
    (i : Fin (d+1)) (hi : t+r ≤ i.val) (s : ℝ) (hs : 0 ≤ s)
    (hh : h+(2^(t+r)-1)*s ≤ x i.castSucc)
    (hl : ∀ j : Fin (d+2), j.val < i.val → i.val ≤ j.val+(t+r) → x j ≤ s)
    (hb : B ≤ x i.succ + (r:ℝ)*h) :
    V+(B-V)*p^r ≤ W (d+1) x := by
  induction r generalizing d s with
  | zero =>
    simpa using (show V+(B-V)*p^0 ≤ W (d+1) x from by
      have := stop he h0 x i.succ
      simp at hb ⊢
      exact hb.trans this)
  | succ r ih =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨u,rfl⟩ : ∃ u : Fin (d+1), u.succ = i := by
        exact ⟨⟨i.val-1, by omega⟩, Fin.ext (by simp; omega)⟩
      have hu : t+r ≤ u.val := by simp only [Fin.val_succ] at hi; omega
      let U := V+(B-V)*p^r
      calc
        V+(B-V)*p^(r+1) = p*U+(1-p)*V := by unfold U; ring
        _ = _ := (single_coin p U V u.succ).symm
        _ ≤ _ := by
          refine le_trans (sum_le_sum ?_) (wait_one he (d+1) x)
          intro e _
          refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg hp hq e)
          obtain ⟨hh',hl',ha⟩ := reserve hD hx u e hs (t := t+r) hh hl
          have hs' : 0 ≤ 2*s := by positivity
          have hx' := child_nonneg hD hx e
          split
          next eq =>
            refine ih d _ hx' u hu (2*s) hs' hh' hl' ?_
            push_cast at hb
            linarith only [hb,ha eq]
          next =>
            refine prev d _ hx' u (by omega) (2*s) hs' (le_trans ?_ hh') ?_
            · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
                (sub_le_sub (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
                  (Nat.le_add_right t r)) le_rfl) hs')
            · intro j hj h'
              exact hl' j hj (by omega)

/-- Repeated trials in the immediate neighbor of a site whose incoming
signal has a small enough total worst-case contribution. -/
theorem blocks (h : ℝ) (K m d : ℕ) (x : Fin (d+2) → ℝ) (hx : ∀ i, 0 ≤ x i)
    (i : Fin (d+1)) (hi : m*K ≤ i.val) (s : ℝ) (hs : 0 ≤ s)
    (hh : h+(2^(m*K)-1)*s ≤ x i.castSucc)
    (hl : ∀ j : Fin (d+2), j.val < i.val → i.val ≤ j.val+m*K → x j ≤ s) :
    (K:ℝ)*h*(1-(1-p^K)^m) ≤ W (d+1) x := by
  induction m generalizing d s with
  | zero =>
    simpa using (hx i.castSucc).trans (stop he h0 x i.castSucc)
  | succ m ih =>
    rw [Nat.succ_mul] at hi hh hl
    let B := (K:ℝ)*h
    let V := B*(1-(1-p^K)^m)
    have H := one_block hp hq hD h0 he h B V (m*K) ih K d x hx i hi s hs hh hl
      (le_add_of_nonneg_left (hx i.succ))
    exact le_trans (le_of_eq (by unfold V B; ring)) H

end
end PascalEdge

namespace PascalEdge
open PascalPeaks Finset

theorem reverse_window {p : ℝ}
    {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ}
    {D : (d : ℕ) → (Fin (d+2) → ℝ) → (Fin (d+1) → Bool) → Fin (d+1) → ℝ}
    (hD : ∀ d x e i, D d x e i =
      if e i then x i.castSucc + x i.succ else |x i.castSucc - x i.succ|)
    (h0 : ∀ z, W 0 z = z 0)
    (he : ∀ d x, W (d+1) x = max (univ.sup' univ_nonempty x)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) * W d (D d x e)))
    (d : ℕ) (x : Fin (d+1) → ℝ) : W d (x ∘ Fin.rev) = W d x := by
  induction d with
  | zero => rw [h0,h0]; exact congrArg x (show Fin.rev (0 : Fin (0+1)) = 0 from rfl)
  | succ d ih =>
    rw [he,he]
    apply congrArg₂ max
    · apply le_antisymm
      · exact sup'_le _ _ (fun i _ => le_sup' x (mem_univ i.rev))
      · refine sup'_le _ _ fun i _ => ?_
        exact le_sup'_of_le (x ∘ Fin.rev) (mem_univ i.rev) (by simp only [Function.comp_apply,Fin.rev_rev,le_refl])
    · refine Eq.trans ?_ (marginal p Fin.rev Fin.rev_injective (fun e => W d (D d x e)))
      apply sum_congr rfl
      intro e _
      congr 1
      have eq : D d (x ∘ Fin.rev) e = D d x (e ∘ Fin.rev) ∘ Fin.rev := by
        funext i
        simp only [hD,Function.comp_apply,Fin.rev_castSucc,Fin.rev_succ,Fin.rev_rev]
        split
        · exact add_comm _ _
        · exact abs_sub_comm _ _
      rw [eq,ih]

end PascalEdge

namespace PascalEdge
open PascalPeaks Finset

/-- A quantitative obstruction to having a gap, or even just a very small
signal, on either side of a positive height. -/
theorem two_sides {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ}
    (h0 : ∀ z, W 0 z = z 0)
    (he : ∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
      (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
        W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|)))
    (x : ℤ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (fail : ∀ n : ℕ, W (n+n) (fun i => x ((i.val:ℤ)-n)) ≤ 1)
    (a : ℤ) (K m : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (side : (∀ j : ℤ, j < a → a ≤ j+↑(m*K) → x j ≤ s) ∨
            (∀ j : ℤ, a < j → j ≤ a+↑(m*K) → x j ≤ s)) :
    (K:ℝ)*(x a-(2^(m*K)-1)*s)*(1-(1-p^K)^m) ≤ 1 := by
  let D (d : ℕ) (z : Fin (d+2) → ℝ) (e : Fin (d+1) → Bool) (i : Fin (d+1)) :=
    if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|
  have left (z : ℤ → ℝ) (hz : ∀ i, 0 ≤ z i)
      (hf : ∀ n : ℕ, W (n+n) (fun i => z ((i.val:ℤ)-n)) ≤ 1)
      (b : ℤ) (hl : ∀ j : ℤ, j < b → b ≤ j+↑(m*K) → z j ≤ s) :
      (K:ℝ)*(z b-(2^(m*K)-1)*s)*(1-(1-p^K)^m) ≤ 1 := by
    let n := b.natAbs + m*K + 1
    have hn : b.natAbs + m*K < n := Nat.lt_succ_self _
    have hf' := hf n
    generalize hd : n+n = w at hf'
    cases w with
    | zero => omega
    | succ d =>
      let i : Fin (d+1) := ⟨(b+(n:ℤ)).toNat, by omega⟩
      have hi : (i.val:ℤ)-n = b := by dsimp [i]; omega
      refine le_trans (blocks (D := D) hp hq (fun _ _ _ _ => rfl) h0 he _ K m d _
        (fun j => hz _) i (by omega) s hs ?_ ?_) hf'
      · simp only [Fin.val_castSucc,hi,sub_add_cancel,le_refl]
      · intro j hj hk
        exact hl _ (by omega) (by omega)
  rcases side with hl|hr
  · exact left x hx fail a hl
  · have hf (n : ℕ) : W (n+n) (fun i => x (-((i.val:ℤ)-n))) ≤ 1 := by
      let y (i : Fin (n+n+1)) := x ((i.val:ℤ)-n)
      have eq : (fun i : Fin (n+n+1) => x (-((i.val:ℤ)-n))) = y ∘ Fin.rev := by
        funext i
        simp only [y,Function.comp_apply,Fin.val_rev]
        exact congrArg x (by omega)
      rw [eq,reverse_window (D := D) (fun _ _ _ _ => rfl) h0 he]
      exact fail n
    have h := left (fun j => x (-j)) (fun _ => hx _) hf (-a)
      (fun j hj hk => hr (-j) (by omega) (by omega))
    simpa only [neg_neg] using h

end PascalEdge

namespace OMA.R_mo_479618_R3
open Finset PascalPeaks

theorem window_gain (single : H1) (several : H2) {p : ℝ} (hp : 0 < p) (hq : p ≤ 1)
    (W : (d : ℕ) → (Fin (d+1) → ℝ) → ℝ)
    (h0 : ∀ z, W 0 z = z 0)
    (he : ∀ d z, W (d+1) z = max (univ.sup' univ_nonempty z)
        (∑ e : Fin (d+1) → Bool, (∏ i, if e i then p else 1-p) *
          W d (fun i => if e i then z i.castSucc + z i.succ else |z i.castSucc - z i.succ|)))
    (x : ℤ → ℝ) (hx : x 0 = 1) (hb : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ n : ℕ, 1 < W (n+n) (fun i => x ((i.val:ℤ)-n)) := by
  by_contra fail
  refine fail (single p hp hq x hx hb ?_
    (PascalEnergy.power_sum_bound hp.le hq h0 he x (fun i => (hb i).1)
      (fun n => le_of_not_gt fun h => fail ⟨n,h⟩))
    (PascalEdge.two_sides hp.le hq h0 he x (fun i => (hb i).1)
      (fun n => le_of_not_gt fun h => fail ⟨n,h⟩)) W h0 he)
  intro s k hsep ht
  let n := s.sup fun a => a.natAbs + k a
  let i (a : ℤ) : Fin (n+n+1) :=
    ⟨min (a+(n:ℤ)).toNat (n+n), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hn (a : ℤ) (ha : a ∈ s) : a.natAbs + k a ≤ n :=
    le_sup (f := fun a : ℤ => a.natAbs + k a) ha
  have hi (a : ℤ) (ha : a ∈ s) : ((i a).val:ℤ) - n = a := by
    have := hn a ha
    dsimp [i]
    omega
  let y (j : Fin (n+n+1)) := x ((j.val:ℤ)-n)
  have hz := several p hp hq W h0 he 2 (by norm_num) (n+n) y
    (fun j => (hb _).1) s i k (by
      intro a ha b hb' hne
      have e := hsep a ha b hb' hne
      have h1 := hi a ha
      have h2 := hi b hb'
      omega) (by
      intro a ha
      have h1 := hi a ha
      have h2 := hn a ha
      omega) (by
      intro a ha
      unfold y
      rw [hi a ha]
      exact ht a ha)
  have hu : W (n+n) y ≤ 1 := le_of_not_gt fun h => fail ⟨n,h⟩
  linarith only [hz,hu]

end OMA.R_mo_479618_R3

namespace PascalPeaks
open Filter

theorem grows_of_block_pow (M : ℕ → ℝ) (T : ℕ) (hT : 0 < T) (hM : Monotone M)
    (c : ℝ) (hc : 1 < c) (h : ∀ k : ℕ, c^k ≤ M (k*T+1)) :
    Tendsto (fun n : ℕ => M n / ((n:ℝ)*(n+1)/2)) atTop atTop := by
  refine tendsto_atTop.2 (fun t => ?_)
  let C : ℝ := (|t| + 1) * (2 * (T:ℝ))^2
  have hC : 0 < C := by unfold C; positivity
  have hv := (tendsto_pow_const_div_const_pow_of_one_lt 2 hc).eventually_lt_const
    (show (0:ℝ) < 1/C by positivity)
  obtain ⟨u,hu⟩ := eventually_atTop.mp hv
  filter_upwards [eventually_ge_atTop (max u 1 * T + 1)] with n hn
  let k := (n-1) / T
  have hk : max u 1 ≤ k := (Nat.le_div_iff_mul_le hT).mpr (by omega)
  have hkn : k*T ≤ n-1 := Nat.div_mul_le_self _ _
  have hn1 : 1 ≤ n := by omega
  have hn2 : n ≤ (k+1)*T := by
    have hlt : n-1 < (k+1)*T := (Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_succ_self k)
    omega
  have hn3 : (n:ℝ) ≤ 2*(T:ℝ)*k := by
    have hnk : n ≤ 2*T*k := hn2.trans (by
      rw [show 2*T*k = (2*k)*T by ring]
      exact Nat.mul_le_mul_right T (by omega))
    exact_mod_cast hnk
  have hd : (n:ℝ) * (n+1)/2 ≤ (2*(T:ℝ)*k)^2 := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
    calc
      _ ≤ (n:ℝ)^2 := by nlinarith
      _ ≤ _ := by gcongr
  have hcn : 0 < c^k := pow_pos (by linarith) _
  have hbound : (k:ℝ)^2 * C < 1 * c^k :=
    (div_lt_div_iff₀ hcn hC).mp (hu k (by omega))
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn1
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (|t|+1) * ((n:ℝ)*(n+1)/2) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self t]) (by positivity)
    _ ≤ (|t|+1) * (2*(T:ℝ)*k)^2 := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = (k:ℝ)^2 * C := by unfold C; ring
    _ ≤ c^k := by simpa using hbound.le
    _ ≤ M (k*T+1) := h k
    _ ≤ M n := hM (by omega)

end PascalPeaks

namespace PascalPeaks
open OMA.S_mo_479618 MeasureTheory ProbabilityTheory Filter

/- The finite probability calculations below come from the reduction of
mo-479618 by Oceanswave. The transfer lemma is specialized here to functions
of two consecutive rows with no parity constraint. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ab7933c56a7533e40ddb30a3667d4ec2b3d01ff/reductions/mo-479618.R2.lean#L20-L31 (via LTS Wiki)
theorem row_agrees {a b : ℕ × ℕ → Bool} {n : ℕ}
    (h : ∀ i j, i ≤ n → 0 < j → j < i → a (i,j) = b (i,j)) : row a n = row b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr := ih (fun i j hi hj hk => h i j (by omega) hj hk)
    simp only [row,hr]
    congr 1
    funext j
    split
    · rfl
    · rw [h _ _ (by omega) (by omega) (by omega)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ab7933c56a7533e40ddb30a3667d4ec2b3d01ff/reductions/mo-479618.R2.lean#L34-L60 (via LTS Wiki)
theorem finite_coin_formula {Ω J : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (C : J → Ω → Bool) (hm : ∀ j, Measurable (C j)) (hi : iIndepFun C μ)
    (h : ∀ j, μ {ω | C j ω = true} = ENNReal.ofReal p)
    (f : (J → Bool) → ℝ) :
    (∫ ω, f (fun j => C j ω) ∂μ) =
      ∑ e : J → Bool, (∏ j, if e j then p else 1-p) * f e := by
  classical
  let ν := fun j => Measure.map (C j) μ
  have prob (j) (b : Bool) : ((ν j) {b}).toReal = if b then p else 1-p := by
    rw [Measure.map_apply (hm _) (measurableSet_singleton _)]
    cases b with
    | true => exact (congrArg ENNReal.toReal (h j)).trans (ENNReal.toReal_ofReal hp)
    | false =>
      have hs : C j ⁻¹' {false} = {ω | C j ω = true}ᶜ := by ext x; cases h' : C j x <;> simp [h']
      have hme : MeasurableSet {ω | C j ω = true} := hm j (measurableSet_singleton true)
      rw [hs,measure_compl hme (measure_ne_top _ _),measure_univ,h]
      rw [ENNReal.toReal_sub_of_le (by simpa using ENNReal.ofReal_le_ofReal hp') ENNReal.one_ne_top]
      simp [hp]
  have he := (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hm j).aemeasurable)).mp hi
  rw [← integral_map (measurable_pi_lambda _ hm).aemeasurable
    (show AEStronglyMeasurable f (μ.map (fun ω j => C j ω)) from (show Measurable f from Measurable.of_discrete).aestronglyMeasurable),
    he,integral_fintype .of_finite]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Measure.real,Measure.pi_singleton,ENNReal.toReal_prod,smul_eq_mul]
  exact congrArg (· * f e) (Finset.prod_congr rfl (fun j _ => prob j (e j)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ab7933c56a7533e40ddb30a3667d4ec2b3d01ff/reductions/mo-479618.R2.lean#L63-L81 (via LTS Wiki)
theorem past_future_nonneg {Ω J K : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (C : J ⊕ K → Ω → Bool) (hm : ∀ j, Measurable (C j))
    (hi : iIndepFun C μ) (h : ∀ j, μ {ω | C j ω = true} = ENNReal.ofReal p)
    (f : (J → Bool) → (K → Bool) → ℝ)
    (hf : ∀ past, 0 ≤ ∑ next : K → Bool, (∏ k, if next k then p else 1-p) * f past next) :
    0 ≤ ∫ ω, f (fun j => C (.inl j) ω) (fun k => C (.inr k) ω) ∂μ := by
  classical
  rw [finite_coin_formula μ p hp hp' C hm hi h
    (fun e => f (fun j => e (.inl j)) (fun k => e (.inr k)))]
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow J K Bool).symm,
    Fintype.sum_prod_type]
  apply Finset.sum_nonneg
  intro past _
  simp only [Fintype.prod_sum_type,Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr,mul_assoc]
  change 0 ≤ ∑ y : K → Bool, (∏ j, if past j then p else 1-p) * ((∏ k, if y k then p else 1-p) * f past y)
  rw [← Finset.mul_sum]
  exact mul_nonneg (Finset.prod_nonneg (fun j _ => by split <;> linarith)) (hf past)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ab7933c56a7533e40ddb30a3667d4ec2b3d01ff/reductions/mo-479618.R2.lean#L92-L93 (via LTS Wiki)
theorem row_length (c : ℕ × ℕ → Bool) (n : ℕ) : (row c n).length = n+1 := by
  cases n <;> simp [row]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ab7933c56a7533e40ddb30a3667d4ec2b3d01ff/reductions/mo-479618.R2.lean#L95-L96 (via LTS Wiki)
theorem left_edge (c : ℕ × ℕ → Bool) (n : ℕ) : (row c n).getD 0 0 = 1 := by
  cases n <;> simp [row,List.getD_eq_getElem?_getD]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ab7933c56a7533e40ddb30a3667d4ec2b3d01ff/reductions/mo-479618.R2.lean#L98-L103 (via LTS Wiki)
theorem right_edge (c : ℕ × ℕ → Bool) (n : ℕ) : (row c n).getD n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [List.getD_eq_getElem _ _ (by rw [row_length]; omega)]
    simp only [row,List.getElem_ofFn,or_true,ite_true]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ab7933c56a7533e40ddb30a3667d4ec2b3d01ff/reductions/mo-479618.R2.lean#L138-L151 (via LTS Wiki)
theorem integrable_row {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool) (hm : ∀ i, Measurable (C i)) (n : ℕ) (f : List ℕ → ℝ) :
    Integrable (fun ω => f (row (fun i => C i ω) n)) μ := by
  let J := Fin (n+1) × Fin (n+1)
  let H (ω : Ω) (j : J) := C (j.1.val,j.2.val) ω
  let ext (e : J → Bool) (i : ℕ × ℕ) :=
    if h : i.1 ≤ n ∧ i.2 ≤ n then e (⟨i.1,by omega⟩,⟨i.2,by omega⟩) else false
  let F (e : J → Bool) := f (row (ext e) n)
  have hH : Measurable H := measurable_pi_lambda _ (fun _ => hm _)
  have hF : Integrable F (μ.map H) := .of_finite
  apply (hF.comp_aemeasurable hH.aemeasurable).congr
  refine .of_forall fun ω => congrArg f (row_agrees ?_)
  intro i j le _ lt
  simp [ext,H,le,show j ≤ n by omega]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ab7933c56a7533e40ddb30a3667d4ec2b3d01ff/reductions/mo-479618.R2.lean#L242-L274 (via LTS Wiki)
theorem row_transfer {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (n : ℕ) (g : List ℕ → List ℕ → ℝ)
    (advance : (n : ℕ) → List ℕ → (Fin (n+2) → Bool) → List ℕ)
    (ha : ∀ n l s, advance n l s = List.ofFn (fun j : Fin (n+2) =>
      if j.val=0 ∨ j.val=n+1 then 1 else
        combine (s j) (l.getD (j.val-1) 0) (l.getD j.val 0)))
    (good : ∀ l : List ℕ, l.length=n+1 → l.getD 0 0=1 → l.getD n 0=1 →
      0 ≤ ∑ s : Fin (n+2) → Bool, (∏ i, if s i then p else 1-p)*g l (advance n l s)) :
    0 ≤ ∫ ω, g (row (fun i => C i ω) n) (row (fun i => C i ω) (n+1)) ∂μ := by
  let J := Fin (n+1) × Fin (n+1)
  let K := Fin (n+2)
  let idx : J ⊕ K → ℕ × ℕ := Sum.elim (fun x : J => (x.1.val,x.2.val)) (fun j : K => (n+1,j.val))
  have inj : Function.Injective idx := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)))
    · have eq : a.1.val=n+1 := congrArg Prod.fst e
      have := a.1.isLt
      omega
    · have eq : n+1=b.1.val := congrArg Prod.fst e
      have := b.1.isLt
      omega
    · exact congrArg Sum.inr (Fin.ext (congrArg Prod.snd e))
  let ext (e : J → Bool) (i : ℕ × ℕ) :=
    if h : i.1 ≤ n ∧ i.2 ≤ n then e (⟨i.1,by omega⟩,⟨i.2,by omega⟩) else false
  let f (a : J → Bool) (s : K → Bool) := g (row (ext a) n) (advance n (row (ext a) n) s)
  have hv := past_future_nonneg μ p hp hp' (fun i => C (idx i)) (fun _ => hm _)
    (hi.precomp inj) (fun _ => h _) f (fun a => good _ (row_length ..) (left_edge ..) (right_edge ..))
  have eq (ω : Ω) : row (ext (fun j => C (idx (.inl j)) ω)) n = row (fun i => C i ω) n := by
    apply row_agrees
    intro i j le _ lt
    simp [ext,idx,le,show j ≤ n by omega]
  simp only [f,eq,ha] at hv
  exact hv

end PascalPeaks

namespace PascalPeaks
open Finset Filter OMA.S_mo_479618 MeasureTheory ProbabilityTheory

/-- Turn the common drift into growth of the actual expected arithmetic means.
The row potential need not be monotone in any individual coordinate. -/
theorem growth_of_drift {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (c B : ℝ) (G : ℕ → List ℕ → ℝ) (hc : 1 < c) (hB : 0 < B)
    (start : 1 ≤ G 0 [1]) (bound : ∀ n l, G n l ≤ B*(l.sum:ℝ))
    (step : ∀ (n : ℕ) (l : List ℕ), l.length=n+1 → l.getD 0 0=1 → l.getD n 0=1 →
      c * G n l ≤ ∑ s : Fin (n+2) → Bool, (∏ i, if s i then p else 1-p) *
        G (n+1) (List.ofFn (fun j : Fin (n+2) => if j.val=0 ∨ j.val=n+1 then 1 else
          combine (s j) (l.getD (j.val-1) 0) (l.getD j.val 0)))) :
    Tendsto (fun N : ℕ => ∫ ω, mean (fun i => C i ω) N ∂μ) atTop atTop := by
  let A (n : ℕ) (l : List ℕ) (s : Fin (n+2) → Bool) :=
    List.ofFn (fun j : Fin (n+2) => if j.val=0 ∨ j.val=n+1 then 1 else
      combine (s j) (l.getD (j.val-1) 0) (l.getD j.val 0))
  let R (n : ℕ) (ω : Ω) := row (fun i => C i ω) n
  let S (n : ℕ) := ∫ ω, ((R n ω).sum:ℝ) ∂μ
  let U (n : ℕ) := ∫ ω, G n (R n ω) ∂μ
  have iG (n : ℕ) : Integrable (fun ω => G n (R n ω)) μ := integrable_row μ C hm n (G n)
  have iS (n : ℕ) : Integrable (fun ω => ((R n ω).sum:ℝ)) μ :=
    integrable_row μ C hm n (fun l => (l.sum:ℝ))
  have u0 : 1 ≤ U 0 := by simpa [U,R,row] using start
  have us (n : ℕ) : c * U n ≤ U (n+1) := by
    have hv := row_transfer μ p hp hq C hm hi h n
      (fun l l' => G (n+1) l' - c * G n l) A (fun _ _ _ => rfl) (by
        intro l hl hL hR
        simp only [mul_sub,sum_sub_distrib,← sum_mul,prob_total,one_mul]
        exact sub_nonneg.mpr (step n l hl hL hR))
    rw [integral_sub (iG (n+1)) ((iG n).const_mul c), integral_const_mul] at hv
    exact sub_nonneg.mp hv
  have hu (n : ℕ) : c^n ≤ U n := by
    induction n with
    | zero => simpa only [pow_zero] using u0
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (us n)
  have ub (n : ℕ) : U n ≤ B*S n := by
    unfold U S
    rw [← integral_const_mul]
    exact integral_mono (iG n) ((iS n).const_mul B) (fun ω => bound n _)
  have pos (n : ℕ) : 0 ≤ S n := integral_nonneg fun _ => Nat.cast_nonneg _
  let M (N : ℕ) := B * ∑ n ∈ range N, S n
  have mono : Monotone M := monotone_nat_of_le_succ (by
    intro n
    unfold M
    rw [sum_range_succ]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pos n)) hB.le)
  have grow (k : ℕ) : c^k ≤ M (k*1+1) := by
    unfold M
    rw [Nat.mul_one,sum_range_succ]
    exact (hu k).trans ((ub k).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (sum_nonneg fun i _ => pos i)) hB.le))
  have limit := grows_of_block_pow M 1 (by decide) mono c hc grow
  have avg (N : ℕ) : (∫ ω, mean (fun i => C i ω) N ∂μ) =
      (∑ n ∈ range N,S n)/((N:ℝ)*(N+1)/2) := by
    simp only [mean,integral_div,integral_finsetSum _ (fun n _ => iS n),S,R]
  apply tendsto_atTop.2
  intro t
  filter_upwards [tendsto_atTop.1 limit (B*t)] with N hN
  rw [avg]
  apply le_of_mul_le_mul_left _ hB
  rw [← mul_div_assoc]
  exact hN

end PascalPeaks

namespace OMA.R_mo_479618_R3
open Filter MeasureTheory ProbabilityTheory OMA.S_mo_479618 PascalPeaks

theorem main : H1 → H2 → type_of% @OMA.S_mo_479618.main := by
  intro single several Ω _ μ _ p C hp hq hm hi h
  obtain ⟨c,B,G,hc,hB,start,bound,step⟩ :=
    drift_of_windows hp.le hq (window_gain single several hp hq)
  exact growth_of_drift μ p hp.le hq C hm hi h c B G hc hB start bound step

end OMA.R_mo_479618_R3
