import OMAReductions.R_PolyTime_isPolyTime_squareRootSum_R1

/-!
# Two-sided comparison from separation on balanced short intervals

Each positive radicand is replaced by two pairs with the same sum and with
root sums differing by twice the original root. A fourth-root scale puts
every pair in the same interval of relative width at most 16/L. These pairs
are used only to transfer a lower bound. The algorithm rounds the original
roots down and allows for every rounding error on the right, including ties.
-/

namespace OMA.R_PolyTime_isPolyTime_squareRootSum_R1_H1_R1

open ComplexityTheory

private theorem scale {L n : ℕ} (hL : 64 ≤ L) (hn : 0 < n) (hu : n ≤ L) :
    ∃ m : ℕ, L ≤ m ∧ m^4*n ≤ L^8 ∧ L^8 < (m+1)^4*n := by
  have ex : ∃ j : ℕ, L^8 < j^4*n := by
    refine ⟨L^8+1, ?_⟩
    exact lt_of_lt_of_le (Nat.lt_succ_self _) <|
      (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ hn)
  let j := Nat.find ex
  have hj : L^8 < j^4*n := Nat.find_spec ex
  have h : L < j := by
    by_contra! h
    have hb := Nat.mul_le_mul (Nat.pow_le_pow_left h 4) hu
    have he : L^4*L ≤ L^8 := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    exact (not_lt_of_ge (hb.trans he)) hj
  refine ⟨j-1, by omega, le_of_not_gt (Nat.find_min ex (show j-1 < j by omega)), ?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]

private theorem interval {L n m : ℕ} (hL : 64 ≤ L) (hm : L ≤ m)
    (lo : m^4*n ≤ L^8) (hi : L^8 < (m+1)^4*n) {t : ℕ}
    (ht : 2*(m+1)^2 ≤ t) (ht' : t ≤ 2*m^2+12*m+17) :
    4*L^8 ≤ t^2*n ∧ t^2*n ≤ 4*L^8 + 64*L^7 := by
  constructor
  · calc
      4*L^8 ≤ 4*((m+1)^4*n) := Nat.mul_le_mul_left _ hi.le
      _ = (2*(m+1)^2)^2*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 2)
  · have h3 : m^3*n ≤ L^7 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < L by omega)
      calc
        L*(m^3*n) ≤ m*(m^3*n) := Nat.mul_le_mul_right _ hm
        _ = m^4*n := by ring
        _ ≤ L^8 := lo
        _ = L*L^7 := by ring
    have ht2 : t^2 ≤ 4*m^4+64*m^3 := by
      have h' : t ≤ 2*m^2+13*m := by omega
      have h'' : 169*m^2 ≤ 12*m^3 := by
        calc
          _ ≤ (12*m)*m^2 := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      nlinarith only [Nat.pow_le_pow_left h' 2, h'']
    calc
      t^2*n ≤ (4*m^4+64*m^3)*n := Nat.mul_le_mul_right _ ht2
      _ = 4*(m^4*n)+64*(m^3*n) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ lo) (Nat.mul_le_mul_left _ h3)

private theorem root_square (t n : ℕ) :
    Real.sqrt ((↑(t^2*n) : ℝ)) = t * Real.sqrt (n : ℝ) := by
  push_cast
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- The two copies of the middle multiplier have the same sum of squares as
the two outer multipliers. Their ordinary sums differ by two. -/
private theorem pair_block {L n : ℕ} (hL : 64 ≤ L) (hn : 0 < n) (hu : n ≤ L) :
    let inBand (x : ℕ) := 4*L^8 ≤ x ∧ x ≤ 4*L^8 + 64*L^7
    ∃ a b c : ℕ, inBand a ∧ inBand b ∧ inBand c ∧ b+b = a+c ∧
      Real.sqrt (b : ℝ) + Real.sqrt (b : ℝ) -
        (Real.sqrt (a : ℝ) + Real.sqrt (c : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
  intro inBand
  obtain ⟨m, hm, lo, hi⟩ := scale hL hn hu
  let a := 2*m^2+8*m+7
  let b := 2*m^2+10*m+13
  let c := 2*m^2+12*m+17
  have ha : 2*(m+1)^2 ≤ a := by dsimp [a]; nlinarith
  have hab : a ≤ b := by dsimp [a,b]; omega
  have hbc : b ≤ c := by dsimp [b,c]; omega
  refine ⟨a^2*n, b^2*n, c^2*n, interval hL hm lo hi ha (hab.trans hbc),
    interval hL hm lo hi (ha.trans hab) hbc, interval hL hm lo hi (ha.trans (hab.trans hbc))
      le_rfl, ?_, ?_⟩
  · dsimp [a,b,c]
    ring
  · rw [root_square, root_square, root_square]
    dsimp [a,b,c]
    push_cast
    ring

private theorem blocks {L : ℕ} (hL : 64 ≤ L) (l : List ℕ) (hu : ∀ n ∈ l, n ≤ L) :
    let roots (l : List ℕ) := (l.map fun n : ℕ => Real.sqrt (n : ℝ)).sum
    ∃ a b : List ℕ, a.length = b.length ∧ a.length ≤ 2*l.length ∧ a.sum = b.sum ∧
      (∀ x ∈ a ++ b, 4*L^8 ≤ x ∧ x ≤ 4*L^8 + 64*L^7) ∧ roots a - roots b = 2*roots l := by
  intro roots
  induction l with
  | nil => exact ⟨[], [], by simp [roots]⟩
  | cons n l ih =>
    obtain ⟨a,b,he,hl,hs,hr,h⟩ := ih (fun x hx => hu _ (List.mem_cons_of_mem _ hx))
    by_cases hn : n = 0
    · subst n
      refine ⟨a,b,he, by simp only [List.length_cons]; omega, hs,hr, ?_⟩
      simpa [roots] using h
    obtain ⟨u,v,w,hu,hv,hw,hsq,hd⟩ :=
      pair_block hL (Nat.pos_of_ne_zero hn) (hu n (by simp))
    refine ⟨v::v::a, u::w::b, by simp [he], by simp only [List.length_cons]; omega,
      ?_, ?_, ?_⟩
    · simp only [List.sum_cons]
      omega
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with (rfl | rfl | hxa) | (rfl | rfl | hxb)
      · exact hv
      · exact hv
      · exact hr _ (List.mem_append.mpr (.inl hxa))
      · exact hu
      · exact hw
      · exact hr _ (List.mem_append.mpr (.inr hxb))
    · simp only [roots, List.map_cons, List.sum_cons] at h ⊢
      linarith

private theorem transfer (d s : ℕ) :
    let roots (l : List ℕ) := (l.map fun n : ℕ => Real.sqrt (n : ℝ)).sum
    (∀ a b : List ℕ, a.length = b.length → a.length ≤ 2*s → a.sum = b.sum →
      (∀ x ∈ a ++ b, 4*(2^(s+6))^8 ≤ x ∧ x ≤ 4*(2^(s+6))^8 + 64*(2^(s+6))^7) → roots b < roots a →
      1 ≤ (2 : ℝ)^((s+1)^(d+1)) * (roots a - roots b)) →
    ∀ l r : List ℕ, l.length + r.length ≤ s →
    (∀ n ∈ l ++ r, n ≤ 2^(s+6)) → roots r < roots l →
    1 ≤ (2 : ℝ)^((s+1)^(d+1)) * (2 * (roots l - roots r)) := by
  intro roots gap l r hlen hu hlt
  have hL : 64 ≤ 2^(s+6) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ s+6 by omega)
  obtain ⟨a,b,he,hl,hs,hr,h⟩ := blocks hL l fun n hn => hu n (List.mem_append.mpr (.inl hn))
  obtain ⟨c,e,he',hl',hs',hr',h'⟩ := blocks hL r fun n hn => hu n (List.mem_append.mpr (.inr hn))
  have diff : roots (a ++ e) - roots (b ++ c) = 2 * (roots l - roots r) := by
    simp only [roots, List.map_append, List.sum_append] at h h' ⊢
    linarith
  rw [← diff]
  apply gap
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · simp only [List.sum_append]; omega
  · intro x hx
    simp only [List.mem_append] at hx hr hr'
    rcases hx with (ha | heq) | (hb | hc)
    · exact hr x (.inl ha)
    · exact hr' x (.inr heq)
    · exact hr x (.inr hb)
    · exact hr' x (.inl hc)
  · linarith

private theorem enclosure (m : ℕ) (l : List ℕ) :
    let roots (l : List ℕ) := (l.map fun n : ℕ => Real.sqrt (n : ℝ)).sum
    let rounded (m : ℕ) (l : List ℕ) := (l.map fun n => Nat.sqrt (m^2*n)).sum
    (rounded m l : ℝ) ≤ m * roots l ∧ m * roots l ≤ (rounded m l : ℝ) + l.length := by
  intro roots rounded
  induction l with
  | nil => simp [rounded, roots]
  | cons n l ih =>
    let q := Nat.sqrt (m^2*n)
    have low : (q : ℝ) ≤ m * Real.sqrt (n : ℝ) := by
      rw [← root_square]
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast Nat.sqrt_le' (m^2*n)
    have high : (m : ℝ) * Real.sqrt (n : ℝ) ≤ (q : ℝ) + 1 := by
      rw [← root_square]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      exact_mod_cast (Nat.lt_succ_sqrt' (m^2*n)).le
    change ((↑(q + rounded m l) : ℝ) ≤ (m : ℝ) * (Real.sqrt (n : ℝ) + roots l)) ∧
      (m : ℝ) * (Real.sqrt (n : ℝ) + roots l) ≤ (↑(q + rounded m l) : ℝ) + ↑(l.length+1)
    push_cast
    rw [mul_add]
    exact ⟨add_le_add low ih.1, by linarith [ih.2]⟩

/-- Separation only for equal lengths, equal sums and a common short interval. -/
def H1 : Prop :=
  let S (a : List ℕ) := (a.map fun n : ℕ => Real.sqrt (n : ℝ)).sum
  ∃ d : ℕ, ∀ (s : ℕ) (a b : List ℕ),
    let L := 2^(s+6)
    a.length = b.length → a.length ≤ 2*s → a.sum = b.sum →
    (∀ x ∈ a ++ b, 4*L^8 ≤ x ∧ x ≤ 4*L^8 + 64*L^7) →
    S b < S a → 1 ≤ (2 : ℝ)^((s+1)^(d+1)) * (S a - S b)

/-- Binary integer computation with a fixed polynomial precision exponent. -/
def H2 : Prop :=
  ∀ d : ℕ, IsPolyTime (fun x : List ℕ × List ℕ =>
    let s := x.1.length + x.2.length + ((x.1 ++ x.2).map Nat.size).sum
    let m := (2*s+1) * 2^((s+1)^(d+1))
    let F (a : List ℕ) := (a.map fun n => Nat.sqrt (m^2*n)).sum
    decide (F x.1 ≤ F x.2 + x.2.length))

theorem main : H1 → H2 → OMA.R_PolyTime_isPolyTime_squareRootSum_R1.H1 := by
  rintro ⟨d, gap⟩ run
  unfold OMA.R_PolyTime_isPolyTime_squareRootSum_R1.H1
  let roots (l : List ℕ) := (l.map fun n : ℕ => Real.sqrt (n : ℝ)).sum
  let rounded (m : ℕ) (l : List ℕ) := (l.map fun n => Nat.sqrt (m^2*n)).sum
  have alg := run d
  suffices eq : (fun x : List ℕ × List ℕ =>
      let s := x.1.length + x.2.length + ((x.1 ++ x.2).map Nat.size).sum
      let m := (2*s+1) * 2^((s+1)^(d+1))
      decide (rounded m x.1 ≤ rounded m x.2 + x.2.length)) =
      Function.uncurry PolyTime.squareRootSumTwoSided from by rw [← eq]; exact alg
  funext ⟨l,r⟩
  let s := l.length + r.length + ((l ++ r).map Nat.size).sum
  let k := 2^((s+1)^(d+1))
  let m := (2*s+1)*k
  simp only [Function.uncurry_apply_pair, PolyTime.squareRootSumTwoSided, List.bind_eq_flatMap,
    pure, ← List.map_eq_flatMap, List.map_map, Function.comp_def]
  change decide (rounded m l ≤ rounded m r + r.length) = decide (roots l ≤ roots r)
  have hm : (0 : ℝ) < m := by dsimp [m,k]; positivity
  obtain ⟨ll, lu⟩ := enclosure m l
  obtain ⟨rl, ru⟩ := enclosure m r
  have hlen : l.length + r.length ≤ s := Nat.le_add_right _ _
  have iff_test : rounded m l ≤ rounded m r + r.length ↔ roots l ≤ roots r := by
    constructor
    · intro yes
      by_contra! hlt
      have hu (n : ℕ) (hn : n ∈ l ++ r) : n ≤ 2^(s+6) := by
        have hsize := List.le_sum_of_mem (List.mem_map.mpr
          ⟨n, hn, rfl⟩ : n.size ∈ (l ++ r).map Nat.size)
        exact (Nat.size_le.mp (show n.size ≤ s+6 by dsimp [s]; omega)).le
      have hg := transfer d s (gap s) l r hlen hu hlt
      have hgap : 1 ≤ (k : ℝ) * (2 * (roots l - roots r)) := by
        simpa only [k, Nat.cast_pow, Nat.cast_ofNat] using hg
      have big : 2*(s : ℝ)+1 ≤ 2*((m : ℝ)*roots l - m*roots r) := by
        have mult := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2*(s : ℝ)+1 by positivity)
        dsimp only [m]
        push_cast
        linarith
      have hy : (rounded m l : ℝ) ≤ (rounded m r : ℝ) + r.length := by exact_mod_cast yes
      have hl : (l.length : ℝ) + r.length ≤ s := by exact_mod_cast hlen
      linarith
    · intro h
      have test := ll.trans ((mul_le_mul_of_nonneg_left h hm.le).trans ru)
      exact_mod_cast test
  simp only [iff_test]

end OMA.R_PolyTime_isPolyTime_squareRootSum_R1_H1_R1
