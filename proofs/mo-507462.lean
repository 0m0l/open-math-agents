import OMAStatements.S_mo_507462
import Mathlib

namespace OMA.S_mo_507462

noncomputable section

def Over (F : IntermediateField ℚ ℝ) (x : P) : Prop := x.1 ∈ F ∧ x.2 ∈ F

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/NoetherProblem.noether_problem.variants.four.lean#L358-L366 (via LTS Wiki)
private lemma adjoin_finrank_le_of_poly {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) (α : L) {d : ℕ}
    (P : Polynomial E) (hP0 : P ≠ 0) (hPdeg : P.natDegree ≤ d) (hPα : Polynomial.aeval α P = 0) :
    FiniteDimensional E (IntermediateField.adjoin E ({α} : Set L)) ∧
      Module.finrank E (IntermediateField.adjoin E ({α} : Set L)) ≤ d := by
  have hint : IsIntegral E α := isAlgebraic_iff_isIntegral.mp ⟨P, hP0, hPα⟩
  refine ⟨IntermediateField.adjoin.finiteDimensional hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd E α hPα) hP0).trans hPdeg

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/arxiv-2608.11372.lean#L19-L46 (via LTS Wiki)
-- Adjoin a root only when one exists. The same extension contains both signs.
private theorem field_of_squares (F : IntermediateField ℚ ℝ) [FiniteDimensional ℚ F]
    {d : ℝ} (hd : d ∈ F) :
    ∃ G : IntermediateField ℚ ℝ, F ≤ G ∧ FiniteDimensional ℚ G ∧
      Module.finrank ℚ G ≤ 2 * Module.finrank ℚ F ∧ ∀ t : ℝ, t ^ 2 = d → t ∈ G := by
  by_cases he : ∃ t : ℝ, t ^ 2 = d
  · obtain ⟨t, ht⟩ := he
    let dF : F := ⟨d, hd⟩
    have hroot : Polynomial.aeval t (Polynomial.X ^ 2 - Polynomial.C dF) = 0 := by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
      exact ht
    obtain ⟨hfin, hdeg⟩ := adjoin_finrank_le_of_poly F t (d := 2) _
      (Polynomial.X_pow_sub_C_ne_zero two_pos dF)
      (by rw [Polynomial.natDegree_X_pow_sub_C]) hroot
    let E := IntermediateField.adjoin F ({t} : Set ℝ)
    refine ⟨E.restrictScalars ℚ, ?_, FiniteDimensional.trans ℚ F E, ?_, ?_⟩
    · intro z hz
      exact E.algebraMap_mem (⟨z, hz⟩ : F)
    · change Module.finrank ℚ E ≤ _
      have : Module.Free F E := Module.Free.of_divisionRing F E
      rw [← Module.finrank_mul_finrank ℚ F E, mul_comm 2]
      exact Nat.mul_le_mul_left _ hdeg
    · intro u hu
      have htm : t ∈ E := IntermediateField.mem_adjoin_simple_self F t
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans ht.symm) with rfl | rfl
      · exact htm
      · exact E.neg_mem htm
  · exact ⟨F, le_rfl, inferInstance, by omega, fun t ht => (he ⟨t, ht⟩).elim⟩

/-- Relative to the center, the dot product with the line normal is fixed,
and so is the square of the determinant. This treats both intersections together. -/
private theorem line_circle_coords {F : IntermediateField ℚ ℝ} [FiniteDimensional ℚ F]
    {a b c u v R : ℝ} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (hu : u ∈ F) (hv : v ∈ F) (hr : R ∈ F) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ G : IntermediateField ℚ ℝ, F ≤ G ∧ FiniteDimensional ℚ G ∧
      Module.finrank ℚ G ≤ 2 * Module.finrank ℚ F ∧
      ∀ x y : ℝ, a*x+b*y=c → (x-u)^2+(y-v)^2=R → x ∈ G ∧ y ∈ G := by
  let N := a^2 + b^2
  let D := c - a*u - b*v
  have hN : N ∈ F := F.add_mem (F.pow_mem ha 2) (F.pow_mem hb 2)
  have hn : N ≠ 0 := by
    unfold N
    rcases hab with h | h <;> positivity
  have hD : D ∈ F := F.sub_mem (F.sub_mem hc (F.mul_mem ha hu)) (F.mul_mem hb hv)
  obtain ⟨G, hFG, hfin, hdeg, hs⟩ :=
    field_of_squares F (F.sub_mem (F.mul_mem hN hr) (F.mul_mem hD hD))
  refine ⟨G, hFG, hfin, hdeg, ?_⟩
  intro x y hline hcirc
  let t := a*(y-v) - b*(x-u)
  have ht : t ∈ G := by
    apply hs
    dsimp only [t, N, D]
    rw [← hline, ← hcirc]
    ring
  have hx : x = (a*D - b*t)/N + u := by
    rw [← sub_eq_iff_eq_add, eq_div_iff hn]
    dsimp only [N, D, t]
    rw [← hline]
    ring
  have hy : y = (b*D + a*t)/N + v := by
    rw [← sub_eq_iff_eq_add, eq_div_iff hn]
    dsimp only [N, D, t]
    rw [← hline]
    ring
  constructor
  · rw [hx]
    exact G.add_mem (G.div_mem (G.sub_mem (hFG (F.mul_mem ha hD))
      (G.mul_mem (hFG hb) ht)) (hFG hN)) (hFG hu)
  · rw [hy]
    exact G.add_mem (G.div_mem (G.add_mem (hFG (F.mul_mem hb hD))
      (G.mul_mem (hFG ha) ht)) (hFG hN)) (hFG hv)

theorem line_circle (F : IntermediateField ℚ ℝ) [FiniteDimensional ℚ F]
    (n : P) (c : ℝ) (a b : P) (hn : Over F n) (hc : c ∈ F) (ha : Over F a) (hb : Over F b)
    (hne : n.1 ≠ 0 ∨ n.2 ≠ 0) :
    ∃ E : IntermediateField ℚ ℝ, F ≤ E ∧ FiniteDimensional ℚ E ∧
      Module.finrank ℚ E ≤ 2 * Module.finrank ℚ F ∧
      ∀ x : P, dot n x = c → x ∈ circle a b → Over E x := by
  have hr : sq a b ∈ F :=
    F.add_mem (F.pow_mem (F.sub_mem hb.1 ha.1) 2) (F.pow_mem (F.sub_mem hb.2 ha.2) 2)
  obtain ⟨E, hE, hfin, hdeg, hall⟩ :=
    line_circle_coords hn.1 hn.2 hc ha.1 ha.2 hr hne
  exact ⟨E, hE, hfin, hdeg, fun x => hall x.1 x.2⟩


private theorem normal_over {F : IntermediateField ℚ ℝ} {a b : P}
    (ha : Over F a) (hb : Over F b) : Over F (normal a b) :=
  ⟨F.sub_mem hb.2 ha.2, F.sub_mem ha.1 hb.1⟩

private theorem dot_mem {F : IntermediateField ℚ ℝ} {a b : P}
    (ha : Over F a) (hb : Over F b) : dot a b ∈ F :=
  F.add_mem (F.mul_mem ha.1 hb.1) (F.mul_mem ha.2 hb.2)

private theorem sq_mem {F : IntermediateField ℚ ℝ} {a b : P}
    (ha : Over F a) (hb : Over F b) : sq a b ∈ F :=
  F.add_mem (F.pow_mem (F.sub_mem hb.1 ha.1) 2) (F.pow_mem (F.sub_mem hb.2 ha.2) 2)

/-- Cramer's rule for two lines with independent normals. -/
private theorem lines_over {F : IntermediateField ℚ ℝ} {n m a c x : P}
    (hn : Over F n) (hm : Over F m) (ha : Over F a) (hc : Over F c)
    (hne : n.1*m.2 ≠ n.2*m.1)
    (hx : dot n x = dot n a) (hy : dot m x = dot m c) : Over F x := by
  have hd := sub_ne_zero.mpr hne
  have hD := F.sub_mem (F.mul_mem hn.1 hm.2) (F.mul_mem hn.2 hm.1)
  have hr := dot_mem hn ha
  have hs := dot_mem hm hc
  constructor
  · have e : x.1 = (dot n a * m.2 - dot m c * n.2) / (n.1*m.2 - n.2*m.1) := by
      rw [eq_div_iff hd, ← hx, ← hy]
      unfold dot
      ring
    rw [e]
    exact F.div_mem (F.sub_mem (F.mul_mem hr hm.2) (F.mul_mem hs hn.2)) hD
  · have e : x.2 = (dot m c * n.1 - dot n a * m.1) / (n.1*m.2 - n.2*m.1) := by
      rw [eq_div_iff hd, ← hx, ← hy]
      unfold dot
      ring
    rw [e]
    exact F.div_mem (F.sub_mem (F.mul_mem hs hn.1) (F.mul_mem hr hm.1)) hD

/-- One extension works simultaneously for every intersection returned by a step. -/
private theorem draw_degree {S D : Set P} (r : Draw S D)
    (F : IntermediateField ℚ ℝ) [FiniteDimensional ℚ F] (hs : ∀ x ∈ S, Over F x) :
    ∃ E : IntermediateField ℚ ℝ, F ≤ E ∧ FiniteDimensional ℚ E ∧
      Module.finrank ℚ E ≤ 2 * Module.finrank ℚ F ∧ ∀ x ∈ D, Over E x := by
  cases r with
  | @ll a b c d ha hb hc hd hn =>
    refine ⟨F, le_rfl, inferInstance, by omega, ?_⟩
    intro x hx
    exact lines_over (normal_over (hs a ha) (hs b hb)) (normal_over (hs c hc) (hs d hd))
      (hs a ha) (hs c hc) hn hx.1 hx.2
  | @lc a b c d ha hb hc hd hn =>
    have hab := normal_over (hs a ha) (hs b hb)
    have hne : (normal a b).1 ≠ 0 ∨ (normal a b).2 ≠ 0 := by
      by_contra! h
      exact hn (Prod.ext (sub_eq_zero.mp h.2) (sub_eq_zero.mp h.1).symm)
    obtain ⟨E, hle, hfin, hdeg, hxy⟩ :=
      line_circle F _ _ c d hab (dot_mem hab (hs a ha)) (hs c hc) (hs d hd) hne
    exact ⟨E, hle, hfin, hdeg, fun x hx => hxy x hx.1 hx.2⟩
  | @cc a b c d ha hb hc hd hn =>
    -- Subtract the two circle equations to get their radical axis.
    -- The field calculation by subtraction and division by two adapts
    -- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-393600.lean#L328-L352 (via LTS Wiki)
    have htwo : (2 : ℝ) ∈ F := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num]
      exact F.add_mem F.one_mem F.one_mem
    let n : P := (c.1 - a.1, c.2 - a.2)
    let k := (sq a b - sq c d - dot a a + dot c c) / 2
    have A := hs a ha
    have C := hs c hc
    have hor : Over F n := ⟨F.sub_mem C.1 A.1, F.sub_mem C.2 A.2⟩
    have hk : k ∈ F := F.div_mem (F.add_mem
      (F.sub_mem (F.sub_mem (sq_mem A (hs b hb)) (sq_mem C (hs d hd))) (dot_mem A A))
      (dot_mem C C)) htwo
    have hne : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
      by_contra! h
      exact hn (Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)
    obtain ⟨E, hle, hfin, hdeg, hxy⟩ := line_circle F n k a b hor hk A (hs b hb) hne
    refine ⟨E, hle, hfin, hdeg, ?_⟩
    intro x hx
    refine hxy x ?_ hx.1
    have h1 : sq a x = sq a b := hx.1
    have h2 : sq c x = sq c d := hx.2
    dsimp only [k, n, dot]
    rw [← h1, ← h2]
    unfold sq
    ring

theorem build_degree {m : ℕ} {S : Set P} (h : Build m S) :
    ∃ F : IntermediateField ℚ ℝ, FiniteDimensional ℚ F ∧ Module.finrank ℚ F ≤ 2^m ∧
      ∀ x ∈ S, Over F x := by
  induction h with
  | start =>
    refine ⟨⊥, inferInstance, by simp [IntermediateField.finrank_bot], ?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h1
    · exact ⟨zero_mem _, zero_mem _⟩
    · rw [Set.mem_singleton_iff.mp h1]
      exact ⟨one_mem _, zero_mem _⟩
  | @step m S D h r _ ih =>
    obtain ⟨F, hfin, hdeg, hs⟩ := ih
    obtain ⟨E, hle, hfin', hdeg', hd⟩ := draw_degree r F hs
    refine ⟨E, hfin', hdeg'.trans ?_, ?_⟩
    · rw [pow_succ', Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
      exact hdeg
    · intro x hx
      rcases hx with hx | hx
      · exact ⟨hle (hs x hx).1, hle (hs x hx).2⟩
      · exact hd x hx

private theorem draw_mono {S T D : Set P} (h : S ⊆ T) (r : Draw S D) : Draw T D := by
  cases r with
  | ll ha hb hc hd hn => exact Draw.ll (h ha) (h hb) (h hc) (h hd) hn
  | lc ha hb hc hd hn => exact Draw.lc (h ha) (h hb) (h hc) (h hd) hn
  | cc ha hb hc hd hn => exact Draw.cc (h ha) (h hb) (h hc) (h hd) hn

private theorem build_draw {m : ℕ} {S D : Set P} (h : Build m S) (r : Draw S D) :
    ∃ n, Build n (S ∪ D) := by
  by_cases g : D ⊆ S
  · rw [Set.union_eq_self_of_subset_right g]
    exact ⟨m, h⟩
  · exact ⟨m+1, Build.step h r g⟩

private theorem build_join {m n : ℕ} {S T : Set P} (hs : Build m S) (ht : Build n T) :
    ∃ k, Build k (S ∪ T) := by
  have hseed : {axis 0, axis 1} ⊆ S := by
    induction hs with
    | start => exact Set.Subset.rfl
    | step _ _ _ ih => exact ih.trans Set.subset_union_left
  induction ht with
  | start =>
    rw [Set.union_eq_self_of_subset_right hseed]
    exact ⟨m, hs⟩
  | step _ r _ ih =>
    obtain ⟨k, hk⟩ := ih
    rw [← Set.union_assoc]
    exact build_draw hk (draw_mono Set.subset_union_right r)

private theorem can_draw {a b c d x : P} {D : Set P}
    (ha : Can a) (hb : Can b) (hc : Can c) (hd : Can d)
    (r : ∀ S : Set P, a ∈ S → b ∈ S → c ∈ S → d ∈ S → Draw S D)
    (hx : x ∈ D) : Can x := by
  obtain ⟨_, A, hA, ha⟩ := ha
  obtain ⟨_, B, hB, hb⟩ := hb
  obtain ⟨_, C, hC, hc⟩ := hc
  obtain ⟨_, E, hE, hd⟩ := hd
  obtain ⟨_, hAB⟩ := build_join hA hB
  obtain ⟨_, hCE⟩ := build_join hC hE
  obtain ⟨_, h⟩ := build_join hAB hCE
  obtain ⟨k, hk⟩ := build_draw h (r _ (.inl (.inl ha)) (.inl (.inr hb))
    (.inr (.inl hc)) (.inr (.inr hd)))
  exact ⟨k, _, hk, .inr hx⟩

theorem can0 : Can (axis 0) := ⟨0, _, Build.start, by simp⟩
theorem can1 : Can (axis 1) := ⟨0, _, Build.start, by simp⟩

theorem ll {a b c d x : P} (ha : Can a) (hb : Can b) (hc : Can c) (hd : Can d)
    (hn : (normal a b).1 * (normal c d).2 ≠ (normal a b).2 * (normal c d).1)
    (hx : dot (normal a b) x = dot (normal a b) a)
    (hy : dot (normal c d) x = dot (normal c d) c) : Can x :=
  can_draw ha hb hc hd (fun _ u v w z => Draw.ll u v w z hn) ⟨hx, hy⟩

theorem lc {a b c d x : P} (ha : Can a) (hb : Can b) (hc : Can c) (hd : Can d)
    (hn : a ≠ b) (hx : dot (normal a b) x = dot (normal a b) a)
    (hy : sq c x = sq c d) : Can x :=
  can_draw ha hb hc hd (fun _ u v w z => Draw.lc u v w z hn) ⟨hx, hy⟩

theorem cc {a b c d x : P} (ha : Can a) (hb : Can b) (hc : Can c) (hd : Can d)
    (hn : a ≠ c) (hx : sq a x = sq a b) (hy : sq c x = sq c d) : Can x :=
  can_draw ha hb hc hd (fun _ u v w z => Draw.cc u v w z hn) ⟨hx, hy⟩

/-- Intersect the circles on the segment from −1 to r, using either sign of √3. -/
private theorem apex {r t : ℝ} (hr : 0 < r) (hc : Can (axis r)) (ht : t^2 = 3) :
    Can ((r-1)/2, (r+1)*t/2) := by
  have hn : Can (axis (-1)) :=
    lc can0 can1 can0 can1 (by simp [axis]) (by norm_num [axis,dot,normal]) (by norm_num [axis,sq])
  apply cc hn hc hc hn
  · intro h
    have e : -1 = r := congrArg Prod.fst h
    linarith
  · simp only [sq, axis, sub_zero, div_pow, mul_pow, ht]
    ring
  · simp only [sq, axis, sub_zero, div_pow, mul_pow, ht]
    ring

/-- Construct the midpoint of −1 and r. The case r = 1 gives the vertical axis.
The semicircle on the segment cuts the vertical axis at heights ±√r. -/
theorem can_sqrt {r : ℝ} (hr : 0 < r) (hc : Can (axis r)) : Can (axis (Real.sqrt r)) := by
  let t := Real.sqrt 3
  have tp : 0 < t := by unfold t; positivity
  have et : t^2 = 3 := Real.sq_sqrt (by norm_num)
  have en : (-t)^2 = 3 := by rw [neg_sq,et]
  have mid : Can (axis ((r-1)/2)) := by
    apply ll can0 can1 (apex hr hc et) (apex hr hc en)
    · simp only [axis,normal]
      nlinarith [mul_pos hr tp]
    · simp [axis,dot,normal]
    · simp [axis,dot,normal]
  have v (s : ℝ) (hs : s^2 = 3) : Can (0,s) := by
    convert apex zero_lt_one can1 hs using 1
    ext <;> norm_num
  have y : Can (0, Real.sqrt r) := by
    apply lc (v t et) (v (-t) en) mid hc
    · exact fun e => (ne_of_gt tp) (by have h : t = -t := congrArg Prod.snd e; linarith)
    · simp [dot, normal]
    · simp [sq, axis, Real.sq_sqrt hr.le]
      ring
  exact lc can0 can1 can0 y (by simp [axis]) (by simp [axis,dot,normal]) (by simp [sq,axis])

theorem tower_pos (k : ℕ) : 0 < tower k := by
  induction k with
  | zero => norm_num [tower]
  | succ k ih => exact Real.sqrt_pos.2 ih

theorem can_tower (k : ℕ) : Can (axis (tower k)) := by
  induction k with
  | zero =>
    exact lc can0 can1 can1 can0 (by simp [axis]) (by norm_num [axis, tower, dot, normal])
      (by norm_num [axis, tower, sq])
  | succ k ih => exact can_sqrt (tower_pos k) ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-301500.lean#L65-L96 (via LTS Wiki)
private lemma X_pow_sub_two_irreducible_int {M : ℕ} (hM : 1 ≤ M) :
    Irreducible ((Polynomial.X : Polynomial ℤ) ^ M - Polynomial.C 2) := by
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)]
    exact Int.prime_two
  have hdeg := Polynomial.degree_X_pow_sub_C (show 0 < M from hM) (2 : ℤ)
  have hmonic := Polynomial.monic_X_pow_sub_C (2 : ℤ) (show M ≠ 0 by omega)
  apply Polynomial.irreducible_of_eisenstein_criterion hP
  · rw [hmonic.leadingCoeff]
    intro h1
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨k, hk⟩ := h1
    omega
  · intro k hk
    rw [hdeg] at hk
    have hkM : k < M := by exact_mod_cast hk
    rw [Ideal.mem_span_singleton, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs with h1 h2
    · omega
    · omega
    · exact ⟨-1, by ring⟩
    · exact ⟨0, by ring⟩
  · rw [hdeg]
    exact_mod_cast hM
  · intro hmem
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C] at hmem
    have hM0 : 0 ≠ M := by omega
    simp [hM0] at hmem
    rw [pow_two, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at hmem
    obtain ⟨k, hk⟩ := hmem
    omega
  · exact hmonic.isPrimitive

open Polynomial in
theorem degree_cost {k : ℕ} {r : ℝ} (h : r^(2^k)=2) (F : IntermediateField ℚ ℝ)
    [FiniteDimensional ℚ F] (hr : r ∈ F) : 2^k ≤ Module.finrank ℚ F := by
  have hk : 0 < (2 : ℕ) ^ k := by positivity
  have hirr : Irreducible ((X : Polynomial ℚ) ^ (2^k) - C 2) := by
    have hm := monic_X_pow_sub_C (2 : ℤ) hk.ne'
    have hi := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
      (X_pow_sub_two_irreducible_int hk)
    simpa [map_ofNat] using hi
  let x : F := ⟨r, hr⟩
  have hx : x^(2^k) = 2 := by
    apply Subtype.ext
    change F.val (x^(2^k)) = F.val (2 : F)
    rw [map_pow, map_ofNat]
    exact h
  have he : aeval x ((X : Polynomial ℚ) ^ (2^k) - C 2) = 0 := by simp [hx]
  have hb := minpoly.natDegree_le (A := ℚ) x
  rw [← minpoly.eq_of_irreducible_of_monic hirr he (monic_X_pow_sub_C _ hk.ne'),
    natDegree_X_pow_sub_C] at hb
  exact hb

private theorem exact_size (p : List Op) (k : ℕ) :
    (compile p k).length = p.length + k + 11 ∧
    tokens (compile p k) = tokens (p.map Gate.plain) + 3*k + 70 := by
  constructor
  · simp [compile,block]
    omega
  · simp [compile,tokens,block,weight]
    omega

/-- Backwards references preserve integrality at every slot in the source. -/
private theorem integral (p : List Op) :
    0 < (source p).size ∧ ∀ i, ∃ z : ℤ, (source p).read i = (z : ℝ) := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨by decide, fun _ => ⟨1, (Int.cast_one).symm⟩⟩
  | append_singleton p a ih =>
    have e : source (p ++ [a]) = step (source p) (.plain a) := by
      simp [source,run]
    rw [e]
    refine ⟨by cases a <;> simp [step,push], ?_⟩
    rintro (_|i)
    · cases a with
      | one => exact ⟨1, (Int.cast_one).symm⟩
      | add i j =>
        obtain ⟨x,hx⟩ := ih.2 i
        obtain ⟨y,hy⟩ := ih.2 j
        exact ⟨x+y, by simp [step,push,hx,hy]⟩
      | sub i j =>
        obtain ⟨x,hx⟩ := ih.2 i
        obtain ⟨y,hy⟩ := ih.2 j
        exact ⟨x-y, by simp [step,push,hx,hy]⟩
      | mul i j =>
        obtain ⟨x,hx⟩ := ih.2 i
        obtain ⟨y,hy⟩ := ih.2 j
        exact ⟨x*y, by simp [step,push,hx,hy]⟩
    · cases a <;> exact ih.2 i

private theorem read_block (s : State) (hv : s.valid) (hs : 0 < s.size)
    (hz : ∃ z : ℤ, s.read 0 = (z : ℝ)) :
    let r := block.foldl step s
    r.valid ∧ 2 ≤ r.size ∧ r.read 0 = 2 ∧ r.read 1 = if 0 < s.read 0 then 0 else 1 := by
  let y := 1 - (s.read 0 + s.read 0)
  have h : (0 < s.read 0 ∧ y < 0) ∨ (s.read 0 ≤ 0 ∧ 0 < y) := by
    by_cases h : 0 < s.read 0
    · obtain ⟨z,hz⟩ := hz
      have hp : (0 : ℤ) < z := by exact_mod_cast (hz ▸ h : (0 : ℝ) < ↑z)
      have hb : (1 : ℝ) ≤ z := by exact_mod_cast (show (1 : ℤ) ≤ z by omega)
      exact Or.inl ⟨h, by dsimp [y]; linarith⟩
    · exact Or.inr ⟨le_of_not_gt h, by dsimp [y]; linarith⟩
  have hn : Real.sqrt (y*y) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (mul_self_pos.mpr (by rcases h with h | h <;> linarith)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Real.sqrt ((1 - (s.read 0 + s.read 0)) * (1 - (s.read 0 + s.read 0))) ≠ 0 at hn
    simp only [block,List.foldl_cons,List.foldl_nil,step,push]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv,trivial⟩,by omega⟩,by omega⟩,by omega⟩,
      ⟨by omega,mul_self_nonneg _⟩⟩,⟨by omega,by omega,hn⟩⟩,by omega⟩,by omega⟩,
        ⟨by omega,by omega,by change (1:ℝ) + 1 ≠ 0; norm_num⟩⟩,by omega⟩
  · change 2 ≤ s.size + 10
    omega
  · change (1 : ℝ) + 1 = 2
    norm_num
  · change (y / Real.sqrt (y*y) + 1) / (1+1) = _
    rw [← pow_two, Real.sqrt_sq_eq_abs]
    rcases h with ⟨hp,hn⟩ | ⟨hp,hn⟩
    · rw [if_pos hp, abs_of_neg hn, div_neg_eq_neg_div, div_self hn.ne]
      norm_num
    · rw [if_neg hp.not_gt, abs_of_pos hn, div_self hn.ne']
      norm_num

private def roots (s : State) (k : ℕ) : State :=
  (List.replicate k (Gate.root 0)).foldl step s

-- Adapt the repeated-gate induction to preserve a delayed register.
-- Source: https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/CircuitLowerBounds/Helpers/Count.lean#L62-L68 (via LTS Wiki)
private theorem roots_spec (s : State) (hv : s.valid) (hs : 2 ≤ s.size)
    (he : s.read 0 = 2) (k : ℕ) :
    (roots s k).valid ∧ k+1 < (roots s k).size ∧
    (roots s k).read 0 = tower k ∧ (roots s k).read (k+1) = s.read 1 := by
  induction k with
  | zero => exact ⟨hv,hs,he,rfl⟩
  | succ k ih =>
    have eq : roots s (k+1) = step (roots s k) (.root 0) := by
      simp [roots,List.replicate_succ',List.foldl_append]
    rw [eq]
    obtain ⟨hv',hs',he',hb⟩ := ih
    have h0 : 0 < (roots s k).size := by omega
    have hnon : 0 ≤ (roots s k).read 0 := he'.symm ▸ (tower_pos k).le
    exact ⟨⟨hv',h0,hnon⟩, Nat.succ_lt_succ hs', congrArg Real.sqrt he', hb⟩

private theorem eval_compile (p : List Op) (k : ℕ) (hv : (source p).valid) :
    (run (compile p k)).valid ∧
    (run (compile p k)).read 0 = if 0 < (source p).read 0 then 0 else tower k := by
  obtain ⟨hs,hint⟩ := integral p
  obtain ⟨hb,hn,ht,ha⟩ := read_block (source p) hv hs (hint 0)
  let b := block.foldl step (source p)
  have eq : run (compile p k) = step (roots b k) (.plain (.mul 0 (k+1))) := by
    simp only [compile, run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  obtain ⟨h1,h2,h3,h4⟩ := roots_spec b hb hn ht k
  rw [eq]
  refine ⟨⟨h1,by omega,h2⟩, ?_⟩
  change (roots b k).read 0 * (roots b k).read (k+1) = _
  rw [h3,h4,show b.read 1 = _ from ha]
  split <;> simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/proofs/mo-508855.lean#L477-L478 (via LTS Wiki)
private theorem tower_power (k : ℕ) : (tower k)^(2^k) = 2 := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    rw [tower,pow_succ, mul_comm _ 2, pow_mul, Real.sq_sqrt (tower_pos k).le, ih]

private theorem long_tower (k m : ℕ) (hm : cost (tower k) m) : k ≤ m := by
  obtain ⟨S,hb,hs⟩ := hm
  obtain ⟨F,hf,hfin,hmem⟩ := build_degree hb
  let _ := hf
  have hr : tower k ∈ F := (hmem _ hs).1
  have h := (degree_cost (tower_power k) F hr).trans hfin
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end

end OMA.S_mo_507462

open OMA.S_mo_507462

theorem OMA.solution : type_of% @OMA.S_mo_507462.main := by
  refine ⟨exact_size, ?_, fun k => ⟨can_tower k,long_tower k⟩⟩
  intro p k hv hk
  obtain ⟨hv',he⟩ := eval_compile p k hv
  refine ⟨hv', ?_⟩
  rw [he]
  by_cases h : 0 < (source p).read 0
  · rw [if_pos h]
    have h0 : cost 0 0 := ⟨_, Build.start, Or.inl rfl⟩
    exact ⟨can0, ⟨fun _ => h, fun _ => ⟨0,hk,h0⟩⟩,
      fun _ => ⟨rfl,h0⟩, fun h' => (h.not_ge h').elim⟩
  · rw [if_neg h]
    refine ⟨can_tower k, ⟨?_, fun h' => (h h').elim⟩, fun h' => (h h').elim,
      fun _ => ⟨rfl,long_tower k⟩⟩
    rintro ⟨m,hm,hc⟩
    exact (hm.not_ge (long_tower k m hc)).elim

