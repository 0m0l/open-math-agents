import OMAReductions.R_oeis_a269361_R1

-- Reduction oeis-a269361.R1.H2.R1 of step oeis-a269361.R1.H2
-- Credit: @IvanTrendafilov

/-!
# Two-sided constraints at a record odd part

Write m(x) for the least positive y with x*y fibbinary. When w occurs,
so does m(w), even though it need not be the term right after w.
Suppose the odd parts of three consecutive terms are x,y,z, with z
strictly larger than both x and y. Every neighbor of x up to y and
every neighbor of y up to z must have been visited. Both lists are
important, since adjacency alone does not force any returns.

H1 asks for two explicit minima. H2 is a static test on triples with
two fibbinary products. It allows a bounded number of iterations of m,
and the two infinite target families of H1 in addition to small values.
Both hypotheses are about binary arithmetic only. Their sufficiency
uses the fixed-multiplier recurrence observation of desk note #1876014,
and is related to the one-sided test for A269363 in PR #294231.
-/

namespace OMA.R_oeis_a269361_R1_H2_R1
open OMA.S_oeis_a269361

/-- Two families which descend to a fibbinary number in at most two steps. -/
def H1 : Prop :=
  let m := fun x : ℕ => sInf {y : ℕ | 0 < y ∧ IsFibbinary (x*y)}
  ∀ k : ℕ, 2 ≤ k →
    let B := 4^k
    m (3*B+1) = (4*B-1)/3 ∧ IsFibbinary ((4*B-1)/3) ∧ m (6*B+1) = 3*B+1

/-- At each possible rise to a new odd-part record, a member of one
of the two forced lists reaches a small value or an explicit family. -/
def H2 : Prop :=
  let m := fun x : ℕ => sInf {y : ℕ | 0 < y ∧ IsFibbinary (x*y)}
  ∃ D : ℕ, ∀ x y z : ℕ, x%4=1 → y%4=1 → z%4=1 →
    IsFibbinary (x*y) → IsFibbinary (y*z) → x < z → y < z →
    ∃ w : ℕ, 0 < w ∧ ((w ≤ y ∧ IsFibbinary (x*w)) ∨ (w ≤ z ∧ IsFibbinary (y*w))) ∧
      ∃ j ≤ D, (m^[j]) w ≤ D ∨ ∃ k : ℕ, 2 ≤ k ∧
        ((m^[j]) w = 3*4^k+1 ∨ (m^[j]) w = 6*4^k+1)

/-- Every legal choice up to the actual choice occurs somewhere. -/
theorem forced (n w : ℕ) (hw : 0 < w) (hf : IsFibbinary (a (n+1)*w))
    (le : w ≤ a (n+2)) : ∃ i : ℕ, a (i+1) = w := by
  by_cases used : w ∈ terms n
  · exact FibGraph.prior n used
  have sm : a (n+2) ≤ w := Nat.sInf_le
    (s := {z : ℕ | 0 < z ∧ z ∉ terms n ∧ IsFibbinary (a (n+1)*z)}) ⟨hw,used,hf⟩
  exact ⟨n+1,le_antisymm sm le⟩

private theorem propagate_back (n : ℕ)
    (often : ∀ B : ℕ, ∃ t e : ℕ, B ≤ t ∧ a (t+1) = 2^e*a (n+1)) :
    OMA.R_oeis_a269361_R1.H2 := by
  induction n with
  | zero =>
    intro B
    obtain ⟨t,e,l,h⟩ := often B
    exact ⟨t,e,l,by simpa only [show a (0+1) = 1 from rfl, mul_one] using h⟩
  | succ n ih =>
    apply ih
    apply FibGraph.recurrentNeighbor (x := a (n+2)) (y := a (n+1)) often
    exact ⟨FibGraph.curPos n, by rw [mul_comm]; exact (FibGraph.nextSpec _ (FibGraph.curPos n)).2.2⟩

/-- Under failure of recurrence, every fixed positive multiplier has
only boundedly many compatible values in the image. -/
private theorem bounded_one (no : ¬ OMA.R_oeis_a269361_R1.H2) (c : ℕ) (hc : 0 < c) :
    ∃ B : ℕ, ∀ n : ℕ, IsFibbinary (a (n+1)*c) → a (n+1) ≤ B := by
  by_contra! h
  have hit (e : ℕ) : ∃ t : ℕ, a (t+1) = 2^e*c := by
    let y := 2^e*c
    have inj : Function.Injective (fun t => a (t+1)) := FibGraph.curInjective
    obtain ⟨B,hB⟩ := ((Set.finite_Iic y).preimage inj.injOn).bddAbove
    obtain ⟨n,edge,large⟩ := h (terms B).sum
    have ok : IsFibbinary (a (n+1)*y) := by
      rw [show a (n+1)*y = 2^e*(a (n+1)*c) by unfold y; ring,FibGraph.fibShift]
      exact edge
    by_cases small : y ≤ a (n+2)
    · exact forced n y (by unfold y; positivity) ok small
    have nb := hB (show n+1 ∈ (fun t => a (t+1)) ⁻¹' Set.Iic y from le_of_not_ge small)
    exact (not_lt_of_ge (List.le_sum_of_mem (FibGraph.history n B (by omega))) large).elim
  have often : ∀ B : ℕ, ∃ t e : ℕ, B ≤ t ∧ a (t+1) = 2^e*c := by
    intro B
    let e := (terms B).sum
    obtain ⟨t,eq⟩ := hit e
    refine ⟨t,e,?_,eq⟩
    by_contra! sm
    have le : a (t+1) ≤ e := List.le_sum_of_mem (FibGraph.history t B sm.le)
    exact (not_lt_of_ge le) (eq.symm ▸ (Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ hc)))
  obtain ⟨n,hf,_⟩ := h 0
  apply no
  apply propagate_back n
  exact FibGraph.recurrentNeighbor (x := c) (y := a (n+1)) often
    ⟨FibGraph.curPos n,by rwa [mul_comm]⟩

theorem bounded (no : ¬ OMA.R_oeis_a269361_R1.H2) (K : ℕ) :
    ∃ B : ℕ, ∀ n c : ℕ, 0 < c → c ≤ K → IsFibbinary (a (n+1)*c) → a (n+1) ≤ B := by
  induction K with
  | zero => exact ⟨0,fun _ _ h l => by omega⟩
  | succ K ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := bounded_one no (K+1) (by omega)
    refine ⟨max B C,?_⟩
    intro n c hc le hf
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact le_max_of_le_right (hC n hf)
    · exact le_max_of_le_left (hB n c hc (by omega) hf)

/-- If all small fixed multipliers see boundedly many values, then the
same is true at any fixed number of least-neighbor iterations. -/
theorem bounded_iterates (no : ¬ OMA.R_oeis_a269361_R1.H2) (K d : ℕ) :
    let m := fun x : ℕ => sInf {y : ℕ | 0 < y ∧ IsFibbinary (x*y)}
    ∃ B : ℕ, ∀ n j : ℕ, j ≤ d → (m^[j]) (a (n+1)) ≤ K → a (n+1) ≤ B := by
  let m := fun x : ℕ => sInf {y : ℕ | 0 < y ∧ IsFibbinary (x*y)}
  induction d with
  | zero =>
    refine ⟨K,?_⟩
    intro n j hj h
    obtain rfl : j=0 := by omega
    exact h
  | succ d ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := bounded no B
    refine ⟨max C K,?_⟩
    intro n j le h
    cases j with
    | zero => exact le_max_of_le_right h
    | succ j =>
      have next : 0 < a (n+2) ∧ IsFibbinary (a (n+1)*a (n+2)) :=
        ⟨FibGraph.curPos _,(FibGraph.nextSpec _ (FibGraph.curPos n)).2.2⟩
      have spec : 0 < m (a (n+1)) ∧ IsFibbinary (a (n+1)*m (a (n+1))) :=
        Nat.sInf_mem (s := {w : ℕ | 0 < w ∧ IsFibbinary (a (n+1)*w)}) ⟨_,next⟩
      have least : m (a (n+1)) ≤ a (n+2) :=
        Nat.sInf_le (s := {w : ℕ | 0 < w ∧ IsFibbinary (a (n+1)*w)}) next
      obtain ⟨t,eq⟩ := forced n _ spec.1 spec.2 least
      refine le_max_of_le_left (hC n _ spec.1 ?_ spec.2)
      rw [← eq]
      apply hB t j (by omega)
      rw [eq]
      exact h

private theorem target (small : H1) (w D : ℕ)
    (test : let m := fun x : ℕ => sInf {y : ℕ | 0 < y ∧ IsFibbinary (x*y)}
            ∃ j ≤ D, (m^[j]) w ≤ D ∨ ∃ k : ℕ, 2 ≤ k ∧
              ((m^[j]) w = 3*4^k+1 ∨ (m^[j]) w = 6*4^k+1)) :
    let m := fun x : ℕ => sInf {y : ℕ | 0 < y ∧ IsFibbinary (x*y)}
    ∃ j ≤ D+3, (m^[j]) w ≤ D+1 := by
  let m := fun x : ℕ => sInf {y : ℕ | 0 < y ∧ IsFibbinary (x*y)}
  obtain ⟨j,hj,h|⟨k,hk,h⟩⟩ := test
  · exact ⟨j,by omega,h.trans (Nat.le_succ _)⟩
  have same := small k hk
  let B := 4^k
  have core : m (m (3*B+1)) ≤ 1 := by
    have eq : m (3*B+1) = (4*B-1)/3 := same.1
    rw [eq]
    exact Nat.sInf_le (s := {y : ℕ | 0 < y ∧ IsFibbinary ((4*B-1)/3*y)})
      ⟨by decide,by rw [mul_one]; exact same.2.1⟩
  rcases h with l | r
  · refine ⟨2+j,by omega,?_⟩
    rw [Function.iterate_add_apply,l]
    exact core.trans (by omega)
  · refine ⟨3+j,by omega,?_⟩
    rw [Function.iterate_add_apply,r]
    change m (m (m (6*B+1))) ≤ D+1
    rw [show m (6*B+1) = 3*B+1 from same.2.2]
    exact core.trans (by omega)

private theorem part_le {x : ℕ} (h : 0 < x) : oddPart x ≤ x := by
  obtain ⟨j,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd h.ne'
  rw [FibGraph.oddPartSplit j hu]
  exact Nat.le_mul_of_pos_left _ (by positivity)

private theorem strip {x w : ℕ} (h : 0 < x) :
    IsFibbinary (oddPart x*w) ↔ IsFibbinary (x*w) := by
  obtain ⟨j,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd h.ne'
  rw [FibGraph.oddPartSplit j hu,mul_assoc,FibGraph.fibShift]

private theorem pair (n : ℕ) : IsFibbinary (oddPart (a (n+1))*oddPart (a (n+2))) := by
  apply (strip (FibGraph.curPos n)).mpr
  rw [mul_comm]
  apply (strip (FibGraph.curPos (n+1))).mpr
  rw [mul_comm]
  exact (FibGraph.nextSpec _ (FibGraph.curPos n)).2.2

/-- A new odd-part record forces the occurrence of some member of
the test, which in turn bounds the size of that record. -/
theorem main : H1 → H2 → OMA.R_oeis_a269361_R1.H2 := by
  intro small test
  by_contra no
  obtain ⟨D,hD⟩ := test
  obtain ⟨B,hB⟩ := bounded_iterates no (D+1) (D+3)
  obtain ⟨C,hC⟩ := bounded no B
  obtain ⟨E,hE⟩ := bounded no C
  obtain ⟨G,hG⟩ := bounded no (max C E)
  let c (t : ℕ) := oddPart (a (t+1))
  have pos (t : ℕ) : 0 < a (t+1) := FibGraph.curPos t
  have bound (n : ℕ) (l : c n < c (n+2)) (r : c (n+1) < c (n+2)) :
      c (n+2) ≤ G := by
    obtain ⟨w,hw,edge,hit⟩ := hD (c n) (c (n+1)) (c (n+2)) (FibGraph.inClass n)
      (FibGraph.inClass (n+1)) (FibGraph.inClass (n+2)) (pair n) (pair (n+1)) l r
    obtain ⟨j,hj,h⟩ := target small w D hit
    have force (i : ℕ) (le : w ≤ c (i+1)) (hf : IsFibbinary (c i*w)) : a (i+1) ≤ C := by
      have prod := (strip (pos i)).mp hf
      obtain ⟨t,eq⟩ := forced i w hw prod (le.trans (part_le (pos (i+1))))
      apply hC i w hw _ prod
      rw [← eq]
      apply hB t j hj
      rwa [eq]
    have prev : a (n+2) ≤ max C E := by
      rcases edge with ⟨le,hf⟩|⟨le,hf⟩
      · refine le_max_of_le_right (hE (n+1) _ (pos n) (force n le hf) ?_)
        rw [mul_comm]
        exact (FibGraph.nextSpec _ (FibGraph.curPos n)).2.2
      · exact le_max_of_le_left (force (n+1) le hf)
    refine (part_le (pos (n+2))).trans (hG (n+2) _ (pos (n+1)) prev ?_)
    rw [mul_comm]
    exact (FibGraph.nextSpec _ (FibGraph.curPos (n+1))).2.2
  let M := max (max (c 0) (c 1)) G
  have caps (n : ℕ) : c n ≤ M ∧ c (n+1) ≤ M := by
    induction n with
    | zero => exact ⟨le_max_of_le_left (le_max_left _ _),le_max_of_le_left (le_max_right _ _)⟩
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      change c (n+2) ≤ M
      by_cases up : c n < c (n+2) ∧ c (n+1) < c (n+2)
      · exact le_max_of_le_right (bound n up.1 up.2)
      · omega
  obtain ⟨N,hN⟩ := bounded no M
  have all (n : ℕ) : a (n+2) ≤ N := by
    have hc : c n % 4 = 1 := FibGraph.inClass n
    apply hN (n+1) (c n) (by omega) (caps n).1
    rw [mul_comm]
    exact (strip (pos n)).mpr (FibGraph.nextSpec _ (FibGraph.curPos n)).2.2
  have inj : Function.Injective (fun t => a (t+1)) := FibGraph.curInjective
  obtain ⟨L,hL⟩ := ((Set.finite_Iic N).preimage inj.injOn).bddAbove
  exact Nat.not_succ_le_self L (hL (show L+1 ∈ (fun t => a (t+1)) ⁻¹' Set.Iic N from all L))

end OMA.R_oeis_a269361_R1_H2_R1
