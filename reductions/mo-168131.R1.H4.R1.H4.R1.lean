import OMAReductions.R_mo_168131_R1_H4_R1

open Finset Polynomial
open scoped BigOperators

namespace OMA.R_mo_168131_R1_H4_R1_H4_R1

private theorem fullDegree (simple :
  ∀ (n l j : ℕ) (x w : ℕ → ℝ) (b : ℝ) (R : ℝ[X]),
      l ≤ n → StrictMono x → (∀ k < n, 0 < w k) → 0 < b → b < 1 →
      R.natDegree + 1 < j →
      (∀ Q : ℝ[X], Q.natDegree < j →
        (∑ k ∈ range n, ((if k < l then (1 : ℝ) else 0) - b) *
          w k * R.eval (x k) * Q.eval (x k)) = 0) →
      ∀ k < n, R.eval (x k) = 0) (N L J : ℕ) (x w : ℕ → ℝ) (b : ℝ)
    (hl : L ≤ N) (hx : StrictMono x) (hw : ∀ a < N, 0 < w a)
    (hb : 0 < b) (hb' : b < 1) (P : ℝ[X]) (hd : P.natDegree < J)
    (hz : P.coeff (J-1) = 0)
    (eq : ∀ Q : ℝ[X], Q.natDegree < J →
      (∑ a ∈ range N, ((if a < L then (1 : ℝ) else 0) - b) *
        w a * P.eval (x a) * Q.eval (x a)) = 0) :
    ∀ a < N, P.eval (x a) = 0 := by
  by_cases h : P = 0
  · simp [h]
  apply simple N L J x w b P hl hx hw hb hb' _ eq
  by_contra! hle
  rw [show J-1 = P.natDegree by omega,coeff_natDegree] at hz
  exact leadingCoeff_ne_zero.mpr h hz

private theorem unique (simple :
  ∀ (n l j : ℕ) (x w : ℕ → ℝ) (b : ℝ) (R : ℝ[X]),
      l ≤ n → StrictMono x → (∀ k < n, 0 < w k) → 0 < b → b < 1 →
      R.natDegree + 1 < j →
      (∀ Q : ℝ[X], Q.natDegree < j →
        (∑ k ∈ range n, ((if k < l then (1 : ℝ) else 0) - b) *
          w k * R.eval (x k) * Q.eval (x k)) = 0) →
      ∀ k < n, R.eval (x k) = 0) (N L J : ℕ) (x w : ℕ → ℝ) (b : ℝ)
    (hl : L ≤ N) (hx : StrictMono x) (hw : ∀ a < N, 0 < w a)
    (hb : 0 < b) (hb' : b < 1) (P S : ℝ[X]) (hp : P.natDegree < J) (hs : S.natDegree < J)
    (ep : ∀ Q : ℝ[X], Q.natDegree < J →
      (∑ a ∈ range N, ((if a < L then (1 : ℝ) else 0) - b) *
        w a * P.eval (x a) * Q.eval (x a)) = 0)
    (es : ∀ Q : ℝ[X], Q.natDegree < J →
      (∑ a ∈ range N, ((if a < L then (1 : ℝ) else 0) - b) *
        w a * S.eval (x a) * Q.eval (x a)) = 0)
    (hi : ∀ A B : ℝ, (∀ a < N, A * P.eval (x a) = B * S.eval (x a)) →
      A = 0 ∧ B = 0) : False := by
  let A := S.coeff (J-1)
  let B := P.coeff (J-1)
  let R := C A * P - C B * S
  have hr : R.natDegree < J :=
    natDegree_sub_le _ _ |>.trans_lt (max_lt
      (natDegree_C_mul_le _ _ |>.trans_lt hp) (natDegree_C_mul_le _ _ |>.trans_lt hs))
  have hz : R.coeff (J-1) = 0 := by simp [R,A,B,mul_comm]
  have e := fullDegree simple N L J x w b hl hx hw hb hb' R hr hz (by
    intro Q hQ
    refine Eq.trans ?_ (show _ = (0 : ℝ) from
      (congrArg₂ (fun u v : ℝ => A*u - B*v) (ep Q hQ) (es Q hQ)).trans (by ring))
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [R,eval_sub,eval_mul,eval_C]
    ring)
  obtain ⟨_,hB⟩ := hi A B (by
    intro a ha
    simpa [R,sub_eq_zero] using e a ha)
  have f := fullDegree simple N L J x w b hl hx hw hb hb' P hp hB ep
  exact one_ne_zero (hi 1 0 (fun a ha => by simp [f a ha])).1

/-- A nonzero eigenpolynomial for a cut between two consecutive nodes has
full degree. This gives simplicity by cancellation of leading terms. -/
def H1 : Prop :=
  ∀ (n l j : ℕ) (x w : ℕ → ℝ) (b : ℝ) (R : ℝ[X]),
    l ≤ n → StrictMono x → (∀ k < n, 0 < w k) → 0 < b → b < 1 →
    R.natDegree + 1 < j →
    (∀ Q : ℝ[X], Q.natDegree < j →
      (∑ k ∈ range n, ((if k < l then (1 : ℝ) else 0) - b) *
        w k * R.eval (x k) * Q.eval (x k)) = 0) →
    ∀ k < n, R.eval (x k) = 0

/-- Propagate the signed order of continuous, nonzero eigenvalue branches
by excluding new collisions in modulus and preserving the initial ties. -/
def H2 : Prop :=
  ∀ (m : ℕ) (v : ℝ → ℕ → ℝ),
    (∀ i < m, ContinuousOn (fun t => v t i) (Set.Icc 0 1)) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i < m, v t i ≠ 0 ∧ |v t i| ≤ 1) →
    (∀ i < m, 0 ≤ (-1 : ℝ)^i * v 0 i) →
    (∀ i k : ℕ, i < k → k < m → |v 0 k| ≤ |v 0 i|) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i k : ℕ, i < k → k < m →
      (|v t i| = |v t k| ↔ |v 0 i| = |v 0 k|)) →
    ∃ s : ℕ → ℝ, (∀ i < m, 0 ≤ s i) ∧ s 0 ≤ 1 ∧ Antitone s ∧
      ∀ i < m, v 1 i = (-1 : ℝ)^i * s i

/-- Continuous real eigenvalue branches for the common shift of the
Cauchy rates, starting with a single one and the negated smaller
spectrum. Each nonunit square has an eigenpolynomial in the discrete
concentration problem, with independent eigenvectors for distinct indices.
At the unit boundary only persistent pairs occur. -/
def H3 : Prop :=
  let M := fun n j l : ℕ =>
    let d := fun i : ℕ =>
      (∏ h ∈ (range l).erase i, ((h : ℝ)+1+(i+1)) / ((h : ℝ)-i)) *
      ∏ h ∈ Ico j n, ((h : ℝ)+1-(i+1)) / ((h : ℝ)+1+(i+1))
    (Matrix.of fun i h : Fin l => d i * (2*((i.val : ℝ)+1)) / ((i.val : ℝ)+1+(h.val+1)))
  ∀ (n j l : ℕ) (u : ℕ → ℝ), l ≤ j → j ≤ n →
    (M n j l).charpoly = ∏ i ∈ range l, (X - C (u i)) →
    ∃ v : ℝ → ℕ → ℝ, v 0 0 = 1 ∧ (∀ i < l, v 0 (i+1) = -u i) ∧
      (M (n+1) (j+1) (l+1)).charpoly =
        (∏ i ∈ range (l+1), (X - C (v 1 i))) ∧
      (∀ i < l+1, ContinuousOn (fun t => v t i) (Set.Icc 0 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i < l+1, v t i ≠ 0 ∧ |v t i| ≤ 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i k : ℕ, i < k → k < l+1 →
        (|v t i| = 1 ∧ |v t k| = 1 ↔ |v 0 i| = 1 ∧ |v 0 k| = 1)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ (N L J : ℕ) (x w : ℕ → ℝ) (R : ℕ → ℝ[X]),
          L ≤ N ∧ StrictMono x ∧ (∀ a < N, 0 < w a) ∧
          (∀ i < l+1, |v t i| < 1 → (R i).natDegree < J ∧
            ∀ Q : ℝ[X], Q.natDegree < J →
              (∑ a ∈ range N, ((if a < L then (1 : ℝ) else 0) - (v t i)^2) *
                w a * (R i).eval (x a) * Q.eval (x a)) = 0) ∧
          ∀ i k : ℕ, i < k → k < l+1 → |v t i| < 1 → |v t k| < 1 →
            ∀ A B : ℝ, (∀ a < N, A * (R i).eval (x a) = B * (R k).eval (x a)) →
              A = 0 ∧ B = 0

theorem main : H1 → H2 → H3 → OMA.R_mo_168131_R1_H4_R1.H4 := by
  intro simple order branches n j l
  let M := fun n j l : ℕ =>
    let d := fun i : ℕ =>
      (∏ h ∈ (range l).erase i, ((h : ℝ)+1+(i+1)) / ((h : ℝ)-i)) *
      ∏ h ∈ Ico j n, ((h : ℝ)+1-(i+1)) / ((h : ℝ)+1+(i+1))
    (Matrix.of fun i h : Fin l => d i * (2*((i.val : ℝ)+1)) / ((i.val : ℝ)+1+(h.val+1)))
  induction l generalizing n j with
  | zero =>
    intro _ _
    refine ⟨fun _ => 0, by simp, by simp, antitone_const, ?_⟩
    change (M n j 0).charpoly = _
    simp [Matrix.charpoly]
  | succ l ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases n with
      | zero => omega
      | succ n =>
        intro hlj hjn
        obtain ⟨s,hp,ho,hm,he⟩ := ih n j (by omega) (by omega)
        obtain ⟨v,h0,hs,h1,hc,hb,hu,hpoly⟩ :=
          branches n j l (fun i => (-1 : ℝ)^i * s i) (by omega) (by omega) he
        have unit (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i k : ℕ)
            (hi : i < k) (hk : k < l+1) (h : |v t i| = |v t k|) :
            |v t i| = 1 ∧ |v t k| = 1 := by
          obtain ⟨ne,le⟩ := hb t ht i (by omega)
          rcases le.eq_or_lt with he|hlt
          · exact ⟨he,h.symm.trans he⟩
          obtain ⟨N,L,J,x,w,R,hl,hx,hw,hR,indep⟩ := hpoly t ht
          have lt : (v t i)^2 < 1 := by
            nlinarith [sq_abs (v t i), abs_nonneg (v t i)]
          have hlt' : |v t k| < 1 := h ▸ hlt
          obtain ⟨hp,ep⟩ := hR i (by omega) hlt
          obtain ⟨hq,eq⟩ := hR k hk hlt'
          have sq : (v t k)^2 = (v t i)^2 := by rw [← sq_abs,← h,sq_abs]
          rw [sq] at eq
          exact (unique simple N L J x w ((v t i)^2) hl hx hw (sq_pos_of_ne_zero ne)
            lt (R i) (R k) hp hq ep eq (indep i k hi hk hlt hlt')).elim
        have ties (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i k : ℕ)
            (hi : i < k) (hk : k < l+1) :
            |v t i| = |v t k| ↔ |v 0 i| = |v 0 k| := by
          constructor
          · intro h
            obtain ⟨a,b⟩ := (hu t ht i k hi hk).mp (unit t ht i k hi hk h)
            exact a.trans b.symm
          · intro h
            obtain ⟨a,b⟩ := (hu t ht i k hi hk).mpr (unit 0 (by simp) i k hi hk h)
            exact a.trans b.symm
        have sg (i : ℕ) (hi : i < l+1) : 0 ≤ (-1 : ℝ)^i * v 0 i := by
          cases i with
          | zero => simp [h0]
          | succ i =>
            rw [hs i (by omega),pow_succ]
            have z : (-1 : ℝ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
            nlinarith [congrArg (fun y => y * s i) z,hp i (by omega)]
        have mag (i : ℕ) (hi : i < l) : |v 0 (i+1)| = s i := by
          rw [hs i hi,abs_neg,abs_mul,abs_neg_one_pow,one_mul,abs_of_nonneg (hp i hi)]
        have dec (i k : ℕ) (hi : i < k) (hk : k < l+1) : |v 0 k| ≤ |v 0 i| := by
          cases i with
          | zero => rw [h0,abs_one]; exact (hb 0 (by simp) k hk).2
          | succ i =>
            cases k with
            | zero => omega
            | succ k =>
              rw [mag k (by omega),mag i (by omega)]
              exact hm (by omega)
        obtain ⟨u,hp',ho',hm',eq⟩ := order (l+1) v hc hb sg dec ties
        refine ⟨u,hp',ho',hm',h1.trans ?_⟩
        exact prod_congr rfl fun i h => by rw [eq i (mem_range.mp h)]

end OMA.R_mo_168131_R1_H4_R1_H4_R1
