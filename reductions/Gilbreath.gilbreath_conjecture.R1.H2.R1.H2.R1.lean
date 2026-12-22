import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1_H2_R1

-- Reduction Gilbreath.gilbreath_conjecture.R1.H2.R1.H2.R1 of step Gilbreath.gilbreath_conjecture.R1.H2.R1.H2
-- Credit: @ProofLark
-- Builds on the diagonal formulation in ProofLark's LTS note 1892060.

namespace OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H2_R1

/- For a fixed r, read each diagonal from the edge towards the prime gaps.
   Let w j = d (r-j) (j+1) and x j = d (r+1-j) (j+1).
   Then x j = |x (j+1) - w j|. At a zero row, x 0 = d r 2.
   Both tests are necessary, and together they suffice. The first only
   needs attention if the diagonal contains a prescribed block of zeros.
   The spacing theorem bounds how often this first test can fail. -/

/-- At the middle cut, it suffices to treat sparse diagonals.
    If x - 2 exceeds a, then k = 0 and this check is unconditional. -/
def H1 : Prop :=
  ∀ r : Nat, 500 ≤ r → Gilbreath.d r 1 = 0 →
    let a := r / 2
    let w := fun j => Gilbreath.d (r-j) (j+1)
    let x := Gilbreath.d (r+1-a) (a+1)
    let k := a / (x-2)
    2 < x → (∃ b, b+k ≤ a ∧ ∀ j < k, w (b+j) = 0) →
      x ≤ 2 + ((List.range a).map w).sum

/-- In the final half, only weights larger than two plus all earlier
    weights need a lower bound on the running value. -/
def H2 : Prop :=
  ∀ r : Nat, 500 ≤ r → Gilbreath.d r 1 = 0 →
    let w := fun j => Gilbreath.d (r-j) (j+1)
    ∀ j < r/2, 2 + ((List.range j).map w).sum < w j →
      w j ≤ Gilbreath.d (r-j) (j+2) + (2 + ((List.range j).map w).sum)

theorem extend (w : Nat → Nat) (j : Nat) :
    ((List.range (j+1)).map w).sum = ((List.range j).map w).sum + w j := by
  simp [List.range_succ, List.sum_append]

private theorem prefix_le (w : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    ((List.range i).map w).sum ≤ ((List.range j).map w).sum := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      exact Nat.le_refl _
    · rw [extend]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- A small sum forces an empty block. No divisibility assumption is needed. -/
theorem empty_block (w : Nat → Nat) (a k m : Nat)
    (room : k*m ≤ a) (small : ((List.range a).map w).sum < m) :
    ∃ b, b+k ≤ a ∧ ∀ j < k, w (b+j) = 0 := by
  apply Classical.byContradiction
  intro none
  have count (t : Nat) (ht : k*t ≤ a) : t ≤ ((List.range (k*t)).map w).sum := by
    induction t with
    | zero => omega
    | succ t ih =>
      rw [Nat.mul_succ] at ht ⊢
      have prior := ih (by omega)
      have hit : ∃ j, j < k ∧ w (k*t+j) ≠ 0 := by
        apply Classical.byContradiction
        intro miss
        apply none
        refine ⟨k*t, ht, ?_⟩
        intro j hj
        exact Classical.byContradiction (fun hn => miss ⟨j,hj,hn⟩)
      obtain ⟨j,hj,nonzero⟩ := hit
      have first := prefix_le w (show k*t ≤ k*t+j by omega)
      have last := prefix_le w (show k*t+j+1 ≤ k*t+k by omega)
      rw [extend] at last
      omega
  exact Nat.not_lt_of_ge (Nat.le_trans (count m room) (prefix_le w room)) small

private theorem descend (x w : Nat → Nat) (a : Nat)
    (step : ∀ j < a, x j = Int.natAbs ((x (j+1) : Int) - w j))
    (upper : x a ≤ 2 + ((List.range a).map w).sum)
    (lower : ∀ j < a, 2 + ((List.range j).map w).sum < w j →
      w j ≤ x (j+1) + (2 + ((List.range j).map w).sum)) : x 0 ≤ 2 := by
  induction a with
  | zero => simpa using upper
  | succ a ih =>
    have bot := lower a (by omega)
    rw [extend] at upper
    have cap : x a ≤ 2 + ((List.range a).map w).sum := by
      rw [step a (by omega)]
      omega
    exact ih (fun j hj => step j (by omega)) cap (fun j hj => lower j (by omega))

/-- Moving in the other direction, a surplus at the cut forces a whole
    interval of values larger than two, including the endpoint. -/
theorem surplus (x w : Nat → Nat) (a : Nat)
    (step : ∀ j < a, x j = Int.natAbs ((x (j+1) : Int) - w j))
    (large : 2 + ((List.range a).map w).sum < x a) :
    ∀ i ≤ a, 2 + ((List.range i).map w).sum < x i := by
  induction a with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst i
    exact large
  | succ a ih =>
    intro i hi
    by_cases eq : i = a+1
    · subst i
      exact large
    · rw [extend] at large
      have atA : 2 + ((List.range a).map w).sum < x a := by
        rw [step a (by omega)]
        omega
      exact ih (fun j hj => step j (by omega)) atA i (by omega)

private theorem diag_step (r j : Nat) (h : j < r) :
    Gilbreath.d (r+1-j) (j+1) =
      Int.natAbs ((Gilbreath.d (r+1-(j+1)) (j+1+1) : Int) -
        Gilbreath.d (r-j) (j+1)) := by
  rw [show r+1-j = (r-j)+1 by omega, show r+1-(j+1) = r-j by omega]
  rfl

private theorem zeros_back (n b t : Nat) (hb : b < n)
    (hz : ∀ j < t+1, Gilbreath.d (n+t-(b+j)) (b+j+1) = 0) :
    Gilbreath.d (n-b) (b+1) = 0 := by
  induction t with
  | zero => simpa using hz 0 (by omega)
  | succ t ih =>
    apply ih
    intro j hj
    have left := hz j (by omega)
    have right := hz (j+1) (by omega)
    rw [← Nat.add_assoc n t 1, diag_step (n+t) (b+j) (by omega)] at left
    rw [← Nat.add_assoc n t 1, ← Nat.add_assoc b j 1] at right
    rw [right] at left
    omega

/-- Two middle-cut surpluses must be separated. The cut lengths a and c
    can vary independently. The second surplus is at row r+k. -/
theorem spacing (r k a c : Nat) (hk : 0 < k) (ha : a ≤ r) (hc : a ≤ c)
    (first : 2 + ((List.range a).map (fun j => Gilbreath.d (r-j) (j+1))).sum <
      Gilbreath.d (r+1-a) (a+1))
    (second : 2 + ((List.range c).map (fun j => Gilbreath.d (r+k-j) (j+1))).sum <
      Gilbreath.d (r+k+1-c) (c+1)) :
    a < k * (Gilbreath.d (r+k+1-c) (c+1) - 2) := by
  cases k with
  | zero => omega
  | succ t =>
    let w := fun j => Gilbreath.d (r+(t+1)-j) (j+1)
    let m := Gilbreath.d (r+(t+1)+1-c) (c+1) - 2
    change a < (t+1)*m
    apply Nat.lt_of_not_ge
    intro room
    have small : ((List.range a).map w).sum < m := by
      apply Nat.lt_of_le_of_lt (prefix_le w hc)
      dsimp [m, w]
      omega
    obtain ⟨b, fit, zero⟩ := empty_block w a (t+1) m room small
    have hit := surplus (fun j => Gilbreath.d (r+1-j) (j+1))
      (fun j => Gilbreath.d (r-j) (j+1)) a
      (fun j hj => diag_step r j (by omega)) first b (by omega)
    have vanished := zeros_back (r+1) b t (by omega) (by
      intro j hj
      rw [show r+1+t = r+(t+1) by omega]
      exact zero j hj)
    omega

/-- Repeated absolute differences cannot exceed the largest input gap. -/
private theorem gap_bound (G L : Nat)
    (gaps : ∀ i, 1 ≤ i → i ≤ L → Gilbreath.d 1 i ≤ G)
    (t i : Nat) (hi : 1 ≤ i) (endpt : i+t ≤ L) :
    Gilbreath.d (t+1) i ≤ G := by
  induction t generalizing i with
  | zero => exact gaps i hi (by omega)
  | succ t ih =>
    have left := ih i hi (by omega)
    have right := ih (i+1) (by omega) (by omega)
    change Int.natAbs ((Gilbreath.d (t+1) (i+1) : Int) - Gilbreath.d (t+1) i) ≤ G
    omega

/-- On [2N,4N], if odd prime gaps through index 4N+1 are at most G,
    at most 1 + 2*(G-2) rows can violate the middle bound. The sequence
    r enumerates any m+1 such rows in increasing order. -/
theorem packing (N G m : Nat) (pos : 0 < N)
    (gaps : ∀ i, 1 ≤ i → i ≤ 4*N+1 → Gilbreath.d 1 i ≤ G)
    (r : Nat → Nat)
    (within : ∀ i ≤ m, 2*N ≤ r i ∧ r i ≤ 4*N)
    (ordered : ∀ i < m, r i < r (i+1))
    (bad : ∀ i ≤ m, 2 + ((List.range (r i / 2)).map
       (fun j => Gilbreath.d (r i-j) (j+1))).sum <
       Gilbreath.d (r i+1-r i/2) (r i/2+1)) :
    m ≤ 2*(G-2) := by
  have total (i : Nat) (hi : i ≤ m) : i*N ≤ (r i - r 0)*(G-2) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prior := ih (by omega)
      have strict := ordered i (by omega)
      have old := within i (by omega)
      have new := within (i+1) hi
      have mono : r 0 ≤ r i := by
        have chain (j : Nat) (hj : j ≤ m) : r 0 ≤ r j := by
          induction j with
          | zero => omega
          | succ j prev => exact Nat.le_trans (prev (by omega)) (ordered j (by omega)).le
        exact chain i (by omega)
      let k := r (i+1) - r i
      let c := r (i+1)/2
      have eq : r i+k = r (i+1) := by unfold k; omega
      have sep := spacing (r i) k (r i/2) c (by omega) (by omega)
        (by unfold c; omega) (bad i (by omega)) (by rw [eq]; exact bad (i+1) hi)
      rw [eq] at sep
      have cap : Gilbreath.d (r (i+1)+1-c) (c+1) ≤ G := by
        rw [show r (i+1)+1-c = (r (i+1)-c)+1 by unfold c; omega]
        exact gap_bound G (4*N+1) gaps _ _ (by omega) (by unfold c; omega)
      have cost : N ≤ k*(G-2) :=
        Nat.le_trans (by omega : N ≤ r i/2) (Nat.le_trans sep.le
          (Nat.mul_le_mul_left k (Nat.sub_le_sub_right cap 2)))
      rw [show r (i+1)-r 0 = (r i-r 0)+k by omega, Nat.succ_mul i N,
          Nat.add_mul (r i-r 0) k (G-2)]
      exact Nat.add_le_add prior cost
  have left := within 0 (by omega)
  have right := within m (by omega)
  have span := Nat.mul_le_mul_right (G-2) (show r m-r 0 ≤ 2*N by omega)
  have result := Nat.le_trans (total m (by omega)) span
  rw [Nat.mul_right_comm 2 N (G-2)] at result
  exact Nat.le_of_mul_le_mul_right result pos

private theorem return_bound (r : Nat) (hz : Gilbreath.d r 1 = 0)
    (bound : Gilbreath.d r 2 ≤ 2) (i : Nat) (hi : i ≤ r) :
    Gilbreath.d (r+1-i) (i+1) ≤
      2 + ((List.range i).map (fun j => Gilbreath.d (r-j) (j+1))).sum := by
  induction i with
  | zero =>
    change Int.natAbs ((Gilbreath.d r 2 : Int) - Gilbreath.d r 1) ≤ 2 + 0
    rw [hz]
    omega
  | succ i ih =>
    have prev := ih (by omega)
    rw [diag_step r i (by omega)] at prev
    rw [extend]
    omega

/-- Both tests are required by the original implication. -/
theorem necessary (target : OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1.H2) :
    H1 ∧ H2 := by
  constructor
  · intro r hr hz
    dsimp only
    intro _ _
    exact return_bound r hz (target r hr hz) (r/2) (by omega)
  · intro r hr hz
    dsimp only
    intro j hj _
    have cap := return_bound r hz (target r hr hz) j (by omega)
    rw [diag_step r j (by omega), show r+1-(j+1) = r-j by omega,
        show j+1+1 = j+2 by rfl] at cap
    omega

theorem main : H1 → H2 → OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1.H2 := by
  intro middle late r hr hz
  let a := r/2
  let x := fun j => Gilbreath.d (r+1-j) (j+1)
  let w := fun j => Gilbreath.d (r-j) (j+1)
  have upper : x a ≤ 2 + ((List.range a).map w).sum := by
    apply Nat.le_of_not_gt
    intro excess
    have block := empty_block w a (a / (x a - 2)) (x a - 2)
      (Nat.div_mul_le_self _ _) (by omega)
    exact Nat.not_lt_of_ge (middle r hr hz (show 2 < x a by omega) block) excess
  have lower (j : Nat) (hj : j < a) (big : 2 + ((List.range j).map w).sum < w j) :
      w j ≤ x (j+1) + (2 + ((List.range j).map w).sum) := by
    dsimp only [x]
    rw [show r+1-(j+1) = r-j by omega]
    exact late r hr hz j hj big
  have result := descend x w a (fun j hj => diag_step r j (by dsimp [a] at hj; omega))
    upper lower
  change Int.natAbs ((Gilbreath.d r 2 : Int) - Gilbreath.d r 1) ≤ 2 at result
  rw [hz] at result
  omega

end OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H2_R1
