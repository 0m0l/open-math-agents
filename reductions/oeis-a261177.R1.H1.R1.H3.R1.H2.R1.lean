import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1

/-! Finite packing certificates for small Delacorte boards.

The objective uses the divisor moments of the parent reduction, credited there to @thehalvo. For side five, move a hypothetical better placement into a representative of the square symmetries and order interchangeable labels. The remaining 82-node finite tree uses explicit site masks, integer upper bounds, and structural cuts. Its 150 numerical and 189 structural records are checked in bounded pages. The mathematical soundness of each cut is proved before the finite data are used. No external solver is trusted.

The last section converts an arbitrary injective assignment of labels to cells back to a grid permutation and proves the five-board packing bound. Each remaining hypothesis is the unmodified packing inequality for one larger board; this does not claim those inequalities. -/
open scoped BigOperators
namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1


namespace Energy

variable {I D : Type*} [Fintype I] [Fintype D]

/-- The ordered difference energy of one divisor class in one coordinate. -/
theorem variance (w x : I → ℤ) :
    (∑ i, ∑ j, w i * w j * (x i - x j)^2) =
    2 * ((∑ i, w i) * (∑ i, w i * (x i)^2) - (∑ i, w i * x i)^2) := by
  calc
    _ = ∑ i, ∑ j, ((w i * (x i)^2) * w j -
        (2*(w i * x i)) * (w j * x j) + w i * (w j * (x j)^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ((w i * (x i)^2) * (∑ j, w j) -
        (2*(w i*x i)) * (∑ j, w j*x j) + w i * (∑ j, w j*(x j)^2)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
      ring

/-- A finite Gram expansion of a weight matrix resolves its entire distance
energy into weighted moments. Take w to be divisor indicators and P Euler's
totients; this route does not need coprimality of labels within a class. -/
theorem resolve (g : I → I → ℤ) (P : D → ℤ) (w : D → I → ℤ)
    (hg : ∀ i j, g i j = ∑ d, P d * (w d i * w d j)) (x : I → ℤ) :
    (∑ i, ∑ j, g i j * (x i - x j)^2) =
      ∑ d, P d * (2 * ((∑ i, w d i) * (∑ i, w d i * (x i)^2) -
        (∑ i, w d i * x i)^2)) := by
  calc
    _ = ∑ i, ∑ j, ∑ d, P d * ((w d i * w d j) * (x i - x j)^2) := by
      simp only [hg, Finset.sum_mul, mul_assoc]
    _ = ∑ i, ∑ d, ∑ j, P d * ((w d i * w d j) * (x i - x j)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ d, ∑ i, ∑ j, P d * ((w d i * w d j) * (x i - x j)^2) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      simp only [← Finset.mul_sum, variance]

/-- Any integer site prices and integer class-label marginal prices give a
sound bound, independent of how those prices were found. -/
theorem cast_ordered (g : I → I → ℕ) (x y : I → ℤ) :
    ((∑ i, ∑ j, g i j * (((x i - x j)^2 + (y i-y j)^2).toNat) : ℕ) : ℤ)
       = ∑ i, ∑ j, (g i j : ℤ) * ((x i-x j)^2+(y i-y j)^2) := by
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.toNat_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]

end Energy


namespace Energy
theorem common_half (a b N : ℕ) (ha : 0 < a) (hb : 0 < b) (hA : a ≤ N)
    (hB : b ≤ N) (hne : a ≠ b) : Nat.gcd a b ≤ N / 2 := by
  by_contra! bad
  have h₁ : a = Nat.gcd a b := Nat.eq_of_dvd_of_lt_two_mul ha.ne' (Nat.gcd_dvd_left _ _) (by omega)
  have h₂ : b = Nat.gcd a b := Nat.eq_of_dvd_of_lt_two_mul hb.ne' (Nat.gcd_dvd_right _ _) (by omega)
  exact hne (h₁.trans h₂.symm)

theorem projected_gcd (a b N : ℕ) (ha : 0 < a) (hb : 0 < b) (hA : a ≤ N)
    (hB : b ≤ N) (hne : a ≠ b) :
    (Nat.gcd a b : ℤ) = ∑ d : Fin (N / 2 + 1), ((Nat.totient d : ℤ) *
      ((if (d : ℕ) ∣ a then 1 else 0) * (if (d : ℕ) ∣ b then 1 else 0))) := by
  let g := Nat.gcd a b
  have pos : g ≠ 0 := (Nat.gcd_pos_of_pos_left b ha).ne'
  have hbound : g ≤ N/2 := common_half a b N ha hb hA hB hne
  have e : (Finset.range (N/2 + 1)).filter (fun d => d ∣ a ∧ d ∣ b) = g.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨_, e, e'⟩
      exact ⟨Nat.dvd_gcd e e',pos⟩
    · rintro ⟨h,_⟩
      have le := Nat.le_of_dvd (Nat.pos_of_ne_zero pos) h
      exact ⟨by omega, h.trans (Nat.gcd_dvd_left _ _), h.trans (Nat.gcd_dvd_right _ _)⟩
  have ne : Nat.gcd a b = ∑ d ∈ Finset.range (N/2 + 1),
      if d ∣ a ∧ d ∣ b then Nat.totient d else 0 := by
    rw [← Finset.sum_filter, e, Nat.sum_totient]
  rw [ne]
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun d : ℕ => (Nat.totient d : ℤ)*((if d ∣ a then 1 else 0)*(if d ∣ b then 1 else 0)))]
  apply Finset.sum_congr rfl
  intro d _
  by_cases a₀ : d ∣ a <;> by_cases b₀ : d ∣ b <;> simp [a₀, b₀]

/-- Exact version of the centered coordinate identity for an injective labeling
with labels in 1..N; there is no contribution from divisors larger than N/2. -/
theorem coordinate_gcd {I : Type*} [Fintype I] (N : ℕ) (lab : I → ℕ)
    (inj : Function.Injective lab) (lo : ∀ i, 0 < lab i) (hi : ∀ i, lab i ≤ N)
    (x : I → ℤ) :
    let D := Fin (N / 2 + 1)
    let P : D → ℤ := fun d => (Nat.totient (d : ℕ) : ℤ)
    let w : D → I → ℤ := fun d i => if (d : ℕ) ∣ lab i then 1 else 0
    (∑ i, ∑ j, (Nat.gcd (lab i) (lab j) : ℤ) * (x i - x j)^2) =
      ∑ d : D, P d * (2 * ((∑ i, w d i) * (∑ i, w d i * (x i)^2) -
        (∑ i, w d i * x i)^2)) := by
  dsimp only
  let P (d : Fin (N / 2 + 1)) : ℤ := Nat.totient (d : ℕ)
  let w (d : Fin (N / 2 + 1)) (i : I) : ℤ := if (d : ℕ) ∣ lab i then 1 else 0
  let g (i j : I) : ℤ := ∑ d, P d * (w d i * w d j)
  have agree (i j : I) : (Nat.gcd (lab i) (lab j) : ℤ) * (x i-x j)^2 =
      g i j * (x i-x j)^2 := by
    by_cases h : i = j
    · simp [h]
    · rw [projected_gcd (lab i) (lab j) N (lo i) (lo j) (hi i) (hi j) (fun eq => h (inj eq))]
  simp_rw [agree]
  exact resolve g P w (fun _ _ => rfl) x

end Energy

namespace Energy
variable {I D S : Type*} [Fintype I] [Fintype D] [Fintype S]

/- The finite rearrangement relaxation may discard the squared centroids because
every divisor has nonnegative totient. This states the separable radial term
in label-first order, directly usable by the independent exact price tables. -/
end Energy


namespace Grid
open Energy
private abbrev Cell (n : ℕ) := Fin n × Fin n

private def valuation (n : ℕ) (b : Cell n → ℕ) : ℕ :=
  (∑ p : Cell n, ∑ q : Cell n,
    Nat.gcd (b p) (b q) *
      ((((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ))^2 + (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ))^2).toNat) / 2

private def lab {n : ℕ} (σ : Equiv.Perm (Cell n)) (p : Cell n) : ℕ := (finProdFinEquiv (σ p) : ℕ) + 1

theorem lab_injective {n} (σ : Equiv.Perm (Cell n)) : Function.Injective (lab σ) := by
  intro p q h
  apply σ.injective
  apply finProdFinEquiv.injective
  apply Fin.ext
  exact Nat.add_right_cancel h

theorem lab_upper {n} (σ : Equiv.Perm (Cell n)) (p) : lab σ p ≤ n*n :=
  (finProdFinEquiv (σ p)).isLt

theorem valuation_majorized (n : ℕ) (σ : Equiv.Perm (Cell n)) :
    let D := Fin (n*n/2+1)
    let w : D → Cell n → ℤ := fun d p => if (d : ℕ) ∣ lab σ p then 1 else 0
    let P : D → ℤ := fun d => (Nat.totient (d : ℕ) : ℤ)
    let X : Cell n → ℤ := fun p => 2*(p.1.val : ℤ)-(n:ℤ)+1
    let Y : Cell n → ℤ := fun p => 2*(p.2.val : ℤ)-(n:ℤ)+1
    4*(valuation n (lab σ) : ℤ) ≤ ∑ d : D, P d * (
      (∑ p, w d p) * (∑ p, w d p * ((X p)^2 + (Y p)^2)) -
      ((∑ p, w d p * X p)^2 + (∑ p, w d p * Y p)^2)) := by
  dsimp only
  let b := lab σ
  let D := Fin (n*n/2+1)
  let P (d : D) : ℤ := Nat.totient (d : ℕ)
  let w (d : D) (p : Cell n) : ℤ := if (d : ℕ) ∣ b p then 1 else 0
  let x (p : Cell n) : ℤ := p.1.val
  let y (p : Cell n) : ℤ := p.2.val
  let X (p : Cell n) : ℤ := 2*x p - (n:ℤ)+1
  let Y (p : Cell n) : ℤ := 2*y p - (n:ℤ)+1
  let g (p q : Cell n) := Nat.gcd (b p) (b q)
  let h : ℕ := ∑ p, ∑ q, g p q * (((x p-x q)^2+(y p-y q)^2).toNat)
  have h0 : 2*(valuation n b) ≤ h := Nat.mul_div_le _ _
  have h1 : 2*(valuation n b : ℤ) ≤ (h:ℤ) := by exact_mod_cast h0
  have C : (h:ℤ) = ∑ p, ∑ q, (g p q : ℤ) * ((x p-x q)^2+(y p-y q)^2) := cast_ordered g x y
  have scale : 4*(∑ p, ∑ q, (g p q : ℤ)*((x p-x q)^2+(y p-y q)^2)) =
      (∑ p, ∑ q, (g p q : ℤ)*(X p-X q)^2) + (∑ p, ∑ q, (g p q : ℤ)*(Y p-Y q)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    dsimp only [X,Y]
    ring
  have coord (z : Cell n → ℤ) :
      (∑ p, ∑ q, (g p q : ℤ)*(z p-z q)^2) = ∑ d : D, P d * (2*(
      (∑ p, w d p) * (∑ p, w d p * (z p)^2) - (∑ p, w d p*z p)^2)) :=
    coordinate_gcd (n*n) b (lab_injective σ) (fun p => Nat.succ_pos _) (lab_upper σ) z
  rw [←C, coord X, coord Y] at scale
  let rhs := ∑ d : D, P d * ((∑ p, w d p) * (∑ p, w d p * ((X p)^2+(Y p)^2)) -
      ((∑ p, w d p*X p)^2+(∑ p, w d p*Y p)^2))
  have sumrhs : (∑ d : D, P d * (2*((∑ p, w d p)*(∑ p, w d p*(X p)^2) -
        (∑ p, w d p*X p)^2))) + (∑ d : D, P d * (2*((∑ p, w d p)*(∑ p, w d p*(Y p)^2) -
        (∑ p, w d p*Y p)^2))) = 2*rhs := by
    dsimp only [rhs]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  rw [sumrhs] at scale
  change 4*(valuation n b : ℤ) ≤ rhs
  omega
end Grid


namespace Grid
open Energy
private def labelEq {n} (σ : Equiv.Perm (Cell n)) : Cell n ≃ Fin (n*n) := σ.trans finProdFinEquiv
private def wt (n : ℕ) (v : Fin (n*n)) : ℤ :=
  ∑ d : Fin (n*n/2+1), (Nat.totient (d:ℕ):ℤ)*
      (∑ k : Fin (n*n), if (d:ℕ) ∣ k.val+1 then (1:ℤ) else 0)*
      (if (d:ℕ) ∣ v.val+1 then 1 else 0)
private def radius (n : ℕ) (p : Cell n) : ℤ :=
  (2*(p.1.val:ℤ)-(n:ℤ)+1)^2+(2*(p.2.val:ℤ)-(n:ℤ)+1)^2

end Grid

namespace Grid
theorem count_multiples (N d : ℕ) :
    (∑ k : Fin N, if d ∣ k.val+1 then (1:ℤ) else 0) = (N/d : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if d ∣ j+1 then (1:ℤ) else 0),
    Finset.sum_boole, Nat.card_multiples]
private def wtFast (N i : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (N/2+1), (Nat.totient d:ℤ)*(N/d : ℕ)*(if d ∣ i+1 then 1 else 0)
theorem wt_eq_fast (n : ℕ) (v : Fin (n*n)) : wt n v = wtFast (n*n) v.val := by
  simp only [wt,wtFast,count_multiples]
  rw [Fin.sum_univ_eq_sum_range (fun d : ℕ => (Nat.totient d:ℤ)*(n*n/d : ℕ)*(if d ∣ v.val+1 then (1:ℤ) else 0))]
end Grid


namespace DelacorteNeutral
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The objective after subtracting the constant complete-graph part. -/
private def energy (w : I → I → ℤ) (X Y : I → ℤ) : ℤ :=
  ∑ i, ∑ j, w i j*((X i-X j)^2+(Y i-Y j)^2)

/- At a local maximum, replacing a nonneutral site's coordinates by those of
an isolated (excess-gcd zero) label is a legal exchange. The isolated label's
new location cannot affect the objective. -/
end DelacorteNeutral

namespace DelacorteNeutral
variable {I : Type*} [Fintype I] [DecidableEq I]

/- Explicit integral supporting normal. No general convex separation theorem
is needed, and strictness comes exclusively from the noncoincident sites. -/
end DelacorteNeutral


namespace Grid
open Energy DelacorteNeutral
private abbrev rawGrid (n : ℕ) (b : Cell n → ℕ) : ℕ :=
  ∑ p, ∑ q, Nat.gcd (b p) (b q) *
    (((p.1.val : ℤ)-(q.1.val:ℤ))^2 + ((p.2.val:ℤ)-(q.2.val:ℤ))^2).toNat
private def ex {n : ℕ} (b : Cell n → ℕ) (p q : Cell n) : ℤ :=
  if p=q then 0 else (Nat.gcd (b p) (b q):ℤ)-1
end Grid

namespace Grid
open Energy DelacorteNeutral
private def isolated {n} (σ : Equiv.Perm (Cell n)) (p : Cell n) : Prop := ∀ q, ex (lab σ) p q = 0

end Grid


namespace Energy
variable {I : Type*} [Fintype I] [DecidableEq I]
/- The two members of an antipodal pair have exactly the same radius. If
at most one is neutral, the neutral member (if any) can use the A-price;
every other member satisfies both prices. This is the dual pair inequality. -/
end Energy

namespace Energy
variable {S J : Type*} [Fintype S] [Fintype J]
end Energy


namespace Grid
open DelacorteNeutral Energy

end Grid


namespace Grid
open DelacorteNeutral

end Grid


namespace FiniteBounds

/- A priced matching, with sharp conditional slack expressed by all-pairs potentials. -/
end FiniteBounds


namespace FiniteBounds

private def tableFloor : ℤ := -36028797018963968

private def imax (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => tableFloor
  | k+1 => max (imax f k) (f k)

theorem entry_le_imax (f : ℕ → ℤ) {j k : ℕ} (h : j < k) : f j ≤ imax f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : j=k
    · subst j; exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

private def table (m : ℕ) (f : ℕ → ℕ → ℤ) : Array ℤ :=
  Array.ofFn (fun i : Fin (m*m) => f (i.val/m) (i.val%m))

private def peek (a : Array ℤ) (m x y : ℕ) : ℤ := a[x*m+y]?.getD tableFloor

private def penaltyAt (p : ℤ) (radius r c : ℕ) : ℤ :=
  p * ((2*(r:ℤ)-(radius:ℤ))^2+(2*(c:ℤ)-(radius:ℤ))^2)

/-- Forward max-plus recurrence. Unreachable entries may be overestimated:
only the displayed direction of the certificate inequality is needed. -/
private def forwardCell (n t : ℕ) (F : ℕ → ℕ → ℤ) (price : ℕ → ℤ)
    (allowed : ℕ → Bool) (p : ℤ) (r c : ℕ) : ℤ :=
  imax (fun s =>
    if allowed s && decide (s/n≤r ∧ s%n≤c) then
      F (r-s/n) (c-s%n)+price s-penaltyAt p ((t+1)*(n-1)) r c
    else tableFloor) (n*n)

private def backwardCell (n t : ℕ) (B : ℕ → ℕ → ℤ) (price : ℕ → ℤ)
    (allowed : ℕ → Bool) (p : ℤ) (r c : ℕ) : ℤ :=
  imax (fun s => if allowed s then
    price s-penaltyAt p ((t+1)*(n-1)) (r+s/n) (c+s%n)+B (r+s/n) (c+s%n)
    else tableFloor) (n*n)

end FiniteBounds


namespace FiniteBounds

/-- One transition is forced. Upper-bound all earlier and later transitions by two
independently valid potentials; this lets one certificate prune many label/cell pairs. -/
theorem dual_partition {I G : Type*} [Fintype I] [Fintype G]
    (rad : I → ℤ) (price : G → I → ℤ) (cost : G → ℤ)
    (score rest A : ℤ) (B : G → ℤ)
    (model : score ≤ (∑ i,rad i) - (∑ g,cost g) - rest)
    (vertex : (∑ i : I, (rad i - (∑ g : G, price g i))) ≤ A)
    (group : ∀ g, (∑ i,price g i) - cost g ≤ B g) :
    score ≤ A + (∑ g : G, B g) - rest := by
  have total := Finset.sum_le_sum (s := Finset.univ) (fun g _ => group g)
  rw [Finset.sum_sub_distrib] at vertex total
  have swap : (∑ i : I, ∑ g : G, price g i) = ∑ g : G, ∑ i : I, price g i := Finset.sum_comm
  omega

/- A row-wise relaxation of the squared-distance objective: every compatible
bijection gives a legal permutation in each row, including when an entry is forced. -/
end FiniteBounds


namespace FiniteBounds

private def sideLength (n k : ℕ) := k*(n-1)+1

private def prefixRow (n : ℕ) (q : ℕ → ℕ) (k : ℕ) := ∑ i ∈ Finset.range k, q i / n
private def prefixCol (n : ℕ) (q : ℕ → ℕ) (k : ℕ) := ∑ i ∈ Finset.range k, q i % n

theorem prefix_coord_le {n : ℕ} (c : ℕ → ℕ) (t : ℕ) (h : ∀ i < t, c i < n) :
    (∑ i ∈ Finset.range t, c i) ≤ t*(n-1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h t (by omega)
    rw [Finset.sum_range_succ,Nat.succ_mul]
    omega

theorem prefix_fits_grid {n t : ℕ} (hn : 0 < n) (q : ℕ → ℕ) (h : ∀ i < t, q i < n*n) :
    prefixRow n q t < sideLength n t ∧ prefixCol n q t < sideLength n t := by
  constructor
  · have b := prefix_coord_le (n:=n) (fun i => q i / n) t (fun i hi =>
      (Nat.div_lt_iff_lt_mul hn).2 (h i hi))
    exact Nat.lt_succ_of_le b
  · have b := prefix_coord_le (n:=n) (fun i => q i % n) t (fun i _ => Nat.mod_lt _ hn)
    exact Nat.lt_succ_of_le b

private def placementGain (n : ℕ) (q : ℕ → ℕ) (price : ℕ → ℕ → ℤ) (p : ℕ → ℤ) (i : ℕ) : ℤ :=
  price i (q i) - penaltyAt (p i) ((i+1)*(n-1)) (prefixRow n q (i+1)) (prefixCol n q (i+1))

private def guardPeek (a : Array ℤ) (m x y : ℕ) : ℤ :=
  if (x < m) ∧ (y < m) then peek a m x y else tableFloor
private def forwardTable (n : ℕ) (price : ℕ → ℕ → ℤ) (allow : ℕ → ℕ → Bool) (p : ℕ → ℤ) :
    ℕ → Array ℤ
  | 0 => #[0]
  | i+1 => let last := forwardTable n price allow p i
           table (sideLength n (i+1))
             (forwardCell n i (guardPeek last (sideLength n i)) (price i) (allow i) (p i))

private def backwardTable (n j : ℕ) (price : ℕ → ℕ → ℤ) (allow : ℕ → ℕ → Bool) (p : ℕ → ℤ) :
    ℕ → Array ℤ
  | 0 => table (sideLength n j) (fun _ _ => 0)
  | k+1 => let next := backwardTable n (j+1) price allow p k
           table (sideLength n j)
             (backwardCell n j (peek next (sideLength n (j+1))) (price j) (allow j) (p j))

end FiniteBounds


namespace FiniteBounds

end FiniteBounds


namespace Grid
open Energy
private def ccx {n} (s : Cell n) : ℤ := 2*(s.1.val:ℤ)-(n:ℤ)+1
private def ccy {n} (s : Cell n) : ℤ := 2*(s.2.val:ℤ)-(n:ℤ)+1
private def divSet (N d : ℕ) : Finset (Fin N) := Finset.univ.filter (fun v => d ∣ v.val+1)

theorem label_energy {n} (σ : Equiv.Perm (Cell n)) :
    let J := Fin (n*n)
    let seat : J ≃ Cell n := (labelEq σ).symm
    4*(valuation n (lab σ):ℤ) ≤
      (∑ v : J, wtFast (n*n) v.val * radius n (seat v)) -
      (∑ d : Fin (n*n/2+1), (Nat.totient (d:ℕ):ℤ) *
        ((∑ v ∈ divSet (n*n) d, ccx (seat v))^2+(∑ v ∈ divSet (n*n) d, ccy (seat v))^2)) := by
  dsimp only
  let e := labelEq σ
  let D := Fin (n*n/2+1)
  let P (d : D) : ℤ := Nat.totient (d:ℕ)
  let w (d : D) (p : Cell n) : ℤ := if (d:ℕ) ∣ lab σ p then 1 else 0
  have move (d : D) (f : Cell n → ℤ) :
      (∑ p, w d p*f p) = ∑ v ∈ divSet (n*n) d, f (e.symm v) := by
    calc
      _ = ∑ v : Fin (n*n), (if (d:ℕ) ∣ v.val+1 then (1:ℤ) else 0)*f (e.symm v) := by
        rw [← e.sum_comp (fun v : Fin (n*n) => (if (d:ℕ) ∣ v.val+1 then (1:ℤ) else 0)*f (e.symm v))]
        simp only [Equiv.symm_apply_apply]
        rfl
      _ = _ := by simp [divSet,Finset.sum_filter,ite_mul]
  have ct (d : D) : (∑ p, w d p) = (n*n / (d:ℕ) : ℕ) := by
    exact ((e.sum_comp (fun v : Fin (n*n) => if (d:ℕ) ∣ v.val+1 then (1:ℤ) else 0))).trans
      (count_multiples (n*n) d)
  have radial : (∑ d : D, (P d*(∑ p, w d p))*(∑ p, w d p*radius n p)) =
      ∑ v : Fin (n*n), wtFast (n*n) v.val*radius n (e.symm v) := by
    calc
      _ = ∑ d : D, ∑ p, (P d*(∑ q,w d q)*w d p)*radius n p := by
        apply Finset.sum_congr rfl
        intro d _
        conv_lhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ = ∑ p, ∑ d : D, (P d*(∑ q,w d q)*w d p)*radius n p := Finset.sum_comm
      _ = ∑ p, wtFast (n*n) (e p).val*radius n p := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.sum_mul,←wt_eq_fast]
        congr 1
        simp only [wt,ct,count_multiples]
        rfl
      _ = _ := by
        convert (e.sum_comp (fun v => wtFast (n*n) v.val*radius n (e.symm v))) using 1
        simp
  have h := valuation_majorized n σ
  change 4*(valuation n (lab σ):ℤ) ≤ ∑ d : D, P d * ((∑ p, w d p)*(∑ p, w d p*radius n p) -
    ((∑ p, w d p*ccx p)^2+(∑ p, w d p*ccy p)^2)) at h
  simp only [mul_sub,Finset.sum_sub_distrib,←mul_assoc] at h
  rw [radial] at h
  simpa only [move] using h
end Grid


namespace FiniteBounds
open Grid
private def rowZ (n s : ℕ) : ℤ := 2*((s/n:ℕ):ℤ)-(n:ℤ)+1
private def colZ (n s : ℕ) : ℤ := 2*((s%n:ℕ):ℤ)-(n:ℤ)+1
private def flatSeats {n : ℕ} (σ : Equiv.Perm (Cell n)) : Equiv.Perm (Fin (n*n)) :=
  (labelEq σ).symm.trans finProdFinEquiv

theorem row_on_flat {n : ℕ} (p : Cell n) : rowZ n (finProdFinEquiv p).val = ccx p := by
  rcases p with ⟨a,b⟩
  have hn : 0 < n := by have := b.isLt; omega
  change 2*(((b.val+n*a.val)/n:ℕ):ℤ)-(n:ℤ)+1 = 2*(a.val:ℤ)-(n:ℤ)+1
  rw [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt b.isLt,Nat.zero_add]

theorem col_on_flat {n : ℕ} (p : Cell n) : colZ n (finProdFinEquiv p).val = ccy p := by
  rcases p with ⟨a,b⟩
  change 2*(((b.val+n*a.val)%n:ℕ):ℤ)-(n:ℤ)+1 = 2*(b.val:ℤ)-(n:ℤ)+1
  simp [Nat.add_mod,Nat.mod_eq_of_lt b.isLt]

/-- The executable index s is zero-based row-major. This is directly
the original grid valuation, not an assignment or moment surrogate. -/
theorem flat_energy {n : ℕ} (σ : Equiv.Perm (Cell n)) :
    let q := flatSeats σ
    4*(valuation n (lab σ):ℤ) ≤
      (∑ i : Fin (n*n), wtFast (n*n) i.val *
        ((rowZ n (q i).val)^2+(colZ n (q i).val)^2)) -
      (∑ d : Fin (n*n/2+1), (Nat.totient (d:ℕ):ℤ) *
        ((∑ i ∈ divSet (n*n) d,rowZ n (q i).val)^2+
         (∑ i ∈ divSet (n*n) d,colZ n (q i).val)^2)) := by
  dsimp only
  have rr (p : Cell n) : (ccx p)^2+(ccy p)^2=radius n p := rfl
  simpa only [flatSeats,Equiv.trans_apply,row_on_flat,col_on_flat,rr] using label_energy σ

/- Check a group's actual finite list once, independently of the board. -/
end FiniteBounds


namespace FiniteBounds

/- Lower bound on the absolute centered sum of one coordinate. The
complement has opposite displacement. Every centered coordinate has the
parity of the side minus one; this also detects the parity obstruction
when both independent intervals contain zero. -/
end FiniteBounds


namespace FiniteBounds

/- Integer-only row certificate. The multipliers can be obtained by any
heuristic; exact row inequalities and the rigorously bounded residual are
all the verifier uses. Scaling by a positive integer clears denominators. -/
end FiniteBounds


namespace FiniteBounds

private abbrev Domain (I S : Type*) := I → S → Bool

private def pin {I S : Type*} [DecidableEq I] [DecidableEq S] (m : Domain I S)
    (i : I) (s : S) : Domain I S :=
  fun j t => m j t && decide ((j=i ↔ t=s))

private def dropEntry {I S : Type*} [DecidableEq I] [DecidableEq S] (m : Domain I S)
    (i : I) (s : S) : Domain I S :=
  fun j t => m j t && decide (j≠i ∨ t≠s)

private inductive Cover (I S : Type*)
  | leaf : Nat → Cover I S
  | point : I → S → Cover I S → Cover I S → Cover I S

private def eliminate {I S : Type*} [DecidableEq I] [DecidableEq S]
    (tighten : Domain I S → Domain I S) (terminal : Nat → Domain I S → Bool) :
    Cover I S → Domain I S → Bool
  | .leaf k, m => terminal k (tighten m)
  | .point i s y n, m =>
    eliminate tighten terminal y (pin (tighten m) i s) &&
      eliminate tighten terminal n (dropEntry (tighten m) i s)

end FiniteBounds


namespace FiniteBounds

theorem unary_pinned {I S : Type*} [Fintype I] [Fintype S] (q : I ≃ S)
    (cost : I → S → ℤ) (row : I → ℤ) (col : S → ℤ)
    (h : ∀ i, cost i (q i) ≤ row i + col (q i)) (k : I) :
    (∑ i, cost i (q i)) ≤ (∑ i, row i) + (∑ s,col s) -
      (row k+col (q k)-cost k (q k)) := by
  classical
  let gap := fun i => row i + col (q i) - cost i (q i)
  have z i : 0 ≤ gap i := by dsimp [gap]; have p := h i; omega
  have g := Finset.single_le_sum (s := Finset.univ) (f := gap)
    (fun i _ => z i) (Finset.mem_univ k)
  simp only [gap, Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp q col] at g
  omega

theorem row_cap_entry {n : ℕ} (C : ℕ → ℕ → ℤ) (colPrice : ℕ → ℤ)
    (allow : ℕ → ℕ → Bool) {i s : ℕ} (hs : s < n) (yes : allow i s=true) :
    C i s ≤ imax (fun t => if allow i t then C i t-colPrice t else tableFloor) n + colPrice s := by
  have h := entry_le_imax (fun t => if allow i t then C i t-colPrice t else tableFloor) hs
  rw [yes] at h
  simp at h
  omega

end FiniteBounds


namespace FiniteBounds

/- Each marginal cut is an honest linear inequality in the placement
indicators: exactly one cell in this row is occupied. A collection of
such cuts may be combined with any nonnegative integer multipliers.
This allows many branch bounds to reuse one verified root factor. -/
end FiniteBounds


namespace FiniteBounds

end FiniteBounds


namespace FiniteBounds

private def axisSums (choices : ℕ → List ℕ) (v : ℕ → ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | t+1 => (axisSums choices v t).biUnion (fun z =>
      (choices t).toFinset.image (fun s => z+v s))

theorem centered_prefix (c : ℕ → ℕ) (n k : ℕ) :
    (∑ i ∈ Finset.range k, (2*(c i:ℤ)-((n-1:ℕ):ℤ))) =
      2*((∑ i ∈ Finset.range k,c i : ℕ):ℤ)-((k*(n-1):ℕ):ℤ) := by
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  simp

/- Only the possible sums of each single coordinate are enumerated. This
separates two dimensions and drops interactions between successive penalties,
so it is cheap and safely one-sided; use a coupled certificate if it is loose. -/
end FiniteBounds


namespace FiniteBounds

private def listCap (f : ℕ → ℤ) : List ℕ → ℤ
  | [] => tableFloor
  | x::xs => max (f x) (listCap f xs)
private def sparseWalk (n : ℕ) (choices : ℕ → List ℕ) (price : ℕ → ℕ → ℤ) (p : ℕ → ℤ)
    (j r c : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => listCap (fun s =>
    let x := r+s/n
    let y := c+s%n
    price j s-penaltyAt (p j) ((j+1)*(n-1)) x y +
      sparseWalk n choices price p (j+1) x y k) (choices j)

end FiniteBounds

namespace Packed
private abbrev width : ℕ := 26
private abbrev guard : ℕ := 33554432
private abbrev radix : ℕ := 67108864
private abbrev bias : ℕ := 16777216

private def ones (N : ℕ) : ℕ := ((1 <<< (width*N))-1)/(radix-1)
private def psub (D A B : ℕ) : ℕ :=
  let t := A+D-B
  let sg := t &&& D
  t &&& (sg-(sg >>> 25))
private def pmax (D A B : ℕ) : ℕ := B+psub D A B

private def collect (N : ℕ) (v : ℕ → ℕ) : ℕ := (List.range N).reverse.foldl (fun z i => (z <<< width)+v i) 0

private def costPlane (L center p : ℕ) : ℕ :=
  if p=0 then 0 else collect (L*L) (fun z =>
    let x := (2*(z/L):ℤ)-(center:ℤ)
    let y := (2*(z%L):ℤ)-(center:ℤ)
    min bias (p*((x*x+y*y).toNat)))

private def packStage (n L j rep G post : ℕ) (choices : List ℕ) (loss : ℕ → ℕ) (p : ℕ) : ℕ :=
  let adj := if p=0 then post else psub G post (costPlane L ((j+1)*(n-1)) p)
  choices.foldl (fun z s =>
    let x := adj >>> (width*((s/n)*L+s%n))
    let a := if loss s=0 then x else psub G x (rep*loss s)
    pmax G z a) 0

private def packedSuffix (n L rep G : ℕ) (choices : ℕ → List ℕ) (loss : ℕ → ℕ → ℕ) (p : ℕ → ℕ)
    (j : ℕ) : ℕ → ℕ
  | 0 => bias*rep
  | k+1 => let post := packedSuffix n L rep G choices loss p (j+1) k
           packStage n L j rep G post (choices j) (loss j) (p j)

private def packedScore (n k : ℕ) (choices : ℕ → List ℕ) (loss : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (rowSum : ℤ) : ℤ :=
  let L := k*(n-1)+1
  let R := ones (L*L)
  rowSum + ((packedSuffix n L R (guard*R) choices loss p 0 k % radix : ℕ):ℤ) - (bias:ℤ)
end Packed

namespace Packed

/-- Encoding of a finite grid of 26-bit lanes, lowest coordinate first. -/
private def enc : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | k+1,f => f 0+67108864*enc k (fun i => f (i+1))

theorem enc_congr {N : ℕ} {f g : ℕ → ℕ} (h : ∀ i < N,f i=g i) : enc N f=enc N g := by
  induction N generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [enc];rw [h 0 (by omega),ih (f:=fun i=>f (i+1)) (g:=fun i=>g (i+1)) (fun i hi=>h _ (by omega))]

theorem enc_add (N : ℕ) (f g : ℕ → ℕ) : enc N f+enc N g=enc N (fun i=>f i+g i) := by
  induction N generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [enc]
    rw [← ih (fun i=>f (i+1)) (fun i=>g (i+1))]
    ring

theorem enc_mul (N c : ℕ) (f : ℕ → ℕ) : c*enc N f=enc N (fun i=>c*f i) := by
  induction N generalizing f with
  | zero => simp [enc]
  | succ n ih =>
    simp only [enc, Nat.mul_add]
    rw [←ih (fun i=>f (i+1))]
    ring

theorem enc_sub {N : ℕ} (f g : ℕ → ℕ) (h : ∀ i < N,g i≤f i) :
    enc N f-enc N g=enc N (fun i=>f i-g i) := by
  have e : enc N (fun i=>f i-g i)+enc N g=enc N f := by
    rw [enc_add];exact enc_congr (fun i hi => Nat.sub_add_cancel (h i hi))
  omega

theorem enc_and {N : ℕ} (f g : ℕ → ℕ) (hf : ∀ i < N,f i < 67108864) (hg : ∀ i < N,g i < 67108864) :
    enc N f &&& enc N g=enc N (fun i=>f i &&& g i) := by
  induction N generalizing f g with
  | zero => simp [enc]
  | succ n ih =>
    have x:=hf 0 (by omega); have y:=hg 0 (by omega)
    let A:=enc n (fun i=>f (i+1)); let B:=enc n (fun i=>g (i+1))
    let a:=f 0+67108864*A;let b:=g 0+67108864*B
    have ar : a%67108864=f 0 := by dsimp [a];omega
    have br : b%67108864=g 0 := by dsimp [b];omega
    have ad : a/67108864=A := by dsimp [a];omega
    have bd : b/67108864=B := by dsimp [b];omega
    have lo : (a &&& b)%2^26=a%2^26 &&& b%2^26 := Nat.and_mod_two_pow
    have up : (a &&& b)/2^26=a/2^26 &&& b/2^26 := Nat.and_div_two_pow
    change (a &&& b)%67108864=a%67108864 &&& b%67108864 at lo
    change (a &&& b)/67108864=a/67108864 &&& b/67108864 at up
    rw [ar,br] at lo
    rw [ad,bd] at up
    dsimp [A,B] at up
    rw [ih (fun i=>f (i+1)) (fun i=>g (i+1)) (fun i hi=>hf _ (by omega)) (fun i hi=>hg _ (by omega))] at up
    change a &&& b=(f 0 &&& g 0)+67108864*enc n (fun i=>f (i+1) &&& g (i+1))
    omega

theorem guard_and {z : ℕ} (hz : z < 67108864) :
    z &&& 33554432 = if 33554432≤z then 33554432 else 0 := by
  have lo : (z &&& 33554432)%2^25=z%2^25 &&& 33554432%2^25 := Nat.and_mod_two_pow
  have up : (z &&& 33554432)/2^25=z/2^25 &&& 33554432/2^25 := Nat.and_div_two_pow
  change (z &&& 33554432)%33554432=z%33554432 &&& 0 at lo
  change (z &&& 33554432)/33554432=z/33554432 &&& 1 at up
  rw [Nat.and_zero] at lo
  by_cases h : 33554432≤z
  · rw [if_pos h]
    have d : z/33554432=1 := by omega
    rw [d] at up
    change (z &&& 33554432)/33554432=1 at up
    omega
  · rw [if_neg h]
    have d : z/33554432=0 := by omega
    rw [d,Nat.zero_and] at up
    omega

/-- The 33554432 bit in each finite grid lane makes subtraction independent across cells. -/
theorem psub_enc {N : ℕ} (f g : ℕ → ℕ) (hf : ∀ i < N,f i < 33554432) (hg : ∀ i < N,g i < 33554432) :
    psub (enc N (fun _=>33554432)) (enc N f) (enc N g) = enc N (fun i=>f i-g i) := by
  let t:=fun i=>f i+33554432-g i
  let b:=fun i=>if g i≤f i then 1 else 0
  have tlt (i : ℕ) (hi : i < N) : t i < 67108864 := by dsimp [t];have:=hf i hi;omega
  have bound (i : ℕ) (hi : i < N) : g i≤f i+33554432 := by have:=hg i hi;omega
  have big : enc N f+enc N (fun _=>33554432)-enc N g=enc N t := by rw [enc_add,enc_sub _ _ bound]
  have sign : enc N t &&& enc N (fun _=>33554432) = 33554432*enc N b := by
    rw [enc_and _ _ tlt (by intros;decide),enc_mul]
    apply enc_congr;intro i hi
    rw [guard_and (tlt i hi)]
    dsimp [t,b]
    have := hg i hi
    split <;> split <;> omega
  have shift : (33554432*enc N b) >>> 25 = enc N b := by
    rw [Nat.shiftRight_eq_div_pow];change 33554432*enc N b/33554432=enc N b;omega
  have mask : 33554432*enc N b-enc N b=enc N (fun i=>(33554432-1)*b i) := by
    rw [enc_mul,enc_sub]
    · apply enc_congr;intro i _;dsimp [b];split <;> decide
    · intro i hi;dsimp [b];split <;> decide
  unfold psub
  dsimp only
  rw [big,sign,shift,mask,enc_and _ _ tlt (by intro i _;dsimp [b];split <;> decide)]
  apply enc_congr;intro i hi
  by_cases h:g i≤f i
  · simp only [b,h,ite_true,Nat.mul_one]
    change t i &&& (2^25-1)=_
    rw [Nat.and_two_pow_sub_one_eq_mod]
    dsimp [t];have:=hf i hi;omega
  · simp [b,h,Nat.sub_eq_zero_of_le (by omega : f i≤g i)]

end Packed

namespace Packed

private def entry (z : ℕ) : ℕ → ℕ
  | 0 => z%radix
  | i+1 => entry (z/radix) i

theorem entry_enc {n i : ℕ} {f : ℕ → ℕ} (h : i < n) (hf : ∀ j < n,f j < radix) :
    entry (enc n f) i=f i := by
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have e := hf 0 (by omega)
      simp only [enc,entry]
      change f 0 < 67108864 at e
      change (f 0+67108864*_)%67108864=f 0
      omega
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have e := hf 0 (by omega)
      change f 0 < 67108864 at e
      have d : (f 0+67108864*enc n (fun j=>f (j+1)))/67108864=enc n (fun j=>f (j+1)) := by omega
      simp only [entry,enc,d]
      exact ih (f:=fun j=>f (j+1)) (by omega) (fun j hj=>hf _ (by omega))

theorem enc_pmax {N : ℕ} (f g : ℕ → ℕ) (hf : ∀ i < N,f i < guard) (hg : ∀ i < N,g i < guard) :
    pmax (enc N (fun _=>guard)) (enc N f) (enc N g)=enc N (fun i=>max (f i) (g i)) := by
  rw [pmax,psub_enc f g hf hg,enc_add]
  apply enc_congr;intro i _;omega

theorem enc_ones (N : ℕ) : ones N=enc N (fun _=>1) := by
  have e : (radix-1)*enc N (fun _=>1)+1=radix^N := by
    induction N with
    | zero => simp [enc]
    | succ n ih =>
      rw [pow_succ,←ih];simp only [enc]
      change 67108863*(1+67108864*_)+1=(67108863*_+1)*67108864
      ring
  have pw : (1:ℕ) <<< (26*N)=radix^N := by
    rw [Nat.shiftLeft_eq,Nat.one_mul,pow_mul]
    rfl
  change (((1:ℕ) <<< (26*N))-1)/67108863=_
  rw [pw,←e]
  change (67108863*enc N (fun _=>1)+1-1)/67108863=enc N (fun _=>1)
  omega

theorem finite_enc_bound {n : ℕ} (f : ℕ → ℕ) (h : ∀ i < n,f i < radix) : enc n f < radix^n := by
  induction n generalizing f with
  | zero => simp [enc]
  | succ n ih =>
    have a:=h 0 (by omega)
    have b:=ih (fun i=>f (i+1)) (fun i hi=>h _ (by omega))
    rw [enc,pow_succ]
    change f 0 < 67108864 at a
    change f 0+67108864*enc n (fun i=>f (i+1)) < radix^n*67108864
    omega

theorem enc_join (a b : ℕ) (f : ℕ → ℕ) :
    enc (a+b) f=enc a f+radix^a*enc b (fun i=>f (a+i)) := by
  induction a generalizing f with
  | zero => simp [enc]
  | succ a ih =>
    rw [Nat.succ_add,enc,ih (fun i=>f (i+1)),enc,pow_succ]
    have k : (fun i=>f (a+i+1))=(fun i=>f (a+1+i)) := funext fun i=>congrArg f (by omega)
    rw [k];ring

theorem entry_shift (z d i : ℕ) :
    entry (z >>> (width*d)) i=entry z (d+i) := by
  induction d generalizing z with
  | zero=>simp
  | succ d ih=>
    have pw (x : ℕ) : 2^(26*x)=radix^x := by rw [pow_mul];rfl
    rw [Nat.succ_add]
    change entry (z >>> (26*(d+1))) i=entry (z/radix) (d+i)
    rw [←ih (z/radix)]
    congr 1
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,pw,pw,pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm]
end Packed

namespace DelacortePackedFast
private abbrev width : ℕ := 26
private abbrev guard : ℕ := 33554432
private abbrev radix : ℕ := 67108864
private abbrev bias : ℕ := 16777216

private def ones (N : ℕ) : ℕ := ((1 <<< (width*N))-1)/(radix-1)
private def psub (D A B : ℕ) : ℕ :=
  let t := A+D-B
  let sg := t &&& D
  t &&& (sg-(sg >>> 25))
private def pmax (D A B : ℕ) : ℕ := B+psub D A B

private def collect (N : ℕ) (v : ℕ → ℕ) : ℕ := (List.range N).reverse.foldl (fun z i => (z <<< width)+v i) 0

private def costPlane (L center p : ℕ) : ℕ :=
  if p=0 then 0 else collect (L*L) (fun z =>
    let x := (2*(z/L):ℤ)-(center:ℤ)
    let y := (2*(z%L):ℤ)-(center:ℤ)
    min bias (p*((x*x+y*y).toNat)))

private def stripes (L center p : ℕ) : ℕ × ℕ :=
  let v := fun z : ℕ =>
    let x := (2*z:ℤ)-(center:ℤ)
    min bias (p*(x*x).toNat)
  let col := collect L v
  let row := (List.range L).reverse.foldl (fun z i => (z <<< (width*L))+v i) 0
  let repCol := ones L
  let repRow := ((1 <<< (width*L*L))-1)/((1 <<< (width*L))-1)
  (row*repCol,col*repRow)

private def packStage (n L j rep G post : ℕ) (choices : List ℕ) (loss : ℕ → ℕ) (p : ℕ) : ℕ :=
  let adj := if p=0 then post else
    let (x,y) := stripes L ((j+1)*(n-1)) p
    psub G (psub G post x) y
  choices.foldl (fun z s =>
    let x := adj >>> (width*((s/n)*L+s%n))
    let a := if loss s=0 then x else psub G x (rep*loss s)
    pmax G z a) 0

private def packedSuffix (n L rep G : ℕ) (choices : ℕ → List ℕ) (loss : ℕ → ℕ → ℕ) (p : ℕ → ℕ)
    (j : ℕ) : ℕ → ℕ
  | 0 => bias*rep
  | k+1 => let post := packedSuffix n L rep G choices loss p (j+1) k
           packStage n L j rep G post (choices j) (loss j) (p j)

private def packedScore (n k : ℕ) (choices : ℕ → List ℕ) (loss : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (rowSum : ℤ) : ℤ :=
  let L := k*(n-1)+1
  let R := ones (L*L)
  rowSum + ((packedSuffix n L R (guard*R) choices loss p 0 k % radix : ℕ):ℤ) - (bias:ℤ)
end DelacortePackedFast

namespace Packed

private def series (b n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ Finset.range n,f i*b^i

theorem series_step (b n : ℕ) (f : ℕ → ℕ) :
    series b (n+1) f = series b n f + f n*b^n := Finset.sum_range_succ _ _

theorem enc_series (n : ℕ) (f : ℕ → ℕ) : enc n f=series radix n f := by
  induction n generalizing f with
  | zero=>simp [enc,series]
  | succ n ih=>
    rw [enc,ih]
    simp only [series]
    rw [Finset.sum_range_succ']
    simp only [pow_zero,mul_one]
    rw [show (∑ i ∈ Finset.range n,f (i+1)*radix^(i+1)) =
        radix*(∑ i ∈ Finset.range n,f (i+1)*radix^i) by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _;rw [pow_succ];ring]
    simp [series,add_comm]

theorem collect_series (w n : ℕ) (f : ℕ → ℕ) (init : ℕ) :
    (List.range n).reverse.foldl (fun z i=>(z <<< w)+f i) init =
      series (2^w) n f+(2^w)^n*init := by
  induction n generalizing init with
  | zero=>simp [series]
  | succ n ih=>
    rw [List.range_succ,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.foldl_cons]
    rw [ih,series_step,Nat.shiftLeft_eq,pow_succ]
    ring

theorem block_product {L : ℕ} (hL : 0 < L) (n : ℕ) (f g : ℕ → ℕ) :
    enc (n*L) (fun t=> f (t/L)*g (t%L)) = series (radix^L) n f * enc L g := by
  induction n with
  | zero=>simp [series,enc]
  | succ n ih=>
    rw [Nat.succ_mul,enc_join,ih,series_step]
    have last : enc L (fun i=>f ((n*L+i)/L)*g ((n*L+i)%L))=f n*enc L g := by
      rw [enc_mul]
      apply enc_congr;intro i hi
      have d : (n*L+i)/L=n := by rw [Nat.mul_comm n L,Nat.mul_add_div hL,Nat.div_eq_of_lt hi,Nat.add_zero]
      have m : (n*L+i)%L=i := by simp [Nat.add_mod,Nat.mod_eq_of_lt hi]
      rw [d,m]
    rw [last,show radix^(n*L)=(radix^L)^n by rw [←pow_mul,Nat.mul_comm]]
    ring

theorem geometric_reps {a : ℕ} (ha : 1 < a) (n : ℕ) :
    (a^n-1)/(a-1)=series a n (fun _=>1) := by
  obtain ⟨b,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  subst a
  have t : b*series (b+1) n (fun _=>1)+1=(b+1)^n := by
    induction n with
    | zero=>simp [series]
    | succ n ih=>
      rw [series_step,pow_succ,←ih]
      ring
  rw [←t];simp [Nat.mul_div_cancel_left _ (by omega : 0 < b)]

private def axisPenalty (center p z : ℕ) : ℕ :=
  let x := (2*z:ℤ)-(center:ℤ)
  min bias (p*(x*x).toNat)

theorem stripes_row {L : ℕ} (hL : 0 < L) (center p : ℕ) :
    (DelacortePackedFast.stripes L center p).1 =
      enc (L*L) (fun t=>axisPenalty center p (t/L)) := by
  unfold DelacortePackedFast.stripes
  dsimp only
  rw [collect_series]
  simp only [mul_zero,add_zero]
  change series (2^(width*L)) L (axisPenalty center p) * ones L = _
  rw [enc_ones,show 2^(width*L)=radix^L by rw [pow_mul];rfl]
  simpa using (block_product hL L (axisPenalty center p) (fun _=>1)).symm

theorem stripes_col {L : ℕ} (hL : 0 < L) (center p : ℕ) :
    (DelacortePackedFast.stripes L center p).2 =
      enc (L*L) (fun t=>axisPenalty center p (t%L)) := by
  unfold DelacortePackedFast.stripes DelacortePackedFast.collect
  dsimp only
  rw [collect_series]
  simp only [mul_zero,add_zero]
  change series radix L (axisPenalty center p) *
      ((((1:ℕ) <<< (width*L*L))-1)/(((1:ℕ) <<< (width*L))-1)) = _
  have p1 : ((1:ℕ) <<< (width*L))=radix^L := by rw [Nat.shiftLeft_eq,Nat.one_mul,pow_mul];rfl
  have p2 : ((1:ℕ) <<< (width*L*L))=(radix^L)^L := by rw [Nat.shiftLeft_eq,Nat.one_mul,pow_mul,pow_mul];rfl
  have h : 1 < radix^L := one_lt_pow₀ (by decide) (by omega)
  rw [p1,p2,geometric_reps h L,←enc_series,Nat.mul_comm]
  simpa using (block_product hL L (fun _=>1) (axisPenalty center p)).symm
end Packed

namespace Packed

theorem entry_radix (z i : ℕ) : entry z i < radix := by
  induction i generalizing z with
  | zero=>exact Nat.mod_lt _ (by decide)
  | succ i ih=>exact ih _

theorem entry_zero (i : ℕ) : entry 0 i=0 := by induction i with
  | zero=>rfl
  | succ i ih=>simpa [entry] using ih

theorem enc_entry {n z : ℕ} (h : z < radix^n) : enc n (entry z)=z := by
  induction n generalizing z with
  | zero=>simp at h;simp [enc,h]
  | succ n ih=>
    have q : z/radix < radix^n := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    rw [enc]
    change z%radix+radix*enc n (entry (z/radix))=z
    rw [ih q];exact Nat.mod_add_div _ _

theorem entry_beyond {n z i : ℕ} (bound : z < radix^n) (outside : n ≤ i) : entry z i=0 := by
  induction n generalizing z i with
  | zero=>simp at bound;simp [bound,entry_zero]
  | succ n ih=>
    cases i with
    | zero=>omega
    | succ i=>
      have q : z/radix < radix^n := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using bound)
      exact ih (z:=z/radix) (i:=i) q (by omega)

/-- Only genuine grid lanes may hold reward; outside bits are zero. -/
private def Bounded (N z : ℕ) := z < radix^N ∧ ∀ i < N,entry z i≤bias

theorem bounded_enc {N : ℕ} (f : ℕ → ℕ) (hf : ∀ i < N,f i≤bias) : Bounded N (enc N f) := by
  have b : ∀ i < N,f i < radix := fun i hi => lt_of_le_of_lt (hf i hi) (by decide)
  exact ⟨finite_enc_bound f b,fun i hi=>by rw [entry_enc hi b];exact hf i hi⟩

theorem bounded_zero (N : ℕ) : Bounded N 0 := ⟨pow_pos (by decide) _,fun i _=>by simp [entry_zero]⟩

theorem bounded_shift {N z : ℕ} (h : Bounded N z) (d : ℕ) : Bounded N (z >>> (width*d)) := by
  constructor
  · exact lt_of_le_of_lt (Nat.shiftRight_le _ _) h.1
  · intro i _
    rw [entry_shift]
    by_cases b:d+i < N
    · exact h.2 _ b
    · simp [entry_beyond h.1 (Nat.le_of_not_gt b)]

theorem psub_semantic {N a b : ℕ} (ha : Bounded N a) (hb : Bounded N b) :
    psub (guard*ones N) a b=enc N (fun i=>entry a i-entry b i) := by
  have hglt (x : ℕ) (hx : Bounded N x) : ∀ i < N,entry x i < guard :=
    fun i hi=>lt_of_le_of_lt (hx.2 i hi) (by decide)
  have h:=psub_enc (entry a) (entry b) (hglt _ ha) (hglt _ hb)
  rw [enc_entry ha.1,enc_entry hb.1] at h
  rw [enc_ones,enc_mul]
  simpa only [Nat.mul_one] using h

theorem pmax_semantic {N a b : ℕ} (ha : Bounded N a) (hb : Bounded N b) :
    pmax (guard*ones N) a b=enc N (fun i=>max (entry a i) (entry b i)) := by
  have hglt (x : ℕ) (hx : Bounded N x) : ∀ i < N,entry x i < guard :=
    fun i hi=>lt_of_le_of_lt (hx.2 i hi) (by decide)
  have h:=enc_pmax (entry a) (entry b) (hglt _ ha) (hglt _ hb)
  rw [enc_entry ha.1,enc_entry hb.1] at h
  rw [enc_ones,enc_mul]
  simpa only [Nat.mul_one] using h

theorem bounded_psub {N a b : ℕ} (ha : Bounded N a) (hb : Bounded N b) :
    Bounded N (psub (guard*ones N) a b) := by
  rw [psub_semantic ha hb];exact bounded_enc _ (fun i hi=>le_trans (Nat.sub_le ..) (ha.2 i hi))

theorem bounded_pmax {N a b : ℕ} (ha : Bounded N a) (hb : Bounded N b) :
    Bounded N (pmax (guard*ones N) a b) := by
  rw [pmax_semantic ha hb];exact bounded_enc _ (fun i hi=>max_le (ha.2 i hi) (hb.2 i hi))

theorem entry_psub {N a b i : ℕ} (ha : Bounded N a) (hb : Bounded N b) (hi : i < N) :
    entry (psub (guard*ones N) a b) i=entry a i-entry b i := by
  rw [psub_semantic ha hb,entry_enc hi (fun j _=>lt_of_le_of_lt (Nat.sub_le ..) (entry_radix a j))]

theorem entry_pmax {N a b i : ℕ} (ha : Bounded N a) (hb : Bounded N b) (hi : i < N) :
    entry (pmax (guard*ones N) a b) i=max (entry a i) (entry b i) := by
  rw [pmax_semantic ha hb,entry_enc hi (fun j _=>max_lt (entry_radix a j) (entry_radix b j))]

end Packed

namespace Packed

theorem const_bound {N c : ℕ} (hc : c≤bias) : Bounded N (ones N*c) := by
  rw [Nat.mul_comm,enc_ones,enc_mul]
  exact bounded_enc _ (fun _ _=>by simpa using hc)

theorem const_value {N c i : ℕ} (hc : c≤bias) (hi : i < N) : entry (ones N*c) i=c := by
  rw [Nat.mul_comm,enc_ones,enc_mul,entry_enc hi]
  · simp
  · intro j _;simp;exact lt_of_le_of_lt hc (by decide)

private def adjust (L center p z : ℕ) :=
  if p=0 then z else
    let (x,y):=DelacortePackedFast.stripes L center p
    psub (guard*ones (L*L)) (psub (guard*ones (L*L)) z x) y

theorem adjust_cell {L z : ℕ} (hL : 0 < L) (hz : Bounded (L*L) z) (center p : ℕ) :
    Bounded (L*L) (adjust L center p z) ∧
    ∀ i < L*L,entry (adjust L center p z) i =
      entry z i - axisPenalty center p (i/L) - axisPenalty center p (i%L) := by
  by_cases hp:p=0
  · subst p;simp [adjust,axisPenalty,hz]
  let f:=fun t=>axisPenalty center p (t/L); let g:=fun t=>axisPenalty center p (t%L)
  have hf (i : ℕ) : f i≤bias:=min_le_left ..;have hg (i : ℕ) : g i≤bias:=min_le_left ..
  have Bf:=bounded_enc (N:=L*L) f (fun i _=>hf i)
  have Bg:=bounded_enc (N:=L*L) g (fun i _=>hg i)
  have e : adjust L center p z =
    psub (guard*ones (L*L)) (psub (guard*ones (L*L)) z (enc (L*L) f)) (enc (L*L) g) := by
    simp only [adjust,hp,ite_false]
    rw [stripes_row hL,stripes_col hL]
  rw [e]
  refine ⟨bounded_psub (bounded_psub hz Bf) Bg,?_⟩
  intro i hi
  rw [entry_psub (bounded_psub hz Bf) Bg hi,entry_psub hz Bf hi,
      entry_enc hi (fun i _=>lt_of_le_of_lt (hf i) (by decide)),
      entry_enc hi (fun i _=>lt_of_le_of_lt (hg i) (by decide))]

private def translate (n L s loss z : ℕ) :=
  let x:=z >>> (width*((s/n)*L+s%n))
  if loss=0 then x else psub (guard*ones (L*L)) x (ones (L*L)*loss)

theorem translate_cell {n L z : ℕ} (hz : Bounded (L*L) z) (s c : ℕ) (hc : c≤bias) :
    Bounded (L*L) (translate n L s c z) ∧ ∀ i < L*L,
      entry (translate n L s c z) i = entry z ((s/n*L+s%n)+i)-c := by
  let d:=s/n*L+s%n
  have hs:=bounded_shift hz d
  by_cases e:c=0
  · subst c;simpa [translate,d,entry_shift] using And.intro hs
      (fun i (_:i < L*L)=>entry_shift z d i)
  have b:=const_bound (N:=L*L) hc
  simp only [translate,e,ite_false]
  refine ⟨bounded_psub hs b,?_⟩
  intro i hi
  rw [entry_psub hs b hi,const_value hc hi,entry_shift]

theorem fold_cover (N : ℕ) (xs : List ℕ) (val : ℕ → ℕ) (start : ℕ)
    (ok : ∀ s∈xs,Bounded N (val s)) (bs : Bounded N start) :
    let r:=xs.foldl (fun z s=>pmax (guard*ones N) z (val s)) start
    Bounded N r ∧ (∀ i < N,entry start i≤entry r i) ∧
      ∀ s∈xs,∀ i < N,entry (val s) i≤entry r i := by
  induction xs generalizing start with
  | nil=>simp [bs]
  | cons h t ih=>
    have bh:=ok h (by simp)
    have later:=ih (pmax (guard*ones N) start (val h))
      (fun s hs=>ok s (by simp [hs])) (bounded_pmax bs bh)
    refine ⟨later.1,?_,?_⟩
    · intro i hi
      have a:=later.2.1 i hi
      rw [entry_pmax bs bh hi] at a
      exact (le_max_left ..).trans a
    · intro s hs i hi
      rcases List.mem_cons.mp hs with rfl|hm
      · have a:=later.2.1 i hi
        rw [entry_pmax bs bh hi] at a
        exact (le_max_right ..).trans a
      · exact later.2.2 s hm i hi

theorem stage_bound {n L z : ℕ} (hL : 0 < L) (hz : Bounded (L*L) z) (j : ℕ)
    (xs : List ℕ) (loss : ℕ → ℕ) (p : ℕ) (hc : ∀ s∈xs,loss s≤bias) :
    let r:=DelacortePackedFast.packStage n L j (ones (L*L)) (guard*ones (L*L)) z xs loss p
    Bounded (L*L) r ∧ ∀ s∈xs,∀ i, let q:=s/n*L+s%n+i
      i < L*L → q < L*L → entry z q - axisPenalty ((j+1)*(n-1)) p (q/L) -
        axisPenalty ((j+1)*(n-1)) p (q%L) - loss s ≤ entry r i := by
  let adj:=adjust L ((j+1)*(n-1)) p z
  have a:=adjust_cell hL hz ((j+1)*(n-1)) p
  let val:=fun s=>translate n L s (loss s) adj
  have fc:=fold_cover (L*L) xs val 0 (fun s hs=>(translate_cell (n:=n) a.1 s _ (hc s hs)).1) (bounded_zero _)
  refine ⟨fc.1,?_⟩
  intro s hs i
  dsimp only
  intro hi hq
  have x:=fc.2.2 s hs i hi
  have y:=(translate_cell (n:=n) a.1 s _ (hc s hs)).2 i hi
  have b:=a.2 _ hq
  change entry (translate n L s (loss s) adj) i≤_ at x
  rw [y,b] at x
  exact x
end Packed

namespace Packed

/-- Move a prefix grid by a site's nonnegative coordinate and discard lanes
strictly above the full grid. For any genuine source/destination pair the
truncation does nothing to the corresponding lane. -/
private def leftFill (N d z : ℕ) := (z <<< (width*d)) % (1 <<< (width*N))

theorem entry_div_pow (z i : ℕ) : entry z i=z/(radix^i)%radix := by
  induction i generalizing z with
  | zero=>simp [entry]
  | succ i ih=>
    rw [entry,ih,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm radix (radix^i)]

theorem low_word {N z i : ℕ} (hi:i < N) : entry (z % radix^N) i=entry z i := by
  let r:=N-(i+1);have hr : N=(i+1)+r := by dsimp [r];omega
  rw [entry_div_pow,entry_div_pow]
  have ed : radix^N=(radix^i*radix)*radix^r := by rw [hr,pow_add,pow_succ]
  have pp : 0 < radix^i:=pow_pos (by decide) _
  have per : radix^N/(radix^i)=radix*radix^r := by rw [ed,Nat.mul_assoc,Nat.mul_div_cancel_left _ pp]
  have decomposition:=Nat.mod_add_div z (radix^N)
  have e : z/(radix^i) = (z%radix^N)/(radix^i)+radix*(radix^r*(z/(radix^N))) := by
    calc
      z/(radix^i)=(z%radix^N+radix^N*(z/radix^N))/(radix^i) := by rw [decomposition]
      _ = _ := by
        rw [show radix^N*(z/radix^N) = (radix^i)*(radix*(radix^r*(z/radix^N))) by
          conv_lhs => lhs;rw [ed]
          ring]
        rw [Nat.add_mul_div_left _ _ pp]
  rw [e,Nat.add_mod];simp

theorem left_observe (N d z i : ℕ) (hi:i+d < N) : entry (leftFill N d z) (i+d)=entry z i := by
  have pp (t : ℕ) : ((1:ℕ) <<< (width*t))=radix^t := by rw [Nat.shiftLeft_eq,Nat.one_mul,pow_mul];rfl
  simp only [leftFill,pp,low_word hi,Nat.shiftLeft_eq,pow_mul]
  rw [entry_div_pow,entry_div_pow,pow_add]
  change (z*radix^d)/(radix^i*radix^d)%radix=_
  rw [Nat.mul_div_mul_right _ _ (pow_pos (by decide : 0 < radix) _)]

theorem small_left {N z : ℕ} (hz : Bounded N z) (d : ℕ) : Bounded N (leftFill N d z) := by
  have pp (t : ℕ) : ((1:ℕ) <<< (width*t))=radix^t := by rw [Nat.shiftLeft_eq,Nat.one_mul,pow_mul];rfl
  constructor
  · unfold leftFill;rw [pp];exact Nat.mod_lt _ (pow_pos (by decide : 0 < radix) _)
  · intro i hi
    by_cases le : d ≤ i
    · have e : i=i-d+d:=by omega
      conv_lhs => arg 2;rw [e]
      rw [left_observe _ _ _ _ (by omega)];exact hz.2 _ (by omega)
    · have e : d=(i+1)+(d-(i+1)) := by omega
      have v : entry (leftFill N d z) i=0 := by
        simp only [leftFill,pp,low_word hi,entry_div_pow,Nat.shiftLeft_eq,pow_mul]
        change z*radix^d/radix^i%radix=0
        rw [e,pow_add,pow_succ]
        rw [show z * (radix ^ i * radix * radix ^ (d - (i+1))) =
            (radix^i)*(radix*(z*radix^(d-(i+1)))) by ring]
        rw [Nat.mul_div_cancel_left _ (pow_pos (by decide : 0 < radix) _)]
        simp
      omega
end Packed

namespace Packed

private def evalRest (n L : ℕ) (choices : ℕ → List ℕ) (loss : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (j l : ℕ) :=
  DelacortePackedFast.packedSuffix n L (ones (L*L)) (guard*ones (L*L)) choices loss p j l

theorem bounded_rest {n L : ℕ} (hL : 0 < L) (choices : ℕ → List ℕ) (loss : ℕ → ℕ → ℕ)
    (p : ℕ → ℕ) (j l : ℕ) (cap : ∀ t s,s∈choices t → loss t s≤bias) :
    Bounded (L*L) (evalRest n L choices loss p j l) := by
  induction l generalizing j with
  | zero=>
    change Bounded _ (bias*ones _)
    simpa only [Nat.mul_comm bias (ones (L*L))] using const_bound (N:=L*L) (le_refl bias)
  | succ l ih=>
    exact (stage_bound (n:=n) hL (ih (j+1)) j (choices j) (loss j) (p j) (cap j)).1

private def stepLoss (n L : ℕ) (q pos : ℕ → ℕ) (loss : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (i : ℕ) :=
  axisPenalty ((i+1)*(n-1)) (p i) (pos (i+1)/L)+
    axisPenalty ((i+1)*(n-1)) (p i) (pos (i+1)%L)+loss i (q i)

theorem packed_path {n L : ℕ} (hL : 0 < L) (q pos : ℕ → ℕ) (choices : ℕ → List ℕ)
    (loss : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (j l : ℕ)
    (cap : ∀ t s,s∈choices t → loss t s≤bias)
    (legal : ∀ i < j+l,q i∈choices i)
    (inside : ∀ i≤j+l,pos i < L*L)
    (next : ∀ i < j+l,pos (i+1)=(q i/n)*L+q i%n+pos i) :
    bias ≤ entry (evalRest n L choices loss p j l) (pos j) +
      ∑ i ∈ Finset.range l,stepLoss n L q pos loss p (j+i) := by
  induction l generalizing j with
  | zero=>
    simp only [Finset.range_zero,Finset.sum_empty,Nat.add_zero]
    change bias≤entry (bias*ones _) (pos j)
    rw [Nat.mul_comm,const_value (le_refl bias) (inside _ (by omega))]
  | succ l ih=>
    have later:=ih (j+1) (fun i hi=>legal i (by omega))
      (fun i hi=>inside i (by omega)) (fun i hi=>next i (by omega))
    have bv:=bounded_rest (n:=n) hL choices loss p (j+1) l cap
    have edge:=(stage_bound (n:=n) hL bv j (choices j) (loss j) (p j) (cap j)).2
      (q j) (legal j (by omega)) (pos j) (inside j (by omega))
    have st:=next j (by omega)
    rw [←st] at edge
    have bound:=edge (inside (j+1) (by omega))
    have trail : (∑ i ∈ Finset.range l,stepLoss n L q pos loss p (j+(i+1)))=
        ∑ i ∈ Finset.range l,stepLoss n L q pos loss p (j+1+i) :=
      Finset.sum_congr rfl (fun i _=>congrArg (stepLoss n L q pos loss p) (by omega))
    rw [Finset.sum_range_succ',trail]
    simp only [Nat.add_zero]
    change bias≤entry (DelacortePackedFast.packStage n L j (ones (L*L)) (guard*ones (L*L))
      (evalRest n L choices loss p (j+1) l) (choices j) (loss j) (p j)) (pos j)+_
    have one : stepLoss n L q pos loss p j =
      axisPenalty ((j+1)*(n-1)) (p j) (pos (j+1)/L)+axisPenalty ((j+1)*(n-1)) (p j) (pos (j+1)%L)+loss j (q j) := rfl
    rw [one]
    omega
end Packed

namespace Packed

private def advance (n L s c z : ℕ) :=
  let x:=leftFill (L*L) (s/n*L+s%n) z
  if c=0 then x else psub (guard*ones (L*L)) x (ones (L*L)*c)

theorem advance_cell {n L z : ℕ} (hz : Bounded (L*L) z) (s c : ℕ) (hc : c≤bias) :
    Bounded (L*L) (advance n L s c z) ∧ ∀ i, i+(s/n*L+s%n) < L*L →
      entry (advance n L s c z) (i+(s/n*L+s%n))=entry z i-c := by
  have hx:=small_left hz (s/n*L+s%n)
  by_cases e:c=0
  · subst c;refine ⟨by simpa [advance] using hx,?_⟩
    intro i h;simp [advance,left_observe _ _ _ _ h]
  · simp only [advance,e,ite_false]
    have hb:=const_bound (N:=L*L) hc
    refine ⟨bounded_psub hx hb,?_⟩;intro i hi
    rw [entry_psub hx hb hi,const_value hc hi,left_observe _ _ _ _ hi]

private def forwardStage (n L j : ℕ) (xs : List ℕ) (loss : ℕ → ℕ) (p z : ℕ) : ℕ :=
  adjust L ((j+1)*(n-1)) p (xs.foldl (fun a s=>
    pmax (guard*ones (L*L)) a (advance n L s (loss s) z)) 0)

theorem forward_cell {n L z : ℕ} (hL : 0 < L) (hz : Bounded (L*L) z) (j : ℕ)
    (xs : List ℕ) (loss : ℕ → ℕ) (p : ℕ) (hc : ∀ s∈xs,loss s≤bias) :
    Bounded (L*L) (forwardStage n L j xs loss p z) ∧ ∀ s∈xs,∀ i,let q:=i+(s/n*L+s%n)
      q < L*L → entry z i-loss s-axisPenalty ((j+1)*(n-1)) p (q/L)-
        axisPenalty ((j+1)*(n-1)) p (q%L) ≤ entry (forwardStage n L j xs loss p z) q := by
  let val:=fun s=>advance n L s (loss s) z
  have fc:=fold_cover (L*L) xs val 0 (fun s hs=>(advance_cell hz s _ (hc s hs)).1) (bounded_zero _)
  have ac:=adjust_cell hL fc.1 ((j+1)*(n-1)) p
  refine ⟨ac.1,?_⟩;intro s hs i;dsimp only;intro hq
  have a:=fc.2.2 s hs _ hq
  have b:=(advance_cell (n:=n) hz s _ (hc s hs)).2 i hq
  change entry (advance n L s (loss s) z) _≤_ at a
  rw [b] at a
  have e:=ac.2 _ hq
  change _ ≤ entry (adjust ..) _
  rw [e]
  omega

private def evalPrefix (n L : ℕ) (choices : ℕ → List ℕ) (loss : ℕ → ℕ → ℕ) (p : ℕ → ℕ) : ℕ → ℕ
  | 0=>bias
  | j+1=>forwardStage n L j (choices j) (loss j) (p j) (evalPrefix n L choices loss p j)

theorem entry_le (z i : ℕ) : entry z i≤z := by
  induction i generalizing z with
  | zero=>exact Nat.mod_le _ _
  | succ i ih=>exact (ih _).trans (Nat.div_le_self _ _)

theorem seed_small {N : ℕ} (hN : 0 < N) : Bounded N bias := by
  have h : radix^1≤radix^N:=Nat.pow_le_pow_right (by decide) (by omega)
  have b : bias < radix^1:=by decide
  exact ⟨lt_of_lt_of_le b h,fun _ _=>entry_le _ _⟩

theorem bounded_prefix {n L : ℕ} (hL : 0 < L) (choices : ℕ → List ℕ) (loss : ℕ → ℕ → ℕ)
    (p : ℕ → ℕ) (j : ℕ) (cap : ∀ t s,s∈choices t → loss t s≤bias) :
    Bounded (L*L) (evalPrefix n L choices loss p j) := by
  induction j with
  | zero=>exact seed_small (Nat.mul_pos hL hL)
  | succ j ih=>exact (forward_cell hL ih j _ _ _ (cap j)).1

theorem prefix_path {n L : ℕ} (hL : 0 < L) (q pos : ℕ → ℕ) (choices : ℕ → List ℕ)
    (loss : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (j : ℕ) (zero : pos 0=0)
    (cap : ∀ t s,s∈choices t → loss t s≤bias)
    (legal : ∀ i < j,q i∈choices i)
    (inside : ∀ i≤j,pos i < L*L)
    (next : ∀ i < j,pos (i+1)=(q i/n)*L+q i%n+pos i) :
    bias ≤ entry (evalPrefix n L choices loss p j) (pos j) +
      ∑ i ∈ Finset.range j,stepLoss n L q pos loss p i := by
  induction j with
  | zero=>simp [evalPrefix,zero,entry,bias,radix]
  | succ j ih=>
    have old:=ih (fun i hi=>legal i (by omega)) (fun i hi=>inside i (by omega))
      (fun i hi=>next i (by omega))
    have bf:=bounded_prefix (n:=n) hL choices loss p j cap
    have c:=(forward_cell (n:=n) hL bf j (choices j) (loss j) (p j) (cap j)).2
      (q j) (legal j (by omega)) (pos j)
    have e : pos j+(q j/n*L+q j%n)=pos (j+1) := by rw [next j (by omega)];omega
    rw [e] at c
    have keep:=c (inside _ (by omega))
    rw [Finset.sum_range_succ]
    change bias ≤ entry (forwardStage n L j _ _ _ _) _ + _
    have one : stepLoss n L q pos loss p j =
      axisPenalty ((j+1)*(n-1)) (p j) (pos (j+1)/L)+axisPenalty ((j+1)*(n-1)) (p j) (pos (j+1)%L)+loss j (q j) := rfl
    rw [one];omega
end Packed

namespace Packed

private def complement (N z : ℕ) : ℕ := bias*ones N-z
theorem complement_repr {N z : ℕ} (hz : Bounded N z) :
    complement N z=enc N (fun i=>bias-entry z i) := by
  unfold complement
  rw [enc_ones,enc_mul]
  conv_lhs=>rhs;rw [←enc_entry hz.1]
  simpa only [Nat.mul_one] using enc_sub (N:=N) (fun _=>bias) (entry z) hz.2

theorem complement_small {N z : ℕ} (hz : Bounded N z) : Bounded N (complement N z) := by
  rw [complement_repr hz];exact bounded_enc _ (fun i _=>Nat.sub_le ..)

private def combine (N a b : ℕ) := psub (guard*ones N) a (complement N b)

theorem combine_value {N a b : ℕ} (ha : Bounded N a) (hb : Bounded N b) :
    Bounded N (combine N a b) ∧ ∀ i < N,entry (combine N a b) i=
      entry a i-(bias-entry b i) := by
  unfold combine
  refine ⟨bounded_psub ha (complement_small hb),?_⟩
  intro i hi
  rw [entry_psub ha (complement_small hb) hi,complement_repr hb,
      entry_enc hi (fun _ _=>lt_of_le_of_lt (Nat.sub_le ..) (by decide : bias < radix))]

private def maxima (N z : ℕ) : ℕ → ℕ
  | 0=>z
  | j+1=>let a:=maxima N z j
         pmax (guard*ones N) a (a >>> (width*(2^j)))

theorem maxima_bounded {N z : ℕ} (h : Bounded N z) (j : ℕ) : Bounded N (maxima N z j) := by
  induction j with
  | zero=>exact h
  | succ j ih=>exact bounded_pmax ih (bounded_shift ih _)

theorem maxima_covers {N z : ℕ} (h : Bounded N z) (j i k : ℕ) (bound : i+k < N) (range : k < 2^j) :
    entry z (i+k)≤entry (maxima N z j) i := by
  induction j generalizing i k with
  | zero=>
    have : k=0:=by simpa using range
    simp [this,maxima]
  | succ j ih=>
    have small:=maxima_bounded h j
    have hi : i < N:=by omega
    rw [maxima,entry_pmax small (bounded_shift small _) hi,entry_shift]
    by_cases e:k < 2^j
    · exact (ih i k bound e).trans (le_max_left ..)
    · have r : k-2^j < 2^j:=by rw [pow_succ] at range;omega
      have fit : 2^j+i+(k-2^j)=i+k:=by omega
      have l:=ih (2^j+i) (k-2^j) (by omega) r
      rw [fit] at l;exact l.trans (le_max_right ..)

theorem max_from_pair {N a b : ℕ} (ha : Bounded N a) (hb : Bounded N b) (e : ℕ)
    (span : N≤2^e) (i : ℕ) (hi : i < N) :
    entry a i+entry b i ≤ bias+entry (maxima N (combine N a b) e) 0 := by
  have c:=combine_value ha hb
  have z:=maxima_covers c.1 e 0 i (by omega) (by omega)
  rw [Nat.zero_add,c.2 i hi] at z
  have h:=hb.2 i hi
  omega

end Packed

open FiniteBounds
namespace Packed

theorem axis_penalty_le (p t x : ℕ) :
    (axisPenalty t p x:ℤ) ≤ (p:ℤ)*(2*(x:ℤ)-(t:ℤ))^2 := by
  let v:=2*(x:ℤ)-(t:ℤ)
  have a : 0≤v*v := mul_self_nonneg v
  have b : axisPenalty t p x≤p*(v*v).toNat := min_le_right _ _
  have c:=Int.ofNat_le.mpr b
  simpa only [Int.natCast_mul,Int.toNat_of_nonneg a,pow_two,v] using c

private def loc (n L : ℕ) (q : ℕ → ℕ) (t : ℕ) := prefixRow n q t*L+prefixCol n q t

/-- An exact 2D upper bound for every permitted label placement. The packed lanes
operate on positions of centroid sums, not hypothetical representative boards. -/
theorem packed_group_upper {n k : ℕ} (hn : 0 < n) (q : ℕ → ℕ) (choices : ℕ → List ℕ)
    (w : ℕ → ℕ → ℤ) (row : ℕ → ℤ) (loss : ℕ → ℕ → ℕ) (p : ℕ → ℕ)
    (legal : ∀ i < k,q i < n*n ∧ q i∈choices i)
    (cap : ∀ i s,s∈choices i → loss i s≤bias)
    (budget : ∀ i < k,w i (q i)≤row i-(loss i (q i):ℤ)) :
    (∑ i ∈ Finset.range k,placementGain n q w (fun i=>(p i:ℤ)) i) ≤
      DelacortePackedFast.packedScore n k choices loss p (∑ i ∈ Finset.range k,row i) := by
  let L:=sideLength n k
  have hL : 0 < L := by simp [L,sideLength]
  have coord (i : ℕ) (hi : i≤k) : prefixRow n q i < L ∧ prefixCol n q i < L := by
    have b:=prefix_fits_grid (t:=i) hn q (fun j hj=>(legal j (by omega)).1)
    have h : sideLength n i≤L:=Nat.add_le_add_right (Nat.mul_le_mul_right (n-1) hi) 1
    exact ⟨lt_of_lt_of_le b.1 h,lt_of_lt_of_le b.2 h⟩
  have inside (i : ℕ) (hi:i≤k) : loc n L q i < L*L := calc
    _ < prefixRow n q i*L+L:=Nat.add_lt_add_left (coord i hi).2 _
    _ = (prefixRow n q i+1)*L := by rw [Nat.add_mul];simp
    _ ≤ _:=Nat.mul_le_mul_right L (by have:=(coord i hi).1;omega)
  have next (i : ℕ) : loc n L q (i+1)=q i/n*L+q i%n+loc n L q i := by
    unfold loc prefixRow prefixCol
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.add_mul]
    omega
  have h:=packed_path hL q (loc n L q) choices loss p 0 k cap
    (fun i hi=>(legal i (by omega)).2) (fun i hi=>inside i (by omega)) (fun i _=>next i)
  have root : loc n L q 0=0 := by simp [loc,prefixRow,prefixCol]
  rw [root] at h
  simp only [Nat.zero_add] at h
  have each (i : ℕ) (hi : i < k) : placementGain n q w (fun j=>(p j:ℤ)) i +
      (stepLoss n L q (loc n L q) loss p i:ℤ) ≤ row i := by
    have c:=coord (i+1) (by omega)
    have d : loc n L q (i+1)/L=prefixRow n q (i+1) := by
      unfold loc; rw [Nat.mul_comm _ L,Nat.mul_add_div hL,Nat.div_eq_of_lt c.2,Nat.add_zero]
    have e : loc n L q (i+1)%L=prefixCol n q (i+1) := by
      simp [loc,Nat.add_mod,Nat.mod_eq_of_lt c.2]
    have x:=axis_penalty_le (p i) ((i+1)*(n-1)) (prefixRow n q (i+1))
    have y:=axis_penalty_le (p i) ((i+1)*(n-1)) (prefixCol n q (i+1))
    have z:=budget i hi
    simp only [placementGain,penaltyAt,stepLoss,d,e,Int.natCast_add,mul_add]
    omega
  have a:=Finset.sum_le_sum (s:=Finset.range k) (fun i hi=>each i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib] at a
  have z:=Int.ofNat_le.mpr h
  simp only [Int.natCast_add,Nat.cast_sum] at z
  change _≤(∑ i ∈ Finset.range k,row i)+(entry (evalRest n L choices loss p 0 k) 0:ℤ)-(bias:ℤ)
  omega
end Packed

open FiniteBounds
namespace Packed

private def joinCell (n L j s e pre post c p : ℕ) :=
  let adj:=adjust L ((j+1)*(n-1)) p post
  let after:=translate n L s c adj
  entry (maxima (L*L) (combine (L*L) pre after) e) 0

private def pinnedReward (n L k j s e : ℕ) (choices : ℕ → List ℕ) (loss : ℕ → ℕ → ℕ) (p : ℕ → ℕ) :=
  joinCell n L j s e (evalPrefix n L choices loss p j)
    (evalRest n L choices loss p (j+1) (k-(j+1))) (loss j s) (p j)

theorem pinned_path {n L k j : ℕ} (hL : 0 < L) (hj : j < k) (e : ℕ) (span : L*L≤2^e)
    (q pos : ℕ → ℕ) (choices : ℕ → List ℕ) (loss : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (zero : pos 0=0)
    (cap : ∀ t s,s∈choices t → loss t s≤bias)
    (legal : ∀ i < k,q i∈choices i) (inside : ∀ i≤k,pos i < L*L)
    (next : ∀ i < k,pos (i+1)=q i/n*L+q i%n+pos i) :
    bias ≤ pinnedReward n L k j (q j) e choices loss p +
      ∑ i ∈ Finset.range k,stepLoss n L q pos loss p i := by
  let l:=k-(j+1)
  have len : j+1+l=k:=by dsimp [l];omega
  let pre:=evalPrefix n L choices loss p j
  let post:=evalRest n L choices loss p (j+1) l
  let adj:=adjust L ((j+1)*(n-1)) (p j) post
  let a:=translate n L (q j) (loss j (q j)) adj
  have bp:=bounded_prefix (n:=n) hL choices loss p j cap
  have bs:=bounded_rest (n:=n) hL choices loss p (j+1) l cap
  have before:=prefix_path hL q pos choices loss p j zero cap (fun i hi=>legal i (by omega))
    (fun i hi=>inside i (by omega)) (fun i hi=>next i (by omega))
  have after:=packed_path hL q pos choices loss p (j+1) l cap (fun i hi=>legal i (by omega))
    (fun i hi=>inside i (by omega)) (fun i hi=>next i (by omega))
  have adjOk:=adjust_cell hL bs ((j+1)*(n-1)) (p j)
  have aOk:=translate_cell (n:=n) adjOk.1 (q j) (loss j (q j)) (cap j _ (legal j hj))
  have eh:=aOk.2 (pos j) (inside j (by omega))
  rw [←next j hj,adjOk.2 _ (inside (j+1) (by omega))] at eh
  have both:=max_from_pair bp aOk.1 e span (pos j) (inside j (by omega))
  change entry pre (pos j)+entry a (pos j)≤bias+pinnedReward n L k j (q j) e choices loss p at both
  change entry a (pos j)=entry post (pos (j+1))-_-_-_ at eh
  change bias≤entry pre (pos j)+_ at before
  change bias≤entry post (pos (j+1))+_ at after
  have split : (∑ i ∈ Finset.range k,stepLoss n L q pos loss p i) =
      (∑ i ∈ Finset.range j,stepLoss n L q pos loss p i) + stepLoss n L q pos loss p j +
      ∑ i ∈ Finset.range l,stepLoss n L q pos loss p (j+1+i) := by
    calc
      _ = ∑ i ∈ Finset.range (j+1+l),stepLoss n L q pos loss p i := by rw [len]
      _ = _ := by rw [Finset.sum_range_add,Finset.sum_range_succ]
  have one : stepLoss n L q pos loss p j =
    axisPenalty ((j+1)*(n-1)) (p j) (pos (j+1)/L)+axisPenalty ((j+1)*(n-1)) (p j) (pos (j+1)%L)+loss j (q j) := rfl
  rw [split,one];omega

theorem pinned_group_upper {n k j : ℕ} (hn : 0 < n) (hj : j < k) (e : ℕ)
    (span : sideLength n k * sideLength n k≤2^e)
    (q : ℕ → ℕ) (choices : ℕ → List ℕ) (w : ℕ → ℕ → ℤ)
    (row : ℕ → ℤ) (loss : ℕ → ℕ → ℕ) (p : ℕ → ℕ)
    (legal : ∀ i < k,q i < n*n ∧ q i∈choices i)
    (cap : ∀ i s,s∈choices i → loss i s≤bias)
    (budget : ∀ i < k,w i (q i)≤row i-(loss i (q i):ℤ)) :
    (∑ i ∈ Finset.range k,placementGain n q w (fun i=>(p i:ℤ)) i) ≤
      (∑ i ∈ Finset.range k,row i) +
        (pinnedReward n (sideLength n k) k j (q j) e choices loss p:ℤ) - (bias:ℤ) := by
  let L:=sideLength n k
  have hL : 0 < L := by simp [L,sideLength]
  have coord (i : ℕ) (hi : i≤k) : prefixRow n q i < L ∧ prefixCol n q i < L := by
    have b:=prefix_fits_grid (t:=i) hn q (fun j hj=>(legal j (by omega)).1)
    have h : sideLength n i≤L:=Nat.add_le_add_right (Nat.mul_le_mul_right (n-1) hi) 1
    exact ⟨lt_of_lt_of_le b.1 h,lt_of_lt_of_le b.2 h⟩
  have inside (i : ℕ) (hi:i≤k) : loc n L q i < L*L := calc
    _ < prefixRow n q i*L+L:=Nat.add_lt_add_left (coord i hi).2 _
    _ = (prefixRow n q i+1)*L := by rw [Nat.add_mul];simp
    _ ≤ _:=Nat.mul_le_mul_right L (by have:=(coord i hi).1;omega)
  have next (i : ℕ) : loc n L q (i+1)=q i/n*L+q i%n+loc n L q i := by
    unfold loc prefixRow prefixCol
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.add_mul]
    omega
  have root : loc n L q 0=0 := by simp [loc,prefixRow,prefixCol]
  have h:=pinned_path hL hj e span q (loc n L q) choices loss p root cap
    (fun i hi=>(legal i hi).2) inside (fun i _=>next i)
  have each (i : ℕ) (hi : i < k) : placementGain n q w (fun j=>(p j:ℤ)) i +
      (stepLoss n L q (loc n L q) loss p i:ℤ) ≤ row i := by
    have c:=coord (i+1) (by omega)
    have d : loc n L q (i+1)/L=prefixRow n q (i+1) := by
      unfold loc; rw [Nat.mul_comm _ L,Nat.mul_add_div hL,Nat.div_eq_of_lt c.2,Nat.add_zero]
    have e : loc n L q (i+1)%L=prefixCol n q (i+1) := by
      simp [loc,Nat.add_mod,Nat.mod_eq_of_lt c.2]
    have x:=axis_penalty_le (p i) ((i+1)*(n-1)) (prefixRow n q (i+1))
    have y:=axis_penalty_le (p i) ((i+1)*(n-1)) (prefixCol n q (i+1))
    have z:=budget i hi
    simp only [placementGain,penaltyAt,stepLoss,d,e,Int.natCast_add,mul_add]
    omega
  have a:=Finset.sum_le_sum (s:=Finset.range k) (fun i hi=>each i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib] at a
  have z:=Int.ofNat_le.mpr h
  simp only [Int.natCast_add,Nat.cast_sum] at z
  change _≤(∑ i ∈ Finset.range k,row i)+(pinnedReward n L k j (q j) e choices loss p:ℤ)-(bias:ℤ)
  omega
end Packed

open Grid
namespace FiniteBounds

private def radialPrefixPenalty (n : ℕ) (z : ℕ → ℕ) (k : ℕ) : ℤ :=
  (2*(prefixRow n z k:ℤ)-((k*(n-1):ℕ):ℤ))^2+
    (2*(prefixCol n z k:ℤ)-((k*(n-1):ℕ):ℤ))^2

theorem reindex_prefix {N k : ℕ} (labs : ℕ → Fin N) (d : ℕ)
    (covers : (Finset.range k).image labs=divSet N d)
    (distinct : Set.InjOn labs (↑(Finset.range k) : Set ℕ)) (f : Fin N → ℤ) :
    (∑ t ∈ Finset.range k,f (labs t))=∑ i ∈ divSet N d,f i := by
  rw [←covers,Finset.sum_image (fun x hx y hy eq=>distinct hx hy eq)]

theorem genuine_prefix_penalty {n k d : ℕ} (hn : 0 < n) (labs : ℕ → Fin (n*n))
    (q : Equiv.Perm (Fin (n*n)))
    (covers : (Finset.range k).image labs=divSet (n*n) d)
    (distinct : Set.InjOn labs (↑(Finset.range k) : Set ℕ)) :
    radialPrefixPenalty n (fun i=>(q (labs i)).val) k =
      (∑ i ∈ divSet (n*n) d,rowZ n (q i).val)^2+
        (∑ i ∈ divSet (n*n) d,colZ n (q i).val)^2 := by
  rw [←reindex_prefix labs d covers distinct (fun i=>rowZ n (q i).val),
      ←reindex_prefix labs d covers distinct (fun i=>colZ n (q i).val)]
  have dec : ((n-1:ℕ):ℤ)=(n:ℤ)-1 := by omega
  have a : (∑ i ∈ Finset.range k,rowZ n (q (labs i)).val) =
       2*(prefixRow n (fun i=>(q (labs i)).val) k:ℤ)-((k*(n-1):ℕ):ℤ) := by
    calc
      _ = ∑ i ∈ Finset.range k,(2*(((q (labs i)).val/n:ℕ):ℤ)-((n-1:ℕ):ℤ)) := by
        apply Finset.sum_congr rfl
        intro i _;unfold rowZ;rw [dec];ring
      _ = _ := centered_prefix (fun i=>(q (labs i)).val/n) n k
  have b : (∑ i ∈ Finset.range k,colZ n (q (labs i)).val) =
       2*(prefixCol n (fun i=>(q (labs i)).val) k:ℤ)-((k*(n-1):ℕ):ℤ) := by
    calc
      _ = ∑ i ∈ Finset.range k,(2*(((q (labs i)).val%n:ℕ):ℤ)-((n-1:ℕ):ℤ)) := by
        apply Finset.sum_congr rfl
        intro i _;unfold colZ;rw [dec];ring
      _ = _ := centered_prefix (fun i=>(q (labs i)).val%n) n k
  rw [a,b];rfl

/-- The charged nested prefixes can be partitioned without trusting the external
grouping: every claimed divisor is independently identified with its exact set
of multiples, then the finite sums are just reindexed. -/
theorem attach_charges {D G T : Type*} [Fintype D] [Fintype G] [Fintype T]
    [DecidableEq G] [DecidableEq T] (dToGroup : D → Option (G × T)) (coeff energy : D → ℤ)
    (p prefixE : G → T → ℤ)
    (rows : ∀ g j,p g j=∑ d, if dToGroup d=some (g,j) then coeff d else 0)
    (right : ∀ d g j,dToGroup d=some (g,j) → prefixE g j=energy d) :
    (∑ g,∑ j,p g j*prefixE g j)=
      ∑ d,if (dToGroup d).isSome then coeff d*energy d else 0 := by
  calc
    _ = ∑ g,∑ j,∑ d,if dToGroup d=some (g,j) then coeff d*energy d else 0 := by
      apply Finset.sum_congr rfl;intro g _
      apply Finset.sum_congr rfl;intro j _
      rw [rows,Finset.sum_mul];apply Finset.sum_congr rfl;intro d _
      by_cases h:dToGroup d=some (g,j)
      · simp [h,right d g j h]
      · simp [h]
    _ = ∑ d,∑ g,∑ j,if dToGroup d=some (g,j) then coeff d*energy d else 0 := by
      conv_lhs=>arg 2;intro g;rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl;intro d _
      cases h:dToGroup d with
      | none=>simp
      | some gj=>rcases gj with ⟨g,j⟩;simp [Prod.ext_iff,ite_and]
end FiniteBounds

namespace FiniteBounds

/-! This bounded computation proposes prices only. Correctness never assumes
that it terminates with an optimal matching or that the proposed prices
are optimal; row_cap_entry and unary_pinned verify any proposed prices. -/

end FiniteBounds

namespace FiniteBounds

private def sumN (f : ℕ → ℤ) : ℕ → ℤ
  | 0=>0
  | k+1=>sumN f k+f k

private def assignedPrice {N : ℕ} (k : ℕ) (labs : ℕ → Fin N) (w : ℕ → ℕ → ℤ) (i : Fin N) (s : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k,if labs j=i then w j s else 0

theorem price_assignment {N : ℕ} (q : Equiv.Perm (Fin N)) (k : ℕ) (labs : ℕ → Fin N) (w : ℕ → ℕ → ℤ) :
    (∑ i : Fin N,assignedPrice k labs w i (q i).val)=∑ j ∈ Finset.range k,w j (q (labs j)).val := by
  unfold assignedPrice
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _;simp

/-- Combine arbitrary group costs (possibly negative after prices cancel) and
a certified column vector. Different groups may use independently chosen
conditional/whole certificates for the same pinned board cell. -/
theorem board_upper {N : ℕ} {G : Type*} [Fintype G] (q : Equiv.Perm (Fin N))
    (len : G → ℕ) (labels : G → ℕ → Fin N) (wt : G → ℕ → ℕ → ℤ)
    (rad : Fin N → ℕ → ℤ) (cost : G → ℤ) (score rest A : ℤ) (B : G → ℤ)
    (model : score≤ (∑ i : Fin N,rad i (q i).val)-(∑ g,cost g)-rest)
    (assign : (∑ i : Fin N,(rad i (q i).val-(∑ g,assignedPrice (len g) (labels g) (wt g) i (q i).val)))≤A)
    (factor : ∀ g,(∑ j ∈ Finset.range (len g),wt g j (q (labels g j)).val)-cost g≤B g) :
    score≤A+(∑ g,B g)-rest := by
  apply dual_partition (fun i : Fin N=>rad i (q i).val)
    (fun g i=>assignedPrice (len g) (labels g) (wt g) i (q i).val) cost score rest A B model assign
  intro g;rw [price_assignment];exact factor g

end FiniteBounds

open Grid
namespace FiniteBounds

private def truePenalty {n : ℕ} (q : Equiv.Perm (Fin (n*n))) (d : ℕ) :=
  (∑ i ∈ divSet (n*n) d,rowZ n (q i).val)^2+(∑ i ∈ divSet (n*n) d,colZ n (q i).val)^2

private def radialTerm (n i s : ℕ) : ℤ :=
  wtFast (n*n) i*((rowZ n s)^2+(colZ n s)^2)

theorem prefixDistinct {N k : ℕ} (lab : ℕ → Fin N)
    (h : ∀ x y : Fin k,lab x.val=lab y.val → x=y) :
    Set.InjOn lab (↑(Finset.range k) : Set ℕ) := by
  intro x hx y hy eq
  have bx : x < k:=Finset.mem_range.mp hx;have by' : y < k:=Finset.mem_range.mp hy
  simpa using congrArg Fin.val (h ⟨x,bx⟩ ⟨y,by'⟩ eq)

/-- A checked divisor-to-prefix map converts the original board score into
a sum of the nested group costs used by the finite support verifier. Unlisted
divisors are dropped in the safe direction; no claim about the catalogue
or an outside grouping algorithm is assumed. -/
theorem full_board_energy {n groupCount period : ℕ} (hn : 0 < n) (scale : ℕ)
    (σ : Equiv.Perm (Cell n)) (q : Equiv.Perm (Fin (n*n))) (seat : q=flatSeats σ)
    (labels : Fin groupCount → ℕ → Fin (n*n))
    (into : Fin (n*n/2+1) → Option (Fin groupCount × Fin period))
    (coeff : Fin groupCount → Fin period → ℤ)
    (charges : ∀ g j,coeff g j=∑ d : Fin (n*n/2+1),
      if into d=some (g,j) then (scale:ℤ)*(Nat.totient d.val:ℤ) else 0)
    (cover : ∀ d g j,into d=some (g,j) →
      (Finset.range (j.val+1)).image (labels g)=divSet (n*n) d.val)
    (nodup : ∀ d g j,into d=some (g,j) → ∀ x y : Fin (j.val+1),
      labels g x.val=labels g y.val → x=y) :
    (scale:ℤ)*4*(valuation n (lab σ):ℤ)  ≤ 
      (∑ i : Fin (n*n),(scale:ℤ)*radialTerm n i.val (q i).val) -
        ∑ g : Fin groupCount,∑ j : Fin period,coeff g j*
          radialPrefixPenalty n (fun t=>(q (labels g t)).val) (j.val+1) := by
  have base:=flat_energy σ
  change 4*(valuation n (lab σ):ℤ)  ≤ 
      (∑ i : Fin (n*n),radialTerm n i.val (flatSeats σ i).val)-
      ∑ d : Fin (n*n/2+1),(Nat.totient d.val:ℤ)*truePenalty (flatSeats σ) d.val at base
  rw [←seat] at base
  have b:=mul_le_mul_of_nonneg_left base (Int.natCast_nonneg scale)
  simp only [mul_sub,Finset.mul_sum,←mul_assoc] at b
  have pos (d : Fin (n*n/2+1)) : 0 ≤ (scale:ℤ)*(Nat.totient d.val:ℤ)*truePenalty q d.val := by
    unfold truePenalty;positivity
  have sub : (∑ d : Fin (n*n/2+1),if (into d).isSome then
      (scale:ℤ)*(Nat.totient d.val:ℤ)*truePenalty q d.val else 0) ≤ 
      ∑ d : Fin (n*n/2+1),(scale:ℤ)*(Nat.totient d.val:ℤ)*truePenalty q d.val := by
    apply Finset.sum_le_sum;intro d _;split <;> first|rfl|exact pos d
  have eq:=attach_charges into (fun d=>(scale:ℤ)*(Nat.totient d.val:ℤ))
    (fun d=>truePenalty q d.val) coeff
    (fun g j=>radialPrefixPenalty n (fun t=>(q (labels g t)).val) (j.val+1))
    charges (fun d g j hd=>genuine_prefix_penalty hn (labels g) q (cover d g j hd)
      (prefixDistinct _ (nodup d g j hd)))
  rw [eq];exact le_trans b (sub_le_sub_left sub _)

theorem pad_sum (f : ℕ → ℤ) (k m : ℕ) (le : k ≤ m) :
    (∑ i : Fin m,if i.val < k then f i.val else 0)=∑ i ∈ Finset.range k,f i := by
  let F : ℕ → ℤ := fun i=>if i < k then f i else 0
  change (∑ i : Fin m,F i.val)=_
  rw [Fin.sum_univ_eq_sum_range]
  dsimp only [F]
  obtain ⟨a,e⟩:=Nat.exists_eq_add_of_le le
  rw [e,Finset.sum_range_add]
  have x : (∑ i ∈ Finset.range k,if i < k then f i else 0)=∑ i ∈ Finset.range k,f i :=
    Finset.sum_congr rfl (fun i hi=>by simp [Finset.mem_range.mp hi])
  have y : (∑ i ∈ Finset.range a,if k+i < k then f (k+i) else 0)=0 := by simp
  rw [x,y,add_zero]

theorem group_gain_identity (n k : ℕ) (q : ℕ → ℕ) (w : ℕ → ℕ → ℤ) (p : ℕ → ℕ) :
    (∑ j ∈ Finset.range k,w j (q j))-
       (∑ j ∈ Finset.range k,(p j:ℤ)*radialPrefixPenalty n q (j+1)) =
      ∑ j ∈ Finset.range k,placementGain n q w (fun j=>(p j:ℤ)) j := by
  rw [←Finset.sum_sub_distrib];rfl
end FiniteBounds

open Grid FiniteBounds Packed
namespace Five
private abbrev N : ℕ := 25
private abbrev G := Fin 6
private abbrev T := Fin 12
private abbrev D := Fin 13
private def allRows : Array (Array ℤ) := #[#[-16384,-16384,-16384,-32768,-32768,-32768,-45056,-47104,-47104,-45056,-47104,-46421],#[-49152,-49152,-44373,-40960,-49152,-49152,-49152,-49152],#[-32768,-32768,-49152,-49152,-49152],#[-49152,-49152,-49152],#[-24576,-24576],#[-29355,-28672]]
private def allW : Array (Array (Array ℤ)) := #[#[#[-49152,-16384,-49152,-19456,-49152,-19456,-49152,-49152,-49152,-19456,-49152,-49152,-49152,-49152,-49152,-19456,-49152,-49152,-49152,-19456,-49152,-19456,-49152,-19456,-49152],#[-49152,-16384,-49152,-16384,-49152,-16384,-49152,-49152,-49152,-16384,-49152,-49152,-49152,-49152,-49152,-16384,-49152,-49152,-49152,-16384,-49152,-16384,-49152,-16384,-49152],#[-16384,-49152,-49152,-49152,-16384,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-16384,-49152,-49152,-49152,-16384],#[-49152,-49152,-32768,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-32768,-49152,-49152,-49152,-32768,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-32768,-49152,-49152],#[-32768,-49152,-49152,-49152,-32768,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-32768,-49152,-49152,-49152,-32768],#[-32768,-49152,-49152,-49152,-32768,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-32768,-49152,-49152,-49152,-32768],#[-49152,-49152,-49152,-49152,-49152,-49152,-45056,-49152,-45056,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-45056,-49152,-45056,-49152,-49152,-49152,-49152,-49152,-49152],#[-49152,-47104,-62123,-47104,-49152,-47104,-49152,-49152,-49152,-47104,-62123,-49152,-49152,-49152,-62123,-47104,-49152,-49152,-49152,-47104,-49152,-47104,-62123,-47104,-49152],#[-64171,-47104,-49152,-47104,-64171,-47104,-49152,-49152,-49152,-47104,-49152,-49152,-49152,-49152,-49152,-47104,-49152,-49152,-49152,-47104,-64171,-47104,-49152,-47104,-64171],#[-49152,-45056,-49152,-45056,-49152,-45056,-49152,-49152,-49152,-45056,-49152,-49152,-49152,-49152,-49152,-45056,-49152,-49152,-49152,-45056,-49152,-45056,-49152,-45056,-49152],#[-47104,-53419,-49152,-53419,-47104,-53419,-49152,-49152,-49152,-53419,-49152,-49152,-49152,-49152,-49152,-53419,-49152,-49152,-49152,-53419,-47104,-53419,-49152,-53419,-47104],#[-49152,-50517,-46421,-50517,-49152,-50517,-49152,-49152,-49152,-50517,-46421,-49152,-49152,-49152,-46421,-50517,-49152,-49152,-49152,-50517,-49152,-50517,-46421,-50517,-49152]],#[#[-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152],#[-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152],#[-49152,-44373,-49152,-44373,-49152,-44373,-49152,-49152,-49152,-44373,-49152,-49152,-49152,-49152,-49152,-44373,-49152,-49152,-49152,-44373,-49152,-44373,-49152,-44373,-49152],#[-40960,-52736,-49152,-52736,-40960,-52736,-49152,-49152,-49152,-52736,-49152,-49152,-49152,-49152,-49152,-52736,-49152,-49152,-49152,-52736,-40960,-52736,-49152,-52736,-40960],#[-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152],#[-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152],#[-49152,-49152,-60075,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-60075,-49152,-49152,-49152,-60075,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-60075,-49152,-49152],#[-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152]],#[#[-32768,-49152,-49152,-49152,-32768,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-32768,-49152,-49152,-49152,-32768],#[-64171,-32768,-49152,-32768,-64171,-32768,-49152,-49152,-49152,-32768,-49152,-49152,-49152,-49152,-49152,-32768,-49152,-49152,-49152,-32768,-64171,-32768,-49152,-32768,-64171],#[-49152,-69632,-49152,-69632,-49152,-69632,-49152,-49152,-49152,-69632,-49152,-49152,-49152,-49152,-49152,-69632,-49152,-49152,-49152,-69632,-49152,-69632,-49152,-49152,-49152],#[-49152,-49152,-60075,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-60075,-49152,-49152,-49152,-60075,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-60075,-49152,-49152],#[-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152]],#[#[-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152],#[-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152],#[-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152,-49152]],#[#[-24576,-52736,-49152,-52736,-24576,-52736,-49152,-49152,-49152,-52736,-49152,-49152,-49152,-49152,-49152,-52736,-49152,-49152,-49152,-52736,-24576,-52736,-49152,-52736,-24576],#[-49152,-24576,-24576,-24576,-49152,-24576,-49152,-49152,-49152,-24576,-24576,-49152,-49152,-49152,-24576,-24576,-49152,-49152,-49152,-24576,-49152,-24576,-24576,-24576,-49152]],#[#[-49152,-29355,-49835,-29355,-49152,-29355,-49152,-49152,-49152,-29355,-49835,-49152,-49152,-49152,-49835,-29355,-49152,-49152,-49152,-29355,-49152,-29355,-49835,-29355,-49152],#[-49152,-49152,-28672,-49152,-49152,-49152,-28672,-49152,-28672,-49152,-28672,-49152,-49152,-49152,-28672,-49152,-28672,-49152,-28672,-49152,-49152,-49152,-28672,-49152,-49152]]]
private def labelArrays : Array (Array ℕ) := #[#[15,7,23,3,11,19,1,5,9,13,17,21],#[23,11,5,17,2,8,14,20],#[19,9,4,14,24],#[13,6,20],#[17,8],#[21,10]]
private def penArrays : Array (Array ℕ) := #[#[0,0,4096,0,0,2048,0,0,0,0,0,1024],#[0,4096,0,2048,0,0,0,2048],#[0,4096,0,0,4096],#[0,0,6144],#[0,6144],#[0,10240]]
private def sizes : Array ℕ := #[12,8,5,3,2,2]
private def mapArrays : Array (Option (G × T)) := #[none,none,some (0,11),some (1,7),some (0,5),some (2,4),some (1,3),some (3,2),some (0,2),some (4,1),some (2,1),some (5,1),some (1,1)]
private def caps : Array ℤ := #[-476501,-385024,-229376,-147456,-73728,-77824]
private def uData : Array ℤ := #[0,143360,180224,262144,212992,550229,196608,475136,368640,620544,192512,1098410,0,430080,557056,478208,0,866986,0,950954,516096,456704,0,1475242,212992]
private def vData : Array ℤ := #[1637718,790528,573440,790528,1637718,790528,204800,102400,204800,790528,573440,102400,0,102400,573440,790528,204800,102400,204800,790528,1637718,790528,573440,790528,1637718]
private def row (g : G) (j : ℕ) := (allRows[g.val]?.getD #[])[j]?.getD 0
private def w (g : G) (j s : ℕ) := ((allW[g.val]?.getD #[])[j]?.getD #[])[s]?.getD 0
private def labels (g : G) (j : ℕ) : Fin N :=
  ⟨((labelArrays[g.val]?.getD #[])[j]?.getD 0)%N,Nat.mod_lt _ (by decide)⟩
private def p (g : G) (j : ℕ) := (penArrays[g.val]?.getD #[])[j]?.getD 0
private def len (g : G) := sizes[g.val]?.getD 0
private def mapping (d : D) := mapArrays[d.val]?.getD none
private def U (i : Fin N) := uData[i.val]?.getD 0
private def V (i : Fin N) := vData[i.val]?.getD 0
private def answer (g : G) := caps[g.val]?.getD 0
private def choices (_ : ℕ) : List ℕ := List.range N
private def loss (g : G) (j s : ℕ) := min bias (row g j-w g j s).toNat
end Five

open Grid FiniteBounds Packed
namespace Five
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem charges : ∀ g : G,∀ j : T,(p g j.val:ℤ)=∑ d : D,
    if mapping d=some (g,j) then (1024:ℤ)*(Nat.totient d.val:ℤ) else 0 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem coverage : ∀ (d : D) (g : G) (j : T),mapping d=some (g,j) →
    (Finset.range (j.val+1)).image (labels g)=divSet N d.val := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem distinct : ∀ (d : D) (g : G) (j : T),mapping d=some (g,j) → ∀ x y : Fin (j.val+1),
    labels g x.val=labels g y.val → x=y := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem padding : ∀ (g : G) (j : T),len g≤j.val → p g j.val=0 := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem sizesFit : ∀ g : G,len g≤12 := by decide +kernel

end Five

open Grid FiniteBounds Packed
namespace Five
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem priceFits : ∀ (g:G) (j : Fin (len g)) (s : Fin N), w g j.val s.val ≤ row g j.val := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem packedCaps : ∀ g:G,DelacortePackedFast.packedScore 5 (len g) choices (loss g) (p g)
    (∑ j ∈ Finset.range (len g),row g j) = answer g := by decide +kernel

end Five

open Grid FiniteBounds Packed
namespace Five
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem unary : ∀ i s : Fin N,1024*radialTerm 5 i.val s.val-
    (∑ g : G,assignedPrice (len g) (labels g) (w g) i s.val) ≤ U i+V s := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem sumBudget : (∑ i : Fin N,U i)+(∑ s : Fin N,V s)+(∑ g:G,answer g)=(25252864:ℤ) := by decide +kernel

end Five



open Grid Packed
namespace FiniteBounds

theorem coeff_pad {m k : ℕ} (p : ℕ → ℕ) (C : ℕ → ℤ) (hk : k ≤ m)
    (zero : ∀ j : Fin m,k ≤ j.val → p j.val=0) :
    (∑ j : Fin m,(p j.val:ℤ)*C j.val)=∑ j ∈ Finset.range k,(p j:ℤ)*C j := by
  calc
    _ = ∑ j : Fin m,if j.val < k then (p j.val:ℤ)*C j.val else 0 := by
      apply Finset.sum_congr rfl;intro j _;by_cases h:j.val < k
      · simp only [h,if_true]
      · simp only [h,if_false,zero j (Nat.le_of_not_gt h),Nat.cast_zero,zero_mul]
    _ = _ := pad_sum (fun j=>(p j:ℤ)*C j) k m hk

theorem clippedPrice {cap : ℕ} {r w : ℤ} (b : w ≤ r) :
    w  ≤  r-((min cap (r-w).toNat:ℕ):ℤ) := by
  have sub : 0 ≤ r-w:=sub_nonneg.mpr b
  have h:=Int.ofNat_le.mpr (min_le_right cap (r-w).toNat)
  rw [Int.toNat_of_nonneg sub] at h;omega

theorem group_budget_upper {n k m : ℕ} (hn : 0 < n) (z : ℕ → ℕ) (choices : ℕ → List ℕ)
    (w : ℕ → ℕ → ℤ) (row : ℕ → ℤ) (p : ℕ → ℕ) {B : ℤ}
    (hk : k ≤ m) (zero : ∀ j : Fin m,k ≤ j.val → p j.val=0)
    (legal : ∀ i < k,z i < n*n ∧ z i∈choices i)
    (budget : ∀ i < k,w i (z i) ≤ row i)
    (checked : DelacortePackedFast.packedScore n k choices
      (fun i s=>min bias (row i-w i s).toNat) p (∑ j ∈ Finset.range k,row j)=B) :
    (∑ j ∈ Finset.range k,w j (z j)) -
      (∑ j : Fin m,(p j.val:ℤ)*radialPrefixPenalty n z (j.val+1)) ≤ B := by
  rw [coeff_pad p (fun j=>radialPrefixPenalty n z (j+1)) hk zero,
    group_gain_identity,←checked]
  exact packed_group_upper hn z choices w row _ p legal (fun _ _ _=>min_le_left ..)
    (fun i hi=>clippedPrice (budget i hi))
end FiniteBounds

open Packed
namespace FiniteBounds

/-- A checked matching witness yields one global upper and a distinct simultaneously valid
bound for every occupied edge. The group tables only need whole-group caps; no forced values
are part of this proof rule. -/
theorem matching_round {N : ℕ} {G : Type*} [Fintype G] (q : Equiv.Perm (Fin N))
    (len : G → ℕ) (labels : G → ℕ → Fin N) (w : G → ℕ → ℕ → ℤ)
    (rad : Fin N → ℕ → ℤ) (energy b : G → ℤ) (score rest : ℤ)
    (C : Fin N → Fin N → ℤ) (u v : Fin N → ℤ)
    (rewriteCost : ∀ i s,C i s=rad i s.val-∑ g,assignedPrice (len g) (labels g) (w g) i s.val)
    (model : score ≤ (∑ i : Fin N,rad i (q i).val)-(∑ g,energy g)-rest)
    (feasible : ∀i,C i (q i) ≤ u i+v (q i))
    (caps : ∀g,(∑ j ∈ Finset.range (len g),w g j (q (labels g j)).val)-energy g ≤ b g)
    (j : Fin N) :
    score ≤ ((∑ i,u i)+(∑ s,v s)+(∑ g,b g)-rest)-(u j+v (q j)-C j (q j)) := by
  have unary:=unary_pinned q C u v feasible j
  have rewriteSum : (∑ i : Fin N,C i (q i))=
      ∑ i : Fin N,(rad i (q i).val-∑ g,assignedPrice (len g) (labels g) (w g) i (q i).val) :=
    Finset.sum_congr rfl (fun i _=>rewriteCost i (q i))
  rw [rewriteSum] at unary
  have h:=board_upper q len labels w rad energy score rest _ b model unary caps
  omega

private def maskMem (a : Array ℕ) (i s : ℕ) : Bool := ((a[i]?.getD 0) >>> s) % 2 == 1
private def domainChoices (N : ℕ) (mask : ℕ → ℕ → Bool) (i : ℕ) :=
  (List.range N).filter (mask i)

theorem choice_on_mask {N i s : ℕ} {mask : ℕ → ℕ → Bool} (hs : s < N)
    (yes : mask i s=true) : s∈domainChoices N mask i :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hs,yes⟩

/- A numerical implication only needs to be checked on removed edges. -/
end FiniteBounds

open Grid FiniteBounds Packed
namespace Five
private def cData : Array (Array ℤ) := #[#[819200,512000,409600,512000,819200,512000,204800,102400,204800,512000,409600,102400,0,102400,409600,512000,204800,102400,204800,512000,819200,512000,409600,512000,819200],#[1261568,806912,655360,806912,1261568,806912,348160,200704,348160,806912,655360,200704,49152,200704,655360,806912,348160,200704,348160,806912,1261568,806912,655360,806912,1261568],#[1392640,888832,720896,888832,1392640,888832,385024,217088,385024,888832,720896,217088,49152,217088,720896,888832,385024,217088,385024,888832,1392640,888832,720896,888832,1392640],#[1654784,1052672,835584,1052672,1654784,1052672,450560,249856,450560,1052672,835584,249856,49152,249856,835584,1052672,450560,249856,450560,1052672,1654784,1052672,835584,1052672,1654784],#[1523712,991232,786432,991232,1523712,991232,417792,233472,417792,991232,786432,233472,49152,233472,786432,991232,417792,233472,417792,991232,1523712,991232,786432,970752,1523712],#[2097152,1340757,1110699,1340757,2097152,1340757,598016,348160,598016,1340757,1110699,348160,98304,348160,1110699,1340757,598016,348160,598016,1340757,2097152,1340757,1110699,1340757,2097152],#[1458176,929792,753664,929792,1458176,929792,401408,225280,401408,929792,753664,225280,49152,225280,753664,929792,401408,225280,401408,929792,1458176,929792,753664,929792,1458176],#[2048000,1265664,1048576,1265664,2048000,1265664,548864,299008,548864,1265664,1048576,299008,49152,299008,1048576,1265664,548864,299008,548864,1265664,2048000,1265664,1048576,1265664,2048000],#[1835008,1159168,942080,1159168,1835008,1159168,532480,315392,532480,1159168,942080,315392,98304,315392,942080,1159168,532480,315392,532480,1159168,1835008,1159168,942080,1159168,1835008],#[2258262,1411072,1163264,1411072,2258262,1411072,630784,364544,630784,1411072,1163264,364544,98304,364544,1163264,1411072,630784,364544,630784,1411072,2258262,1411072,1163264,1411072,2258262],#[1523712,970752,765952,970752,1523712,970752,397312,233472,397312,970752,765952,233472,49152,233472,765952,970752,397312,233472,397312,970752,1523712,970752,765952,970752,1523712],#[2736128,1757184,1425408,1757184,2736128,1757184,761856,430080,761856,1757184,1425408,430080,98304,430080,1425408,1757184,761856,430080,761856,1757184,2736128,1757184,1425408,1757184,2736128],#[819200,512000,409600,512000,819200,512000,204800,102400,204800,512000,409600,102400,0,102400,409600,512000,204800,102400,204800,512000,819200,512000,409600,512000,819200],#[1900544,1220608,999424,1220608,1900544,1220608,548864,323584,548864,1220608,999424,323584,98304,323584,999424,1220608,548864,323584,548864,1220608,1900544,1220608,999424,1220608,1900544],#[2097152,1347584,1119574,1347584,2097152,1347584,598016,348160,598016,1347584,1119574,348160,98304,348160,1119574,1347584,598016,348160,598016,1347584,2097152,1347584,1119574,1347584,2097152],#[2048000,1265664,1048576,1268736,2048000,1268736,548864,299008,548864,1268736,1048576,299008,49152,299008,1048576,1268736,548864,299008,548864,1268736,2048000,1268736,1048576,1268736,2048000],#[819200,512000,409600,512000,819200,512000,204800,102400,204800,512000,409600,102400,0,102400,409600,512000,204800,102400,204800,512000,819200,512000,409600,512000,819200],#[2504704,1653931,1343488,1653931,2504704,1653931,745472,446464,745472,1653931,1343488,446464,147456,446464,1343488,1653931,745472,446464,745472,1653931,2504704,1653931,1343488,1653931,2504704],#[819200,512000,409600,512000,819200,512000,204800,102400,204800,512000,409600,102400,0,102400,409600,512000,204800,102400,204800,512000,819200,512000,409600,512000,819200],#[2588672,1675264,1359872,1675264,2588672,1675264,729088,413696,729088,1675264,1359872,413696,98304,413696,1359872,1675264,729088,413696,729088,1675264,2588672,1675264,1359872,1675264,2588672],#[2031616,1306624,1064960,1306624,2031616,1306624,581632,339968,581632,1306624,1064960,339968,98304,339968,1064960,1306624,581632,339968,581632,1306624,2031616,1306624,1064960,1306624,2031616],#[1966080,1247232,1030144,1247232,1966080,1247232,565248,331776,565248,1247232,1030144,331776,98304,331776,1030144,1247232,565248,331776,565248,1247232,1966080,1247232,1030144,1247232,1966080],#[819200,512000,409600,512000,819200,512000,204800,102400,204800,512000,409600,102400,0,102400,409600,512000,204800,102400,204800,512000,819200,512000,409600,512000,819200],#[3112960,2002944,1622016,2002944,3112960,2002944,860160,479232,860160,2002944,1622016,479232,98304,479232,1622016,2002944,860160,479232,860160,2002944,3112960,2002944,1622016,2002944,3112960],#[1523712,970752,786432,970752,1523712,970752,417792,233472,417792,970752,786432,233472,49152,233472,786432,970752,417792,233472,417792,970752,1523712,970752,786432,970752,1523712]]
private def C (i s : Fin N) : ℤ := (cData[i.val]?.getD #[])[s.val]?.getD 0
private def rootMask : Array ℕ := #[473536,4681156,4539716,15583086,15583086,15255086,15583086,15255086,15583086,33080895,15724526,17825809,473536,15255086,15255086,15255086,473536,28869179,473536,17825809,15255086,15255086,473536,17825809,15583086]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem cost_honest : ∀ i s,C i s=1024*radialTerm 5 i.val s.val-
    (∑ g:G,assignedPrice (len g) (labels g) (w g) i s.val) := by decide +kernel
theorem rootElims : ∀ i s : Fin N,(25190400:ℤ) ≤ (25252864:ℤ)-(U i+V s-C i s) →
    maskMem rootMask i.val s.val=true := by decide +kernel
end Five

namespace Packed

/-- When an independently proposed cap is small enough, a single simultaneous
overflow comparison suffices instead of reducing an entire grid to its maximum. -/
private def boundedByWord (N z b : ℕ) : Bool :=
  if bias ≤ b then true else psub (guard*ones N) z (ones N*b)==0

theorem boundedByWord_reads {N z b : ℕ} (hz : Bounded N z) (pass : boundedByWord N z b=true) :
    ∀i < N,entry z i ≤ b := by
  intro i hi
  by_cases h:bias ≤ b
  · exact (hz.2 i hi).trans h
  · have hb:b ≤ bias:=by omega
    have eq : psub (guard*ones N) z (ones N*b)=0:=by simpa [boundedByWord,h] using pass
    have e:=entry_psub hz (const_bound (N:=N) hb) hi
    rw [eq,entry_zero,const_value hb hi] at e
    omega

theorem maxima_le {N z b : ℕ} (hz : Bounded N z) (bound : ∀i < N,entry z i ≤ b)
    (j : ℕ) : ∀i < N,entry (maxima N z j) i ≤ b := by
  induction j with
  | zero=>exact bound
  | succ j ih=>
    intro i hi
    have t:=maxima_bounded hz j
    rw [maxima,entry_pmax t (bounded_shift t _) hi,entry_shift]
    apply max_le (ih i hi)
    by_cases inBounds : 2^j+i < N
    · exact ih _ inBounds
    · rw [entry_beyond t.1 (Nat.le_of_not_gt inBounds)];omega

private def checkMerged (n L s loss adjusted pre budget : ℕ) : Bool :=
  let after:=translate n L s loss adjusted
  boundedByWord (L*L) (combine (L*L) pre after) budget

theorem join_le_checked {n L j s e pre post loss p b : ℕ} (hL : 0 < L)
    (hp : Bounded (L*L) pre) (hs : Bounded (L*L) post) (cl : loss ≤ bias)
    (pass : checkMerged n L s loss (adjust L ((j+1)*(n-1)) p post) pre b=true) :
    joinCell n L j s e pre post loss p ≤ b := by
  have ha:=(adjust_cell hL hs ((j+1)*(n-1)) p).1
  have ht:=(translate_cell (n:=n) ha s loss cl).1
  have hc:=(combine_value hp ht).1
  exact maxima_le hc (boundedByWord_reads hc pass) e 0 (Nat.mul_pos hL hL)
end Packed

open Packed
namespace FiniteBounds

theorem pinned_budget_upper {n k m j : ℕ} (hn : 0 < n) (hj : j < k) (e : ℕ)
    (span : sideLength n k*sideLength n k ≤ 2^e)
    (z : ℕ → ℕ) (choices : ℕ → List ℕ) (w : ℕ → ℕ → ℤ) (row : ℕ → ℤ) (p : ℕ → ℕ)
    (hk : k ≤ m) (zero : ∀t : Fin m,k ≤ t.val → p t.val=0)
    (legal : ∀i < k,z i < n*n ∧ z i∈choices i) (budget : ∀i < k,w i (z i) ≤ row i) :
    (∑ t ∈ Finset.range k,w t (z t))-
      (∑ t : Fin m,(p t.val:ℤ)*radialPrefixPenalty n z (t.val+1)) ≤
    (∑ t ∈ Finset.range k,row t) + (pinnedReward n (sideLength n k) k j (z j) e choices
      (fun i s=>min bias (row i-w i s).toNat) p:ℤ)-(bias:ℤ) := by
  rw [coeff_pad p (fun t=>radialPrefixPenalty n z (t+1)) hk zero,group_gain_identity]
  exact pinned_group_upper hn hj e span z choices w row _ p legal (fun _ _ _=>min_le_left ..)
    (fun i hi=>clippedPrice (budget i hi))

/- One label, one site and one factor. A requested bound may use either global
or pinned information; unrelated factors stay global. -/
end FiniteBounds

open FiniteBounds
namespace Packed

/-- One pass stores the value at every prefix. Suffix states use the same pass
in descending label order; neither array is a trusted input. -/
private def scanStates (step : ℕ → ℕ → ℕ) (j z : ℕ) : ℕ → List ℕ
  | 0=>[z]
  | l+1=>z :: scanStates step (j+1) (step j z) l

theorem scan_reads (step : ℕ → ℕ → ℕ) (F : ℕ → ℕ) (j k i : ℕ) (hi : i ≤ k)
    (advance : ∀t,j ≤ t → t < j+k → step t (F t)=F (t+1)) :
    ((scanStates step j (F j) k)[i]?).getD 0=F (j+i) := by
  induction k generalizing j i with
  | zero=>
    have : i=0:=by omega
    subst i;rfl
  | succ k ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      change ((scanStates step (j+1) (step j (F j)) k)[i]?).getD 0=_
      rw [advance j (by omega) (by omega),ih (j:=j+1) (i:=i) (by omega)
        (fun t a b=>advance t (by omega) (by omega))]
      congr 1;omega

private def fscan (n L k : ℕ) (c : ℕ → List ℕ) (v : ℕ → ℕ → ℕ) (p : ℕ → ℕ) :=
  (scanStates (fun j z=>forwardStage n L j (c j) (v j) (p j) z) 0 bias k).toArray

private def rstep (n L k : ℕ) (c : ℕ → List ℕ) (v : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (t z : ℕ) :=
  let j:=k-(t+1)
  DelacortePackedFast.packStage n L j (ones (L*L)) (guard*ones (L*L)) z (c j) (v j) (p j)

private def rscan (n L k : ℕ) (c : ℕ → List ℕ) (v : ℕ → ℕ → ℕ) (p : ℕ → ℕ) :=
  (scanStates (rstep n L k c v p) 0 (bias*ones (L*L)) k).toArray

theorem fscan_reads (n L k : ℕ) (c : ℕ → List ℕ) (v : ℕ → ℕ → ℕ) (p : ℕ → ℕ)
    {j : ℕ} (hj : j ≤ k) :
    ((fscan n L k c v p)[j]?).getD 0=evalPrefix n L c v p j := by
  have start : evalPrefix n L c v p 0=bias:=rfl
  simpa only [start,fscan,List.getElem?_toArray,Nat.zero_add] using
    scan_reads (fun j z=>forwardStage n L j (c j) (v j) (p j) z) (evalPrefix n L c v p)
      0 k j hj (fun _ _ _=>rfl)

theorem rscan_reads (n L k : ℕ) (c : ℕ → List ℕ) (v : ℕ → ℕ → ℕ) (p : ℕ → ℕ)
    {j : ℕ} (hj : j ≤ k) :
    ((rscan n L k c v p)[j]?).getD 0=evalRest n L c v p (k-j) j := by
  let F:=fun t=>evalRest n L c v p (k-t) t
  have h (t : ℕ) (_ : 0 ≤ t) (ht : t < 0+k) : rstep n L k c v p t (F t)=F (t+1) := by
    have eq : k-t=k-(t+1)+1:=by omega
    change DelacortePackedFast.packStage _ _ _ _ _ (evalRest n L c v p (k-t) t) _ _ _=_
    rw [eq];rfl
  have start : F 0=bias*ones (L*L):=rfl
  simpa only [start,F,rscan,List.getElem?_toArray,Nat.zero_add] using
    scan_reads (rstep n L k c v p) F 0 k j hj h
end Packed

open FiniteBounds
namespace Packed

private abbrev QueryRow := ℕ × List (ℕ × ℕ)

private def checkBank (n k : ℕ) (choices : ℕ → List ℕ) (loss : ℕ → ℕ → ℕ) (p : ℕ → ℕ)
    (queries : List QueryRow) : Bool :=
  let L:=sideLength n k
  let front:=fscan n L k choices loss p
  let back:=rscan n L k choices loss p
  queries.all fun r=>
    let j:=r.1
    let pre:=front[j]?.getD 0
    let post:=back[k-(j+1)]?.getD 0
    let a:=adjust L ((j+1)*(n-1)) (p j) post
    r.2.all fun (s,b)=>checkMerged n L s (loss j s) a pre b

theorem readBank {n k j s b : ℕ} (choices : ℕ → List ℕ) (loss : ℕ → ℕ → ℕ) (p : ℕ → ℕ)
    (queries : List QueryRow) (cells : List (ℕ × ℕ)) (e : ℕ)
    (yes : checkBank n k choices loss p queries=true)
    (jr : (j,cells)∈queries) (sb : (s,b)∈cells) (hj:j < k) (legal : s∈choices j)
    (cap : ∀t u,u∈choices t → loss t u ≤ bias) :
    pinnedReward n (sideLength n k) k j s e choices loss p ≤ b := by
  let L:=sideLength n k
  have hL : 0 < L:=by simp [L,sideLength]
  unfold checkBank at yes
  have hr:=List.all_eq_true.mp yes (j,cells) jr
  dsimp only at hr
  have h:=List.all_eq_true.mp hr (s,b) sb
  dsimp only at h
  rw [fscan_reads _ _ _ _ _ _ (by omega),rscan_reads _ _ _ _ _ _ (Nat.sub_le ..)] at h
  have eq : k-(k-(j+1))=j+1:=by omega
  rw [eq] at h
  exact join_le_checked hL (bounded_prefix hL choices loss p j cap)
    (bounded_rest hL choices loss p (j+1) (k-(j+1)) cap) (cap j s legal) h
end Packed

open Grid FiniteBounds Packed
namespace Five
private structure BSpec where
  g : G
  masks : Array ℕ
  whole : Option ℤ
  pins : List QueryRow

private def bc (a : BSpec) := domainChoices N (maskMem a.masks)
private def bsum (g : G) := ∑ j ∈ Finset.range (len g),row g j
private def work (a:BSpec) : Bool :=
  let g:=a.g
  let L:=len g
  let c:=bc a
  (match a.whole with
   | none=>true
   | some b=>decide (DelacortePackedFast.packedScore 5 L c (loss g) (p g) (bsum g) ≤ b)) &&
   (a.pins.isEmpty || checkBank 5 L c (loss g) (p g) a.pins)
end Five

open Grid FiniteBounds Packed
namespace Five

private def factorValue (q : Equiv.Perm (Fin N)) (g : G) : ℤ :=
  (∑ j ∈ Finset.range (len g), w g j (q (labels g j)).val) -
  (∑ t : T,(p g t.val:ℤ)*radialPrefixPenalty 5 (fun j=>(q (labels g j)).val) (t.val+1))

private def coversBank (q : Equiv.Perm (Fin N)) (a : BSpec) : Prop :=
  ∀j < len a.g,maskMem a.masks j (q (labels a.g j)).val=true

private theorem blegal (q : Equiv.Perm (Fin N)) (a : BSpec) (h : coversBank q a) :
    ∀j < len a.g,(q (labels a.g j)).val < 5*5 ∧ (q (labels a.g j)).val∈bc a j :=
  fun j hj=>⟨(q (labels a.g j)).isLt,choice_on_mask (q (labels a.g j)).isLt (h j hj)⟩

theorem wholeBank (q : Equiv.Perm (Fin N)) (a : BSpec) (pass : work a=true)
    (covers : coversBank q a) {b : ℤ} (selected : a.whole=some b) :
    factorValue q a.g ≤ b := by
  have val:=Bool.and_eq_true_iff.mp pass
  have checked : DelacortePackedFast.packedScore 5 (len a.g) (bc a) (loss a.g) (p a.g) (bsum a.g) ≤ b := by
    simpa only [selected,decide_eq_true_eq] using val.1
  have h:=group_budget_upper (n:=5) (m:=12) (by decide)
    (fun j=>(q (labels a.g j)).val) (bc a) (w a.g) (row a.g) (p a.g)
    (sizesFit a.g) (padding a.g) (blegal q a covers)
    (fun j hj=>priceFits a.g ⟨j,hj⟩ (q (labels a.g j))) rfl
  exact h.trans checked

theorem bspan : ∀ g : G,sideLength 5 (len g)*sideLength 5 (len g) ≤ 2^16 := by decide +kernel

theorem pinnedBank (q : Equiv.Perm (Fin N)) (a : BSpec) (pass : work a=true)
    (covers : coversBank q a) {j s b : ℕ} (cells : List (ℕ × ℕ))
    (rowYes : (j,cells)∈a.pins) (cellYes : (s,b)∈cells) (hj : j < len a.g)
    (site : (q (labels a.g j)).val=s) :
    factorValue q a.g ≤ bsum a.g+(b:ℤ)-(bias:ℤ) := by
  have val:=Bool.and_eq_true_iff.mp pass
  have notEmpty : a.pins.isEmpty=false:=by
    cases eq:a.pins with
    | nil=>simp [eq] at rowYes
    | cons _ _=>rfl
  have good : checkBank 5 (len a.g) (bc a) (loss a.g) (p a.g) a.pins=true := by
    simpa only [notEmpty,Bool.false_or] using val.2
  have leg:=blegal q a covers
  have hit:= (leg j hj).2
  rw [site] at hit
  have bnd:=readBank (n:=5) (k:=len a.g) (bc a) (loss a.g) (p a.g) a.pins cells 16
    good rowYes cellYes hj hit (fun _ _ _=>min_le_left ..)
  have h:=pinned_budget_upper (n:=5) (m:=12) (by decide) hj 16 (bspan a.g)
    (fun t=>(q (labels a.g t)).val) (bc a) (w a.g) (row a.g) (p a.g)
    (sizesFit a.g) (padding a.g) leg (fun t ht=>priceFits a.g ⟨t,ht⟩ (q (labels a.g t)))
  change factorValue q a.g ≤ bsum a.g+
    (pinnedReward 5 (sideLength 5 (len a.g)) (len a.g) j (q (labels a.g j)).val 16
      (bc a) (loss a.g) (p a.g):ℤ)-(bias:ℤ) at h
  rw [site] at h
  have z:=Int.ofNat_le.mpr bnd
  omega

theorem sumCaps (σ : Equiv.Perm (Cell 5)) (u v : Fin N → ℤ) (B : G → ℤ)
    (feasible : ∀i,C i (flatSeats σ i) ≤ u i+v (flatSeats σ i))
    (caps : ∀g,factorValue (flatSeats σ) g ≤ B g) (j : Fin N) :
    (1024:ℤ)*4*(valuation 5 (lab σ):ℤ) ≤ (∑ i,u i)+(∑ s,v s)+(∑ g,B g)-
      (u j+v (flatSeats σ j)-C j (flatSeats σ j)) := by
  let q:=flatSeats σ
  let energy:=fun g : G=>∑ t : T,(p g t.val:ℤ)*radialPrefixPenalty 5
    (fun j=>(q (labels g j)).val) (t.val+1)
  have real:=full_board_energy (n:=5) (by decide) 1024 σ q rfl labels mapping
    (fun g j=>(p g j.val:ℤ)) charges coverage distinct
  have h:=matching_round q len labels w (fun i s=>1024*radialTerm 5 i.val s) energy B
    (1024*4*(valuation 5 (lab σ):ℤ)) 0 C u v cost_honest
    (by simpa only [sub_zero,Nat.cast_ofNat,energy] using real) feasible caps j
  simpa only [sub_zero] using h
end Five

namespace FiniteBounds
private abbrev Live {N} (m : Array ℕ) (q : Equiv.Perm (Fin N)) :=
  ∀i:Fin N,maskMem m i.val (q i).val=true
private abbrev PairOK (N : ℕ) := Fin N → Fin N → Fin N → Fin N → Bool

private def failsSupport {N} (m : Array ℕ) (compat : PairOK N) (i s : Fin N)
    (witness : Fin N ⊕ Fin N) : Prop :=
  match witness with
  | .inl j=>∀t:Fin N, maskMem m j.val t.val=true → compat i s j t=false
  | .inr t=>∀j:Fin N, maskMem m j.val t.val=true → compat i s j t=false

private instance instDecFails {N} (m : Array ℕ) (compat : PairOK N) (i s : Fin N)
    (witness : Fin N ⊕ Fin N) : Decidable (failsSupport m compat i s witness) := by
  cases witness <;> unfold failsSupport <;> infer_instance

theorem occupiedSupport {N} (q : Equiv.Perm (Fin N)) (m : Array ℕ) (compat : PairOK N)
    (necessary : ∀i j,compat i (q i) j (q j)=true) (live : Live m q)
    {i : Fin N} (witness : Fin N ⊕ Fin N) : ¬failsSupport m compat i (q i) witness := by
  intro h
  cases witness with
  | inl j=>have b:=h (q j) (live j);simp [necessary i j] at b
  | inr t=>
    have b:=h (q.symm t) (by simpa using live (q.symm t))
    have y:=necessary i (q.symm t);simp only [Equiv.apply_symm_apply] at y
    simp [y] at b

end FiniteBounds

open Grid FiniteBounds Packed
namespace Five

private def rowBits (m : Array ℕ) (i : ℕ) := m[i]?.getD 0
theorem bitReads (m : Array ℕ) (i s : ℕ) :
    maskMem m i s=(rowBits m i).testBit s := by
  simp only [maskMem,rowBits,Nat.testBit,Nat.one_and_eq_mod_two]
  generalize (m[i]?.getD 0 >>> s)=v
  rcases Nat.mod_two_eq_zero_or_one v with h|h <;> simp [h]

private def within (m : Array ℕ) (a : BSpec) : Bool :=
  (List.range (len a.g)).all fun j=>
    let r:=rowBits m (labels a.g j).val
    decide (r &&& rowBits a.masks j=r)

theorem within_sound (q : Equiv.Perm (Fin N)) (m : Array ℕ) (a : BSpec)
    (live : Live m q) (sub : within m a=true) : coversBank q a := by
  intro j hj
  have v:=List.all_eq_true.mp sub j (List.mem_range.mpr hj)
  have e : rowBits m (labels a.g j).val &&& rowBits a.masks j=rowBits m (labels a.g j).val:=of_decide_eq_true v
  have y:=congrArg (fun z : ℕ=>z.testBit (q (labels a.g j)).val) e
  have h:=live (labels a.g j)
  rw [bitReads] at h ⊢
  simpa only [Nat.testBit_and,h,Bool.true_and] using y

private def requested (a : BSpec) (j s b : ℕ) : Bool :=
  a.pins.any fun r=>decide (r.1=j) && decide ((s,b)∈r.2)

theorem request_sound {a : BSpec} {j s b : ℕ} (yes : requested a j s b=true) :
    ∃ cells,(j,cells)∈a.pins ∧ (s,b)∈cells := by
  obtain ⟨⟨r,c⟩,mem,h⟩:=List.any_eq_true.mp yes
  obtain ⟨rr,rc⟩:=Bool.and_eq_true_iff.mp h
  change decide (r=j)=true at rr
  obtain rfl:=of_decide_eq_true rr
  exact ⟨c,mem,of_decide_eq_true rc⟩

private structure Token where
  id : ℕ
  pin : Option (ℕ × ℕ) -- if present, the group row and a proposed reward cap
  deriving Inhabited

private def tokenValue (bank : ℕ → BSpec) (x : Token) : ℤ :=
  let a:=bank x.id
  match x.pin with
  | none=>a.whole.getD 0
  | some (_,b)=>bsum a.g+(b:ℤ)-(bias:ℤ)

private def goodRead (bank : ℕ → BSpec) (x : Token) (g : G) (i s : Fin N) : Bool :=
  let a:=bank x.id
  decide (a.g=g) &&
    (match x.pin with
     | none=>a.whole.isSome
     | some (j,b)=>decide (j < len a.g) && decide (labels a.g j=i) && requested a j s.val b)

theorem token_supply (q : Equiv.Perm (Fin N)) (bank : ℕ → BSpec) (x : Token) (g : G) (i : Fin N)
    (pass : work (bank x.id)=true) (sub : coversBank q (bank x.id))
    (selected : goodRead bank x g i (q i)=true) : factorValue q g ≤ tokenValue bank x := by
  let a:=bank x.id
  have ⟨eq,ok⟩:=Bool.and_eq_true_iff.mp selected
  have ag : a.g=g:=of_decide_eq_true eq
  rw [←ag]
  cases pp : x.pin with
  | none=>
    have live : a.whole.isSome=true:=by simpa only [pp] using ok
    cases d : a.whole with
    | none=>simp [d] at live
    | some b=>
      have v:=wholeBank q a pass sub d
      simpa only [tokenValue,pp,show (bank x.id).whole=some b from d,Option.getD_some] using v
  | some b=>
    rcases b with ⟨j,c⟩
    obtain ⟨both,y⟩:=Bool.and_eq_true_iff.mp (show ((_ && _) && _)=true by simpa only [pp] using ok)
    have ⟨jl,lb⟩:=Bool.and_eq_true_iff.mp both
    obtain ⟨cells,rc,bc'⟩:=request_sound y
    have jb : j < len a.g:=of_decide_eq_true jl
    have label : labels a.g j=i:=of_decide_eq_true lb
    have v:=pinnedBank q a pass sub cells rc bc' jb (by rw [label])
    simpa only [tokenValue,pp] using v
end Five

open Grid FiniteBounds Packed
namespace Five

private structure Removed where
  i : Fin N
  s : Fin N
  special : List (G × Token)
private structure Round where
  u : Array ℤ
  v : Array ℤ
  ordinary : Array ℕ
  exclusions : List Removed

private def ru (r : Round) (i : Fin N) : ℤ := r.u[i.val]?.getD 0
private def rv (r : Round) (s : Fin N) : ℤ := r.v[s.val]?.getD 0
private def pick (r : Round) (x : Removed) (g : G) : Token :=
  ((x.special.lookup g).getD ⟨r.ordinary[g.val]?.getD 0,none⟩)
private def readOk (bank : ℕ → BSpec) (m : Array ℕ) (r : Round) (x : Removed) : Bool :=
  decide (∀g:G,goodRead bank (pick r x g) g x.i x.s=true ∧ within m (bank (pick r x g).id)=true)

private def edgeCheck (bank : ℕ → BSpec) (m : Array ℕ) (r : Round) (total : ℤ) (x : Removed) : Bool :=
  readOk bank m r x &&
  decide (total+(∑ g:G,tokenValue bank (pick r x g))-
    (ru r x.i + rv r x.s - C x.i x.s) < 25190400)

theorem noEdge (σ : Equiv.Perm (Cell 5)) (bank : ℕ → BSpec) (trusted : ∀ id,work (bank id)=true)
    (m : Array ℕ) (r : Round) (x : Removed) (live : Live m (flatSeats σ))
    (big : 6149 < valuation 5 (lab σ))
    (feasible : ∀i,C i (flatSeats σ i) ≤ ru r i+rv r (flatSeats σ i))
    (checked : edgeCheck bank m r ((∑ i,ru r i)+(∑ s,rv r s)) x=true) :
    flatSeats σ x.i≠x.s := by
  intro occupied
  have ⟨reads,ub⟩:=Bool.and_eq_true_iff.mp checked
  have rd : ∀g:G,goodRead bank (pick r x g) g x.i x.s=true ∧ within m (bank (pick r x g).id)=true :=
    of_decide_eq_true reads
  have caps (g : G) : factorValue (flatSeats σ) g ≤ tokenValue bank (pick r x g) := by
    apply token_supply (flatSeats σ) bank (pick r x g) g x.i (trusted _) (within_sound _ _ _ live (rd g).2)
    rw [occupied];exact (rd g).1
  have h:=sumCaps σ (ru r) (rv r) _ feasible caps x.i
  rw [occupied] at h
  have u:=of_decide_eq_true ub
  omega

private def dualOk (m : Array ℕ) (r : Round) : Bool :=
  decide (∀i s : Fin N,maskMem m i.val s.val=true → C i s ≤ ru r i+rv r s)
private def hit (x : Removed) (i s : Fin N) := decide (x.i=i ∧ x.s=s)
end Five

open Grid FiniteBounds Packed
namespace Five

private def opts (M : ℕ → ℕ → Bool) (g : G) (j : ℕ) := domainChoices N M (labels g j).val
private def checkGroup (M : ℕ → ℕ → Bool) (g : G) : ℤ :=
  DelacortePackedFast.packedScore 5 (len g) (opts M g) (loss g) (p g)
    (∑ j ∈ Finset.range (len g),row g j)

/-- The complete board inequality at any restricted state, using any legitimate
matching prices. Values supplied by search must be proved against the real caps. -/
theorem validRound (σ : Equiv.Perm (Cell 5)) (M : ℕ → ℕ → Bool)
    (u v : Fin N → ℤ) (b : G → ℤ)
    (live : ∀ i : Fin N,M i.val (flatSeats σ i).val=true)
    (dual : ∀ i s : Fin N,M i.val s.val=true → C i s ≤ u i+v s)
    (caps : ∀g,checkGroup M g=b g) (j : Fin N) :
    (1024:ℤ)*4*(valuation 5 (lab σ):ℤ) ≤
    (∑ i,u i)+(∑ s,v s)+(∑ g,b g)-(u j+v (flatSeats σ j)-C j (flatSeats σ j)) := by
  let q:=flatSeats σ
  let z:=fun (g : G) (i : ℕ)=>(q (labels g i)).val
  let energy:=fun g : G=>∑ j : T,(p g j.val:ℤ)*radialPrefixPenalty 5 (z g) (j.val+1)
  have real:=full_board_energy (n:=5) (by decide) 1024 σ q rfl labels mapping
    (fun g j=>(p g j.val:ℤ)) charges coverage distinct
  have bound (g : G) : (∑ t ∈ Finset.range (len g),w g t (q (labels g t)).val)-
      energy g ≤ b g := by
    exact group_budget_upper (n:=5) (m:=12) (by decide) (z g) (opts M g) (w g) (row g) (p g)
      (sizesFit g) (padding g)
      (fun i _=>⟨(q (labels g i)).isLt, choice_on_mask (q (labels g i)).isLt (live (labels g i))⟩)
      (fun i hi=>priceFits g ⟨i,hi⟩ (q (labels g i))) (caps g)
  have h:=matching_round q len labels w (fun i s=>1024*radialTerm 5 i.val s) energy b
    (1024*4*(valuation 5 (lab σ):ℤ)) 0 C u v cost_honest
    (by simpa only [sub_zero,Nat.cast_ofNat,energy,z] using real)
    (fun i=>dual i (q i) (live i)) bound j
  simpa only [sub_zero] using h

theorem startingMask (σ : Equiv.Perm (Cell 5)) (big : 6149 < valuation 5 (lab σ)) :
    ∀ i : Fin N, maskMem rootMask i.val (flatSeats σ i).val=true := by
  intro i
  have cap (g : G) : checkGroup (fun _ _=>true) g=answer g := by
    have e : opts (fun _ _=>true) g=choices := by
      funext j;simp [opts,domainChoices,choices]
    simpa only [checkGroup,e] using packedCaps g
  have f:=validRound σ (fun _ _=>true) U V answer (fun _=>rfl)
    (fun i s _=>by rw [cost_honest];exact unary i s) cap i
  rw [sumBudget] at f
  apply rootElims;omega
end Five


namespace FiniteBounds

/-- A board can be relabeled into strict order within every true twin
class. Any distinguished sites are kept exactly as they were. Keeping the
singleton-label positions lets a spatial symmetry move a branch to its
orbit representative *before* sorting again, with no loss of coverage. -/
theorem sort_with_pins {I L : Type*} [Fintype I] [Fintype L] [DecidableEq I]
    (q : I ≃ L) (frozen : Finset I) (score : (I ≃ L) → ℤ)
    (num : L → ℤ) (inject : Function.Injective num) (priority : I → ℤ)
    (twins : L → L → Prop)
    (exchange : ∀ (r : I ≃ L) (a b : I), twins (r a) (r b) →
      score ((Equiv.swap a b).trans r) = score r) :
    ∃ r : I ≃ L, (∀ p ∈ frozen, r p=q p) ∧ score r=score q ∧
      (∀ a b, a∉frozen → b∉frozen → priority a < priority b →
        twins (r a) (r b) → num (r a) < num (r b)) := by
  classical
  let sec (r : I ≃ L) := ∑ p, priority p*num (r p)
  let A := Finset.univ.filter (fun r : I ≃ L => (∀ p ∈ frozen, r p=q p) ∧ score r=score q)
  have here : q∈A := by simp [A]
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image A sec ⟨q,here⟩
  obtain ⟨pins,sc⟩ := (Finset.mem_filter.mp hr).2
  refine ⟨r,pins,sc,?_⟩
  intro a b af bf ab tw
  have ne : a ≠ b := fun e => (ne_of_lt ab) (congrArg priority e)
  have neq : num (r a) ≠ num (r b) := fun e => ne (r.injective (inject e))
  by_contra! bad
  have rev : num (r b) < num (r a) := lt_of_le_of_ne bad (Ne.symm neq)
  let θ := (Equiv.swap a b).trans r
  have hw : θ ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,(exchange r a b tw).trans sc⟩
    intro p hp
    have hpa : p≠a := fun e => af (e ▸ hp)
    have hpb : p≠b := fun e => bf (e ▸ hp)
    simpa [θ,Equiv.swap_apply_of_ne_of_ne hpa hpb] using pins p hp
  have bound := hmax θ hw
  have diff (p : I) :
      priority p*num (θ p)-priority p*num (r p) =
       (if p=a then priority a*(num (r b)-num (r a)) else 0) +
       (if p=b then priority b*(num (r a)-num (r b)) else 0) := by
    change priority p*num (r ((Equiv.swap a b) p))-_ = _
    by_cases h : p=a
    · subst p; simp [ne]; ring
    · by_cases k : p=b
      · subst p; simp [ne.symm]; ring
      · simp [h,k,Equiv.swap_apply_of_ne_of_ne]
  have delta : sec θ-sec r = priority a*(num (r b)-num (r a))+
      priority b*(num (r a)-num (r b)) := by
    let u := priority a*(num (r b)-num (r a))
    let v := priority b*(num (r a)-num (r b))
    have single (p : I) (z : ℤ) : (∑ t : I, if t=p then z else 0)=z := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro j _ n; simp [n]
      · simp
    calc
      _ = ∑ p, (priority p*num (θ p)-priority p*num (r p)) :=
        (Finset.sum_sub_distrib (fun p : I => priority p*num (θ p))
          (fun p : I => priority p*num (r p))).symm
      _ = ∑ p : I, ((if p=a then u else 0)+(if p=b then v else 0)) :=
        Finset.sum_congr rfl (fun p _ => diff p)
      _ = u+v := by rw [Finset.sum_add_distrib,single,single]
  nlinarith only [bound,delta,mul_pos (sub_pos.mpr ab) (sub_pos.mpr rev)]

end FiniteBounds

namespace Grid
private def revOr {n : ℕ} (b : Bool) : Fin n ≃ Fin n := if b then Fin.revPerm else Equiv.refl _
private def flip {n : ℕ} (u v : Bool) : Cell n ≃ Cell n := (revOr u).prodCongr (revOr v)

private theorem flip_axis {n} (b : Bool) (t z : Fin n) :
    (((revOr b t).val:ℤ)-((revOr b z).val:ℤ))^2 = ((t.val:ℤ)-(z.val:ℤ))^2 := by
  cases b with
  | false => rfl
  | true =>
    have ident (i : Fin n) : ((revOr true i).val:ℤ) = (n:ℤ)-1-(i.val:ℤ) := by
      change ((n-(i.val+1):ℕ):ℤ) = _
      have := i.isLt
      omega
    rw [ident,ident]
    ring

theorem flip_raw {n} (u v : Bool) (σ : Equiv.Perm (Cell n)) :
    rawGrid n (lab ((flip u v).trans σ)) = rawGrid n (lab σ) := by
  let T : Cell n ≃ Cell n := flip u v
  let d (p q : Cell n) : ℕ := (((p.1.val:ℤ)-(q.1.val:ℤ))^2+((p.2.val:ℤ)-(q.2.val:ℤ))^2).toNat
  let f (p q : Cell n) := Nat.gcd (lab σ p) (lab σ q)*d p q
  have iso (p q : Cell n) : d (T p) (T q) = d p q := by
    exact congrArg Int.toNat (congrArg₂ (fun (a b : ℤ) => a+b)
      (flip_axis u p.1 q.1) (flip_axis v p.2 q.2))
  calc
    _ = ∑ p, ∑ q, f (T p) (T q) := by
      unfold rawGrid
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      change Nat.gcd (lab σ (T p)) (lab σ (T q))*d p q = _
      simp only [f,iso]
    _ = ∑ p, ∑ q, f (T p) q := by
      apply Finset.sum_congr rfl
      intro p _
      exact T.sum_comp (f (T p))
    _ = _ := T.sum_comp (fun p => ∑ q, f p q)

end Grid
namespace Grid
/-- Interchanging labels with identical gcd profiles against every third
label preserves every unordered edge weight. Loops have zero distance.
This includes all neutral labels and a few additional prime-power pairs. -/
theorem swap_twins {n : ℕ} (σ : Equiv.Perm (Cell n)) {a b : Cell n}
    (twin : ∀ j, j ≠ a → j ≠ b →
      Nat.gcd (lab σ a) (lab σ j)=Nat.gcd (lab σ b) (lab σ j)) :
    rawGrid n (lab ((Equiv.swap a b).trans σ)) = rawGrid n (lab σ) := by
  by_cases ab : a=b
  · subst b; simp
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases pq : p=q
  · subst q; simp
  change Nat.gcd (lab σ ((Equiv.swap a b) p)) (lab σ ((Equiv.swap a b) q)) * _ = _
  congr 1
  by_cases pa : p=a
  · subst p
    by_cases qb : q=b
    · subst q; simp [Nat.gcd_comm]
    · have qa := Ne.symm pq
      simpa [Equiv.swap_apply_of_ne_of_ne qa qb] using (twin q qa qb).symm
  · by_cases pb : p=b
    · subst p
      by_cases qa : q=a
      · subst q; simp [Nat.gcd_comm]
      · have qb := Ne.symm pq
        simpa [Equiv.swap_apply_of_ne_of_ne qa qb] using (twin q qa qb)
    · have fixed := Equiv.swap_apply_of_ne_of_ne pa pb
      by_cases qa : q=a
      · subst q
        simp only [fixed,Equiv.swap_apply_left,Nat.gcd_comm (lab σ p)]
        exact (twin p pa pb).symm
      · by_cases qb : q=b
        · subst q
          simp only [fixed,Equiv.swap_apply_right,Nat.gcd_comm (lab σ p)]
          exact twin p pa pb
        · simp [fixed,Equiv.swap_apply_of_ne_of_ne qa qb]
end Grid
open Grid
namespace FiniteBounds
private def twinID {N} (i j : Fin N) :=
  ∀ t : Fin N,t≠i → t≠j → Nat.gcd (i.val+1) (t.val+1)=Nat.gcd (j.val+1) (t.val+1)

theorem flip_to_anchor {n} (σ : Equiv.Perm (Cell n)) (a : Fin (n*n)) (origin : Cell n)
    (u v : Bool) (moves : finProdFinEquiv (flip u v origin)=flatSeats σ a) :
    ∃ ρ : Equiv.Perm (Cell n),flatSeats ρ a=finProdFinEquiv origin ∧
      valuation n (lab ρ)=valuation n (lab σ) := by
  let θ:=(flip u v).trans σ
  have m : flip u v origin=(labelEq σ).symm a:=finProdFinEquiv.injective moves
  have l : labelEq θ origin=a := by
    change labelEq σ (flip u v origin)=_
    rw [m,Equiv.apply_symm_apply]
  have seat : (labelEq θ).symm a=origin := (labelEq θ).symm_apply_eq.mpr l.symm
  refine ⟨θ,congrArg finProdFinEquiv seat,?_⟩
  change rawGrid n (lab θ)/2=rawGrid n (lab σ)/2
  rw [flip_raw]

theorem sort_anchored {n} (σ : Equiv.Perm (Cell n)) (a : Fin (n*n)) (origin : Cell n)
    (pinned : flatSeats σ a=finProdFinEquiv origin) :
    ∃ ρ : Equiv.Perm (Cell n),flatSeats ρ a=finProdFinEquiv origin ∧
      valuation n (lab ρ)=valuation n (lab σ) ∧
      ∀i j : Fin (n*n),i≠a → j≠a → i < j → twinID i j → flatSeats ρ i < flatSeats ρ j := by
  classical
  let idx:=fun (p : Cell n)=>(finProdFinEquiv p : Fin (n*n))
  let num:=fun (p : Cell n)=>((idx p).val:ℤ)
  have inject : Function.Injective num := by
    intro p r eq;apply finProdFinEquiv.injective;apply Fin.ext
    change ((finProdFinEquiv p).val:ℤ)=((finProdFinEquiv r).val:ℤ) at eq
    exact_mod_cast eq
  have swap (r : Equiv.Perm (Cell n)) (p s : Cell n) (tw : twinID (idx (r p)) (idx (r s))) :
      (rawGrid n (lab ((Equiv.swap p s).trans r)):ℤ)=(rawGrid n (lab r):ℤ) := by
    exact_mod_cast swap_twins r (fun j jp js=>tw (idx (r j))
      (fun h=>jp (r.injective (finProdFinEquiv.injective h)))
      (fun h=>js (r.injective (finProdFinEquiv.injective h))))
  obtain ⟨ρ,frozen,raw,order⟩:=sort_with_pins σ {origin} (fun r=>(rawGrid n (lab r):ℤ))
    num inject num (fun x y=>twinID (idx x) (idx y)) swap
  have f : ρ origin=σ origin:=frozen origin (by simp)
  have seat : (labelEq σ).symm a=origin:=finProdFinEquiv.injective pinned
  have same : labelEq ρ origin=a := by
    change idx (ρ origin)=a
    rw [f,←seat]
    exact (labelEq σ).apply_symm_apply a
  have site : (labelEq ρ).symm a=origin:=(labelEq ρ).symm_apply_eq.mpr same.symm
  refine ⟨ρ,congrArg finProdFinEquiv site,?_,?_⟩
  · change rawGrid n (lab ρ)/2=rawGrid n (lab σ)/2
    exact congrArg (·/2) (Int.ofNat_inj.mp raw)
  intro i j ia ja ij tw
  let U:=(labelEq ρ).symm i;let V:=(labelEq ρ).symm j
  have ui : idx (ρ U)=i:=(labelEq ρ).apply_symm_apply i
  have vj : idx (ρ V)=j:=(labelEq ρ).apply_symm_apply j
  have notO (t : Fin (n*n)) (ne : t≠a) : (labelEq ρ).symm t∉({origin}:Finset (Cell n)) := by
    simpa only [Finset.mem_singleton,←site,Equiv.apply_eq_iff_eq] using ne
  by_contra! bad
  have neq : flatSeats ρ j≠flatSeats ρ i:=fun h=>ij.ne ((flatSeats ρ).injective h).symm
  have rev:=lt_of_le_of_ne bad neq
  have vlt : num V < num U:=by
    change ((flatSeats ρ j).val:ℤ) < ((flatSeats ρ i).val:ℤ)
    exact_mod_cast (show (flatSeats ρ j).val < (flatSeats ρ i).val from rev)
  have ts : twinID (idx (ρ V)) (idx (ρ U)) := by
    rw [ui,vj];intro t t1 t2;exact (tw t t2 t1).symm
  have flipOrder:=order V U (notO j ja) (notO i ia) vlt ts
  change ((idx (ρ V)).val:ℤ) < ((idx (ρ U)).val:ℤ) at flipOrder
  rw [ui,vj] at flipOrder
  omega
end FiniteBounds

open FiniteBounds
namespace Five
theorem anchorOrbit : ∀ t : Fin N,maskMem rootMask 23 t.val=true →
    ∃u v : Bool,finProdFinEquiv (flip u v ((0,0):Cell 5))=t := by decide +kernel
end Five

open Grid FiniteBounds
namespace Five

private def tags : Array ℕ := #[1,0,0,0,2,0,0,3,0,0,0,0,1,0,0,3,1,0,1,0,0,0,1,0,2]
private def before (i j : Fin N) : Bool :=
  let t:=tags[i.val]?.getD 0
  decide (t≠0 ∧ t=tags[j.val]?.getD 0 ∧ i < j)
private instance tidDec (i j : Fin N) : Decidable (twinID i j) := by unfold twinID;infer_instance
theorem realBefore : ∀i j:Fin N,before i j=true → i≠23 ∧ j≠23 ∧ i < j ∧ twinID i j := by decide +kernel

private def admiss : PairOK N := fun i s j t=>
  decide ((i=j ↔ s=t) ∧ (before i j=true → s < t) ∧ (before j i=true → t < s))
private def Sorted (q : Equiv.Perm (Fin N)) := ∀i j:Fin N,i≠23 → j≠23 → i < j → twinID i j → q i < q j
theorem sortedAdmiss (q : Equiv.Perm (Fin N)) (sort : Sorted q) :
    ∀i j:Fin N,admiss i (q i) j (q j)=true := by
  intro i j
  apply decide_eq_true
  have ord (u v : Fin N) (b : before u v=true) : q u < q v:=by
    obtain ⟨ua,va,lt,tw⟩:=realBefore u v b;exact sort u v ua va lt tw
  exact ⟨⟨fun h=>congrArg q h,fun h=>q.injective h⟩,ord i j,ord j i⟩

private structure Reason where
  i : Fin N
  s : Fin N
  why : Fin N ⊕ Fin N

theorem normalizedViolation (σ : Equiv.Perm (Cell 5)) (big : 6149 < valuation 5 (lab σ)) :
    ∃ρ : Equiv.Perm (Cell 5),6149 < valuation 5 (lab ρ) ∧ (flatSeats ρ 23).val=0 ∧ Sorted (flatSeats ρ) := by
  have h:=startingMask σ big 23
  obtain ⟨u,v,moves⟩:=anchorOrbit (flatSeats σ 23) h
  obtain ⟨θ,seat,e⟩:=flip_to_anchor σ 23 (0,0) u v moves
  obtain ⟨ρ,at0,r,s⟩:=sort_anchored θ 23 (0,0) seat
  exact ⟨ρ,by rwa [r,e],congrArg Fin.val at0,s⟩
end Five

open Grid FiniteBounds Packed
namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def dictPrice : Array ℤ := #[-36028797018963968,-36028797018927104,-36028797018910720,-36028797018894336,0,102400,143360,180224,192512,196608,204800,208896,212992,217088,225280,229376,233472,262144,274432,278528,290816,348160,368640,385024,397312,401408,417792,425984,430080,442368,446464,456704,468992,473088,475136,478208,485376,489472,516096,528384,532480,540672,544768,550229,552960,557056,561152,569344,573440,585728,620544,753664,757760,761856,765952,774144,778240,786432,790528,835584,863403,866986,950954,991232,999424,1015808,1030144,1042432,1048576,1052672,1098410,1130496,1159168,1220608,1247232,1265664,1268736,1306624,1340757,1347584,1411072,1637718,2258262,2504704,2588672,2736128,3112960,36028797019312128]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def priceCodes : Array ℕ := #[0xcac10fa67c11e8446b4e048c21916442558c221c304,0x5174c1d51742828a74c02840ac1d0a0a29d5174c1d04,0xcac10fa67c11e8446b4e04aa21916442558c221c304,0x474c1d51742828a74c02840ac1d0a0a29d5174c1d04,0xcac10fa6a811e8446b4e04aa21916442558c221c304,0x474c1d51742828a74c02840ac1d0a0a29d0474c1d04,0xcac10fa6a81298446b4e04aa22816442558c221c304,0x474c1d04742828a08c02840ac1d0a0a29d0474c1d04,0xcac10fa6a81298446b4e04aa22848442670c221c304,0x474c1d04742828a08c02840ac020a0a29d0408c1d04,0xcac10fa6a81298446b4e04aa22848882670c221c304,0x474c1d04742828a08102840ac020a0a29d0408c1d04,0xcac10fa6a81298498b4e04aa22848882670c221c304,0x474c0204742828a08102840ac020a0a29d0408c1d04,0xcac10fcda81298498b4e04aa22848882670c221c304,0x474c0204742828a08102840ac020a0a29d0408c0204,0xcac10fcda812984993e484aa22848882670c221c304,0x408c0204082828a08102840ac020a0a29d0408c0204,0xcac10fcda812984993ce04aa22848882670c221c304,0x408c0204742828a08102840ac020a0a29d0408c0204,0xcac10fcda812984993e484aa22848886670c221c304,0x408c0204082828408102840ac020a0a29d0408c0204,0xcac1104da812984993e004aa22848882670c241c304,0x40810204702828a08102840ac020a0a29c0408c0204,0xcac1104da81298498bce84aa22848882670c761c304,0x470c0204702828a08102840a1020a0a2820408c1c04,0xcac1104da812984993ce84aa22848886670c761c304,0x470c0204082828a08102840a102040a2820408c1c04,0xcac1254da812984993e484aa228488866739761c304,0x408c0204082828a08102840a102040a282040810204,0x474c0204082828a08102840ac020a0a29d0408c1d04,0xcac1104da81298498b4e04aa22848882670c221c304,0x470c0204082828a08102840ac020a0a29d0408c1d04,0xcac112cda81298498c0f04aa32848882670c261c304,0x468c0204082828a08102840ab420a0a29b8408b1b84,0xcac112cda81298498c2484aa3a848882670c261c304,0x468c0204082828a08102840ab420a0a29b8408a4204,0xcac112cda812984991e484aa3a848886670c761c304,0x468c0204082828408102840a1020a0a2868408a4204,0xcac112cda81298498c2004aa26848882670c261c304,0x468c0204082828a08102840ab420a0a29b840811b84,0x408c0204742828a08102840ac020a0a29d0408c1d04,0xcac1104da81298498bce04aa22848882670c221c304,0x408c0204702828a08102840ac020a0a29d0408c1c04,0xfac1124da812984993cf04aa2e848882670c261c304,0x408b42046a2828a08102840ab420a0a29b8408b4204,0x39ac1254da812984993cf04aa2e848882670c261c304,0x40810204082828a08102840ab420a0a29b8408b4204,0x39ac1654da812984993e004aa2e848882671a281c304,0x40810204081020a08102840ab420a0a29a840810204,0x39ac1654da816984993e485aa6284888ce71a765ca85,0x4081020408102040810204081020408102040810204,0x39ac1654da816984993e005aa6284888ce71a8a5ca85,0xcac11027a81298488bce84aa22848882670c241c304,0x47011c04702828a08102840ac020a0a29c0408c1c04,0xcac10fa6a81298446b4e04aa22848962670c221c304,0x474c1d04082828a08c02840ac020a0a29d0408c1d04,0xcac10fa6a81298498b4e04aa22848962670c221c304,0x474c0204082828a08c02840ac020a0a29d0408c1d04,0xcac10fcda81298498b4e04aa22848962670c221c304,0x474c0204082828a08c02840ac020a0a29d0408c0204,0xcac10fcda812984993cd84aa22848962670c221c304,0x408c0204082828a08c02840ac020a0a29d0408c0204,0xcac10fcda812984993cd84aa22848962670c8a5c304,0x408c0204082828408c02840ac020a0a2820408c0204,0x39ac1614da816984993e005aada848966671a8a5ca85,0x474c0204082828a08c02840ac020a0a2820408c1d04,0xcac1104da812984993cd84aa22848962670c761c304,0x408c0204082828a08c02840a1020a0a2820408c1c04,0x408c0204082828a08c02840ac020a0a29d0408c1d04,0xcac10fcda812984993ce04aa22848962670c221c304,0xcac10fcda812984993e004aa22848962670c8a1c304,0x408c0204082828a08c02840ac020a0a282040810204,0xcac10fcda812984993e484aa22848962670c221c304,0x408c0204082828a08c02840ac020a0a2820408c0204,0xcac10fcda812984993e484aa22848966670c221c304,0x408c0204082828a08c02840ac02040a2820408c0204,0xcac1214da812984993e484aa228489666739221c304,0x408c0204082828a08102840ac02040a282040810204,0x408c0204082828a08c02840a1020a0a2820408c0204,0x408c0204082828a08c02840ac020a0a2820408c1d04,0xcac10fa6a81298488b4e04aa22848962670c221c304,0x47411d04082828a08c02840ac020a0a29d0408c1d04,0xcac10fa6a81298488b4e04aa228489626739221c304,0x47411d04082828a08c02840ac020a0a29d040811d04,0xcac110a8a81298488c0f04aa2e8489626739261c304,0x46e11b84082828a08b42840ab420a0a29b840811b84,0xcac110cda812984893cf04aa268489626739761c304,0x46e10204082828a08b42840a1020a0a282040811b84,0x47410204742828a08c02840ac020a0a29d0408c1d04,0xcac10fcda812984993ce84aa22848882670c221c304,0x408c0204702828a08102840ac020a0a29d0408c0204,0xcac1214da812984993ce84aa22848882670c241c304,0x408c0204702828a08102840ac020a0a29c040810204,0xcac1214da812984993e484aada848882670c241c304,0x40810204082828a08102840ac020a0a29c040810204,0xcac1214da812984993e484aada848886670c241c304,0x40810204082828408102840ac020a0a29c040810204,0xcac1214da812984993e484aada848886670c8a1c304,0x40810204082828408102840ac020a0a282040810204,0xcac1254da812984993ce84aa228488826739761c304,0x408c0204702828a08102840a1020a0a282040810204,0x39ac1654da812984993e484aa628488826739761c304,0x40810204081020a08102840a1020a0a282040810204,0xcac1254da81298498bce84aa228488826739761c304,0x470c0204702828a08102840a1020a0a282040810204,0xcac1214da81298498bce84aa22848882673f761c304,0x10ac112cda81298498c0f04aa32848882670c261c304,0x468b0204082828a08102840ab420a0a29b8408b1b84,0xcac1104da812984993e004aa2284888ce70c8a1c304,0x470c0204082828a08102840a1020a0a282040810204,0x39ac121cda812984993e084aada848886670c761c304,0x41410204082828408102840a1020a0a282040810504,0xeac1104da81298498bce84aa2a848882670c241c304,0x408b8204702828a08102840ab820a0a29c0408b9c04,0xeac1104da812984993ce84aa2a848882670c241c304,0x408b8204702828a08102840ab820a0a29c0408b8204,0x39ac1104da812984993ce84aa2a848882670c241c304,0x40810204702828a08102840ab820a0a29c0408b8204,0x39ac1104da812984993e004aa2a848882670c241c304,0x40810204702828a08102840ab820a0a29c040810204,0xcac1254da812984993e004aa22848882670c761c304,0xcac10fcda812984993ce84aa2e848962670c8a5c304,0x408b4204082828408b42840ac020a0a2820408c0204,0xcac10fcda812984993e004aa22848962670c221c304,0x408c0204082828a08102840ac020a0a2820408c1d04,0x408c0204082828a08c02840ac020a0a29d040810204,0x408c0204082828a08c02840a1020a0a29d0408c0204,0xcac110aaa81298488c4f04aa2e8489626739261c304,0x46a11a84082828a08b42840ab420a0a29b840811b84,0xcac10fa6a811e0446b4e04aa22916442558c221c304,0x474c1d04742828a74c02840ac1d0a0a29d0474c1d04,0x474c0204742828a74c02840ac1d0a0a29d0474c1d04,0x474c0204742828a74c02840ac020a0a29d0408c1d04,0x474c0204742828a74102840ac020a0a29d0408c1d04,0x3ac1254da812984893e484aada848880a7037604004,0x40810204095c2d708102840a102570b5c2040810204,0x474c0204742828a08c02840ac020a0a29d0408c1d04,0xcac10fcda81298498b4e04aa22848962670c761c304,0x474c0204082828a08c02840a1020a0a2820408c1d04,0xcac1214da812984993ce04aa22848962670c221c304,0xdac1214da812984993ce04aa26848962670c221c304,0x408bc204082828a08102840ac020a0a29d0408bc204,0x39ac1214da812984993e004aada848962670c8a1c304,0x40810204082828a08102840a1020a0a282040810204,0xcac1214da812984993ce04aa26848962670c221c304,0x40810204082828a08c02840ac020a0a29d0408bc204,0x47410204082828a74c02840ac020a0a29d0408c1d04,0xcac11026a812984893ce04aa228489666739221c304,0x47410204082828a08c02840ac02040a29d040811c04,0xcac10fcda812984993e484aa22848962670c761c304,0xcac1214da812984993e484aada848966670c761c304,0x40810204082828a08c02840a102040a282040810204,0xcac1254da812984993e004aa22848962670c761c304,0x408c0204082828a08c02840a1020a0a282040810204,0xcac1104da812984893e484aa228489666739761c304,0x40810204082828a08c02840a102040a282040811c04]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def field (z offset mod : ℕ) := (z >>> offset) % mod
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def decodePrice (word : ℕ) : Array ℤ := Array.ofFn (fun i : Fin N=>dictPrice[field word (7*i.val) 128]?.getD 0)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def state (i : ℕ) : Array ℕ :=
  let k := i%16
  let miss : Array ℕ := Array.replicate 25 0
  match i/16 with
  | 0 => ((#[#[0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1,0x1ffffff],#[0xfffffe,0x1fffffe,0x1fffffe,0x1fffffe,0xfffffe,0x1fffffe,0x1fffffe,0xfffffe,0x1fffffe,0x1fffffe,0x1fffffe,0x1fffffe,0xfffffe,0x1fffffe,0x1fffffe,0x1fffffe,0xfffffe,0x1fffffe,0xfffffe,0x1fffffe,0x1fffffe,0x1fffffe,0x1fffffe,0x1,0x1fffffe],#[0x7ffffe,0x1fffffe,0x1fffffe,0x1fffffe,0xfffffe,0x1fffffe,0x1fffffe,0xfffffe,0x1fffffe,0x1fffffe,0x1fffffe,0x1fffffe,0x7ffffc,0x1fffffe,0x1fffffe,0x1fffffc,0x7ffffc,0x1fffffe,0xfffffc,0x1fffffe,0x1fffffe,0x1fffffe,0x1fffffc,0x1,0x1fffffc],#[0x3ffffe,0x1fffffe,0x1fffffe,0x1fffffe,0xfffffe,0x1fffffe,0x1fffffe,0xfffffe,0x1fffffe,0x1fffffe,0x1fffffe,0x1fffffe,0x3ffffc,0x1fffffe,0x1fffffe,0x1fffffc,0x7ffff8,0x1fffffe,0xfffff8,0x1fffffe,0x1fffffe,0x1fffffe,0x1fffff8,0x1,0x1fffffc],#[0x1ffffe,0x1fffffe,0x1fffffe,0x1fffffe,0xfffffe,0x1fffffe,0x1fffffe,0xfffffe,0x1fffffe,0x1fffffe,0x1fffffe,0x1fffffe,0x3ffffc,0x1fffffe,0x1fffffe,0x1fffffc,0x7ffff8,0x1fffffe,0xfffff0,0x1fffffe,0x1fffffe,0x1fffffe,0x1fffff0,0x1,0x1fffffc],#[0x1ffffe,0x1fffffe,0x1fffffe,0x1fffffe,0xfffffe,0x1fffffe,0x1fffffe,0xfffffe,0x1fffffe,0x1fffffe,0x1fffffe,0x1fffffe,0x3ffffc,0x1fffffe,0x1fffffe,0x1fffffc,0x7ffff8,0x1fffffe,0xfffff0,0x1fffffe,0x1fffffe,0x1fffffe,0x1ffffe0,0x1,0x1fffffc],#[0x739c0,0x729c0,0x454544,0xedc76e,0xedc76e,0xe8c62e,0xedc76e,0xe8c208,0xe8c62e,0xf8c63e,0xedc76e,0x1000000,0x739c0,0xe8c62e,0xe8c62e,0xe8c208,0x739c0,0x1b8823a,0x739c0,0x1100010,0xe8c62e,0xe8c62e,0x739c0,0x1,0xedc76c],#[0x339c0,0x729c0,0x454544,0xedc76e,0x6dc76e,0xe8c62e,0xedc76e,0x68c208,0xe8c62e,0xf8c63e,0xedc76e,0x1000000,0x33980,0xe8c62e,0xe8c62e,0xe8c200,0x33980,0xb8823a,0x33980,0x100010,0xe8c62e,0xe8c62e,0x73980,0x1,0xedc76c],#[0x139c0,0x729c0,0x454544,0xedc76e,0x6dc76e,0xe8c62e,0xedc76e,0x68c208,0xe8c62e,0xf8c63e,0xedc76e,0x1000000,0x13980,0xe8c62e,0xe8c62e,0xe8c200,0x13900,0xb8823a,0x33900,0x100010,0xe8c62e,0xe8c62e,0x73900,0x1,0xedc76c],#[0x39c0,0x729c0,0x454544,0xedc76e,0x6dc76e,0xe8c62e,0xedc76e,0x68c208,0xe8c62e,0xf8c63e,0xedc76e,0x1000000,0x3980,0xe8c62e,0xe8c62e,0xe8c200,0x13900,0xb8823a,0x33800,0x100010,0xe8c62e,0xe8c62e,0x73800,0x1,0xedc76c],#[0x19c0,0x729c0,0x454544,0xedc76e,0x6dc76e,0xe8c62e,0xedc76e,0x68c208,0xe8c62e,0xf8c63e,0xedc76e,0x1000000,0x3980,0xe8c62e,0xe8c62e,0xe8c200,0x13900,0xb8823a,0x33800,0x100010,0xe8c62e,0xe8c62e,0x73000,0x1,0xedc76c],#[0x19c0,0x729c0,0x454544,0x21876e,0x6dc76e,0xe8c62e,0x454544,0x68c208,0xe8c62e,0x308218,0xedc76e,0x1000000,0x3980,0xe8c62e,0xe8c62e,0xe8c200,0x13900,0xb8823a,0x33800,0x100010,0xe8c62e,0xe8c62e,0x73000,0x1,0xedc76c],#[0x19c0,0x729c0,0x454544,0x21876e,0x6dc76e,0xe8c62e,0x454544,0x68c208,0xe8c62e,0x308208,0xedc76e,0x1000000,0x3980,0xe8c62e,0xe8c62e,0xe8c200,0x13900,0xb8822a,0x33800,0x10,0xe8c62e,0xe8c62e,0x73000,0x1,0xedc76c],#[0x19c0,0x729c0,0x454544,0x218462,0x6dc76e,0xe8c62e,0x454544,0x68c200,0xe8c62e,0x308000,0xedc76e,0x1000000,0x3980,0xe8c62e,0xe8c62e,0x68c200,0x13900,0xb8822a,0x33800,0x10,0xe8c62e,0xe8c62e,0x73000,0x1,0xedc76c],#[0x19c0,0x729c0,0x454544,0x218462,0x6dc76e,0xe8c62e,0x454544,0x28c200,0xe8c62e,0x308000,0xedc76e,0x1000000,0x3980,0xe8c62e,0xe8c62e,0x68c000,0x13900,0xb8822a,0x33800,0x10,0xe8c62e,0xe8c62e,0x73000,0x1,0xedc76c],#[0x19c0,0x729c0,0x454544,0x210462,0x6d476e,0xe8462e,0x454544,0x284200,0xe8462e,0x8000,0xed476e,0x1000000,0x3980,0xe8462e,0xe8462e,0x684000,0x13900,0xb8022a,0x33800,0x10,0xe8462e,0xe8462e,0x73000,0x1,0xed476c]] : Array (Array ℕ))[k]?).getD miss
  | 1 => ((#[#[0x19c0,0x729c0,0x454544,0x210462,0x6d476e,0xe8462e,0x454544,0x284200,0xe8462e,0x8000,0xed476e,0x1000000,0x3980,0xe8462e,0xe8462e,0x684000,0x13900,0x100000,0x33800,0x10,0xe8462e,0xe8462e,0x73000,0x1,0xed476c],#[0x19c0,0x729c0,0x454544,0x210462,0x6d476e,0x420c,0x454544,0x284200,0x208,0x8000,0xed456e,0x1000000,0x3980,0xe8462e,0xe8462e,0x684000,0x13900,0x100000,0x33800,0x10,0xe8462e,0xe8462e,0x73000,0x1,0xed476c],#[0x19c0,0x729c0,0x454544,0x210462,0x6d476e,0x420c,0x454544,0x284200,0x208,0x8000,0xed456e,0x1000000,0x3980,0xe8462e,0xe8462e,0x684000,0x13900,0x100000,0x33800,0x10,0xa8022a,0xe8462e,0x73000,0x1,0xed476c],#[0x19c0,0x729c0,0x454544,0x210462,0x6d476e,0x208,0x454544,0x284200,0x208,0x8000,0xed456e,0x1000000,0x3980,0xe8462e,0xe8462e,0x684000,0x13900,0x100000,0x33800,0x10,0xa8022a,0xe8462e,0x73000,0x1,0xed476c],#[0x19c0,0x729c0,0x454544,0x210462,0x6d4766,0x8,0x454544,0x284200,0x200,0x8000,0xed4566,0x1000000,0x3980,0xe84626,0xe84626,0x684000,0x13900,0x100000,0x33800,0x10,0xa80222,0xe84626,0x73000,0x1,0xed4764],#[0x19c0,0x729c0,0x454544,0x210462,0x6d4566,0x8,0x454544,0x284000,0x200,0x8000,0xed4566,0x1000000,0x3980,0xe84426,0xe84426,0x684000,0x13900,0x100000,0x33800,0x10,0xa80022,0xe84426,0x73000,0x1,0xed4564],#[0x19c0,0x729c0,0x454544,0x210462,0x6d4566,0x8,0x454544,0x284000,0x200,0x8000,0xed4566,0x1000000,0x3980,0xe84426,0xe84426,0x680000,0x13900,0x100000,0x33800,0x10,0xa80022,0xe84426,0x73000,0x1,0xed4564],#[0x19c0,0x729c0,0x454544,0x462,0x6d4566,0x8,0x454544,0x284000,0x200,0x8000,0xcc4566,0x1000000,0x3980,0xe84426,0xe84426,0x680000,0x13900,0x100000,0x33800,0x10,0xa80022,0xe84426,0x73000,0x1,0xed4564],#[0x19c0,0x729c0,0x450544,0x462,0x6d0566,0x8,0x450544,0x4000,0x200,0x8000,0xcc0566,0x1000000,0x3980,0xe80426,0xe80426,0x680000,0x13900,0x100000,0x33800,0x10,0xa80022,0xe80426,0x73000,0x1,0xed0564],#[0x19c0,0x50140,0x450544,0x420,0x6d0566,0x8,0x50544,0x4000,0x200,0x8000,0xcc0566,0x1000000,0x3980,0xc80426,0xa80426,0x600000,0x13900,0x100000,0x33800,0x10,0xa80022,0xe80026,0x73000,0x1,0xed0564],#[0x19c0,0x50140,0x450544,0x420,0x4d0566,0x8,0x50544,0x4000,0x200,0x8000,0xcc0566,0x1000000,0x3980,0xc80426,0x880426,0x200000,0x13900,0x100000,0x33800,0x10,0x880022,0xc80026,0x73000,0x1,0xcd0564],#[0x19c0,0x50140,0x450540,0x420,0x4d0566,0x8,0x50544,0x4000,0x200,0x8000,0xcc0466,0x1000000,0x3980,0xc80426,0x880426,0x200000,0x13900,0x100000,0x33800,0x10,0x880022,0xc80026,0x73000,0x1,0xcd0564],#[0x19c0,0x50140,0x450540,0x420,0x4d0564,0x8,0x50544,0x4000,0x200,0x8000,0xcc0464,0x1000000,0x3980,0xc80424,0x880424,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0xc80024,0x73000,0x1,0xcd0564],#[0x19c0,0x50140,0x450540,0x420,0x4d0564,0x8,0x50544,0x4000,0x200,0x8000,0xcc0464,0x1000000,0x3980,0xc80424,0x880424,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0xc80024,0x73000,0x1,0xcd0560],#[0x19c0,0x50140,0x450440,0x420,0x4d0564,0x8,0x50140,0x4000,0x200,0x8000,0x4c0464,0x1000000,0x3980,0xc80000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0xc80024,0x73000,0x1,0xcd0560],#[0x19c0,0x50140,0x450440,0x420,0x450564,0x8,0x50140,0x4000,0x200,0x8000,0x4c0464,0x1000000,0x3980,0xc80000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x480024,0x73000,0x1,0x450560]] : Array (Array ℕ))[k]?).getD miss
  | 2 => ((#[#[0x19c0,0x50140,0x450440,0x420,0x50564,0x8,0x50140,0x4000,0x200,0x8000,0x4c0464,0x1000000,0x3980,0xc80000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x480024,0x73000,0x1,0x450560],#[0x19c0,0x50140,0x450440,0x420,0x50564,0x8,0x50140,0x4000,0x200,0x8000,0x440464,0x1000000,0x3980,0xc00000,0x80000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x400024,0x73000,0x1,0x450560],#[0x19c0,0x50140,0x450440,0x420,0x50564,0x8,0x50140,0x4000,0x200,0x8000,0x440464,0x1000000,0x3980,0x800000,0x80000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x400024,0x73000,0x1,0x450560],#[0x19c0,0x50140,0x450440,0x420,0x50564,0x8,0x50140,0x4000,0x200,0x8000,0x4c0464,0x1000000,0x3980,0x480000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x480024,0x73000,0x1,0x450560],#[0x19c0,0x50140,0x50040,0x420,0x50544,0x8,0x50100,0x4000,0x200,0x8000,0x4c0464,0x1000000,0x3980,0x480000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x480024,0x73000,0x1,0x450540],#[0x19c0,0x50140,0x50040,0x420,0x50544,0x8,0x50100,0x4000,0x200,0x8000,0x440464,0x1000000,0x3980,0x80000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x400024,0x73000,0x1,0x450540],#[0x19c0,0x50140,0x50040,0x420,0x50544,0x8,0x10000,0x4000,0x200,0x8000,0x440004,0x1000000,0x3980,0x80000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x400024,0x73000,0x1,0x450540],#[0x19c0,0x40140,0x40040,0x420,0x40544,0x8,0x10000,0x4000,0x200,0x8000,0x440004,0x1000000,0x3980,0x80000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x400024,0x63000,0x1,0x440540],#[0x19c0,0x40140,0x40040,0x420,0x40544,0x8,0x10000,0x4000,0x200,0x8000,0x440004,0x1000000,0x1980,0x80000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x400024,0x63000,0x1,0x440540],#[0x9c0,0x40140,0x40040,0x420,0x40544,0x8,0x10000,0x4000,0x200,0x8000,0x440004,0x1000000,0x1980,0x80000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x400024,0x63000,0x1,0x440540],#[0x9c0,0x40140,0x40040,0x400,0x500,0x8,0x10000,0x4000,0x200,0x8000,0x400004,0x1000000,0x1980,0x80000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x4,0x63000,0x1,0x500],#[0x19c0,0x50140,0x50040,0x420,0x50544,0x8,0x50100,0x4000,0x200,0x8000,0xc0464,0x1000000,0x3980,0x400000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x80024,0x73000,0x1,0x50540],#[0x19c0,0x50140,0x50040,0x420,0x10544,0x8,0x50100,0x4000,0x200,0x8000,0xc0464,0x1000000,0x3980,0x400000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x80024,0x73000,0x1,0x50540],#[0x19c0,0x100,0x10000,0x400,0x504,0x8,0x40100,0x4000,0x200,0x8000,0x80020,0x1000000,0x3980,0x400000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x0,0x73000,0x1,0x10500],#[0x19c0,0x50140,0x450540,0x400,0x4d0546,0x8,0x50544,0x4000,0x200,0x8000,0xcc0446,0x1000000,0x3980,0xc80406,0x880406,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0xc80006,0x73000,0x1,0xcd0544],#[0x19c0,0x50140,0x450140,0x400,0x4d0146,0x8,0x50144,0x4000,0x200,0x8000,0xcc0046,0x1000000,0x3980,0xc80006,0x880006,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0xc80006,0x73000,0x1,0xcd0144]] : Array (Array ℕ))[k]?).getD miss
  | 3 => ((#[#[0x19c0,0x50140,0x450140,0x400,0x4d0146,0x8,0x50140,0x4000,0x200,0x8000,0xc40046,0x1000000,0x3980,0xc00000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0xc80006,0x73000,0x1,0xcd0144],#[0x19c0,0x50140,0x450140,0x400,0x450146,0x8,0x100,0x4000,0x200,0x8000,0xc40046,0x1000000,0x3980,0xc00000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x6,0x73000,0x1,0x450144],#[0x18c0,0x50040,0x450040,0x400,0x50046,0x8,0x100,0x4000,0x200,0x8000,0xc40046,0x1000000,0x3880,0xc00000,0x80000,0x200000,0x13800,0x100000,0x33800,0x10,0x20,0x6,0x73000,0x1,0x450044],#[0x18c0,0x50040,0x450040,0x400,0x50046,0x8,0x100,0x4000,0x200,0x8000,0xc40046,0x1000000,0x3880,0xc00000,0x80000,0x200000,0x13800,0x100000,0x33000,0x10,0x20,0x6,0x73000,0x1,0x450044],#[0x18c0,0x50040,0x450040,0x400,0x50046,0x8,0x100,0x4000,0x200,0x8000,0xc40046,0x1000000,0x3880,0xc00000,0x80000,0x200000,0x13800,0x100000,0x33000,0x10,0x20,0x6,0x72000,0x1,0x450044],#[0x18c0,0x50040,0x50040,0x400,0x10044,0x8,0x100,0x4000,0x200,0x8000,0xc40000,0x1000000,0x3880,0x800000,0x80000,0x200000,0x13800,0x100000,0x33000,0x10,0x20,0x6,0x72000,0x1,0x410044],#[0x18c0,0x50040,0x50040,0x400,0x10044,0x8,0x100,0x4000,0x200,0x8000,0x440000,0x1000000,0x3880,0x800000,0x80000,0x200000,0x13800,0x100000,0x33000,0x10,0x20,0x2,0x72000,0x1,0x410040],#[0x18c0,0x50040,0x50040,0x400,0x4,0x8,0x100,0x4000,0x200,0x8000,0x440000,0x1000000,0x3880,0x800000,0x80000,0x200000,0x13800,0x100000,0x33000,0x10,0x20,0x2,0x72000,0x1,0x410040],#[0x19c0,0x50140,0x450540,0x420,0x450566,0x8,0x50544,0x4000,0x200,0x8000,0xc40466,0x1000000,0x3980,0xc00426,0x800426,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00026,0x73000,0x1,0xc50564],#[0x19c0,0x50140,0x450440,0x420,0x450566,0x8,0x50544,0x4000,0x200,0x8000,0xc40046,0x1000000,0x3980,0x6,0x422,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00026,0x73000,0x1,0xc50564],#[0x19c0,0x50140,0x50040,0x420,0x450100,0x8,0x10400,0x4000,0x200,0x8000,0xc40046,0x1000000,0x3980,0x6,0x422,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00004,0x73000,0x1,0xc50100],#[0x19c0,0x50140,0x50040,0x420,0x450100,0x8,0x10400,0x4000,0x200,0x8000,0xc40046,0x1000000,0x3980,0x6,0x422,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00004,0x73000,0x1,0xc50000],#[0x19c0,0x50140,0x50040,0x420,0x450100,0x8,0x10400,0x4000,0x200,0x8000,0x400046,0x1000000,0x3980,0x6,0x422,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00004,0x73000,0x1,0xc50000],#[0x19c0,0x50140,0x50040,0x420,0x450100,0x8,0x10400,0x4000,0x200,0x8000,0x400044,0x1000000,0x3980,0x2,0x420,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00004,0x73000,0x1,0xc50000],#[0x19c0,0x40140,0x50040,0x420,0x440100,0x8,0x10000,0x4000,0x200,0x8000,0x400004,0x1000000,0x3980,0x2,0x420,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00004,0x73000,0x1,0xc40000],#[0x19c0,0x40140,0x40040,0x420,0x440100,0x8,0x10000,0x4000,0x200,0x8000,0x400004,0x1000000,0x3980,0x2,0x420,0x200000,0x3900,0x100000,0x23800,0x10,0x80000,0xc00004,0x63000,0x1,0xc40000]] : Array (Array ℕ))[k]?).getD miss
  | 4 => ((#[#[0x19c0,0x40140,0x40040,0x420,0x440100,0x8,0x10000,0x4000,0x200,0x8000,0x400004,0x1000000,0x1980,0x2,0x420,0x200000,0x3900,0x100000,0x23800,0x10,0x80000,0xc00004,0x63000,0x1,0xc40000],#[0x9c0,0x40140,0x40040,0x420,0x440100,0x8,0x10000,0x4000,0x200,0x8000,0x400004,0x1000000,0x1980,0x2,0x420,0x200000,0x3900,0x100000,0x23800,0x10,0x80000,0xc00004,0x63000,0x1,0xc40000],#[0x9c0,0x40100,0x40040,0x400,0x40100,0x8,0x10000,0x4000,0x200,0x8000,0x4,0x1000000,0x1980,0x2,0x420,0x200000,0x3900,0x100000,0x23800,0x10,0x80000,0x800000,0x63000,0x1,0x840000],#[0x19c0,0x50140,0x50040,0x420,0x450100,0x8,0x10400,0x4000,0x200,0x8000,0x400042,0x1000000,0x3980,0x4,0x422,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00000,0x73000,0x1,0xc50000],#[0x19c0,0x100,0x10000,0x400,0x440000,0x8,0x10400,0x4000,0x200,0x8000,0x2,0x1000000,0x3980,0x4,0x20,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0x800000,0x73000,0x1,0x440000],#[0x40,0x100,0x10000,0x400,0x40000,0x8,0x0,0x4000,0x200,0x8000,0x2,0x1000000,0x3880,0x4,0x20,0x200000,0x3800,0x100000,0x23800,0x10,0x80000,0x800000,0x63000,0x1,0x400000],#[0x19c0,0x50140,0x450540,0x420,0x4d0566,0x8,0x50544,0x4000,0x200,0x8000,0x4c0466,0x1000000,0x3980,0x480426,0x80426,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x480026,0x73000,0x1,0x4d0564],#[0x19c0,0x50140,0x450540,0x420,0xd0566,0x8,0x50544,0x4000,0x200,0x8000,0x4c0466,0x1000000,0x3980,0x480426,0x80426,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x480026,0x73000,0x1,0x4d0564],#[0x19c0,0x50140,0x50140,0x420,0x50544,0x8,0x10544,0x4000,0x200,0x8000,0x4c0464,0x1000000,0x3980,0x424,0x22,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x480026,0x73000,0x1,0x450544],#[0x19c0,0x50140,0x50140,0x420,0x50544,0x8,0x10544,0x4000,0x200,0x8000,0x4c0464,0x1000000,0x3980,0x424,0x22,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x480026,0x73000,0x1,0x450540],#[0x19c0,0x50140,0x50140,0x420,0x50100,0x8,0x10544,0x4000,0x200,0x8000,0x4c0464,0x1000000,0x3980,0x424,0x22,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x480004,0x73000,0x1,0x450000],#[0x19c0,0x50140,0x50140,0x420,0x50100,0x8,0x10544,0x4000,0x200,0x8000,0x4c0464,0x1000000,0x3980,0x424,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x480004,0x73000,0x1,0x450000],#[0x19c0,0x50140,0x50040,0x420,0x50000,0x8,0x10544,0x4000,0x200,0x8000,0x400464,0x1000000,0x3980,0x424,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x480004,0x73000,0x1,0x400000],#[0x19c0,0x50140,0x50040,0x420,0x50000,0x8,0x10544,0x4000,0x200,0x8000,0x464,0x1000000,0x3980,0x424,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x80000,0x73000,0x1,0x400000],#[0x19c0,0x50140,0x50040,0x420,0x40000,0x8,0x10544,0x4000,0x200,0x8000,0x460,0x1000000,0x3980,0x424,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x80000,0x73000,0x1,0x400000],#[0x19c0,0x10140,0x10040,0x420,0x40000,0x8,0x10544,0x4000,0x200,0x8000,0x460,0x1000000,0x3980,0x424,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x80000,0x33000,0x1,0x400000]] : Array (Array ℕ))[k]?).getD miss
  | 5 => ((#[#[0x19c0,0x10140,0x10040,0x420,0x40000,0x8,0x10544,0x4000,0x200,0x8000,0x460,0x1000000,0x3980,0x424,0x2,0x200000,0x13900,0x100000,0x13800,0x10,0x800000,0x80000,0x33000,0x1,0x400000],#[0x19c0,0x10140,0x10040,0x420,0x40000,0x8,0x10544,0x4000,0x200,0x8000,0x460,0x1000000,0x3980,0x424,0x2,0x200000,0x3900,0x100000,0x13800,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x19c0,0x10140,0x10040,0x420,0x40000,0x8,0x10544,0x4000,0x200,0x8000,0x460,0x1000000,0x1980,0x424,0x2,0x200000,0x3900,0x100000,0x13800,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x9c0,0x10140,0x10040,0x420,0x40000,0x8,0x10544,0x4000,0x200,0x8000,0x460,0x1000000,0x1980,0x424,0x2,0x200000,0x3900,0x100000,0x13800,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x9c0,0x10140,0x10040,0x420,0x40000,0x8,0x10540,0x4000,0x200,0x8000,0x460,0x1000000,0x1980,0x4,0x2,0x200000,0x3900,0x100000,0x13800,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x9c0,0x10140,0x10000,0x0,0x40000,0x8,0x10440,0x4000,0x200,0x8000,0x20,0x1000000,0x1980,0x4,0x2,0x200000,0x3900,0x100000,0x13800,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x9c0,0x10140,0x10040,0x400,0x40000,0x8,0x10544,0x4000,0x200,0x8000,0x440,0x1000000,0x1980,0x20,0x2,0x200000,0x3900,0x100000,0x13800,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x9c0,0x10140,0x10040,0x400,0x40000,0x8,0x4,0x4000,0x200,0x8000,0x40,0x1000000,0x1980,0x20,0x2,0x200000,0x3900,0x100000,0x13800,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x980,0x10100,0x10000,0x400,0x40000,0x8,0x4,0x4000,0x200,0x8000,0x40,0x1000000,0x1980,0x20,0x2,0x200000,0x3900,0x100000,0x13800,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x980,0x100,0x10000,0x400,0x40000,0x8,0x4,0x4000,0x200,0x8000,0x40,0x1000000,0x1900,0x20,0x2,0x200000,0x3900,0x100000,0x3800,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x80,0x100,0x10000,0x400,0x40000,0x8,0x4,0x4000,0x200,0x8000,0x40,0x1000000,0x1800,0x20,0x2,0x200000,0x1800,0x100000,0x3800,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x80,0x100,0x10000,0x400,0x40000,0x8,0x4,0x4000,0x200,0x8000,0x40,0x1000000,0x800,0x20,0x2,0x200000,0x1000,0x100000,0x2000,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x9c0,0x10140,0x10040,0x20,0x40000,0x8,0x10144,0x4000,0x200,0x8000,0x60,0x1000000,0x1980,0x400,0x2,0x200000,0x3900,0x100000,0x13800,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x9c0,0x10140,0x10040,0x20,0x40000,0x8,0x4,0x4000,0x200,0x8000,0x40,0x1000000,0x1980,0x400,0x2,0x200000,0x3900,0x100000,0x13800,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x980,0x10100,0x10000,0x20,0x40000,0x8,0x4,0x4000,0x200,0x8000,0x40,0x1000000,0x1980,0x400,0x2,0x200000,0x3900,0x100000,0x13800,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x980,0x100,0x10000,0x20,0x40000,0x8,0x4,0x4000,0x200,0x8000,0x40,0x1000000,0x1900,0x400,0x2,0x200000,0x3900,0x100000,0x3800,0x10,0x800000,0x80000,0x20000,0x1,0x400000]] : Array (Array ℕ))[k]?).getD miss
  | 6 => ((#[#[0x80,0x100,0x10000,0x20,0x40000,0x8,0x4,0x4000,0x200,0x8000,0x40,0x1000000,0x1800,0x400,0x2,0x200000,0x1800,0x100000,0x3800,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x80,0x100,0x10000,0x20,0x40000,0x8,0x4,0x4000,0x200,0x8000,0x40,0x1000000,0x800,0x400,0x2,0x200000,0x1000,0x100000,0x2000,0x10,0x800000,0x80000,0x20000,0x1,0x400000],#[0x19c0,0x50140,0x50544,0x420,0x2d0566,0x8,0x50544,0x4000,0x200,0x8000,0x8c0566,0x1000000,0x3980,0x880426,0xa80426,0x400000,0x13900,0x100000,0x33800,0x10,0xa80022,0xa80026,0x73000,0x1,0xad0564],#[0x19c0,0x10140,0x50000,0x0,0x50544,0x8,0x10100,0x4000,0x200,0x8000,0x880022,0x1000000,0x3980,0x880022,0xa80020,0x400000,0x13900,0x100000,0x33800,0x10,0x880022,0x880022,0x73000,0x1,0x50544],#[0x19c0,0x729c0,0x454544,0x462,0x654566,0x8,0x454544,0x80000,0x200,0x8000,0xc44566,0x1000000,0x3980,0xe04426,0xe04426,0x600000,0x13900,0x100000,0x33800,0x10,0xa00022,0xe04426,0x73000,0x1,0xe54564],#[0x19c0,0x729c0,0x454544,0x462,0x654566,0x8,0x454544,0x80000,0x200,0x8000,0xc44546,0x1000000,0x3980,0xe04426,0xe04426,0x600000,0x13900,0x100000,0x33800,0x10,0xa00022,0xe04426,0x73000,0x1,0xe54564],#[0x19c0,0x729c0,0x454544,0x462,0x454566,0x8,0x454544,0x80000,0x200,0x8000,0xc44546,0x1000000,0x3980,0xc04426,0xc04426,0x200000,0x13900,0x100000,0x33800,0x10,0x800022,0xc04426,0x73000,0x1,0xc54564],#[0x19c0,0x729c0,0x454544,0x462,0x454566,0x8,0x454544,0x80000,0x200,0x8000,0xc44446,0x1000000,0x3980,0xc04426,0xc04426,0x200000,0x13900,0x100000,0x33800,0x10,0x800022,0xc04426,0x73000,0x1,0xc54564],#[0x19c0,0x729c0,0x454544,0x460,0x454564,0x8,0x454544,0x80000,0x200,0x8000,0xc44444,0x1000000,0x3980,0xc04424,0xc04424,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0xc04424,0x73000,0x1,0xc54564],#[0x19c0,0x729c0,0x454544,0x460,0x454564,0x8,0x454544,0x80000,0x200,0x8000,0xc44444,0x1000000,0x3980,0xc04424,0xc04424,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0xc04424,0x73000,0x1,0xc54560],#[0x19c0,0x50140,0x50000,0x420,0x454544,0x8,0x454140,0x80000,0x200,0x8000,0x444444,0x1000000,0x3980,0xc04000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0xc04424,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50000,0x420,0x54544,0x8,0x454140,0x80000,0x200,0x8000,0x444444,0x1000000,0x3980,0x404000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x404424,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x10000,0x420,0x504,0x8,0x454100,0x80000,0x200,0x8000,0x404404,0x1000000,0x3980,0x404000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x4404,0x73000,0x1,0x10500],#[0x19c0,0x40140,0x10000,0x20,0x504,0x8,0x444100,0x80000,0x200,0x8000,0x404404,0x1000000,0x3980,0x404000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x4404,0x63000,0x1,0x500],#[0x19c0,0x40140,0x10000,0x20,0x104,0x8,0x444100,0x80000,0x200,0x8000,0x404404,0x1000000,0x1980,0x404000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x4404,0x63000,0x1,0x500],#[0x9c0,0x40140,0x10000,0x20,0x104,0x8,0x444100,0x80000,0x200,0x8000,0x404404,0x1000000,0x1980,0x404000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x4404,0x63000,0x1,0x500]] : Array (Array ℕ))[k]?).getD miss
  | 7 => ((#[#[0x9c0,0x40140,0x10000,0x20,0x100,0x8,0x40100,0x80000,0x200,0x8000,0x404400,0x1000000,0x1980,0x404000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x4404,0x63000,0x1,0x400],#[0x8c0,0x40040,0x10000,0x20,0x100,0x8,0x40000,0x80000,0x200,0x8000,0x404000,0x1000000,0x1880,0x404000,0x800000,0x200000,0x3800,0x100000,0x23800,0x10,0x2,0x4,0x63000,0x1,0x400],#[0x8c0,0x40,0x10000,0x20,0x100,0x8,0x40000,0x80000,0x200,0x8000,0x404000,0x1000000,0x1880,0x404000,0x800000,0x200000,0x3800,0x100000,0x23000,0x10,0x2,0x4,0x23000,0x1,0x400],#[0x880,0x40,0x10000,0x20,0x100,0x8,0x40000,0x80000,0x200,0x8000,0x404000,0x1000000,0x1880,0x404000,0x800000,0x200000,0x3800,0x100000,0x3000,0x10,0x2,0x4,0x22000,0x1,0x400],#[0x880,0x40,0x10000,0x20,0x100,0x8,0x40000,0x80000,0x200,0x8000,0x404000,0x1000000,0x1800,0x404000,0x800000,0x200000,0x1800,0x100000,0x3000,0x10,0x2,0x4,0x20000,0x1,0x400],#[0x80,0x40,0x10000,0x20,0x100,0x8,0x40000,0x80000,0x200,0x8000,0x404000,0x1000000,0x800,0x404000,0x800000,0x200000,0x1000,0x100000,0x2000,0x10,0x2,0x4,0x20000,0x1,0x400],#[0x19c0,0x729c0,0x454544,0x442,0x454546,0x8,0x454544,0x80000,0x200,0x8000,0xc44446,0x1000000,0x3980,0xc04406,0xc04406,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0xc04406,0x73000,0x1,0xc54544],#[0x19c0,0x50140,0x454140,0x400,0x454544,0x8,0x50100,0x80000,0x200,0x8000,0xc44446,0x1000000,0x3980,0xc04000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0xc04406,0x73000,0x1,0x454544],#[0x19c0,0x50140,0x454140,0x400,0x54144,0x8,0x50100,0x80000,0x200,0x8000,0x444046,0x1000000,0x3980,0x404000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x404006,0x73000,0x1,0x454140],#[0x19c0,0x50140,0x50140,0x400,0x4,0x8,0x50100,0x80000,0x200,0x8000,0x400004,0x1000000,0x3980,0x404000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x0,0x73000,0x1,0x10000],#[0x19c0,0x729c0,0x454544,0x462,0x454566,0x8,0x454544,0x80000,0x200,0x8000,0x444446,0x1000000,0x3980,0x404426,0x404426,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404426,0x73000,0x1,0x454564],#[0x19c0,0x729c0,0x454544,0x462,0x54566,0x8,0x454544,0x80000,0x200,0x8000,0x444446,0x1000000,0x3980,0x404426,0x404426,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404426,0x73000,0x1,0x454564],#[0x19c0,0x729c0,0x450544,0x462,0x54566,0x8,0x50544,0x80000,0x200,0x8000,0x444404,0x1000000,0x3980,0x426,0x22,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404426,0x73000,0x1,0x454564],#[0x19c0,0x729c0,0x450540,0x462,0x54100,0x8,0x50544,0x80000,0x200,0x8000,0x444404,0x1000000,0x3980,0x426,0x22,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404406,0x73000,0x1,0x454000],#[0x19c0,0x729c0,0x450540,0x460,0x54100,0x8,0x50544,0x80000,0x200,0x8000,0x444404,0x1000000,0x3980,0x424,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404404,0x73000,0x1,0x454000],#[0x19c0,0x729c0,0x450440,0x460,0x54000,0x8,0x10544,0x80000,0x200,0x8000,0x404404,0x1000000,0x3980,0x424,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404404,0x73000,0x1,0x450000]] : Array (Array ℕ))[k]?).getD miss
  | 8 => ((#[#[0x19c0,0x729c0,0x450440,0x460,0x54000,0x8,0x10540,0x80000,0x200,0x8000,0x404400,0x1000000,0x3980,0x4,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404400,0x73000,0x1,0x450000],#[0x19c0,0x729c0,0x450440,0x20,0x54000,0x8,0x10540,0x80000,0x200,0x8000,0x404400,0x1000000,0x3980,0x4,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404400,0x73000,0x1,0x450000],#[0x19c0,0x50100,0x10000,0x20,0x40000,0x8,0x10040,0x80000,0x200,0x8000,0x4400,0x1000000,0x3980,0x4,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x4000,0x73000,0x1,0x400000],#[0x19c0,0x100,0x10000,0x20,0x40000,0x8,0x40,0x80000,0x200,0x8000,0x400,0x1000000,0x3980,0x4,0x2,0x200000,0x3900,0x100000,0x23800,0x10,0x800000,0x4000,0x23000,0x1,0x400000],#[0x1880,0x100,0x10000,0x20,0x40000,0x8,0x40,0x80000,0x200,0x8000,0x400,0x1000000,0x1880,0x4,0x2,0x200000,0x3800,0x100000,0x3800,0x10,0x800000,0x4000,0x23000,0x1,0x400000],#[0x880,0x100,0x10000,0x20,0x40000,0x8,0x40,0x80000,0x200,0x8000,0x400,0x1000000,0x1800,0x4,0x2,0x200000,0x1800,0x100000,0x3000,0x10,0x800000,0x4000,0x20000,0x1,0x400000],#[0x80,0x100,0x10000,0x20,0x40000,0x8,0x40,0x80000,0x200,0x8000,0x400,0x1000000,0x800,0x4,0x2,0x200000,0x1000,0x100000,0x2000,0x10,0x800000,0x4000,0x20000,0x1,0x400000],#[0x19c0,0x729c0,0x450440,0x440,0x54000,0x8,0x10544,0x80000,0x200,0x8000,0x404404,0x1000000,0x3980,0x20,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404404,0x73000,0x1,0x450000],#[0x19c0,0x52140,0x450440,0x440,0x54000,0x8,0x100,0x80000,0x200,0x8000,0x404404,0x1000000,0x3980,0x20,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404004,0x73000,0x1,0x450000],#[0x18c0,0x52040,0x450440,0x440,0x54000,0x8,0x100,0x80000,0x200,0x8000,0x404404,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33800,0x10,0x800000,0x404004,0x73000,0x1,0x450000],#[0x18c0,0x52040,0x450440,0x440,0x54000,0x8,0x100,0x80000,0x200,0x8000,0x404404,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33000,0x10,0x800000,0x404004,0x73000,0x1,0x450000],#[0x18c0,0x52040,0x450440,0x440,0x54000,0x8,0x100,0x80000,0x200,0x8000,0x404404,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33000,0x10,0x800000,0x404004,0x72000,0x1,0x450000],#[0x18c0,0x52040,0x50040,0x440,0x54000,0x8,0x100,0x80000,0x200,0x8000,0x400404,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33000,0x10,0x800000,0x4004,0x72000,0x1,0x450000],#[0x18c0,0x52040,0x50040,0x440,0x54000,0x8,0x100,0x80000,0x200,0x8000,0x400400,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33000,0x10,0x800000,0x4004,0x72000,0x1,0x450000],#[0x18c0,0x52040,0x50040,0x440,0x54000,0x8,0x100,0x80000,0x200,0x8000,0x400400,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33000,0x10,0x800000,0x4,0x72000,0x1,0x450000],#[0x18c0,0x52040,0x50040,0x440,0x4000,0x8,0x100,0x80000,0x200,0x8000,0x400400,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33000,0x10,0x800000,0x4,0x72000,0x1,0x450000]] : Array (Array ℕ))[k]?).getD miss
  | 9 => ((#[#[0x19c0,0x729c0,0x450040,0x60,0x54000,0x8,0x10144,0x80000,0x200,0x8000,0x404004,0x1000000,0x3980,0x400,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404004,0x73000,0x1,0x450000],#[0x19c0,0x729c0,0x450040,0x20,0x54000,0x8,0x10144,0x80000,0x200,0x8000,0x404004,0x1000000,0x3980,0x400,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404004,0x73000,0x1,0x450000],#[0x19c0,0x100,0x10000,0x20,0x40000,0x8,0x100,0x80000,0x200,0x8000,0x400004,0x1000000,0x3980,0x400,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x0,0x73000,0x1,0x400000],#[0x19c0,0x729c0,0x450540,0x442,0x54100,0x8,0x50544,0x80000,0x200,0x8000,0x444404,0x1000000,0x3980,0x406,0x20,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404406,0x73000,0x1,0x454000],#[0x19c0,0x50140,0x50140,0x400,0x44000,0x8,0x10140,0x80000,0x200,0x8000,0x404404,0x1000000,0x3980,0x404,0x20,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404004,0x73000,0x1,0x440000],#[0x19c0,0x729c0,0x54544,0x462,0x254566,0x8,0x54544,0x80000,0x200,0x8000,0x844546,0x1000000,0x3980,0xa04426,0xa04426,0x400000,0x13900,0x100000,0x33800,0x10,0xa00022,0xa04426,0x73000,0x1,0xa54564],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x8,0x4100,0x80000,0x200,0x8000,0x804402,0x1000000,0x3980,0xa00022,0xa00022,0x400000,0x13900,0x100000,0x33800,0x10,0xa00022,0x804402,0x73000,0x1,0x54544],#[0x19c0,0x50140,0x50140,0x420,0x14544,0x8,0x4100,0x80000,0x200,0x8000,0x804402,0x1000000,0x3980,0xa00022,0xa00022,0x400000,0x13900,0x100000,0x33800,0x10,0xa00022,0x804402,0x73000,0x1,0x54540],#[0x19c0,0x50140,0x50140,0x420,0x4,0x8,0x4100,0x80000,0x200,0x8000,0x804402,0x1000000,0x3980,0xa00022,0xa00022,0x400000,0x13900,0x100000,0x33800,0x10,0xa00022,0x804402,0x73000,0x1,0x54540],#[0x19c0,0x50140,0x50140,0x420,0x4,0x8,0x4100,0x80000,0x200,0x8000,0x804402,0x1000000,0x3980,0x800022,0xa00000,0x400000,0x13900,0x100000,0x33800,0x10,0xa00022,0x804002,0x73000,0x1,0x50000],#[0x19c0,0x50140,0x50140,0x420,0x4,0x8,0x4100,0x80000,0x200,0x8000,0x800402,0x1000000,0x3980,0x800022,0xa00000,0x400000,0x13900,0x100000,0x33800,0x10,0x20,0x804002,0x73000,0x1,0x50000],#[0x19c0,0x50140,0x50140,0x400,0x4,0x8,0x4100,0x80000,0x200,0x8000,0x800402,0x1000000,0x3980,0x800002,0x200000,0x400000,0x13900,0x100000,0x33800,0x10,0x20,0x804002,0x73000,0x1,0x50000],#[0x19c0,0x50140,0x50140,0x400,0x4,0x8,0x4100,0x80000,0x200,0x8000,0x800002,0x1000000,0x3980,0x800002,0x200000,0x400000,0x13900,0x100000,0x33800,0x10,0x20,0x804002,0x73000,0x1,0x50000],#[0x19c0,0x729c0,0x454544,0x462,0x4d4566,0x8,0x454544,0x200000,0x200,0x8000,0xcc4566,0x1000000,0x3980,0xc84426,0xc84426,0x480000,0x13900,0x100000,0x33800,0x10,0x880022,0xc84426,0x73000,0x1,0xcd4564],#[0x19c0,0x729c0,0x454544,0x462,0x4d4566,0x8,0x454544,0x200000,0x200,0x8000,0xcc4566,0x1000000,0x3980,0xc84426,0xc84426,0x400000,0x13900,0x100000,0x33800,0x10,0x880022,0xc84426,0x73000,0x1,0xcd4564],#[0x19c0,0x729c0,0x54544,0x462,0xd4566,0x8,0x54544,0x200000,0x200,0x8000,0x8c4566,0x1000000,0x3980,0x884426,0x884426,0x400000,0x13900,0x100000,0x33800,0x10,0x880022,0x884426,0x73000,0x1,0x8d4564]] : Array (Array ℕ))[k]?).getD miss
  | 10 => ((#[#[0x19c0,0x729c0,0x454544,0x210462,0x6d456e,0x200,0x454544,0x284000,0x8,0x8000,0xed456e,0x1000000,0x3980,0xe8442e,0xe8442e,0x684000,0x13900,0x100000,0x33800,0x10,0xa8002a,0xe8442e,0x73000,0x1,0xed456c],#[0x19c0,0x729c0,0x454544,0x210462,0x6d4566,0x200,0x454544,0x284000,0x8,0x8000,0xed4566,0x1000000,0x3980,0xe84426,0xe84426,0x680000,0x13900,0x100000,0x33800,0x10,0xa80022,0xe84426,0x73000,0x1,0xed4564],#[0x19c0,0x729c0,0x454544,0x462,0x6d4566,0x200,0x454544,0x284000,0x8,0x8000,0xcc4566,0x1000000,0x3980,0xe84426,0xe84426,0x680000,0x13900,0x100000,0x33800,0x10,0xa80022,0xe84426,0x73000,0x1,0xed4564],#[0x19c0,0x729c0,0x450544,0x462,0x6d0566,0x200,0x450544,0x4000,0x8,0x8000,0xcc0566,0x1000000,0x3980,0xe80426,0xe80426,0x680000,0x13900,0x100000,0x33800,0x10,0xa80022,0xe80426,0x73000,0x1,0xed0564],#[0x19c0,0x50140,0x450544,0x420,0x6d0566,0x200,0x50544,0x4000,0x8,0x8000,0xcc0566,0x1000000,0x3980,0xc80026,0xa80426,0x600000,0x13900,0x100000,0x33800,0x10,0xa80022,0xe80026,0x73000,0x1,0xed0564],#[0x19c0,0x50140,0x450544,0x420,0x6d0566,0x200,0x50540,0x4000,0x8,0x8000,0xcc0566,0x1000000,0x3980,0xc80026,0xa80426,0x600000,0x13900,0x100000,0x33800,0x10,0xa80022,0xe80026,0x73000,0x1,0xed0564],#[0x19c0,0x50140,0x450544,0x420,0x4d0566,0x200,0x50540,0x4000,0x8,0x8000,0xcc0566,0x1000000,0x3980,0xc80026,0x880426,0x200000,0x13900,0x100000,0x33800,0x10,0x880022,0xc80026,0x73000,0x1,0xcd0564],#[0x19c0,0x50140,0x450540,0x420,0x4d0566,0x200,0x50540,0x4000,0x8,0x8000,0xcc0466,0x1000000,0x3980,0xc80026,0x880426,0x200000,0x13900,0x100000,0x33800,0x10,0x880022,0xc80026,0x73000,0x1,0xcd0564],#[0x19c0,0x50140,0x450540,0x420,0x4d0564,0x200,0x50540,0x4000,0x8,0x8000,0xcc0464,0x1000000,0x3980,0xc80024,0x880424,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0xc80024,0x73000,0x1,0xcd0564],#[0x19c0,0x50140,0x450540,0x420,0x4d0564,0x200,0x50540,0x4000,0x8,0x8000,0xcc0464,0x1000000,0x3980,0xc80024,0x880424,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0xc80024,0x73000,0x1,0xcd0560],#[0x19c0,0x50140,0x450440,0x420,0x4d0564,0x200,0x50140,0x4000,0x8,0x8000,0x4c0464,0x1000000,0x3980,0x480000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0xc80024,0x73000,0x1,0xcd0560],#[0x19c0,0x50140,0x450440,0x420,0x450564,0x200,0x50100,0x4000,0x8,0x8000,0x4c0464,0x1000000,0x3980,0x480000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x24,0x73000,0x1,0x450560],#[0x19c0,0x50140,0x450440,0x420,0x50564,0x200,0x50100,0x4000,0x8,0x8000,0x4c0464,0x1000000,0x3980,0x480000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x24,0x73000,0x1,0x450560],#[0x19c0,0x50140,0x450440,0x420,0x50564,0x200,0x50100,0x4000,0x8,0x8000,0x4c0000,0x1000000,0x3980,0x480000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x24,0x73000,0x1,0x450560],#[0x19c0,0x50140,0x450440,0x420,0x50560,0x200,0x50100,0x4000,0x8,0x8000,0x4c0000,0x1000000,0x3980,0x480000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x4,0x73000,0x1,0x450560],#[0x19c0,0x50140,0x450440,0x420,0x50560,0x200,0x50100,0x4000,0x8,0x8000,0x4c0000,0x1000000,0x3980,0x480000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x4,0x73000,0x1,0x450540]] : Array (Array ℕ))[k]?).getD miss
  | 11 => ((#[#[0x19c0,0x50140,0x450440,0x420,0x50560,0x200,0x50100,0x4000,0x8,0x8000,0x400000,0x1000000,0x3980,0x480000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x4,0x73000,0x1,0x50540],#[0x19c0,0x50140,0x50440,0x420,0x10560,0x200,0x50100,0x4000,0x8,0x8000,0x400000,0x1000000,0x3980,0x80000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x4,0x73000,0x1,0x50540],#[0x19c0,0x50140,0x50440,0x420,0x10560,0x200,0x10000,0x4000,0x8,0x8000,0x400000,0x1000000,0x3980,0x80000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x4,0x73000,0x1,0x50540],#[0x19c0,0x40140,0x40440,0x420,0x560,0x200,0x10000,0x4000,0x8,0x8000,0x400000,0x1000000,0x3980,0x80000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x4,0x63000,0x1,0x40540],#[0x19c0,0x40140,0x40440,0x420,0x560,0x200,0x10000,0x4000,0x8,0x8000,0x400000,0x1000000,0x1980,0x80000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x4,0x63000,0x1,0x40540],#[0x9c0,0x40140,0x40440,0x420,0x560,0x200,0x10000,0x4000,0x8,0x8000,0x400000,0x1000000,0x1980,0x80000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x4,0x63000,0x1,0x40540],#[0x9c0,0x40140,0x40440,0x420,0x540,0x200,0x10000,0x4000,0x8,0x8000,0x400000,0x1000000,0x1980,0x80000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x4,0x63000,0x1,0x40540],#[0x9c0,0x40140,0x40440,0x20,0x540,0x200,0x10000,0x4000,0x8,0x8000,0x400000,0x1000000,0x1980,0x80000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x4,0x63000,0x1,0x40500],#[0x9c0,0x40,0x0,0x20,0x500,0x200,0x10000,0x4000,0x8,0x8000,0x400000,0x1000000,0x1980,0x80000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x4,0x63000,0x1,0x500],#[0x19c0,0x50140,0x450440,0x400,0x50544,0x200,0x50100,0x4000,0x8,0x8000,0x4c0000,0x1000000,0x3980,0x480000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x20,0x73000,0x1,0x450540],#[0x19c0,0x50140,0x450040,0x400,0x4,0x200,0x50100,0x4000,0x8,0x8000,0x4c0000,0x1000000,0x3980,0x480000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x20,0x73000,0x1,0x450140],#[0x19c0,0x40140,0x50040,0x400,0x4,0x200,0x50100,0x4000,0x8,0x8000,0xc0000,0x1000000,0x3980,0x80000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x20,0x73000,0x1,0x410000],#[0x19c0,0x40140,0x50040,0x400,0x4,0x200,0x50100,0x4000,0x8,0x8000,0x40000,0x1000000,0x3980,0x80000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x20,0x73000,0x1,0x400000],#[0x19c0,0x140,0x10040,0x400,0x4,0x200,0x10100,0x4000,0x8,0x8000,0x40000,0x1000000,0x3980,0x80000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x20,0x33000,0x1,0x400000],#[0x19c0,0x140,0x10040,0x400,0x4,0x200,0x10100,0x4000,0x8,0x8000,0x40000,0x1000000,0x3980,0x80000,0x800000,0x200000,0x13900,0x100000,0x13800,0x10,0x2,0x20,0x33000,0x1,0x400000],#[0x19c0,0x140,0x10040,0x400,0x4,0x200,0x10100,0x4000,0x8,0x8000,0x40000,0x1000000,0x3980,0x80000,0x800000,0x200000,0x3900,0x100000,0x13800,0x10,0x2,0x20,0x20000,0x1,0x400000]] : Array (Array ℕ))[k]?).getD miss
  | 12 => ((#[#[0x19c0,0x140,0x10040,0x400,0x4,0x200,0x10100,0x4000,0x8,0x8000,0x40000,0x1000000,0x1980,0x80000,0x800000,0x200000,0x3900,0x100000,0x13800,0x10,0x2,0x20,0x20000,0x1,0x400000],#[0x9c0,0x140,0x10040,0x400,0x4,0x200,0x10100,0x4000,0x8,0x8000,0x40000,0x1000000,0x1980,0x80000,0x800000,0x200000,0x3900,0x100000,0x13800,0x10,0x2,0x20,0x20000,0x1,0x400000],#[0x19c0,0x50140,0x450540,0x400,0x4d0546,0x200,0x50540,0x4000,0x8,0x8000,0xcc0446,0x1000000,0x3980,0xc80006,0x880406,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0xc80006,0x73000,0x1,0xcd0544],#[0x19c0,0x50140,0x450140,0x400,0x4d0146,0x200,0x50140,0x4000,0x8,0x8000,0xcc0046,0x1000000,0x3980,0xc80006,0x880006,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0xc80006,0x73000,0x1,0xcd0144],#[0x19c0,0x50140,0x450140,0x400,0x4d0146,0x200,0x50140,0x4000,0x8,0x8000,0xc40046,0x1000000,0x3980,0xc80000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0xc80006,0x73000,0x1,0xcd0144],#[0x19c0,0x50140,0x450140,0x400,0x450146,0x200,0x50140,0x4000,0x8,0x8000,0xc40046,0x1000000,0x3980,0xc80000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x6,0x73000,0x1,0x450144],#[0x19c0,0x50140,0x450140,0x400,0x50146,0x200,0x50140,0x4000,0x8,0x8000,0xc40046,0x1000000,0x3980,0xc80000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x6,0x73000,0x1,0x450144],#[0x19c0,0x50140,0x450140,0x400,0x50146,0x200,0x50140,0x4000,0x8,0x8000,0xc40000,0x1000000,0x3980,0xc80000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x6,0x73000,0x1,0x450144],#[0x19c0,0x50140,0x450140,0x400,0x50144,0x200,0x50140,0x4000,0x8,0x8000,0xc40000,0x1000000,0x3980,0xc80000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x2,0x73000,0x1,0x450144],#[0x19c0,0x50140,0x450140,0x400,0x50144,0x200,0x50140,0x4000,0x8,0x8000,0xc40000,0x1000000,0x3980,0xc80000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x2,0x73000,0x1,0x450140],#[0x19c0,0x50140,0x450140,0x400,0x4,0x200,0x50140,0x4000,0x8,0x8000,0xc40000,0x1000000,0x3980,0xc80000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x2,0x73000,0x1,0x450140],#[0x19c0,0x50140,0x50140,0x400,0x4,0x200,0x100,0x4000,0x8,0x8000,0xc40000,0x1000000,0x3980,0x800000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x2,0x73000,0x1,0x410000],#[0x18c0,0x50040,0x50040,0x400,0x4,0x200,0x100,0x4000,0x8,0x8000,0x440000,0x1000000,0x3880,0x800000,0x80000,0x200000,0x13800,0x100000,0x33800,0x10,0x20,0x2,0x73000,0x1,0x410000],#[0x18c0,0x50040,0x50040,0x400,0x4,0x200,0x100,0x4000,0x8,0x8000,0x440000,0x1000000,0x3880,0x800000,0x80000,0x200000,0x13800,0x100000,0x33000,0x10,0x20,0x2,0x73000,0x1,0x410000],#[0x18c0,0x50040,0x50040,0x400,0x4,0x200,0x100,0x4000,0x8,0x8000,0x440000,0x1000000,0x3880,0x800000,0x80000,0x200000,0x13800,0x100000,0x33000,0x10,0x20,0x2,0x72000,0x1,0x410000],#[0x19c0,0x50140,0x450140,0x400,0x50142,0x200,0x50140,0x4000,0x8,0x8000,0xc40000,0x1000000,0x3980,0xc80000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x4,0x73000,0x1,0x450140]] : Array (Array ℕ))[k]?).getD miss
  | 13 => ((#[#[0x19c0,0x50140,0x450140,0x400,0x2,0x200,0x50140,0x4000,0x8,0x8000,0xc40000,0x1000000,0x3980,0xc80000,0x880000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x4,0x73000,0x1,0x450140],#[0x19c0,0x40,0x10000,0x400,0x2,0x200,0x100,0x4000,0x8,0x8000,0x400000,0x1000000,0x3980,0x0,0x80000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x4,0x73000,0x1,0x450000],#[0x19c0,0x50140,0x450540,0x420,0x450566,0x200,0x50540,0x4000,0x8,0x8000,0xc40466,0x1000000,0x3980,0xc00026,0x800426,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00026,0x73000,0x1,0xc50564],#[0x19c0,0x50140,0x50040,0x420,0x450544,0x200,0x10400,0x4000,0x8,0x8000,0xc40046,0x1000000,0x3980,0x6,0x422,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00026,0x73000,0x1,0x450544],#[0x19c0,0x50140,0x50040,0x420,0x50544,0x200,0x10400,0x4000,0x8,0x8000,0xc40046,0x1000000,0x3980,0x6,0x422,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00026,0x73000,0x1,0x450540],#[0x19c0,0x50140,0x50040,0x420,0x50100,0x200,0x10400,0x4000,0x8,0x8000,0xc40046,0x1000000,0x3980,0x6,0x22,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00006,0x73000,0x1,0x450100],#[0x19c0,0x50140,0x50040,0x420,0x50100,0x200,0x10400,0x4000,0x8,0x8000,0xc40046,0x1000000,0x3980,0x6,0x22,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00006,0x73000,0x1,0x450000],#[0x19c0,0x50140,0x50040,0x420,0x50100,0x200,0x10400,0x4000,0x8,0x8000,0xc40046,0x1000000,0x3980,0x6,0x22,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00006,0x73000,0x1,0x440000],#[0x19c0,0x50140,0x50040,0x420,0x50100,0x200,0x10400,0x4000,0x8,0x8000,0xc40044,0x1000000,0x3980,0x4,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00004,0x73000,0x1,0x440000],#[0x19c0,0x50140,0x50040,0x20,0x50100,0x200,0x10400,0x4000,0x8,0x8000,0xc40040,0x1000000,0x3980,0x4,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00000,0x73000,0x1,0x440000],#[0x19c0,0x50140,0x50040,0x20,0x50100,0x200,0x400,0x4000,0x8,0x8000,0xc40040,0x1000000,0x3980,0x4,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00000,0x73000,0x1,0x440000],#[0x19c0,0x50140,0x50040,0x400,0x50100,0x200,0x10400,0x4000,0x8,0x8000,0xc40046,0x1000000,0x3980,0x6,0x20,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00006,0x73000,0x1,0x440000],#[0x19c0,0x50140,0x50040,0x400,0x50100,0x200,0x10000,0x4000,0x8,0x8000,0xc40046,0x1000000,0x3980,0x6,0x20,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00006,0x73000,0x1,0x440000],#[0x19c0,0x40140,0x40040,0x400,0x40100,0x200,0x10000,0x4000,0x8,0x8000,0xc40046,0x1000000,0x3980,0x6,0x20,0x200000,0x3900,0x100000,0x23800,0x10,0x80000,0xc00006,0x63000,0x1,0x440000],#[0x19c0,0x40140,0x40040,0x400,0x40100,0x200,0x10000,0x4000,0x8,0x8000,0xc40046,0x1000000,0x1980,0x6,0x20,0x200000,0x3900,0x100000,0x23800,0x10,0x80000,0xc00006,0x63000,0x1,0x440000],#[0x9c0,0x40140,0x40040,0x400,0x40100,0x200,0x10000,0x4000,0x8,0x8000,0xc40046,0x1000000,0x1980,0x6,0x20,0x200000,0x3900,0x100000,0x23800,0x10,0x80000,0xc00006,0x63000,0x1,0x440000]] : Array (Array ℕ))[k]?).getD miss
  | 14 => ((#[#[0x9c0,0x40140,0x40040,0x400,0x40000,0x200,0x10000,0x4000,0x8,0x8000,0xc00006,0x1000000,0x1980,0x2,0x20,0x200000,0x3900,0x100000,0x23800,0x10,0x80000,0x800002,0x63000,0x1,0x0],#[0x19c0,0x50140,0x450540,0x420,0x4d0566,0x200,0x50540,0x4000,0x8,0x8000,0x4c0466,0x1000000,0x3980,0x480026,0x80426,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x480026,0x73000,0x1,0x4d0564],#[0x19c0,0x50140,0x450540,0x420,0xd0566,0x200,0x50540,0x4000,0x8,0x8000,0x4c0466,0x1000000,0x3980,0x480026,0x80426,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x480026,0x73000,0x1,0x4d0564],#[0x19c0,0x50140,0x450540,0x420,0xd0566,0x200,0x50540,0x4000,0x8,0x8000,0x4c0464,0x1000000,0x3980,0x24,0x22,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x480026,0x73000,0x1,0x4d0564],#[0x19c0,0x50140,0x50140,0x420,0xd0100,0x200,0x10540,0x4000,0x8,0x8000,0x4c0464,0x1000000,0x3980,0x24,0x22,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x480026,0x73000,0x1,0x4d0000],#[0x19c0,0x50140,0x50140,0x420,0xd0100,0x200,0x10540,0x4000,0x8,0x8000,0x4c0464,0x1000000,0x3980,0x24,0x22,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x480026,0x73000,0x1,0x440000],#[0x19c0,0x50140,0x50140,0x420,0xd0100,0x200,0x10540,0x4000,0x8,0x8000,0x4c0464,0x1000000,0x3980,0x24,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x480024,0x73000,0x1,0x440000],#[0x19c0,0x50140,0x50040,0x420,0xd0000,0x200,0x10540,0x4000,0x8,0x8000,0x4c0464,0x1000000,0x3980,0x24,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x480024,0x73000,0x1,0x400000],#[0x19c0,0x50140,0x50040,0x420,0xd0000,0x200,0x10540,0x4000,0x8,0x8000,0xc0464,0x1000000,0x3980,0x24,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x80024,0x73000,0x1,0x400000],#[0x19c0,0x50140,0x50040,0x420,0xc0000,0x200,0x10540,0x4000,0x8,0x8000,0xc0460,0x1000000,0x3980,0x24,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x80020,0x73000,0x1,0x400000],#[0x19c0,0x50140,0x50040,0x420,0xc0000,0x200,0x10540,0x4000,0x8,0x8000,0xc0460,0x1000000,0x3980,0x4,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x80020,0x73000,0x1,0x400000],#[0x19c0,0x40,0x10000,0x400,0x40000,0x200,0x10440,0x4000,0x8,0x8000,0x80020,0x1000000,0x3980,0x4,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x80000,0x73000,0x1,0x400000],#[0x1980,0x40,0x10000,0x400,0x40000,0x200,0x0,0x4000,0x8,0x8000,0x20,0x1000000,0x3980,0x4,0x2,0x200000,0x3900,0x100000,0x23800,0x10,0x800000,0x80000,0x23000,0x1,0x400000],#[0x19c0,0x50140,0x50140,0x400,0xd0100,0x200,0x10540,0x4000,0x8,0x8000,0x4c0444,0x1000000,0x3980,0x4,0x20,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x480006,0x73000,0x1,0x440000],#[0x19c0,0x50140,0x50140,0x400,0xd0100,0x200,0x10140,0x4000,0x8,0x8000,0x4c0040,0x1000000,0x3980,0x4,0x20,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x2,0x73000,0x1,0x440000],#[0x19c0,0x50140,0x50544,0x420,0x2d0566,0x200,0x50540,0x4000,0x8,0x8000,0x8c0566,0x1000000,0x3980,0x880026,0xa80426,0x400000,0x13900,0x100000,0x33800,0x10,0xa80022,0xa80026,0x73000,0x1,0xad0564]] : Array (Array ℕ))[k]?).getD miss
  | 15 => ((#[#[0x19c0,0x40040,0x50000,0x0,0x50544,0x200,0x10100,0x4000,0x8,0x8000,0x880022,0x1000000,0x3980,0x880022,0xa80020,0x400000,0x13900,0x100000,0x33800,0x10,0x880022,0x80002,0x73000,0x1,0x50544],#[0x19c0,0x729c0,0x454544,0x462,0x654566,0x200,0x454544,0x80000,0x8,0x8000,0xc44566,0x1000000,0x3980,0xe04426,0xe04426,0x600000,0x13900,0x100000,0x33800,0x10,0xa00022,0xe04426,0x73000,0x1,0xe54564],#[0x19c0,0x729c0,0x454544,0x462,0x654566,0x200,0x454544,0x80000,0x8,0x8000,0xc44546,0x1000000,0x3980,0xe04426,0xe04426,0x600000,0x13900,0x100000,0x33800,0x10,0xa00022,0xe04426,0x73000,0x1,0xe54564],#[0x19c0,0x729c0,0x454544,0x462,0x454566,0x200,0x454544,0x80000,0x8,0x8000,0xc44546,0x1000000,0x3980,0xc04426,0xc04426,0x200000,0x13900,0x100000,0x33800,0x10,0x800022,0xc04426,0x73000,0x1,0xc54564],#[0x19c0,0x729c0,0x454544,0x462,0x454566,0x200,0x454544,0x80000,0x8,0x8000,0xc44446,0x1000000,0x3980,0xc04426,0xc04426,0x200000,0x13900,0x100000,0x33800,0x10,0x800022,0xc04426,0x73000,0x1,0xc54564],#[0x19c0,0x729c0,0x454544,0x460,0x454564,0x200,0x454544,0x80000,0x8,0x8000,0xc44444,0x1000000,0x3980,0xc04424,0xc04424,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0xc04424,0x73000,0x1,0xc54564],#[0x19c0,0x729c0,0x454544,0x460,0x454564,0x200,0x454544,0x80000,0x8,0x8000,0xc44444,0x1000000,0x3980,0xc04424,0xc04424,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0xc04424,0x73000,0x1,0xc54560],#[0x19c0,0x50140,0x50000,0x420,0x454544,0x200,0x454140,0x80000,0x8,0x8000,0x444444,0x1000000,0x3980,0x404000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x404424,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50000,0x420,0x54544,0x200,0x454140,0x80000,0x8,0x8000,0x444444,0x1000000,0x3980,0x404000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x404424,0x73000,0x1,0x454540],#[0x19c0,0x10140,0x10000,0x420,0x504,0x200,0x454100,0x80000,0x8,0x8000,0x444404,0x1000000,0x3980,0x404000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x404,0x73000,0x1,0x10500],#[0x19c0,0x140,0x10000,0x20,0x504,0x200,0x444100,0x80000,0x8,0x8000,0x444404,0x1000000,0x3980,0x404000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x404,0x63000,0x1,0x500],#[0x19c0,0x140,0x10000,0x20,0x104,0x200,0x444100,0x80000,0x8,0x8000,0x444404,0x1000000,0x1980,0x404000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x404,0x63000,0x1,0x500],#[0x9c0,0x140,0x10000,0x20,0x104,0x200,0x444100,0x80000,0x8,0x8000,0x444404,0x1000000,0x1980,0x404000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x404,0x63000,0x1,0x500],#[0x9c0,0x140,0x10000,0x20,0x100,0x200,0x444100,0x80000,0x8,0x8000,0x404000,0x1000000,0x1980,0x404000,0x800000,0x200000,0x3900,0x100000,0x23800,0x10,0x2,0x404,0x63000,0x1,0x400],#[0x8c0,0x40,0x10000,0x20,0x100,0x200,0x444000,0x80000,0x8,0x8000,0x404000,0x1000000,0x1880,0x404000,0x800000,0x200000,0x3800,0x100000,0x23800,0x10,0x2,0x4,0x63000,0x1,0x400],#[0x880,0x40,0x10000,0x20,0x100,0x200,0x444000,0x80000,0x8,0x8000,0x404000,0x1000000,0x1880,0x404000,0x800000,0x200000,0x3800,0x100000,0x23000,0x10,0x2,0x4,0x63000,0x1,0x400]] : Array (Array ℕ))[k]?).getD miss
  | 16 => ((#[#[0x880,0x40,0x10000,0x20,0x100,0x200,0x444000,0x80000,0x8,0x8000,0x404000,0x1000000,0x1800,0x404000,0x800000,0x200000,0x3800,0x100000,0x23000,0x10,0x2,0x4,0x62000,0x1,0x400],#[0x80,0x40,0x10000,0x20,0x100,0x200,0x444000,0x80000,0x8,0x8000,0x404000,0x1000000,0x1800,0x404000,0x800000,0x200000,0x3000,0x100000,0x23000,0x10,0x2,0x4,0x62000,0x1,0x400],#[0x80,0x40,0x10000,0x20,0x100,0x200,0x444000,0x80000,0x8,0x8000,0x404000,0x1000000,0x800,0x404000,0x800000,0x200000,0x3000,0x100000,0x22000,0x10,0x2,0x4,0x62000,0x1,0x400],#[0x80,0x40,0x10000,0x20,0x100,0x200,0x444000,0x80000,0x8,0x8000,0x404000,0x1000000,0x800,0x404000,0x800000,0x200000,0x1000,0x100000,0x22000,0x10,0x2,0x4,0x60000,0x1,0x400],#[0x80,0x40,0x10000,0x20,0x100,0x200,0x444000,0x80000,0x8,0x8000,0x404000,0x1000000,0x800,0x404000,0x800000,0x200000,0x1000,0x100000,0x2000,0x10,0x2,0x4,0x60000,0x1,0x400],#[0x80,0x40,0x10000,0x20,0x100,0x200,0x444000,0x80000,0x8,0x8000,0x404000,0x1000000,0x800,0x404000,0x800000,0x200000,0x1000,0x100000,0x2000,0x10,0x2,0x4,0x20000,0x1,0x400],#[0x80,0x40,0x10000,0x20,0x100,0x200,0x40000,0x80000,0x8,0x8000,0x404000,0x1000000,0x800,0x404000,0x800000,0x200000,0x1000,0x100000,0x2000,0x10,0x2,0x4,0x20000,0x1,0x400],#[0x80,0x40,0x10000,0x20,0x100,0x200,0x40000,0x80000,0x8,0x8000,0x400000,0x1000000,0x800,0x0,0x800000,0x200000,0x1000,0x100000,0x2000,0x10,0x2,0x4,0x20000,0x1,0x400],#[0x19c0,0x729c0,0x454544,0x442,0x454546,0x200,0x454544,0x80000,0x8,0x8000,0xc44446,0x1000000,0x3980,0xc04406,0xc04406,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0xc04406,0x73000,0x1,0xc54544],#[0x19c0,0x50140,0x454140,0x402,0x454544,0x200,0x50100,0x80000,0x8,0x8000,0xc44446,0x1000000,0x3980,0x804000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0xc04406,0x73000,0x1,0x454544],#[0x19c0,0x50140,0x454140,0x402,0x54544,0x200,0x50100,0x80000,0x8,0x8000,0x444446,0x1000000,0x3980,0x4000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x404406,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x450140,0x402,0x50544,0x200,0x50100,0x80000,0x8,0x8000,0x440446,0x1000000,0x3980,0x4000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x400406,0x73000,0x1,0x450540],#[0x19c0,0x140,0x50140,0x400,0x504,0x200,0x50000,0x80000,0x8,0x8000,0x400004,0x1000000,0x3980,0x4000,0x800000,0x200000,0x13900,0x100000,0x33800,0x10,0x20,0x4,0x73000,0x1,0x10500],#[0x19c0,0x729c0,0x454544,0x462,0x454566,0x200,0x454544,0x80000,0x8,0x8000,0x444446,0x1000000,0x3980,0x404426,0x404426,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404426,0x73000,0x1,0x454564],#[0x19c0,0x729c0,0x454544,0x462,0x54566,0x200,0x454544,0x80000,0x8,0x8000,0x444446,0x1000000,0x3980,0x404426,0x404426,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404426,0x73000,0x1,0x454564],#[0x19c0,0x729c0,0x450544,0x462,0x54566,0x200,0x50544,0x80000,0x8,0x8000,0x444404,0x1000000,0x3980,0x426,0x22,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404426,0x73000,0x1,0x454564]] : Array (Array ℕ))[k]?).getD miss
  | 17 => ((#[#[0x19c0,0x729c0,0x450540,0x462,0x54100,0x200,0x50544,0x80000,0x8,0x8000,0x444404,0x1000000,0x3980,0x426,0x22,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404426,0x73000,0x1,0x454000],#[0x19c0,0x729c0,0x450540,0x460,0x54100,0x200,0x50544,0x80000,0x8,0x8000,0x444404,0x1000000,0x3980,0x424,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404424,0x73000,0x1,0x454000],#[0x19c0,0x729c0,0x450440,0x460,0x54000,0x200,0x10544,0x80000,0x8,0x8000,0x444404,0x1000000,0x3980,0x424,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404424,0x73000,0x1,0x450000],#[0x19c0,0x729c0,0x450440,0x460,0x54000,0x200,0x10540,0x80000,0x8,0x8000,0x444400,0x1000000,0x3980,0x4,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404420,0x73000,0x1,0x450000],#[0x19c0,0x50140,0x10000,0x420,0x40000,0x200,0x10440,0x80000,0x8,0x8000,0x44400,0x1000000,0x3980,0x4,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x4400,0x73000,0x1,0x400000],#[0x19c0,0x140,0x10000,0x20,0x40000,0x200,0x440,0x80000,0x8,0x8000,0x4400,0x1000000,0x3980,0x4,0x2,0x200000,0x3900,0x100000,0x23800,0x10,0x800000,0x4400,0x23000,0x1,0x400000],#[0x19c0,0x140,0x10000,0x20,0x40000,0x200,0x440,0x80000,0x8,0x8000,0x4400,0x1000000,0x1980,0x4,0x2,0x200000,0x3900,0x100000,0x3800,0x10,0x800000,0x4400,0x23000,0x1,0x400000],#[0x9c0,0x140,0x10000,0x20,0x40000,0x200,0x440,0x80000,0x8,0x8000,0x4400,0x1000000,0x1980,0x4,0x2,0x200000,0x1900,0x100000,0x3800,0x10,0x800000,0x4400,0x20000,0x1,0x400000],#[0x9c0,0x140,0x10000,0x20,0x40000,0x200,0x440,0x80000,0x8,0x8000,0x4400,0x1000000,0x980,0x4,0x2,0x200000,0x1900,0x100000,0x2000,0x10,0x800000,0x4400,0x20000,0x1,0x400000],#[0x1c0,0x140,0x10000,0x20,0x40000,0x200,0x440,0x80000,0x8,0x8000,0x4400,0x1000000,0x980,0x4,0x2,0x200000,0x1000,0x100000,0x2000,0x10,0x800000,0x4400,0x20000,0x1,0x400000],#[0x1c0,0x140,0x10000,0x20,0x40000,0x200,0x440,0x80000,0x8,0x8000,0x4400,0x1000000,0x800,0x4,0x2,0x200000,0x1000,0x100000,0x2000,0x10,0x800000,0x4400,0x20000,0x1,0x400000],#[0x80,0x140,0x10000,0x20,0x40000,0x200,0x440,0x80000,0x8,0x8000,0x4400,0x1000000,0x800,0x4,0x2,0x200000,0x1000,0x100000,0x2000,0x10,0x800000,0x4400,0x20000,0x1,0x400000],#[0x80,0x100,0x10000,0x20,0x40000,0x200,0x440,0x80000,0x8,0x8000,0x4400,0x1000000,0x800,0x4,0x2,0x200000,0x1000,0x100000,0x2000,0x10,0x800000,0x4400,0x20000,0x1,0x400000],#[0x80,0x100,0x10000,0x20,0x40000,0x200,0x40,0x80000,0x8,0x8000,0x4400,0x1000000,0x800,0x4,0x2,0x200000,0x1000,0x100000,0x2000,0x10,0x800000,0x4400,0x20000,0x1,0x400000],#[0x19c0,0x729c0,0x450440,0x440,0x54000,0x200,0x10544,0x80000,0x8,0x8000,0x444404,0x1000000,0x3980,0x20,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404404,0x73000,0x1,0x450000],#[0x19c0,0x501c0,0x450440,0x440,0x54000,0x200,0x100,0x80000,0x8,0x8000,0x404404,0x1000000,0x3980,0x20,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404004,0x73000,0x1,0x450000]] : Array (Array ℕ))[k]?).getD miss
  | 18 => ((#[#[0x18c0,0x500c0,0x450440,0x440,0x54000,0x200,0x100,0x80000,0x8,0x8000,0x404404,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33800,0x10,0x800000,0x404004,0x73000,0x1,0x450000],#[0x18c0,0x500c0,0x450440,0x440,0x54000,0x200,0x100,0x80000,0x8,0x8000,0x404404,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33000,0x10,0x800000,0x404004,0x73000,0x1,0x450000],#[0x18c0,0x500c0,0x450440,0x440,0x54000,0x200,0x100,0x80000,0x8,0x8000,0x404404,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33000,0x10,0x800000,0x404004,0x72000,0x1,0x450000],#[0x18c0,0x500c0,0x50040,0x440,0x54000,0x200,0x100,0x80000,0x8,0x8000,0x400404,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33000,0x10,0x800000,0x4004,0x72000,0x1,0x450000],#[0x18c0,0x500c0,0x50040,0x440,0x54000,0x200,0x100,0x80000,0x8,0x8000,0x400400,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33000,0x10,0x800000,0x4004,0x72000,0x1,0x450000],#[0x18c0,0x500c0,0x50040,0x440,0x54000,0x200,0x100,0x80000,0x8,0x8000,0x400400,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33000,0x10,0x800000,0x4,0x72000,0x1,0x450000],#[0x18c0,0x500c0,0x50040,0x440,0x4000,0x200,0x100,0x80000,0x8,0x8000,0x400400,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33000,0x10,0x800000,0x4,0x72000,0x1,0x450000],#[0x18c0,0x40000,0x10000,0x400,0x4000,0x200,0x100,0x80000,0x8,0x8000,0x400000,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33000,0x10,0x800000,0x4,0x72000,0x1,0x400000],#[0x40,0x40000,0x10000,0x400,0x4000,0x200,0x100,0x80000,0x8,0x8000,0x0,0x1000000,0x3880,0x20,0x2,0x200000,0x3800,0x100000,0x23000,0x10,0x800000,0x4,0x22000,0x1,0x0],#[0x19c0,0x729c0,0x450040,0x60,0x54000,0x200,0x10144,0x80000,0x8,0x8000,0x444004,0x1000000,0x3980,0x400,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404024,0x73000,0x1,0x450000],#[0x19c0,0x100,0x10000,0x20,0x40000,0x200,0x100,0x80000,0x8,0x8000,0x400004,0x1000000,0x3980,0x400,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x0,0x73000,0x1,0x400000],#[0x19c0,0x729c0,0x450540,0x442,0x54100,0x200,0x50544,0x80000,0x8,0x8000,0x444404,0x1000000,0x3980,0x406,0x20,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x404406,0x73000,0x1,0x454000],#[0x19c0,0x40140,0x50140,0x400,0x44000,0x200,0x10140,0x80000,0x8,0x8000,0x404404,0x1000000,0x3980,0x4,0x20,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x4004,0x73000,0x1,0x440000],#[0x19c0,0x729c0,0x54544,0x462,0x254566,0x200,0x54544,0x80000,0x8,0x8000,0x844546,0x1000000,0x3980,0xa04426,0xa04426,0x400000,0x13900,0x100000,0x33800,0x10,0xa00022,0xa04426,0x73000,0x1,0xa54564],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x200,0x4100,0x80000,0x8,0x8000,0x804402,0x1000000,0x3980,0xa00022,0xa00022,0x400000,0x13900,0x100000,0x33800,0x10,0xa00022,0x4402,0x73000,0x1,0x54544],#[0x19c0,0x50140,0x50140,0x420,0x14544,0x200,0x4100,0x80000,0x8,0x8000,0x804402,0x1000000,0x3980,0xa00022,0xa00022,0x400000,0x13900,0x100000,0x33800,0x10,0xa00022,0x4402,0x73000,0x1,0x54540]] : Array (Array ℕ))[k]?).getD miss
  | 19 => ((#[#[0x19c0,0x50140,0x50140,0x420,0x4,0x200,0x4100,0x80000,0x8,0x8000,0x804402,0x1000000,0x3980,0xa00022,0xa00022,0x400000,0x13900,0x100000,0x33800,0x10,0xa00022,0x4402,0x73000,0x1,0x54540],#[0x19c0,0x50140,0x50140,0x420,0x4,0x200,0x4100,0x80000,0x8,0x8000,0x804400,0x1000000,0x3980,0x22,0xa00000,0x400000,0x13900,0x100000,0x33800,0x10,0xa00022,0x4402,0x73000,0x1,0x50000],#[0x19c0,0x50140,0x50140,0x420,0x4,0x200,0x4100,0x80000,0x8,0x8000,0x804400,0x1000000,0x3980,0x22,0xa00000,0x400000,0x13900,0x100000,0x33800,0x10,0x0,0x4402,0x73000,0x1,0x50000],#[0x19c0,0x729c0,0x454544,0x462,0x4d4566,0x200,0x454544,0x200000,0x8,0x8000,0xcc4566,0x1000000,0x3980,0xc84426,0xc84426,0x480000,0x13900,0x100000,0x33800,0x10,0x880022,0xc84426,0x73000,0x1,0xcd4564],#[0x19c0,0x729c0,0x454544,0x462,0x4d4566,0x200,0x454544,0x200000,0x8,0x8000,0xcc4566,0x1000000,0x3980,0xc84426,0xc84426,0x400000,0x13900,0x100000,0x33800,0x10,0x880022,0xc84426,0x73000,0x1,0xcd4564],#[0x19c0,0x729c0,0x54544,0x462,0xd4566,0x200,0x54544,0x200000,0x8,0x8000,0x8c4566,0x1000000,0x3980,0x884426,0x884426,0x400000,0x13900,0x100000,0x33800,0x10,0x880022,0x884426,0x73000,0x1,0x8d4564],#[0x19c0,0x729c0,0x454544,0x218462,0x6dc76e,0xe8c62e,0x454544,0x28c200,0xe8c62e,0x100000,0xedc76e,0x1000000,0x3980,0xe8c62e,0xe8c62e,0x68c000,0x13900,0xa8822a,0x33800,0x10,0xe8c62e,0xe8c62e,0x73000,0x1,0xedc76c],#[0x19c0,0x50140,0x50140,0x8420,0x454544,0xa8822a,0x50140,0x284200,0xa8822a,0x100000,0x404404,0x1000000,0x3980,0xa8822a,0xa8822a,0x284000,0x13900,0xa8822a,0x33800,0x10,0xa8822a,0xe8c62e,0x73000,0x1,0x0],#[0x19c0,0x729c0,0x454544,0x18462,0x4dc76e,0xc8c62e,0x454544,0x8c200,0xc8c62e,0x200000,0xcdc76e,0x1000000,0x3980,0xc8c62e,0xc8c62e,0x48c000,0x13900,0x98822a,0x33800,0x10,0xc8c62e,0xc8c62e,0x73000,0x1,0xcdc76c],#[0x19c0,0x729c0,0x454544,0x18462,0x4dc76e,0xc8c62e,0x454544,0x8c200,0xc8c62e,0x200000,0xcdc76e,0x1000000,0x3980,0xc8c62e,0xc8c62e,0x48c000,0x13900,0x100000,0x33800,0x10,0xc8c62e,0xc8c62e,0x73000,0x1,0xcdc76c],#[0x19c0,0x50140,0x454544,0x8420,0x4dc546,0x208,0x450544,0x8c200,0x208,0x200000,0xcdc766,0x1000000,0x3980,0xc8c62e,0xc8c62e,0x488000,0x13900,0x100000,0x33800,0x10,0x88822a,0xc8c62e,0x73000,0x1,0x454544],#[0x19c0,0x50140,0x454544,0x8420,0xdc546,0x208,0x450544,0x8c200,0x208,0x200000,0xcdc766,0x1000000,0x3980,0xc8c62e,0xc8c62e,0x488000,0x13900,0x100000,0x33800,0x10,0x88822a,0xc8c62e,0x73000,0x1,0x454544],#[0x19c0,0x50140,0x454544,0x8420,0x54544,0x208,0x450544,0x8c200,0x208,0x200000,0xcdc766,0x1000000,0x3980,0xc8c62e,0x88822a,0x488000,0x13900,0x100000,0x33800,0x10,0x88822a,0xc8c62e,0x73000,0x1,0x454544],#[0x19c0,0x50140,0x454544,0x8420,0x54544,0x208,0x450544,0x8c200,0x208,0x200000,0xcdc766,0x1000000,0x3980,0xc8c62e,0x88822a,0x488000,0x13900,0x100000,0x33800,0x10,0x88822a,0xc8c62e,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x454544,0x8420,0x54544,0x8,0x450544,0x8c200,0x200,0x200000,0xcdc766,0x1000000,0x3980,0xc8c626,0x888222,0x488000,0x13900,0x100000,0x33800,0x10,0x888222,0xc8c626,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x454544,0x8420,0x54544,0x8,0x450544,0x8c000,0x200,0x200000,0xcdc566,0x1000000,0x3980,0xc8c426,0x888022,0x488000,0x13900,0x100000,0x33800,0x10,0x888022,0xc8c426,0x73000,0x1,0x454540]] : Array (Array ℕ))[k]?).getD miss
  | 20 => ((#[#[0x19c0,0x50140,0x50144,0x8420,0x54544,0x8,0x50144,0x8c000,0x200,0x200000,0xcc4566,0x1000000,0x3980,0xc8c426,0x888022,0x488000,0x13900,0x100000,0x33800,0x10,0x888022,0xc84426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50144,0x8420,0x54544,0x8,0x50144,0x8c000,0x200,0x200000,0xcc4466,0x1000000,0x3980,0xc8c426,0x888022,0x488000,0x13900,0x100000,0x33800,0x10,0x888022,0xc84426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50144,0x8420,0x50544,0x8,0x50144,0x4000,0x200,0x200000,0xcc0466,0x1000000,0x3980,0xc88426,0x888022,0x488000,0x13900,0x100000,0x33800,0x10,0x888022,0xc80426,0x73000,0x1,0x450540],#[0x19c0,0x40140,0x10040,0x400,0x50544,0x8,0x10100,0x4000,0x200,0x200000,0x400004,0x1000000,0x3980,0x888022,0x888022,0x400000,0x13900,0x100000,0x33800,0x10,0x888022,0x480006,0x73000,0x1,0x450440],#[0x19c0,0x40140,0x10040,0x400,0x50144,0x8,0x10100,0x4000,0x200,0x200000,0x4,0x1000000,0x3980,0x888022,0x888022,0x400000,0x13900,0x100000,0x33800,0x10,0x888022,0x80006,0x73000,0x1,0x50040],#[0x19c0,0x40140,0x10040,0x400,0x10140,0x8,0x10100,0x4000,0x200,0x200000,0x4,0x1000000,0x3980,0x888022,0x888022,0x400000,0x13900,0x100000,0x33800,0x10,0x888022,0x80002,0x73000,0x1,0x50040],#[0x19c0,0x40140,0x10040,0x400,0x10140,0x8,0x10100,0x4000,0x200,0x200000,0x4,0x1000000,0x3980,0x888022,0x888022,0x400000,0x13900,0x100000,0x33800,0x10,0x888022,0x80002,0x73000,0x1,0x50000],#[0x19c0,0x50140,0x50144,0x420,0x54544,0x8,0x50144,0x8000,0x200,0x200000,0xcc4466,0x1000000,0x3980,0xc84426,0x880022,0x480000,0x13900,0x100000,0x33800,0x10,0x880022,0xc84426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x8,0x50140,0x8000,0x200,0x200000,0xcc4466,0x1000000,0x3980,0xc84426,0x880022,0x80000,0x13900,0x100000,0x33800,0x10,0x880022,0xc84426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x8,0x50140,0x8000,0x200,0x200000,0xc44466,0x1000000,0x3980,0xc04426,0x800022,0x80000,0x13900,0x100000,0x33800,0x10,0x800022,0xc04426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x8,0x50140,0x8000,0x200,0x200000,0xc44446,0x1000000,0x3980,0xc04424,0x800022,0x80000,0x13900,0x100000,0x33800,0x10,0x800022,0xc04426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x8,0x50140,0x8000,0x200,0x200000,0xc44444,0x1000000,0x3980,0xc04424,0x800020,0x80000,0x13900,0x100000,0x33800,0x10,0x2,0xc04424,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x10000,0x400,0x14144,0x8,0x50100,0x8000,0x200,0x200000,0x404404,0x1000000,0x3980,0x404000,0x800000,0x80000,0x13900,0x100000,0x33800,0x10,0x2,0x404404,0x73000,0x1,0x414440],#[0x19c0,0x50140,0x50140,0x400,0x54544,0x8,0x50140,0x8000,0x200,0x200000,0xc44446,0x1000000,0x3980,0xc04404,0x800002,0x80000,0x13900,0x100000,0x33800,0x10,0x20,0xc04406,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x400,0x54144,0x8,0x50140,0x8000,0x200,0x200000,0xc44046,0x1000000,0x3980,0xc04004,0x800002,0x80000,0x13900,0x100000,0x33800,0x10,0x20,0xc04006,0x73000,0x1,0x454140],#[0x19c0,0x50140,0x50140,0x400,0x50040,0x8,0x100,0x8000,0x200,0x200000,0xc40046,0x1000000,0x3980,0x800000,0x800000,0x80000,0x13900,0x100000,0x33800,0x10,0x20,0xc00006,0x73000,0x1,0x50040]] : Array (Array ℕ))[k]?).getD miss
  | 21 => ((#[#[0x19c0,0x50140,0x50140,0x420,0x54544,0x8,0x50140,0x8000,0x200,0x200000,0x444446,0x1000000,0x3980,0x404424,0x22,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x8,0x10140,0x8000,0x200,0x200000,0x444404,0x1000000,0x3980,0x424,0x22,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x8,0x10140,0x8000,0x200,0x200000,0x444404,0x1000000,0x3980,0x424,0x22,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404004,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x8,0x10140,0x8000,0x200,0x200000,0x444404,0x1000000,0x3980,0x424,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404004,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50040,0x420,0x54540,0x8,0x10140,0x8000,0x200,0x200000,0x400404,0x1000000,0x3980,0x424,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404004,0x73000,0x1,0x454400],#[0x19c0,0x50140,0x50040,0x420,0x54540,0x8,0x10140,0x8000,0x200,0x200000,0x400400,0x1000000,0x3980,0x420,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x4,0x73000,0x1,0x454400],#[0x19c0,0x40000,0x10000,0x400,0x50000,0x8,0x100,0x8000,0x200,0x200000,0x400000,0x1000000,0x3980,0x20,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x4,0x73000,0x1,0x50000],#[0x19c0,0x50140,0x50040,0x420,0x50540,0x8,0x10140,0x8000,0x200,0x200000,0x400404,0x1000000,0x3980,0x424,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x4000,0x73000,0x1,0x450400],#[0x19c0,0x50140,0x50040,0x420,0x50540,0x8,0x10140,0x8000,0x200,0x200000,0x400,0x1000000,0x3980,0x424,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x4000,0x73000,0x1,0x450400],#[0x19c0,0x50140,0x50040,0x20,0x50140,0x8,0x10140,0x8000,0x200,0x200000,0x400,0x1000000,0x3980,0x4,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x4000,0x73000,0x1,0x400000],#[0x19c0,0x50140,0x50040,0x420,0x54540,0x8,0x10140,0x8000,0x200,0x200000,0x404,0x1000000,0x3980,0x424,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x400000,0x73000,0x1,0x54400],#[0x19c0,0x50140,0x50040,0x420,0x14540,0x8,0x10140,0x8000,0x200,0x200000,0x404,0x1000000,0x3980,0x424,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x400000,0x73000,0x1,0x54400],#[0x19c0,0x100,0x10000,0x420,0x10000,0x8,0x10140,0x8000,0x200,0x200000,0x4,0x1000000,0x3980,0x4,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x400000,0x73000,0x1,0x40000],#[0x19c0,0x50140,0x50144,0x8420,0x54544,0x8,0x50144,0x80000,0x200,0x200000,0xc44466,0x1000000,0x3980,0xc0c426,0x808022,0x408000,0x13900,0x100000,0x33800,0x10,0x808022,0xc04426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50144,0x8420,0x54544,0x8,0x50144,0x80000,0x200,0x200000,0xc44466,0x1000000,0x3980,0xc0c426,0x808022,0x400000,0x13900,0x100000,0x33800,0x10,0x808022,0xc04426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50144,0x8420,0x54544,0x8,0x50144,0x80000,0x200,0x200000,0x844466,0x1000000,0x3980,0x80c426,0x808022,0x400000,0x13900,0x100000,0x33800,0x10,0x808022,0x804426,0x73000,0x1,0x54540]] : Array (Array ℕ))[k]?).getD miss
  | 22 => ((#[#[0x19c0,0x50140,0x50144,0x8420,0x14544,0x8,0x50144,0x80000,0x200,0x200000,0x844466,0x1000000,0x3980,0x80c426,0x808022,0x400000,0x13900,0x100000,0x33800,0x10,0x808022,0x804426,0x73000,0x1,0x54540],#[0x19c0,0x50140,0x50140,0x420,0x14044,0x8,0x100,0x80000,0x200,0x200000,0x804402,0x1000000,0x3980,0x800020,0x808022,0x400000,0x13900,0x100000,0x33800,0x10,0x800020,0x4402,0x73000,0x1,0x54440],#[0x18c0,0x50040,0x50040,0x420,0x4,0x8,0x100,0x80000,0x200,0x200000,0x804402,0x1000000,0x3880,0x800020,0x8000,0x400000,0x13800,0x100000,0x33800,0x10,0x800020,0x4402,0x73000,0x1,0x54440],#[0x18c0,0x50040,0x50040,0x420,0x4,0x8,0x100,0x80000,0x200,0x200000,0x804402,0x1000000,0x3880,0x800020,0x8000,0x400000,0x13800,0x100000,0x33000,0x10,0x800020,0x4402,0x73000,0x1,0x54440],#[0x18c0,0x50040,0x50040,0x420,0x4,0x8,0x100,0x80000,0x200,0x200000,0x804402,0x1000000,0x3880,0x800020,0x8000,0x400000,0x13800,0x100000,0x33000,0x10,0x800020,0x4402,0x72000,0x1,0x54440],#[0x19c0,0x50140,0x454544,0x8420,0x54544,0x200,0x450544,0x8c000,0x8,0x200000,0xcdc566,0x1000000,0x3980,0xc8c42e,0x88802a,0x488000,0x13900,0x100000,0x33800,0x10,0x88802a,0xc8c42e,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x454544,0x8420,0x54544,0x200,0x450544,0x8c000,0x8,0x200000,0xcdc566,0x1000000,0x3980,0xc8c426,0x888022,0x488000,0x13900,0x100000,0x33800,0x10,0x888022,0xc8c426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50144,0x8420,0x54544,0x200,0x50144,0x8c000,0x8,0x200000,0xcc4566,0x1000000,0x3980,0x88c026,0x888022,0x488000,0x13900,0x100000,0x33800,0x10,0x888022,0xc84426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50144,0x8420,0x54544,0x200,0x50144,0x8c000,0x8,0x200000,0xcc4466,0x1000000,0x3980,0x88c026,0x888022,0x488000,0x13900,0x100000,0x33800,0x10,0x888022,0xc84426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50144,0x8420,0x50544,0x200,0x50144,0x4000,0x8,0x200000,0xcc0466,0x1000000,0x3980,0x888026,0x888022,0x488000,0x13900,0x100000,0x33800,0x10,0x888022,0xc80426,0x73000,0x1,0x450540],#[0x19c0,0x50100,0x10040,0x400,0x50544,0x200,0x10100,0x4000,0x8,0x200000,0x400004,0x1000000,0x3980,0x8022,0x888022,0x400000,0x13900,0x100000,0x33800,0x10,0x888022,0x6,0x73000,0x1,0x450440],#[0x19c0,0x50100,0x10040,0x400,0x50144,0x200,0x10100,0x4000,0x8,0x200000,0x4,0x1000000,0x3980,0x8022,0x888022,0x400000,0x13900,0x100000,0x33800,0x10,0x888022,0x6,0x73000,0x1,0x50040],#[0x19c0,0x50100,0x10040,0x400,0x10140,0x200,0x10100,0x4000,0x8,0x200000,0x4,0x1000000,0x3980,0x8022,0x888022,0x400000,0x13900,0x100000,0x33800,0x10,0x888022,0x2,0x73000,0x1,0x50040],#[0x19c0,0x50100,0x10040,0x400,0x10140,0x200,0x10100,0x4000,0x8,0x200000,0x4,0x1000000,0x3980,0x8020,0x888020,0x400000,0x13900,0x100000,0x33800,0x10,0x888020,0x2,0x73000,0x1,0x50000],#[0x19c0,0x50140,0x50144,0x420,0x54544,0x200,0x50144,0x8000,0x8,0x200000,0xcc4466,0x1000000,0x3980,0x884026,0x880022,0x480000,0x13900,0x100000,0x33800,0x10,0x880022,0xc84426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x200,0x50140,0x8000,0x8,0x200000,0xcc4466,0x1000000,0x3980,0x884026,0x880022,0x80000,0x13900,0x100000,0x33800,0x10,0x880022,0xc84426,0x73000,0x1,0x454540]] : Array (Array ℕ))[k]?).getD miss
  | 23 => ((#[#[0x19c0,0x50140,0x50140,0x420,0x54544,0x200,0x50140,0x8000,0x8,0x200000,0xc44466,0x1000000,0x3980,0x804026,0x800022,0x80000,0x13900,0x100000,0x33800,0x10,0x800022,0xc04426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x200,0x50140,0x8000,0x8,0x200000,0xc44446,0x1000000,0x3980,0x804024,0x800022,0x80000,0x13900,0x100000,0x33800,0x10,0x800022,0xc04426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x200,0x50140,0x8000,0x8,0x200000,0xc44444,0x1000000,0x3980,0x804024,0x800020,0x80000,0x13900,0x100000,0x33800,0x10,0x2,0xc04424,0x73000,0x1,0x454540],#[0x19c0,0x40140,0x10000,0x400,0x14144,0x200,0x10000,0x8000,0x8,0x200000,0x404404,0x1000000,0x3980,0x4000,0x800000,0x80000,0x13900,0x100000,0x33800,0x10,0x2,0x4004,0x73000,0x1,0x414440],#[0x19c0,0x50140,0x50140,0x400,0x54544,0x200,0x50140,0x8000,0x8,0x200000,0xc44446,0x1000000,0x3980,0x804004,0x800002,0x80000,0x13900,0x100000,0x33800,0x10,0x20,0xc04406,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x400,0x54144,0x200,0x50140,0x8000,0x8,0x200000,0xc44046,0x1000000,0x3980,0x804004,0x800002,0x80000,0x13900,0x100000,0x33800,0x10,0x20,0xc04006,0x73000,0x1,0x454140],#[0x19c0,0x50140,0x50140,0x400,0x50040,0x200,0x100,0x8000,0x8,0x200000,0xc40046,0x1000000,0x3980,0x800000,0x800000,0x80000,0x13900,0x100000,0x33800,0x10,0x20,0x400006,0x73000,0x1,0x50040],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x200,0x50140,0x8000,0x8,0x200000,0x444446,0x1000000,0x3980,0x4024,0x22,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x200,0x10140,0x8000,0x8,0x200000,0x444404,0x1000000,0x3980,0x24,0x22,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x200,0x10140,0x8000,0x8,0x200000,0x444404,0x1000000,0x3980,0x24,0x22,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404406,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x420,0x54544,0x200,0x10140,0x8000,0x8,0x200000,0x444404,0x1000000,0x3980,0x24,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404404,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50040,0x420,0x54540,0x200,0x10140,0x8000,0x8,0x200000,0x404404,0x1000000,0x3980,0x24,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404404,0x73000,0x1,0x454400],#[0x19c0,0x50140,0x50040,0x420,0x54540,0x200,0x10140,0x8000,0x8,0x200000,0x404400,0x1000000,0x3980,0x4,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404400,0x73000,0x1,0x454400],#[0x19c0,0x50140,0x50040,0x20,0x54540,0x200,0x10140,0x8000,0x8,0x200000,0x404400,0x1000000,0x3980,0x4,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404400,0x73000,0x1,0x454400],#[0x19c0,0x50140,0x50040,0x400,0x54540,0x200,0x10140,0x8000,0x8,0x200000,0x404404,0x1000000,0x3980,0x20,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404404,0x73000,0x1,0x454400],#[0x19c0,0x50140,0x50040,0x400,0x54140,0x200,0x10140,0x8000,0x8,0x200000,0x404004,0x1000000,0x3980,0x20,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404004,0x73000,0x1,0x454000]] : Array (Array ℕ))[k]?).getD miss
  | 24 => ((#[#[0x19c0,0x40140,0x50040,0x400,0x54140,0x200,0x100,0x8000,0x8,0x200000,0x400004,0x1000000,0x3980,0x20,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x4,0x73000,0x1,0x454000],#[0x18c0,0x40040,0x50040,0x400,0x54040,0x200,0x100,0x8000,0x8,0x200000,0x400000,0x1000000,0x3880,0x20,0x2,0x80000,0x13800,0x100000,0x33800,0x10,0x800000,0x4,0x73000,0x1,0x454000],#[0x18c0,0x40040,0x50040,0x400,0x54040,0x200,0x100,0x8000,0x8,0x200000,0x400000,0x1000000,0x3880,0x20,0x2,0x80000,0x13800,0x100000,0x33000,0x10,0x800000,0x4,0x73000,0x1,0x54000],#[0x18c0,0x40040,0x50040,0x400,0x14040,0x200,0x100,0x8000,0x8,0x200000,0x400000,0x1000000,0x3880,0x20,0x2,0x80000,0x13800,0x100000,0x33000,0x10,0x800000,0x4,0x72000,0x1,0x54000],#[0x18c0,0x40000,0x10000,0x400,0x10000,0x200,0x100,0x8000,0x8,0x200000,0x400000,0x1000000,0x3880,0x20,0x2,0x80000,0x13800,0x100000,0x33000,0x10,0x800000,0x4,0x72000,0x1,0x40000],#[0x19c0,0x50140,0x50140,0x400,0x54544,0x200,0x10140,0x8000,0x8,0x200000,0x444404,0x1000000,0x3980,0x4,0x20,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404406,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50140,0x400,0x54140,0x200,0x10140,0x8000,0x8,0x200000,0x444000,0x1000000,0x3980,0x4,0x20,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x2,0x73000,0x1,0x454140],#[0x19c0,0x50140,0x50140,0x400,0x54140,0x200,0x10140,0x8000,0x8,0x200000,0x444000,0x1000000,0x3980,0x4,0x20,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x2,0x73000,0x1,0x454100],#[0x19c0,0x50140,0x50144,0x8420,0x54544,0x200,0x50144,0x80000,0x8,0x200000,0xc44466,0x1000000,0x3980,0x80c026,0x808022,0x408000,0x13900,0x100000,0x33800,0x10,0x808022,0xc04426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50144,0x8420,0x54544,0x200,0x50144,0x80000,0x8,0x200000,0xc44466,0x1000000,0x3980,0x80c026,0x808022,0x400000,0x13900,0x100000,0x33800,0x10,0x808022,0xc04426,0x73000,0x1,0x454540],#[0x19c0,0x50140,0x50144,0x8420,0x54544,0x200,0x50144,0x80000,0x8,0x200000,0x844466,0x1000000,0x3980,0x80c026,0x808022,0x400000,0x13900,0x100000,0x33800,0x10,0x808022,0x804426,0x73000,0x1,0x54540],#[0x19c0,0x50140,0x50144,0x8420,0x14544,0x200,0x50144,0x80000,0x8,0x200000,0x844466,0x1000000,0x3980,0x80c026,0x808022,0x400000,0x13900,0x100000,0x33800,0x10,0x808022,0x804426,0x73000,0x1,0x54540],#[0x19c0,0x50140,0x50140,0x420,0x14044,0x200,0x100,0x80000,0x8,0x200000,0x804402,0x1000000,0x3980,0x20,0x808022,0x400000,0x13900,0x100000,0x33800,0x10,0x800020,0x4402,0x73000,0x1,0x54440],#[0x18c0,0x50040,0x50040,0x400,0x4,0x200,0x100,0x80000,0x8,0x200000,0x804402,0x1000000,0x3880,0x20,0x8000,0x400000,0x13800,0x100000,0x33800,0x10,0x800000,0x4402,0x73000,0x1,0x54440],#[0x18c0,0x50040,0x50040,0x400,0x4,0x200,0x100,0x80000,0x8,0x200000,0x4002,0x1000000,0x3880,0x20,0x8000,0x400000,0x13800,0x100000,0x33000,0x10,0x800000,0x4002,0x73000,0x1,0x54040],#[0x18c0,0x50040,0x50040,0x400,0x4,0x200,0x100,0x80000,0x8,0x200000,0x4002,0x1000000,0x3880,0x20,0x8000,0x400000,0x13800,0x100000,0x33000,0x10,0x800000,0x4002,0x72000,0x1,0x54040]] : Array (Array ℕ))[k]?).getD miss
  | 25 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 26 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 27 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 28 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 29 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 30 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 31 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 32 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 33 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 34 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 35 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 36 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 37 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 38 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 39 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 40 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 41 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 42 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 43 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 44 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 45 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 46 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 47 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 48 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 49 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss] : Array (Array ℕ))[k]?).getD miss
  | 50 => ((#[miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,miss,#[0x19c0,0x50140,0x450440,0x420,0x50564,0x8,0x50140,0x4000,0x200,0x8000,0x440464,0x1000000,0x3980,0x800000,0x80000,0x200000,0x13900,0x100000,0x33800,0x10,0x2,0x400024,0x73000,0x0,0x450560]] : Array (Array ℕ))[k]?).getD miss
  | 51 => ((#[#[0x18c0,0x50040,0x50040,0x400,0x4,0x8,0x100,0x4000,0x200,0x8000,0x440000,0x1000000,0x3880,0x800000,0x80000,0x200000,0x13800,0x100000,0x33000,0x10,0x20,0x2,0x72000,0x0,0x410040],#[0x80,0x100,0x10000,0x400,0x40000,0x8,0x4,0x4000,0x200,0x8000,0x40,0x1000000,0x800,0x20,0x2,0x200000,0x1000,0x100000,0x2000,0x10,0x800000,0x80000,0x20000,0x0,0x400000],#[0x80,0x100,0x10000,0x20,0x40000,0x8,0x4,0x4000,0x200,0x8000,0x40,0x1000000,0x800,0x400,0x2,0x200000,0x1000,0x100000,0x2000,0x10,0x800000,0x80000,0x20000,0x0,0x400000],#[0x80,0x40,0x10000,0x20,0x100,0x8,0x40000,0x80000,0x200,0x8000,0x404000,0x1000000,0x800,0x404000,0x800000,0x200000,0x1000,0x100000,0x2000,0x10,0x2,0x4,0x20000,0x0,0x400],#[0x80,0x100,0x10000,0x20,0x40000,0x8,0x40,0x80000,0x200,0x8000,0x400,0x1000000,0x800,0x4,0x2,0x200000,0x1000,0x100000,0x2000,0x10,0x800000,0x4000,0x20000,0x0,0x400000],#[0x18c0,0x52040,0x50040,0x440,0x4000,0x8,0x100,0x80000,0x200,0x8000,0x400400,0x1000000,0x3880,0x20,0x2,0x200000,0x13800,0x100000,0x33000,0x10,0x800000,0x4,0x72000,0x0,0x450000],#[0x19c0,0x50140,0x50140,0x400,0x4,0x8,0x4100,0x80000,0x200,0x8000,0x800002,0x1000000,0x3980,0x800002,0x200000,0x400000,0x13900,0x100000,0x33800,0x10,0x20,0x804002,0x73000,0x0,0x50000],#[0x19c0,0x729c0,0x54544,0x462,0xd4566,0x8,0x54544,0x200000,0x200,0x8000,0x8c4566,0x1000000,0x3980,0x884426,0x884426,0x400000,0x13900,0x100000,0x33800,0x10,0x880022,0x884426,0x73000,0x0,0x8d4564],#[0x9c0,0x140,0x10040,0x400,0x4,0x200,0x10100,0x4000,0x8,0x8000,0x40000,0x1000000,0x1980,0x80000,0x800000,0x200000,0x3900,0x100000,0x13800,0x10,0x2,0x20,0x20000,0x0,0x400000],#[0x18c0,0x50040,0x50040,0x400,0x4,0x200,0x100,0x4000,0x8,0x8000,0x440000,0x1000000,0x3880,0x800000,0x80000,0x200000,0x13800,0x100000,0x33000,0x10,0x20,0x2,0x72000,0x0,0x410000],#[0x19c0,0x50140,0x50040,0x20,0x50100,0x200,0x400,0x4000,0x8,0x8000,0xc40040,0x1000000,0x3980,0x4,0x2,0x200000,0x13900,0x100000,0x33800,0x10,0x80000,0xc00000,0x73000,0x0,0x440000],#[0x19c0,0x50140,0x50140,0x400,0xd0100,0x200,0x10140,0x4000,0x8,0x8000,0x4c0040,0x1000000,0x3980,0x4,0x20,0x200000,0x13900,0x100000,0x33800,0x10,0x800000,0x2,0x73000,0x0,0x440000],#[0x80,0x100,0x10000,0x20,0x40000,0x200,0x40,0x80000,0x8,0x8000,0x4400,0x1000000,0x800,0x4,0x2,0x200000,0x1000,0x100000,0x2000,0x10,0x800000,0x4400,0x20000,0x0,0x400000],#[0x19c0,0x729c0,0x54544,0x462,0xd4566,0x200,0x54544,0x200000,0x8,0x8000,0x8c4566,0x1000000,0x3980,0x884426,0x884426,0x400000,0x13900,0x100000,0x33800,0x10,0x880022,0x884426,0x73000,0x0,0x8d4564],#[0x19c0,0x40140,0x10040,0x400,0x10140,0x8,0x10100,0x4000,0x200,0x200000,0x4,0x1000000,0x3980,0x888022,0x888022,0x400000,0x13900,0x100000,0x33800,0x10,0x888022,0x80002,0x73000,0x0,0x50000],#[0x19c0,0x50140,0x50040,0x20,0x50140,0x8,0x10140,0x8000,0x200,0x200000,0x400,0x1000000,0x3980,0x4,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x4000,0x73000,0x0,0x400000]] : Array (Array ℕ))[k]?).getD miss
  | 52 => ((#[#[0x18c0,0x50040,0x50040,0x420,0x4,0x8,0x100,0x80000,0x200,0x200000,0x804402,0x1000000,0x3880,0x800020,0x8000,0x400000,0x13800,0x100000,0x33000,0x10,0x800020,0x4402,0x72000,0x0,0x54440],#[0x19c0,0x50100,0x10040,0x400,0x10140,0x200,0x10100,0x4000,0x8,0x200000,0x4,0x1000000,0x3980,0x8020,0x888020,0x400000,0x13900,0x100000,0x33800,0x10,0x888020,0x2,0x73000,0x0,0x50000],#[0x19c0,0x50140,0x50040,0x20,0x54540,0x200,0x10140,0x8000,0x8,0x200000,0x404400,0x1000000,0x3980,0x4,0x2,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x404400,0x73000,0x0,0x454400],#[0x19c0,0x50140,0x50140,0x400,0x54140,0x200,0x10140,0x8000,0x8,0x200000,0x444000,0x1000000,0x3980,0x4,0x20,0x80000,0x13900,0x100000,0x33800,0x10,0x800000,0x2,0x73000,0x0,0x454100],#[0x18c0,0x50040,0x50040,0x400,0x4,0x200,0x100,0x80000,0x8,0x200000,0x4002,0x1000000,0x3880,0x20,0x8000,0x400000,0x13800,0x100000,0x33000,0x10,0x800000,0x4002,0x72000,0x0,0x54040]] : Array (Array ℕ))[k]?).getD miss
  | _ => miss
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def vector (i : ℕ) := decodePrice (priceCodes[i]?.getD 0)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def finSite (i : ℕ) : Fin N := ⟨i%N,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def finGrp (i : ℕ) : G := ⟨i%6,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def extraTokens (z : ℕ) : ℕ → List (G × Token)
  | 0=>[]
  | k+1=>if z=0 then [] else
     let t:=z%8796093022208-1
     (finGrp (t%8),⟨field t 3 1024,some (field t 13 16,field t 17 33554432)⟩)::
       extraTokens (z >>> 43) k
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def decodeEdge (z : ℕ) : Removed :=
  ⟨finSite (z%32),finSite (field z 5 32),extraTokens (z >>> 10) 6⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def decodeWhy (z : ℕ) : Reason :=
  let w:=z >>> 10
  ⟨finSite (z%32),finSite (field z 5 32),if w < N then .inl (finSite w) else .inr (finSite (w-N))⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private structure RCode where
  a : ℕ
  b : ℕ
  u : ℕ
  v : ℕ
  g : ℕ
  xs : Array ℕ
  deriving Inhabited
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def rData : Array RCode := #[⟨5,6,0,1,0x140400c0200400,#[0x20,0x40,0x60,0x80,0xa0,0x120,0x140,0x1c0,0x1e0,0x260,0x280,0x21,0x7f94003000441,0x61,0x81,0xa1,0x121,0x7f94003000541,0x181,0x7f940030005c1,0x1e1,0x261,0x281,0x2a1,0x7f940030006c1,0x2e1,0x301,0x22,0x62,0x82,0xa2,0xe2,0x122,0x162,0x182,0x1a2,0x1e2,0x222,0x262,0x282,0x2a2,0x2e2,0x302,0x83,0xe3,0x163,0x183,0x1a3,0x223,0x283,0x303,0x84,0xe4,0x164,0x184,0x1a4,0x224,0x284,0x85,0xc5,0xe5,0x105,0x165,0x185,0x1a5,0x205,0x225,0x245,0x285,0x305,0x86,0xe6,0x166,0x186,0x1a6,0x226,0x286,0x306,0x7f1000080c427,0x7f0a00080c447,0x87,0x7f1000080c4a7,0xc7,0xe7,0x107,0x7f0a00080c547,0x167,0x187,0x1a7,0x207,0x227,0x247,0x287,0x88,0x7fa00008094c8,0xe8,0x7fa0000809508,0x168,0x188,0x1a8,0x7fa0000809608,0x228,0x7fa0000809648,0x288,0x308,0xc9,0xe9,0x109,0x169,0x189,0x1a9,0x209,0x229,0x249,0x3fbf55600027f82aa8810f09,0x8a,0x7fb155880b8ea,0x7fb155880b96a,0x18a,0x7fb155880b9aa,0x7fb155880ba2a,0x28a,0x30a,0x2b,0x4b,0x6b,0x7df6aa880e88b,0xab,0xcb,0xeb,0x10b,0x12b,0x14b,0x16b,0x18b,0x1ab,0x1cb,0x1eb,0x20b,0x22b,0x24b,0x26b,0x7df6aa880ea8b,0x2ab,0x2cb,0x2eb,0x4c,0x6c,0x8c,0xac,0x12c,0x14c,0x1cc,0x1ec,0x26c,0x28c,0x2ac,0x8d,0xcd,0xed,0x10d,0x16d,0x18d,0x1ad,0x20d,0x22d,0x24d,0x28d,0x30d,0x8e,0xce,0xee,0x10e,0x16e,0x18e,0x1ae,0x20e,0x22e,0x24e,0x28e,0x30e,0x7f1000000c44f,0x8f,0x7ed600000c4af,0xcf,0xef,0x10f,0x7f1000000c54f,0x16f,0x18f,0x1af,0x20f,0x22f,0x24f,0x28f,0x30f,0x70,0x90,0xb0,0x130,0x150,0x1d0,0x1f0,0x270,0x290,0x2b0,0x2d0,0x51,0xd1,0xf1,0x111,0x151,0x171,0x191,0x1b1,0x1d1,0x211,0x231,0x251,0x2d1,0x92,0xb2,0x132,0x152,0x1d2,0x1f2,0x272,0x292,0x2b2,0x2d2,0x2f2,0x33,0x53,0x73,0xb3,0xd3,0xf3,0x113,0x133,0x153,0x173,0x193,0x1b3,0x1d3,0x1f3,0x213,0x233,0x253,0x273,0x2b3,0x2d3,0x2f3,0x94,0xd4,0xf4,0x114,0x174,0x194,0x1b4,0x214,0x234,0x254,0x294,0x314,0x95,0xd5,0xf5,0x115,0x175,0x195,0x1b5,0x215,0x235,0x255,0x295,0x315,0xb6,0x136,0x156,0x1d6,0x1f6,0x276,0x296,0x2b6,0x2d6,0x2f6,0x316,0x98,0xf8,0x178,0x198,0x1b8,0x238,0x298,0x318]⟩,⟨10,11,2,3,0x340400c0202809,#[0x7f160018125c3,0x7eb6001812643,0x7e8a001812663,0x7f160018126c3,0x7e8a0018126e3,0x26,0x66,0xa6,0x126,0x1e6,0x266,0x2a6,0x2e6,0x7ee0000816c29,0x7f60000816c49,0x7ee0000816ca9,0x7f60000816d49,0x7f60000816dc9,0x7ee0000816e69,0x7f60000816ec9,0x7ee0000816ee9]⟩,⟨12,13,4,5,0x340400c020280e,#[0x7f12001820443,0x7e8a001820463,0x7eb2001820503,0x7e4a001820523,0x7f0a000820467,0x7ce0000822c69,0x7ce0000822d29,0x7f120000206ef]⟩,⟨16,17,6,7,0x340400c020280e,#[0x7f70001024825,0x7ef00010248a5,0x7eb6aa9024945,0x7f70001024a65,0x7e70001024aa5,0x7eb6aa9024ac5,0x7ef0001024ae5,0x7e5000082b428,0x7f4000082b448,0x7cd000082b4a8,0x7c4000082b548,0x7f4000082b5c8,0x7e5000082b668,0x7b5000082b6a8,0x7c4000082b6c8,0x7cd000082b6e8,0x7f6000082d92a]⟩,⟨17,18,6,7,0x340400c020280e,#[0x3ff0001c1747fd000101f054,0x3ff0001c1747fd000101f154,0x3ff0001c1747fd000101f1d4,0x3ff0001c1747fd000101f2d4]⟩,⟨18,19,6,7,0x340400c020280e,#[0x3fc1555c0027fa6aa9030845,0x3fc1555c0027fa6aa90309c5]⟩,⟨22,23,8,9,0x340400c020280e,#[0x7f2a001832603,0x7ef20018326a3,0x7f38000839a0a,0x7f60000839aaa]⟩,⟨24,25,10,11,0x340400c020281d,#[0x7f7a00303a4e1,0x7f7a00303a561,0x7f7a00303a5a1,0x7f7a00303a621,0x7ef200183a423,0x7f2a00183a4c3,0x7fa000083f2c6,0x3fb900241927fa000003f2ad,0x3fe555581847faaaa983cece,0x7e0a00003a66f,0x7f60000041955]⟩,⟨26,27,12,13,0x340400c020281d,#[0x7fcaaaa042842,0x7f3800084790a]⟩,⟨29,30,14,15,0x340400c020281d,#[0x7f70002048902,0x7f4000084d046,0x7fa000084d146,0x7f6000084faea,0x7e5000004d04d,0x7e8000004d0ad,0x7f1000004d14d,0x7f4aaab04884e,0x7f700030488ae,0x7f8aaab04894e]⟩,⟨30,31,14,15,0x340400c020281d,#[0x7f78001052e64,0x3fd8000027c7f3a0058506f5,0x7f78002052e78,0x7f78002052ef8]⟩,⟨34,815,16,17,0x34040ac020a81d,#[0x17]⟩,⟨35,36,18,19,0x340400c020282d,#[0x7fd0002034942,0x7fd0002034ac2,0x7fa2aa9026ca4,0x7fa000084d0c6,0x7fcaaaa016cb8]⟩,⟨37,38,16,17,0x340400c020282d,#[0x7e80000863106,0x7f40000863246,0x7e200008598aa,0x7f380008598ca,0x7d5800085994a]⟩,⟨41,42,20,21,0x340400c020c82d,#[0x7f5200183a4a3,0x7fa0001066c44,0x7fa000105ccc4,0x7fc0001052e44,0x7fb000081ba4a,0x7fb00000598b5,0x7f3a0058506d5,0x7fa000205ccd8,0x7fa0002052e58,0x7faaaaa04aed8]⟩,⟨44,45,22,23,0x34040d4020282d,#[0x7f3a0030684c1,0x7f1a003068601,0x7f5a003068641,0x7fd00020348c2,0x7fd0002042a42,0x7f5200183a4a3,0x7fa000105ccc4,0x7fa000105ce04,0x7f1000086b206,0x7e7000086d84a,0x7fb000081b8ca,0x7fb000084194a,0x7fb000081ba4a,0x7f3800006d855,0x7f2a0058684b5,0x7f5a005850675,0x7fa000205ccd8,0x7fa0002052e58]⟩,⟨47,48,24,25,0x340400c020281d,#[0x7fa0000871046,0x7f38000873a6a,0x7e8000007102d,0x7f1000007104d,0x3fbd00241d27fa000007126d,0x7f7000306e82e,0x7f8aaab06e84e]⟩,⟨48,49,24,25,0x340400c020281d,#[0x7f18001076e64,0x7f400008790c6,0x7e80000879206,0x7f40000879246,0x3fd8000039c7f3a005874675,0x7f0a0058746d5,0x7efa0058746f5,0x7f40002076e78,0x7f78002076ef8]⟩,⟨52,53,26,27,0x340400c020283d,#[0x7fd0002034ac2,0x7f98001044c24,0x7f6000107ce44,0x7a6000087f82a,0x7ad800087f84a,0x7cb800087f8ca,0x7fd000001f2cd,0x7f6000207ce58]⟩,⟨55,816,28,29,0x1080400c4102840,#[0x17]⟩,⟨56,57,14,30,0x340400c020281d,#[0x7f8aaaa088902,0x7f3800088d8aa,0x7e7000088d94a,0x3fbd00241d27fa000008b0ad,0x3fe800000f87f3a00488654d,0x7f1000008b2cd,0x7e8000008b2ed,0x7f8aaab08884e,0x7f70003088aee]⟩,⟨57,58,31,32,0x340400c0202847,#[0x7fd0002034942,0x7fd0002034ac2,0x7f98001044c24,0x7f8aaa9090c44,0x7fa2aa9026ca4,0x7f4aaa9090cc4,0x7f40001090d44,0x7e20000893046,0x7f400008930c6,0x7e80000893106,0x7fa000088b246,0x7f3a00588e435,0x7f2a00588e4b5,0x7f2aaaa090c58,0x7fcaaaa016cb8,0x7f2aaaa090cd8,0x7ee0002090d58]⟩,⟨59,60,33,34,0x340400c0202847,#[0x7f38000895a4a,0x7f60000895aea]⟩,⟨61,62,35,36,0x340400c0202847,#[0x7f1a003096601,0x7f60001098e04,0x7fa000089b146,0x7fb000081b8ca,0x7f60002098e18]⟩,⟨65,66,37,38,0x340400c0213847,#[0x7f3a0030964c1,0x7f4200188e4a3,0x7fa0001098ec4,0x2ca,0x7f4a005896455,0x2d5,0x7faaaaa098ed8]⟩,⟨67,68,39,40,0x340413c0202847,#[0x7f6a0030864c1,0x7f4a003086601,0x7f6a003086641,0x7fd00020348c2,0x7fd0002042a42,0x7f5200183a4a3,0x7fcaaa9090d04,0x7fc0001090e04,0xca,0x2ca,0x7fd000308882e,0x14e,0x2d5,0x7fa0002090e18,0x7fcaaaa016ef8]⟩,⟨71,72,14,41,0x340400c0202850,#[0x7fd0002034942,0x7fd0002034ac2,0x7f98001044c24,0x7fa2aa9026ca4,0x7f98001044e64,0x7fa00008a7246,0x7f600008a982a,0x7fa00000a702d,0x7e800000a726d,0x7f100000a72cd,0x3ff0aa980147faaaa98a4c4e,0x3ff0aa980147faaaa98a4d4e,0x7f700030a2a6e,0x7fcaaaa016cb8,0x7fcaaaa016e78]⟩,⟨73,74,42,43,0x340400c0202850,#[0x7ee00010acc44,0x7ee00010accc4,0x7ee00010acd44,0x3fd8000054c7f3a0058aa435,0x7f2a0058aa4b5,0x7ee00020accd8,0x7f600020acd18,0x7ee00020acd58]⟩,⟨75,76,44,45,0x340400c0202850,#[0x7f700020ae902,0x7f600010b0d04,0x7f380008b3a4a,0x7e200008b3a6a,0x7fa00020ace18,0x7fa00020b0e58]⟩,⟨77,78,46,47,0x340400c0202850,#[0x7f600010b4e04,0x7e700008b784a]⟩,⟨84,85,48,49,0x3404174020285c,#[0x7fd00020348c2,0x7f5200183a4a3,0x143,0x7f100008bb106,0xca,0x7fb000084194a]⟩,⟨91,817,50,51,0x17c041780202850,#[0x17]⟩,⟨97,818,52,51,0x17c041840202860,#[0x17]⟩,⟨98,99,53,54,0x340400c0202862,#[0x7f280030c4641,0x42,0x7fd00020348c2,0x7fd0002034902,0x142,0x7f100018c44a3,0x143,0x7fb8001004c24,0x7fb8001004ca4,0x7fb8001004e64,0x7fb8001004ea4,0x46,0x7fd00008370c6,0x146,0x7fd0000829246,0x7fb00008c984a,0x7fb000081b8ca,0x7fb000081b90a,0x7fb000084194a,0x7fb000081ba4a,0x4d,0x14d,0x7fc00018c6c2e,0x4e,0x14e,0x7fd000103f2b4,0x55,0x7fb0000039ab5,0xb8,0x278,0x2b8,0x2f8]⟩,⟨100,101,55,56,0x340400c020280e,#[0x7f600008cf8aa]⟩,⟨102,103,57,58,0x340400c020280e,#[0x7f380008d790a]⟩,⟨105,106,59,60,0x34041b4020280e,#[0xe1,0x161,0x1a1,0x221,0x42,0x7fb00020d88c2,0x7f8aaaa0d8902,0x142,0x1c2,0x2c2,0x7f560018124c3,0x7fb8001004ca4,0x7f400008db046,0x7f400008db146,0x7f600008ddaea,0x7f100000db04d,0x7e800000db0ad,0x7f100000db14d,0x7fcaaab03084e,0x7f700030d88ae,0x7fcaaab03094e,0x7fcaaab0309ce,0x7fcaaab030ace,0xb8,0x2f8]⟩,⟨107,108,61,62,0x34041b4020286f,#[0x7fcaaaa0d8a42,0x7faaaa90d2cc4,0x7fa00010e0dc4,0x7fa00010e0e04,0x7fa00010e0e44,0x7fa00008db0c6,0x7fb000081b8ca,0x7fb000081ba4a,0x7fb00000cf8b5,0x7f5a0058de6d5,0x7faaaaa0d2cd8,0x7fa00020e0dd8,0x7fa00020e0e58,0x7fa00020e0ed8]⟩,⟨111,112,63,64,0x34041b40202873,#[0x7fa00010e8c44,0x1c6,0x2c6,0x7d580008eb84a,0x7ee00020e8d18]⟩,⟨117,819,65,51,0x34041b40202876,#[0x17]⟩,⟨118,119,59,66,0x340400c021e80e,#[0xe1,0x161,0x1a1,0x221,0x7fb00020f4842,0x7fb00020f4942,0x7f3a0018f2423,0x7f560018124c3,0x7fa2aa90cac24,0x7fd0000829046,0x7f400008f90c6,0x7fd0000837146,0x7fd00008d51c6,0x7fd00008372c6,0x7fa00000d502d,0x7f100000f904d,0x7f100000f914d,0x7f700030f482e,0x7f8aaab0f484e,0x7f8aaab0f494e,0x7faaaa98f6dce,0x7faaaa98f6ece,0x7fcaaaa016ef8]⟩,⟨120,121,67,68,0x34041fc021e87d,#[0x1c2,0x2c2,0x7faaaa90d2cc4,0x7fa00010fcd04,0x7faaaa90f6dc4,0x7fa00010fce04,0x7fa00010fce44,0x7f6000090182a,0x7fb000081b8ca,0x7e700009019ca,0x7fb000081ba4a,0x7fb0000101835,0x55,0x1d5,0x2d5,0x7faaaaa0d2cd8,0x7fa00020fcd18,0x7faaaaa0f6dd8,0x7fa00020fce58,0x7fa00020fced8]⟩,⟨123,124,59,69,0x340400c020280e,#[0x7fb00021029c2,0x7fa00009071c6,0x7f400009072c6,0x7f6000090982a,0x7f380009098ca,0x7f100001071cd,0x7f100001072cd,0x3fe555581847faaaa9904c4e,0x3fe555581847faaaa9904d4e,0x7f8aaab1029ce,0x7f8aaab102ace]⟩,⟨124,125,59,69,0x340400c020280e,#[0x7fb000210c842,0x7e1800110ec24,0x7ee000110ec44,0x7e1800110eca4,0x7ee000110ecc4,0x7ee000110ed44,0x3fd8000067c7f4200590a4b5,0x7ea000210ec58,0x7e4000210ecb8,0x7ee000210ecd8,0x7f6000210ed18,0x7ee000210ed58]⟩,⟨126,127,70,62,0x340400c020280e,#[0x7f70002110902,0x7f60001112d04,0x7f40000915246,0x7f38000917a4a,0x7f60002112dd8]⟩,⟨129,130,71,72,0x3404174020288c,#[0x7f5a0031184c1,0xe1,0x161,0x1a1,0x221,0x7fd00020348c2,0x142,0x7fd00020d0a42,0x2c2,0x7fa0001112dc4,0x7faaaa9104e04,0x7f100008bb106,0x146,0x7d5800091baca,0x7f4200590a555,0x7d5800011bad5,0x7faaaaa104e18,0x7fa0002112e58]⟩,⟨134,820,65,51,0x3404174020288e,#[0x17]⟩,⟨135,136,73,74,0x340400c020280e,#[0x7f7200311e4e1,0x7f4200311e561,0x7f5200311e621,0x7fa0000921046,0x7f400009210c6,0x7e20000921146,0x7e80000921206,0x7ed200591e555]⟩,⟨139,140,75,76,0x340400c0202891,#[0x7fd0002034942,0x7fd0002034ac2,0x7d580009259ca,0x7f120059226d5]⟩,⟨140,141,75,76,0x340400c0202891,#[0x7d5800092784a]⟩,⟨143,821,77,78,0x340400c9502894,#[0x17]⟩,⟨145,146,71,79,0x34042600202897,#[0x7f3a00312e4c1,0xe1,0x161,0x1a1,0x7f1a00312e601,0x221,0x7f5a00312e641,0x7fd00020348c2,0x7fd00020d0a42,0x2c2,0x7fa0001112dc4,0x7faaaa9104e04,0x46,0x7f100009310c6,0x7d90000931206,0x7d580009339ca,0x7f3a00592e455,0x7d580001339d5,0x7f1a00592e6d5,0x7faaaaa104e18,0x7fa0002112e58]⟩,⟨147,148,70,80,0x340426c022680e,#[0xe1,0x161,0x1a1,0x221,0x142,0x2c2,0x7f4a001820423,0xc3,0x7faaaa9104d04,0x7faaaa9104e04,0x46,0x146,0x7fa0000907246,0x7fb000081ba4a,0x7fa00000d502d,0x7f6200590a435,0x7f4200590a555,0x7faaaaa104dd8,0x7faaaaa104e18]⟩,⟨149,150,81,82,0x340400c020289c,#[0xe1,0x161,0x1a1,0x221,0x42,0x142,0x1c2,0x7ed8001938423,0x7ef00019384c3,0x7fb8001004c24,0x7fb8001004ca4,0x7fb8001004ea4,0x7fd0000829046,0x7fd00008370c6,0x7fd0000837146,0x7fd00008cd206,0x7fd0000829246,0x7fb000093b84a,0x7fb000081b8ca,0x7fb000081b90a,0x7fb000081ba4a,0x7fd000001f04d,0x7fd000001f14d,0x7fd000001f1cd,0x7fe155300284e,0x7fe155300294e,0x7fe15530029ce,0x7f6000013b855,0x7fb00000cf8b5,0x7fb0000039ab5,0xb8,0x2b8,0x2f8]⟩,⟨152,153,83,84,0x340400c020289c,#[0x7f2000493c6ad,0x7de000193ec2e,0x7ea000193ecae,0x7f1800593c555,0x7f6000213ecd8,0x7f6000213ed18,0x7fa000213ed58,0x7fa000213edd8]⟩,⟨153,154,85,86,0x340400c020289c,#[0x7e700009459ca,0x7fa0001143034,0x7fb0003940ab4,0x7fb0003940af4]⟩,⟨156,822,87,88,0x340400c02290a3,#[0x17]⟩,⟨159,823,81,89,0x340400c02028a5,#[0x17]⟩,⟨161,162,8,9,0x340400c020280e,#[0x7f2a00194e603,0x7ef200194e6a3,0x7f38000839a0a,0x7f60000839aaa]⟩,⟨163,164,10,11,0x340400c02028a9,#[0x7f7a0031524e1,0x7f7a003152561,0x7f6a0031525a1,0x7f6a003152621,0x7ef2001952423,0x7f2a0019524c3,0x7fa000083f2c6,0x3fad0024a927fd000001f14d,0x3fbd0024a727fa000003f2ad,0x3fe555581847faaaa983cece,0x7e0a00015266f,0x7f60000041955]⟩,⟨164,165,10,11,0x340400c02028a9,#[0x7fa0000955046]⟩,⟨166,167,12,13,0x340400c02028a9,#[0x7fcaaaa156842,0x7f3800084790a]⟩,⟨169,170,14,15,0x340400c02028a9,#[0x7f70002158902,0x7fa000095b146,0x7f6000084faea,0x7e5000015b04d,0x7e8000015b0ad,0x3fbd0024a727fa000015b2ed,0x7f4aaab15884e,0x7f700031588ae,0x7f8aaab15894e]⟩,⟨170,171,14,15,0x340400c02028a9,#[0x7f78001052e64,0x7f4000085f0c6,0x7f1a00595c675,0x7f1200595c6d5,0x7f0200595c6f5,0x7f78002052e78,0x7f78002052ef8]⟩,⟨172,173,90,91,0x340400c02028a9,#[0x7bf000095f84a,0x7ba000095f8aa,0x7cb800095f8ca,0x7d5800095f94a]⟩,⟨175,176,92,93,0x340400c02028a9,#[0x7f38000963a4a,0x7e20000963a6a,0x7f60002160ed8]⟩,⟨177,178,94,95,0x340400c02028a9,#[0x7e80000863106,0x7f40000863246]⟩,⟨181,182,96,97,0x340400c022c8a9,#[0x7f9800103cca4]⟩,⟨183,184,98,99,0x340400c022c8b3,#[0x7f32003166501,0x7f32003166641,0x7fb00021588c2,0x142,0x7fb0002158a42,0x7fa000105ccc4,0x7fa0002052e58]⟩,⟨186,187,100,101,0x340400c02028b4,#[0x7f1a003168601,0x7fd0002150ac2,0x7e7000096daca,0x7f3a0049686cd,0x7f6000216acd8,0x7ee000216ad18,0x7f6000216ae58]⟩,⟨193,824,102,103,0x2e00400cb7028b4,#[0x17]⟩,⟨195,196,24,25,0x340400c02028a9,#[0x7f38000873a6a,0x7e8000017502d,0x7f1000017504d,0x7f7000317282e,0x7f8aaab17284e]⟩,⟨196,197,24,25,0x340400c02028a9,#[0x7f18001076e64,0x7f1a005976675,0x7f0a0059766d5,0x7efa0059766f5,0x7f40002076e78,0x7f78002076ef8]⟩,⟨198,199,24,25,0x340400c02028a9,#[0x7a6000087f82a,0x7ad800087f84a,0x7cb800087f8ca]⟩,⟨202,203,104,105,0x340400c02028bc,#[0x7fd0002150ac2,0x7fa00009750c6,0x7fa0000975206,0x7fa0000975246,0x7fa000017526d,0x3fb50024bc27fd000001f2cd,0x7f6000217acd8,0x7ee000217ad18,0x7f6000217ae58]⟩,⟨206,825,28,29,0x1080400cbf028be,#[0x17]⟩,⟨208,209,106,105,0x340400cc0028a9,#[0x7f7a003152501,0x7f7a00314e601,0x7f7a003152641,0x7fd00021508c2,0x7fd0002150902,0x7fd0002156a42,0x2c2,0x7fd00008370c6,0x7fa0000975206,0x7fd0000829246,0x7fb000081ba4a,0x7f60000983aea,0x7fa000017526d,0x2cd,0x7f7a00494e6ed,0x7fd0003172aee,0x7f18002180cd8,0x7f18002180d18]⟩,⟨210,211,14,30,0x340400c02028c2,#[0x7f8aaaa186902,0x7fd0002150942,0x7fd0002150ac2,0x7f98001044c24,0x7fa2aa9026ca4,0x7fa00009890c6,0x7fa0000989106,0x7fa0000989246,0x7f3800088d8aa,0x7e7000088d94a,0x7fa00001890ad,0x7f100001892cd,0x7e800001892ed,0x7f8aaab18684e,0x7f70003186aee,0x7fcaaaa016cb8,0x7fcaaaa016ef8]⟩,⟨212,213,31,32,0x340400c02028c2,#[0x7f2aaa918ac44,0x7f2aaa918acc4,0x7ee000118ad44,0x3ff0aa980147faaaa998ad4e,0x3fad002cc227fb000008d8b5,0x7f2aaaa18acd8,0x7ee000218ad58]⟩,⟨214,215,107,108,0x340400c02028c2,#[0x7fa000218ae18]⟩,⟨218,826,109,110,0x324043200231cc6,#[0x17]⟩,⟨223,224,111,112,0x340400c02328c2,#[0x7faaaa918ad04,0xca,0x24a,0x4d,0x55,0x2d5,0x258,0x7fa0002196ed8]⟩,⟨226,227,14,41,0x340400c02028a9,#[0x7f600008a982a,0x3fbd0024a927fa000019b02d,0x7e8000019b26d,0x7e5000019b2cd,0x3fe555581847faaaa98a4c4e,0x3fe555581847faaaa98a4d4e,0x7f70003198a6e]⟩,⟨227,228,42,43,0x340400c02028ce,#[0x7fd0002150942,0x7fd0002150ac2,0x7e7800119ec24,0x7ee000119ec44,0x7fa2aa9026ca4,0x7f4000119ecc4,0x7f4000119ed44,0x7fa000099b246,0x7ea000219ec58,0x7fcaaaa016cb8,0x7f1800219ecd8,0x7f6000219ed18,0x7f1800219ed58]⟩,⟨228,229,113,114,0x340400c02028ce,#[0x7fa000219ee18,0x7fcaaaa016e78]⟩,⟨230,231,115,116,0x340400c02028ce,#[0x7f700021a0902,0x7f600011a2d04,0x7fa00021a2e58]⟩,⟨232,233,117,118,0x340400c02028ce,#[0x7f600011a4e04,0x7e7000086d84a,0x7f3800006d855]⟩,⟨234,235,119,120,0x340417402028ce,#[0x7f5a0031a6501,0x7f5a00319c601,0x7f5a0031a6641,0x7fd00021508c2,0x7fd0002156a42,0x7f520019524a3,0x7fb8001004e64,0x7f100008bb106,0x7fb000081b8ca,0x7fb000084194a,0x7fb000081ba4a,0x7f5a00599c4b5]⟩,⟨238,827,121,101,0x35c0435802354d4,#[0x17]⟩,⟨239,240,53,54,0x340400c02028d8,#[0x7f280031b0501,0x7f280031b0601,0x42,0x7fd00021508c2,0x7fd0002150902,0x142,0x7f100019b04a3,0x143,0x7fb8001004c24,0x7fb8001004ca4,0x7fb8001004e64,0x7fb8001004ea4,0x7fd00008370c6,0x146,0x7fd0000829246,0x7fb00008c984a,0x7fb000081b8ca,0x7fb000081b90a,0x7fb000084194a,0x7fb000081ba4a,0x4d,0x7fc00018c6c2e,0x4e,0x14e,0x7fd000103f2b4,0x55,0x7f280059b04b5,0x7fb0000039ab5,0x7f280059b06f5,0xb8,0x278,0x2b8,0x2f8]⟩,⟨241,242,55,56,0x340400c020280e,#[0x7f600008cf8aa]⟩,⟨243,244,57,58,0x340400c020280e,#[0x7f380008d790a]⟩,⟨246,247,59,60,0x34041b4020280e,#[0xe1,0x161,0x1a1,0x221,0x42,0x7fb00021b48c2,0x7f8aaaa1b4902,0x142,0x1c2,0x2c2,0x7f560018124c3,0x7fb8001004ca4,0x7f400008db046,0x7f400008db146,0x7f600008ddaea,0x7f100000db04d,0x7e800000db0ad,0x7f100000db14d,0x3fbd0024a727fa00000db2ed,0x7fcaaab03084e,0x7f700031b48ae,0x7fcaaab03094e,0x7fcaaab0309ce,0x7fcaaab030ace,0x3fbd002ca727fb00000ddaf5,0xb8,0x2f8]⟩,⟨248,249,61,62,0x34041b4020280e,#[0x7f5a0031b6641,0x7fb00021b8a42,0x7faaaa90d2cc4,0x7fa00010e0dc4,0x7fa00010e0e04,0x7fa00010e0e44,0x7f100008e30c6,0x7f380008e58ca,0x3fc1002ca727fb00000cf8b5,0x7f5a0059b65d5,0x7f3a0059b66d5,0x7faaaaa0d2cd8,0x7fa00020e0dd8,0x7fa00020e0e58,0x7fa00020e0ed8]⟩,⟨252,253,122,123,0x34041b402028dd,#[0x7fa00010e8c44,0x4a,0x14a,0x24a,0x7ee00020e8d18]⟩,⟨262,263,65,51,0x34041b402028dd,#[0x7d580008f19ca,0x7f100000ef1cd,0x7f5a0049bc6cd]⟩,⟨264,265,59,66,0x340400c0237c0e,#[0xe1,0x161,0x1a1,0x221,0x7fb00021be842,0x7fb00021be942,0x7f560018124c3,0x7fa2aa90cac24,0x7fd0000829046,0x7f400008f90c6,0x7fd0000837146,0x7fd00008d51c6,0x7fd00008372c6,0x7fa00000d502d,0x7f100000f904d,0x7f100000f914d,0x3fbd0024a727fd000001f2cd,0x7f700031be82e,0x7f8aaab1be84e,0x7f8aaab1be94e,0x7faaaa98f6dce,0x7faaaa98f6ece,0x7fcaaaa016ef8]⟩,⟨267,268,124,125,0x34043840237c0e,#[0x7f7a00314e601,0x7f620031c0641,0x2c2,0x7f4a001820423,0x7faaaa90d2cc4,0x7fa0001060e04,0x7fa0001060e44,0x7f100009c3106,0x2a,0x7fb000081b8ca,0x7d580009c594a,0x7fb000081ba4a,0x7fb00001c5835,0x7f380001c5955,0x7f7a00594e6d5,0x7faaaaa0d2cd8,0x7fa0002060e58,0x7fa0002060ed8]⟩,⟨270,271,59,69,0x340400c020280e,#[0x7fb00021c69c2,0x7fa00009071c6,0x7f400009072c6,0x7f6000090982a,0x7f380009098ca,0x7f100001071cd,0x7f100001072cd,0x3fe555581847faaaa9904c4e,0x3fe555581847faaaa9904d4e,0x7f8aaab1c69ce,0x7f8aaab1c6ace]⟩,⟨271,272,59,69,0x340400c020280e,#[0x7fb00021ca842,0x7e1800110ec24,0x7ee000110ec44,0x7e1800110eca4,0x7ee000110ecc4,0x7ee000110ed44,0x7ea000210ec58,0x7e4000210ecb8,0x7ee000210ecd8,0x7f6000210ed18,0x7ee000210ed58]⟩,⟨273,274,70,62,0x340400c020280e,#[0x7f700021cc902,0x7f60001112d04,0x7f40000915246,0x7f60002112dd8]⟩,⟨275,276,124,126,0x3404174020280e,#[0xe1,0x161,0x1a1,0x221,0x7fb00021cc8c2,0x142,0x7fb00021cca42,0x2c2,0x7f560018124c3,0x7fa0001112dc4,0x7faaaa9104e04,0x7f100008bb106,0x7e700009cfaca,0x3fd8000067c7f620059c84b5,0x7d580001cfad5,0x7faaaaa104e18,0x7fa0002112e58]⟩,⟨285,828,65,51,0x340417402028e8,#[0x17]⟩,⟨286,287,73,74,0x340400c020280e,#[0x7f520031d2561,0x7f720031d25a1,0x7f420031d2621,0x7fa0000921046,0x7f400009210c6,0x7e20000921146,0x7e80000921206,0x7f38000917a4a,0x7f120059d2555]⟩,⟨290,291,75,76,0x340400c02028ea,#[0x7fd0002150942,0x7fd0002150ac2,0x7d580009259ca,0x7f120059d46d5]⟩,⟨291,292,75,76,0x340400c02028ea,#[0x7d5800092784a]⟩,⟨294,295,77,78,0x340400c95028eb,#[0x7f120031d64c1,0xe1,0x7f320031d2601,0x7fd00021508c2,0x7fd00021b2a42,0xc3,0x7d5800092d94a,0x7f6000212ae18,0x7ee000212ae58]⟩,⟨297,298,124,127,0x340426002028ec,#[0x7f5a0031d84c1,0xe1,0x161,0x1a1,0x7f1a0031d8601,0x221,0x7f5a0031d8641,0x7fd00021508c2,0x7fd00021b2a42,0x2c2,0xc3,0x7fa0001112dc4,0x7faaaa9104e04,0x46,0x7f100009310c6,0x7d90000931206,0x7fb00009db9ca,0x7fb000081ba4a,0x7f5a0059d8455,0x7f020059d84b5,0x7d580001db9d5,0x7f1a0059d86d5,0x7faaaaa104e18,0x7fa0002112e58]⟩,⟨299,300,70,80,0x340426c023bc0e,#[0xe1,0x161,0x1a1,0x7f720031dc601,0x221,0x142,0x2c2,0x7f4a001820423,0xc3,0x7faaaa9104d04,0x7faaaa9104e04,0x46,0x146,0x7fa0000907246,0x7fb000081ba4a,0x7fa00000d502d,0x7f7a00494e54d,0x7fb0000109835,0x7f720059c8555,0x7f720059dc6d5,0x7faaaaa104dd8,0x7faaaaa104e18]⟩,⟨301,302,81,82,0x340400c02028f0,#[0xe1,0x161,0x1a1,0x221,0x42,0x142,0x1c2,0x7ed80019e0423,0x7ef00019e04c3,0x7fb8001004c24,0x7fb8001004ca4,0x7fb8001004ea4,0x7fd0000829046,0x7fd00008370c6,0x7fd0000837146,0x7fd00008cd206,0x7fd0000829246,0x7fb000093b84a,0x7fb000081b8ca,0x7fb000081b90a,0x7fb000081ba4a,0x7fd000001f04d,0x7fd000001f14d,0x7fd000001f1cd,0x7fe155300284e,0x7fe155300294e,0x7fe15530029ce,0x7f6000013b855,0x7fb00000cf8b5,0x7fb0000039ab5,0x7f280059e06f5,0xb8,0x2b8,0x2f8]⟩,⟨304,305,83,84,0x340400c02028f0,#[0x7e200009e582a,0x7f280049e26ad,0x7f280049e26ed,0x7de000193ec2e,0x7ea000193ecae,0x7f6000213ecd8,0x7f6000213ed18,0x7fa000213ed58,0x7fa000213edd8]⟩,⟨305,306,128,129,0x340400c02028f0,#[0x7e200011e9034,0x7e800011e90b4,0x7fb00039e6ab4,0x7fb00039e6af4]⟩,⟨309,829,81,89,0x340400c02028f5,#[0x17]⟩,⟨310,311,130,131,0x34f900cf83dcf6,#[0xe1,0x161,0x1a1,0x221,0x42,0x142,0x1c2,0x2c2,0x7f4a001820423,0xc3,0x203,0x7f4a0018126a3,0x24,0x64,0xa4,0x124,0x1e4,0x264,0x2a4,0x45,0x145,0x1c5,0x2c5,0x46,0x146,0x1c6,0x2c6,0x7f445509ec5e7,0x7f99000819448,0x7f99000819548,0x7f990008195c8,0x7f990008196c8,0x2a,0x6a,0xaa,0x7fb000081b8ca,0x7fb000081b90a,0x12a,0x1ea,0x7fb000081ba0a,0x7fb000081ba4a,0x26a,0x2aa,0x2ea,0x7fd000001f04d,0x7fd000001f14d,0x7fd000001f1cd,0x7fd000001f2cd,0x4e,0x14e,0x1ce,0x2ce,0x7f445501ec5ef,0x7f500000206cf,0x54,0x154,0x1d4,0x2d4,0x7fa2aaa1f0c58,0x78,0xb8,0x7fad5521f0cd8,0x7fad5521f0d18,0x138,0x7fa2aaa1f0d58,0x7fa2aaa1f0dd8,0x1f8,0x7fad5521f0e18,0x7fad5521f0e58,0x278,0x2b8,0x7fa2aaa1f0ed8,0x2f8]⟩,⟨313,314,6,132,0x340400c02028fa,#[0xe1,0x161,0x1a1,0x221,0x7f0a0019f4423,0x7f320019f44c3,0x7f320019f4603,0x7fa2aa91f8c64,0x7fa2aa91f8ca4,0x7fa2aa91f8d24,0x7f700011f6825,0x7fb6aa91f6845,0x7ef00011f68a5,0x7eb6aa91f6945,0x7fb6aa91f69c5,0x7e700011f69e5,0x7f700011f6a65,0x7eb6aa91f6ac5,0x7ef00011f6ae5,0x7fd00009fb1c6,0x7e500009fd428,0x7f400009fd448,0x7cd00009fd4a8,0x7c400009fd548,0x7f400009fd5c8,0x7b500009fd5e8,0x7e500009fd668,0x7c400009fd6c8,0x7cd00009fd6e8,0x7f600009ff86a,0x7f100001f45cf,0x7fd000101f054,0x7fd000101f154,0x7fd000101f1d4,0x7fd000101f2d4,0x7fcaaaa016c78,0x7fcaaaa016cb8,0x7fcaaaa016d38,0x7fcaaaa016df8,0x7fcaaaa016e78,0x7fcaaaa016ef8]⟩,⟨315,316,6,132,0x340400c02028fa,#[0x7f98001200c24,0x7fa2aa9200de4,0x7fa2aa9200e64,0x7faaaa9a00c4e,0x7faaaa9a00d4e,0x7faaaa9a00dce,0x7faaaa9a00ece]⟩,⟨319,320,8,133,0x340400c02028fa,#[0x7fd0002204942,0x7fd00022049c2,0x7fd0002204ac2,0x7fd0000a07146,0x7fd0000a072c6,0x7f60000a099ea,0x7f38000a09a0a,0x3fd8000104c7f42005a025f5]⟩,⟨320,321,8,133,0x340400c02028fa,#[0x7f38000a0b90a]⟩,⟨322,323,10,134,0x340400c0202906,#[0x7f2800320c601,0x42,0x7fd0002204902,0x7fd0002204a42,0x7f10001a0c4a3,0x7f10001a0c5e3,0x46,0x7fd00009fb0c6,0x7fd0000a07246,0x2a,0xaa,0x7fb000081b8ca,0x7fb0000a0f94a,0x7fb000081ba4a,0x26a,0x2ea,0x7fd000001f04d,0x7fd000001f14d,0x7fd000001f2cd,0x7f0a00020c5ef,0x7e0a00020c66f,0x7f28005a0c4b5,0x7f6000020f955,0x7f28005a0c6f5,0x7faaaaa200d18]⟩,⟨326,830,135,136,0x4200400c0202906,#[0x17]⟩,⟨327,328,55,137,0x340400c02028fa,#[0x7fb0002214842,0x7fd0000a17046,0x7d400002126cf]⟩,⟨329,330,57,58,0x340400c02028fa,#[0x7f60000a1f8aa,0x7fa000021d02d]⟩,⟨331,332,59,60,0x340444402028fa,#[0x7fd00022148c2,0x7fd0002204902,0x7fd0002204a42,0x7f4a0019f44a3,0x7fa000121ad44,0x7fa0001220e44,0x7fa0000a230c6,0x7fb000081b8ca,0x7fb000081ba4a,0x7f600008ddaea,0x7e5000022304d,0x7e800002230ad,0x7f1000022314d,0x7fa00002232ed,0x7fd00032188ae,0x7fb000021f8b5,0x7fb00000ddaf5,0x7faaaaa200d18,0x7fa0002220e58]⟩,⟨334,335,138,139,0x340400c02448fa,#[0x7fa0001226c44,0x7fa0001226d04,0x7fa0001226dc4,0x7fd00009fb0c6,0x7fd0000a1d206,0x7fd0000a07246,0x7e70000a299ca,0x7fd000001f04d,0x7fd000001f1cd,0x7fd000001f2cd,0x7f5000322482e,0x7f380002299d5,0x7faaaaa200d18,0x7fa0002226dd8,0x7fa0002226ed8]⟩,⟨336,337,59,69,0x340400c02028fa,#[0x7f40000a2d246,0x7f6000090982a,0x7f380009098ca,0x7f1000022d1cd,0x7e5000022d2cd]⟩,⟨337,338,59,69,0x340400c02028fa,#[0x3fd8000084c7f42005a2e435,0x7f22005a2e4b5,0x7f22005a2e555]⟩,⟨339,340,70,62,0x340400c02028fa,#[0x7f700020ae902,0x7f60001230c44,0x7d58000a339ca,0x7f38000a33a4a,0x7f60002230cd8,0x7f60002230d18]⟩,⟨341,342,140,126,0x340400c020291a,#[0x7ea20032344c1,0x7f22003234501,0x7eb2003234601,0x7fd00022148c2,0x7fd0002204a42,0x7efa001a344a3,0x7fa000122acc4,0x7fa0001230d04,0x7fa000121ad44,0x7fa0001230dc4,0x7fd00009fb0c6,0x7fd0000a1d206,0x7d5800092d94a,0x7fd000001f14d,0x7fa000222ad58,0x7fa0002230dd8,0x7fa0002230ed8]⟩,⟨343,344,141,142,0x340400c02028fa,#[0x7d58000a3784a,0x7d58000a37aca]⟩,⟨345,831,143,144,0x34043591d0291c,#[0x17]⟩,⟨347,348,145,146,0x340400c020291e,#[0x7f2200323c4c1,0x7ee200323c601,0x7f2200323c641,0x7fb00020ae8c2,0x7fb00020aea42,0x7fa000122acc4,0x7fa0001230d04,0x7fa000121ad44,0x7fa0001230dc4,0x7d58000a4194a,0x7f12004a3c4ad,0x7ee2004a3c54d,0x7fa000222ad58,0x7fa0002230dd8,0x7fa000223ee18]⟩,⟨352,353,81,147,0x340400c0202921,#[0x42,0x7ef8001a425e3,0x7fa0001244d04,0x7fa0001244d44,0x7fd0000a47046,0x7fd00009fb0c6,0x7fd0000a47206,0x7fd0000a07246,0x7fb0000a4984a,0x7f60000a498aa,0x7fb000081b8ca,0x7fb000081ba4a,0x7fa000024702d,0x7fd000001f04d,0x7fd000001f14d,0x7fd000001f1cd,0x7fa00002471ed,0x7fd0001247034,0x7fd00012471f4,0x7f60000249855,0x7fb00002498b5,0x7f28005a426f5,0x7faaaaa200d18]⟩,⟨356,832,148,149,0x340400c0249925,#[0x17]⟩,⟨358,359,8,133,0x340400c02028fa,#[0x7fd0002250942,0x7fd00022509c2,0x7fd0002250ac2,0x7fd0000a07146,0x7fd0000a072c6,0x7f60000a099ea,0x7f38000a09a0a,0x3fa900252727fd000001f14d,0x3fa900252727fd000001f2cd,0x3fd8000104c7f42005a4e5f5]⟩,⟨359,360,8,133,0x340400c02028fa,#[0x7f38000a0b90a]⟩,⟨361,362,10,134,0x340400c0202929,#[0x7f280032524c1,0x42,0x7fd0002250902,0x7fd0002250a42,0x7f10001a524a3,0x7f10001a525e3,0x46,0x7fd00009fb0c6,0x7fd0000a07246,0x2a,0xaa,0x7fb000081b8ca,0x7fb0000a0f94a,0x7fb000081ba4a,0x26a,0x2ea,0x7fd000001f04d,0x7f28004a5266d,0x7f18004a526ed,0x7f0a0002525ef,0x7e0a00025266f,0x7f28005a524b5,0x7f6000020f955,0x7f28005a52675,0x7f18005a526d5,0x7f18005a526f5,0x7faaaaa200d18]⟩,⟨365,833,135,136,0x4b00400d2b0292a,#[0x17]⟩,⟨366,367,55,137,0x340400c02028fa,#[0x7fb000225c842,0x7fa0000a5f046,0x7d4000025a6cf]⟩,⟨368,369,57,58,0x340400c02028fa,#[0x7f60000a1f8aa,0x7fa000026302d]⟩,⟨370,371,59,60,0x34044cc02028fa,#[0x7f5200324e601,0x7fd000225c8c2,0x7fd0002250902,0x7fd0002250a42,0x7f4a0019f44a3,0x7fa000121ad44,0x7fa0001220e44,0x7fa0000a670c6,0x7fa0000a67106,0x7fa0000a67246,0x7fb000081b8ca,0x7fb000081ba4a,0x7f600008ddaea,0x7e5000026704d,0x7e800002670ad,0x7fa00002672ed,0x7fd00032608ae,0x7fb000021f8b5,0x7f52005a4e555,0x7f52005a4e6d5,0x7f52005a4e6f5,0x7faaaaa200d18,0x7fa0002220e58]⟩,⟨373,374,138,139,0x340400c024d0fa,#[0x7fa0001226c44,0x7fa0001226d04,0x7fa0001226dc4,0x7fd00009fb0c6,0x7fd0000a63206,0x7fd0000a07246,0x7e70000a299ca,0x7fd000001f04d,0x7fd000001f1cd,0x7f5000326882e,0x7f380002299d5,0x7f42005a646f5,0x7faaaaa200d18,0x7fa0002226dd8,0x7fa0002226ed8]⟩,⟨375,376,59,69,0x340400c02028fa,#[0x7f40000a6b246,0x7f6000090982a,0x7f380009098ca,0x7f1000026b1cd]⟩,⟨376,377,59,69,0x340400c02028fa,#[0x3fd800010fc7f42005a6c4b5]⟩,⟨378,379,70,62,0x340400c02028fa,#[0x7f700021a0902,0x7f60001230c44,0x7f38000917a4a,0x7f60002230cd8,0x7f60002230d18]⟩,⟨381,834,71,72,0x34043580202937,#[0x17]⟩,⟨383,384,150,79,0x340400c02028fa,#[0x7f12003270601,0x7f40000a730c6,0x7e80000a73206,0x7d580009339ca,0x7d580001339d5,0x7f12005a706d5]⟩,⟨387,388,151,152,0x340400c020293a,#[0x7ef20032744c1,0x7fb00021a08c2,0x7fb00021a0a42,0x7fa000122acc4,0x7fa0001230dc4,0x7fa0002230dd8,0x7fa0002276e18]⟩,⟨391,835,153,154,0x4f404358023553c,#[0x17]⟩,⟨395,396,81,147,0x340400c020293e,#[0x42,0x7ef8001a7c5e3,0x7fa0001244d04,0x7fa0001244d44,0x7fd0000a7f046,0x7fd00009fb0c6,0x7fd0000a7f206,0x7fd0000a07246,0x7fb0000a4984a,0x7f60000a498aa,0x7fb000081b8ca,0x7fb000081ba4a,0x7fa000027f02d,0x7fd000001f04d,0x7fd000001f1cd,0x7fa000027f1ed,0x7f18004a7c6ed,0x7fd000127f034,0x7fd000127f1f4,0x7f60000249855,0x7fb00002498b5,0x7f18005a7c6f5,0x7faaaaa200d18]⟩,⟨399,836,155,156,0x5080400c0250540,#[0x17]⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def rr (i : ℕ) : RCode := rData[i]?.getD default
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def decodeR (r : RCode) : Round :=
  ⟨vector r.u,vector r.v,Array.ofFn (fun g : G=>field r.g (10*g.val) 1024),r.xs.toList.map decodeEdge⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private structure SCode where
  a : ℕ
  b : ℕ
  xs : Array ℕ
  deriving Inhabited
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def sData : Array SCode := #[⟨0,1,#[0x5c00,0x3300,0x5c01,0x5c02,0x5c03,0x5c04,0x6304,0x5c05,0x5c06,0x5c07,0x3f07,0x5c08,0x5c09,0x5c0a,0x5c0b,0xc,0x430c,0x5c0d,0x5c0e,0x1c0f,0x10,0x4b10,0x5c11,0x12,0x5b12,0x5c13,0x5c14,0x5c15,0x16,0x1018]⟩,⟨1,2,#[0x32e0,0x2c,0x42ec,0x1c2f,0x30,0x4af0,0x32,0x36,0x1038]⟩,⟨2,3,#[0x32c0,0x42cc,0x3050,0x3052,0x3056]⟩,⟨3,4,#[0x32a0,0x4072,0x4076]⟩,⟨4,5,#[0x4896]⟩,⟨6,7,#[0x3240,0x62e4,0x3ee7,0xcc,0x424c,0x1c6f,0xd0,0x4a50,0x2f11,0xd2,0x5a52,0x2f13,0xd6]⟩,⟨7,8,#[0x3220,0x422c,0x30f0,0x4a30,0x30f2,0x30f6]⟩,⟨8,9,#[0x3200,0x420c,0x4112,0x4116]⟩,⟨9,10,#[0x31a0,0x4976]⟩,⟨13,14,#[0x3ec7,0x1d2f]⟩,⟨15,16,#[0xb431,0xb471,0xb4b1,0xb531,0xb671,0xb6b1,0xb6f1]⟩,⟨20,21,#[0x2124,0x2127,0x212d,0x212e,0x2134,0x2135,0x2138]⟩,⟨21,22,#[0x1dcf]⟩,⟨28,29,#[0x1058]⟩,⟨31,32,#[0x62c4]⟩,⟨33,34,#[0xc2cd]⟩,⟨38,39,#[0x1a01,0x1a02,0x1a04,0x1a10,0x1a12,0x1a16,0x1a18]⟩,⟨39,40,#[0x41ac]⟩,⟨40,41,#[0x3180]⟩,⟨43,44,#[0x6244]⟩,⟨46,47,#[0xd42,0xd44,0xd46,0xd4a,0xd4d,0xd4e,0xd58]⟩,⟨49,50,#[0x1900,0x1901,0x1902,0x1904,0x62c4,0x190c,0xb2ee,0x1910,0x1918]⟩,⟨50,51,#[0x4172]⟩,⟨51,52,#[0x4996]⟩,⟨53,54,#[0x36ea,0x6855,0x1058]⟩,⟨54,55,#[0x6cc4,0x6e04]⟩,⟨58,59,#[0x1118]⟩,⟨62,63,#[0x1a02,0x1a10,0x1a12,0x1a16]⟩,⟨63,64,#[0x41ac]⟩,⟨64,65,#[0x3180]⟩,⟨68,69,#[0x7ce0,0x500,0x7d60,0x7d80,0x62c4,0xd46,0xa06,0x50c,0x510,0xa10,0xa12,0xa16,0x1258]⟩,⟨70,71,#[0x62c4]⟩,⟨72,73,#[0x1058]⟩,⟨74,75,#[0x68ae]⟩,⟨76,77,#[0x62ca,0xb055,0x62d5]⟩,⟨78,79,#[0x1241,0x1242,0x1256]⟩,⟨79,80,#[0x5a32]⟩,⟨80,81,#[0x4a10,0xa996,0xa9b6,0xaa16]⟩,⟨81,82,#[0x41ac]⟩,⟨82,83,#[0x3180]⟩,⟨86,87,#[0x6cc6,0x6d06,0xd46,0x6e06,0xd4a]⟩,⟨87,88,#[0x28c0,0x28c1,0x28c2]⟩,⟨88,89,#[0xa01,0xec,0xa12]⟩,⟨89,90,#[0x500,0x8160,0x50c,0x510,0x49b0]⟩,⟨90,91,#[0x418c,0x3170,0x3172,0x9992]⟩,⟨92,93,#[0x6cc6,0x6d06,0x6e06,0xcaa]⟩,⟨93,94,#[0x28c0,0x28c1,0x28c2]⟩,⟨94,95,#[0xa01,0xec,0xa12]⟩,⟨95,96,#[0x500,0x8160,0x50c,0x510,0x49b0]⟩,⟨96,97,#[0x418c,0x3170,0x3172,0x9992]⟩,⟨104,105,#[0x1058]⟩,⟨106,107,#[0x62c4,0x3aed,0x3af5]⟩,⟨108,109,#[0xa01,0x7943,0xa06,0xa10,0xa12,0xa16,0xa18]⟩,⟨109,110,#[0x6144,0x41ac]⟩,⟨110,111,#[0x3180]⟩,⟨112,113,#[0x1100,0x1101,0x1106,0x614a,0x110c,0x1110,0x6155,0x6dd5]⟩,⟨113,114,#[0x1a41,0x4172,0x1a56]⟩,⟨114,115,#[0x4c0,0x5a32,0x4996]⟩,⟨115,116,#[0xec,0x49b0,0xa9b6]⟩,⟨116,117,#[0x8160,0x418c,0x3170,0x9992]⟩,⟨119,120,#[0xd44,0x62c4,0xd4a,0x3aea,0x3aed,0xd55,0x3af5,0x1058,0xd58]⟩,⟨122,123,#[0x62c4]⟩,⟨128,129,#[0x78c3,0x7943]⟩,⟨130,131,#[0xa01,0x1241,0xa06,0x55ca,0xa10,0xa12,0xa16,0x1256]⟩,⟨131,132,#[0x18c0,0x500,0x50c,0x41ac,0x510,0x5a32]⟩,⟨132,133,#[0x3180,0xec,0x49b0,0x4172,0xa996,0xa9b6]⟩,⟨133,134,#[0x8160,0x418c,0x3170,0x9992]⟩,⟨136,137,#[0x1900,0x1901,0x190c,0x1910]⟩,⟨137,138,#[0x4172]⟩,⟨138,139,#[0x4996]⟩,⟨141,142,#[0x6dd5]⟩,⟨142,143,#[0x9e04,0x9e44]⟩,⟨144,145,#[0x78c3]⟩,⟨150,151,#[0x6244,0x1058]⟩,⟨151,152,#[0x6cc4,0x6d04,0x6d44,0x6dc4,0x6e04]⟩,⟨154,155,#[0x50a3,0x50ad,0xbaee]⟩,⟨155,156,#[0xd4a]⟩,⟨157,158,#[0x1e6f]⟩,⟨158,159,#[0x3ec2,0x3ec4,0x3ec6,0x3eca,0x3ecd,0x3ece,0x3ed5,0x3ed8]⟩,⟨160,161,#[0x2064,0x206a,0x206d,0x206e,0x1dcf,0x2074,0x2075,0x2078]⟩,⟨168,169,#[0x1058]⟩,⟨171,172,#[0x62c4,0xc26e]⟩,⟨174,175,#[0x10b8]⟩,⟨176,177,#[0x2ac2,0x6244,0x2acd]⟩,⟨178,179,#[0x1a01,0x1a02,0x1a04,0x1a10,0x1a12,0x1a16,0x1a18]⟩,⟨179,180,#[0x41ac]⟩,⟨180,181,#[0x3180]⟩,⟨182,183,#[0x7943,0x10d8]⟩,⟨185,186,#[0xd42,0x6cc4,0x6d04,0xd44,0x6e04,0x6e44,0xd58]⟩,⟨187,188,#[0x366a,0xbe18]⟩,⟨188,189,#[0x2a41,0x2a42,0x2a46,0x2a56]⟩,⟨189,190,#[0x5a32]⟩,⟨190,191,#[0x4a10,0xa996,0xa9b6,0xaa16]⟩,⟨191,192,#[0x41ac]⟩,⟨192,193,#[0x3180]⟩,⟨194,195,#[0xd42,0xd44,0xd46,0xd4a,0xd4e,0xd58]⟩,⟨197,198,#[0x62c4]⟩,⟨200,201,#[0x1058]⟩,⟨201,202,#[0x6cc4,0x6d04,0x6e04,0x6e44]⟩,⟨203,204,#[0x1900,0x1901,0x1902,0x36ea,0x190c,0x36ee,0x1910]⟩,⟨204,205,#[0x4172]⟩,⟨205,206,#[0x4996]⟩,⟨207,208,#[0x68c4,0x6904,0x6a04,0x6a44]⟩,⟨211,212,#[0x62c4,0x1058]⟩,⟨213,214,#[0x1118]⟩,⟨216,217,#[0x7943,0x344a,0x3455]⟩,⟨217,218,#[0x8e06]⟩,⟨219,220,#[0xd46]⟩,⟨220,221,#[0x1a01,0x1a02,0x1a04,0x1a10,0x1a12,0x1a16]⟩,⟨221,222,#[0x41ac]⟩,⟨222,223,#[0x3180]⟩,⟨225,226,#[0x62c4]⟩,⟨231,232,#[0x62ca,0x62d5]⟩,⟨233,234,#[0x6cad]⟩,⟨235,236,#[0x4c0,0x4c6,0xd46,0xa06,0x566a,0xa10,0xa12,0xa16,0x1256]⟩,⟨237,238,#[0xd46,0x344a,0xd4a,0x3455,0x6a75,0x6ad5]⟩,⟨245,246,#[0x1058]⟩,⟨247,248,#[0x62c4]⟩,⟨249,250,#[0xa01,0x7943,0xa06,0xa10,0xa12,0xa16,0xa18]⟩,⟨250,251,#[0x6144,0x41ac]⟩,⟨251,252,#[0x3180]⟩,⟨253,254,#[0x1100,0x1101,0x1106,0x110c,0x1110,0x6155]⟩,⟨254,255,#[0x4c0,0x4172]⟩,⟨255,256,#[0xec,0x4996]⟩,⟨256,257,#[0x8160,0x3170]⟩,⟨257,258,#[0x918c,0x4192]⟩,⟨258,259,#[0x95b0,0x49b6]⟩,⟨259,260,#[0x9a32]⟩,⟨260,261,#[0xaa56]⟩,⟨261,262,#[0xadc6,0xaec6]⟩,⟨265,266,#[0x62c4,0x3aea,0x3aed,0x3af5,0x1058]⟩,⟨266,267,#[0x35c2,0x35c4,0x35ca,0x35d5,0x35d8]⟩,⟨269,270,#[0x62c4]⟩,⟨276,277,#[0xa01,0x1241,0x7943,0xa06,0x124a,0xa10,0xa12,0xa16,0x1256]⟩,⟨277,278,#[0x41ac,0x5a32]⟩,⟨278,279,#[0x3180,0x49b0,0xa996,0xa9b6]⟩,⟨279,280,#[0x418c,0x9972,0x9992]⟩,⟨280,281,#[0x3160,0x9510,0x9570]⟩,⟨281,282,#[0x90ec,0x910c]⟩,⟨282,283,#[0x80c0,0x8100]⟩,⟨283,284,#[0x84c1]⟩,⟨284,285,#[0x7d46]⟩,⟨287,288,#[0x1900,0x1901,0x190c,0x1910]⟩,⟨288,289,#[0x4172]⟩,⟨289,290,#[0x4996]⟩,⟨292,293,#[0x6dd5]⟩,⟨293,294,#[0x9e04,0x9e44]⟩,⟨295,296,#[0x7ce0,0x7d60,0x7d80,0x62ca,0xa10,0xa12,0xa16,0x656,0x2ad8]⟩,⟨302,303,#[0x6244,0x1058]⟩,⟨303,304,#[0x6cc4,0x6d04,0x6d44,0x6dc4,0x6e04]⟩,⟨307,308,#[0x1e6f]⟩,⟨308,309,#[0x3ec2,0x3ec4,0x3ec6,0x3eca,0x3ecd,0x3ece,0x3ed5,0x3ed8]⟩,⟨312,313,#[0xb431,0xb471,0xb4b1,0xb531,0xb5f1,0xb671,0xb6f1]⟩,⟨314,315,#[0x62c4]⟩,⟨316,317,#[0x1058]⟩,⟨318,319,#[0x2127,0x212a,0x212d,0x212e,0x2134,0x2135]⟩,⟨323,324,#[0xd44,0x3eca,0x3ed5,0xd58,0x3ed8]⟩,⟨324,325,#[0x2844,0x6244,0x2855]⟩,⟨325,326,#[0x10d8]⟩,⟨328,329,#[0x3e6a,0x3e6d,0x3e6e,0x3e74,0x3e75]⟩,⟨333,334,#[0xd44,0xd4a,0xd4d,0xd55,0xd58]⟩,⟨338,339,#[0x68ae]⟩,⟨344,345,#[0x2943,0x2944,0x6cad,0x294d,0x2958,0xbe18,0xbe58]⟩,⟨346,347,#[0x6244]⟩,⟨349,350,#[0x1def]⟩,⟨350,351,#[0x3eca,0x3ecd,0x3ed5,0x3ed8]⟩,⟨351,352,#[0x6244]⟩,⟨353,354,#[0x1900,0x1901,0x1902,0x6cc4,0x6dc4,0x6e04,0x190c,0xa02e,0xa0ae,0xa2ee,0x1910]⟩,⟨354,355,#[0x4172]⟩,⟨355,356,#[0x4996]⟩,⟨357,358,#[0x206d,0x206e,0x2074,0x2075]⟩,⟨362,363,#[0xd44,0x3eca,0xd58,0x3ed8]⟩,⟨363,364,#[0x2844,0x6244,0x2855]⟩,⟨364,365,#[0x542d,0x542e,0x5434,0x10d8]⟩,⟨367,368,#[0x3e6a,0x3e6d,0x3e6e,0x3e74,0x3e75]⟩,⟨372,373,#[0xd44,0xd4a,0xd55,0xd58]⟩,⟨380,381,#[0x7943]⟩,⟨382,383,#[0xd44,0xd4a,0xd55,0xd58]⟩,⟨384,385,#[0x1900,0x1901,0x1904,0x544a,0x190c,0x1910]⟩,⟨385,386,#[0x4172,0x2ad8]⟩,⟨386,387,#[0x6244,0x4996]⟩,⟨389,390,#[0x3444,0xd44,0x344a,0xd4a,0x3455,0xd55,0x69d5,0x6ad5,0xd58]⟩,⟨390,391,#[0x10d8]⟩,⟨392,393,#[0x1def]⟩,⟨393,394,#[0x3eca,0x3ed5,0x3ed8]⟩,⟨394,395,#[0x6244]⟩,⟨396,397,#[0x1900,0x1901,0x1902,0x34a3,0x6cc4,0x6dc4,0x6e04,0x190c,0xa02e,0x34ae,0xa2ee,0x1910,0x34b4]⟩,⟨397,398,#[0xd4a,0x52ea,0x4172,0xd55,0xd58]⟩,⟨398,399,#[0x4996]⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def ss (i : ℕ) : SCode := sData[i]?.getD default
end Five

open Grid FiniteBounds Packed
namespace Five

private def beginStep (k : ℕ) : ℕ := if k%2=0 then (ss (k/2)).a else (rr (k/2)).a
private def endStep (k : ℕ) : ℕ := if k%2=0 then (ss (k/2)).b else (rr (k/2)).b
private def validStep (k : ℕ) : Bool := if k%2=0 then decide (k/2 < sData.size) else decide (k/2 < rData.size)
private def linked (a : ℕ) : List ℕ → ℕ → Bool
  | [],b=>decide (a=b)
  | k::rest,b=>decide (beginStep k=a) && validStep k && linked (endStep k) rest b

private def singletonBits (s : Fin N) : ℕ := 1 <<< s.val
private def exceptBits (s : Fin N) : ℕ := 33554431-singletonBits s
theorem singleton_reads : ∀ s : Fin N,(singletonBits s).testBit s.val=true := by decide +kernel
theorem except_reads : ∀ s t : Fin N,s≠t → (exceptBits s).testBit t.val=true := by decide +kernel

private def pinnedRow (m : Array ℕ) (i s j : Fin N) : ℕ :=
  if j=i then singletonBits s else rowBits m j.val &&& exceptBits s
private def dominatesPin (m child : Array ℕ) (i s : Fin N) : Bool :=
  decide (∀ j:Fin N,pinnedRow m i s j &&& rowBits child j.val=pinnedRow m i s j)
theorem enter_child (q : Equiv.Perm (Fin N)) (m child : Array ℕ) (i : Fin N)
    (live : Live m q) (yes : dominatesPin m child i (q i)=true) : Live child q := by
  have b : ∀j:Fin N,pinnedRow m i (q i) j &&& rowBits child j.val=pinnedRow m i (q i) j:=of_decide_eq_true yes
  intro j
  have strong : (pinnedRow m i (q i) j).testBit (q j).val=true := by
    by_cases same : j=i
    · subst j;simp [pinnedRow,singleton_reads]
    · have h:=live j;rw [bitReads] at h
      have d:=except_reads (q i) (q j) (fun v=>same (q.injective v).symm)
      simp only [pinnedRow,if_neg same,Nat.testBit_and,h,d,Bool.true_and]
  have g:=congrArg (fun z:ℕ=>z.testBit (q j).val) (b j)
  rw [bitReads]
  simpa only [Nat.testBit_and,strong,Bool.true_and] using g

private inductive Ending where
  | branch (i : Fin N)
  | erow (i : Fin N)
  | ecol (i : Fin N)
  deriving Inhabited

private structure Node where
  start : ℕ
  steps : List ℕ
  last : ℕ
  action : Ending
  children : List (Fin N × ℕ)
  deriving Inhabited


private def casesOk (ns : ℕ → Node) (id : ℕ) (x : Node) (a : Ending) : Bool :=
  match a with
  | .branch i=>decide (∀s:Fin N,maskMem (state x.last) i.val s.val=true →
       x.children.any (fun c=>decide (c.1=s ∧ c.2 < id) &&
           dominatesPin (state x.last) (state (ns c.2).start) i s)=true)
  | .erow i=>decide (∀t:Fin N,maskMem (state x.last) i.val t.val=false)
  | .ecol s=>decide (∀j:Fin N,maskMem (state x.last) j.val s.val=false)
private def nodeCheck (ns : ℕ → Node) (id : ℕ) : Bool :=
  let x:=ns id
  linked x.start x.steps x.last && casesOk ns id x x.action

theorem end_reject (q : Equiv.Perm (Fin N)) (ns : ℕ → Node) (id : ℕ) (x : Node)
    (a : Ending) (finish : Live (state x.last) q)
    (smaller : ∀t,t < id → ¬Live (state (ns t).start) q)
    (ok : casesOk ns id x a=true) : False := by
  cases a with
  | branch i=>
    have xx : ∀s:Fin N,maskMem (state x.last) i.val s.val=true →
      x.children.any (fun c=>decide (c.1=s ∧ c.2 < id) &&
        dominatesPin (state x.last) (state (ns c.2).start) i s)=true := of_decide_eq_true ok
    obtain ⟨⟨s,t⟩,_,yes⟩:=List.any_eq_true.mp (xx (q i) (finish i))
    obtain ⟨st,go⟩:=Bool.and_eq_true_iff.mp yes
    have out : s=q i ∧ t < id:=of_decide_eq_true st
    obtain ⟨rfl,prev⟩:=out
    exact smaller t prev (enter_child q _ _ i finish go)
  | erow i=>
    have none : ∀t:Fin N,maskMem (state x.last) i.val t.val=false:=of_decide_eq_true ok
    exact Bool.noConfusion ((finish i).symm.trans (none (q i)))
  | ecol t=>
    have none : ∀i:Fin N,maskMem (state x.last) i.val t.val=false:=of_decide_eq_true ok
    have here:=finish (q.symm t);rw [Equiv.apply_symm_apply] at here
    exact Bool.noConfusion (here.symm.trans (none (q.symm t)))

end Five

open FiniteBounds Grid
namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def nodes : Array Node := #[⟨33,[30,23],815,.erow 23,[]⟩,⟨37,[27,32,34,36,29],42,.ecol 5,[]⟩,⟨43,[38,31],45,.erow 21,[]⟩,⟨35,[25],36,.branch 13,[(19,1),(22,2)]⟩,⟨28,[26,19,21,28],32,.branch 14,[(19,0),(23,3)]⟩,⟨46,[40,33,35,42,44,46,37,48,50,39],816,.erow 23,[]⟩,⟨61,[47,54,56,58,49],66,.ecol 22,[]⟩,⟨67,[51,60],69,.erow 6,[]⟩,⟨56,[41,43,52,45],60,.branch 13,[(1,6),(2,7)]⟩,⟨84,[61],85,.erow 3,[]⟩,⟨86,[80,82,84,86,88,63],817,.erow 23,[]⟩,⟨92,[90,92,94,96,98,65],818,.erow 23,[]⟩,⟨70,[62,53,64,55,66,57,68,59,70,72,74,76,78],83,.branch 13,[(2,9),(5,10),(10,11)]⟩,⟨26,[17],27,.branch 20,[(1,4),(5,5),(19,8),(23,12)]⟩,⟨98,[67],99,.erow 3,[]⟩,⟨24,[15],25,.branch 15,[(21,13),(22,14)]⟩,⟨104,[100,73,102,75,104,106,108,77,110,112,114,116,118,79],819,.erow 23,[]⟩,⟨118,[81,120,83],121,.erow 21,[]⟩,⟨128,[124,91,126,128,130,132,93],820,.erow 23,[]⟩,⟨135,[95,134,136,138,97,99,140,142,101],821,.erow 23,[]⟩,⟨144,[144,103],146,.erow 21,[]⟩,⟨126,[89],127,.branch 13,[(2,18),(5,19),(10,20)]⟩,⟨147,[105],148,.ecol 1,[]⟩,⟨122,[122,85,87],125,.branch 14,[(1,21),(5,22)]⟩,⟨102,[71],103,.branch 20,[(1,16),(5,17),(23,23)]⟩,⟨149,[107,146,148,109,111,150,152,113],822,.erow 23,[]⟩,⟨100,[69],101,.branch 15,[(21,24),(22,25)]⟩,⟨157,[154,156,115],823,.erow 23,[]⟩,⟨20,[22,24,13],23,.branch 7,[(14,15),(19,26),(21,27)]⟩,⟨174,[164,131,166,133,168,170,172,135,174,137],184,.erow 2,[]⟩,⟨185,[176,139,178,180,182,184,186,188,141],824,.erow 23,[]⟩,⟨168,[160,125,127,162,129],173,.branch 21,[(2,29),(5,30)]⟩,⟨200,[194,196,149,198,200,202,151],825,.erow 23,[]⟩,⟨207,[204,153],209,.erow 13,[]⟩,⟨194,[190,143,145,192,147],199,.branch 21,[(1,32),(2,33)]⟩,⟨216,[210,212,161],826,.erow 23,[]⟩,⟨219,[214,216,218,220,163],224,.erow 24,[]⟩,⟨210,[155,206,157,208,159],215,.branch 14,[(1,35),(5,36)]⟩,⟨230,[171,224,173,226,175,228],236,.erow 6,[]⟩,⟨237,[230,177],827,.erow 23,[]⟩,⟨225,[222,165,167,169],229,.branch 14,[(1,38),(5,39)]⟩,⟨166,[123],167,.branch 20,[(1,31),(5,34),(19,37),(23,40)]⟩,⟨239,[179],240,.erow 3,[]⟩,⟨163,[119,121],165,.branch 15,[(21,41),(22,42)]⟩,⟨245,[232,185,234,187,236,238,240,189,242,244,246,248,250,252,254,256,258,191],263,.erow 13,[]⟩,⟨264,[193,260,262,195],268,.ecol 1,[]⟩,⟨275,[203,266,268,270,272,274,276,278,280,282,205],828,.erow 23,[]⟩,⟨286,[207,284,286,288,209,211,290,292,213,294],296,.erow 10,[]⟩,⟨297,[215],298,.erow 21,[]⟩,⟨273,[201],274,.branch 13,[(2,46),(5,47),(10,48)]⟩,⟨299,[217],300,.ecol 1,[]⟩,⟨269,[264,197,199],272,.branch 14,[(1,49),(5,50)]⟩,⟨243,[183],244,.branch 20,[(1,44),(5,45),(23,51)]⟩,⟨301,[219,296,298,221,223],306,.erow 20,[]⟩,⟨241,[181],242,.branch 15,[(21,52),(22,53)]⟩,⟨307,[300,302,225],829,.erow 23,[]⟩,⟨160,[158,117],162,.branch 7,[(14,43),(19,54),(21,55)]⟩,⟨15,[20,7,9,11],19,.branch 5,[(3,28),(9,56)]⟩,⟨310,[227],311,.erow 24,[]⟩,⟨322,[237,312,314,316,239],830,.erow 23,[]⟩,⟨331,[245],332,.ecol 5,[]⟩,⟨333,[320,247],335,.ecol 14,[]⟩,⟨341,[255],342,.ecol 14,[]⟩,⟨343,[257,324,259],831,.erow 23,[]⟩,⟨346,[326,261],348,.ecol 14,[]⟩,⟨336,[249,251,322,253],340,.branch 21,[(2,62),(14,63),(22,64)]⟩,⟨327,[241,318,243],330,.branch 20,[(1,60),(5,61),(23,65)]⟩,⟨349,[328,330,332,263,334,336,338,265],832,.erow 23,[]⟩,⟨318,[310,233,235],321,.branch 7,[(14,59),(15,66),(19,67)]⟩,⟨361,[271,342,344,346,273],833,.erow 23,[]⟩,⟨370,[279],371,.ecol 5,[]⟩,⟨372,[350,281],374,.ecol 14,[]⟩,⟨380,[352,289],834,.erow 23,[]⟩,⟨382,[354,291,356,358,360,293],388,.ecol 14,[]⟩,⟨378,[287],379,.branch 13,[(2,72),(5,73)]⟩,⟨389,[362,364,295],835,.erow 23,[]⟩,⟨375,[283,285],377,.branch 14,[(1,74),(5,75)]⟩,⟨366,[275,348,277],369,.branch 20,[(1,70),(5,71),(23,76)]⟩,⟨392,[366,368,370,297,372,374,376,299],836,.erow 23,[]⟩,⟨357,[340,267,269],360,.branch 7,[(14,69),(15,77),(19,78)]⟩,⟨312,[304,229,306,231,308],317,.branch 5,[(3,68),(9,79)]⟩,⟨12,[5,18],14,.branch 9,[(15,57),(20,58),(21,80)]⟩,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,default,⟨0,[0,2,4,6,8,1,10,12,14,16,3],11,.branch 19,[(4,81),(20,171)]⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
private def ns (i : ℕ) : Node := nodes[i]?.getD default
set_option maxRecDepth 200000 in
set_option maxHeartbeats 50000000 in
theorem base_fit (q : Equiv.Perm (Fin N)) (fixed : (q 23).val=0) : Live (state (ns 172).start) q := by
  have data : ∀i s:Fin N,(i=23 → s.val=0) → maskMem (state (ns 172).start) i.val s.val=true := by decide +kernel
  intro i;apply data;intro e;simpa [e] using fixed
end Five

open Grid FiniteBounds
namespace Grid
private def transGrid {n : ℕ} : Cell n ≃ Cell n := Equiv.prodComm _ _
theorem transpose_raw {n : ℕ} (σ : Equiv.Perm (Cell n)) :
    rawGrid n (lab (transGrid.trans σ))=rawGrid n (lab σ) := by
  let T : Cell n ≃ Cell n := transGrid
  let d (p q : Cell n) : ℕ := (((p.1.val:ℤ)-(q.1.val:ℤ))^2+((p.2.val:ℤ)-(q.2.val:ℤ))^2).toNat
  let f (p q : Cell n) := Nat.gcd (lab σ p) (lab σ q)*d p q
  have iso (p q : Cell n) : d (T p) (T q)=d p q := congrArg Int.toNat (add_comm _ _)
  calc
    _ = ∑ p, ∑ q, f (T p) (T q) := by
      unfold rawGrid
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      change Nat.gcd (lab σ (T p)) (lab σ (T q))*d p q=_
      simp only [f,iso]
    _ = ∑ p, ∑ q,f (T p) q := by
      apply Finset.sum_congr rfl;intro p _;exact T.sum_comp (f (T p))
    _ = _ := T.sum_comp (fun p=>∑ q,f p q)
theorem seat_transpose {n : ℕ} (σ : Equiv.Perm (Cell n)) (i : Fin (n*n)) :
    (labelEq (transGrid.trans σ)).symm i=transGrid ((labelEq σ).symm i) := rfl
end Grid

namespace FiniteBounds
theorem sort_two {n} (σ : Equiv.Perm (Cell n)) (a b : Fin (n*n)) :
    ∃ρ : Equiv.Perm (Cell n),flatSeats ρ a=flatSeats σ a ∧ flatSeats ρ b=flatSeats σ b ∧
      valuation n (lab ρ)=valuation n (lab σ) ∧
      ∀i j : Fin (n*n),i≠a → j≠a → i≠b → j≠b → i < j → twinID i j → flatSeats ρ i < flatSeats ρ j := by
  classical
  let idx:=fun (p : Cell n)=>(finProdFinEquiv p : Fin (n*n))
  let num:=fun (p : Cell n)=>((idx p).val:ℤ)
  have inject : Function.Injective num := by
    intro p r eq;apply finProdFinEquiv.injective;apply Fin.ext
    change ((finProdFinEquiv p).val:ℤ)=((finProdFinEquiv r).val:ℤ) at eq
    exact_mod_cast eq
  have swap (r : Equiv.Perm (Cell n)) (p s : Cell n) (tw : twinID (idx (r p)) (idx (r s))) :
      (rawGrid n (lab ((Equiv.swap p s).trans r)):ℤ)=(rawGrid n (lab r):ℤ) := by
    exact_mod_cast swap_twins r (fun j jp js=>tw (idx (r j))
      (fun h=>jp (r.injective (finProdFinEquiv.injective h)))
      (fun h=>js (r.injective (finProdFinEquiv.injective h))))
  let P : Finset (Cell n) := {(labelEq σ).symm a,(labelEq σ).symm b}
  obtain ⟨ρ,frozen,raw,order⟩:=sort_with_pins σ P (fun r=>(rawGrid n (lab r):ℤ))
    num inject num (fun x y=>twinID (idx x) (idx y)) swap
  have fixed (t : Fin (n*n)) (h:t=a ∨ t=b) : (labelEq ρ).symm t=(labelEq σ).symm t := by
    have pin : (labelEq σ).symm t∈P := by rcases h with rfl|rfl <;> simp [P]
    apply (labelEq ρ).symm_apply_eq.mpr
    change t=idx (ρ ((labelEq σ).symm t))
    rw [frozen _ pin];exact ((labelEq σ).apply_symm_apply t).symm
  refine ⟨ρ,congrArg finProdFinEquiv (fixed _ (.inl rfl)),congrArg finProdFinEquiv (fixed _ (.inr rfl)),?_,?_⟩
  · change rawGrid n (lab ρ)/2=rawGrid n (lab σ)/2
    exact congrArg (·/2) (Int.ofNat_inj.mp raw)
  intro i j ia ja ib jb ij tw
  let U:=(labelEq ρ).symm i;let V:=(labelEq ρ).symm j
  have ui : idx (ρ U)=i:=(labelEq ρ).apply_symm_apply i
  have vj : idx (ρ V)=j:=(labelEq ρ).apply_symm_apply j
  have notP (t : Fin (n*n)) (na:t≠a) (nb:t≠b) : (labelEq ρ).symm t∉P := by
    simpa only [P,Finset.mem_insert,Finset.mem_singleton,←fixed a (.inl rfl),←fixed b (.inr rfl),
      Equiv.apply_eq_iff_eq,not_or] using And.intro na nb
  by_contra! bad
  have neq : flatSeats ρ j≠flatSeats ρ i:=fun h=>ij.ne ((flatSeats ρ).injective h).symm
  have rev:=lt_of_le_of_ne bad neq
  have vlt : num V < num U:=by
    change ((flatSeats ρ j).val:ℤ) < ((flatSeats ρ i).val:ℤ)
    exact_mod_cast (show (flatSeats ρ j).val < (flatSeats ρ i).val from rev)
  have ts : twinID (idx (ρ V)) (idx (ρ U)) := by
    rw [ui,vj];intro t t1 t2;exact (tw t t2 t1).symm
  have flipOrder:=order V U (notP j ja jb) (notP i ia ib) vlt ts
  change ((idx (ρ V)).val:ℤ) < ((idx (ρ U)).val:ℤ) at flipOrder
  rw [ui,vj] at flipOrder;omega
end FiniteBounds
namespace Five
private def triangle (s : Fin N) := s.val/5 ≤ s.val%5
private instance twinDec2 (i j : Fin N) : Decidable (twinID i j) := by unfold twinID;infer_instance
theorem distinctNineteen : ∀t:Fin N,t≠19 → ¬twinID 19 t ∧ ¬twinID t 19 := by decide +kernel
theorem triChoice : ∀x:Cell 5,triangle (finProdFinEquiv x) ∨ triangle (finProdFinEquiv (transGrid x)) := by
  unfold triangle;decide +kernel
theorem normalizationD4 (σ : Equiv.Perm (Cell 5)) (big : 6149 < valuation 5 (lab σ)) :
    ∃ρ : Equiv.Perm (Cell 5),6149 < valuation 5 (lab ρ) ∧ (flatSeats ρ 23).val=0 ∧
      triangle (flatSeats ρ 19) ∧ Sorted (flatSeats ρ) := by
  obtain ⟨θ,large,h0,_⟩:=normalizedViolation σ big
  have moved : ∃δ : Equiv.Perm (Cell 5),valuation 5 (lab δ)=valuation 5 (lab θ) ∧
      (flatSeats δ 23).val=0 ∧ triangle (flatSeats δ 19) := by
    rcases triChoice ((labelEq θ).symm 19) with tri | tri
    · exact ⟨θ,rfl,h0,tri⟩
    · refine ⟨transGrid.trans θ,?_,?_,tri⟩
      · change rawGrid 5 (lab (transGrid.trans θ))/2=rawGrid 5 (lab θ)/2;rw [transpose_raw]
      · have e : (labelEq θ).symm 23=((0,0):Cell 5) := finProdFinEquiv.injective (Fin.ext h0)
        change (finProdFinEquiv ((labelEq (transGrid.trans θ)).symm 23)).val=0
        rw [seat_transpose,e];rfl
  obtain ⟨δ,val0,pin,half⟩:=moved
  obtain ⟨ρ,p23,p19,valR,sort⟩:=sort_two δ 23 19
  refine ⟨ρ,by rwa [valR,val0],by rwa [p23],by rwa [p19],?_⟩
  intro i j ia ja ij tw
  have h1 : i≠19 := by rintro rfl;exact (distinctNineteen j (Ne.symm ij.ne)).1 tw
  have h2 : j≠19 := by rintro rfl;exact (distinctNineteen i ij.ne).2 tw
  exact sort i j ia ja h1 h2 ij tw
end Five

namespace Wide

/-- Encoding of a finite grid of 64-bit lanes, lowest coordinate first. -/
private def enc : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | k+1,f => f 0+18446744073709551616*enc k (fun i => f (i+1))

theorem enc_congr {N : ℕ} {f g : ℕ → ℕ} (h : ∀ i < N,f i=g i) : enc N f=enc N g := by
  induction N generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [enc];rw [h 0 (by omega),ih (f:=fun i=>f (i+1)) (g:=fun i=>g (i+1)) (fun i hi=>h _ (by omega))]

theorem enc_add (N : ℕ) (f g : ℕ → ℕ) : enc N f+enc N g=enc N (fun i=>f i+g i) := by
  induction N generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [enc]
    rw [← ih (fun i=>f (i+1)) (fun i=>g (i+1))]
    ring

theorem enc_mul (N c : ℕ) (f : ℕ → ℕ) : c*enc N f=enc N (fun i=>c*f i) := by
  induction N generalizing f with
  | zero => simp [enc]
  | succ n ih =>
    simp only [enc, Nat.mul_add]
    rw [←ih (fun i=>f (i+1))]
    ring

theorem enc_sub {N : ℕ} (f g : ℕ → ℕ) (h : ∀ i < N,g i≤f i) :
    enc N f-enc N g=enc N (fun i=>f i-g i) := by
  have e : enc N (fun i=>f i-g i)+enc N g=enc N f := by
    rw [enc_add];exact enc_congr (fun i hi => Nat.sub_add_cancel (h i hi))
  omega

theorem enc_and {N : ℕ} (f g : ℕ → ℕ) (hf : ∀ i < N,f i < 18446744073709551616) (hg : ∀ i < N,g i < 18446744073709551616) :
    enc N f &&& enc N g=enc N (fun i=>f i &&& g i) := by
  induction N generalizing f g with
  | zero => simp [enc]
  | succ n ih =>
    have x:=hf 0 (by omega); have y:=hg 0 (by omega)
    let A:=enc n (fun i=>f (i+1)); let B:=enc n (fun i=>g (i+1))
    let a:=f 0+18446744073709551616*A;let b:=g 0+18446744073709551616*B
    have ar : a%18446744073709551616=f 0 := by dsimp [a];omega
    have br : b%18446744073709551616=g 0 := by dsimp [b];omega
    have ad : a/18446744073709551616=A := by dsimp [a];omega
    have bd : b/18446744073709551616=B := by dsimp [b];omega
    have lo : (a &&& b)%2^64=a%2^64 &&& b%2^64 := Nat.and_mod_two_pow
    have up : (a &&& b)/2^64=a/2^64 &&& b/2^64 := Nat.and_div_two_pow
    change (a &&& b)%18446744073709551616=a%18446744073709551616 &&& b%18446744073709551616 at lo
    change (a &&& b)/18446744073709551616=a/18446744073709551616 &&& b/18446744073709551616 at up
    rw [ar,br] at lo
    rw [ad,bd] at up
    dsimp [A,B] at up
    rw [ih (fun i=>f (i+1)) (fun i=>g (i+1)) (fun i hi=>hf _ (by omega)) (fun i hi=>hg _ (by omega))] at up
    change a &&& b=(f 0 &&& g 0)+18446744073709551616*enc n (fun i=>f (i+1) &&& g (i+1))
    omega

theorem guard_and {z : ℕ} (hz : z < 18446744073709551616) :
    z &&& 9223372036854775808 = if 9223372036854775808≤z then 9223372036854775808 else 0 := by
  have lo : (z &&& 9223372036854775808)%2^63=z%2^63 &&& 9223372036854775808%2^63 := Nat.and_mod_two_pow
  have up : (z &&& 9223372036854775808)/2^63=z/2^63 &&& 9223372036854775808/2^63 := Nat.and_div_two_pow
  change (z &&& 9223372036854775808)%9223372036854775808=z%9223372036854775808 &&& 0 at lo
  change (z &&& 9223372036854775808)/9223372036854775808=z/9223372036854775808 &&& 1 at up
  rw [Nat.and_zero] at lo
  by_cases h : 9223372036854775808≤z
  · rw [if_pos h]
    have d : z/9223372036854775808=1 := by omega
    rw [d] at up
    change (z &&& 9223372036854775808)/9223372036854775808=1 at up
    omega
  · rw [if_neg h]
    have d : z/9223372036854775808=0 := by omega
    rw [d,Nat.zero_and] at up
    omega


private abbrev base : ℕ := 18446744073709551616
private abbrev flag : ℕ := 9223372036854775808

private def readWord (v : ℕ) : ℕ → ℕ
  | 0=>v%base
  | i+1=>readWord (v/base) i

theorem read_enc {n i : ℕ} {f : ℕ → ℕ} (h : i < n) (hf : ∀ j < n,f j < base) :
    readWord (enc n f) i=f i := by
  induction i generalizing n f with
  | zero=>
    cases n with
    | zero=>omega
    | succ n=>
      have b:=hf 0 (by omega);change f 0 < 18446744073709551616 at b
      change (f 0+18446744073709551616*_)%18446744073709551616=f 0
      omega
  | succ i ih=>
    cases n with
    | zero=>omega
    | succ n=>
      have b:=hf 0 (by omega);change f 0 < 18446744073709551616 at b
      have d : (f 0+18446744073709551616*enc n (fun j=>f (j+1)))/18446744073709551616=
          enc n (fun j=>f (j+1)) := by omega
      simp only [readWord,enc,d]
      exact ih (f:=fun j=>f (j+1)) (by omega) (fun j hj=>hf _ (by omega))

theorem comparison_flags {n : ℕ} (f g : ℕ → ℕ)
    (hf : ∀ i < n,f i < flag) (hg : ∀ i < n,g i < flag) :
    (enc n g+enc n (fun _=>flag)-enc n f) &&& enc n (fun _=>flag) =
      enc n (fun i=>if f i≤g i then flag else 0) := by
  let t:=fun i=>g i+flag-f i
  have tight (i : ℕ) (hi:i < n) : t i < base := by
    dsimp [t,base,flag];have a:=hg i hi;change g i < 9223372036854775808 at a;omega
  have wide (i : ℕ) (hi:i < n) : f i≤g i+flag := by have a:=hf i hi;omega
  rw [enc_add,enc_sub _ _ wide,enc_and _ _ tight (by intros;decide)]
  apply enc_congr;intro i hi
  rw [guard_and (tight i hi)]
  have h:=hf i hi
  change (if flag≤g i+flag-f i then flag else 0)=(if f i≤g i then flag else 0)
  split <;> split <;> omega

/-- All active cell inequalities in one row can be validated in parallel. -/
theorem row_dominance {n i : ℕ} (f g : ℕ → ℕ) (m : ℕ → Bool)
    (hf : ∀ j < n,f j < flag) (hg : ∀ j < n,g j < flag) (hi : i < n) (ok : m i=true)
    (valid : let active:=enc n (fun j=>if m j then flag else 0)
      ((enc n g+enc n (fun _=>flag)-enc n f) &&& enc n (fun _=>flag)) &&& active=active) :
    f i≤g i := by
  let b:=fun j=>if m j then flag else 0
  have lim (j : ℕ) : b j < base := by dsimp [b];split <;> decide
  have fl (j : ℕ) : (if f j≤g j then flag else 0) < base := by split <;> decide
  change _ &&& enc n b=enc n b at valid
  rw [comparison_flags f g hf hg,enc_and _ _ (fun j _=>fl j) (fun j _=>lim j)] at valid
  have h:=congrArg (fun z=>readWord z i) valid
  rw [read_enc hi (fun j _=>lt_of_le_of_lt (Nat.and_le_right ..) (lim j)),read_enc hi (fun j _=>lim j)] at h
  by_contra bad
  simp [b,ok,bad,flag] at h
end Wide

namespace Wide
theorem packed_feasible {n i : ℕ} (cost col : ℕ → ℕ) (u : ℕ) (m : ℕ → Bool)
    (hc : ∀ j < n,cost j < flag) (hu : ∀ j < n,u+col j < flag) (hi:i < n) (yes:m i=true)
    (accept : let ones:=enc n (fun _=>1)
      let active:=enc n (fun j=>if m j then flag else 0)
      let g:=enc n col+u*ones+flag*ones-enc n cost
      (g &&& active)=active) : cost i ≤ u+col i := by
  let active:=enc n (fun j=>if m j then flag else 0)
  let H:=enc n (fun _=>flag)
  let D:=enc n (fun j=>u+col j)+H-enc n cost
  have e : enc n col+u*enc n (fun _=>1)=enc n (fun j=>u+col j) := by
    rw [enc_mul,enc_add];apply enc_congr;intro j _;simp [Nat.add_comm]
  have f : flag*enc n (fun _=>1)=H := by rw [enc_mul];simp [H]
  have a : D &&& active=active := by
    change (enc n col+u*enc n (fun _=>1)+flag*enc n (fun _=>1)-enc n cost) &&& active=active at accept
    simpa only [e,f,D] using accept
  have hh : H &&& active=active := by
    unfold H active
    rw [enc_and _ _ (by intros;decide) (by intro j _;split <;> decide)]
    apply enc_congr;intro j _;split <;> simp
  apply row_dominance cost (fun j=>u+col j) m hc hu hi yes
  change (D &&& H) &&& active=active
  rw [Nat.and_assoc,hh,a]
end Wide

open Grid FiniteBounds Packed
namespace Five

private def offset : ℤ := 72057594037927936
private def cnat (i : Fin N) (s : ℕ) : ℕ := (C i (finSiteW s)+2*offset).toNat
where
  finSiteW (s : ℕ) : Fin N := ⟨s%N,Nat.mod_lt _ (by decide)⟩
private def un (r:Round) (i:Fin N) : ℕ := (ru r i+offset).toNat
private def vn (r:Round) (s:ℕ) : ℕ := (rv r ⟨s%N,Nat.mod_lt _ (by decide)⟩+offset).toNat
private def activeWord (m : Array ℕ) (i : Fin N) :=
  Wide.enc N (fun s=>if maskMem m i.val s then Wide.flag else 0)
private def onesWord := Wide.enc N (fun _=>1)

theorem costFits : ∀i s:Fin N,0 ≤ C i s+2*offset ∧ C i s+2*offset < 2^62 := by decide +kernel

private def priceFitsWide (r : Round) := decide (∀i:Fin N,
  0 ≤ ru r i+offset ∧ ru r i+offset < 2^62 ∧ 0 ≤ rv r i+offset ∧ rv r i+offset < 2^62)

private def checkWide (m : Array ℕ) (r : Round) (words : Fin N → ℕ) : Bool :=
  let V:=Wide.enc N (vn r)
  let O:=onesWord
  let H:=Wide.flag*O
  priceFitsWide r && decide (∀i:Fin N,let active:=activeWord m i
    (V+un r i*O+H-words i) &&& active=active)

theorem wide_price_sound (m : Array ℕ) (r : Round) (words : Fin N → ℕ)
    (trueWords : ∀i,words i=Wide.enc N (cnat i))
    (checks : checkWide m r words=true) : ∀i s:Fin N,maskMem m i.val s.val=true → C i s ≤ ru r i+rv r s := by
  have ⟨fit,checked⟩:=Bool.and_eq_true_iff.mp checks
  have bounds : ∀i:Fin N,0 ≤ ru r i+offset ∧ ru r i+offset < 2^62 ∧
    0 ≤ rv r i+offset ∧ rv r i+offset < 2^62:=of_decide_eq_true fit
  have cs (i:Fin N) (j:ℕ) (hj:j < N) : ((cnat i j:ℕ):ℤ)=C i ⟨j,hj⟩+2*offset := by
    have e : cnat.finSiteW j=⟨j,hj⟩:=Fin.ext (Nat.mod_eq_of_lt hj)
    simpa only [cnat,e,Int.toNat_of_nonneg (costFits i ⟨j,hj⟩).1]
  have us (i:Fin N) : ((un r i:ℕ):ℤ)=ru r i+offset := Int.toNat_of_nonneg (bounds i).1
  have vs (j:ℕ) (hj:j < N) : ((vn r j:ℕ):ℤ)=rv r ⟨j,hj⟩+offset := by
    have e : (⟨j%N,Nat.mod_lt _ (by decide)⟩:Fin N)=⟨j,hj⟩:=Fin.ext (Nat.mod_eq_of_lt hj)
    simp only [vn,e,Int.toNat_of_nonneg (bounds ⟨j,hj⟩).2.2.1]
  have hp : ∀i:Fin N,let a:=activeWord m i
    (Wide.enc N (vn r)+un r i*onesWord+Wide.flag*onesWord-words i) &&& a=a :=
    of_decide_eq_true checked
  intro i s yes
  have A (j : ℕ) (hj:j < N) : cnat i j < Wide.flag:=by
    have x:=cs i j hj;have y:=(costFits i ⟨j,hj⟩).2
    change cnat i j < 9223372036854775808;omega
  have B (j : ℕ) (hj:j < N) : un r i+vn r j < Wide.flag:=by
    have x:=us i;have y:=vs j hj;have a:=(bounds i).2.1;have b:=(bounds ⟨j,hj⟩).2.2.2
    change un r i+vn r j < 9223372036854775808;omega
  have proof:=hp i
  rw [trueWords] at proof
  have last:=Wide.packed_feasible (cnat i) (vn r) (un r i) (maskMem m i.val) A B s.isLt yes proof
  have z:=Int.ofNat_le.mpr last
  rw [Int.natCast_add,cs i s.val s.isLt,us,vs s.val s.isLt] at z
  change C i s+2*offset ≤ (ru r i+offset)+(rv r s+offset) at z
  omega
end Five

open Grid FiniteBounds Packed
namespace Five

private def singleton (s : Fin N) : ℕ := 1 <<< s.val
theorem singleBit : ∀s t:Fin N,(singleton s).testBit t.val=decide (s=t) := by decide +kernel

private def killed {α} (idx site : α → Fin N) (i : Fin N) : List α → ℕ
  | []=>0
  | x::xs=>let r:=killed idx site i xs
            if idx x=i then singleton (site x) ||| r else r

theorem killed_iff {α} (idx site : α → Fin N) (i s : Fin N) (xs : List α) :
    (killed idx site i xs).testBit s.val=true ↔ ∃x∈xs,idx x=i ∧ site x=s := by
  induction xs with
  | nil=>simp [killed]
  | cons x xs ih=>
    by_cases y:idx x=i
    · by_cases z:site x=s <;> simp [killed,y,Nat.testBit_or,singleBit,z,ih]
    · simp [killed,y,ih]

private def coverBits {α} (m next : Array ℕ) (xs : List α) (idx site : α → Fin N) : Bool :=
  decide (∀i : Fin N,
    let a:=rowBits m i.val
    a &&& (rowBits next i.val ||| killed idx site i xs)=a)

theorem coveredBit {α} (m next : Array ℕ) (xs : List α) (idx site : α → Fin N)
    (yes : coverBits m next xs idx site=true) {i s : Fin N}
    (old : maskMem m i.val s.val=true) (removed : maskMem next i.val s.val=false) :
    ∃x∈xs,idx x=i ∧ site x=s := by
  have eqn : ∀i : Fin N,rowBits m i.val &&& (rowBits next i.val ||| killed idx site i xs)=rowBits m i.val :=
    of_decide_eq_true yes
  have h:=congrArg (fun z:ℕ=>z.testBit s.val) (eqn i)
  rw [bitReads] at old removed
  apply (killed_iff idx site i s xs).mp
  simpa only [Nat.testBit_and,Nat.testBit_or,old,removed,Bool.true_and,Bool.false_or] using h
end Five

open Grid FiniteBounds Packed
namespace Five
private def ordinaryToken (r : Round) (g : G) : Token := ⟨r.ordinary[g.val]?.getD 0,none⟩
private def ordinaryOK (bank : ℕ → BSpec) (m : Array ℕ) (r : Round) : Bool :=
  decide (∀g:G,let t:=ordinaryToken r g
    (bank t.id).g=g ∧ (bank t.id).whole.isSome=true ∧ within m (bank t.id)=true)
private def specialOK (bank : ℕ → BSpec) (m : Array ℕ) (x : Removed) : Bool :=
  x.special.all fun (g,t)=>goodRead bank t g x.i x.s && within m (bank t.id)
private def fastEdge (bank : ℕ → BSpec) (m : Array ℕ) (r : Round) (total : ℤ) (x : Removed) : Bool :=
  specialOK bank m x && decide (total+(∑ g:G,tokenValue bank (pick r x g))-
    (ru r x.i + rv r x.s - C x.i x.s) < 25190400)

theorem find_mem {A B : Type*} [DecidableEq A] (xs : List (A × B)) (g : A) {t : B}
    (yes : xs.lookup g=some t) : (g,t)∈xs := by
  induction xs with
  | nil=>simp at yes
  | cons a xs ih=>
    rcases a with ⟨i,v⟩
    by_cases h:i=g
    · subst i;simp at yes;simpa [yes]
    · have ne:g≠i:=Ne.symm h
      have be : (g==i)=false:=by simpa using ne
      simp only [List.lookup,be] at yes
      exact List.mem_cons_of_mem _ (ih yes)

theorem fastEdge_full (bank : ℕ → BSpec) (m : Array ℕ) (r : Round) (total : ℤ) (x : Removed)
    (common : ordinaryOK bank m r=true) (ok : fastEdge bank m r total x=true) :
    edgeCheck bank m r total x=true := by
  have ⟨s,v⟩:=Bool.and_eq_true_iff.mp ok
  apply Bool.and_eq_true_iff.mpr;refine ⟨?_,v⟩
  apply decide_eq_true;intro g
  have chk : ∀g:G,let t:=ordinaryToken r g
    (bank t.id).g=g ∧ (bank t.id).whole.isSome=true ∧ within m (bank t.id)=true := of_decide_eq_true common
  cases eq : x.special.lookup g with
  | none=>
    obtain ⟨owner,exists',bounds⟩:=chk g
    have a : pick r x g=ordinaryToken r g:=by simp only [pick,eq,Option.getD_none,ordinaryToken]
    rw [a];refine ⟨?_,bounds⟩
    simpa only [goodRead,show (ordinaryToken r g).pin=none from rfl,owner,decide_true,
      Bool.true_and] using exists'
  | some t=>
    have found:=List.all_eq_true.mp s (g,t) (find_mem x.special g eq)
    have a : pick r x g=t:=by simp only [pick,eq,Option.getD_some]
    rw [a];exact Bool.and_eq_true_iff.mp found

private def fastRound (bank : ℕ → BSpec) (m next : Array ℕ) (r : Round) : Bool :=
  let total:=(∑ i,ru r i)+(∑ s,rv r s)
  dualOk m r && ordinaryOK bank m r && coverBits m next r.exclusions Removed.i Removed.s &&
    r.exclusions.all (fastEdge bank m r total)

theorem fastRound_sound (σ : Equiv.Perm (Cell 5)) (bank : ℕ → BSpec) (trusted : ∀id,work (bank id)=true)
    (m next : Array ℕ) (r : Round) (live : Live m (flatSeats σ)) (big : 6149 < valuation 5 (lab σ))
    (pass : fastRound bank m next r=true) : Live next (flatSeats σ) := by
  obtain ⟨t,es⟩:=Bool.and_eq_true_iff.mp pass
  obtain ⟨u,c⟩:=Bool.and_eq_true_iff.mp t
  obtain ⟨d,ordinary⟩:=Bool.and_eq_true_iff.mp u
  have dd : ∀i s:Fin N,maskMem m i.val s.val=true → C i s ≤ ru r i+rv r s:=of_decide_eq_true d
  intro i
  cases h : maskMem next i.val (flatSeats σ i).val with
  | true=>rfl
  | false=>
    obtain ⟨x,mem,xi,xs⟩:=coveredBit m next r.exclusions Removed.i Removed.s c (live i) h
    have proof:=fastEdge_full bank m r _ x ordinary (List.all_eq_true.mp es _ mem)
    have bad:=noEdge σ bank trusted m r x live big (fun i=>dd i _ (live i)) proof
    exact False.elim (bad (xi ▸ xs.symm))
end Five

open FiniteBounds
namespace Five

private def lookupDefault {I X : Type*} [DecidableEq I] (root : I → X) (xs : List (I × X)) (i : I) :=
  (xs.lookup i).getD (root i)
private def deltaRead {I X : Type*} [DecidableEq I] (val : X → ℤ) (root : I → X) : List (I × X) → ℤ
  | []=>0
  | (i,x)::xs=>val x-val (lookupDefault root xs i)+deltaRead val root xs

theorem sum_lookup {I X : Type*} [Fintype I] [DecidableEq I] (val : X → ℤ) (root : I → X)
    (xs : List (I × X)) : (∑i,val (lookupDefault root xs i))=(∑i,val (root i))+deltaRead val root xs := by
  induction xs with
  | nil=>simp [lookupDefault,deltaRead]
  | cons p xs ih=>
    rcases p with ⟨j,x⟩
    let f:=fun i=>val (lookupDefault root xs i)
    let d:=val x-f j
    have ex (i : I) : val (lookupDefault root ((j,x)::xs) i)=f i+(if i=j then d else 0) := by
      by_cases h:i=j
      · subst i;simp [lookupDefault,f,d,List.lookup]
      · have be : (i==j)=false:=by simpa using h
        simp [lookupDefault,f,List.lookup,be,h]
    calc
      _ = ∑i:I,(f i+(if i=j then d else 0)) := Finset.sum_congr rfl (fun i _=>ex i)
      _ = (∑i:I,f i)+d:=by rw [Finset.sum_add_distrib];simp
      _ = _:=by dsimp only [f,d,deltaRead];rw [ih];omega

private def groupBase (bank : ℕ → BSpec) (r : Round) := ∑g:G,tokenValue bank (ordinaryToken r g)
private def deltaEdge (bank : ℕ → BSpec) (m : Array ℕ) (r : Round) (total : ℤ) (x : Removed) : Bool :=
  specialOK bank m x && decide (total+deltaRead (tokenValue bank) (ordinaryToken r) x.special-
    (ru r x.i+rv r x.s-C x.i x.s) < 25190400)

theorem delta_agrees (bank : ℕ → BSpec) (m : Array ℕ) (r : Round) (total : ℤ) (x : Removed) :
    deltaEdge bank m r (total+groupBase bank r) x=fastEdge bank m r total x := by
  unfold deltaEdge fastEdge
  have e : (∑g:G,tokenValue bank (pick r x g))=groupBase bank r+deltaRead (tokenValue bank) (ordinaryToken r) x.special :=
    sum_lookup (tokenValue bank) (ordinaryToken r) x.special
  rw [e,add_assoc]

private def deltaRound (bank : ℕ → BSpec) (m next : Array ℕ) (r : Round) : Bool :=
  let total:=(∑ i,ru r i)+(∑ s,rv r s)+groupBase bank r
  dualOk m r && ordinaryOK bank m r && coverBits m next r.exclusions Removed.i Removed.s &&
    r.exclusions.all (deltaEdge bank m r total)
theorem deltaRound_sound (σ : Equiv.Perm (Grid.Cell 5)) (bank : ℕ → BSpec)
    (trusted : ∀id,work (bank id)=true) (m next : Array ℕ) (r : Round) (live : Live m (flatSeats σ))
    (big : 6149 < Grid.valuation 5 (Grid.lab σ)) (pass : deltaRound bank m next r=true) :
    Live next (flatSeats σ) := by
  apply fastRound_sound σ bank trusted m next r live big
  simpa only [deltaRound,fastRound,←funext (delta_agrees bank m r ((∑ i,ru r i)+(∑ s,rv r s)))] using pass
end Five

open Grid FiniteBounds
namespace Five

private def allBits : ℕ := 33554431
private def higher (s : Fin N) := allBits-((1 <<< (s.val+1))-1)
private def lower (s : Fin N) := (1 <<< s.val)-1
private def others (s : Fin N) := allBits-singleton s
theorem with_high : ∀s t:Fin N,s < t → (higher s).testBit t.val=true := by decide +kernel
theorem with_low : ∀s t:Fin N,t < s → (lower s).testBit t.val=true := by decide +kernel
theorem with_other : ∀s t:Fin N,t≠s → (others s).testBit t.val=true := by decide +kernel
private def compatRow (i s j : Fin N) : ℕ :=
  if j=i then singleton s else if before i j then higher s else if before j i then lower s else others s

theorem compatBit {i s j t : Fin N} (yes : admiss i s j t=true) : (compatRow i s j).testBit t.val=true := by
  have bounds : (i=j ↔ s=t) ∧ (before i j=true → s < t) ∧ (before j i=true → t < s):=of_decide_eq_true yes
  by_cases eq : j=i
  · have h:=bounds.1.mp eq.symm;simp [compatRow,eq,h,singleBit]
  · by_cases b:before i j=true
    · simpa only [compatRow,if_neg eq,b,if_true] using with_high s t (bounds.2.1 b)
    · by_cases c:before j i=true
      · simpa [compatRow,eq,b,c] using with_low s t (bounds.2.2 c)
      · have ne:t≠s:=fun h=>eq (bounds.1.mpr h.symm).symm
        simpa [compatRow,eq,b,c] using with_other s t ne

private def fastWhy (m : Array ℕ) (x : Reason) : Bool :=
  match x.why with
  | .inl j=>decide (rowBits m j.val &&& compatRow x.i x.s j=0)
  | .inr t=>decide (t≠x.s ∧ ∀j:Fin N,j≠x.i → maskMem m j.val t.val=false)

theorem fastWhy_blocks (q : Equiv.Perm (Fin N)) (sort : Sorted q) (m : Array ℕ)
    (live : Live m q) (x : Reason) (why : fastWhy m x=true) : q x.i ≠ x.s := by
  intro here
  cases r:x.why with
  | inl j=>
    have zero : rowBits m j.val &&& compatRow x.i x.s j=0:=by
      apply of_decide_eq_true;simpa only [fastWhy,r] using why
    have h:=congrArg (fun z:ℕ=>z.testBit (q j).val) zero
    have l:=live j;rw [bitReads] at l
    have pos:=compatBit (sortedAdmiss q sort x.i j);rw [here] at pos
    simp [Nat.testBit_and,l,pos] at h
  | inr t=>
    have pr : t≠x.s ∧ ∀j:Fin N,j≠x.i → maskMem m j.val t.val=false:=by
      apply of_decide_eq_true;simpa only [fastWhy,r] using why
    have ne : q.symm t ≠ x.i:=fun h=>pr.1 (by rw [←here,←h,Equiv.apply_symm_apply])
    have bad:=pr.2 _ ne;have good:=live (q.symm t);simp only [Equiv.apply_symm_apply] at good
    simp [good] at bad

private def fastProp (m next : Array ℕ) (xs : List Reason) : Bool :=
  coverBits m next xs Reason.i Reason.s && xs.all (fastWhy m)
theorem fastProp_live (q : Equiv.Perm (Fin N)) (sort : Sorted q) (m next : Array ℕ) (xs : List Reason)
    (ok : fastProp m next xs=true) (live : Live m q) : Live next q := by
  have ⟨c,why⟩:=Bool.and_eq_true_iff.mp ok
  intro i
  cases h : maskMem next i.val (q i).val with
  | true=>rfl
  | false=>
    obtain ⟨x,mem,a,b⟩:=coveredBit m next xs Reason.i Reason.s c (live i) h
    have w:=fastWhy_blocks q sort m live x (List.all_eq_true.mp why x mem)
    exact False.elim (w (a ▸ b.symm))
end Five

open Grid FiniteBounds Packed
namespace Five
private def costCodes : Array ℕ := #[0x2000000000c8000020000000007d0000200000000064000020000000007d00002000000000c8000020000000007d000020000000003200002000000000190000200000000032000020000000007d00002000000000640000200000000019000020000000000000002000000000190000200000000064000020000000007d000020000000003200002000000000190000200000000032000020000000007d00002000000000c8000020000000007d0000200000000064000020000000007d00002000000000c8000,0x20000000013400002000000000c500002000000000a000002000000000c5000020000000013400002000000000c500002000000000550000200000000031000020000000005500002000000000c500002000000000a00000200000000031000020000000000c000020000000003100002000000000a000002000000000c500002000000000550000200000000031000020000000005500002000000000c5000020000000013400002000000000c500002000000000a000002000000000c50000200000000134000,0x20000000015400002000000000d900002000000000b000002000000000d9000020000000015400002000000000d9000020000000005e0000200000000035000020000000005e00002000000000d900002000000000b00000200000000035000020000000000c000020000000003500002000000000b000002000000000d9000020000000005e0000200000000035000020000000005e00002000000000d9000020000000015400002000000000d900002000000000b000002000000000d90000200000000154000,0x200000000194000020000000010100002000000000cc000020000000010100002000000001940000200000000101000020000000006e000020000000003d000020000000006e000020000000010100002000000000cc000020000000003d000020000000000c000020000000003d00002000000000cc0000200000000101000020000000006e000020000000003d000020000000006e00002000000001010000200000000194000020000000010100002000000000cc00002000000001010000200000000194000,0x20000000017400002000000000ed00002000000000c000002000000000f2000020000000017400002000000000f200002000000000660000200000000039000020000000006600002000000000f200002000000000c00000200000000039000020000000000c000020000000003900002000000000c000002000000000f200002000000000660000200000000039000020000000006600002000000000f2000020000000017400002000000000f200002000000000c000002000000000f20000200000000174000,0x2000000002000000200000000147555020000000010f2ab0200000000147555020000000020000002000000001475550200000000092000020000000005500002000000000920000200000000147555020000000010f2ab020000000005500002000000000180000200000000055000020000000010f2ab0200000000147555020000000009200002000000000550000200000000092000020000000014755502000000002000000200000000147555020000000010f2ab02000000001475550200000000200000,0x20000000016400002000000000e300002000000000b800002000000000e3000020000000016400002000000000e300002000000000620000200000000037000020000000006200002000000000e300002000000000b80000200000000037000020000000000c000020000000003700002000000000b800002000000000e300002000000000620000200000000037000020000000006200002000000000e3000020000000016400002000000000e300002000000000b800002000000000e30000200000000164000,0x2000000001f400002000000001350000200000000100000020000000013500002000000001f40000200000000135000020000000008600002000000000490000200000000086000020000000013500002000000001000000200000000049000020000000000c000020000000004900002000000001000000200000000135000020000000008600002000000000490000200000000086000020000000013500002000000001f400002000000001350000200000000100000020000000013500002000000001f4000,0x2000000001c0000020000000011b00002000000000e6000020000000011b00002000000001c0000020000000011b0000200000000082000020000000004d0000200000000082000020000000011b00002000000000e6000020000000004d0000200000000018000020000000004d00002000000000e6000020000000011b0000200000000082000020000000004d0000200000000082000020000000011b00002000000001c0000020000000011b00002000000000e6000020000000011b00002000000001c0000,0x2000000002275560200000000158800020000000011c000020000000015880002000000002275560200000000158800020000000009a0000200000000059000020000000009a0000200000000158800020000000011c000020000000005900002000000000180000200000000059000020000000011c0000200000000158800020000000009a0000200000000059000020000000009a000020000000015880002000000002275560200000000158800020000000011c00002000000001588000200000000227556,0x20000000017400002000000000ed00002000000000bb00002000000000ed000020000000017400002000000000ed00002000000000610000200000000039000020000000006100002000000000ed00002000000000bb0000200000000039000020000000000c000020000000003900002000000000bb00002000000000ed00002000000000610000200000000039000020000000006100002000000000ed000020000000017400002000000000ed00002000000000bb00002000000000ed0000200000000174000,0x20000000029c00002000000001ad000020000000015c00002000000001ad000020000000029c00002000000001ad00002000000000ba000020000000006900002000000000ba00002000000001ad000020000000015c000020000000006900002000000000180000200000000069000020000000015c00002000000001ad00002000000000ba000020000000006900002000000000ba00002000000001ad000020000000029c00002000000001ad000020000000015c00002000000001ad000020000000029c000,0x2000000000c8000020000000007d0000200000000064000020000000007d00002000000000c8000020000000007d000020000000003200002000000000190000200000000032000020000000007d00002000000000640000200000000019000020000000000000002000000000190000200000000064000020000000007d000020000000003200002000000000190000200000000032000020000000007d00002000000000c8000020000000007d0000200000000064000020000000007d00002000000000c8000,0x2000000001d0000020000000012a00002000000000f4000020000000012a00002000000001d0000020000000012a0000200000000086000020000000004f0000200000000086000020000000012a00002000000000f4000020000000004f0000200000000018000020000000004f00002000000000f4000020000000012a0000200000000086000020000000004f0000200000000086000020000000012a00002000000001d0000020000000012a00002000000000f4000020000000012a00002000000001d0000,0x200000000200000020000000014900002000000001115560200000000149000020000000020000002000000001490000200000000092000020000000005500002000000000920000200000000149000020000000011155602000000000550000200000000018000020000000005500002000000001115560200000000149000020000000009200002000000000550000200000000092000020000000014900002000000002000000200000000149000020000000011155602000000001490000200000000200000,0x2000000001f40000200000000135c0002000000001000000200000000135c0002000000001f40000200000000135c000200000000086000020000000004900002000000000860000200000000135c0002000000001000000200000000049000020000000000c000020000000004900002000000001000000200000000135c000200000000086000020000000004900002000000000860000200000000135c0002000000001f40000200000000135c000200000000100000020000000013500002000000001f4000,0x2000000000c8000020000000007d0000200000000064000020000000007d00002000000000c8000020000000007d000020000000003200002000000000190000200000000032000020000000007d00002000000000640000200000000019000020000000000000002000000000190000200000000064000020000000007d000020000000003200002000000000190000200000000032000020000000007d00002000000000c8000020000000007d0000200000000064000020000000007d00002000000000c8000,0x2000000002638000200000000193cab02000000001480000200000000193cab02000000002638000200000000193cab02000000000b6000020000000006d00002000000000b60000200000000193cab0200000000148000020000000006d0000200000000024000020000000006d00002000000001480000200000000193cab02000000000b6000020000000006d00002000000000b60000200000000193cab02000000002638000200000000193cab02000000001480000200000000193cab0200000000263800,0x2000000000c8000020000000007d0000200000000064000020000000007d00002000000000c8000020000000007d000020000000003200002000000000190000200000000032000020000000007d00002000000000640000200000000019000020000000000000002000000000190000200000000064000020000000007d000020000000003200002000000000190000200000000032000020000000007d00002000000000c8000020000000007d0000200000000064000020000000007d00002000000000c8000,0x2000000002780000200000000199000020000000014c00002000000001990000200000000278000020000000019900002000000000b2000020000000006500002000000000b20000200000000199000020000000014c000020000000006500002000000000180000200000000065000020000000014c000020000000019900002000000000b2000020000000006500002000000000b2000020000000019900002000000002780000200000000199000020000000014c00002000000001990000200000000278000,0x2000000001f0000020000000013f0000200000000104000020000000013f00002000000001f0000020000000013f000020000000008e0000200000000053000020000000008e000020000000013f00002000000001040000200000000053000020000000001800002000000000530000200000000104000020000000013f000020000000008e0000200000000053000020000000008e000020000000013f00002000000001f0000020000000013f0000200000000104000020000000013f00002000000001f0000,0x2000000001e0000020000000013080002000000000fb800020000000013080002000000001e00000200000000130800020000000008a0000200000000051000020000000008a000020000000013080002000000000fb80002000000000510000200000000018000020000000005100002000000000fb8000200000000130800020000000008a0000200000000051000020000000008a000020000000013080002000000001e0000020000000013080002000000000fb800020000000013080002000000001e0000,0x2000000000c8000020000000007d0000200000000064000020000000007d00002000000000c8000020000000007d000020000000003200002000000000190000200000000032000020000000007d00002000000000640000200000000019000020000000000000002000000000190000200000000064000020000000007d000020000000003200002000000000190000200000000032000020000000007d00002000000000c8000020000000007d0000200000000064000020000000007d00002000000000c8000,0x2000000002f800002000000001e9000020000000018c00002000000001e900002000000002f800002000000001e900002000000000d2000020000000007500002000000000d200002000000001e9000020000000018c000020000000007500002000000000180000200000000075000020000000018c00002000000001e900002000000000d2000020000000007500002000000000d200002000000001e900002000000002f800002000000001e9000020000000018c00002000000001e900002000000002f8000,0x20000000017400002000000000ed00002000000000c000002000000000ed000020000000017400002000000000ed00002000000000660000200000000039000020000000006600002000000000ed00002000000000c00000200000000039000020000000000c000020000000003900002000000000c000002000000000ed00002000000000660000200000000039000020000000006600002000000000ed000020000000017400002000000000ed00002000000000c000002000000000ed0000200000000174000]
private def costWord (i : Fin N) := costCodes[i.val]?.getD 0
set_option maxRecDepth 100000 in
theorem costTruth : ∀i : Fin N,costWord i=Wide.enc N (cnat i) := by decide +kernel
private def certifiedRound (bank : ℕ → BSpec) (m next : Array ℕ) (r : Round) :=
  let total:=(∑ i,ru r i)+(∑ s,rv r s)+groupBase bank r
  checkWide m r costWord && ordinaryOK bank m r &&
    coverBits m next r.exclusions Removed.i Removed.s &&
    r.exclusions.all (deltaEdge bank m r total)
theorem certifiedRound_sound (σ : Equiv.Perm (Cell 5)) (bank : ℕ → BSpec)
    (trusted : ∀id,work (bank id)=true) (m next : Array ℕ) (r : Round) (live : Live m (flatSeats σ))
    (big : 6149 < valuation 5 (lab σ)) (pass : certifiedRound bank m next r=true) : Live next (flatSeats σ) := by
  apply deltaRound_sound σ bank trusted m next r live big
  obtain ⟨t,es⟩:=Bool.and_eq_true_iff.mp pass
  obtain ⟨u,c⟩:=Bool.and_eq_true_iff.mp t
  obtain ⟨d,ordinary⟩:=Bool.and_eq_true_iff.mp u
  have dual : dualOk m r=true:=decide_eq_true (wide_price_sound m r costWord costTruth d)
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨dual,ordinary⟩,c⟩,es⟩

private def sIndex (i : ℕ) := let k:=ss i;fastProp (state k.a) (state k.b) (k.xs.toList.map decodeWhy)
private def rIndex (bank : ℕ → BSpec) (i : ℕ) := let k:=rr i;certifiedRound bank (state k.a) (state k.b) (decodeR k)
end Five

open Grid FiniteBounds
namespace Five

set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private def inSlice (k : ℕ) : Bool := if k%2=0 then decide (k/2 < 189) else decide (k/2 < 150)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem slice_follows (q : Equiv.Perm (Fin N)) (a b : ℕ) (xs : List ℕ)
    (steps : ∀k,inSlice k=true → Live (state (beginStep k)) q → Live (state (endStep k)) q)
    (inc : xs.all inSlice=true) (pass : linked a xs b=true) (live : Live (state a) q) : Live (state b) q := by
  induction xs generalizing a with
  | nil=>have eq : a=b:=of_decide_eq_true pass;exact eq ▸ live
  | cons k xs ih=>
    have ⟨both,tail⟩:=Bool.and_eq_true_iff.mp pass
    have e : beginStep k=a:=of_decide_eq_true (Bool.and_eq_true_iff.mp both).1
    have ⟨lk,ls⟩:=Bool.and_eq_true_iff.mp inc
    exact ih (endStep k) ls tail (steps k lk (e ▸ live))


set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem sliceBounds : ∀i:Fin 82,(ns i.val).steps.all inSlice=true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem slice_rejects (q : Equiv.Perm (Fin N))
    (steps : ∀k,inSlice k=true → Live (state (beginStep k)) q → Live (state (endStep k)) q)
    (nodes : ∀id < 82,nodeCheck ns id=true) (id : ℕ) (hi:id < 82) : ¬Live (state (ns id).start) q := by
  have bound:=sliceBounds
  induction id using Nat.strong_induction_on with
  | h id ih=>
    intro live
    obtain ⟨links,cases⟩:=Bool.and_eq_true_iff.mp (nodes id hi)
    have fin:=slice_follows q _ _ _ steps (bound ⟨id,hi⟩) links live
    exact end_reject q ns id (ns id) (ns id).action fin (fun t lt=>ih t lt (Nat.lt_trans lt hi)) cases


end Five

open Grid FiniteBounds
namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem pass82 (q : Equiv.Perm (Fin N)) (anchor : (q 23).val=0) (half : triangle (q 19))
    (steps : ∀k,inSlice k=true → Live (state (beginStep k)) q → Live (state (endStep k)) q) :
    Live (state (ns 81).start) q := by
  have first : (ns 172).steps.all inSlice=true := by decide +kernel
  have links : linked (ns 172).start (ns 172).steps (ns 172).last=true := by decide +kernel
  have good:=slice_follows q _ _ _ steps first links (base_fit q anchor)
  have yes : ∀s:Fin N,maskMem (state (ns 172).last) 19 s.val=true → triangle s → s=4 := by
    unfold triangle;decide +kernel
  have eq : q 19=4:=yes _ (good 19) half
  have d : dominatesPin (state (ns 172).last) (state (ns 81).start) 19 4=true := by decide +kernel
  apply enter_child q _ _ 19 good
  rwa [eq]


end Five

open Grid FiniteBounds
namespace Five

theorem stepS (q : Equiv.Perm (Fin N)) (sort : Sorted q) (j : ℕ) (ok : sIndex j=true)
    (lv : Live (state (ss j).a) q) : Live (state (ss j).b) q := by
  unfold sIndex at ok
  exact fastProp_live q sort (state (ss j).a) (state (ss j).b) ((ss j).xs.toList.map decodeWhy) ok lv
theorem stepR (ρ : Equiv.Perm (Cell 5)) (bank : ℕ → BSpec) (trust : ∀id,work (bank id)=true)
    (large : 6149 < valuation 5 (lab ρ)) (j : ℕ) (ok : rIndex bank j=true)
    (lv : Live (state (rr j).a) (flatSeats ρ)) : Live (state (rr j).b) (flatSeats ρ) := by
  unfold rIndex at ok
  exact certifiedRound_sound ρ bank trust (state (rr j).a) (state (rr j).b) (decodeR (rr j)) lv large ok

theorem assembleSteps (ρ : Equiv.Perm (Cell 5)) (bank : ℕ → BSpec) (trust : ∀id,work (bank id)=true)
    (large : 6149 < valuation 5 (lab ρ)) (sort : Sorted (flatSeats ρ))
    (ssOK : ∀i,i < 189 → sIndex i=true) (rrOK : ∀i,i < 150 → rIndex bank i=true)
    (k : ℕ) (range : inSlice k=true) (lv : Live (state (beginStep k)) (flatSeats ρ)) :
    Live (state (endStep k)) (flatSeats ρ) := by
  by_cases b:k%2=0
  · unfold beginStep at lv;rw [if_pos b] at lv;unfold endStep;rw [if_pos b]
    unfold inSlice at range;rw [if_pos b] at range
    exact stepS _ sort _ (ssOK _ (of_decide_eq_true range)) lv
  · unfold beginStep at lv;rw [if_neg b] at lv;unfold endStep;rw [if_neg b]
    unfold inSlice at range;rw [if_neg b] at range
    exact stepR ρ bank trust large _ (rrOK _ (of_decide_eq_true range)) lv

theorem finishOriented (bank : ℕ → BSpec) (trust : ∀id,work (bank id)=true)
    (ssOK : ∀i,i < 189 → sIndex i=true) (rrOK : ∀i,i < 150 → rIndex bank i=true)
    (nodes : ∀i,i < 82 → nodeCheck ns i=true) (σ : Equiv.Perm (Cell 5)) : valuation 5 (lab σ) ≤ 6149 := by
  apply le_of_not_gt
  intro large
  obtain ⟨ρ,big,anchor,half,sort⟩:=normalizationD4 σ large
  have steps:=assembleSteps ρ bank trust big sort ssOK rrOK
  exact (slice_rejects (flatSeats ρ) steps nodes 81 (by decide)) (pass82 (flatSeats ρ) anchor half steps)
end Five

open FiniteBounds Packed
namespace Five
private def block0 : List BSpec := [⟨0,#[33554431,33554431,33554431,33554431,33554431,33554431,33554431,33554431,33554431,33554431,33554431,33554431],some (-476501:ℤ),[(6,[(2,16721920),(10,16721920),(14,16721920),(22,16721920)]),(7,[(2,16713045),(10,16713045),(14,16713045),(22,16713045)]),(8,[(24,16710997)])]⟩,⟨1,#[33554431,33554431,33554431,33554431,33554431,33554431,33554431,33554431],some (-385024:ℤ),[(6,[(2,16761514),(10,16761514),(14,16761514),(22,16761514)])]⟩,⟨2,#[33554431,33554431,33554431,33554431,33554431],some (-229376:ℤ),[(2,[(1,16740352),(5,16740352),(9,16740352),(19,16740352),(21,16740352)])]⟩,⟨3,#[33554431,33554431,33554431],some (-147456:ℤ),[]⟩,⟨4,#[33554431,33554431],some (-73728:ℤ),[(1,[(6,16728064),(8,16728064),(16,16728064),(18,16728064)])]⟩,⟨5,#[33554431,33554431],some (-77824:ℤ),[(1,[(7,16736939),(11,16736939),(13,16736939),(17,16736939)])]⟩,⟨0,#[33554428,16777214,1,33554430,33554430,33554430,33554430,33554430,33554430,33554430,33554430,33554430],none,[(0,[(2,16654336),(5,16624640),(10,16654336)]),(1,[(1,16654336),(2,16651264),(5,16654336),(10,16651264)])]⟩,⟨1,#[1,33554430,33554430,33554430,33554430,33554430,33554430,33554430],none,[(1,[(4,16510293),(20,16510293)])]⟩,⟨2,#[33554430,33554430,16777214,33554430,33554428],none,[(1,[(24,16713045)])]⟩,⟨0,#[15254016,6865416,1,15583086,16777216,1048592,469440,15255086,16303678,15255086,12091962,15255086],some (-479573:ℤ),[(3,[(6,16690176),(9,16684032),(14,16657408),(18,16608256),(19,16585728),(21,16684032),(22,16657408),(23,16585728)])]⟩,⟨1,#[1,16777216,15255086,12091962,4539716,15255086,15255086,15255086],some (-388437:ℤ),[]⟩,⟨2,#[1048592,16303678,7194478,15255086,15583084],none,[(1,[(1,16629760),(2,16695296),(5,16629760),(10,16695296),(14,16695296),(19,16629760),(22,16695296),(23,16629760)]),(4,[(3,16749909),(5,16749909),(9,16749909),(15,16749909),(19,16749909),(21,16749909),(23,16749909)])]⟩,⟨4,#[12091962,15255086],none,[(1,[(2,16724480),(10,16724480),(14,16724480),(22,16724480)])]⟩,⟨5,#[15255086,15583086],some (-78507:ℤ),[(1,[(6,16736256),(8,16736256),(16,16736256),(18,16736256)])]⟩,⟨0,#[15254016,6865416,1,2197358,16777216,1048592,469440,15255086,3179032,15255086,12091962,15255086],some (-481621:ℤ),[]⟩,⟨3,#[15255086,4539716,15255086],none,[(0,[(2,16752640),(10,16752640),(14,16752640),(22,16752640)]),(2,[(2,16752640),(10,16752640),(14,16752640),(22,16752640)])]⟩,⟨0,#[15254016,6865416,1,2197358,16777216,16,469440,15255086,3179016,15255086,12091946,15255086],none,[(0,[(22,16687104),(23,16655360)]),(1,[(3,16651264)]),(3,[(1,16684032),(2,16655360),(3,16585728),(8,16606208),(9,16552960)])]⟩,⟨2,#[16,3179016,7194478,15255086,15583084],none,[(1,[(3,16367616),(9,16367616)])]⟩,⟨1,#[1,16777216,15222318,1048576,4539716,15222318,15222318,15222318],none,[(2,[(1,16703488),(5,16637952),(10,16608597),(19,16703488),(21,16572416),(22,16608597),(23,16637952)])]⟩,⟨2,#[16,32768,7161710,15222318,15550316],none,[(2,[(5,16729429)])]⟩,⟨3,#[15222318,4539716,15222318],none,[(1,[(2,16752640),(18,16752640)])]⟩,⟨4,#[1048576,15222318],none,[(1,[(1,16556032),(2,16678912),(5,16359424),(10,16285696),(14,16678912),(19,16556032),(21,16162816),(22,16285696),(23,16359424)])]⟩,⟨5,#[15222318,15550318],none,[(1,[(9,16695296)])]⟩,⟨1,#[1,16777216,16908,1048576,4539716,520,15222318,15222318],none,[(7,[(2,16760832),(10,16760832),(14,16760832),(22,16760832)])]⟩,⟨1,#[1,16777216,16908,1048576,4539716,520,15222318,11010602],none,[(2,[(2,16731477),(14,16731477)]),(6,[(2,16749909),(10,16749909),(14,16749909),(22,16749909)])]⟩,⟨0,#[6815744,2637824,1,2163810,16777216,16,469440,8,32768,15221798,1048576,15221798],none,[(3,[(16,16667648),(21,16638976)]),(9,[(21,16704512)])]⟩,⟨1,#[1,16777216,8,1048576,4539716,512,15221798,11010082],none,[(4,[(6,16752640),(8,16752640),(10,16752640),(22,16752640)])]⟩,⟨3,#[15221798,4539716,11010082],none,[(1,[(6,16752640),(10,16752640),(22,16752640)])]⟩,⟨5,#[15221798,15549798],none,[(0,[(21,16736256)]),(1,[(16,16674816),(21,16695296)])]⟩,⟨0,#[6815744,16384,1,1122,16777216,16,469440,8,32768,15205414,1048576,15205414],some (-485717:ℤ),[(0,[(19,16520192)]),(3,[(1,16638976),(5,16688128),(6,16667648)]),(6,[(7,16708608),(11,16708608),(13,16708608),(17,16708608)]),(9,[(5,16708608),(19,16708608)])]⟩,⟨2,#[16,32768,7144806,15205414,15533412],none,[(2,[(5,16723968)]),(3,[(22,16733525)])]⟩,⟨3,#[15205414,4523332,11010082],none,[(0,[(21,16728064)]),(1,[(22,16728064)]),(2,[(21,16752640)])]⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem block0_checked : block0.all work=true := by decide +kernel
end Five

open FiniteBounds Packed
namespace Five
private def block1 : List BSpec := [⟨5,#[15205414,13370726],none,[(0,[(10,16695296)]),(1,[(10,16736256)])]⟩,⟨1,#[1,16777216,8,1048576,4523332,512,8913958,8912930],none,[(4,[(2,16749909),(18,16752640)])]⟩,⟨2,#[16,32768,5047654,8913958,13436260],none,[(2,[(1,16723968),(19,16723968)])]⟩,⟨5,#[13107238,13370726],none,[(1,[(8,16674816)])]⟩,⟨1,#[1,16777216,8,1048576,4523328,512,8913956,2],none,[(4,[(8,16703488)]),(6,[(2,16684373),(5,16703488),(10,16717141)])]⟩,⟨2,#[16,32768,5047652,8913956,13436256],none,[(4,[(22,16733525)])]⟩,⟨3,#[13108260,329028,2],none,[(0,[(2,16556032),(5,16580608),(10,16654336)]),(1,[(2,16678912),(6,16728064),(10,16728064)])]⟩,⟨5,#[13107236,13370468],none,[(0,[(23,16736256)]),(1,[(23,16695296)])]⟩,⟨0,#[2097152,16384,1,1056,16777216,16,328000,8,32768,13107200,1048576,13107236],none,[(11,[(19,16692224),(22,16675840),(23,16675840)])]⟩,⟨2,#[16,32768,5047652,8912896,13436256],none,[(2,[(18,16744448),(19,16707584)]),(4,[(18,16728064),(19,16707584),(23,16707584)])]⟩,⟨1,#[1,16777216,8,1048576,4523072,512,524288,2],some (-404821:ℤ),[]⟩,⟨3,#[8388608,328000,2],some (-196608:ℤ),[]⟩,⟨5,#[4194340,4457572],none,[(0,[(5,16736256)]),(1,[(5,16531456),(6,16674816),(10,16429056)])]⟩,⟨0,#[2097152,16384,1,1056,16777216,16,328000,8,32768,4718592,1048576,4718628],some (-493909:ℤ),[]⟩,⟨2,#[16,32768,329060,8388608,4523360],none,[(2,[(6,16728064),(16,16728064)]),(4,[(6,16728064)])]⟩,⟨3,#[4718592,328000,2],none,[(1,[(6,16678912)])]⟩,⟨2,#[16,32768,329028,8388608,4523328],none,[(2,[(16,16728064),(18,16728064)]),(4,[(18,16728064),(22,16728064)])]⟩,⟨3,#[524288,327936,2],none,[(1,[(8,16580608),(18,16678912)])]⟩,⟨1,#[1,16777216,8,1048576,262208,512,8388608,2],some (-421205:ℤ),[]⟩,⟨2,#[16,32768,263492,8388608,4457792],none,[(2,[(2,16728064)])]⟩,⟨0,#[2097152,16384,1,1056,16777216,16,328000,8,32768,4194304,1048576,524324],none,[(6,[(6,16675840),(16,16659456),(18,16692224)]),(11,[(5,16667648)])]⟩,⟨3,#[4194304,327936,2],some (-172032:ℤ),[(1,[(16,16654336)])]⟩,⟨5,#[524324,787556],none,[(0,[(2,16674816)]),(1,[(2,16572416)])]⟩,⟨1,#[1,16777216,8,1048576,4522304,512,8912902,32],none,[(6,[(1,16703488),(2,16717141)])]⟩,⟨3,#[13107206,328004,32],none,[(0,[(1,16580608),(2,16654336),(19,16728064)]),(1,[(2,16728064)])]⟩,⟨5,#[13107206,13369414],none,[(0,[(19,16736256)]),(1,[(19,16674816)])]⟩,⟨0,#[2097152,16384,1,1024,16777216,16,328000,8,32768,12582912,1048576,13107206],none,[(11,[(19,16675840),(22,16651264),(23,16643072)])]⟩,⟨2,#[16,32768,5046598,8912896,13435204],none,[(2,[(19,16658432)]),(4,[(19,16678912),(23,16707584)])]⟩,⟨3,#[12582912,328000,32],none,[(1,[(6,16678912),(16,16580608),(18,16678912)])]⟩,⟨0,#[2097152,16384,1,1024,16777216,16,327744,8,32768,12582912,1048576,6],some (-502101:ℤ),[]⟩,⟨2,#[16,32768,327750,524288,4522052],none,[(2,[(18,16695296)]),(4,[(18,16695296)])]⟩,⟨5,#[6,12845126],none,[(1,[(1,16039936),(2,16101376),(6,16347136)])]⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem block1_checked : block1.all work=true := by decide +kernel
end Five

open FiniteBounds Packed
namespace Five
private def block2 : List BSpec := [⟨0,#[2097152,16384,1,1024,16777216,16,327744,8,32768,8388608,1048576,2],some (-510293:ℤ),[]⟩,⟨2,#[16,32768,4,524288,4259904],some (-262144:ℤ),[]⟩,⟨5,#[2,4456448],some (-98987:ℤ),[]⟩,⟨0,#[2097152,16384,1,1056,16777216,16,328000,8,32768,12583974,1048576,12582950],none,[(6,[(6,16700416),(16,16684032),(18,16700416)]),(9,[(10,16675840)])]⟩,⟨1,#[1,16777216,8,1048576,4523328,512,8389670,524288],none,[(4,[(8,16717141)]),(6,[(1,16752640),(2,16717141),(23,16703488)])]⟩,⟨3,#[12583974,329028,524288],none,[(0,[(5,16728064),(22,16654336),(23,16580608)]),(1,[(18,16728064)])]⟩,⟨5,#[12582950,12846182],none,[(0,[(5,16736256)]),(1,[(5,16674816),(10,16572416)])]⟩,⟨0,#[2097152,16384,1,1056,16777216,16,328000,8,32768,6,1048576,12582950],some (-493909:ℤ),[(3,[(5,16679936)]),(11,[(1,16675840),(5,16667648)])]⟩,⟨2,#[16,32768,4523366,1058,12911972],none,[(2,[(2,16717141),(6,16684373),(8,16749909),(10,16678912),(16,16744448)]),(4,[(2,16667989),(6,16667989),(10,16629760),(16,16728064)])]⟩,⟨3,#[6,329028,524288],none,[(1,[(2,16531456),(6,16678912),(8,16580608)])]⟩,⟨5,#[12582916,12845126],none,[(1,[(18,16674816),(23,16695296)])]⟩,⟨0,#[2097152,16384,1,1056,16777216,16,328000,8,32768,2,1048576,12582916],none,[(6,[(6,16675840),(16,16659456)]),(11,[(2,16684032)])]⟩,⟨2,#[16,32768,4522240,1056,12910592],none,[(2,[(16,16695296),(22,16728064)]),(4,[(16,16695296),(22,16733525)])]⟩,⟨3,#[2,66560,524288],none,[(1,[(10,16728064)])]⟩,⟨1,#[1,16777216,8,1048576,262208,512,1056,524288],some (-407552:ℤ),[]⟩,⟨3,#[4,66560,524288],some (-172032:ℤ),[]⟩,⟨0,#[2097152,16384,1,1056,16777216,16,328000,8,32768,4719654,1048576,4718630],some (-493909:ℤ),[]⟩,⟨1,#[1,16777216,8,1048576,4523328,512,525350,8388608],none,[(6,[(19,16703488)])]⟩,⟨2,#[16,32768,853350,525350,5047652],none,[(3,[(2,16733525),(10,16733525)])]⟩,⟨3,#[4719654,329028,8388608],none,[(0,[(1,16728064),(19,16580608),(22,16654336)]),(1,[(18,16728064)])]⟩,⟨5,#[4718630,4981862],none,[(0,[(1,16736256)]),(1,[(1,16695296)])]⟩,⟨0,#[2097152,16384,1,1056,16777216,16,328000,8,32768,1060,1048576,4718630],none,[(11,[(1,16675840),(5,16667648)])]⟩,⟨2,#[16,32768,329028,34,4523328],none,[(2,[(2,16629760),(6,16629760),(10,16629760)]),(4,[(6,16629760),(8,16695296),(10,16629760),(16,16728064)])]⟩,⟨1,#[1,16777216,8,1048576,328000,512,2,8388608],none,[(4,[(6,16736256),(8,16703488),(18,16736256)])]⟩,⟨2,#[16,32768,327936,2,4521984],none,[(2,[(8,16695296)]),(4,[(18,16728064)])]⟩,⟨5,#[4718596,4981860],none,[(1,[(18,16674816),(19,16531456)])]⟩,⟨2,#[16,32768,327680,2,4194304],none,[(2,[(16,16695296)])]⟩,⟨5,#[524288,1124],none,[(1,[(2,16572416)])]⟩,⟨0,#[2097152,16384,1,1056,16777216,16,65856,8,32768,4,1048576,524288],some (-502101:ℤ),[]⟩,⟨3,#[4,66880,8388608],some (-172032:ℤ),[(1,[(8,16654336)])]⟩,⟨3,#[32,4,8388608],some (-196608:ℤ),[]⟩,⟨5,#[524288,64],some (-98987:ℤ),[]⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem block2_checked : block2.all work=true := by decide +kernel
end Five

open FiniteBounds Packed
namespace Five
private def block3 : List BSpec := [⟨0,#[2097152,16384,1,32,16777216,16,256,8,32768,1024,1048576,524288],some (-522581:ℤ),[]⟩,⟨3,#[1024,4,8388608],some (-172032:ℤ),[]⟩,⟨0,#[4194304,16384,1,1056,16777216,16,328000,8,32768,8913958,1048576,11010086],some (-527701:ℤ),[(3,[(5,16654336)]),(6,[(18,16666624)])]⟩,⟨2,#[16,32768,2950502,11011110,11339108],none,[(3,[(1,16744448)])]⟩,⟨5,#[11010086,9176422],none,[(1,[(2,16736256)])]⟩,⟨2,#[16,32768,6636902,14697510,15025508],none,[(2,[(1,16729429)])]⟩,⟨3,#[14697510,4539716,10485794],none,[(1,[(16,16752640)])]⟩,⟨5,#[14697510,12862822],none,[(0,[(5,16736256)]),(1,[(5,16695296)])]⟩,⟨1,#[1,16777216,8,1048576,4539716,512,12600358,8388642],none,[(4,[(18,16752640)])]⟩,⟨2,#[16,32768,4539750,12600358,12928356],none,[(2,[(6,16733525)]),(4,[(6,16733525)])]⟩,⟨3,#[12600358,4539716,8388642],none,[(0,[(1,16728064)]),(1,[(14,16752640)])]⟩,⟨5,#[12600358,12862790],none,[(1,[(8,16674816)])]⟩,⟨1,#[1,16777216,8,1048576,4539716,512,12600356,2],none,[(4,[(6,16736256),(8,16717141),(18,16749909)]),(6,[(5,16703488)])]⟩,⟨3,#[12600356,4539716,2],some (-172032:ℤ),[(0,[(2,16654336),(5,16580608),(10,16654336),(23,16728064)]),(1,[(2,16678912),(6,16728064),(10,16678912)])]⟩,⟨5,#[12600356,12862532],none,[(0,[(23,16736256)]),(1,[(23,16695296)])]⟩,⟨0,#[2097152,524288,1,1056,16777216,16,328000,8,32768,4210688,1048576,4211748],some (-489813:ℤ),[(11,[(22,16692224)])]⟩,⟨2,#[16,32768,345412,8388608,4539712],none,[(2,[(14,16728064),(16,16728064),(18,16728064)]),(4,[(14,16728064),(18,16728064),(22,16728064)])]⟩,⟨3,#[4210688,4538688,2],none,[(1,[(6,16654336)])]⟩,⟨5,#[4211748,4473924],none,[(1,[(6,16674816)])]⟩,⟨0,#[2097152,524288,1,32,16777216,16,262464,8,32768,4210688,1048576,17412],some (-493909:ℤ),[]⟩,⟨2,#[16,32768,260,8388608,1280],none,[(2,[(2,16728064)]),(4,[(8,16629760)])]⟩,⟨5,#[17412,4211716],none,[(1,[(2,16429056)])]⟩,⟨0,#[2097152,524288,1,32,16777216,16,64,8,32768,4210688,1048576,4],some (-510293:ℤ),[]⟩,⟨3,#[4210688,262144,2],none,[(0,[(14,16654336)])]⟩,⟨5,#[4,4210688],none,[(1,[(14,16429056)])]⟩,⟨0,#[2097152,524288,1,1090,16777216,16,469440,8,32768,12600326,1048576,12600326],none,[(3,[(1,16675840)])]⟩,⟨1,#[1,16777216,8,1048576,4539716,512,12600326,32],some (-404821:ℤ),[(4,[(2,16736256),(10,16736256)]),(6,[(1,16703488),(2,16717141),(10,16717141)])]⟩,⟨2,#[16,32768,4539718,12600326,12928324],none,[(2,[(14,16733525)]),(3,[(14,16733525),(22,16733525)]),(4,[(14,16733525)])]⟩,⟨3,#[12600326,4539716,32],none,[(0,[(2,16654336),(10,16654336)]),(1,[(6,16678912)])]⟩,⟨0,#[2097152,524288,1,1024,16777216,16,328000,8,32768,4210688,1048576,4210694],some (-489813:ℤ),[]⟩,⟨2,#[16,32768,344388,8388608,4538688],none,[(2,[(8,16728064),(16,16728064),(18,16728064)]),(4,[(8,16728064),(18,16728064),(22,16728064)])]⟩,⟨3,#[4210688,327936,32],some (-172032:ℤ),[]⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem block3_checked : block3.all work=true := by decide +kernel
end Five

open FiniteBounds Packed
namespace Five
private def block4 : List BSpec := [⟨5,#[4210694,4472902],none,[(0,[(1,16736256)]),(1,[(1,16695296),(14,16572416)])]⟩,⟨1,#[1,16777216,8,1048576,4539716,512,4211750,8388608],none,[(4,[(14,16736256)]),(6,[(14,16717141),(22,16717141)])]⟩,⟨2,#[16,32768,345446,4211750,4539748],none,[(2,[(8,16733525),(16,16733525)]),(3,[(2,16733525),(10,16733525)]),(4,[(14,16733525),(16,16733525)])]⟩,⟨3,#[4211750,4539716,8388608],none,[(0,[(14,16654336),(22,16654336)]),(1,[(14,16728064),(18,16728064),(22,16678912)])]⟩,⟨5,#[4211750,4473926],none,[(0,[(1,16736256)]),(1,[(1,16695296),(6,16674816)])]⟩,⟨0,#[2097152,524288,1,1122,16777216,16,469440,8,32768,1062,1048576,4211750],none,[(11,[(1,16696320),(5,16679936),(10,16679936)])]⟩,⟨1,#[1,16777216,8,1048576,4523332,512,34,8388608],none,[(4,[(2,16736256)])]⟩,⟨2,#[16,32768,345446,34,4539748],none,[(2,[(1,16527360),(2,16629760),(5,16527360),(6,16629760),(10,16629760)]),(4,[(2,16596992),(5,16547840),(6,16629760),(8,16695296),(10,16629760)])]⟩,⟨1,#[1,16777216,8,1048576,4523328,512,2,8388608],none,[(4,[(8,16703488)])]⟩,⟨2,#[16,32768,344320,2,4538368],none,[(2,[(8,16695296),(14,16728064)]),(4,[(14,16695296),(18,16728064)])]⟩,⟨3,#[1060,329028,8388608],none,[(1,[(18,16678912)])]⟩,⟨5,#[4211716,4473860],none,[(1,[(18,16674816)])]⟩,⟨0,#[2097152,524288,1,32,16777216,16,469440,8,32768,4,1048576,4211712],some (-493909:ℤ),[(6,[(6,16692224)])]⟩,⟨5,#[4211712,4211712],none,[(0,[(22,16429056)]),(1,[(22,16429056)])]⟩,⟨0,#[2097152,524288,1,32,16777216,16,256,8,32768,4,1048576,16384],some (-510293:ℤ),[]⟩,⟨0,#[2097152,524288,1,1088,16777216,16,469440,8,32768,32,1048576,4211716],none,[(6,[(7,16704512),(11,16679936),(17,16688128)]),(11,[(10,16622592)])]⟩,⟨3,#[32,66884,8388608],none,[(1,[(2,16728064),(6,16678912),(10,16531456),(16,16580608)])]⟩,⟨0,#[2097152,524288,1,1088,16777216,16,335936,8,32768,32,1048576,4210692],some (-489813:ℤ),[(11,[(22,16655360)])]⟩,⟨5,#[4210692,4211716],none,[(1,[(14,16429056)])]⟩,⟨5,#[16388,4195332],none,[(1,[(2,16429056)])]⟩,⟨0,#[2097152,524288,1,1088,16777216,16,335936,8,32768,32,1048576,4],some (-514389:ℤ),[]⟩,⟨2,#[16,32768,16384,2,4521984],some (-262144:ℤ),[(4,[(16,16695296),(18,16629760)])]⟩,⟨5,#[4,4195328],none,[(1,[(10,16429056)])]⟩,⟨0,#[2097152,524288,1,32,16777216,16,469440,8,32768,1024,1048576,4210692],some (-493909:ℤ),[(6,[(6,16675840),(16,16659456),(18,16692224)]),(11,[(2,16675840),(22,16659456)])]⟩,⟨3,#[1024,65860,8388608],some (-172032:ℤ),[(1,[(6,16654336),(16,16457728)])]⟩,⟨5,#[4210692,4210692],none,[(0,[(14,16429056)]),(1,[(14,16429056)])]⟩,⟨1,#[1,16777216,8,1048576,4523328,512,32,8388608],some (-404821:ℤ),[]⟩,⟨3,#[1030,329028,8388608],some (-172032:ℤ),[]⟩,⟨0,#[4194304,524288,1,1122,16777216,16,469440,8,32768,10503206,1048576,10503206],some (-515413:ℤ),[(3,[(1,16625664),(6,16637952)])]⟩,⟨5,#[10503206,8668486],none,[(0,[(2,16695296)]),(1,[(2,16736256)])]⟩,⟨0,#[4194304,524288,1,1056,16777216,16,328000,8,32768,10485794,1048576,8406018],none,[(9,[(21,16662528)]),(11,[(10,16658432)])]⟩,⟨2,#[16,32768,4,10485794,345408],none,[(3,[(1,16498688),(5,16596992)]),(4,[(6,16695296),(8,16695296),(10,16728064),(14,16728064)])]⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem block4_checked : block4.all work=true := by decide +kernel
end Five

open FiniteBounds Packed
namespace Five
private def block5 : List BSpec := [⟨1,#[1,16777216,8,1048576,328000,512,10485760,10485794],none,[(7,[(21,16736256),(23,16736256)])]⟩,⟨3,#[8388642,16640,10485794],none,[(2,[(1,16728064)])]⟩,⟨5,#[8404994,8406018],none,[(1,[(14,16572416)])]⟩,⟨0,#[4194304,524288,1,1024,16777216,16,328000,8,32768,8388610,1048576,8404994],some (-523605:ℤ),[]⟩,⟨1,#[1,16777216,8,1048576,328000,512,2097152,32],some (-404821:ℤ),[]⟩,⟨0,#[4194304,2097152,1,1122,16777216,16,469440,8,32768,8930342,1048576,8930342],some (-691541:ℤ),[]⟩,⟨3,#[8930342,345412,8912930],none,[(1,[(14,16728064)])]⟩,⟨0,#[6815744,2637824,1,2163810,16777216,16,469440,512,32768,15221798,1048576,15221798],none,[(3,[(16,16667648),(21,16638976)]),(6,[(16,16708608)]),(9,[(10,16708608),(21,16708608),(22,16708608),(23,16708608)]),(11,[(5,16712704),(22,16708608),(23,16708608)])]⟩,⟨1,#[1,16777216,512,1048576,4539716,8,15221798,11010082],none,[(4,[(6,16752640),(8,16752640),(10,16752640),(22,16752640)])]⟩,⟨0,#[6815744,16384,1,1122,16777216,16,469440,512,32768,15205414,1048576,15205414],some (-485717:ℤ),[(0,[(19,16520192)]),(3,[(1,16638976),(5,16688128),(6,16667648)]),(6,[(7,16708608),(8,16708608),(11,16708608),(13,16700416),(17,16700416),(18,16708608)]),(9,[(1,16708608),(10,16692224)])]⟩,⟨3,#[13107238,329028,11010082],none,[(1,[(2,16728064)])]⟩,⟨1,#[1,16777216,512,1048576,4523332,8,8913958,8912930],none,[(4,[(2,16749909),(18,16752640)])]⟩,⟨1,#[1,16777216,512,1048576,4523328,8,8913956,2],none,[(4,[(6,16736256),(8,16703488),(18,16736256)]),(6,[(2,16684373),(5,16703488),(10,16717141)])]⟩,⟨3,#[13107236,329024,2],none,[(0,[(2,16556032),(5,16580608),(23,16728064)]),(1,[(10,16728064)])]⟩,⟨0,#[2097152,16384,1,1056,16777216,16,328000,512,32768,4718592,1048576,13107236],none,[(11,[(19,16659456),(22,16655360),(23,16647168)])]⟩,⟨5,#[36,4981860],none,[(1,[(2,16244736),(5,16203776),(6,16347136),(10,16429056)])]⟩,⟨2,#[16,32768,329056,8388608,4523328],none,[(4,[(22,16695296)])]⟩,⟨5,#[4,4980736],none,[(1,[(18,16674816),(19,16531456)])]⟩,⟨1,#[1,16777216,512,1048576,263232,8,8388608,2],some (-404821:ℤ),[]⟩,⟨0,#[2097152,16384,1,32,16777216,16,262464,512,32768,524288,1048576,4],some (-514389:ℤ),[(6,[(8,16671744),(18,16671744)])]⟩,⟨0,#[2097152,16384,1,1024,16777216,16,328000,512,32768,4718592,1048576,32],some (-493909:ℤ),[(6,[(16,16659456)]),(9,[(22,16675840)])]⟩,⟨2,#[16,32768,4,8388608,4522304],none,[(4,[(6,16695296),(8,16629760),(18,16695296)])]⟩,⟨5,#[32,4980736],none,[(1,[(22,16572416)])]⟩,⟨2,#[16,32768,4,8388608,4194304],some (-262144:ℤ),[]⟩,⟨5,#[32,262144],some (-98987:ℤ),[]⟩,⟨1,#[1,16777216,512,1048576,4522304,8,8912902,32],none,[(6,[(1,16703488),(2,16717141),(23,16752640)])]⟩,⟨3,#[13107206,328000,32],none,[(0,[(1,16580608),(2,16654336),(19,16728064)]),(1,[(6,16728064),(16,16728064),(18,16728064)])]⟩,⟨0,#[2097152,16384,1,1024,16777216,16,328000,512,32768,13107200,1048576,13107206],none,[(11,[(19,16659456),(22,16651264),(23,16643072)])]⟩,⟨0,#[2097152,16384,1,1024,16777216,16,328000,512,32768,13107200,1048576,2],some (-493909:ℤ),[(9,[(22,16700416)])]⟩,⟨2,#[16,32768,4,8912896,4522304],none,[(4,[(6,16695296),(8,16629760),(18,16695296)])]⟩,⟨0,#[2097152,16384,1,1024,16777216,16,327744,512,32768,8388608,1048576,2],some (-510293:ℤ),[]⟩,⟨2,#[16,32768,4,524288,4259840],some (-262144:ℤ),[]⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem block5_checked : block5.all work=true := by decide +kernel
end Five

open FiniteBounds Packed
namespace Five
private def block6 : List BSpec := [⟨2,#[16,32768,2,8912896,4522304],some (-266240:ℤ),[(4,[(6,16658432),(8,16658432)])]⟩,⟨5,#[4,12845056],none,[(1,[(23,16695296)])]⟩,⟨0,#[2097152,16384,1,1056,16777216,16,328000,512,32768,12582950,1048576,12582950],some (-493909:ℤ),[(11,[(5,16692224)])]⟩,⟨1,#[1,16777216,512,1048576,4523328,8,8389670,524288],none,[(4,[(8,16717141)]),(6,[(2,16717141),(23,16703488)])]⟩,⟨3,#[12582950,329024,524288],none,[(0,[(5,16728064),(22,16654336),(23,16580608)]),(1,[(6,16728064),(8,16728064),(18,16728064)])]⟩,⟨2,#[16,32768,329028,1058,4523328],none,[(2,[(2,16667989),(6,16667989),(8,16733525),(10,16629760)]),(3,[(10,16733525)]),(4,[(6,16667989),(10,16629760),(16,16728064)])]⟩,⟨0,#[2097152,16384,1,32,16777216,16,328000,512,32768,4,1048576,12582912],some (-514389:ℤ),[]⟩,⟨1,#[1,16777216,512,1048576,327744,8,2,524288],some (-404821:ℤ),[]⟩,⟨3,#[4,1024,524288],some (-172032:ℤ),[]⟩,⟨5,#[12582912,12845120],some (-98987:ℤ),[]⟩,⟨1,#[1,16777216,512,1048576,262208,8,32,524288],some (-421205:ℤ),[]⟩,⟨2,#[16,32768,262400,32,4456448],none,[(4,[(22,16728064)])]⟩,⟨1,#[1,16777216,512,1048576,4523328,8,525350,8388608],none,[(6,[(19,16703488)])]⟩,⟨3,#[4718630,329024,8388608],none,[(0,[(1,16728064),(19,16580608),(22,16556032)]),(1,[(18,16728064)])]⟩,⟨0,#[2097152,16384,1,1056,16777216,16,328000,512,32768,36,1048576,4718630],some (-493909:ℤ),[(6,[(16,16692224)]),(11,[(5,16692224)])]⟩,⟨2,#[16,32768,853350,34,5047652],none,[(2,[(1,16576512),(2,16629760),(6,16678912),(10,16678912)]),(4,[(2,16596992),(6,16658432),(8,16695296),(10,16658432),(16,16728064)])]⟩,⟨1,#[1,16777216,512,1048576,328000,8,2,8388608],none,[(4,[(6,16736256),(8,16703488),(18,16736256)])]⟩,⟨2,#[16,32768,852224,2,4456448],none,[(2,[(8,16695296)]),(4,[(18,16728064)])]⟩,⟨2,#[16,32768,851968,2,4194304],none,[(2,[(16,16695296)])]⟩,⟨0,#[2097152,16384,1,1056,16777216,16,328000,512,32768,4,1048576,524320],none,[(6,[(8,16692224),(18,16692224)])]⟩,⟨0,#[2097152,16384,1,1024,16777216,16,328000,512,32768,4,1048576,2],some (-502101:ℤ),[]⟩,⟨1,#[1,16777216,512,1048576,328000,8,32,8388608],some (-404821:ℤ),[]⟩,⟨3,#[4,65856,8388608],some (-172032:ℤ),[]⟩,⟨5,#[2,4980800],some (-98987:ℤ),[]⟩,⟨0,#[4194304,16384,1,1056,16777216,16,328000,512,32768,8912934,1048576,11010086],some (-527701:ℤ),[(3,[(5,16654336)]),(6,[(8,16666624),(16,16666624)]),(11,[(5,16666624),(23,16666624)])]⟩,⟨1,#[1,16777216,512,1048576,4539716,8,12600358,8388642],none,[(4,[(18,16752640)])]⟩,⟨1,#[1,16777216,512,1048576,4539716,8,12600356,2],none,[(4,[(6,16736256),(8,16717141)]),(6,[(5,16703488)])]⟩,⟨0,#[2097152,524288,1,1056,16777216,16,328000,512,32768,4210688,1048576,4211748],none,[(6,[(18,16692224)]),(11,[(14,16692224),(22,16675840)])]⟩,⟨1,#[1,16777216,512,1048576,327680,8,8388608,2],none,[(4,[(18,16736256)])]⟩,⟨0,#[2097152,524288,1,32,16777216,16,320,512,32768,4210688,1048576,1028],some (-493909:ℤ),[]⟩,⟨0,#[2097152,524288,1,32,16777216,16,64,512,32768,4210688,1048576,4],none,[(9,[(22,16692224)])]⟩,⟨1,#[1,16777216,512,1048576,4539716,8,12600326,32],some (-404821:ℤ),[(4,[(2,16736256),(10,16736256)]),(6,[(1,16703488),(2,16717141),(10,16717141)])]⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem block6_checked : block6.all work=true := by decide +kernel
end Five

open FiniteBounds Packed
namespace Five
private def block7 : List BSpec := [⟨0,#[2097152,524288,1,1026,16777216,16,328000,512,32768,16384,1048576,4195334],none,[(6,[(18,16696320)])]⟩,⟨3,#[16384,327936,32],some (-172032:ℤ),[(1,[(8,16654336)])]⟩,⟨5,#[4195334,4457542],none,[(0,[(1,16736256),(10,16674816)]),(1,[(10,16429056)])]⟩,⟨1,#[1,16777216,512,1048576,4539716,8,4211750,8388608],none,[(4,[(14,16736256)]),(6,[(14,16717141),(22,16717141)])]⟩,⟨0,#[2097152,524288,1,1122,16777216,16,469440,512,32768,1062,1048576,4211750],none,[(11,[(5,16696320),(10,16704512)])]⟩,⟨1,#[1,16777216,512,1048576,4523332,8,34,8388608],none,[(4,[(2,16736256)])]⟩,⟨1,#[1,16777216,512,1048576,4523328,8,2,8388608],none,[(4,[(6,16736256),(8,16703488),(18,16736256)])]⟩,⟨5,#[4211744,4473856],none,[(0,[(22,16429056)]),(1,[(22,16572416)])]⟩,⟨0,#[2097152,524288,1,32,16777216,16,256,512,32768,4,1048576,17408],some (-510293:ℤ),[]⟩,⟨0,#[2097152,524288,1,1088,16777216,16,469440,512,32768,32,1048576,4211716],none,[(6,[(11,16688128),(13,16704512),(16,16671744),(17,16679936)]),(11,[(10,16655360)])]⟩,⟨0,#[2097152,524288,1,1088,16777216,16,327872,512,32768,32,1048576,4210692],some (-489813:ℤ),[(11,[(22,16655360)])]⟩,⟨0,#[2097152,524288,1,1088,16777216,16,327872,512,32768,32,1048576,4],some (-498005:ℤ),[(6,[(6,16655360)])]⟩,⟨0,#[2097152,524288,1,96,16777216,16,469440,512,32768,1024,1048576,4210724],some (-493909:ℤ),[(6,[(6,16692224),(16,16659456),(18,16692224)]),(11,[(2,16692224),(5,16647168),(22,16659456)])]⟩,⟨5,#[4210724,4472836],none,[(0,[(14,16429056)]),(1,[(14,16736256)])]⟩,⟨0,#[2097152,524288,1,1090,16777216,16,469440,512,32768,1030,1048576,4211718],none,[(6,[(16,16704512)]),(11,[(22,16704512)])]⟩,⟨1,#[1,16777216,512,1048576,4523328,8,32,8388608],some (-404821:ℤ),[]⟩,⟨0,#[4194304,524288,1,1122,16777216,16,469440,512,32768,10503206,1048576,10503206],some (-515413:ℤ),[(3,[(1,16625664),(6,16637952)]),(11,[(23,16666624)])]⟩,⟨0,#[4194304,524288,1,1056,16777216,16,328000,512,32768,10485794,1048576,17410],none,[(9,[(21,16666624),(23,16666624)])]⟩,⟨5,#[17410,8406018],none,[(1,[(1,16531456)])]⟩,⟨1,#[1,16777216,512,1048576,328000,8,10485760,10485794],none,[(7,[(21,16736256),(23,16736256)])]⟩,⟨3,#[34,16640,10485794],none,[(2,[(1,16531456),(5,16580608)])]⟩,⟨0,#[4194304,2097152,1,1122,16777216,16,469440,512,32768,8930342,1048576,8930342],some (-691541:ℤ),[]⟩,⟨0,#[6864896,2671104,1,2196578,16777216,16,469440,15255086,1048576,15255086,11043370,15255086],some (-505003:ℤ),[(0,[(15,16681130)]),(1,[(15,16681130)])]⟩,⟨1,#[1,16777216,15255086,11043370,4539716,15255086,15255086,15255086],some (-392021:ℤ),[]⟩,⟨2,#[16,1048576,7194478,15255086,15583084],some (-244395:ℤ),[(4,[(2,16729429),(6,16734890),(8,16734890),(10,16729429),(14,16729429),(16,16734890),(18,16734890),(22,16729429)])]⟩,⟨4,#[11043370,15255086],some (-77312:ℤ),[]⟩,⟨0,#[4767744,573952,1,99426,16777216,16,469440,13157934,2097152,13157934,1048576,13157934],some (-498005:ℤ),[(0,[(14,16654336)]),(3,[(1,16651264),(5,16684032),(6,16671744),(16,16671744)])]⟩,⟨1,#[1,16777216,13157934,1048576,4539716,13157934,13157934,13157934],none,[(2,[(1,16703488),(2,16739669),(5,16637952),(10,16608597),(14,16739669),(15,16572416),(19,16703488),(22,16608597),(23,16637952)])]⟩,⟨2,#[16,2097152,5097326,13157934,13485932],none,[(2,[(3,16729429),(5,16729429),(9,16729429)])]⟩,⟨3,#[13157934,4539716,13157934],none,[(1,[(6,16752640),(14,16752640)])]⟩,⟨4,#[1048576,13157934],none,[(1,[(1,16556032),(2,16678912),(5,16359424),(10,16285696),(14,16678912),(15,16162816),(19,16556032),(22,16285696),(23,16359424)])]⟩,⟨5,#[13157934,13485934],none,[(1,[(3,16695296)])]⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem block7_checked : block7.all work=true := by decide +kernel
end Five

open FiniteBounds Packed
namespace Five
private def block8 : List BSpec := [⟨2,#[16,2097152,902470,13157934,4539716],none,[(2,[(1,16723968),(15,16729429),(19,16729429)]),(3,[(2,16733525),(10,16733525),(14,16733525),(22,16733525)]),(4,[(8,16733525)])]⟩,⟨0,#[4751360,573440,1,33824,16777216,16,328000,8,2097152,13157414,1048576,13157414],none,[(11,[(15,16679936)])]⟩,⟨1,#[1,16777216,8,1048576,4539716,512,8945698,8945698],none,[(4,[(8,16752640),(10,16752640),(14,16752640),(18,16752640),(22,16752640)])]⟩,⟨3,#[13157414,4523332,8945698],none,[(1,[(10,16752640),(18,16752640),(22,16752640)])]⟩,⟨5,#[13157414,13485414],none,[(0,[(15,16736256)]),(1,[(15,16695296),(16,16674816)])]⟩,⟨5,#[13124646,13387110],none,[(1,[(8,16674816)])]⟩,⟨0,#[4751360,16384,1,33824,16777216,16,328000,8,2097152,13141030,1048576,13108262],some (-527701:ℤ),[(0,[(15,16651264),(19,16520192)]),(3,[(5,16654336),(15,16654336)]),(6,[(16,16666624)]),(11,[(5,16666624),(23,16666624)])]⟩,⟨5,#[13108262,13370470],none,[(0,[(10,16695296)]),(1,[(10,16736256)])]⟩,⟨5,#[524290,4],some (-262827:ℤ),[]⟩,⟨0,#[4718592,32768,1,1056,16777216,16,328000,8,2097152,13124646,1048576,13124646],none,[(0,[(22,16416768)])]⟩,⟨1,#[1,16777216,8,1048576,328004,512,8912930,8912930],none,[(4,[(2,16736256),(6,16752640)])]⟩,⟨3,#[13124646,328004,8912930],none,[(1,[(2,16752640)])]⟩,⟨1,#[1,16777216,8,1048576,328000,512,8388642,8388642],none,[(6,[(5,16752640)])]⟩,⟨2,#[16,2097152,345412,8388642,4539712],none,[(2,[(10,16728064)])]⟩,⟨3,#[12600358,328000,8388642],none,[(0,[(1,16728064)]),(1,[(16,16752640)])]⟩,⟨5,#[12600358,12862566],none,[(0,[(5,16736256)]),(1,[(5,16695296)])]⟩,⟨2,#[16,2097152,345412,8388640,4539712],none,[(2,[(18,16728064)]),(4,[(18,16728064)])]⟩,⟨3,#[12600356,328000,2],some (-172032:ℤ),[(0,[(2,16556032),(5,16580608),(10,16654336),(23,16728064)]),(1,[(6,16728064)])]⟩,⟨1,#[1,16777216,8,1048576,328000,512,8388610,32],some (-404821:ℤ),[(6,[(1,16687104)])]⟩,⟨2,#[16,2097152,344388,8388610,4538688],none,[(2,[(2,16728064),(8,16728064),(14,16728064)]),(4,[(14,16728064),(22,16728064)])]⟩,⟨5,#[12599302,12861510],none,[(0,[(14,16674816)]),(1,[(14,16572416)])]⟩,⟨2,#[16,2097152,345412,34,4539712],none,[(2,[(6,16728064)]),(4,[(10,16728064)])]⟩,⟨3,#[4211748,328000,8388608],none,[(0,[(14,16654336),(22,16556032)]),(1,[(18,16678912)])]⟩,⟨0,#[524288,32768,1,1056,16777216,16,328000,8,2097152,1060,1048576,4211750],none,[(11,[(1,16679936),(5,16663552),(10,16663552)])]⟩,⟨2,#[16,2097152,345412,2,4539712],none,[(2,[(2,16695296),(8,16728064),(14,16728064)]),(4,[(6,16695296),(8,16695296),(14,16728064),(22,16728064)])]⟩,⟨5,#[4210692,4473860],none,[(1,[(14,16429056),(18,16674816)])]⟩,⟨0,#[524288,32768,1,1056,16777216,16,328000,8,2097152,1056,1048576,4],some (-530773:ℤ),[(3,[(5,16643072)]),(6,[(6,16598016),(8,16663552),(16,16606208)])]⟩,⟨5,#[16384,4195332],none,[(1,[(2,16429056),(22,16429056)])]⟩,⟨0,#[524288,32768,1,32,16777216,16,328000,8,2097152,4,1048576,16384],some (-526677:ℤ),[]⟩,⟨2,#[16,2097152,328000,2,4194304],some (-262144:ℤ),[]⟩,⟨0,#[524288,32768,1,1056,16777216,16,328000,8,2097152,1060,1048576,4194304],some (-506197:ℤ),[(6,[(6,16663552),(16,16630784),(18,16663552)]),(9,[(5,16655360),(10,16630784)])]⟩,⟨2,#[16,2097152,83264,2,345088],none,[(4,[(16,16728064)])]⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem block8_checked : block8.all work=true := by decide +kernel
end Five

open FiniteBounds Packed
namespace Five
private def block9 : List BSpec := [⟨5,#[4194304,1028],none,[(1,[(10,16429056)])]⟩,⟨0,#[4194304,524288,1,33824,16777216,16,328000,8,2097152,8438822,1048576,8406054],some (-515413:ℤ),[(3,[(15,16642048)]),(11,[(23,16666624)])]⟩,⟨2,#[16,2097152,83268,8421410,345408],none,[(2,[(8,16728064),(10,16728064)])]⟩,⟨3,#[8438822,328004,8421410],none,[(0,[(1,16728064),(15,16728064)]),(1,[(2,16752640),(16,16752640)]),(2,[(1,16752640),(15,16752640)])]⟩,⟨5,#[8406054,8668262],none,[(0,[(2,16695296),(5,16736256)]),(1,[(2,16736256),(5,16695296)])]⟩,⟨0,#[4194304,524288,1,1056,16777216,16,327744,8,2097152,8388640,1048576,17410],some (-523605:ℤ),[]⟩,⟨1,#[1,16777216,8,1048576,327744,512,32768,8388640],some (-404821:ℤ),[]⟩,⟨0,#[4751360,573440,1,33824,16777216,16,328000,512,2097152,13157414,1048576,13157414],none,[(6,[(16,16688128)]),(9,[(10,16688128),(22,16688128)]),(11,[(10,16688128),(15,16679936),(22,16688128),(23,16688128)])]⟩,⟨1,#[1,16777216,512,1048576,4539716,8,8945698,8945698],none,[(4,[(8,16752640),(10,16752640),(14,16752640),(18,16752640),(22,16752640)])]⟩,⟨0,#[4751360,16384,1,33824,16777216,16,328000,512,2097152,8945702,1048576,13108262],some (-527701:ℤ),[(0,[(15,16651264),(19,16520192)]),(3,[(5,16654336),(15,16654336)]),(6,[(6,16666624)]),(9,[(19,16666624),(23,16658432)]),(11,[(5,16666624),(19,16666624),(22,16658432),(23,16658432)])]⟩,⟨0,#[4194304,16384,1,1024,16777216,16,327936,512,2097152,32800,1048576,2],some (-535893:ℤ),[]⟩,⟨2,#[16,2097152,65856,8945696,327680],some (-262144:ℤ),[]⟩,⟨5,#[2,4],some (-754347:ℤ),[]⟩,⟨0,#[4718592,32768,1,1056,16777216,16,328000,512,2097152,8929318,1048576,13124646],none,[(0,[(22,16416768)])]⟩,⟨1,#[1,16777216,512,1048576,328004,8,8912930,8912930],none,[(4,[(2,16736256),(6,16752640)])]⟩,⟨3,#[8929318,328004,8912930],none,[(1,[(2,16728064)])]⟩,⟨1,#[1,16777216,512,1048576,328000,8,8388642,8388642],none,[(6,[(5,16752640)])]⟩,⟨3,#[8405030,328000,8388642],none,[(0,[(1,16728064)]),(1,[(16,16752640)])]⟩,⟨0,#[524288,32768,1,1056,16777216,16,328000,512,2097152,8405028,1048576,12600358],none,[(11,[(23,16679936)])]⟩,⟨3,#[8405028,328000,2],some (-172032:ℤ),[(0,[(2,16556032),(5,16580608),(23,16728064)]),(1,[(6,16728064),(8,16728064),(18,16728064)])]⟩,⟨1,#[1,16777216,512,1048576,328000,8,8388610,32],some (-404821:ℤ),[(6,[(1,16687104)])]⟩,⟨3,#[16420,328000,8388608],none,[(0,[(14,16654336)]),(1,[(18,16678912)])]⟩,⟨0,#[524288,32768,1,1056,16777216,16,328000,512,2097152,36,1048576,4211750],none,[(11,[(5,16679936)])]⟩,⟨0,#[524288,32768,1,32,16777216,16,328000,512,2097152,4,1048576,4211712],some (-526677:ℤ),[]⟩,⟨0,#[524288,32768,1,1024,16777216,16,328000,512,2097152,32,1048576,4210692],none,[(6,[(16,16655360)]),(11,[(22,16655360)])]⟩,⟨3,#[32,65856,8388608],none,[(1,[(6,16678912),(16,16580608)])]⟩,⟨0,#[524288,32768,1,1024,16777216,16,262208,512,2097152,32,1048576,4],some (-514389:ℤ),[(6,[(6,16638976)])]⟩,⟨2,#[16,2097152,81984,2,344064],none,[(4,[(16,16728064)])]⟩,⟨0,#[524288,32768,1,1024,16777216,16,328000,512,2097152,4,1048576,2],some (-506197:ℤ),[]⟩,⟨5,#[2,4472832],some (-98987:ℤ),[]⟩,⟨0,#[4194304,524288,1,33824,16777216,16,328000,512,2097152,8437798,1048576,8406054],some (-515413:ℤ),[(3,[(15,16642048)]),(9,[(23,16658432)]),(11,[(23,16658432)])]⟩,⟨3,#[8437798,328004,8421410],none,[(0,[(1,16728064),(15,16728064)]),(1,[(2,16752640),(16,16752640)]),(2,[(1,16752640),(15,16752640)])]⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem block9_checked : block9.all work=true := by decide +kernel
end Five

open FiniteBounds Packed
namespace Five
private def block10 : List BSpec := [⟨0,#[4194304,524288,1,1024,16777216,16,327744,512,2097152,32,1048576,16386],some (-531797:ℤ),[]⟩,⟨1,#[1,16777216,512,1048576,327744,8,32768,8388608],some (-404821:ℤ),[]⟩,⟨5,#[16386,16386],some (-262827:ℤ),[]⟩,⟨0,#[15254016,6865416,1,2197358,16777216,1048576,469440,15255086,2130456,15255086,11043386,15255086],none,[(0,[(14,16687104),(15,16651264),(19,16655360)]),(1,[(14,16684032),(15,16651264),(19,16655360)]),(3,[(5,16684032),(10,16655360),(15,16585728),(16,16606208),(21,16552960)])]⟩,⟨2,#[1048576,2130456,7194478,15255086,15583084],none,[(1,[(15,16367616),(21,16367616)])]⟩,⟨1,#[1,16777216,15255078,16,4539716,15255078,15255078,15255078],none,[(2,[(1,16637952),(2,16608597),(5,16703488),(9,16572416),(14,16608597),(19,16637952),(23,16703488)])]⟩,⟨2,#[1048576,8,7194470,15255078,15583076],none,[(2,[(1,16729429),(19,16729429)])]⟩,⟨3,#[15255078,4539716,15255078],none,[(1,[(10,16752640),(18,16752640)])]⟩,⟨4,#[16,15255078],none,[(1,[(1,16359424),(2,16285696),(5,16556032),(9,16162816),(10,16678912),(14,16285696),(19,16359424),(22,16678912),(23,16556032)])]⟩,⟨5,#[15255078,15583078],none,[(1,[(21,16695296)])]⟩,⟨1,#[1,16777216,6325248,16,4539716,2129920,15255078,15255078],none,[(7,[(2,16760832),(10,16760832),(14,16760832),(22,16760832)])]⟩,⟨1,#[1,16777216,6325248,16,4539716,2129920,15255078,11043362],none,[(2,[(10,16731477),(22,16731477)]),(6,[(2,16749909),(10,16749909),(14,16749909),(22,16749909)])]⟩,⟨0,#[12599296,4211200,1,870,16777216,1048576,469440,32768,8,13125158,16,13125158],none,[(3,[(8,16670720),(9,16642048)]),(6,[(7,16712704),(13,16712704)])]⟩,⟨1,#[1,16777216,32768,16,4539716,2097152,13125158,8913442],none,[(4,[(2,16752640),(6,16752640),(14,16752640),(16,16752640)])]⟩,⟨3,#[13125158,4539716,8913442],none,[(1,[(2,16752640),(6,16752640),(14,16752640)])]⟩,⟨5,#[13125158,13453158],none,[(0,[(9,16736256)]),(1,[(8,16674816),(9,16695296)])]⟩,⟨0,#[12599296,512,1,102,16777216,1048576,469440,32768,8,13124646,16,13124646],none,[(0,[(14,16510976)])]⟩,⟨1,#[1,16777216,32768,16,4539716,2097152,13124646,8912930],none,[(4,[(10,16749909),(18,16752640),(22,16749909)])]⟩,⟨2,#[1048576,8,5064038,13124646,13452644],none,[(2,[(5,16729429)]),(3,[(22,16733525)])]⟩,⟨3,#[13124646,4539716,8912930],none,[(1,[(22,16752640)])]⟩,⟨5,#[13124646,13452390],none,[(1,[(16,16674816)])]⟩,⟨0,#[4194304,512,1,102,16777216,1048576,469440,32768,8,8930342,16,8930342],some (-482645:ℤ),[(3,[(1,16691200),(5,16642048),(6,16670720)]),(6,[(11,16711680),(17,16711680)]),(9,[(1,16711680),(23,16711680)])]⟩,⟨2,#[1048576,8,869734,8930342,9258340],none,[(2,[(1,16723968)])]⟩,⟨5,#[8930342,9192550],none,[(0,[(2,16695296)]),(1,[(2,16736256)])]⟩,⟨1,#[1,16777216,32768,16,344384,2097152,8930336,2],none,[(6,[(5,16703488),(10,16717141)])]⟩,⟨2,#[1048576,8,869728,8930336,9258304],none,[(3,[(14,16733525)])]⟩,⟨3,#[8930336,329024,2],none,[(0,[(5,16580608),(10,16654336),(23,16728064)]),(1,[(10,16728064)])]⟩,⟨5,#[8930336,9192544],none,[(0,[(23,16736256)]),(1,[(23,16674816)])]⟩,⟨0,#[4194304,512,1,4,16777216,1048576,328000,32768,8,540672,16,8930336],none,[(6,[(8,16687104)]),(11,[(14,16654336),(19,16646144),(23,16678912)])]⟩,⟨2,#[1048576,8,869728,8912896,9258304],none,[(2,[(5,16723968),(14,16728064),(19,16658432)]),(4,[(14,16728064),(18,16728064),(19,16707584),(23,16678912)])]⟩,⟨3,#[540672,328000,2],none,[(1,[(6,16678912),(8,16580608),(18,16678912)])]⟩,⟨0,#[4194304,512,1,4,16777216,1048576,262464,32768,8,540672,16,1056],some (-499029:ℤ),[]⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem block10_checked : block10.all work=true := by decide +kernel
end Five

open FiniteBounds Packed
namespace Five
private def shortList : ℕ → List BSpec
  | 0=>block0
  | 1=>block1
  | 2=>block2
  | 3=>block3
  | 4=>block4
  | 5=>block5
  | 6=>block6
  | 7=>block7
  | 8=>block8
  | 9=>block9
  | 10=>block10
  | _=>[]
theorem shortOK : ∀t,(shortList t).all work=true
  | 0=>block0_checked
  | 1=>block1_checked
  | 2=>block2_checked
  | 3=>block3_checked
  | 4=>block4_checked
  | 5=>block5_checked
  | 6=>block6_checked
  | 7=>block7_checked
  | 8=>block8_checked
  | 9=>block9_checked
  | 10=>block10_checked
  | t+11=>rfl
private def nilBank : BSpec := ⟨0,#[],none,[]⟩
private def validBank (id : ℕ) := ((shortList (id/32))[id%32]?).getD nilBank
theorem validBankWork (id : ℕ) : work (validBank id)=true := by
  unfold validBank
  cases e : (shortList (id/32))[id%32]? with
  | none=>rfl
  | some a=>exact List.all_eq_true.mp (shortOK _) a (List.mem_of_getElem? e)
end Five

namespace Five
private def page (f : ℕ → Bool) (a n : ℕ) : Bool := (List.range n).all (fun j=>f (a+j))
theorem page_entry (f : ℕ → Bool) {a n : ℕ} (pass : page f a n=true) {i : ℕ} (lo:a ≤ i) (hi:i < a+n) :
    f i=true := by
  have h:=List.all_eq_true.mp pass (i-a) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le lo] at h
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 120000000 in
theorem checkGraph0 : page (nodeCheck ns) 0 25=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 120000000 in
theorem checkGraph1 : page (nodeCheck ns) 25 25=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 120000000 in
theorem checkGraph2 : page (nodeCheck ns) 50 25=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem graphLast : page (nodeCheck ns) 75 7=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem all82 (i:ℕ) (hi:i < 82) : nodeCheck ns i=true := by
  by_cases a:i < 25
  · exact page_entry _ checkGraph0 (i:=i) (by omega) (by omega)
  by_cases b:i < 50
  · exact page_entry _ checkGraph1 (i:=i) (by omega) (by omega)
  by_cases c:i < 75
  · exact page_entry _ checkGraph2 (i:=i) (by omega) (by omega)
  exact page_entry _ graphLast (i:=i) (by omega) (by omega)
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partS0 : page (sIndex) 0 15=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partS1 : page (sIndex) 15 15=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partS2 : page (sIndex) 30 15=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partS3 : page (sIndex) 45 15=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partS4 : page (sIndex) 60 15=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partS5 : page (sIndex) 75 15=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partS6 : page (sIndex) 90 15=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partS7 : page (sIndex) 105 15=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partS8 : page (sIndex) 120 15=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partS9 : page (sIndex) 135 15=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partS10 : page (sIndex) 150 15=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partS11 : page (sIndex) 165 15=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partS12 : page (sIndex) 180 9=true := by decide +kernel
end Five

namespace Five
theorem allPartS (i:ℕ) (hi:i < 189) : sIndex i=true := by
  by_cases h0:i < 15
  · exact page_entry (sIndex) partS0 (i:=i) (by omega) (by omega)
  by_cases h1:i < 30
  · exact page_entry (sIndex) partS1 (i:=i) (by omega) (by omega)
  by_cases h2:i < 45
  · exact page_entry (sIndex) partS2 (i:=i) (by omega) (by omega)
  by_cases h3:i < 60
  · exact page_entry (sIndex) partS3 (i:=i) (by omega) (by omega)
  by_cases h4:i < 75
  · exact page_entry (sIndex) partS4 (i:=i) (by omega) (by omega)
  by_cases h5:i < 90
  · exact page_entry (sIndex) partS5 (i:=i) (by omega) (by omega)
  by_cases h6:i < 105
  · exact page_entry (sIndex) partS6 (i:=i) (by omega) (by omega)
  by_cases h7:i < 120
  · exact page_entry (sIndex) partS7 (i:=i) (by omega) (by omega)
  by_cases h8:i < 135
  · exact page_entry (sIndex) partS8 (i:=i) (by omega) (by omega)
  by_cases h9:i < 150
  · exact page_entry (sIndex) partS9 (i:=i) (by omega) (by omega)
  by_cases h10:i < 165
  · exact page_entry (sIndex) partS10 (i:=i) (by omega) (by omega)
  by_cases h11:i < 180
  · exact page_entry (sIndex) partS11 (i:=i) (by omega) (by omega)
  by_cases h12:i < 189
  · exact page_entry (sIndex) partS12 (i:=i) (by omega) (by omega)
  omega
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR0 : page (rIndex validBank) 0 1=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR1 : page (rIndex validBank) 1 3=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR2 : page (rIndex validBank) 4 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR3 : page (rIndex validBank) 13 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR4 : page (rIndex validBank) 22 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR5 : page (rIndex validBank) 31 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR6 : page (rIndex validBank) 40 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR7 : page (rIndex validBank) 49 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR8 : page (rIndex validBank) 58 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR9 : page (rIndex validBank) 67 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR10 : page (rIndex validBank) 76 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR11 : page (rIndex validBank) 85 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR12 : page (rIndex validBank) 94 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR13 : page (rIndex validBank) 103 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR14 : page (rIndex validBank) 112 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR15 : page (rIndex validBank) 121 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR16 : page (rIndex validBank) 130 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR17 : page (rIndex validBank) 139 9=true := by decide +kernel
end Five

namespace Five
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem partR18 : page (rIndex validBank) 148 2=true := by decide +kernel
end Five

namespace Five
theorem allPartR (i:ℕ) (hi:i < 150) : rIndex validBank i=true := by
  by_cases h0:i < 1
  · exact page_entry (rIndex validBank) partR0 (i:=i) (by omega) (by omega)
  by_cases h1:i < 4
  · exact page_entry (rIndex validBank) partR1 (i:=i) (by omega) (by omega)
  by_cases h2:i < 13
  · exact page_entry (rIndex validBank) partR2 (i:=i) (by omega) (by omega)
  by_cases h3:i < 22
  · exact page_entry (rIndex validBank) partR3 (i:=i) (by omega) (by omega)
  by_cases h4:i < 31
  · exact page_entry (rIndex validBank) partR4 (i:=i) (by omega) (by omega)
  by_cases h5:i < 40
  · exact page_entry (rIndex validBank) partR5 (i:=i) (by omega) (by omega)
  by_cases h6:i < 49
  · exact page_entry (rIndex validBank) partR6 (i:=i) (by omega) (by omega)
  by_cases h7:i < 58
  · exact page_entry (rIndex validBank) partR7 (i:=i) (by omega) (by omega)
  by_cases h8:i < 67
  · exact page_entry (rIndex validBank) partR8 (i:=i) (by omega) (by omega)
  by_cases h9:i < 76
  · exact page_entry (rIndex validBank) partR9 (i:=i) (by omega) (by omega)
  by_cases h10:i < 85
  · exact page_entry (rIndex validBank) partR10 (i:=i) (by omega) (by omega)
  by_cases h11:i < 94
  · exact page_entry (rIndex validBank) partR11 (i:=i) (by omega) (by omega)
  by_cases h12:i < 103
  · exact page_entry (rIndex validBank) partR12 (i:=i) (by omega) (by omega)
  by_cases h13:i < 112
  · exact page_entry (rIndex validBank) partR13 (i:=i) (by omega) (by omega)
  by_cases h14:i < 121
  · exact page_entry (rIndex validBank) partR14 (i:=i) (by omega) (by omega)
  by_cases h15:i < 130
  · exact page_entry (rIndex validBank) partR15 (i:=i) (by omega) (by omega)
  by_cases h16:i < 139
  · exact page_entry (rIndex validBank) partR16 (i:=i) (by omega) (by omega)
  by_cases h17:i < 148
  · exact page_entry (rIndex validBank) partR17 (i:=i) (by omega) (by omega)
  by_cases h18:i < 150
  · exact page_entry (rIndex validBank) partR18 (i:=i) (by omega) (by omega)
  omega
end Five
namespace Five
theorem fiveSharp (σ : Equiv.Perm (Grid.Cell 5)) :
 Grid.valuation 5 (Grid.lab σ)≤6149 :=
 finishOriented validBank validBankWork allPartS allPartR all82 σ
end Five
namespace Packing
open Energy Grid
theorem evenOrdered {I : Type*} [Fintype I] (rank : I → ℕ) (injective : Function.Injective rank)
    (F : I → I → ℕ) (diag : ∀i,F i i=0) (sym : ∀i j,F i j=F j i) :
    ∃k,(∑i,∑j,F i j)=2*k := by
  let half (i j : I) := if rank i < rank j then F i j else 0
  have each (i j : I) : F i j = half i j+half j i := by
    rcases lt_trichotomy (rank i) (rank j) with a|a|a
    · simp [half,a,not_lt_of_ge a.le]
    · have eq := injective a
      subst j;simp [half,diag]
    · simp [half,a,not_lt_of_ge a.le,sym i j]
  have rev : (∑i,∑j,half j i)=(∑i,∑j,half i j) := Finset.sum_comm (f := fun i j => half j i)
  refine ⟨∑i,∑j,half i j,?_⟩
  calc
    _ = ∑i,∑j,(half i j+half j i) := Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>each i j))
    _ = (∑i,∑j,half i j)+(∑i,∑j,half j i) := by simp only [Finset.sum_add_distrib]
    _ = _ := by rw [rev,two_mul]

theorem smallGridCertificate (n : ℕ) (_small : n=5 ∨ n=6) (σ : Equiv.Perm (Cell n)) (limit : ℕ) (upper : valuation n (lab σ) ≤ limit) :
    let D := Fin (n*n/2+1)
    let w : D → Cell n → ℤ := fun d p => if (d : ℕ) ∣ lab σ p then 1 else 0
    let P : D → ℤ := fun d => (Nat.totient (d : ℕ) : ℤ)
    let X : Cell n → ℤ := fun p => 2*(p.1.val : ℤ)-(n:ℤ)+1
    let Y : Cell n → ℤ := fun p => 2*(p.2.val : ℤ)-(n:ℤ)+1
    (∑ d : D, P d * (
      (∑ p, w d p) * (∑ p, w d p * ((X p)^2 + (Y p)^2)) -
      ((∑ p, w d p * X p)^2 + (∑ p, w d p * Y p)^2))) ≤ 4*(limit:ℤ) := by
  dsimp only
  let b := lab σ
  let D := Fin (n*n/2+1)
  let P (d : D) : ℤ := Nat.totient (d : ℕ)
  let w (d : D) (p : Cell n) : ℤ := if (d : ℕ) ∣ b p then 1 else 0
  let x (p : Cell n) : ℤ := p.1.val
  let y (p : Cell n) : ℤ := p.2.val
  let X (p : Cell n) : ℤ := 2*x p - (n:ℤ)+1
  let Y (p : Cell n) : ℤ := 2*y p - (n:ℤ)+1
  let g (p q : Cell n) := Nat.gcd (b p) (b q)
  let h : ℕ := ∑ p, ∑ q, g p q * (((x p-x q)^2+(y p-y q)^2).toNat)
  let F := fun p q : Cell n => g p q * (((x p-x q)^2+(y p-y q)^2).toNat)
  have diag (p : Cell n) : F p p = 0 := by simp [F]
  have sym (p q : Cell n) : F p q=F q p := by
    unfold F g
    rw [Nat.gcd_comm (b p) (b q)]
    have eq : (x p-x q)^2+(y p-y q)^2=(x q-x p)^2+(y q-y p)^2 := by ring
    rw [eq]
  obtain ⟨k,even⟩ := evenOrdered (fun p : Cell n => (finProdFinEquiv p).val)
    (fun _ _ e=>finProdFinEquiv.injective (Fin.ext e)) F diag sym
  change h = 2*k at even
  have value : valuation n b=h/2 := rfl
  have scaled : h ≤ 2*limit := by change h/2 ≤ limit at upper;omega
  have scaledInt : (h:ℤ) ≤ 2*(limit:ℤ) := by exact_mod_cast scaled
  have C : (h:ℤ) = ∑ p, ∑ q, (g p q : ℤ) * ((x p-x q)^2+(y p-y q)^2) := cast_ordered g x y
  have scale : 4*(∑ p, ∑ q, (g p q : ℤ)*((x p-x q)^2+(y p-y q)^2)) =
      (∑ p, ∑ q, (g p q : ℤ)*(X p-X q)^2) + (∑ p, ∑ q, (g p q : ℤ)*(Y p-Y q)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    dsimp only [X,Y]
    ring
  have coord (z : Cell n → ℤ) :
      (∑ p, ∑ q, (g p q : ℤ)*(z p-z q)^2) = ∑ d : D, P d * (2*(
      (∑ p, w d p) * (∑ p, w d p * (z p)^2) - (∑ p, w d p*z p)^2)) :=
    coordinate_gcd (n*n) b (lab_injective σ) (fun p => Nat.succ_pos _) (lab_upper σ) z
  rw [←C, coord X, coord Y] at scale
  let rhs := ∑ d : D, P d * ((∑ p, w d p) * (∑ p, w d p * ((X p)^2+(Y p)^2)) -
      ((∑ p, w d p*X p)^2+(∑ p, w d p*Y p)^2))
  have sumrhs : (∑ d : D, P d * (2*((∑ p, w d p)*(∑ p, w d p*(X p)^2) -
        (∑ p, w d p*X p)^2))) + (∑ d : D, P d * (2*((∑ p, w d p)*(∑ p, w d p*(Y p)^2) -
        (∑ p, w d p*Y p)^2))) = 2*rhs := by
    dsimp only [rhs]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  rw [sumrhs] at scale
  change rhs ≤ 4*(limit:ℤ)
  omega
end Packing
open Finset Grid
namespace Packing

private def boxTerm (n : ℕ) (g : Fin (n*n) → Cell n) (d : ℕ) : ℤ :=
  let x := fun i => 2*((g i).1.val:ℤ)-((n:ℤ)-1)
  let y := fun i => 2*((g i).2.val:ℤ)-((n:ℤ)-1)
  let s := divSet (n*n) d
  (d.totient:ℤ)*((s.card:ℤ)*(∑i∈s,((x i)^2+(y i)^2))-
    (∑i∈s,x i)^2-(∑i∈s,y i)^2)

/-- Narrow conversion for the two explicit small-board certificates only.
The outstanding large-board packing estimates are not assumed here. -/
theorem packFromSmall (n : ℕ) (small : n=5 ∨ n=6) (limit : ℕ)
    (checked : ∀σ : Equiv.Perm (Cell n),valuation n (lab σ) ≤ limit)
    (g : Fin (n*n) → Cell n) (inj : Function.Injective g) :
    (∑d ∈ Icc 1 (n*n/2),boxTerm n g d) ≤ 4*(limit:ℤ) := by
  classical
  let E : Fin (n*n) ≃ Cell n := Equiv.ofBijective g
    ⟨inj,(Finite.injective_iff_surjective_of_equiv finProdFinEquiv.symm).mp inj⟩
  let σ : Equiv.Perm (Cell n) := E.symm.trans finProdFinEquiv.symm
  let D := Fin (n*n/2+1)
  let w (d:D) (p:Cell n) : ℤ := if d.val ∣ lab σ p then 1 else 0
  have tag (i:Fin (n*n)) : lab σ (E i)=i.val+1 := by simp [lab,σ,Nat.mod_add_div]
  have move (d:D) (f : Cell n → ℤ) : (∑p,w d p*f p) = ∑i∈divSet (n*n) d.val,f (g i) := by
    calc
      _ = ∑i : Fin (n*n),w d (E i)*f (E i) := (E.sum_comp (fun p=>w d p*f p)).symm
      _ = _ := by simp only [w,tag,divSet,Finset.sum_filter,ite_mul,one_mul,zero_mul];rfl
  have card (d:D) : (∑p,w d p) = ((divSet (n*n) d.val).card:ℤ) := by
    simpa using move d (fun _=>1)
  have cert := smallGridCertificate n small σ limit (checked σ)
  change (∑ d : D,(Nat.totient d.val : ℤ)*((∑p,w d p)*(∑p,w d p*((ccx p)^2+(ccy p)^2))-
      ((∑p,w d p*ccx p)^2+(∑p,w d p*ccy p)^2))) ≤ 4*(limit:ℤ) at cert
  have all : (∑d : D,boxTerm n g d.val) ≤ 4*(limit:ℤ) := by
    apply le_trans _ cert;apply le_of_eq
    apply Finset.sum_congr rfl;intro d _
    rw [card,move,move,move]
    have cx (p : Cell n) : 2*(p.1.val:ℤ)-((n:ℤ)-1)=ccx p := by unfold ccx;ring
    have cy (p : Cell n) : 2*(p.2.val:ℤ)-((n:ℤ)-1)=ccy p := by unfold ccy;ring
    simp only [boxTerm,cx,cy];ring
  have rng : Finset.range (n*n/2+1)=insert 0 (Icc 1 (n*n/2)) := by
    ext t;simp only [mem_range,mem_insert,mem_Icc];omega
  have convertRange : (∑d:D,boxTerm n g d.val) = ∑d∈Icc 1 (n*n/2),boxTerm n g d := by
    rw [Fin.sum_univ_eq_sum_range, rng,Finset.sum_insert (by simp)]
    simp [boxTerm,Nat.totient_zero]
  rw [←convertRange]
  exact all
end Packing
open Finset Grid Packing
/-- The remaining packing inequality on the 6-by-6 board. -/
def H1 : Prop := ∀g : Fin (6*6) → Fin 6 × Fin 6,Function.Injective g →
  let x := fun i => 2*((g i).1.val:ℤ)-((6:ℤ)-1)
  let y := fun i => 2*((g i).2.val:ℤ)-((6:ℤ)-1)
  (∑d ∈ Icc 1 (6*6/2),
    let s := univ.filter (fun i : Fin (6*6) => d ∣ i.val+1)
    (d.totient:ℤ)*((s.card:ℤ)*(∑i∈s,((x i)^2+(y i)^2))-(∑i∈s,x i)^2-(∑i∈s,y i)^2)) ≤ 4*(21350:ℤ)

/-- The remaining packing inequality on the 7-by-7 board. -/
def H2 : Prop := ∀g : Fin (7*7) → Fin 7 × Fin 7,Function.Injective g →
  let x := fun i => 2*((g i).1.val:ℤ)-((7:ℤ)-1)
  let y := fun i => 2*((g i).2.val:ℤ)-((7:ℤ)-1)
  (∑d ∈ Icc 1 (7*7/2),
    let s := univ.filter (fun i : Fin (7*7) => d ∣ i.val+1)
    (d.totient:ℤ)*((s.card:ℤ)*(∑i∈s,((x i)^2+(y i)^2))-(∑i∈s,x i)^2-(∑i∈s,y i)^2)) ≤ 4*(57192:ℤ)

/-- The remaining packing inequality on the 8-by-8 board. -/
def H3 : Prop := ∀g : Fin (8*8) → Fin 8 × Fin 8,Function.Injective g →
  let x := fun i => 2*((g i).1.val:ℤ)-((8:ℤ)-1)
  let y := fun i => 2*((g i).2.val:ℤ)-((8:ℤ)-1)
  (∑d ∈ Icc 1 (8*8/2),
    let s := univ.filter (fun i : Fin (8*8) => d ∣ i.val+1)
    (d.totient:ℤ)*((s.card:ℤ)*(∑i∈s,((x i)^2+(y i)^2))-(∑i∈s,x i)^2-(∑i∈s,y i)^2)) ≤ 4*(137617:ℤ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1.H2 := by
  intro child6 child7 child8 n bottom top g inj
  change (∑d ∈ Icc 1 (n*n/2),boxTerm n g d) ≤ 4*((([0,0,10,180,1392,6149,21350,57192,137617,298864,593378,1101739,1936342,3216080] : List ℕ).getD n 0:ℕ):ℤ)
  obtain rfl|rfl|rfl|rfl : n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
  · exact packFromSmall 5 (Or.inl rfl) 6149 Five.fiveSharp g inj
  · exact child6 g inj
  · exact child7 g inj
  · exact child8 g inj
end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1
