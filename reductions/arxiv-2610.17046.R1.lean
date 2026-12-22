import OMAStatements.S_arxiv_2610_17046

open Filter Finset
open scoped BigOperators Topology

namespace OMA.R_arxiv_2610_17046_R1

/-- The absolute-product moment equals a corner contribution and a
difference between a full and a truncated sum of tied multinomial masses. -/
def H1 : Prop :=
  let mass (m j : ℕ) := (m.choose j : ℝ) * ((m - j).choose j : ℝ) / (3 : ℝ)^m
  ∀ m : ℕ,
    let n := m + 1
    let j := (m + 2) / 3
    let moment :=
      (∑ x ∈ range (n + 1), ∑ y ∈ range (n - x + 1),
        let z := n - x - y
        (n.choose x : ℝ) * ((n - x).choose y : ℝ) *
          |(y : ℝ) - (x : ℝ)| * |(z : ℝ) - (y : ℝ)|) / (3 : ℝ)^n
    let corner := (j : ℝ) * mass m j + (if m % 3 = 1 then mass m (j - 1) else 0) -
      (if m % 3 = 0 then mass m j / 3 else 0)
    let imbalance := (∑ i ∈ range (m / 2 + 1), mass m i) / 2 -
      ∑ i ∈ range j, mass m i
    moment = (n : ℝ) / 9 + 4 * (n : ℝ) / 3 * (corner + imbalance)

/-- The corner involves only tied central multinomial masses at bounded
displacements. Its second-order expansion uses Stirling at fixed offsets. -/
def H2 : Prop :=
  let K := 3 * Real.sqrt 3 / (2 * Real.pi)
  let mass (m j : ℕ) := (m.choose j : ℝ) * ((m - j).choose j : ℝ) / (3 : ℝ)^m
  ∀ r : ℕ, r < 3 →
    Tendsto (fun k : ℕ =>
      let m := 3 * k + r
      let n := (m : ℝ) + 1
      let j := (m + 2) / 3
      let corner := (j : ℝ) * mass m j + (if m % 3 = 1 then mass m (j - 1) else 0) -
        (if m % 3 = 0 then mass m j / 3 else 0)
      let a : ℝ := if r = 0 then -5/9 else if r = 1 then 1/9 else -2/9
      n^2 * (corner - K/3 - K*a/n)) atTop
        (𝓝 (K * (if r = 0 then -7/27 else 2/27)))

/-- Expand the difference of the two half-line sums of tied masses
on the lattice m - 3j. The cutoff assigns the equality case to the
nonpositive half-line. -/
def H3 : Prop :=
  let K := 3 * Real.sqrt 3 / (2 * Real.pi)
  let mass (m j : ℕ) := (m.choose j : ℝ) * ((m - j).choose j : ℝ) / (3 : ℝ)^m
  ∀ r : ℕ, r < 3 →
    Tendsto (fun k : ℕ =>
      let m := 3 * k + r
      let n := (m : ℝ) + 1
      let imbalance := (∑ i ∈ range (m / 2 + 1), mass m i) / 2 -
        ∑ i ∈ range ((m + 2) / 3), mass m i
      let a : ℝ := if r = 0 then 4/9 else if r = 1 then -2/9 else 1/9
      n^2 * (imbalance - K*a/n)) atTop
        (𝓝 (K * (if r = 1 then -17/81 else 10/81)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2610_17046.main := by
  intro h₁ h₂ h₃
  let K := 3 * Real.sqrt 3 / (2 * Real.pi)
  let mass (m j : ℕ) := (m.choose j : ℝ) * ((m - j).choose j : ℝ) / (3 : ℝ)^m
  let corner (m : ℕ) :=
    let j := (m + 2) / 3
    (j : ℝ) * mass m j + (if m % 3 = 1 then mass m (j - 1) else 0) -
        (if m % 3 = 0 then mass m j / 3 else 0)
  let imbalance (m : ℕ) := (∑ i ∈ range (m / 2 + 1), mass m i) / 2 -
    ∑ i ∈ range ((m + 2) / 3), mass m i
  let ca (r : ℕ) : ℝ := if r = 0 then -5/9 else if r = 1 then 1/9 else -2/9
  let cb (r : ℕ) : ℝ := if r = 0 then -7/27 else 2/27
  let wa (r : ℕ) : ℝ := if r = 0 then 4/9 else if r = 1 then -2/9 else 1/9
  let wb (r : ℕ) : ℝ := if r = 1 then -17/81 else 10/81
  let moment (n : ℕ) :=
    (∑ x ∈ range (n + 1), ∑ y ∈ range (n - x + 1),
      let z := n - x - y
      (n.choose x : ℝ) * ((n - x).choose y : ℝ) *
        |(y : ℝ) - (x : ℝ)| * |(z : ℝ) - (y : ℝ)|) / (3 : ℝ)^n
  let scaled (n : ℕ) := (n : ℝ) *
    (moment n - (2 * Real.sqrt 3 / (3 * Real.pi) + 1/9) * (n : ℝ) -
      (-(2 * Real.sqrt 3)/(9 * Real.pi)))
  let limit (r : ℕ) : ℝ := if r = 2 then 32 * Real.sqrt 3 / (81 * Real.pi)
    else -(22 * Real.sqrt 3) / (81 * Real.pi)
  change Tendsto (fun k : ℕ => scaled (3*k)) atTop (𝓝 (limit 2)) ∧
    Tendsto (fun k : ℕ => scaled (3*k+1)) atTop (𝓝 (limit 0)) ∧
    Tendsto (fun k : ℕ => scaled (3*k+2)) atTop (𝓝 (limit 1))
  have decomp (m : ℕ) : moment (m+1) = ((m : ℝ)+1)/9 +
      4*((m : ℝ)+1)/3 * (corner m + imbalance m) := by
    simpa only [Nat.cast_add, Nat.cast_one] using h₁ m
  have first (r : ℕ) (hr : r < 3) : ca r + wa r = -1/9 := by
    interval_cases r <;> norm_num [ca,wa]
  have second (r : ℕ) (hr : r < 3) : (4/3 : ℝ) * (K*cb r + K*wb r) = limit r := by
    interval_cases r <;> norm_num [K,cb,wb,limit] <;> ring
  have shifted (r : ℕ) (hr : r < 3) :
      Tendsto (fun k : ℕ => scaled (3*k+r+1)) atTop (𝓝 (limit r)) := by
    have hc : Tendsto (fun k : ℕ =>
        let m := 3*k+r
        let n := (m : ℝ) + 1
        n^2 * (corner m - K/3 - K*ca r/n)) atTop (𝓝 (K*cb r)) := h₂ r hr
    have hw : Tendsto (fun k : ℕ =>
        let m := 3*k+r
        let n := (m : ℝ) + 1
        n^2 * (imbalance m - K*wa r/n)) atTop (𝓝 (K*wb r)) := h₃ r hr
    have ht := (hc.add hw).const_mul (4/3 : ℝ)
    rw [second r hr] at ht
    apply Tendsto.congr' ?_ ht
    filter_upwards [] with k
    let m := 3*k+r
    let n := (m : ℝ) + 1
    change (4/3 : ℝ) *
      (n^2 * (corner m - K/3 - K*ca r/n) +
        n^2 * (imbalance m - K*wa r/n)) = scaled (m+1)
    have hn : n ≠ 0 := ne_of_gt (by dsimp [n]; positivity)
    have hK : 4*K/9 = 2 * Real.sqrt 3 / (3 * Real.pi) := by dsimp [K]; ring
    have hK' : -(4*K/27) = -(2 * Real.sqrt 3) / (9 * Real.pi) := by dsimp [K]; ring
    dsimp only [scaled]
    rw [decomp, Nat.cast_add, Nat.cast_one, ← hK, ← hK']
    change _ = n * (n/9 + 4*n/3*(corner m + imbalance m) -
      (4*K/9+1/9)*n - -(4*K/27))
    calc
      _ = (4/3 : ℝ) * n^2 * (corner m + imbalance m - K/3 - K*(ca r+wa r)/n) := by ring
      _ = _ := by rw [first r hr]; field_simp [hn]; ring
  refine ⟨?_, shifted 0 (by decide), shifted 1 (by decide)⟩
  apply (tendsto_add_atTop_iff_nat 1).1
  convert shifted 2 (by decide) using 1
  funext k
  congr 1

end OMA.R_arxiv_2610_17046_R1
