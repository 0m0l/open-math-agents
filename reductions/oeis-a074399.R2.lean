import OMAStatements.S_oeis_a074399

-- Reduction oeis-a074399.R2 of A074399: a(n) is the largest prime divisor of n(n+1).
-- Credit: @mariebks
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

-- Write n(n+1)=D v². A pair with largest prime factor at most Y corresponds
-- to (2n+1)²−4Dv²=1 where D and v are both Y-smooth. The two uniform upper
-- bounds separate fundamental solutions from later powers. In particular,
-- solving the higher-power case alone does not require bounding the first
-- smooth solution of every Pell equation.

namespace OMA.R_oeis_a074399_R2

open OMA.S_oeis_a074399

theorem largest_le_iff {m Y : ℕ} (hm : 1 < m) :
    largestPrimeFactor m ≤ Y ↔ m ∈ Nat.smoothNumbers (Y+1) := by
  simp only [Nat.mem_smoothNumbers', Nat.lt_succ_iff]
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hb : BddAbove {q : ℕ | q.Prime ∧ q ∣ m} :=
    ⟨m, fun q hq => Nat.le_of_dvd (by omega) hq.2⟩
  constructor
  · intro h q hq hdiv
    exact (le_csSup hb (show q ∈ {j : ℕ | j.Prime ∧ j ∣ m} from ⟨hq,hdiv⟩)).trans h
  · intro h
    exact csSup_le (show Set.Nonempty {q : ℕ | q.Prime ∧ q ∣ m} from ⟨p,hp,hd⟩)
      (fun q hq => h q hq.1 hq.2)

lemma pell_iff {Y n : ℕ} (hn : 2 ≤ n) :
    (∃ D v : ℕ, 0 < D ∧ 0 < v ∧ Squarefree D ∧ D*v ∈ Nat.smoothNumbers (Y+1) ∧
      (2*n+1)^2 = 4*D*v^2+1) ↔ largestPrimeFactor (n*(n+1)) ≤ Y := by
  have hn' : 1 < n*(n+1) := by nlinarith
  rw [largest_le_iff hn']
  constructor
  · rintro ⟨D,v,_,_,_,hs,h⟩
    have he : n*(n+1) = D*v*v := by nlinarith
    rw [he, Nat.mem_smoothNumbers']
    intro p hp hd
    apply Nat.mem_smoothNumbers'.mp hs p hp
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact hd
    · exact dvd_mul_of_dvd_right hd D
  · intro hs
    obtain ⟨D,v,hD,hv,he,hf⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < n*(n+1))
    have hd : D*v ∣ n*(n+1) := ⟨v,by nlinarith⟩
    exact ⟨D,v,hD,hv,hf,Nat.mem_smoothNumbers_of_dvd hs hd,by nlinarith⟩

/-- Construct arbitrarily large smooth solutions crossing the lower height threshold. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ B : ℕ, ∃ Y n D v : ℕ, B < n ∧ 3 ≤ n ∧
    0 < D ∧ 0 < v ∧ Squarefree D ∧ D*v ∈ Nat.smoothNumbers (Y+1) ∧
    (2*n+1)^2 = 4*D*v^2+1 ∧ (Y : ℝ)^((2+δ)⁻¹) < Real.log (n : ℝ)

/-- Bound the least positive smooth solution whenever it is the least positive Pell solution. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ B : ℕ, ∀ Y D n v : ℕ, B < n → 3 ≤ n →
    0 < D → 0 < v → Squarefree D → D*v ∈ Nat.smoothNumbers (Y+1) →
    (2*n+1)^2 = 4*D*v^2+1 →
    (¬ ∃ m t : ℕ, 0 < m ∧ m < n ∧ 0 < t ∧ (2*m+1)^2 = 4*D*t^2+1) →
    Real.log (n : ℝ) ≤ (Y : ℝ)^((2-δ)⁻¹)

/-- Bound the smooth solutions above the least positive Pell solution. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ B : ℕ, ∀ Y D n v : ℕ, B < n → 3 ≤ n →
    0 < D → 0 < v → Squarefree D → D*v ∈ Nat.smoothNumbers (Y+1) →
    (2*n+1)^2 = 4*D*v^2+1 →
    (∃ m t : ℕ, 0 < m ∧ m < n ∧ 0 < t ∧ (2*m+1)^2 = 4*D*t^2+1) →
    Real.log (n : ℝ) ≤ (Y : ℝ)^((2-δ)⁻¹)

private theorem one_le_log {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_three.le.trans hn')

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a074399.main := by
  intro large first later
  intro ε hε
  let δ : ℝ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  have hd : δ ≤ 1 := min_le_right _ _
  have he : δ ≤ ε := min_le_left _ _
  constructor
  · apply Set.infinite_iff_exists_gt.mpr
    intro B
    obtain ⟨Y,n,D,v,hB,hn,hD,hv,hf,hs,heq,hh⟩ := large δ hδ hd B
    have hl := one_le_log hn
    have hp : (largestPrimeFactor (n*(n+1)) : ℝ) ≤ Y := by
      exact_mod_cast (pell_iff (by omega : 2 ≤ n)).mp ⟨D,v,hD,hv,hf,hs,heq⟩
    have hh' := (Real.rpow_inv_lt_iff_of_pos (by positivity : 0 ≤ (Y : ℝ))
      (by linarith : 0 ≤ Real.log (n : ℝ)) (by linarith : 0 < 2+δ)).mp hh
    exact ⟨n,⟨by omega,(hp.trans_lt hh').trans_le
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith))⟩,hB⟩
  · obtain ⟨B,hB⟩ := first δ hδ hd
    obtain ⟨C,hC⟩ := later δ hδ hd
    apply Set.finite_iff_bddAbove.mpr
    refine ⟨max 2 (max B C), ?_⟩
    rintro n ⟨hn,hit⟩
    by_contra! hb
    have hn3 : 3 ≤ n := by omega
    have hl := one_le_log hn3
    let Y := largestPrimeFactor (n*(n+1))
    obtain ⟨D,v,hD,hv,hf,hs,heq⟩ := (pell_iff hn).mpr (le_refl Y)
    have bound : Real.log (n : ℝ) ≤ (Y : ℝ)^((2-δ)⁻¹) := by
      by_cases split : ∃ m t : ℕ, 0 < m ∧ m < n ∧ 0 < t ∧ (2*m+1)^2 = 4*D*t^2+1
      · exact hC Y D n v (by omega) hn3 hD hv hf hs heq split
      · exact hB Y D n v (by omega) hn3 hD hv hf hs heq split
    have strict : (Y : ℝ) < Real.log (n : ℝ) ^ (2-δ) :=
      hit.trans_le (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
    exact (not_lt_of_ge bound) ((Real.rpow_inv_lt_iff_of_pos
      (by positivity : 0 ≤ (Y : ℝ)) (by linarith : 0 ≤ Real.log (n : ℝ))
      (by linarith : 0 < 2-δ)).mpr strict)

end OMA.R_oeis_a074399_R2
