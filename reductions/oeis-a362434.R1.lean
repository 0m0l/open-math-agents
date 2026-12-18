import OMAStatements.S_oeis_a362434
import Mathlib

namespace OMA.R_oeis_a362434_R1

open Filter Topology Finset
open OMA.S_oeis_a362434

private def candidate (n : ℕ) : ℕ := 1 + (Nat.fib (6*(n+1))/2)^2

/-- The four exhibited representations are all the representations at a listed candidate. -/
def H1 : Prop := ∀ n : ℕ, ways (candidate n) ≤ 4

/-- Every integer with exactly four representations belongs to the explicit family. -/
def H2 : Prop := ∀ x : ℕ, Has4Ways x → ∃ n : ℕ, candidate n = x

section

private theorem half_fib {n : ℕ} (h : 3 ∣ n) :
    Nat.fib n / 2 * 2 = Nat.fib n := by
  apply Nat.div_mul_cancel
  rw [← (by decide : Nat.fib 3 = 2)]
  exact Nat.fib_dvd 3 n h

private theorem candidate_eq (n : ℕ) :
    candidate n = 1 + (Nat.fib (6*(n+1)))^2/4 := by
  have hf := half_fib (n:=6*(n+1)) (by omega)
  unfold candidate
  congr 1
  have he : (Nat.fib (6*(n+1)))^2 = (Nat.fib (6*(n+1))/2)^2 * 4 := by
    conv_lhs => rw [← hf]
    ring
  rw [he]
  simp

private def F (n : ℕ) : ℝ := Nat.fib n

private theorem recurrence (n : ℕ) : F (n+2) = F n + F (n+1) := by
  simp [F,Nat.fib_add_two]

private theorem fib_three_later (n : ℕ) : F (n+3) = F n + 2*F (n+1) := by
  have h := recurrence (n+1)
  rw [show n+1+2=n+3 by omega, show n+1+1=n+2 by omega, recurrence n] at h
  linarith

private theorem fib_six_later (n : ℕ) : F (n+6) = 5*F n + 8*F (n+1) := by
  have h3 := fib_three_later n
  have h4 := recurrence (n+2)
  have h5 := recurrence (n+3)
  have h6 := recurrence (n+4)
  have h2 := recurrence n
  linarith

private theorem alternating_square (n : ℕ) :
    (F n)^2 + F n * F (n+1) - (F (n+1))^2 = -((-1 : ℝ)^n) := by
  induction n with
  | zero => norm_num [F]
  | succ n ih =>
    change (F (n+1))^2 + F (n+1)*F (n+2) - (F (n+2))^2 = -((-1 : ℝ)^(n+1))
    rw [recurrence n, pow_succ (-1 : ℝ) n]
    nlinarith only [ih]

private theorem alternating_det (n : ℕ) :
    F (n+7) * F n - F (n+1) * F (n+6) = -8*((-1 : ℝ)^n) := by
  induction n with
  | zero => norm_num [F]
  | succ n ih =>
    have h := recurrence (n+6)
    rw [show n+6+2=n+1+7 by omega, show n+6+1=n+1+6 by omega] at h
    rw [h, recurrence n, pow_succ]
    nlinarith only [ih]

private theorem ratio_step (n : ℕ) :
    1 / (candidate n : ℝ) =
      (F (6*(n+1)+4) / F (6*(n+1)+3) -
       F (6*n+4) / F (6*n+3)) / 2 := by
  let k := 6*n+3
  have hk : ((-1 : ℝ)^k) = -1 := by
    rw [show k = 2*(3*n+1)+1 by dsimp [k]; omega, pow_succ, pow_mul]
    norm_num
  have hs := alternating_square k
  have hd := alternating_det k
  rw [hk] at hs hd
  have hc : F k * F (k+6) = (F (k+3))^2 + 4 := by
    rw [fib_three_later k, fib_six_later k]
    nlinarith only [hs]
  have hf : ((Nat.fib (6*(n+1))/2 : ℕ) : ℝ) * 2 = F (k+3) := by
    rw [show k+3=6*(n+1) by dsimp [k]; omega, F]
    exact_mod_cast half_fib (n:=6*(n+1)) (by omega)
  have h := show (candidate n : ℝ) = F k * F (k+6) / 4 by
    rw [candidate, Nat.cast_add, Nat.cast_one, Nat.cast_pow, hc]
    nlinarith only [hf, congrArg (fun x : ℝ => x^2) hf]
  have hpos₁ : 0 < F k := by
    unfold F
    exact_mod_cast (Nat.fib_pos.2 (by dsimp [k]; omega : 0 < k))
  have hpos₂ : 0 < F (k+6) := by
    unfold F
    exact_mod_cast (Nat.fib_pos.2 (by omega : 0 < k+6))
  rw [h]
  change 1 / (F k * F (k+6) / 4) =
    (F (k+7) / F (k+6) - F (k+1) / F k) / 2
  field_simp [hpos₁.ne',hpos₂.ne']
  nlinarith only [hd]

private theorem candidate_sum :
    HasSum (fun n : ℕ => 1 / (candidate n : ℝ)) (Real.sqrt 5/4-1/2) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).2
  let ratio (n : ℕ) : ℝ := F (6*n+4) / F (6*n+3)
  have hsum (m : ℕ) : ∑ n ∈ Finset.range m, 1 / (candidate n : ℝ) =
      (ratio m - ratio 0)/2 := by
    simp only [ratio_step]
    simp only [← Finset.sum_div]
    exact congrArg (fun z : ℝ => z/2) (Finset.sum_range_sub ratio m)
  have hlim : Tendsto ratio atTop (𝓝 Real.goldenRatio) := by
    have hi : Tendsto (fun n : ℕ => 6*n+3) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun m => ⟨m, fun n hn => by omega⟩)
    exact tendsto_fib_succ_div_fib_atTop.comp hi
  have h0 : ratio 0 = 3/2 := by norm_num [ratio,F]
  simp_rw [hsum, h0]
  convert (hlim.sub_const (3/2)).div_const 2 using 1
  simp [Real.goldenRatio]
  ring

private def representations (x : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (x+2) ×ˢ Finset.range (x+1)).filter fun p =>
    Nat.fib p.1 + p.2^2 = x)

private theorem representation_mem {x i j : ℕ} (h : Nat.fib i + j^2 = x) :
    (i,j) ∈ representations x := by
  have hi := Nat.le_fib_add_one i
  have hj : j ≤ j^2 := by
    cases j
    · simp
    · simp
      nlinarith
  simp only [representations, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega⟩,h⟩

private theorem fourth_representation (n : ℕ) :
    Nat.fib (2*(6*n+3)) + (3*(Nat.fib (6*n+3)/2))^2 = candidate n := by
  let j := 6*n+3
  let y := Nat.fib (j+3)/2
  let z := 3*(Nat.fib j/2)
  have hyr : (y : ℝ)*2 = F (j+3) := by
    unfold y F
    exact_mod_cast half_fib (n:=j+3) (by dsimp [j]; omega)
  have hzr : (z : ℝ)*2 = 3*F j := by
    have h : ((Nat.fib j/2 : ℕ) : ℝ)*2 = F j := by
      unfold F
      exact_mod_cast half_fib (n:=j) (by dsimp [j]; omega)
    push_cast [z]
    linarith
  have hs := alternating_square j
  have hj : (-1 : ℝ)^j = -1 := by
    rw [show j = 2*(3*n+1)+1 by dsimp [j]; omega, pow_succ, pow_mul]
    norm_num
  rw [hj] at hs
  have hd : F (2*j) = F j * (2*F (j+1)-F j) := by
    unfold F
    rw [Nat.fib_two_mul, Nat.cast_mul, Nat.cast_sub]
    · push_cast
      rfl
    · have h := Nat.fib_le_fib_succ (n:=j)
      omega
  have hx : ((y : ℝ)*2)^2 - ((z : ℝ)*2)^2 = 4*(F (2*j)-1) := by
    rw [hyr, hzr, hd, fib_three_later]
    nlinarith only [hs]
  have result : (Nat.fib (2*j) : ℝ) + (z : ℝ)^2 = 1 + (y : ℝ)^2 := by
    change F (2*j) + (z : ℝ)^2 = _
    nlinarith only [hx]
  change Nat.fib (2*j) + z^2 = 1 + (Nat.fib (6*(n+1))/2)^2
  rw [show 6*(n+1)=j+3 by dsimp [j]; omega]
  exact_mod_cast result

private theorem enough_ways (n : ℕ) : 4 ≤ ways (candidate n) := by
  by_cases hz : n=0
  · subst n
    change 4 ≤ (representations (candidate 0)).card
    let selected : Finset (ℕ × ℕ) := {(1,4),(2,4),(6,3),(7,2)}
    have hcard : selected.card = 4 := by decide
    rw [← hcard]
    apply Finset.card_le_card
    intro p hp
    simp only [selected, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> exact representation_mem (by decide)
  let j := 6*n+3
  let y := Nat.fib (6*(n+1))/2
  let z := 3*(Nat.fib j/2)
  let selected : Finset (ℕ × ℕ) := {(1,y),(2,y),(j+3,y-1),(2*j,z)}
  have h3 : j+3 ≠ 2*j := by dsimp [j]; omega
  have h4 : 1 ≠ 2*j := by dsimp [j]; omega
  have h5 : 2 ≠ 2*j := by dsimp [j]; omega
  have hcard : selected.card = 4 := by
    simp [selected, Finset.card_insert_of_notMem,h3,h4,h5]
  change 4 ≤ (representations (candidate n)).card
  rw [← hcard]
  apply Finset.card_le_card
  intro p hp
  simp only [selected, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact representation_mem (by simp [candidate,y])
  · exact representation_mem (by simp [candidate,y])
  · apply representation_mem
    have hf : y*2 = Nat.fib (6*(n+1)) := half_fib (by omega)
    have hp₀ : 0 < y := by
      have hl : 0 < Nat.fib (6*(n+1)) := Nat.fib_pos.mpr (by omega)
      omega
    have ht : y-1+1=y := by omega
    rw [show j+3=6*(n+1) by dsimp [j]; omega, ← hf]
    change y*2 + (y-1)^2 = 1+y^2
    nlinarith only [ht,congrArg (fun k : ℕ => k^2) ht]
  · exact representation_mem (fourth_representation n)

private theorem candidate_strict : StrictMono candidate := by
  intro n m hnm
  have hn : 2 ≤ 6*(n+1) := by omega
  have hf := (Nat.fib_lt_fib hn).2 (by omega : 6*(n+1) < 6*(m+1))
  have hd₁ := half_fib (n:=6*(n+1)) (by omega)
  have hd₂ := half_fib (n:=6*(m+1)) (by omega)
  have hsmall : Nat.fib (6*(n+1))/2 < Nat.fib (6*(m+1))/2 := by omega
  exact Nat.add_lt_add_left (Nat.pow_lt_pow_left hsmall (by decide)) _

private theorem enumeration (h1 : H1) (h2 : H2) (n : ℕ) : a (n+1) = candidate n := by
  have hmem (n : ℕ) : Has4Ways (candidate n) :=
    le_antisymm (h1 n) (enough_ways n)
  have hi : (Set.ofPred Has4Ways).Infinite :=
    (Set.infinite_range_of_injective candidate_strict.injective).mono
      (by rintro _ ⟨k,rfl⟩; exact hmem k)
  have hr : ∀ k : ℕ, Has4Ways k → k ∈ Set.range candidate := by
    intro k hk
    exact h2 k hk
  have ht : (fun k => Has4Ways (candidate k)) = (fun _ => True) := by
    funext k
    exact propext (iff_true_intro (hmem k))
  change Nat.nth Has4Ways n = candidate n
  symm
  simpa [ht] using
    (Nat.nth_comp_of_strictMono (n:=n) candidate_strict hr (fun h => (hi h).elim))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362434.main := by
  intro h1 h2
  constructor
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa using (enumeration h1 h2 k).trans (candidate_eq k)
  · simpa only [enumeration h1 h2] using candidate_sum

end

end OMA.R_oeis_a362434_R1
