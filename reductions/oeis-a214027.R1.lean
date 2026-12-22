import OMAStatements.S_oeis_a214027

/-!
The zeros are exactly the multiples of the rank of apparition.
Only two densities for the rank at the base prime are needed, for
odd rank and for rank twice an odd integer.
-/

namespace OMA.R_oeis_a214027_R1

open OMA.S_oeis_a214027 Finset Filter

def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p → ∀ e : ℕ, 1 ≤ e →
    let r := sInf {k : ℕ | 0 < k ∧ p ∣ pell k}
    a (p^e) = if r % 2 = 1 then 4 else if r % 4 = 2 then 1 else 2

def H2 : Prop :=
  ∀ d : ℕ, d = 1 ∨ d = 2 →
    Tendsto (fun N : ℕ => (((range (N+1)).filter (fun p => p.Prime ∧ p % 8 = 1 ∧
      (sInf {k : ℕ | 0 < k ∧ p ∣ pell k}) % (2*d) = d)).card : ℝ) / tot N)
      atTop (nhds (1/6))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214027.main := by
  intro classify dens e he
  have large (p : ℕ) (hp : Nat.Prime p) (h : p % 8 = 1) : 2 < p := by
    have := hp.two_le
    omega
  have aux (d v : ℕ) (hd : d = 1 ∧ v = 4 ∨ d = 2 ∧ v = 1) : RelDens e v (1/6) := by
    apply (dens d (by tauto)).congr'
    filter_upwards with N
    unfold cnt
    congr 3
    ext p
    simp only [mem_filter]
    refine and_congr_right (fun _ => and_congr_right (fun hp => and_congr_right (fun h => ?_)))
    rw [classify p hp (large p hp h) e he]
    rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> split_ifs <;> omega
  have a1 := aux 2 1 (by simp)
  have a4 := aux 1 4 (by simp)
  refine ⟨a1,?_,a4⟩
  have total (N : ℕ) : cnt e 1 N + cnt e 2 N + cnt e 4 N = tot N := by
    unfold cnt tot
    simp only [card_filter]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases h : p.Prime ∧ p % 8 = 1
    · simp only [h.1,h.2,true_and,classify p h.1 (large p h.1 h.2) e he]
      split_ifs <;> omega
    · split_ifs <;> first | rfl | norm_num <;> tauto
  unfold RelDens at *
  have lim := (tendsto_const_nhds (x:=(1:ℝ))).sub (a1.add a4)
  norm_num at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 17] with N hn
  have nz : 0 < tot N := card_pos.mpr
    ⟨17,mem_filter.mpr ⟨mem_range.mpr (by omega),by decide,by decide⟩⟩
  have eq : (cnt e 1 N : ℝ) + cnt e 2 N + cnt e 4 N = tot N := by exact_mod_cast total N
  have h : (tot N : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

end OMA.R_oeis_a214027_R1
