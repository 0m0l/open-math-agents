import OMAStatements.S_mo_478074
import Mathlib

/-! On a run of failures the parameter increases. The probability of each
next failure is therefore bounded by the first failure probability on that
run. This makes every eventually all-false path a null singleton. There
are only countably many such paths. -/

open MeasureTheory Filter Topology OMA.S_mo_478074

private abbrev Sample := OMA.S_mo_478074.Path

private def zeroTail {N : ℕ} (w : Fin N → Bool) : Sample :=
  fun i => if h : i < N then w ⟨i,h⟩ else false

private theorem escapes (x : Sample) (hx : ∀ N, ∃ i ≥ N, x i = true) :
    Tendsto (total x) atTop atTop := by
  have step (n : ℕ) : total x (n+1) = total x n + (if x n then 1 else 0) := by
    simp only [total,Finset.sum_range_succ]
  have mono : Monotone (total x) := monotone_nat_of_le_succ fun n => by
    rw [step]
    omega
  apply mono.tendsto_atTop_atTop
  intro k
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨i,hi,one⟩ := hx n
    refine ⟨i+1,?_⟩
    rw [step,one,if_pos rfl]
    have := mono hi
    omega

theorem OMA.solution : type_of% @OMA.S_mo_478074.main := by
  intro σ hmono prob μ _ trans
  have nullTail (N : ℕ) (x : Sample) (hx : ∀ i ≥ N, x i = false) : μ {x} = 0 := by
    let c := 1-σ (theta σ x N)
    have cp : 0 ≤ c := sub_nonneg.mpr (prob _).2.le
    have cl : c < 1 := by dsimp [c]; linarith [(prob (theta σ x N)).1]
    have rising (k : ℕ) : theta σ x N ≤ theta σ x (N+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.add_succ,theta,hx (N+k) (by omega)]
        simp only [Bool.false_eq_true,if_false,sub_zero]
        linarith [(prob (theta σ x (N+k))).1]
    have bound (k : ℕ) :
        μ.real (cylinder x (N+k)) ≤ μ.real (cylinder x N)*c^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.add_succ,trans,hx (N+k) (by omega)]
        simp only [Bool.false_eq_true,if_false]
        calc
          _ ≤ μ.real (cylinder x (N+k))*c :=
            mul_le_mul_of_nonneg_left (sub_le_sub_left (hmono (rising k)) 1) measureReal_nonneg
          _ ≤ _ := by
            simpa only [pow_succ,mul_assoc] using mul_le_mul_of_nonneg_right ih cp
    have lim : Tendsto (fun k : ℕ => μ.real (cylinder x N)*c^k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one cp cl).const_mul (μ.real (cylinder x N))
    have le : μ.real {x} ≤ 0 := by
      apply ge_of_tendsto' lim
      intro k
      have sub : ({x} : Set Sample) ⊆ cylinder x (N+k) := by
        rintro _ rfl
        exact fun _ _ => rfl
      exact (measureReal_mono sub).trans (bound k)
    exact (measureReal_eq_zero_iff (measure_ne_top μ {x})).mp (le_antisymm le measureReal_nonneg)
  have avoid : ∀ᵐ x ∂μ, ∀ (N : ℕ) (w : Fin N → Bool), x ≠ zeroTail w := by
    apply ae_all_iff.mpr
    intro N
    apply ae_all_iff.mpr
    intro w
    apply ae_iff.mpr
    simpa using nullTail N (zeroTail w) (fun i hi => by simp [zeroTail,not_lt.mpr hi])
  filter_upwards [avoid] with x hx
  apply escapes
  intro N
  by_contra! last
  apply hx N (fun i => x i.val)
  funext i
  by_cases h : i < N
  · simp [zeroTail,h]
  · simpa [zeroTail,h] using last i (by omega)
