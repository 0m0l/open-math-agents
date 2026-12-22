import OMAReductions.R_Erdos263_erdos_263_parts_i_R4

/-!
Extends the LCM argument of R4 (the R3 team) with the Sylvester
obstruction of the R2 team. The tail estimates and integrality below
use their lemmas and follow the setup of R3.lcm_core.
-/
namespace Prefix263
open Filter Topology OMA.R_Erdos263_erdos_263_parts_i_R2

private lemma propagate (b : ℕ → ℕ) (T : ℕ → ℝ)
    (hb : ∀ i, 0 < b i) (ht : ∀ i, 0 < T i)
    (recT : ∀ i, T i = 1 / b i + T (i+1))
    (K : ℝ) (hk : 0 < K) (n : ℕ)
    (close : ∀ i ≥ n, |(b i : ℝ) * T (i+1) / T i - 1| < 1 / K)
    (d : ℕ) (hd : 0 < d) (z : ℤ)
    (hz : (d : ℝ) * T n = z) (bound : (z : ℝ) ≤ K) :
    ∀ i ≥ n, (b i : ℝ) * T (i+1) = T i := by
  have step (i : ℕ) (hi : n ≤ i) (D : ℕ) (hD : 0 < D)
      (e : (D : ℝ) * T i = z) : ((D * b i : ℕ) : ℝ) * T (i+1) = z := by
    have pos : 0 < (D : ℝ) * T i := mul_pos (by positivity) (ht i)
    have small := mul_lt_mul_of_pos_right (close i hi) pos
    rw [← abs_of_pos pos, ← abs_mul] at small
    rw [abs_of_pos pos, e] at small
    have upper : 1 / K * (z : ℝ) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hk, mul_one]
      exact bound
    have iden : ((b i : ℝ) * T (i+1) / T i - 1) * (z : ℝ) =
        (((b i : ℤ) * z - D - z : ℤ) : ℝ) := by
      push_cast
      rw [← e]
      have h := recT i
      have hbi : (b i : ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
      rw [sub_mul, div_mul_eq_mul_div, ← mul_assoc _ (D : ℝ), mul_div_cancel_right₀ _ (ht i).ne']
      field_simp at h
      nlinarith [congrArg (fun x : ℝ => x * D) h]
    rw [iden] at small
    have gap : |(b i : ℤ) * z - D - z| < 1 := by exact_mod_cast small.trans_le upper
    have eq : (b i : ℤ) * z - D = z := by have := abs_lt.mp gap; omega
    have eq' : (b i : ℝ) * z - D = z := by exact_mod_cast eq
    have h := recT i
    have hbi : (b i : ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
    field_simp at h
    push_cast
    rw [← e] at eq' ⊢
    nlinarith [congrArg (fun x : ℝ => x * D) h]
  have aux : ∀ i ≥ n, ∃ D : ℕ, 0 < D ∧ (D : ℝ) * T i = z := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact ⟨d,hd,hz⟩
    | succ i hi ih =>
      obtain ⟨D,hD,e⟩ := ih
      exact ⟨_,Nat.mul_pos hD (hb i),step i hi D hD e⟩
  intro i hi
  obtain ⟨D,hD,e⟩ := aux i hi
  have h := step i hi D hD e
  push_cast at h
  rw [mul_assoc, ← e] at h
  exact mul_left_cancel₀ (by positivity : (D : ℝ) ≠ 0) h

private lemma impossible (b : ℕ → ℕ) (T : ℕ → ℝ)
    (hb : ∀ i, 0 < b i) (ht : ∀ i, 0 < T i)
    (recT : ∀ i, T i = 1 / b i + T (i+1))
    (lim : Tendsto (fun i : ℕ => (b i : ℝ) / ((2 ^ 2 ^ i : ℕ) : ℝ)) atTop (𝓝 1))
    (n : ℕ) (h : ∀ i ≥ n, (b i : ℝ) * T (i+1) = T i) : False := by
  have inv (i : ℕ) (hi : n ≤ i) : ((b i : ℝ) - 1) * T i = 1 := by
    have e := recT i
    have bi : (b i : ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
    field_simp at e
    nlinarith [h i hi]
  have base : 2 ≤ b n := by
    by_contra! hlt
    have he : b n = 1 := by have := hb n; omega
    simpa [he] using inv n le_rfl
  have recB (i : ℕ) (hi : n ≤ i) : b (i+1) + b i = b i * b i + 1 := by
    have eq := inv i hi
    rw [← h i hi] at eq
    have e : (b (i+1) : ℝ) - 1 = ((b i : ℝ) - 1) * b i := by
      apply mul_right_cancel₀ (ht (i+1)).ne'
      rw [inv (i+1) (by omega), mul_assoc, eq]
    have r : (b (i+1) : ℝ) + b i = b i * (b i : ℝ) + 1 := by linarith
    exact_mod_cast r
  have shift : Tendsto (fun j : ℕ => n+j) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat n
  refine Erdos263Lam.sylvester_not_tendsto_one_nat
    (fun j => 2 ^ 2 ^ (n+j)) (fun j => b (n+j)) ?_ base ?_ ?_ (lim.comp shift)
  · exact Nat.le_self_pow (by positivity) _
  · intro j
    simp only [← Nat.add_assoc, pow_succ (2 : ℕ) (n+j), pow_mul, sq]
  · intro j
    exact recB (n+j) (by omega)

private lemma ratio (b : ℕ → ℕ) (T : ℕ → ℝ)
    (lim : Tendsto (fun i : ℕ => (b i : ℝ) / ((2 ^ 2 ^ i : ℕ) : ℝ)) atTop (𝓝 1))
    (prodT : Tendsto (fun i : ℕ => ((2 ^ 2 ^ i : ℕ) : ℝ) * T i) atTop (𝓝 1)) :
    Tendsto (fun i => (b i : ℝ) * T (i+1) / T i) atTop (𝓝 1) := by
  have h := (lim.mul (prodT.comp (tendsto_add_atTop_nat 1))).div prodT one_ne_zero
  rw [mul_one, div_one] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [Pi.div_apply, Function.comp_apply, pow_succ (2 : ℕ) i, pow_mul, Nat.cast_pow]
  field_simp

/-- Uniform integer gap for *any* denominator clearing the tail, including
the reduced denominator. No rationality assumption on the full series. -/
theorem gap (b : ℕ → ℕ) (T : ℕ → ℝ)
    (hb : ∀ i, 0 < b i) (ht : ∀ i, 0 < T i)
    (recT : ∀ i, T i = 1 / b i + T (i+1))
    (lim : Tendsto (fun i : ℕ => (b i : ℝ) / ((2 ^ 2 ^ i : ℕ) : ℝ)) atTop (𝓝 1))
    (prodT : Tendsto (fun i : ℕ => ((2 ^ 2 ^ i : ℕ) : ℝ) * T i) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, ∀ d : ℕ, 0 < d → ∀ z : ℤ, (d : ℝ) * T n = z →
      1 ≤ (z : ℝ) * |(b n : ℝ) * T (n+1) / T n - 1| := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp (ratio b T lim prodT) 1 one_pos)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro d hd z hz
  have bi : (b n : ℝ) ≠ 0 := by exact_mod_cast (hb n).ne'
  have e := recT n
  field_simp at e
  have iden : ((b n : ℝ) * T (n+1) / T n - 1) * (z : ℝ) =
      (((b n : ℤ) * z - d - z : ℤ) : ℝ) := by
    push_cast
    rw [← hz, sub_mul, div_mul_eq_mul_div, ← mul_assoc _ (d : ℝ),
      mul_div_cancel_right₀ _ (ht n).ne']
    nlinarith [congrArg (fun x : ℝ => x * d) e]
  have zp : 0 < (z : ℝ) := hz ▸ mul_pos (by positivity) (ht n)
  rw [mul_comm, ← abs_of_pos zp, ← abs_mul, iden]
  by_contra! h
  have g : |(b n : ℤ) * z - d - z| < 1 := by exact_mod_cast h
  have gz : (b n : ℤ) * z - d - z = 0 := by have := abs_lt.mp g; omega
  rw [gz, Int.cast_zero] at iden
  have eq := (div_eq_iff (ht n).ne').mp
    (sub_eq_zero.mp ((mul_eq_zero.mp iden).resolve_right zp.ne'))
  have u : ((b n : ℝ) - 1) * T n = 1 := by nlinarith
  have hbn : 1 ≤ b n := hb n
  have hu : ((b n - 1 : ℕ) : ℝ) * T n = (↑(1 : ℤ) : ℝ) := by
    simpa [Nat.cast_sub hbn] using u
  have hd' : 0 < b n - 1 := by
    by_contra! hle
    rw [show b n - 1 = 0 by omega] at hu
    norm_num at hu
  apply impossible b T hb ht recT lim n
  refine propagate b T hb ht recT 1 one_pos n ?_ _ hd' 1 hu (by simp)
  intro i hi
  simpa [Real.dist_eq] using hN i (hn.trans hi)

/-- A bounded subsequence of prefix LCM ratios suffices for irrationality. -/
theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (hrat : Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1))
    (C : ℝ) (hc : 0 < C)
    (often : ∀ N : ℕ, ∃ n ≥ N, (((Finset.range n).lcm b : ℕ) : ℝ) ≤ C * ((2 ^ 2 ^ n : ℕ) : ℝ)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / b n) := by
  rw [Irrational]
  rintro ⟨r, hr⟩
  have hq : 0 < r.den := r.pos
  have hrat' : Tendsto (fun n : ℕ => (b n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h := hrat.inv₀ (by norm_num : (1:ℝ) ≠ 0)
    simpa [Pi.inv_def, inv_div] using h
  have hsum : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb hrat'
  set L : ℕ → ℕ := fun n => (Finset.range n).lcm b with hL
  set T : ℕ → ℝ := fun n => ∑' k : ℕ, (1:ℝ) / (b (n + k) : ℝ) with hTdef
  have hdvd : ∀ k n : ℕ, k < n → b k ∣ L n := fun k n hkn => Erdos263P1Lcm.b_dvd_L hkn
  have hLpos : ∀ n : ℕ, 0 < L n := by
    intro n
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  have hTrec : ∀ n : ℕ, T n = (1:ℝ) / (b n) + T (n + 1) := by
    intro n
    have h := Erdos263P1Lcm.tail_eq hsum n
    simpa [T, Nat.add_assoc] using h
  have hTpos : ∀ n : ℕ, 0 < T n := by
    intro n
    have hs : Summable (fun k : ℕ => (1:ℝ) / (b (n + k) : ℝ)) := by
      have h := (summable_nat_add_iff n).mpr hsum
      simpa [Nat.add_comm] using h
    refine hs.tsum_pos (fun k => by positivity) 0 ?_
    simp only [Nat.add_zero]
    exact div_pos one_pos (by exact_mod_cast hb n)
  have hS0 : T 0 = (r.num : ℝ) / r.den := by
    simpa [T, Rat.cast_def] using hr.symm
  have prodT := OMA263B.a_mul_T_tendsto_one b hb hrat hsum
  let K := (r.den : ℝ) * C * 2
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp (ratio b T hrat' prodT) (1/K) (by positivity)).and
      (prodT.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))))
  obtain ⟨n,hn,hl⟩ := often N
  obtain ⟨z,hz⟩ := Erdos263Integrality.y_int (L := L) (T := T) hb hdvd hTrec hq hS0 n
  apply impossible b T hb hTpos hTrec hrat' n
  refine propagate b T hb hTpos hTrec K hk n ?_ (r.den * L n)
    (Nat.mul_pos hq (hLpos n)) z (by rw [Nat.cast_mul]; exact hz) ?_
  · intro i hi
    simpa [Real.dist_eq] using (hN i (hn.trans hi)).1
  · rw [← hz]
    calc
      _ ≤ (r.den : ℝ) * (C * ((2 ^ 2 ^ n : ℕ) : ℝ)) * T n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) (hTpos n).le
      _ = (r.den : ℝ) * C * (((2 ^ 2 ^ n : ℕ) : ℝ) * T n) := by ring
      _ ≤ K := mul_le_mul_of_nonneg_left (hN n hn).2.le (by positivity)

end Prefix263

namespace OMA.R_Erdos263_erdos_263_parts_i_R4_H1_R1
open Filter Topology

/-- Bounded visits, proved below. Unlike R5, no bound between visits is needed. -/
def H1 : Prop :=
  ∀ b : ℕ → ℕ, (∀ i, 0 < b i) →
    Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1) →
    ∀ C : ℝ, 0 < C →
    (∀ N : ℕ, ∃ n ≥ N, (((Finset.range n).lcm b : ℕ) : ℝ) ≤ C * ((2 ^ 2 ^ n : ℕ) : ℝ)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / b n)

/-- Remaining case. The normalized prefix LCM tends to infinity. -/
def H2 : Prop :=
  ∀ b : ℕ → ℕ, (∀ i, 0 < b i) →
    (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N,
      C * ((2 ^ 2 ^ n : ℕ) : ℝ) < (((Finset.range n).lcm b : ℕ) : ℝ)) →
    Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1) →
    Irrational (∑' n : ℕ, (1 : ℝ) / b n)

theorem bounded_visits : H1 := Prefix263.irrational

theorem main : H1 → H2 → OMA.R_Erdos263_erdos_263_parts_i_R4.H1 := by
  intro bounded diverges b hb _ _ lim
  by_contra rational
  apply rational
  refine diverges b hb (fun C hc => ?_) lim
  by_contra fails
  push Not at fails
  exact rational (bounded b hb lim C hc fails)

end OMA.R_Erdos263_erdos_263_parts_i_R4_H1_R1
