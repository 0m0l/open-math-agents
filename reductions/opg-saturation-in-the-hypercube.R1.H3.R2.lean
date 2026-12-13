import OMAReductions.R_opg_saturation_in_the_hypercube_R1
import Mathlib

-- Credit: @chenran818
-- One-sided block-extension and incremental-cost reduction; all analytic steps proved.
namespace OMA.R_opg_saturation_in_the_hypercube_R1_H3_R2
open OMA.S_opg_saturation_in_the_hypercube
open Filter Set
open scoped Topology

theorem limit_of_eventual_upper (a : ℕ → ℝ) (h0 : ∀ d, 0 ≤ a d)
    (h : ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d ≥ D, ∃ N : ℕ, ∀ n ≥ N, a n ≤ a d + ε) :
    ∃ L : ℝ, Tendsto a atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨D,hD⟩ := h (ε/4) (by positivity)
  let T := a '' Ici D
  have hb : BddBelow T := by
    refine ⟨0,?_⟩
    rintro _ ⟨d,hd,rfl⟩
    exact h0 d
  have ht : T.Nonempty := ⟨a D,D,mem_Ici.mpr le_rfl,rfl⟩
  obtain ⟨z,hz,hzlt⟩ := exists_lt_of_csInf_lt ht (show sInf T < sInf T + ε/4 by linarith)
  obtain ⟨d,hd,rfl⟩ := hz
  obtain ⟨N,hN⟩ := hD d hd
  refine ⟨max N D,?_⟩
  intro m hm n hn
  have hlm : sInf T ≤ a m := csInf_le hb ⟨m,le_trans (le_max_right _ _) hm,rfl⟩
  have hln : sInf T ≤ a n := csInf_le hb ⟨n,le_trans (le_max_right _ _) hn,rfl⟩
  have hum := hN m (le_trans (le_max_left _ _) hm)
  have hun := hN n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem limit_of_blocks (a : ℕ → ℝ) (h0 : ∀ d, 0 ≤ a d)
    (hblock : ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d ≥ D, ∃ Q : ℕ,
      ∀ q ≥ Q, a (q*d) ≤ a d + ε)
    (hstep : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ d ≥ M, a (d+1) ≤ a d + ε) :
    ∃ L : ℝ, Tendsto a atTop (𝓝 L) := by
  apply limit_of_eventual_upper a h0
  intro ε hε
  obtain ⟨D,hD⟩ := hblock (ε/2) (by positivity)
  refine ⟨max D 1,?_⟩
  intro d hd
  have hdpos : 0 < d := by omega
  obtain ⟨Q,hQ⟩ := hD d (le_trans (le_max_left _ _) hd)
  let δ : ℝ := ε/(2*d)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨M,hM⟩ := hstep δ hδ
  refine ⟨(max Q M)*d,?_⟩
  intro n hn
  let q := n/d
  let r := n%d
  have hq : max Q M ≤ q := (Nat.le_div_iff_mul_le hdpos).mpr hn
  have hqm : M ≤ q*d := le_trans (le_trans (le_max_right _ _) hq) (by simpa using Nat.mul_le_mul_left q (show 1≤d by omega))
  have hr : r<d := Nat.mod_lt n hdpos
  have hnr : q*d+r=n := by dsimp [q,r]; simpa [Nat.mul_comm] using Nat.div_add_mod n d
  have hqbound := hQ q (le_trans (le_max_left _ _) hq)
  have hiter : ∀ i : ℕ, a (q*d+i) ≤ a (q*d) + (i:ℝ)*δ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h := hM (q*d+i) (by omega)
      change a (q*d+i+1) ≤ a (q*d) + ((i+1 : ℕ):ℝ)*δ
      push_cast
      linarith
  have hinc := hiter r
  have hδd : (d:ℝ)*δ = ε/2 := by
    dsimp [δ]
    field_simp
  have hrd : (r:ℝ)*δ ≤ ε/2 := by
    rw [←hδd]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hδ.le
  rw [hnr] at hinc
  linarith

theorem ratio_upper (s : ℕ → ℕ) (i j k : ℕ) (hij : i ≤ j) (hk : 0 < k)
    (h : k*s j ≤ k*2^(j-i)*s i+2^j) :
    (s j:ℝ)/2^j ≤ (s i:ℝ)/2^i+1/(k:ℝ) := by
  have he : (2:ℝ)^j = 2^(j-i)*2^i := by rw [←pow_add,Nat.sub_add_cancel hij]
  have h' : (k:ℝ)*(s j:ℝ) ≤ (k:ℝ)*2^(j-i)*(s i:ℝ)+2^j := by exact_mod_cast h
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^j)).mpr
  calc
    (s j:ℝ) ≤ ((k:ℝ)*2^(j-i)*(s i:ℝ)+2^j)/(k:ℝ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    _ = ((s i:ℝ)/2^i+1/(k:ℝ))*2^j := by
      rw [he]
      field_simp

theorem small_recip (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ 1/(k:ℝ) ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have hkpos : 0 < (k:ℝ) := lt_trans (by positivity) hk
  exact ⟨k,by exact_mod_cast hkpos,(div_le_iff₀ hkpos).mpr (by
    have := (div_lt_iff₀ hε).mp hk
    linarith [this])⟩

theorem nat_block_limit (s : ℕ → ℕ)
    (hblock : ∀ k : ℕ, 0 < k → ∃ D : ℕ, ∀ d ≥ D, ∃ Q : ℕ, 1 ≤ Q ∧
      ∀ q ≥ Q, k*s (q*d) ≤ k*2^(q*d-d)*s d+2^(q*d))
    (hstep : ∀ k : ℕ, 0 < k → ∃ D : ℕ, ∀ d ≥ D,
      k*s (d+1) ≤ 2*k*s d+2^(d+1)) :
    ∃ L : ℝ, Tendsto (fun d : ℕ => (s d:ℝ)/2^d) atTop (𝓝 L) := by
  apply limit_of_blocks
  · intro d
    positivity
  · intro ε hε
    obtain ⟨k,hk,hkε⟩ := small_recip ε hε
    obtain ⟨D,hD⟩ := hblock k hk
    refine ⟨D,?_⟩
    intro d hd
    obtain ⟨Q,hQ1,hQ⟩ := hD d hd
    refine ⟨Q,?_⟩
    intro q hq
    have hdq : d ≤ q*d := by
      have hq1 : 1 ≤ q := le_trans hQ1 hq
      simpa using Nat.mul_le_mul_right d hq1
    exact (ratio_upper s d (q*d) k hdq hk (hQ q hq)).trans (by linarith)
  · intro ε hε
    obtain ⟨k,hk,hkε⟩ := small_recip ε hε
    obtain ⟨D,hD⟩ := hstep k hk
    refine ⟨D,?_⟩
    intro d hd
    have h : k*s (d+1) ≤ k*2^(d+1-d)*s d + 2^(d+1) := by
      simpa [Nat.add_sub_cancel_left, mul_comm k 2] using hD d hd
    exact (ratio_upper s d (d+1) k (by omega) hk h).trans (by linarith)


/-- A block-extension inequality: lift a good seed dimension d to sufficiently large
integer multiples q*d, with asymptotically vanishing normalized overhead as d grows. -/
def H1 : Prop := ∀ m k : ℕ, 3 ≤ m → 0 < k → ∃ D : ℕ, ∀ d ≥ D,
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ q ≥ Q,
      k*sat (hypercube (q*d)) (hypercube m) ≤
        k*2^(q*d-d)*sat (hypercube d) (hypercube m)+2^(q*d)

/-- One-dimensional extension: the positive normalized increment tends to zero.
Only the upper bound is needed; no lower bound or summability assertion is required. -/
def H2 : Prop := ∀ m k : ℕ, 3 ≤ m → 0 < k → ∃ D : ℕ, ∀ d ≥ D,
    k*sat (hypercube (d+1)) (hypercube m) ≤
      2*k*sat (hypercube d) (hypercube m)+2^(d+1)

theorem main : H1 → H2 → OMA.R_opg_saturation_in_the_hypercube_R1.H3 := by
  intro h1 h2 _ m hm
  exact nat_block_limit (fun d => sat (hypercube d) (hypercube m))
    (fun k hk => h1 m k hm hk) (fun k hk => h2 m k hm hk)

end OMA.R_opg_saturation_in_the_hypercube_R1_H3_R2
