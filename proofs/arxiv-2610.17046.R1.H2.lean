import OMAReductions.R_arxiv_2610_17046_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2610.17046.lean (author @LocalSymmetry)
-- The declarations in namespace Arxiv2610 below are copied verbatim from that merged proof (the dependency
-- closure of gSeq_sub_limit, q0_eq_gSeq_mul and the trinomial identities, in their original order).
-- Namespace W4B is new: corner = rho_r(k) * q0 k exactly in each residue class, q0 k = gSeq k * 81k/(81k^2+18k+2)
-- with 0 <= gSeq k - sqrt 3/(2 pi) <= 1/k^3, and the remaining rational functions are evaluated at t = 1/k.


open Filter Topology Finset

namespace Arxiv2610

noncomputable def triP (a b c : ℕ) : ℝ :=
  ((a + b + c).factorial : ℝ) /
    ((a.factorial : ℝ) * (b.factorial : ℝ) * (c.factorial : ℝ) * (3 : ℝ) ^ (a + b + c))

noncomputable def q (m k : ℕ) : ℝ :=
  if 2 * k ≤ m then triP (m - 2 * k) k k else 0

noncomputable def q0 (k : ℕ) : ℝ := triP k k k

noncomputable def T (m : ℕ) : ℝ := ∑ k ∈ range (m + 1), q m k

noncomputable def D (m : ℕ) : ℝ :=
  ∑ k ∈ range (m + 1),
    if 3 * k < m then q m k else if m < 3 * k then -q m k else 0

lemma triP_pos (a b c : ℕ) : 0 < triP a b c := by
  unfold triP; positivity

lemma q_eq_zero_of_gt {m k : ℕ} (h : m < 2 * k) : q m k = 0 := by
  unfold q; rw [if_neg (by omega)]

lemma q_three_mul (k : ℕ) : q (3 * k) k = q0 k := by
  unfold q q0
  rw [if_pos (by omega)]
  have h : 3 * k - 2 * k = k := by omega
  rw [h]

lemma tendsto_mul_q0 :
    Tendsto (fun k : ℕ => (k : ℝ) * q0 k) atTop (𝓝 (Real.sqrt 3 / (2 * Real.pi))) := by
  have hS := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hS3 : Tendsto (fun k : ℕ => Stirling.stirlingSeq (3 * k)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    hS.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.mul_le_mul_left 3 h)
      (fun b => ⟨b, by omega⟩))
  have hlim : Tendsto (fun k : ℕ => (Real.sqrt 3 / 2) * (Stirling.stirlingSeq (3 * k) / (Stirling.stirlingSeq k) ^ 3))
      atTop (𝓝 (Real.sqrt 3 / (2 * Real.pi))) := by
    have h1 : Tendsto (fun k : ℕ => (Real.sqrt 3 / 2) * (Stirling.stirlingSeq (3 * k) / (Stirling.stirlingSeq k) ^ 3))
        atTop (𝓝 ((Real.sqrt 3 / 2) * (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 3))) :=
      (hS3.div (hS.pow 3) (by positivity)).const_mul _
    convert h1 using 2
    have hpi : 0 < Real.sqrt Real.pi := by positivity
    field_simp
    exact Real.sq_sqrt Real.pi_pos.le
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [Stirling.stirlingSeq, q0, triP]
  have h3k : ((3 * k : ℕ) : ℝ) = 3 * (k : ℝ) := by push_cast; ring
  have hkk : k + k + k = 3 * k := by omega
  rw [hkk, h3k]
  have hpow3 : (3 * (k : ℝ) / Real.exp 1) ^ (3 * k) = (3 : ℝ) ^ (3 * k) * ((k : ℝ) / Real.exp 1) ^ (3 * k) := by
    rw [mul_div_assoc, mul_pow]
  have hpow3' : ((k : ℝ) / Real.exp 1) ^ (3 * k) = (((k : ℝ) / Real.exp 1) ^ k) ^ 3 := by
    rw [← pow_mul, mul_comm]
  have hsq1 : Real.sqrt (2 * (3 * (k : ℝ))) = Real.sqrt 3 * Real.sqrt (2 * (k : ℝ)) := by
    rw [show 2 * (3 * (k : ℝ)) = 3 * (2 * (k : ℝ)) by ring, Real.sqrt_mul (by norm_num)]
  rw [hpow3, hpow3', hsq1]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : Real.sqrt (2 * (k : ℝ)) ≠ 0 := by positivity
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h4 : ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
  have h5 : (3 : ℝ) ^ (3 * k) ≠ 0 := by positivity
  field_simp
  exact Real.sq_sqrt (by positivity)

noncomputable def gSeq (k : ℕ) : ℝ :=
  (k : ℝ) * q0 k * (1 + 2 / (9 * (k : ℝ)) + 2 / (81 * (k : ℝ) ^ 2))

lemma q0_succ_ratio (k : ℕ) :
    q0 (k + 1) = q0 k * ((3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) / (9 * ((k : ℝ) + 1) ^ 2)) := by
  unfold q0 triP
  have ha1 : (k + 1) + (k + 1) + (k + 1) = 3 * k + 3 := by omega
  have ha0 : k + k + k = 3 * k := by omega
  rw [ha1, ha0]
  have hf3 : ((3 * k + 3).factorial : ℝ) =
      (3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) * ((3 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hfk : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hf3, hfk, pow_succ, pow_succ, pow_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (3 : ℝ) ^ (3 * k) ≠ 0 := by positivity
  field_simp; ring

lemma q_3k1 (k : ℕ) :
    q (3 * k + 1) k = ((3 * (k : ℝ) + 1) / (3 * ((k : ℝ) + 1))) * q0 k := by
  unfold q q0 triP
  rw [if_pos (by omega)]
  have hs : 3 * k + 1 - 2 * k = k + 1 := by omega
  have ha1 : (k + 1) + k + k = 3 * k + 1 := by omega
  have ha0 : k + k + k = 3 * k := by omega
  rw [hs, ha1, ha0]
  have hf3 : ((3 * k + 1).factorial : ℝ) = (3 * (k : ℝ) + 1) * ((3 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfk : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hf3, hfk, pow_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (3 : ℝ) ^ (3 * k) ≠ 0 := by positivity
  field_simp

lemma gSeq_step (k : ℕ) (hk : 1 ≤ k) :
    gSeq (k + 1) = gSeq k *
      (1 - (14 * (k : ℝ) + 18) / (9 * ((k : ℝ) + 1) ^ 3 * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold gSeq
  rw [q0_succ_ratio k]
  have hpoly : (0 : ℝ) < 81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2 := by positivity
  push_cast; field_simp; ring

lemma tendsto_gSeq : Tendsto gSeq atTop (𝓝 (Real.sqrt 3 / (2 * Real.pi))) := by
  unfold gSeq
  have h1 := tendsto_mul_q0
  have h2 : Tendsto (fun k : ℕ => (1 : ℝ) + 2 / (9 * (k : ℝ)) + 2 / (81 * (k : ℝ) ^ 2)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ha : Tendsto (fun k : ℕ => 2 / (9 * (k : ℝ))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hinv.const_mul (2 / 9 : ℝ)
    have hb : Tendsto (fun k : ℕ => 2 / (81 * (k : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, inv_pow] using
        (hinv.pow 2).const_mul (2 / 81 : ℝ)
    simpa using (tendsto_const_nhds.add ha).add hb
  simpa using h1.mul h2

lemma gSeq_one : gSeq 1 = 202 / 729 := by
  unfold gSeq q0 triP; norm_num

lemma gSeq_sub_succ_bounds (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ gSeq k - gSeq (k + 1) ∧
    gSeq k - gSeq (k + 1) ≤ gSeq k * ((14 * (k : ℝ) + 18) / (9 * ((k : ℝ) + 1) ^ 3 * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hgpos : 0 < gSeq k := by
    unfold gSeq q0; have := triP_pos k k k; positivity
  rw [gSeq_step k hk]
  constructor
  · have : 0 ≤ (14 * (k : ℝ) + 18) / (9 * ((k : ℝ) + 1) ^ 3 * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) := by positivity
    nlinarith
  · linarith

lemma gSeq_antitone {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : gSeq b ≤ gSeq a := by
  induction b with
  | zero => omega
  | succ n ih =>
    by_cases h : a ≤ n
    · linarith [(gSeq_sub_succ_bounds n (by omega)).1, ih h]
    · have : a = n + 1 := by omega
      subst this; exact le_rfl

lemma gSeq_le_one (k : ℕ) (hk : 1 ≤ k) : gSeq k ≤ 1 := by
  have h := gSeq_antitone (by omega : 1 ≤ 1) hk
  rw [gSeq_one] at h; linarith

lemma gSeq_sub_limit (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ gSeq k - Real.sqrt 3 / (2 * Real.pi) ∧
    gSeq k - Real.sqrt 3 / (2 * Real.pi) ≤ 1 / (k : ℝ) ^ 3 := by
  have hstep_le : ∀ j : ℕ, 1 ≤ j →
      gSeq j - gSeq (j + 1) ≤
        1 / ((j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2)) -
        1 / (((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
    intro j hj
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
    have h1 := (gSeq_sub_succ_bounds j hj).2
    have hg := gSeq_le_one j hj
    have hdiff : 1 / ((j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2)) -
        1 / (((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)) =
        3 / ((j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
      field_simp; ring
    rw [hdiff]
    have hfrac_nonneg : 0 ≤ (14 * (j : ℝ) + 18) / (9 * ((j : ℝ) + 1) ^ 3 * (81 * (j : ℝ) ^ 2 + 18 * (j : ℝ) + 2)) := by positivity
    have h2 : gSeq j * ((14 * (j : ℝ) + 18) / (9 * ((j : ℝ) + 1) ^ 3 * (81 * (j : ℝ) ^ 2 + 18 * (j : ℝ) + 2))) ≤
        (14 * (j : ℝ) + 18) / (9 * ((j : ℝ) + 1) ^ 3 * (81 * (j : ℝ) ^ 2 + 18 * (j : ℝ) + 2)) := by nlinarith
    refine h1.trans (h2.trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : 3 * (9 * ((j : ℝ) + 1) ^ 3 * (81 * (j : ℝ) ^ 2 + 18 * (j : ℝ) + 2)) -
        (14 * (j : ℝ) + 18) * ((j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)) =
        54 + 540 * (j : ℝ) + 3525 * (j : ℝ) ^ 2 + 7811 * (j : ℝ) ^ 3 + 6945 * (j : ℝ) ^ 4 + 2173 * (j : ℝ) ^ 5 := by ring
    have hpos : (0 : ℝ) ≤ 54 + 540 * (j : ℝ) + 3525 * (j : ℝ) ^ 2 + 7811 * (j : ℝ) ^ 3 + 6945 * (j : ℝ) ^ 4 + 2173 * (j : ℝ) ^ 5 := by positivity
    linarith
  have hfin : ∀ N : ℕ, k ≤ N →
      0 ≤ gSeq k - gSeq N ∧
      gSeq k - gSeq N ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) -
        1 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N hN
    induction N with
    | zero => omega
    | succ n ih =>
      by_cases h : k ≤ n
      · obtain ⟨ha, hb⟩ := ih h
        have hs1 := (gSeq_sub_succ_bounds n (by omega)).1
        have hs2 := hstep_le n (by omega)
        constructor
        · linarith
        · have heq : (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 2)) =
              ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) := by push_cast; ring
          rw [heq]; linarith
      · have : k = n + 1 := by omega
        subst this
        exact ⟨by linarith, by linarith⟩
  have hlim : Tendsto (fun N : ℕ => gSeq k - gSeq N) atTop (𝓝 (gSeq k - Real.sqrt 3 / (2 * Real.pi))) :=
    tendsto_const_nhds.sub tendsto_gSeq
  have hle_k : 1 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 1 / (k : ℝ) ^ 3 := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (k : ℝ)]
  constructor
  · exact ge_of_tendsto hlim (by filter_upwards [eventually_ge_atTop k] with N hN; exact (hfin N hN).1)
  · refine (le_of_tendsto hlim ?_).trans hle_k
    filter_upwards [eventually_ge_atTop k] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
    have hpos : (0 : ℝ) ≤ 1 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by positivity
    linarith [(hfin N hN).2]

-- Section 4: Recurrence for D(m), Ansatz A(m), Wronskian Contraction, and D(3k)/T(3k) -> 0
noncomputable def A (m : ℕ) : ℝ :=
  let k := m / 3
  match m % 3 with
  | 0 => (1 / 9 + 4 / (243 * (k : ℝ)) + 32 / (2187 * (k : ℝ) ^ 2)) * q0 k
  | 1 => (4 / 9 - 14 / (243 * (k : ℝ)) + 26 / (2187 * (k : ℝ) ^ 2)) * q0 k
  | _ => (-2 / 9 + 22 / (243 * (k : ℝ)) - 142 / (2187 * (k : ℝ) ^ 2)) * q0 k

lemma triP_comm12 (a b c : ℕ) : triP a b c = triP b a c := by
  unfold triP
  have h : a + b + c = b + a + c := by omega
  rw [h]; ring

lemma triP_comm13 (a b c : ℕ) : triP a b c = triP c b a := by
  unfold triP
  have h : a + b + c = c + b + a := by omega
  rw [h]; ring

lemma triP_comm23 (a b c : ℕ) : triP a b c = triP a c b := by
  unfold triP
  have h : a + b + c = a + c + b := by omega
  rw [h]; ring

lemma choose_mul_choose_eq_triP {l x y : ℕ} (h : x + y ≤ l) :
    ((l.choose x : ℝ) * ((l - x).choose y : ℝ)) / (3 : ℝ) ^ l = triP x y (l - x - y) := by
  unfold triP
  have hsum : x + y + (l - x - y) = l := by omega
  rw [hsum]
  have hc1 : (l.choose x : ℝ) * (x.factorial : ℝ) * ((l - x).factorial : ℝ) = (l.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : x ≤ l)
  have hc2 : ((l - x).choose y : ℝ) * (y.factorial : ℝ) * ((l - x - y).factorial : ℝ) = ((l - x).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : y ≤ l - x)
  have h1 : (x.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (y.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((l - x - y).factorial : ℝ) ≠ 0 := by positivity
  have h4 : ((l - x).factorial : ℝ) ≠ 0 := by positivity
  have h5 : (3 : ℝ) ^ l ≠ 0 := by positivity
  rw [div_eq_div_iff h5 (by positivity)]
  have hprod : (l.choose x : ℝ) * ((l - x).choose y : ℝ) *
      ((x.factorial : ℝ) * (y.factorial : ℝ) * ((l - x - y).factorial : ℝ)) = (l.factorial : ℝ) := by
    calc (l.choose x : ℝ) * ((l - x).choose y : ℝ) *
          ((x.factorial : ℝ) * (y.factorial : ℝ) * ((l - x - y).factorial : ℝ))
        = (l.choose x : ℝ) * (x.factorial : ℝ) *
            (((l - x).choose y : ℝ) * (y.factorial : ℝ) * ((l - x - y).factorial : ℝ)) := by ring
      _ = (l.choose x : ℝ) * (x.factorial : ℝ) * ((l - x).factorial : ℝ) := by rw [hc2]
      _ = (l.factorial : ℝ) := hc1
  linear_combination (3 : ℝ) ^ l * hprod

lemma mul_succ_triP (a b c : ℕ) :
    ((a + 1 : ℕ) : ℝ) * triP (a + 1) b c =
      ((((a + b + c : ℕ) : ℝ) + 1) / 3) * triP a b c := by
  unfold triP
  have ha : (a + 1) + b + c = (a + b + c) + 1 := by omega
  rw [ha, Nat.factorial_succ (a + b + c), Nat.factorial_succ a, pow_succ]
  have h1 : (a.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (b.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (c.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (3 : ℝ) ^ (a + b + c) ≠ 0 := by positivity
  push_cast
  field_simp

lemma q0_eq_gSeq_mul (k : ℕ) (hk : 1 ≤ k) :
    q0 k = gSeq k * (81 * (k : ℝ) / (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold gSeq
  field_simp; ring

end Arxiv2610

namespace W4B

open Arxiv2610 Finset Filter Topology

noncomputable def mass (m j : ℕ) : ℝ := (m.choose j : ℝ) * ((m - j).choose j : ℝ) / (3 : ℝ) ^ m

noncomputable def corner (m : ℕ) : ℝ :=
  (((m + 2) / 3 : ℕ) : ℝ) * mass m ((m + 2) / 3) +
    (if m % 3 = 1 then mass m ((m + 2) / 3 - 1) else 0) -
    (if m % 3 = 0 then mass m ((m + 2) / 3) / 3 else 0)

lemma mass_eq_q (m i : ℕ) : mass m i = q m i := by
  unfold mass q
  split_ifs with h
  · rw [choose_mul_choose_eq_triP (by omega : i + i ≤ m), triP_comm13,
      show m - i - i = m - 2 * i by omega]
  · have h0 : (m - i).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]

lemma q_3k2' (k : ℕ) :
    q (3 * k + 2) (k + 1) =
      ((3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) / (9 * ((k : ℝ) + 1) ^ 2)) * q0 k := by
  unfold q q0 triP
  rw [if_pos (by omega)]
  have hs : 3 * k + 2 - 2 * (k + 1) = k := by omega
  have ha1 : k + (k + 1) + (k + 1) = 3 * k + 2 := by omega
  have ha0 : k + k + k = 3 * k := by omega
  rw [hs, ha1, ha0]
  have hf3 : ((3 * k + 2).factorial : ℝ) =
      (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) * ((3 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hfk : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hf3, hfk, pow_succ, pow_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (3 : ℝ) ^ (3 * k) ≠ 0 := by positivity
  field_simp; ring

lemma q_3k4 (k : ℕ) :
    q (3 * (k + 1) + 1) (k + 2) =
      ((3 * (k : ℝ) + 4) * ((k : ℝ) + 1) / (3 * ((k : ℝ) + 2) ^ 2)) * q0 (k + 1) := by
  unfold q q0 triP
  rw [if_pos (by omega)]
  have hs : 3 * (k + 1) + 1 - 2 * (k + 2) = k := by omega
  have ha1 : k + (k + 2) + (k + 2) = 3 * k + 3 + 1 := by omega
  have ha0 : k + 1 + (k + 1) + (k + 1) = 3 * k + 3 := by omega
  rw [hs, ha1, ha0]
  have hf3 : ((3 * k + 3 + 1).factorial : ℝ) =
      (3 * (k : ℝ) + 4) * ((3 * k + 3).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hfk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hf3, hfk2, hfk1, pow_succ (3 : ℝ) (3 * k + 3)]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (3 : ℝ) ^ (3 * k + 3) ≠ 0 := by positivity
  field_simp

lemma corner0 (k : ℕ) : corner (3 * k + 0) = ((k : ℝ) - 1 / 3) * q0 k := by
  unfold corner
  rw [show (3 * k + 0 + 2) / 3 = k by omega, if_neg (by omega), if_pos (by omega)]
  simp only [mass_eq_q, add_zero, q_three_mul]
  ring

lemma corner1 (k : ℕ) : corner (3 * (k + 1) + 1) = (((k : ℝ) + 1) + 1 / 3) * q0 (k + 1) := by
  unfold corner
  rw [show (3 * (k + 1) + 1 + 2) / 3 = k + 2 by omega, if_pos (by omega), if_neg (by omega),
    show k + 2 - 1 = k + 1 by omega]
  simp only [mass_eq_q]
  rw [q_3k4, q_3k1 (k + 1)]
  push_cast
  field_simp
  ring

lemma corner2 (k : ℕ) : corner (3 * k + 2) =
    ((3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) / (9 * ((k : ℝ) + 1))) * q0 k := by
  unfold corner
  rw [show (3 * k + 2 + 2) / 3 = k + 1 by omega, if_neg (by omega), if_neg (by omega)]
  simp only [mass_eq_q]
  rw [q_3k2']
  push_cast
  field_simp
  ring

lemma rat_tool {f : ℕ → ℝ} {φ : ℝ → ℝ} (hφ : ContinuousAt φ 0)
    (h : ∀ k : ℕ, 1 ≤ k → f k = φ ((k : ℝ)⁻¹)) : Tendsto f atTop (𝓝 (φ 0)) := by
  have h0 : Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  exact (hφ.tendsto.comp h0).congr' (eventually_atTop.2 ⟨1, fun k hk => (h k hk).symm⟩)

/-- Second-order limit from `q0 k = gSeq k * w k` and `0 ≤ gSeq k - c0 ≤ 1 / k ^ 3`. -/
lemma lim_tool {f P Q : ℕ → ℝ} {φ ψ : ℝ → ℝ} {M : ℝ}
    (hφ : ContinuousAt φ 0) (hψ : ContinuousAt ψ 0) (hψ0 : ψ 0 = 0)
    (hM : Real.sqrt 3 / (2 * Real.pi) * φ 0 = M)
    (hf : ∀ k : ℕ, 1 ≤ k → f k = Real.sqrt 3 / (2 * Real.pi) * P k +
      (gSeq k - Real.sqrt 3 / (2 * Real.pi)) * Q k)
    (hP : ∀ k : ℕ, 1 ≤ k → P k = φ ((k : ℝ)⁻¹)) (hQ : ∀ k : ℕ, 1 ≤ k → 0 ≤ Q k)
    (hQ3 : ∀ k : ℕ, 1 ≤ k → Q k / (k : ℝ) ^ 3 = ψ ((k : ℝ)⁻¹)) :
    Tendsto f atTop (𝓝 M) := by
  have hQt := rat_tool hψ hQ3
  rw [hψ0] at hQt
  have hE : Tendsto (fun k : ℕ => (gSeq k - Real.sqrt 3 / (2 * Real.pi)) * Q k) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_atTop.2 ⟨1, fun k hk =>
      mul_nonneg (gSeq_sub_limit k hk).1 (hQ k hk)⟩) (eventually_atTop.2 ⟨1, fun k hk => ?_⟩) hQt
    calc (gSeq k - Real.sqrt 3 / (2 * Real.pi)) * Q k ≤ (1 / (k : ℝ) ^ 3) * Q k :=
          mul_le_mul_of_nonneg_right (gSeq_sub_limit k hk).2 (hQ k hk)
      _ = Q k / (k : ℝ) ^ 3 := by ring
  have h2 := ((rat_tool hφ hP).const_mul (Real.sqrt 3 / (2 * Real.pi))).add hE
  rw [add_zero, hM] at h2
  exact h2.congr' (eventually_atTop.2 ⟨1, fun k hk => (hf k hk).symm⟩)

lemma case0 : Tendsto (fun k : ℕ => (((3 * k + 0 : ℕ) : ℝ) + 1) ^ 2 *
    (corner (3 * k + 0) - 3 * Real.sqrt 3 / (2 * Real.pi) / 3 -
      3 * Real.sqrt 3 / (2 * Real.pi) * (-5 / 9) / (((3 * k + 0 : ℕ) : ℝ) + 1))) atTop
    (𝓝 (3 * Real.sqrt 3 / (2 * Real.pi) * (-7 / 27))) := by
  refine lim_tool
    (P := fun k : ℕ => (3 * (k : ℝ) + 1) ^ 2 * (((k : ℝ) - 1 / 3) *
      (81 * (k : ℝ) / (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) - 1 - 3 * (-5 / 9) / (3 * (k : ℝ) + 1)))
    (Q := fun k : ℕ => (3 * (k : ℝ) + 1) ^ 2 * (((k : ℝ) - 1 / 3) *
      (81 * (k : ℝ) / (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))))
    (φ := fun t : ℝ => (3 + t) * (-63 + 4 * t) / (3 * (81 + 18 * t + 2 * t ^ 2)))
    (ψ := fun t : ℝ => 27 * (3 + t) ^ 2 * (3 - t) * t / (81 + 18 * t + 2 * t ^ 2))
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    (by norm_num) (by norm_num; ring) ?_ ?_ ?_ ?_
  · intro k hk
    try dsimp only
    rw [corner0, q0_eq_gSeq_mul k hk]
    push_cast
    ring
  · intro k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hD : 81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2 ≠ 0 := by positivity
    have h1 : 3 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 3 * (k : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 3 * (k : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (k : ℝ) + 1 ≠ 0 := by positivity
    try dsimp only
    rw [eq_div_iff (by positivity)]
    field_simp
    ring
  · intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by positivity))
  · intro k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hD : 81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2 ≠ 0 := by positivity
    have h1 : 3 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 3 * (k : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 3 * (k : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (k : ℝ) + 1 ≠ 0 := by positivity
    try dsimp only
    rw [eq_div_iff (by positivity)]
    field_simp
    ring

lemma case1 : Tendsto (fun k : ℕ => (((3 * k + 1 : ℕ) : ℝ) + 1) ^ 2 *
    (corner (3 * k + 1) - 3 * Real.sqrt 3 / (2 * Real.pi) / 3 -
      3 * Real.sqrt 3 / (2 * Real.pi) * (1 / 9) / (((3 * k + 1 : ℕ) : ℝ) + 1))) atTop
    (𝓝 (3 * Real.sqrt 3 / (2 * Real.pi) * (2 / 27))) := by
  refine lim_tool
    (P := fun k : ℕ => (3 * (k : ℝ) + 2) ^ 2 * (((k : ℝ) + 1 / 3) *
      (81 * (k : ℝ) / (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) - 1 - 3 * (1 / 9) / (3 * (k : ℝ) + 2)))
    (Q := fun k : ℕ => (3 * (k : ℝ) + 2) ^ 2 * (((k : ℝ) + 1 / 3) *
      (81 * (k : ℝ) / (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))))
    (φ := fun t : ℝ => (18 - 14 * t) * (3 + 2 * t) / (3 * (81 + 18 * t + 2 * t ^ 2)))
    (ψ := fun t : ℝ => 27 * (3 + 2 * t) ^ 2 * (3 + t) * t / (81 + 18 * t + 2 * t ^ 2))
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    (by norm_num) (by norm_num; ring) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    try dsimp only
    rw [corner1, q0_eq_gSeq_mul (k + 1) hk]
    push_cast
    ring
  · intro k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hD : 81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2 ≠ 0 := by positivity
    have h1 : 3 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 3 * (k : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 3 * (k : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (k : ℝ) + 1 ≠ 0 := by positivity
    try dsimp only
    rw [eq_div_iff (by positivity)]
    field_simp
    ring
  · intro k hk
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by positivity))
  · intro k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hD : 81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2 ≠ 0 := by positivity
    have h1 : 3 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 3 * (k : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 3 * (k : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (k : ℝ) + 1 ≠ 0 := by positivity
    try dsimp only
    rw [eq_div_iff (by positivity)]
    field_simp
    ring

lemma case2 : Tendsto (fun k : ℕ => (((3 * k + 2 : ℕ) : ℝ) + 1) ^ 2 *
    (corner (3 * k + 2) - 3 * Real.sqrt 3 / (2 * Real.pi) / 3 -
      3 * Real.sqrt 3 / (2 * Real.pi) * (-2 / 9) / (((3 * k + 2 : ℕ) : ℝ) + 1))) atTop
    (𝓝 (3 * Real.sqrt 3 / (2 * Real.pi) * (2 / 27))) := by
  refine lim_tool
    (P := fun k : ℕ => (3 * (k : ℝ) + 3) ^ 2 *
      ((3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) / (9 * ((k : ℝ) + 1)) *
      (81 * (k : ℝ) / (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) - 1 - 3 * (-2 / 9) / (3 * (k : ℝ) + 3)))
    (Q := fun k : ℕ => (3 * (k : ℝ) + 3) ^ 2 *
      ((3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) / (9 * ((k : ℝ) + 1)) *
      (81 * (k : ℝ) / (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))))
    (φ := fun t : ℝ => (18 - 14 * t) * (1 + t) / (81 + 18 * t + 2 * t ^ 2))
    (ψ := fun t : ℝ => 81 * (1 + t) * (3 + t) * (3 + 2 * t) * t / (81 + 18 * t + 2 * t ^ 2))
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    (by norm_num) (by norm_num; ring) ?_ ?_ ?_ ?_
  · intro k hk
    try dsimp only
    rw [corner2, q0_eq_gSeq_mul k hk]
    push_cast
    ring
  · intro k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hD : 81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2 ≠ 0 := by positivity
    have h1 : 3 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 3 * (k : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 3 * (k : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (k : ℝ) + 1 ≠ 0 := by positivity
    try dsimp only
    rw [eq_div_iff (by positivity)]
    field_simp
    ring
  · intro k hk
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by positivity))
  · intro k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hD : 81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2 ≠ 0 := by positivity
    have h1 : 3 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 3 * (k : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 3 * (k : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (k : ℝ) + 1 ≠ 0 := by positivity
    try dsimp only
    rw [eq_div_iff (by positivity)]
    field_simp
    ring

end W4B

theorem OMA.solution : OMA.R_arxiv_2610_17046_R1.H2 := by
  unfold OMA.R_arxiv_2610_17046_R1.H2
  intro K mass r hr
  interval_cases r
  · exact W4B.case0
  · exact W4B.case1
  · exact W4B.case2
