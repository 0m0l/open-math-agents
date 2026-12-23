import OMAStatements.S_arxiv_2504_04778
import Mathlib

noncomputable section

namespace XS2504

open OMA.S_arxiv_2504_04778 Function Set Filter
open scoped Topology

def w : ℂ := Complex.exp Complex.I

def R : Phase →ₗ[ℝ] Phase where
  toFun p := (w * p.1, p.2 / 2)
  map_add' p q := by ext <;> simp [mul_add, add_div]
  map_smul' c p := by ext <;> simp [Complex.real_smul] <;> ring

def H : Phase →ₗ[ℝ] Phase := (1 / 2 : ℝ) • LinearMap.id

def T (p : Phase) : Phase := if ‖p‖ < 1 / 2 then H p else R p

lemma w_pow_ne_one (k : ℕ) (hk : 0 < k) : w ^ k ≠ 1 := by
  intro h
  rw [w, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2 : (k : ℂ) = n * (2 * Real.pi) := by
    have : (k : ℂ) * Complex.I = (n * (2 * Real.pi)) * Complex.I := by rw [hn]; ring
    exact mul_right_cancel₀ Complex.I_ne_zero this
  have h3 : (k : ℝ) = n * (2 * Real.pi) := by exact_mod_cast h2
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h3; have : k = 0 := by exact_mod_cast h3
    omega
  apply irrational_pi
  refine ⟨(k : ℚ) / (2 * n), ?_⟩
  push_cast
  field_simp
  linarith

lemma norm_w : ‖w‖ = 1 := by simp [w, Complex.norm_exp]

def C : Set Phase := {p | ‖p.1‖ = 1 ∧ p.2 = 0}

lemma T_of_C {p : Phase} (hp : p ∈ C) : T p = R p := by
  have : ¬ ‖p‖ < 1 / 2 := by
    have : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    rw [hp.1] at this; linarith
  rw [T, if_neg this]

lemma R_C {p : Phase} (hp : p ∈ C) : R p ∈ C := by
  refine ⟨?_, ?_⟩
  · show ‖w * p.1‖ = 1
    rw [norm_mul, norm_w, hp.1, one_mul]
  · show p.2 / 2 = 0
    rw [hp.2]; simp

lemma iter_C (k : ℕ) {p : Phase} (hp : p ∈ C) : T^[k] p = (w ^ k * p.1, 0) ∧ T^[k] p ∈ C := by
  induction k with
  | zero => simp [hp.2.symm]; exact hp
  | succ k ih =>
    rw [iterate_succ_apply', T_of_C ih.2]
    refine ⟨?_, R_C ih.2⟩
    rw [ih.1]; ext <;> simp [R, pow_succ] ; ring

lemma dist_C {p q : Phase} (hp : p ∈ C) (hq : q ∈ C) : dist p q = ‖p.1 - q.1‖ := by
  rw [Prod.dist_eq, hp.2, hq.2, dist_self, Complex.dist_eq]
  exact max_eq_left (norm_nonneg _)

def a : Phase := (1, 0)

lemma a_C : a ∈ C := by simp [a, C]

lemma isClosed_C : IsClosed C := by
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const

lemma Omega_sub : Omega T a ⊆ C := by
  intro p hp
  rw [← isClosed_C.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, -, hk⟩ := hp ε hε 0
  exact ⟨_, (iter_C k a_C).2, by rw [dist_comm]; exact hk⟩

lemma Omega_ne : (Omega T a).Nonempty := by
  have hc : IsCompact (Metric.closedBall (0 : Phase) 1) := isCompact_closedBall _ _
  have hmem : ∀ n, T^[n] a ∈ Metric.closedBall (0 : Phase) 1 := by
    intro n
    have h := (iter_C n a_C).2
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, h.1, h.2]
    simp
  obtain ⟨p, -, φ, hφ, hlim⟩ := hc.tendsto_subseq hmem
  refine ⟨p, fun ε hε N => ?_⟩
  have := (Metric.tendsto_atTop.1 hlim) ε hε
  obtain ⟨M, hM⟩ := this
  refine ⟨φ (max M N), le_trans (le_max_right M N) (hφ.id_le _), hM _ (le_max_left _ _)⟩

lemma dist_R (p q : Phase) : dist (R p) (R q) ≤ dist p q := by
  rw [Prod.dist_eq, Prod.dist_eq]
  apply max_le_max
  · show dist (w * p.1) (w * q.1) ≤ _
    rw [Complex.dist_eq, Complex.dist_eq, ← mul_sub, norm_mul, norm_w, one_mul]
  · show dist (p.2 / 2) (q.2 / 2) ≤ _
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div]
    have := abs_nonneg (p.2 - q.2)
    norm_num

lemma image_Omega : T '' Omega T a = Omega T a := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩ ε hε N
    obtain ⟨k, hk, hd⟩ := hp ε hε N
    refine ⟨k + 1, by omega, ?_⟩
    rw [iterate_succ_apply', T_of_C (iter_C k a_C).2, T_of_C (Omega_sub hp)]
    exact lt_of_le_of_lt (dist_R _ _) hd
  · intro p hp
    have hpC := Omega_sub hp
    let p' : Phase := (Complex.exp (-Complex.I) * p.1, 0)
    have hwinv : w * Complex.exp (-Complex.I) = 1 := by
      rw [w, ← Complex.exp_add]; simp
    have hp'C : p' ∈ C := by
      refine ⟨?_, rfl⟩
      show ‖Complex.exp (-Complex.I) * p.1‖ = 1
      rw [norm_mul, hpC.1, mul_one, Complex.norm_exp]; simp
    have hTp' : T p' = p := by
      rw [T_of_C hp'C]
      ext
      · show w * (Complex.exp (-Complex.I) * p.1) = p.1
        rw [← mul_assoc, hwinv, one_mul]
      · show (0 : ℝ) / 2 = p.2
        rw [hpC.2]; simp
    refine ⟨p', fun ε hε N => ?_, hTp'⟩
    obtain ⟨k, hk, hd⟩ := hp ε hε (N + 1)
    refine ⟨k - 1, by omega, ?_⟩
    have hk' : k = (k - 1) + 1 := by omega
    rw [hk', iterate_succ_apply', T_of_C (iter_C _ a_C).2] at hd
    have hC := (iter_C (k - 1) a_C).2
    rw [dist_C hC hp'C]
    rw [dist_C (R_C hC) hpC] at hd
    have : (R (T^[k-1] a)).1 = w * (T^[k-1] a).1 := rfl
    rw [this] at hd
    have e : (T^[k-1] a).1 - p'.1 = Complex.exp (-Complex.I) * (w * (T^[k-1] a).1 - p.1) := by
      show _ = Complex.exp (-Complex.I) * (w * (T^[k-1] a).1 - p.1)
      rw [mul_sub, ← mul_assoc, mul_comm (Complex.exp _) w, hwinv, one_mul]
    rw [e, norm_mul, Complex.norm_exp]; simpa using hd

end XS2504

namespace XS2504

open OMA.S_arxiv_2504_04778 Function Set Filter
open scoped Topology

lemma not_cont : ¬ Continuous T := by
  intro hT
  have hU : IsOpen (T ⁻¹' {q : Phase | 3 / 8 < ‖q‖}) :=
    (isOpen_lt continuous_const continuous_norm).preimage hT
  let p0 : Phase := ((1 / 2 : ℝ), 0)
  have hp0 : ‖p0‖ = 1 / 2 := by simp [p0, Prod.norm_def]
  have hp0C : T p0 = R p0 := by rw [T, if_neg (by rw [hp0]; norm_num)]
  have hmem : p0 ∈ T ⁻¹' {q : Phase | 3 / 8 < ‖q‖} := by
    show 3 / 8 < ‖T p0‖
    rw [hp0C]
    simp [R, p0, Prod.norm_def, norm_mul, norm_w]
    norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p0 hmem
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  let q : Phase := (((1 - e) / 2 : ℝ), 0)
  have hq : ‖q‖ = (1 - e) / 2 := by
    show max ‖(((1 - e) / 2 : ℝ) : ℂ)‖ ‖(0:ℝ)‖ = _
    rw [Complex.norm_real, norm_zero, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact max_eq_left (by linarith)
  have hqb : q ∈ Metric.ball p0 ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    show max (dist (((1 - e) / 2 : ℝ) : ℂ) (((1 / 2) : ℝ) : ℂ)) (dist (0:ℝ) 0) < ε
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, dist_self,
      show (1 - e) / 2 - 1 / 2 = -(e / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    rw [max_eq_left (by linarith)]
    linarith
  have h := hball hqb
  have : ¬ (3 / 8 < ‖T q‖) := by
    rw [T, if_pos (by rw [hq]; linarith)]
    simp only [H, LinearMap.smul_apply, LinearMap.id_apply, norm_smul, hq]
    norm_num
    nlinarith
  exact this h

end XS2504

open XS2504 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04778.main := by
  refine ⟨XS2504.T, XS2504.a, ⟨⟨2, ![H, R], ?_, ?_⟩, not_cont⟩, ?_, ?_, ?_, image_Omega, ?_, ?_⟩
  · intro i p
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      simp only [H, LinearMap.smul_apply, LinearMap.id_apply]
      constructor
      · intro h
        have : (1 / 2 : ℝ) • p - p = 0 := by rw [h, sub_self]
        have h2 : (-(1 / 2 : ℝ)) • p = 0 := by
          rw [← this, sub_eq_add_neg, neg_smul]; abel_nf; module
        exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
      · rintro rfl; simp
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor
      · intro h
        have h1 : w * p.1 = p.1 := congrArg Prod.fst h
        have h2 : p.2 / 2 = p.2 := congrArg Prod.snd h
        have hw : w ≠ 1 := by simpa using w_pow_ne_one 1 one_pos
        have : p.1 = 0 := by
          have : (w - 1) * p.1 = 0 := by rw [sub_mul, h1, one_mul, sub_self]
          exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hw)
        ext
        · simpa using this
        · simp; linarith
      · rintro rfl; simp
  · intro p
    by_cases hp : ‖p‖ < 1 / 2
    · exact ⟨0, by rw [XS2504.T, if_pos hp]; rfl⟩
    · exact ⟨1, by rw [XS2504.T, if_neg hp]; rfl⟩
  · refine ⟨1 / 2, by norm_num, 1 / 2, ⟨by norm_num, by norm_num⟩, fun p hp => ?_⟩
    rw [XS2504.T, if_pos hp]; rfl
  · refine (Metric.isBounded_closedBall (x := (0 : OMA.S_arxiv_2504_04778.Phase)) (r := 1)).subset ?_
    intro p hp
    have h := Omega_sub hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, h.1, h.2]
    simp
  · intro h
    have := (Omega_sub h).1
    simp at this
  · intro hD
    obtain ⟨p, hp⟩ := Omega_ne
    have := hD hp
    have hE : {p ∈ OMA.S_arxiv_2504_04778.Omega XS2504.T XS2504.a | ∃ k > 0, (XS2504.T^[k]) p = p} = ∅ := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      intro hq k hk hkq
      have hqC := Omega_sub hq
      rw [(iter_C k hqC).1] at hkq
      have h1 : w ^ k * q.1 = q.1 := congrArg Prod.fst hkq
      have hq0 : q.1 ≠ 0 := by intro h0; have := hqC.1; rw [h0] at this; simp at this
      have : (w ^ k - 1) * q.1 = 0 := by rw [sub_mul, h1, one_mul, sub_self]
      exact w_pow_ne_one k hk (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hq0))
    rw [hE, closure_empty] at this
    exact this
  · rintro ⟨δ, hδ, hS⟩
    obtain ⟨p, hp⟩ := Omega_ne
    obtain ⟨q, hq, hd, k, hk⟩ := hS p hp δ hδ
    have hpC := Omega_sub hp
    have hqC := Omega_sub hq
    rw [dist_C (iter_C k hqC).2 (iter_C k hpC).2, (iter_C k hqC).1, (iter_C k hpC).1] at hk
    rw [dist_C hqC hpC] at hd
    simp only at hk
    rw [← mul_sub, norm_mul, norm_pow, norm_w, one_pow, one_mul] at hk
    linarith
