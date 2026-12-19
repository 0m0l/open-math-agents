import OMAStatements.S_mo_12785
import Mathlib
-- Credit: @pankajarm

namespace X222w3A
open OMA.S_mo_12785

theorem part1a (G : Type) [Group G] (n : ℕ) :
    Nonempty (Quotient (diagConjSetoid G n) ≃ Quotient (freeRepConjSetoid G n)) := by
  refine ⟨Quotient.congr FreeGroup.lift ?_⟩
  intro x y
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, fun w => ?_⟩
    have : (MulAut.conj u).toMonoidHom.comp (FreeGroup.lift x) = FreeGroup.lift y := by
      apply FreeGroup.ext_hom
      intro i
      simp [hu i]
    have h2 := congrArg (fun φ => φ w) this
    simpa using h2
  · rintro ⟨u, hu⟩
    refine ⟨u, fun i => ?_⟩
    have := hu (FreeGroup.of i)
    simpa using this

theorem ofFn_snoc_prod {G : Type} [Group G] {n : ℕ} (g : Fin n → G) (x : G) :
    (List.ofFn (Fin.snoc g x : Fin (n+1) → G)).prod = (List.ofFn g).prod * x := by
  rw [List.ofFn_succ']
  simp

theorem conj_prod {G : Type} [Group G] {n : ℕ} (g : Fin n → G) (u : G) :
    (List.ofFn (fun i => u * g i * u⁻¹)).prod = u * (List.ofFn g).prod * u⁻¹ := by
  have := map_list_prod (MulAut.conj u) (List.ofFn g)
  simp only [List.map_ofFn] at this
  simpa [Function.comp_def] using this.symm

def prodOneEquiv (G : Type) [Group G] (n : ℕ) :
    (Fin n → G) ≃ {g : Fin (n + 1) → G // (List.ofFn g).prod = 1} where
  toFun g := ⟨Fin.snoc g (List.ofFn g).prod⁻¹, by rw [ofFn_snoc_prod]; simp⟩
  invFun h := Fin.init h.1
  left_inv g := by simp
  right_inv h := by
    obtain ⟨h, hh⟩ := h
    apply Subtype.ext
    simp only
    rw [List.ofFn_succ'] at hh
    simp only [List.concat_eq_append, List.prod_append, List.prod_singleton] at hh
    have : h (Fin.last n) = (List.ofFn (Fin.init h)).prod⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]
      exact (by simpa [Fin.init] using (show _ = _ from by
        have := hh; simpa [mul_eq_one_iff_eq_inv] using this) : _) ▸ (by group)
    rw [← this]
    exact Fin.snoc_init_self h

theorem part1b (G : Type) [Group G] (n : ℕ) :
    Nonempty (Quotient (diagConjSetoid G n) ≃ Quotient (prodOneConjSetoid G n)) := by
  refine ⟨Quotient.congr (prodOneEquiv G n) ?_⟩
  intro x y
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [prodOneEquiv, Equiv.coe_fn_mk, Fin.snoc_last]
      have : (List.ofFn y) = List.ofFn (fun i => u * x i * u⁻¹) := by
        congr 1; funext i; exact (hu i).symm
      rw [this, conj_prod]; group
    · simp [prodOneEquiv, hu j]
  · rintro ⟨u, hu⟩
    refine ⟨u, fun i => ?_⟩
    have := hu i.castSucc
    simpa [prodOneEquiv] using this

end X222w3A

open Quaternion OMA.S_mo_12785
namespace X222w3B

def mkQ (a b c d : ℝ) : ℍ[ℝ] := ⟨a, b, c, d⟩
@[simp] theorem mkQ_re (a b c d : ℝ) : (mkQ a b c d).re = a := rfl
@[simp] theorem mkQ_imI (a b c d : ℝ) : (mkQ a b c d).imI = b := rfl
@[simp] theorem mkQ_imJ (a b c d : ℝ) : (mkQ a b c d).imJ = c := rfl
@[simp] theorem mkQ_imK (a b c d : ℝ) : (mkQ a b c d).imK = d := rfl
theorem eta (q : ℍ[ℝ]) : q = mkQ q.re q.imI q.imJ q.imK := rfl

theorem inv_eq_star' {u : ℍ[ℝ]} (hu : normSq u = 1) : u⁻¹ = star u := by
  apply inv_eq_of_mul_eq_one_right
  rw [self_mul_star, hu]; rfl

theorem normSq_eq (q : ℍ[ℝ]) : normSq q = q.re^2 + q.imI^2 + q.imJ^2 + q.imK^2 := by
  rw [Quaternion.normSq_def']

theorem re_conj {u : ℍ[ℝ]} (hu : normSq u = 1) (q : ℍ[ℝ]) : (u * q * u⁻¹).re = q.re := by
  rw [inv_eq_star' hu]
  rw [normSq_eq] at hu
  simp
  linear_combination q.re * hu

theorem normSq_conj {u : ℍ[ℝ]} (hu : normSq u = 1) (q : ℍ[ℝ]) : normSq (u * q * u⁻¹) = normSq q := by
  simp [map_mul, map_inv₀, hu]

theorem normalize {u : ℍ[ℝ]} (hu : u ≠ 0) : ∃ u' : ℍ[ℝ], normSq u' = 1 ∧
    ∀ x y : ℍ[ℝ], u * x = y * u → u' * x * u'⁻¹ = y := by
  have hpos : 0 < normSq u := by
    rcases (normSq_nonneg (a := u)).lt_or_eq with h | h
    · exact h
    · exact absurd (normSq_eq_zero.mp h.symm) hu
  set r : ℝ := (Real.sqrt (normSq u))⁻¹ with hr
  have hr0 : r ≠ 0 := by rw [hr]; exact inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨(r : ℍ[ℝ]) * u, ?_, ?_⟩
  · rw [map_mul, normSq_coe, hr, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · intro x y hxy
    have hr0' : (r : ℍ[ℝ]) ≠ 0 := fun h => hr0 (by simpa using congrArg (fun q : ℍ[ℝ] => q.re) h)
    have hne : (r : ℍ[ℝ]) * u ≠ 0 := mul_ne_zero hr0' hu
    have : (r : ℍ[ℝ]) * u * x = y * ((r : ℍ[ℝ]) * u) := by
      rw [mul_assoc, hxy, ← mul_assoc, ← mul_assoc, coe_commutes]
    rw [this, mul_assoc, mul_inv_cancel₀ hne, mul_one]

theorem intertwine' (c x1 y1 z1 x2 y2 z2 : ℝ)
    (hn : x1^2 + y1^2 + z1^2 = x2^2 + y2^2 + z2^2) :
    ∃ u : ℍ[ℝ], u ≠ 0 ∧ u * mkQ c x1 y1 z1 = mkQ c x2 y2 z2 * u := by
  by_cases h0 : mkQ (x1^2 + y1^2 + z1^2 + x1*x2 + y1*y2 + z1*z2) (y1*z2 - y2*z1) (x2*z1 - x1*z2)
      (x1*y2 - x2*y1) = 0
  · have hre0 := congrArg (fun q : ℍ[ℝ] => q.re) h0
    simp only [mkQ_re] at hre0
    rw [show (0:ℍ[ℝ]).re = 0 from rfl] at hre0
    have hsum : (x1+x2)^2 + (y1+y2)^2 + (z1+z2)^2 = 0 := by linear_combination 2 * hre0 - hn
    have ex : x2 = -x1 := by nlinarith [sq_nonneg (x1+x2), sq_nonneg (y1+y2), sq_nonneg (z1+z2)]
    have ey : y2 = -y1 := by nlinarith [sq_nonneg (x1+x2), sq_nonneg (y1+y2), sq_nonneg (z1+z2)]
    have ez : z2 = -z1 := by nlinarith [sq_nonneg (x1+x2), sq_nonneg (y1+y2), sq_nonneg (z1+z2)]
    subst ex ey ez
    by_cases hxy : x1 = 0 ∧ y1 = 0
    · obtain ⟨rfl, rfl⟩ := hxy
      refine ⟨mkQ 0 1 0 0, ?_, ?_⟩
      · intro h; have := congrArg (fun q : ℍ[ℝ] => q.imI) h; simp at this
      · ext <;> simp
    · refine ⟨mkQ 0 y1 (-x1) 0, ?_, ?_⟩
      · intro h
        apply hxy
        have h1 := congrArg (fun q : ℍ[ℝ] => q.imI) h
        have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
        simp at h1 h2
        exact ⟨h2, h1⟩
      · ext <;> simp <;> ring
  · refine ⟨_, h0, ?_⟩
    ext <;> simp
    · ring
    · linear_combination x1 * hn
    · linear_combination y1 * hn
    · linear_combination z1 * hn

theorem conj_iff (q1 q2 : ℍ[ℝ]) (h1 : normSq q1 = 1) (h2 : normSq q2 = 1) :
    (∃ u : ℍ[ℝ], normSq u = 1 ∧ u * q1 * u⁻¹ = q2) ↔ q1.re = q2.re := by
  constructor
  · rintro ⟨u, hu, rfl⟩; exact (re_conj hu q1).symm
  · intro hre
    rw [normSq_eq] at h1 h2
    obtain ⟨u, hu0, hu⟩ := intertwine' q1.re q1.imI q1.imJ q1.imK q2.imI q2.imJ q2.imK
      (by rw [hre] at h1; linarith)
    obtain ⟨u', hu', hh⟩ := normalize hu0
    refine ⟨u', hu', hh _ _ ?_⟩
    rw [eta q1, eta q2, ← hre]; exact hu


theorem core_PQ (a0 b0 n t v1 v2 v3 w1 w2 w3 W1 W2 W3 P1 P2 P3 Q1 Q2 Q3 : ℝ)
    (hn : n ≠ 0) (hn' : n = v1^2 + v2^2 + v3^2)
    (hw1 : n * w1 = P1 + t * v1) (hw2 : n * w2 = P2 + t * v2) (hw3 : n * w3 = P3 + t * v3)
    (hW1 : n * W1 = Q1 + t * v1) (hW2 : n * W2 = Q2 + t * v2) (hW3 : n * W3 = Q3 + t * v3)
    (hP : P1 * v1 + P2 * v2 + P3 * v3 = 0) (hQ : Q1 * v1 + Q2 * v2 + Q3 * v3 = 0)
    (hPQ : P1^2 + P2^2 + P3^2 = Q1^2 + Q2^2 + Q3^2) :
    ∃ u : ℍ[ℝ], u ≠ 0 ∧ u * mkQ a0 v1 v2 v3 = mkQ a0 v1 v2 v3 * u ∧
      u * mkQ b0 w1 w2 w3 = mkQ b0 W1 W2 W3 * u := by
  by_cases h0 : mkQ (P1^2 + P1*Q1 + P2^2 + P2*Q2 + P3^2 + P3*Q3) (P2*Q3 - P3*Q2)
      (-P1*Q3 + P3*Q1) (P1*Q2 - P2*Q1) = 0
  · have hre0 := congrArg (fun q : ℍ[ℝ] => q.re) h0
    simp only [mkQ_re] at hre0
    rw [show (0:ℍ[ℝ]).re = 0 from rfl] at hre0
    have hsum : (P1+Q1)^2 + (P2+Q2)^2 + (P3+Q3)^2 = 0 := by linear_combination 2 * hre0 - hPQ
    have e1 : Q1 = -P1 := by nlinarith [sq_nonneg (P1+Q1), sq_nonneg (P2+Q2), sq_nonneg (P3+Q3)]
    have e2 : Q2 = -P2 := by nlinarith [sq_nonneg (P1+Q1), sq_nonneg (P2+Q2), sq_nonneg (P3+Q3)]
    have e3 : Q3 = -P3 := by nlinarith [sq_nonneg (P1+Q1), sq_nonneg (P2+Q2), sq_nonneg (P3+Q3)]
    subst e1 e2 e3
    refine ⟨mkQ 0 v1 v2 v3, ?_, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun q : ℍ[ℝ] => q.imI) h
      have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
      have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) h
      simp only [mkQ_imI, mkQ_imJ, mkQ_imK] at h1 h2 h3
      rw [show (0:ℍ[ℝ]).imI = 0 from rfl] at h1
      rw [show (0:ℍ[ℝ]).imJ = 0 from rfl] at h2
      rw [show (0:ℍ[ℝ]).imK = 0 from rfl] at h3
      apply hn; rw [hn', h1, h2, h3]; ring
    · ext <;> simp <;> ring
    · ext <;> simp <;> apply mul_left_cancel₀ hn
      · linear_combination (-v1) * hw1 + (-v2) * hw2 + (-v3) * hw3 + v1 * hW1 + v2 * hW2 + v3 * hW3 + (-2) * hP
      · linear_combination (-v3) * hw2 + v2 * hw3 + (-v3) * hW2 + v2 * hW3
      · linear_combination v3 * hw1 + (-v1) * hw3 + v3 * hW1 + (-v1) * hW3
      · linear_combination (-v2) * hw1 + v1 * hw2 + (-v2) * hW1 + v1 * hW2
  · refine ⟨_, h0, ?_, ?_⟩
    · ext <;> simp
      · ring
      · linear_combination (2*Q1) * hP + (-2*P1) * hQ
      · linear_combination (2*Q2) * hP + (-2*P2) * hQ
      · linear_combination (2*Q3) * hP + (-2*P3) * hQ
    · ext <;> simp <;> apply mul_left_cancel₀ hn
      · linear_combination (-P2*Q3 + P3*Q2) * hw1 + (P1*Q3 - P3*Q1) * hw2 + (-P1*Q2 + P2*Q1) * hw3
          + (P2*Q3 - P3*Q2) * hW1 + (-P1*Q3 + P3*Q1) * hW2 + (P1*Q2 - P2*Q1) * hW3
      · linear_combination (P1^2 + P1*Q1 + P2^2 + P2*Q2 + P3^2 + P3*Q3) * hw1 + (-P1*Q2 + P2*Q1) * hw2
          + (-P1*Q3 + P3*Q1) * hw3 + (-P1^2 - P1*Q1 - P2^2 - P2*Q2 - P3^2 - P3*Q3) * hW1
          + (-P1*Q2 + P2*Q1) * hW2 + (-P1*Q3 + P3*Q1) * hW3 + (2*Q1*t) * hP + (-2*P1*t) * hQ + P1 * hPQ
      · linear_combination (P1*Q2 - P2*Q1) * hw1 + (P1^2 + P1*Q1 + P2^2 + P2*Q2 + P3^2 + P3*Q3) * hw2
          + (-P2*Q3 + P3*Q2) * hw3 + (P1*Q2 - P2*Q1) * hW1
          + (-P1^2 - P1*Q1 - P2^2 - P2*Q2 - P3^2 - P3*Q3) * hW2 + (-P2*Q3 + P3*Q2) * hW3
          + (2*Q2*t) * hP + (-2*P2*t) * hQ + P2 * hPQ
      · linear_combination (P1*Q3 - P3*Q1) * hw1 + (P2*Q3 - P3*Q2) * hw2
          + (P1^2 + P1*Q1 + P2^2 + P2*Q2 + P3^2 + P3*Q3) * hw3 + (P1*Q3 - P3*Q1) * hW1
          + (P2*Q3 - P3*Q2) * hW2 + (-P1^2 - P1*Q1 - P2^2 - P2*Q2 - P3^2 - P3*Q3) * hW3
          + (2*Q3*t) * hP + (-2*P3*t) * hQ + P3 * hPQ

theorem core_vw (a0 b0 v1 v2 v3 w1 w2 w3 W1 W2 W3 : ℝ)
    (hw : w1^2 + w2^2 + w3^2 = W1^2 + W2^2 + W3^2)
    (ht : v1 * w1 + v2 * w2 + v3 * w3 = v1 * W1 + v2 * W2 + v3 * W3) :
    ∃ u : ℍ[ℝ], u ≠ 0 ∧ u * mkQ a0 v1 v2 v3 = mkQ a0 v1 v2 v3 * u ∧
      u * mkQ b0 w1 w2 w3 = mkQ b0 W1 W2 W3 * u := by
  by_cases hv : v1 = 0 ∧ v2 = 0 ∧ v3 = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hv
    obtain ⟨u, hu0, hu⟩ := intertwine' b0 w1 w2 w3 W1 W2 W3 hw
    refine ⟨u, hu0, ?_, hu⟩
    ext <;> simp <;> ring
  · have hn : v1^2 + v2^2 + v3^2 ≠ 0 := by
      intro h; apply hv
      refine ⟨by nlinarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3],
        by nlinarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3],
        by nlinarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3]⟩
    set n := v1^2 + v2^2 + v3^2 with hn'
    set t := v1 * w1 + v2 * w2 + v3 * w3 with ht'
    exact core_PQ a0 b0 n t v1 v2 v3 w1 w2 w3 W1 W2 W3 (n*w1 - t*v1) (n*w2 - t*v2) (n*w3 - t*v3)
      (n*W1 - t*v1) (n*W2 - t*v2) (n*W3 - t*v3) hn hn' (by ring) (by ring) (by ring)
      (by ring) (by ring) (by ring) (by rw [hn', ht']; ring) (by rw [hn', ht]; ring)
      (by rw [hn', ht']; linear_combination (v1^2+v2^2+v3^2)^2 * hw
            - 2 * (v1^2+v2^2+v3^2) * (v1 * w1 + v2 * w2 + v3 * w3) * ht)


theorem re_bounds {q : ℍ[ℝ]} (h : normSq q = 1) : -1 ≤ q.re ∧ q.re ≤ 1 := by
  rw [normSq_eq] at h
  constructor <;> nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK, sq_nonneg (q.re + 1),
    sq_nonneg (q.re - 1)]

theorem mul_eq_star {q1 q2 q3 : ℍ[ℝ]} (h3 : normSq q3 = 1) (h : q1 * q2 * q3 = 1) :
    q1 * q2 = star q3 := by
  have hs : q3 * star q3 = 1 := by rw [self_mul_star, h3]; rfl
  calc q1 * q2 = q1 * q2 * (q3 * star q3) := by rw [hs, mul_one]
    _ = star q3 := by rw [← mul_assoc, h, one_mul]

theorem re_mul_eq {q1 q2 q3 : ℍ[ℝ]} (h3 : normSq q3 = 1) (h : q1 * q2 * q3 = 1) :
    (q1 * q2).re = q3.re := by
  rw [mul_eq_star h3 h]; simp

theorem conj_mul_conj {u : ℍ[ℝ]} (hu : u ≠ 0) (a b : ℍ[ℝ]) :
    (u * a * u⁻¹) * (u * b * u⁻¹) = u * (a * b) * u⁻¹ := by
  simp only [mul_assoc, inv_mul_cancel_left₀ hu]

theorem conj_comp (a b q : ℍ[ℝ]) : (a * b) * q * (a * b)⁻¹ = a * (b * q * b⁻¹) * a⁻¹ := by
  rw [mul_inv_rev]; simp only [mul_assoc]

theorem ne_zero_of_normSq {u : ℍ[ℝ]} (hu : normSq u = 1) : u ≠ 0 := by
  intro h; rw [h, map_zero] at hu; exact zero_ne_one hu

theorem rigid (q1 q2 q3 q1' q2' q3' : ℍ[ℝ]) (n1 : normSq q1 = 1) (n2 : normSq q2 = 1)
    (n3 : normSq q3 = 1) (n1' : normSq q1' = 1) (n2' : normSq q2' = 1) (n3' : normSq q3' = 1)
    (h : q1 * q2 * q3 = 1) (h' : q1' * q2' * q3' = 1)
    (r1 : q1.re = q1'.re) (r2 : q2.re = q2'.re) (r3 : q3.re = q3'.re) :
    ∃ u : ℍ[ℝ], normSq u = 1 ∧ u * q1 * u⁻¹ = q1' ∧ u * q2 * u⁻¹ = q2' ∧ u * q3 * u⁻¹ = q3' := by
  obtain ⟨u1, hu1, e1⟩ := (conj_iff q1 q1' n1 n1').mpr r1
  have hu10 := ne_zero_of_normSq hu1
  set s2 := u1 * q2 * u1⁻¹ with hs2
  have ns2 : normSq s2 = 1 := by rw [hs2, normSq_conj hu1, n2]
  have rs2 : s2.re = q2'.re := by rw [hs2, re_conj hu1, r2]
  have hprod : (q1' * s2).re = (q1' * q2').re := by
    rw [re_mul_eq n3' h', ← r3, ← re_mul_eq n3 h, ← e1, hs2, conj_mul_conj hu10, re_conj hu1]
  have hw : s2.imI^2 + s2.imJ^2 + s2.imK^2 = q2'.imI^2 + q2'.imJ^2 + q2'.imK^2 := by
    rw [normSq_eq] at ns2 n2'; rw [rs2] at ns2; linarith
  have ht : q1'.imI * s2.imI + q1'.imJ * s2.imJ + q1'.imK * s2.imK =
      q1'.imI * q2'.imI + q1'.imJ * q2'.imJ + q1'.imK * q2'.imK := by
    simp at hprod
    linear_combination -hprod + q1'.re * rs2
  obtain ⟨u, hu0, ha, hb⟩ := core_vw q1'.re q2'.re q1'.imI q1'.imJ q1'.imK s2.imI s2.imJ s2.imK
    q2'.imI q2'.imJ q2'.imK hw ht
  obtain ⟨u2, hu2, hh⟩ := normalize hu0
  have hu20 := ne_zero_of_normSq hu2
  have c1 : u2 * q1' * u2⁻¹ = q1' := hh _ _ (by rw [eta q1']; exact ha)
  have c2 : u2 * s2 * u2⁻¹ = q2' := hh _ _ (by rw [eta s2, eta q2', rs2]; exact hb)
  have hU : normSq (u2 * u1) = 1 := by rw [map_mul, hu1, hu2, one_mul]
  have hU0 := ne_zero_of_normSq hU
  have f1 : u2 * u1 * q1 * (u2 * u1)⁻¹ = q1' := by rw [conj_comp, e1, c1]
  have f2 : u2 * u1 * q2 * (u2 * u1)⁻¹ = q2' := by rw [conj_comp, ← hs2, c2]
  refine ⟨u2 * u1, hU, f1, f2, ?_⟩
  have hq12 : q1' * q2' ≠ 0 := by
    intro h0; have := congrArg (fun x => x * q3') h0; simp only [h', zero_mul] at this
    exact one_ne_zero this
  apply mul_left_cancel₀ hq12
  rw [h', ← f1, ← f2, conj_mul_conj hU0, conj_mul_conj hU0, h, mul_one, mul_inv_cancel₀ hU0]

theorem lagrange (a b c d e f : ℝ) : (a*d + b*e + c*f)^2 + (b*f - c*e)^2 + (c*d - a*f)^2 + (a*e - b*d)^2
    = (a^2+b^2+c^2) * (d^2+e^2+f^2) := by ring

theorem triple_iff (c₁ c₂ c₃ : ℝ) :
    (∃ q₁ q₂ q₃ : Quaternion ℝ,
          q₁.normSq = 1 ∧ q₂.normSq = 1 ∧ q₃.normSq = 1 ∧
          q₁ * q₂ * q₃ = 1 ∧ q₁.re = c₁ ∧ q₂.re = c₂ ∧ q₃.re = c₃) ↔
        (c₁, c₂, c₃) ∈ su2TriplePolytope := by
  constructor
  · rintro ⟨q1, q2, q3, n1, n2, n3, h, rfl, rfl, rfl⟩
    obtain ⟨a1, b1⟩ := re_bounds n1
    obtain ⟨a2, b2⟩ := re_bounds n2
    obtain ⟨a3, b3⟩ := re_bounds n3
    refine ⟨a1, b1, a2, b2, a3, b3, ?_⟩
    simp only
    rw [← re_mul_eq n3 h]
    have hl := lagrange q1.imI q1.imJ q1.imK q2.imI q2.imJ q2.imK
    rw [normSq_eq] at n1 n2
    simp
    nlinarith [sq_nonneg (q1.imJ*q2.imK - q1.imK*q2.imJ), sq_nonneg (q1.imK*q2.imI - q1.imI*q2.imK),
      sq_nonneg (q1.imI*q2.imJ - q1.imJ*q2.imI)]
  · rintro ⟨a1, b1, a2, b2, a3, b3, hp⟩
    simp only at a1 b1 a2 b2 a3 b3 hp
    set d := c₁ * c₂ - c₃ with hd
    have hdd : d^2 ≤ (1 - c₁^2) * (1 - c₂^2) := by rw [hd]; nlinarith
    have h1 : 0 ≤ 1 - c₁^2 := by nlinarith
    have h2 : 0 ≤ 1 - c₂^2 := by nlinarith
    set s1 := Real.sqrt (1 - c₁^2) with hs1
    have hs1sq : s1^2 = 1 - c₁^2 := Real.sq_sqrt h1
    set a := d / s1 with ha
    have hsa : s1 * a = d := by
      by_cases hz : s1 = 0
      · have : 1 - c₁^2 = 0 := by rw [← hs1sq, hz]; ring
        rw [this, zero_mul] at hdd
        have : d = 0 := by nlinarith [sq_nonneg d]
        rw [hz, this]; ring
      · rw [ha]; field_simp
    have haa : a^2 ≤ 1 - c₂^2 := by
      by_cases hz : s1 = 0
      · rw [ha, hz, div_zero]; nlinarith
      · have hpos : 0 < s1^2 := by positivity
        have : a^2 * s1^2 = d^2 := by rw [← hsa]; ring
        rw [hs1sq] at this hpos
        nlinarith
    set b := Real.sqrt (1 - c₂^2 - a^2) with hb
    have hbsq : b^2 = 1 - c₂^2 - a^2 := Real.sq_sqrt (by linarith)
    have n1 : normSq (mkQ c₁ s1 0 0) = 1 := by rw [normSq_eq]; simp; linarith
    have n2 : normSq (mkQ c₂ a b 0) = 1 := by rw [normSq_eq]; simp; linarith
    refine ⟨mkQ c₁ s1 0 0, mkQ c₂ a b 0, star (mkQ c₁ s1 0 0 * mkQ c₂ a b 0), n1, n2, ?_, ?_,
      rfl, rfl, ?_⟩
    · rw [normSq_star, map_mul, n1, n2, one_mul]
    · rw [self_mul_star, map_mul, n1, n2, one_mul]; rfl
    · simp; linarith


theorem alcove : Nonempty (Quotient unitQuatConjSetoid ≃ {c : ℝ // -1 ≤ c ∧ c ≤ 1}) := by
  let f : Quotient unitQuatConjSetoid → {c : ℝ // -1 ≤ c ∧ c ≤ 1} :=
    Quotient.lift (fun q => ⟨q.1.re, re_bounds q.2⟩) (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      apply Subtype.ext
      exact (conj_iff x y hx hy).mp hxy)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · rintro ⟨⟨x, hx⟩⟩ ⟨⟨y, hy⟩⟩ hxy
    apply Quotient.sound
    exact (conj_iff x y hx hy).mpr (congrArg Subtype.val hxy)
  · rintro ⟨c, h1, h2⟩
    have h : 0 ≤ 1 - c^2 := by nlinarith
    refine ⟨Quotient.mk _ ⟨mkQ c (Real.sqrt (1 - c^2)) 0 0, ?_⟩, rfl⟩
    rw [normSq_eq]; simp; rw [Real.sq_sqrt h]; ring

theorem re_star' (q : ℍ[ℝ]) : (star q).re = q.re := by simp

theorem pair_mem (q1 q2 : ℍ[ℝ]) (n1 : normSq q1 = 1) (n2 : normSq q2 = 1) :
    (q1.re, q2.re, (q1 * q2).re) ∈ su2TriplePolytope := by
  have n12 : normSq (q1 * q2) = 1 := by rw [map_mul, n1, n2, one_mul]
  refine (triple_iff _ _ _).mp ⟨q1, q2, star (q1 * q2), n1, n2, by rw [normSq_star, n12], ?_,
    rfl, rfl, re_star' _⟩
  rw [mul_assoc, ← mul_assoc q1 q2, self_mul_star, n12]; rfl

theorem pair_equiv : Nonempty (Quotient unitQuatPairConjSetoid ≃ su2TriplePolytope) := by
  let f : Quotient unitQuatPairConjSetoid → su2TriplePolytope :=
    Quotient.lift (fun p => ⟨(p.1.1.re, p.2.1.re, (p.1.1 * p.2.1).re), pair_mem _ _ p.1.2 p.2.2⟩) (by
      rintro ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩ ⟨u, hu, e1, e2⟩
      apply Subtype.ext
      simp only at e1 e2 ⊢
      rw [← e1, ← e2, re_conj hu, re_conj hu, conj_mul_conj (ne_zero_of_normSq hu), re_conj hu])
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · rintro ⟨⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩⟩ ⟨⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩⟩ hxy
    have hv := congrArg Subtype.val hxy
    simp only [f, Prod.mk.injEq] at hv
    obtain ⟨r1, r2, r3⟩ := hv
    apply Quotient.sound
    have nx : normSq (x1 * x2) = 1 := by rw [map_mul, hx1, hx2, one_mul]
    have ny : normSq (y1 * y2) = 1 := by rw [map_mul, hy1, hy2, one_mul]
    have px : x1 * x2 * star (x1 * x2) = 1 := by rw [self_mul_star, nx]; rfl
    have py : y1 * y2 * star (y1 * y2) = 1 := by rw [self_mul_star, ny]; rfl
    obtain ⟨u, hu, e1, e2, -⟩ := rigid x1 x2 (star (x1 * x2)) y1 y2 (star (y1 * y2)) hx1 hx2
      (by rw [normSq_star, nx]) hy1 hy2 (by rw [normSq_star, ny]) px py r1 r2 (by rw [re_star', re_star']; exact r3)
    exact ⟨u, hu, e1, e2⟩
  · rintro ⟨⟨c1, c2, c3⟩, hc⟩
    obtain ⟨q1, q2, q3, n1, n2, n3, h, e1, e2, e3⟩ := (triple_iff c1 c2 c3).mpr hc
    refine ⟨Quotient.mk _ (⟨q1, n1⟩, ⟨q2, n2⟩), ?_⟩
    apply Subtype.ext
    simp only [f, Quotient.lift_mk]
    rw [re_mul_eq n3 h, e1, e2, e3]

end X222w3B

theorem OMA.solution : type_of% @OMA.S_mo_12785.main := by
  refine ⟨fun G _ n => ⟨X222w3A.part1a G n, X222w3A.part1b G n⟩,
    ⟨X222w3B.conj_iff, X222w3B.alcove⟩, ⟨X222w3B.triple_iff, ?_, X222w3B.pair_equiv⟩⟩
  intro q1 q2 q3 q1' q2' q3' n1 n2 n3 n1' n2' n3' h h'
  constructor
  · rintro ⟨u, hu, e1, e2, e3⟩
    rw [← e1, ← e2, ← e3]
    exact ⟨(X222w3B.re_conj hu _).symm, (X222w3B.re_conj hu _).symm, (X222w3B.re_conj hu _).symm⟩
  · rintro ⟨r1, r2, r3⟩
    exact X222w3B.rigid q1 q2 q3 q1' q2' q3' n1 n2 n3 n1' n2' n3' h h' r1 r2 r3
