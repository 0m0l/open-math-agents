import OMAStatements.S_mo_280536
import Mathlib

namespace OMA.P_mo_280536

open Set Polynomial

private theorem zero_between {f : ℝ → ℝ} {u v : ℝ}
    (huv : u ≤ v) (hf : ContinuousOn f (Icc u v))
    (hs : (f u < 0 ∧ 0 < f v) ∨ (0 < f u ∧ f v < 0)) :
    ∃ z ∈ Ioo u v, f z = 0 := by
  have h : 0 ∈ f '' Icc u v := by
    rcases hs with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact intermediate_value_Icc huv hf ⟨hu.le, hv.le⟩
    · exact intermediate_value_Icc' huv hf ⟨hv.le, hu.le⟩
  obtain ⟨z, hz, hzero⟩ := h
  have hfu : f u ≠ 0 := hs.elim (fun h => h.1.ne) (fun h => h.1.ne')
  have hfv : f v ≠ 0 := hs.elim (fun h => h.2.ne') (fun h => h.2.ne)
  refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, hzero⟩
  · intro heq
    subst z
    exact hfu hzero
  · intro heq
    subst z
    exact hfv hzero

-- Interpolate alternating signs at m + 1 nodes. The factor X^(b+1) shifts
-- the support and a positive scaling enforces the coefficient budget.
theorem block (b m : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ (p : Polynomial ℝ) (η : {y : ℝ // 0 < y}),
      (∀ j ∈ p.support, b < j ∧ j ≤ b + 1 + m) ∧
      (∑ j ∈ p.support, |p.coeff j|) ≤ e ∧
      ∀ r : ℝ → ℝ, ContinuousOn r (Ioo 0 1) →
        (∀ t ∈ Ioo 0 1, |r t| ≤ (η : ℝ)) →
        (m : ℕ∞) ≤ {t ∈ Ioo (0 : ℝ) 1 | p.eval t + r t = 0}.encard := by
  classical
  let x (i : ℕ) : ℝ := (i + 1 : ℝ) / (m + 2 : ℝ)
  have hx : StrictMono x := by
    intro i j hij
    apply div_lt_div_of_pos_right _ (by positivity)
    have hcast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    linarith
  have hxmem (i : ℕ) (hi : i ≤ m) : x i ∈ Ioo 0 1 := by
    refine ⟨by dsimp [x]; positivity, ?_⟩
    have h : (i : ℝ) ≤ m := by exact_mod_cast hi
    exact (div_lt_one (by positivity)).2 (by linarith)
  let v (i : ℕ) : ℝ := if i % 2 = 0 then 1 else -1
  let s := Finset.range (m + 1)
  let q := Lagrange.interpolate s x (fun i => v i / x i ^ (b + 1))
  let P : Polynomial ℝ := X ^ (b + 1) * q
  let L : ℝ := ∑ j ∈ P.support, |P.coeff j|
  have hL : 0 ≤ L := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let δ : ℝ := e / (L + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let p := C δ * P
  have hp_mem (i : ℕ) (hi : i ≤ m) : p.eval (x i) = δ * v i := by
    have hxi : x i ≠ 0 := (hxmem i hi).1.ne'
    have hq : q.eval (x i) = v i / x i ^ (b + 1) :=
      Lagrange.eval_interpolate_at_node _ hx.injective.injOn
        (Finset.mem_range.2 (by omega))
    simp only [p, P, eval_mul, eval_C, eval_pow, eval_X, hq]
    field_simp [hxi] <;> ring
  have hsupp : p.support = P.support := by
    ext j
    simp [p, mem_support_iff, coeff_C_mul, hδ.ne']
  have hqdeg : q.natDegree ≤ m := by
    apply natDegree_le_of_degree_le
    simpa [q, s] using
      (Lagrange.degree_interpolate_le (s := s)
        (fun i => v i / x i ^ (b + 1)) hx.injective.injOn)
  have hdeg : P.natDegree ≤ b + 1 + m := by
    apply natDegree_mul_le_of_le
    · simp
    · exact hqdeg
  refine ⟨p, ⟨δ / 2, by positivity⟩, ?_, ?_, ?_⟩
  · intro j hj
    rw [hsupp, mem_support_iff] at hj
    refine ⟨?_, (le_natDegree_of_ne_zero hj).trans hdeg⟩
    by_contra! hj'
    exact hj (by simp [P, coeff_X_pow_mul', show ¬ b + 1 ≤ j by omega])
  · rw [hsupp]
    change (∑ j ∈ P.support, |(C δ * P).coeff j|) ≤ e
    simp only [coeff_C_mul, abs_mul, abs_of_pos hδ, ← Finset.mul_sum]
    change δ * L ≤ e
    have hscale : δ * (L + 1) = e :=
      div_mul_cancel₀ e (by positivity)
    calc
      δ * L ≤ δ * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = e := hscale
  · intro r hr hbound
    let f (t : ℝ) := p.eval t + r t
    have hf : ContinuousOn f (Ioo 0 1) := p.continuousOn.add hr
    have hbetween (i : Fin m) :
        ∃ z ∈ Ioo (x i) (x (i.val + 1)), f z = 0 := by
      have hi : i.val ≤ m := i.isLt.le
      have hi' : i.val + 1 ≤ m := i.isLt
      have hleft := hxmem i hi
      have hright := hxmem (i.val + 1) hi'
      have hinterval : Icc (x i) (x (i.val + 1)) ⊆ Ioo 0 1 := by
        intro z hz
        exact ⟨hleft.1.trans_le hz.1, hz.2.trans_lt hright.2⟩
      refine zero_between (hx.monotone (Nat.le_succ _)) (hf.mono hinterval) ?_
      have h1 : f (x i) = δ * v i + r (x i) := by simp [f, hp_mem _ hi]
      have h2 : f (x (i.val + 1)) = δ * v (i.val + 1) + r (x (i.val + 1)) := by
        simp [f, hp_mem _ hi']
      have hb1 : |r (x i)| ≤ δ / 2 := hbound _ hleft
      have hb2 : |r (x (i.val + 1))| ≤ δ / 2 := hbound _ hright
      rcases abs_le.mp hb1 with ⟨hl1, hu1⟩
      rcases abs_le.mp hb2 with ⟨hl2, hu2⟩
      by_cases hv : i.val % 2 = 0
      · have hv' : (i.val + 1) % 2 ≠ 0 := by omega
        simp [v, hv, hv'] at h1 h2
        right
        constructor <;> linarith
      · have hv' : (i.val + 1) % 2 = 0 := by omega
        simp [v, hv, hv'] at h1 h2
        left
        constructor <;> linarith
    choose z hz hz0 using hbetween
    have hzmono : StrictMono z := by
      intro i j hij
      have hij' : i.val + 1 ≤ j.val := hij
      exact (hz i).2.trans_le ((hx.monotone hij').trans (hz j).1.le)
    have hrange : range z ⊆ {t ∈ Ioo (0 : ℝ) 1 | p.eval t + r t = 0} := by
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨(hxmem i i.isLt.le).1.trans (hz i).1,
        (hz i).2.trans (hxmem (i.val + 1) i.isLt).2⟩, hz0 i⟩
    have hcard : (m : ℕ∞) ≤ (range z).encard := by
      simpa [ENat.card_eq_coe_fintype_card] using hzmono.injective.encard_range
    exact hcard.trans
      (encard_le_encard hrange)

theorem geometric_bound {e : ℕ → ℝ} (h : ∀ n, e (n + 1) ≤ e n / 2) (n j : ℕ) :
    e (n + j) ≤ e n * ((1 : ℝ) / 2) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    calc
      e (n + (j + 1)) ≤ e (n + j) / 2 := h (n + j)
      _ ≤ (e n * (1 / 2 : ℝ) ^ j) * (1 / 2) := by linarith

end OMA.P_mo_280536

open OMA.P_mo_280536

theorem OMA.solution : type_of% @OMA.S_mo_280536.main := by
  intro a
  classical
  let b : ℕ → ℕ := Nat.rec 0 (fun _ prev => prev + 1 + a (4 * prev))
  have hb : StrictMono b := strictMono_nat_of_lt_succ (fun n => by
    change b n < b n + 1 + a (4 * b n)
    omega)
  have hblock (n : ℕ) (e : {y : ℝ // 0 < y}) :=
    block (b n) (a (4 * b n)) e.val e.property
  choose p η hp hnorm hz using hblock
  let e : ℕ → {y : ℝ // 0 < y} := Nat.rec ⟨1, by norm_num⟩
    (fun n prev => ⟨min (prev.val / 2) ((η n prev).val / 4),
      lt_min (div_pos prev.property (by norm_num))
        (div_pos (η n prev).property (by norm_num))⟩)
  let ε (n : ℕ) : ℝ := (e n).val
  have hε (n : ℕ) : 0 < ε n := (e n).property
  have hhalf (n : ℕ) : ε (n + 1) ≤ ε n / 2 := min_le_left _ _
  have hquarter (n : ℕ) : ε (n + 1) ≤ (η n (e n)).val / 4 := min_le_right _ _
  have hs (n : ℕ) : Summable (fun j : ℕ => ε n * ((1 : ℝ) / 2) ^ j) :=
    summable_geometric_two.mul_left _
  have hsum (n : ℕ) : Summable (fun j : ℕ => ε (n + j)) :=
    Summable.of_nonneg_of_le (fun _ => (hε _).le) (geometric_bound hhalf n) (hs n)
  refine ⟨b, ε, (fun n => (η n (e n)).val), (fun n => p n (e n)), hb,
    (fun n => ⟨hε n, (η n (e n)).property⟩), (fun n => hp n (e n)),
    (fun n => hnorm n (e n)), (fun n => hz n (e n)), ?_, ?_⟩
  · simpa using hsum 0
  · intro n
    have hle := (hsum (n + 1)).tsum_le_tsum (geometric_bound hhalf (n + 1)) (hs (n + 1))
    rw [tsum_mul_left, tsum_geometric_two] at hle
    have hη := (η n (e n)).property
    have hεη := hquarter n
    linarith
