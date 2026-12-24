import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-
Real Bott generation of the real bundles on S^(2N), 4 | N: reduction to real Bott periodicity for the
invertible matrix functions on S^7 (base) and to one eightfold period (step).

1. A bundle on S^d, d = 2N, is trivial on each half sphere (homotopy invariance over the ball). The two
   frames differ on S^(d-1) by an invertible matrix function w.
2. H1 and H2 give by induction an extension of w + c + 1 to the ball for an orthogonal Clifford map c.
3. The positive eigenbundle of the Clifford map (a0, c, c^T, -a0) has explicit frames on the half spheres
   with the transition function c. So the sum of the bundles has a global frame.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1

open scoped BigOperators ContinuousMap
open Matrix

section
/-- Real Bott periodicity on S^7: an invertible real matrix function on S^7 extends to the ball after a
direct sum with an orthogonal Clifford map and an identity block. -/
def H1 : Prop :=
  let S := {a : Fin 8 → ℝ // dotProduct a a = 1}
  let B := {x : Fin 8 → ℝ // dotProduct x x ≤ 1}
  ∀ (n : ℕ) (w : C(S, Matrix (Fin n) (Fin n) ℝ)), (∀ a, IsUnit (w a).det) →
    ∃ (m t : ℕ) (c : (Fin 8 → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ)
      (W : C(B, Matrix (Fin n ⊕ (Fin m ⊕ Fin t)) (Fin n ⊕ (Fin m ⊕ Fin t)) ℝ)),
      (∀ a, c a * (c a)ᵀ = (dotProduct a a) • 1 ∧ (c a)ᵀ * c a = (dotProduct a a) • 1) ∧
      (∀ x, IsUnit (W x).det) ∧
      ∀ (a : S) (x : B), x.val = a.val → W x = fromBlocks (w a) 0 0 (fromBlocks (c a.val) 0 0 1)

/-- Eightfold real Bott periodicity, 8 | d: if orthogonal Clifford maps generate the stable classes of
invertible real matrix functions on S^(d-1), then they generate the classes on S^(d+7). -/
def H2 : Prop :=
  ∀ d : ℕ, 8 ≤ d → 8 ∣ d →
    let G : ℕ → Prop := fun e =>
      ∀ (n : ℕ) (w : C({a : Fin e → ℝ // dotProduct a a = 1}, Matrix (Fin n) (Fin n) ℝ)),
        (∀ a, IsUnit (w a).det) →
        ∃ (m t : ℕ) (c : (Fin e → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ)
          (W : C({x : Fin e → ℝ // dotProduct x x ≤ 1},
            Matrix (Fin n ⊕ (Fin m ⊕ Fin t)) (Fin n ⊕ (Fin m ⊕ Fin t)) ℝ)),
          (∀ a, c a * (c a)ᵀ = (dotProduct a a) • 1 ∧ (c a)ᵀ * c a = (dotProduct a a) • 1) ∧
          (∀ x, IsUnit (W x).det) ∧
          ∀ (a : {a : Fin e → ℝ // dotProduct a a = 1}) (x : {x : Fin e → ℝ // dotProduct x x ≤ 1}),
            x.val = a.val → W x = fromBlocks (w a) 0 0 (fromBlocks (c a.val) 0 0 1)
    G d → G (d + 8)

lemma bo_all (h1 : H1) (h2 : H2) (k : ℕ) :
      ∀ (n : ℕ) (w : C({a : Fin (8 * k + 8) → ℝ // dotProduct a a = 1}, Matrix (Fin n) (Fin n) ℝ)),
        (∀ a, IsUnit (w a).det) →
        ∃ (m t : ℕ) (c : (Fin (8 * k + 8) → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ)
          (W : C({x : Fin (8 * k + 8) → ℝ // dotProduct x x ≤ 1},
            Matrix (Fin n ⊕ (Fin m ⊕ Fin t)) (Fin n ⊕ (Fin m ⊕ Fin t)) ℝ)),
          (∀ a, c a * (c a)ᵀ = (dotProduct a a) • 1 ∧ (c a)ᵀ * c a = (dotProduct a a) • 1) ∧
          (∀ x, IsUnit (W x).det) ∧
          ∀ (a : {a : Fin (8 * k + 8) → ℝ // dotProduct a a = 1})
            (x : {x : Fin (8 * k + 8) → ℝ // dotProduct x x ≤ 1}),
            x.val = a.val → W x = fromBlocks (w a) 0 0 (fromBlocks (c a.val) 0 0 1) := by
  induction k with
  | zero => exact h1
  | succ k ih => exact h2 (8 * k + 8) (by omega) (by omega) ih
end

section
lemma inv_cont {X κ : Type} [TopologicalSpace X] [Fintype κ] [DecidableEq κ]
    (A : X → Matrix κ κ ℝ) (hA : Continuous A) (h : ∀ x, IsUnit (A x).det) :
    ∃ B : X → Matrix κ κ ℝ, Continuous B ∧ (∀ x, A x * B x = 1) ∧ ∀ x, B x * A x = 1 := by
  refine ⟨fun x => ((A x).det)⁻¹ • (A x).adjugate, ?_, fun x => ?_, fun x => ?_⟩
  · exact (hA.matrix_det.inv₀ fun x => (h x).ne_zero).smul hA.matrix_adjugate
  · beta_reduce
    rw [Matrix.mul_smul, mul_adjugate, smul_smul, inv_mul_cancel₀ (h x).ne_zero, one_smul]
  · beta_reduce
    rw [Matrix.smul_mul, adjugate_mul, smul_smul, inv_mul_cancel₀ (h x).ne_zero, one_smul]

/-- Homotopy invariance for families of idempotents over a compact space. -/
lemma transport {X κ : Type} [PseudoMetricSpace X] [CompactSpace X] [Fintype κ] [DecidableEq κ]
    (e : X → ℝ → Matrix κ κ ℝ) (hc : Continuous fun p : X × ℝ => e p.1 p.2)
    (hi : ∀ x s, e x s * e x s = e x s) :
    ∃ g h : X → Matrix κ κ ℝ, Continuous g ∧ Continuous h ∧ (∀ x, g x * h x = 1) ∧
      (∀ x, h x * g x = 1) ∧ ∀ x, g x * e x 0 = e x 1 * g x := by
  let z : X → ℝ → ℝ → Matrix κ κ ℝ := fun x s t => e x t * e x s + (1 - e x t) * (1 - e x s)
  have hz : Continuous fun p : X × ℝ × ℝ => z p.1 p.2.1 p.2.2 := by
    have h1 : Continuous fun p : X × ℝ × ℝ => e p.1 p.2.1 :=
      hc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have h2 : Continuous fun p : X × ℝ × ℝ => e p.1 p.2.2 :=
      hc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact (h2.matrix_mul h1).add ((continuous_const.sub h2).matrix_mul (continuous_const.sub h1))
  let I := Set.Icc (0 : ℝ) 1
  let δ : X × I × I → ℝ := fun p => (z p.1 p.2.1 p.2.2).det
  have hδ : Continuous δ := by
    have h3 : Continuous fun p : X × I × I => ((p.1, (p.2.1 : ℝ), (p.2.2 : ℝ)) : X × ℝ × ℝ) := by
      fun_prop
    exact (hz.comp h3).matrix_det
  have hu := CompactSpace.uniformContinuous_of_continuous hδ
  obtain ⟨ε, hε, hd⟩ := Metric.uniformContinuous_iff.1 hu 1 one_pos
  have hdiag : ∀ x s, (z x s s).det = 1 := by
    intro x s
    have h4 : z x s s = 1 := by
      change e x s * e x s + (1 - e x s) * (1 - e x s) = 1
      rw [mul_sub, sub_mul, sub_mul, hi]
      simp only [one_mul, mul_one]
      abel_nf
    rw [h4, det_one]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNp : (0 : ℝ) < N := lt_trans (by positivity) hN
  have key : ∀ n : ℕ, n ≤ N → ∃ g h : X → Matrix κ κ ℝ, Continuous g ∧ Continuous h ∧
      (∀ x, g x * h x = 1) ∧ (∀ x, h x * g x = 1) ∧
      ∀ x, g x * e x 0 = e x ((n : ℝ) / N) * g x := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun _ => 1, fun _ => 1, continuous_const, continuous_const, by simp, by simp, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨g, h, hg, hh, gh, hg', gi⟩ := ih (by omega)
      have hs : (n : ℝ) / N ∈ I := ⟨by positivity, by
        rw [div_le_one hNp]; exact_mod_cast (by omega : n ≤ N)⟩
      have ht : ((n + 1 : ℕ) : ℝ) / N ∈ I := ⟨by positivity, by
        rw [div_le_one hNp]; exact_mod_cast hn⟩
      have hcz : Continuous fun x => z x ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N) :=
        hz.comp (f := fun x : X => (x, (n : ℝ) / N, ((n + 1 : ℕ) : ℝ) / N))
          (continuous_id.prodMk continuous_const)
      have hun : ∀ x, IsUnit (z x ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N)).det := by
        intro x
        rw [isUnit_iff_ne_zero]
        intro h0
        have h5 := hd (a := (x, ⟨_, hs⟩, ⟨_, hs⟩)) (b := (x, ⟨_, hs⟩, ⟨_, ht⟩)) (by
          rw [Prod.dist_eq, Prod.dist_eq]
          simp only [dist_self]
          rw [max_lt_iff, max_lt_iff]
          refine ⟨hε, hε, ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq]
          have h6 : (n : ℝ) / N - ((n + 1 : ℕ) : ℝ) / N = -(1 / N) := by
            push_cast; ring
          change |(n : ℝ) / N - ((n + 1 : ℕ) : ℝ) / N| < ε
          rw [h6, abs_neg, abs_of_pos (by positivity)]
          exact (one_div_lt hε hNp).1 hN)
        change dist (z x _ _).det (z x _ _).det < 1 at h5
        rw [hdiag, h0] at h5
        simp at h5
      obtain ⟨y, hy, zy, yz⟩ := inv_cont _ hcz hun
      refine ⟨fun x => z x ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N) * g x, fun x => h x * y x,
        hcz.matrix_mul hg, hh.matrix_mul hy, fun x => ?_, fun x => ?_, fun x => ?_⟩
      · calc _ = z x ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N) * (g x * h x) * y x := by
              simp only [mul_assoc]
          _ = _ := by rw [gh, mul_one, zy]
      · calc _ = h x * (y x * z x ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N)) * g x := by
              simp only [mul_assoc]
          _ = _ := by rw [yz, mul_one, hg']
      · have h7 : ∀ s t, z x s t * e x s = e x t * z x s t := by
          intro s t
          change (e x t * e x s + (1 - e x t) * (1 - e x s)) * e x s =
            e x t * (e x t * e x s + (1 - e x t) * (1 - e x s))
          have a1 : (1 - e x s) * e x s = 0 := by rw [sub_mul, hi, one_mul, sub_self]
          have a2 : e x t * (1 - e x t) = 0 := by rw [mul_sub, hi, mul_one, sub_self]
          rw [add_mul, mul_add, mul_assoc, hi, mul_assoc (1 - e x t), a1, ← mul_assoc (e x t), hi,
            ← mul_assoc (e x t), a2, mul_zero, zero_mul]
        beta_reduce
        rw [mul_assoc, gi, ← mul_assoc, h7, mul_assoc]
  obtain ⟨g, h, hg, hh, gh, hg', gi⟩ := key N le_rfl
  refine ⟨g, h, hg, hh, gh, hg', fun x => ?_⟩
  rw [gi, div_self hNp.ne']
end

section ball
lemma dp_cont (n : ℕ) : Continuous fun x : Fin n → ℝ => x ⬝ᵥ x := by
  simp only [dotProduct]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)

lemma dp_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma ball_cpt (d : ℕ) : CompactSpace {x : Fin d → ℝ // dotProduct x x ≤ 1} := by
  apply isCompact_iff_compactSpace.1
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin d => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (isClosed_le (dp_cont d) continuous_const) ?_
  intro a ha i _
  have h1 : a i * a i ≤ 1 := le_trans
    (Finset.single_le_sum (f := fun j => a j * a j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)) ha
  exact ⟨by nlinarith, by nlinarith⟩

/-- An idempotent family over the ball has a trivial image. -/
lemma balltriv {d : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (P : {x : Fin d → ℝ // dotProduct x x ≤ 1} → Matrix σ σ ℝ) (hc : Continuous P)
    (hP : ∀ x, P x * P x = P x) :
    ∃ (n : ℕ) (Y : {x : Fin d → ℝ // dotProduct x x ≤ 1} → Matrix σ (Fin n) ℝ) (Z : {x : Fin d → ℝ // dotProduct x x ≤ 1} → Matrix (Fin n) σ ℝ), Continuous Y ∧ Continuous Z ∧
      (∀ x, Y x * Z x = P x) ∧ ∀ x, Z x * Y x = 1 := by
  haveI := ball_cpt d
  let cl : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have hcl : Continuous cl := continuous_projIcc
  let shr : unitInterval → {x : Fin d → ℝ // dotProduct x x ≤ 1} → {x : Fin d → ℝ // dotProduct x x ≤ 1} := fun t x => ⟨(t : ℝ) • x.val, by
    rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul]
    have h1 := t.2.1; have h2 := t.2.2; have h3 := x.2; have h4 := dp_nonneg x.val
    have h5 : (t : ℝ) * t ≤ 1 := by nlinarith
    nlinarith [mul_nonneg h1 h1]⟩
  have hs : Continuous fun q : unitInterval × {x : Fin d → ℝ // dotProduct x x ≤ 1} => shr q.1 q.2 := Continuous.subtype_mk (by fun_prop) _
  obtain ⟨g, h, hg, hh, gh, hg', gi⟩ := transport (fun (x : {x : Fin d → ℝ // dotProduct x x ≤ 1}) s => P (shr (cl s) x))
    (hc.comp (hs.comp (f := fun p : {x : Fin d → ℝ // dotProduct x x ≤ 1} × ℝ => (cl p.2, p.1)) (by fun_prop)))
    (fun x s => hP _)
  let o : {x : Fin d → ℝ // dotProduct x x ≤ 1} := ⟨0, by simp⟩
  have h0 : ∀ x : {x : Fin d → ℝ // dotProduct x x ≤ 1}, shr (cl 0) x = o := fun x => Subtype.ext (by simp [shr, cl, o])
  have h1 : ∀ x : {x : Fin d → ℝ // dotProduct x x ≤ 1}, shr (cl 1) x = x := fun x => Subtype.ext (by simp [shr, cl])
  obtain ⟨n, u, v, uv, vu⟩ := OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.factor (P o) (hP o)
  refine ⟨n, fun x => g x * u, fun x => v * h x, hg.matrix_mul continuous_const,
    continuous_const.matrix_mul hh, fun x => ?_, fun x => ?_⟩
  · have h2 := gi x
    beta_reduce at h2
    rw [h0, h1, ← uv] at h2
    calc g x * u * (v * h x) = g x * (u * v) * h x := by simp only [Matrix.mul_assoc]
      _ = P x * (g x * h x) := by rw [h2, Matrix.mul_assoc]
      _ = _ := by rw [gh, Matrix.mul_one]
  · calc v * h x * (g x * u) = v * (h x * g x) * u := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hg', Matrix.mul_one, vu]

/-- The two half spheres of S^d as graphs over the ball. -/
lemma geo (d : ℕ) : ∃ (ht : {x : Fin d → ℝ // dotProduct x x ≤ 1} → ℝ) (dn : {a : Fin (d + 1) → ℝ // dotProduct a a = 1} → {x : Fin d → ℝ // dotProduct x x ≤ 1}) (lp lm : {x : Fin d → ℝ // dotProduct x x ≤ 1} → {a : Fin (d + 1) → ℝ // dotProduct a a = 1}),
    Continuous ht ∧ Continuous dn ∧ Continuous lp ∧ Continuous lm ∧
    (∀ x, ht x * ht x = 1 - x.val ⬝ᵥ x.val) ∧ (∀ x, 0 ≤ ht x) ∧
    (∀ x, (lp x).val = vecCons (ht x) x.val) ∧ (∀ x, (lm x).val = vecCons (-ht x) x.val) ∧
    (∀ a, 0 ≤ a.val 0 → lp (dn a) = a) ∧ (∀ a, a.val 0 ≤ 0 → lm (dn a) = a) ∧
    ∀ a, a.val 0 = 0 → (dn a).val ⬝ᵥ (dn a).val = 1 := by
  let ht : {x : Fin d → ℝ // dotProduct x x ≤ 1} → ℝ := fun x => √(1 - x.val ⬝ᵥ x.val)
  have hc : Continuous ht := (continuous_const.sub ((dp_cont d).comp continuous_subtype_val)).sqrt
  have hq : ∀ x, ht x * ht x = 1 - x.val ⬝ᵥ x.val := fun x => Real.mul_self_sqrt (by linarith [x.2])
  have sq : ∀ a : {a : Fin (d + 1) → ℝ // dotProduct a a = 1}, a.val 0 * a.val 0 + (fun i : Fin d => a.val i.succ) ⬝ᵥ (fun i : Fin d => a.val i.succ) = 1 := by
    intro a
    have h := a.2
    simp only [dotProduct, Fin.sum_univ_succ] at h
    exact h
  let dn : {a : Fin (d + 1) → ℝ // dotProduct a a = 1} → {x : Fin d → ℝ // dotProduct x x ≤ 1} := fun a => ⟨fun i => a.val i.succ, by nlinarith [sq a, mul_self_nonneg (a.val 0)]⟩
  have hd : ∀ a, ht (dn a) = |a.val 0| := by
    intro a
    change √(1 - (fun i : Fin d => a.val i.succ) ⬝ᵥ (fun i : Fin d => a.val i.succ)) = _
    rw [← Real.sqrt_mul_self_eq_abs]
    congr 1
    linarith [sq a]
  refine ⟨ht, dn, fun x => ⟨vecCons (ht x) x.val, by rw [cons_dotProduct_cons]; linarith [hq x]⟩,
    fun x => ⟨vecCons (-ht x) x.val, by rw [cons_dotProduct_cons]; linarith [hq x]⟩, hc, ?_, ?_, ?_, hq,
    fun x => Real.sqrt_nonneg _, fun x => rfl, fun x => rfl, fun a h => ?_, fun a h => ?_, fun a h => ?_⟩
  · exact Continuous.subtype_mk (f := fun a : {a : Fin (d + 1) → ℝ // dotProduct a a = 1} => fun i : Fin d => a.val i.succ) (continuous_pi fun i =>
      (continuous_apply (A := fun _ => ℝ) i.succ).comp continuous_subtype_val) _
  · exact Continuous.subtype_mk (Continuous.matrixVecCons hc continuous_subtype_val) _
  · exact Continuous.subtype_mk (Continuous.matrixVecCons hc.neg continuous_subtype_val) _
  · apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun i => rfl) i
    change ht (dn a) = a.val 0
    rw [hd, abs_of_nonneg h]
  · apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun i => rfl) i
    change -ht (dn a) = a.val 0
    rw [hd, abs_of_nonpos h, neg_neg]
  · have := sq a
    rw [h] at this
    change (fun i : Fin d => a.val i.succ) ⬝ᵥ (fun i : Fin d => a.val i.succ) = 1
    linarith
end ball

section glue
variable {σ π δ : Type} [Fintype σ] [DecidableEq σ] [Fintype π] [DecidableEq π] [Fintype δ] [DecidableEq δ]

/-- Two frames on the two half spheres with an extendable transition function give a global frame. -/
lemma frame {d : ℕ} (E : {a : Fin (d + 1) → ℝ // dotProduct a a = 1} → Matrix σ σ ℝ) (dn : {a : Fin (d + 1) → ℝ // dotProduct a a = 1} → {x : Fin d → ℝ // dotProduct x x ≤ 1}) (lp lm : {x : Fin d → ℝ // dotProduct x x ≤ 1} → {a : Fin (d + 1) → ℝ // dotProduct a a = 1}) (hdn : Continuous dn)
    (p1 : ∀ a, 0 ≤ a.val 0 → lp (dn a) = a) (p2 : ∀ a, a.val 0 ≤ 0 → lm (dn a) = a)
    (p3 : ∀ a, a.val 0 = 0 → (dn a).val ⬝ᵥ (dn a).val = 1)
    (Y1 Y2 : {x : Fin d → ℝ // dotProduct x x ≤ 1} → Matrix σ π ℝ) (Z1 Z2 : {x : Fin d → ℝ // dotProduct x x ≤ 1} → Matrix π σ ℝ)
    (cY1 : Continuous Y1) (cY2 : Continuous Y2) (cZ1 : Continuous Z1) (cZ2 : Continuous Z2)
    (h1 : ∀ x, Y1 x * Z1 x = E (lp x)) (h1' : ∀ x, Z1 x * Y1 x = 1)
    (h2 : ∀ x, Y2 x * Z2 x = E (lm x)) (h2' : ∀ x, Z2 x * Y2 x = 1)
    (W : {x : Fin d → ℝ // dotProduct x x ≤ 1} → Matrix π π ℝ) (cW : Continuous W) (hW : ∀ x, IsUnit (W x).det)
    (hb : ∀ x : {x : Fin d → ℝ // dotProduct x x ≤ 1}, x.val ⬝ᵥ x.val = 1 → W x = Z1 x * Y2 x) :
    ∃ (u : {a : Fin (d + 1) → ℝ // dotProduct a a = 1} → Matrix σ π ℝ) (v : {a : Fin (d + 1) → ℝ // dotProduct a a = 1} → Matrix π σ ℝ), Continuous u ∧ Continuous v ∧
      (∀ a, u a * v a = E a) ∧ ∀ a, v a * u a = 1 := by
  have c0 : Continuous fun a : {a : Fin (d + 1) → ℝ // dotProduct a a = 1} => a.val 0 := (continuous_apply 0).comp continuous_subtype_val
  obtain ⟨V, cV, WV, VW⟩ := inv_cont W cW hW
  have ey : ∀ a : {a : Fin (d + 1) → ℝ // dotProduct a a = 1}, 0 = a.val 0 → Y2 (dn a) = Y1 (dn a) * W (dn a) := by
    intro a h
    have k1 := h1 (dn a)
    have k2 := h2 (dn a)
    rw [p1 a h.le] at k1
    rw [p2 a h.ge] at k2
    rw [hb _ (p3 a h.symm), ← Matrix.mul_assoc, k1, ← k2, Matrix.mul_assoc, h2', Matrix.mul_one]
  have ez : ∀ a : {a : Fin (d + 1) → ℝ // dotProduct a a = 1}, 0 = a.val 0 → W (dn a) * Z2 (dn a) = Z1 (dn a) := by
    intro a h
    have k1 := h1 (dn a)
    have k2 := h2 (dn a)
    rw [p1 a h.le] at k1
    rw [p2 a h.ge] at k2
    rw [hb _ (p3 a h.symm), Matrix.mul_assoc, k2, ← k1, ← Matrix.mul_assoc, h1', Matrix.one_mul]
  refine ⟨fun a => if 0 ≤ a.val 0 then Y1 (dn a) else Y2 (dn a) * V (dn a),
    fun a => if 0 ≤ a.val 0 then Z1 (dn a) else W (dn a) * Z2 (dn a), ?_, ?_, fun a => ?_, fun a => ?_⟩
  · refine Continuous.if_le (cY1.comp hdn)
      ((cY2.comp hdn).matrix_mul (cV.comp hdn)) continuous_const c0 fun a h => ?_
    change Y1 (dn a) = Y2 (dn a) * V (dn a)
    rw [ey a h, Matrix.mul_assoc, WV, Matrix.mul_one]
  · refine Continuous.if_le (cZ1.comp hdn)
      ((cW.comp hdn).matrix_mul (cZ2.comp hdn)) continuous_const c0 fun a h => ?_
    exact (ez a h).symm
  · by_cases h : 0 ≤ a.val 0
    · simp only [if_pos h]
      rw [h1, p1 a h]
    · simp only [if_neg h]
      calc _ = Y2 (dn a) * (V (dn a) * W (dn a)) * Z2 (dn a) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [VW, Matrix.mul_one, h2, p2 a (not_le.1 h).le]
  · by_cases h : 0 ≤ a.val 0
    · simp only [if_pos h]
      exact h1' _
    · simp only [if_neg h]
      calc _ = W (dn a) * (Z2 (dn a) * Y2 (dn a)) * V (dn a) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2', Matrix.mul_one, WV]

/-- the Clifford map on one more variable -/
lemma cg_ex {d : ℕ} (c : (Fin d → ℝ) →ₗ[ℝ] Matrix δ δ ℝ)
    (h : ∀ a, c a * (c a)ᵀ = (a ⬝ᵥ a) • 1 ∧ (c a)ᵀ * c a = (a ⬝ᵥ a) • 1) :
    ∃ C : (Fin (d + 1) → ℝ) →ₗ[ℝ] Matrix (δ ⊕ δ) (δ ⊕ δ) ℝ,
      (∀ a, C a = fromBlocks (a 0 • 1) (c fun i => a i.succ) (c fun i => a i.succ)ᵀ (-(a 0 • 1))) ∧
      ∀ a, C a * C a = (a ⬝ᵥ a) • 1 := by
  refine ⟨{
    toFun := fun a => fromBlocks (a 0 • 1) (c fun i => a i.succ) (c fun i => a i.succ)ᵀ (-(a 0 • 1))
    map_add' := fun a b => ?_
    map_smul' := fun t a => ?_ }, fun a => rfl, fun a => ?_⟩
  · have h : (fun i : Fin d => (a + b) i.succ) = (fun i => a i.succ) + fun i => b i.succ := rfl
    rw [h, map_add, fromBlocks_add, transpose_add]
    congr 1
    · simp [add_smul]
    · simp [add_smul, add_comm]
  · have h : (fun i : Fin d => (t • a) i.succ) = t • (fun i => a i.succ) := rfl
    rw [h, map_smul]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.smul_apply, mul_assoc]
  · change fromBlocks (a 0 • 1) (c fun i => a i.succ) (c fun i => a i.succ)ᵀ (-(a 0 • 1)) *
      fromBlocks (a 0 • 1) (c fun i => a i.succ) (c fun i => a i.succ)ᵀ (-(a 0 • 1)) = _
    have h2 : a ⬝ᵥ a = a 0 * a 0 + (fun i : Fin d => a i.succ) ⬝ᵥ fun i : Fin d => a i.succ := by
      simp only [dotProduct, Fin.sum_univ_succ]
    rw [fromBlocks_multiply, (h _).1, (h _).2, h2, ← fromBlocks_one, fromBlocks_smul]
    congr 1
    · rw [smul_mul_smul_comm, Matrix.one_mul, add_smul]
    · simp
    · simp
    · rw [neg_mul_neg, smul_mul_smul_comm, Matrix.one_mul, add_smul, add_comm]

lemma crow {Y : Type} [TopologicalSpace Y] {α β γ : Type} {A : Y → Matrix α γ ℝ} {B : Y → Matrix β γ ℝ}
    (hA : Continuous A) (hB : Continuous B) : Continuous fun y => fromRows (A y) (B y) :=
  continuous_matrix fun i j => by
    rcases i with i | i
    · exact hA.matrix_elem i j
    · exact hB.matrix_elem i j

lemma ccol {Y : Type} [TopologicalSpace Y] {α β γ : Type} {A : Y → Matrix γ α ℝ} {B : Y → Matrix γ β ℝ}
    (hA : Continuous A) (hB : Continuous B) : Continuous fun y => fromCols (A y) (B y) :=
  continuous_matrix fun i j => by
    rcases j with j | j
    · exact hA.matrix_elem i j
    · exact hB.matrix_elem i j

/-- frames of the positive eigenbundle of a Clifford map on the two half spheres -/
lemma cframe {d : ℕ} (c : (Fin d → ℝ) →ₗ[ℝ] Matrix δ δ ℝ)
    (h : ∀ a, c a * (c a)ᵀ = (a ⬝ᵥ a) • 1 ∧ (c a)ᵀ * c a = (a ⬝ᵥ a) • 1)
    (ht : {x : Fin d → ℝ // dotProduct x x ≤ 1} → ℝ) (hc : Continuous ht) (hq : ∀ x, ht x * ht x = 1 - x.val ⬝ᵥ x.val) (h0 : ∀ x, 0 ≤ ht x) :
    ∃ (Y1 Y2 : {x : Fin d → ℝ // dotProduct x x ≤ 1} → Matrix (δ ⊕ δ) δ ℝ) (Z1 Z2 : {x : Fin d → ℝ // dotProduct x x ≤ 1} → Matrix δ (δ ⊕ δ) ℝ),
      Continuous Y1 ∧ Continuous Y2 ∧ Continuous Z1 ∧ Continuous Z2 ∧
      (∀ x, Y1 x * Z1 x = (1 / 2 : ℝ) • (1 + fromBlocks (ht x • 1) (c x.val) (c x.val)ᵀ (-(ht x • 1)))) ∧
      (∀ x, Z1 x * Y1 x = 1) ∧
      (∀ x, Y2 x * Z2 x = (1 / 2 : ℝ) • (1 + fromBlocks (-ht x • 1) (c x.val) (c x.val)ᵀ (-(-ht x • 1)))) ∧
      (∀ x, Z2 x * Y2 x = 1) ∧ ∀ x : {x : Fin d → ℝ // dotProduct x x ≤ 1}, x.val ⬝ᵥ x.val = 1 → Z1 x * Y2 x = c x.val := by
  have cc : Continuous fun x : {x : Fin d → ℝ // dotProduct x x ≤ 1} => c x.val :=
    (LinearMap.continuous_of_finiteDimensional c).comp continuous_subtype_val
  have ch : Continuous fun x : {x : Fin d → ℝ // dotProduct x x ≤ 1} => (c x.val)ᵀ := cc.matrix_transpose
  have t0 : ∀ x : {x : Fin d → ℝ // dotProduct x x ≤ 1}, (1 + ht x) ≠ 0 := fun x => by linarith [h0 x]
  have ct : Continuous fun x : {x : Fin d → ℝ // dotProduct x x ≤ 1} => 1 + ht x := continuous_const.add hc
  have ci : Continuous fun x : {x : Fin d → ℝ // dotProduct x x ≤ 1} => (1 + ht x)⁻¹ := ct.inv₀ t0
  have o : Continuous fun _ : {x : Fin d → ℝ // dotProduct x x ≤ 1} => (1 : Matrix δ δ ℝ) := continuous_const
  have rr : ∀ x : {x : Fin d → ℝ // dotProduct x x ≤ 1}, x.val ⬝ᵥ x.val = (1 + ht x) * (1 - ht x) := fun x => by linarith [hq x]
  have rk : ∀ x : {x : Fin d → ℝ // dotProduct x x ≤ 1}, (1 / 2 : ℝ) * (1 + ht x)⁻¹ * ((1 + ht x) * (1 - ht x)) = 1 / 2 * (1 - ht x) := fun x => by
    have := t0 x
    field_simp
  have rl : ∀ x : {x : Fin d → ℝ // dotProduct x x ≤ 1}, (1 + ht x) * (1 / 2 * (1 + ht x)⁻¹) = 1 / 2 := fun x => by
    have := t0 x
    field_simp
  refine ⟨fun x => fromRows ((1 + ht x) • 1) (c x.val)ᵀ, fun x => fromRows (c x.val) ((1 + ht x) • 1),
    fun x => fromCols ((1 / 2 : ℝ) • 1) (((1 / 2 : ℝ) * (1 + ht x)⁻¹) • c x.val),
    fun x => fromCols (((1 / 2 : ℝ) * (1 + ht x)⁻¹) • (c x.val)ᵀ) ((1 / 2 : ℝ) • 1),
    crow (ct.smul o) ch, crow cc (ct.smul o),
    ccol continuous_const ((continuous_const.mul ci).smul cc),
    ccol ((continuous_const.mul ci).smul ch) continuous_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    beta_reduce
    rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_add, fromBlocks_smul]
    congr 1
    · rw [smul_mul_smul_comm, Matrix.one_mul]; module
    · rw [smul_mul_smul_comm, Matrix.one_mul, zero_add, rl]
    · rw [Matrix.mul_smul, Matrix.mul_one, zero_add]
    · rw [Matrix.mul_smul, (h _).2, rr, smul_smul, rk]; module
  · intro x
    beta_reduce
    rw [fromCols_mul_fromRows, smul_mul_smul_comm, Matrix.smul_mul, (h _).1, rr, smul_smul, Matrix.one_mul, rk]
    module
  · intro x
    beta_reduce
    rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_add, fromBlocks_smul]
    congr 1
    · rw [Matrix.mul_smul, (h _).1, rr, smul_smul, rk]; module
    · rw [Matrix.mul_smul, Matrix.mul_one, zero_add]
    · rw [smul_mul_smul_comm, Matrix.one_mul, zero_add, rl]
    · rw [smul_mul_smul_comm, Matrix.one_mul]; module
  · intro x
    beta_reduce
    rw [fromCols_mul_fromRows, smul_mul_smul_comm, Matrix.smul_mul, (h _).2, rr, smul_smul, Matrix.one_mul, rk]
    module
  · intro x hx
    have hx0 : ht x = 0 := by
      have := hq x
      rw [hx, sub_self] at this
      exact mul_self_eq_zero.1 this
    beta_reduce
    rw [fromCols_mul_fromRows, hx0]
    simp
    module
end glue

section main
lemma gen (d : ℕ) (hd0 : d ≠ 0) (bo : ∀ (n : ℕ) (w : C({a : Fin d → ℝ // dotProduct a a = 1}, Matrix (Fin n) (Fin n) ℝ)),
        (∀ a, IsUnit (w a).det) →
        ∃ (m t : ℕ) (c : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ)
          (W : C({x : Fin d → ℝ // dotProduct x x ≤ 1}, Matrix (Fin n ⊕ (Fin m ⊕ Fin t)) (Fin n ⊕ (Fin m ⊕ Fin t)) ℝ)),
          (∀ a, c a * (c a)ᵀ = (dotProduct a a) • 1 ∧ (c a)ᵀ * c a = (dotProduct a a) • 1) ∧
          (∀ x, IsUnit (W x).det) ∧
          ∀ (a : {a : Fin d → ℝ // dotProduct a a = 1}) (x : {x : Fin d → ℝ // dotProduct x x ≤ 1}),
            x.val = a.val → W x = fromBlocks (w a) 0 0 (fromBlocks (c a.val) 0 0 1))
    (κ : Type) [Fintype κ] [DecidableEq κ] (e : {a : Fin (d + 1) → ℝ // dotProduct a a = 1} → Matrix κ κ ℝ) (ec : Continuous e) (ei : ∀ a, e a * e a = e a) :
      ∃ (n t p : ℕ) (c : (Fin (d + 1) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
        (∀ a, c a * c a = (dotProduct a a) • 1) ∧
        ∃ (u : {a : Fin (d + 1) → ℝ // dotProduct a a = 1} → Matrix (κ ⊕ (Fin n ⊕ Fin t)) (Fin p) ℝ) (v : {a : Fin (d + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin p) (κ ⊕ (Fin n ⊕ Fin t)) ℝ),
          Continuous u ∧ Continuous v ∧
          (∀ a, u a * v a = fromBlocks (e a) 0 0 (fromBlocks ((1 / 2 : ℝ) • (1 + c a.val)) 0 0 1)) ∧
          ∀ a, v a * u a = 1 := by
  obtain ⟨ht, dn, lp, lm, hc, hdn, hlp, hlm, hq, h0, vp, vm, p1, p2, p3⟩ := geo d
  obtain ⟨n, Y1, Z1, cY1, cZ1, a1, b1⟩ := balltriv (fun x => e (lp x)) (ec.comp hlp) fun x => ei _
  obtain ⟨n', Y2, Z2, cY2, cZ2, a2, b2⟩ := balltriv (fun x => e (lm x)) (ec.comp hlm) fun x => ei _
  beta_reduce at a1 a2
  have hE : ∀ x : {x : Fin d → ℝ // dotProduct x x ≤ 1}, x.val ⬝ᵥ x.val = 1 → lp x = lm x := by
    intro x hx
    have hx0 : ht x = 0 := by
      have := hq x
      rw [hx, sub_self] at this
      exact mul_self_eq_zero.1 this
    apply Subtype.ext
    rw [vp, vm, hx0, neg_zero]
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact absurd h hd0
    · exact h
  let e₀ : {x : Fin d → ℝ // dotProduct x x ≤ 1} := ⟨Pi.single ⟨0, hd⟩ 1, by simp⟩
  have h₀ : e₀.val ⬝ᵥ e₀.val = 1 := by simp [e₀]
  obtain rfl : n = n' := by
    have k1 := trace_mul_comm (Y1 e₀) (Z1 e₀)
    have k2 := trace_mul_comm (Y2 e₀) (Z2 e₀)
    rw [a1, b1, trace_one, Fintype.card_fin, hE _ h₀] at k1
    rw [a2, b2, trace_one, Fintype.card_fin] at k2
    exact_mod_cast k1.symm.trans k2
  let j : {a : Fin d → ℝ // dotProduct a a = 1} → {x : Fin d → ℝ // dotProduct x x ≤ 1} := fun a => ⟨a.val, a.2.le⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let w : C({a : Fin d → ℝ // dotProduct a a = 1}, Matrix (Fin n) (Fin n) ℝ) := ⟨fun a => Z1 (j a) * Y2 (j a),
    (cZ1.comp hj).matrix_mul (cY2.comp hj)⟩
  have hw : ∀ a, IsUnit (w a).det := by
    intro a
    have hx : (j a).val ⬝ᵥ (j a).val = 1 := a.2
    have h1 : Z1 (j a) * Y2 (j a) * (Z2 (j a) * Y1 (j a)) = 1 := by
      calc _ = Z1 (j a) * (Y2 (j a) * Z2 (j a)) * Y1 (j a) := by simp only [Matrix.mul_assoc]
        _ = (Z1 (j a) * Y1 (j a)) * (Z1 (j a) * Y1 (j a)) := by
          rw [a2, ← hE _ hx, ← a1]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [b1, Matrix.mul_one]
    have h2 := congrArg det h1
    rw [det_mul, det_one] at h2
    exact IsUnit.of_mul_eq_one _ h2
  obtain ⟨δ, τ, c, W, hcl, hW, hWb⟩ := bo n w hw
  obtain ⟨C1, C2, D1, D2, q1, q2, q3, q4, f1, f1', f2, f2', f3⟩ := cframe c hcl ht hc hq h0
  obtain ⟨cg, cgv, cgs⟩ := cg_ex c hcl
  have g1 : ∀ x, cg (lp x).val = fromBlocks (ht x • 1) (c x.val) (c x.val)ᵀ (-(ht x • 1)) := fun x => by
    rw [cgv, vp]; rfl
  have g2 : ∀ x, cg (lm x).val = fromBlocks (-ht x • 1) (c x.val) (c x.val)ᵀ (-(-ht x • 1)) := fun x => by
    rw [cgv, vm]; rfl
  obtain ⟨u, v, hu, hv, uv, vu⟩ := frame
    (fun a => fromBlocks (e a) 0 0 (fromBlocks ((1 / 2 : ℝ) • (1 + cg a.val)) 0 0 (1 : Matrix (Fin τ) (Fin τ) ℝ)))
    dn lp lm hdn p1 p2 p3
    (fun x => fromBlocks (Y1 x) 0 0 (fromBlocks (C1 x) 0 0 1)) (fun x => fromBlocks (Y2 x) 0 0 (fromBlocks (C2 x) 0 0 1))
    (fun x => fromBlocks (Z1 x) 0 0 (fromBlocks (D1 x) 0 0 1)) (fun x => fromBlocks (Z2 x) 0 0 (fromBlocks (D2 x) 0 0 1))
    (cY1.matrix_fromBlocks continuous_const continuous_const (q1.matrix_fromBlocks continuous_const continuous_const continuous_const))
    (cY2.matrix_fromBlocks continuous_const continuous_const (q2.matrix_fromBlocks continuous_const continuous_const continuous_const))
    (cZ1.matrix_fromBlocks continuous_const continuous_const (q3.matrix_fromBlocks continuous_const continuous_const continuous_const))
    (cZ2.matrix_fromBlocks continuous_const continuous_const (q4.matrix_fromBlocks continuous_const continuous_const continuous_const))
    (fun x => by simp [fromBlocks_multiply, a1, f1, g1]) (fun x => by simp [fromBlocks_multiply, b1, f1'])
    (fun x => by simp [fromBlocks_multiply, a2, f2, g2]) (fun x => by simp [fromBlocks_multiply, b2, f2'])
    W W.continuous hW (fun x hx => by
      rw [hWb ⟨x.val, hx⟩ x rfl]
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, f3 x hx]
      rfl)
  let α : Fin (δ + δ) ≃ Fin δ ⊕ Fin δ := finSumFinEquiv.symm
  let φ : κ ⊕ (Fin (δ + δ) ⊕ Fin τ) ≃ κ ⊕ ((Fin δ ⊕ Fin δ) ⊕ Fin τ) :=
    (Equiv.refl κ).sumCongr (α.sumCongr (Equiv.refl _))
  let ψ := (Fintype.equivFin (Fin n ⊕ (Fin δ ⊕ Fin τ))).symm
  refine ⟨δ + δ, τ, Fintype.card (Fin n ⊕ (Fin δ ⊕ Fin τ)),
    { toFun := fun a => (cg a).submatrix α α
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun t a => by rw [map_smul]; rfl }, fun a => ?_,
    fun a => (u a).submatrix φ ψ, fun a => (v a).submatrix ψ φ, hu.matrix_submatrix _ _,
    hv.matrix_submatrix _ _, fun a => ?_, fun a => ?_⟩
  · change (cg a).submatrix α α * (cg a).submatrix α α = _
    rw [submatrix_mul_equiv, cgs]
    ext i j
    simp [Matrix.one_apply]
  · beta_reduce
    rw [submatrix_mul_equiv, uv]
    change (fromBlocks (e a) 0 0 (fromBlocks ((1 / 2 : ℝ) • (1 + cg a.val)) 0 0 1)).submatrix φ φ =
      fromBlocks (e a) 0 0 (fromBlocks ((1 / 2 : ℝ) • (1 + (cg a.val).submatrix α α)) 0 0 1)
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [φ, Matrix.one_apply]
  · beta_reduce
    rw [submatrix_mul_equiv, vu, submatrix_one_equiv]

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro H_1 H_2 N hN h4 κ _ _ S e ec ei
  obtain ⟨k, hk⟩ : ∃ k, 2 * N = 8 * k + 8 := ⟨N / 4 - 1, by omega⟩
  have bo := bo_all H_1 H_2 k
  rw [← hk] at bo
  exact gen (2 * N) (by omega) bo κ e ec ei
end main

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
