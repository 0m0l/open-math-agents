import OMAReductions.R_mo_53609_R1
import Mathlib

open Filter
open scoped BigOperators Topology

private def dot {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  ∑ l, a l * b l

private noncomputable def eucNorm {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  Real.sqrt (dot a a)

private def flagRem {d k : ℕ} (v : Fin k → Fin d → ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun l => y l - ∑ i, dot y (v i) * v i l

private def snocVec {d k : ℕ} (v : Fin k → Fin d → ℝ) (w : Fin d → ℝ) :
    Fin (k + 1) → Fin d → ℝ :=
  Fin.snoc (α := fun _ => Fin d → ℝ) v w

private lemma dot_comm {d : ℕ} (a b : Fin d → ℝ) : dot a b = dot b a := by
  simp only [dot, mul_comm]

private lemma dot_self_nonneg {d : ℕ} (a : Fin d → ℝ) : 0 ≤ dot a a :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma eucNorm_nonneg {d : ℕ} (a : Fin d → ℝ) : 0 ≤ eucNorm a :=
  Real.sqrt_nonneg _

private lemma eucNorm_sq {d : ℕ} (a : Fin d → ℝ) : eucNorm a ^ 2 = dot a a :=
  Real.sq_sqrt (dot_self_nonneg a)

private lemma dot_smul_left {d : ℕ} (c : ℝ) (a b : Fin d → ℝ) :
    dot (c • a) b = c * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma dot_smul_right {d : ℕ} (c : ℝ) (a b : Fin d → ℝ) :
    dot a (c • b) = c * dot a b := by
  rw [dot_comm, dot_smul_left, dot_comm]

private lemma eucNorm_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (a : Fin d → ℝ) :
    eucNorm (c • a) = c * eucNorm a := by
  unfold eucNorm
  rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc]

private lemma dot_zero_right {d : ℕ} (a : Fin d → ℝ) : dot a 0 = 0 := by
  simp [dot]

private lemma eucNorm_zero {d : ℕ} : eucNorm (0 : Fin d → ℝ) = 0 := by
  simp [eucNorm, dot]

private lemma continuous_dot_right {d : ℕ} (a : Fin d → ℝ) :
    Continuous (fun b : Fin d → ℝ => dot a b) := by
  unfold dot
  fun_prop

private lemma continuous_dot_self {d : ℕ} :
    Continuous (fun a : Fin d → ℝ => dot a a) := by
  unfold dot
  fun_prop

private lemma continuous_eucNorm {d : ℕ} :
    Continuous (fun a : Fin d → ℝ => eucNorm a) := by
  unfold eucNorm
  exact Real.continuous_sqrt.comp continuous_dot_self

private lemma mem_closedBall_of_eucNorm_le {d : ℕ} {a : Fin d → ℝ} {M : ℝ}
    (h : eucNorm a ≤ M) : a ∈ Metric.closedBall (0 : Fin d → ℝ) M := by
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg ((eucNorm_nonneg a).trans h)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine le_trans ?_ h
  apply (sq_le_sq₀ (abs_nonneg _) (eucNorm_nonneg a)).mp
  rw [sq_abs, eucNorm_sq, sq]
  exact Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (a j))
    (Finset.mem_univ i)

private lemma orthonormal_le_dim {d k : ℕ} {v : Fin k → Fin d → ℝ}
    (hv : ∀ i j, dot (v i) (v j) = if i = j then 1 else 0) : k ≤ d := by
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hdot : dot (v i) (∑ j, g j • v j) = 0 := by
      rw [hg, dot_zero_right]
    have hcalc : dot (v i) (∑ j, g j • v j) = g i := by
      simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ j, ∑ l, v i l * (g j * v j l) = g j * dot (v i) (v j) := by
        intro j
        simp only [dot, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      simp [hterm, hv]
    linarith
  simpa using hli.fintype_card_le_finrank

private lemma dot_flagRem_eq_zero {d k : ℕ} {v : Fin k → Fin d → ℝ}
    (hv : ∀ i j, dot (v i) (v j) = if i = j then 1 else 0) (y : Fin d → ℝ) (i : Fin k) :
    dot (v i) (flagRem v y) = 0 := by
  have hsub : dot (v i) (flagRem v y) =
      dot (v i) y - ∑ j, dot y (v j) * dot (v i) (v j) := by
    simp only [dot, flagRem, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hsub]
  simp [hv, dot_comm]

private lemma dot_flagRem_of_orth {d k : ℕ} {v : Fin k → Fin d → ℝ} {w : Fin d → ℝ}
    (hw : ∀ i, dot (v i) w = 0) (y : Fin d → ℝ) :
    dot (flagRem v y) w = dot y w := by
  have hsub : dot (flagRem v y) w = dot y w - ∑ i, dot y (v i) * dot (v i) w := by
    calc
      dot (flagRem v y) w
          = ∑ l, (y l * w l - (∑ i, dot y (v i) * v i l) * w l) := by
            simp only [dot, flagRem, sub_mul]
      _ = dot y w - ∑ l, ∑ i, dot y (v i) * (v i l * w l) := by
            rw [Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = dot y w - ∑ i, dot y (v i) * dot (v i) w := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => by
              rw [← Finset.mul_sum]
              rfl
  rw [hsub]
  simp [hw]

private lemma flagRem_snoc {d k : ℕ} {v : Fin k → Fin d → ℝ} {w : Fin d → ℝ}
    (hw : ∀ i, dot (v i) w = 0) (y : Fin d → ℝ) :
    flagRem (snocVec v w) y = flagRem v y - dot (flagRem v y) w • w := by
  ext l
  simp only [flagRem, snocVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, dot_flagRem_of_orth hw]
  ring

private lemma orthonormal_snoc {d k : ℕ} {v : Fin k → Fin d → ℝ} {w : Fin d → ℝ}
    (hv : ∀ i j, dot (v i) (v j) = if i = j then 1 else 0)
    (hw1 : dot w w = 1) (hw0 : ∀ i, dot (v i) w = 0) :
    ∀ i j : Fin (k + 1), dot (snocVec v w i) (snocVec v w j) = if i = j then 1 else 0 := by
  intro i j
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [snocVec, hw1]
    · simp [snocVec, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne']
      rw [dot_comm, hw0]
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [snocVec, Fin.snoc_last, Fin.snoc_castSucc, hw0, (Fin.castSucc_lt_last i').ne]
    · simp [snocVec, Fin.snoc_castSucc, hv]

private lemma extract_flag {d : ℕ} (x : ℕ → Fin d → ℝ) :
    ∀ (m k : ℕ), k + m = d →
    ∀ (v : Fin k → Fin d → ℝ) (u : ℕ → ℕ),
      (∀ i j, dot (v i) (v j) = if i = j then 1 else 0) →
      StrictMono u →
      (∀ i, Tendsto (fun r => dot (x (u r)) (v i)) atTop atTop) →
      (∀ i j : Fin k, i.val + 1 = j.val →
        Tendsto (fun r => dot (x (u r)) (v j) / dot (x (u r)) (v i)) atTop (𝓝 0)) →
      (∀ i : Fin k, i.val + 1 = k →
        Tendsto (fun r => eucNorm (flagRem v (x (u r))) / dot (x (u r)) (v i)) atTop (𝓝 0)) →
      ∃ (k' : ℕ) (v' : Fin k' → Fin d → ℝ) (c : Fin d → ℝ) (u' : ℕ → ℕ),
        k' ≤ d ∧
        StrictMono u' ∧
        (∀ i j, dot (v' i) (v' j) = if i = j then 1 else 0) ∧
        (∀ i, dot (v' i) c = 0) ∧
        Tendsto (fun r => flagRem v' (x (u' r))) atTop (𝓝 c) ∧
        (∀ i, Tendsto (fun r => dot (x (u' r)) (v' i)) atTop atTop) ∧
        (∀ i j : Fin k', i.val + 1 = j.val →
          Tendsto (fun r => dot (x (u' r)) (v' j) / dot (x (u' r)) (v' i)) atTop (𝓝 0)) := by
  intro m
  induction m with
  | zero =>
    intro k hkd v u hv hu htop hrat _
    have hres0 : ∀ r, flagRem v (x (u r)) = 0 := by
      intro r
      by_contra hne
      have hpos : 0 < dot (flagRem v (x (u r))) (flagRem v (x (u r))) := by
        rcases lt_or_eq_of_le (dot_self_nonneg (flagRem v (x (u r)))) with hlt | heq
        · exact hlt
        · exfalso
          apply hne
          ext l
          have hsq : flagRem v (x (u r)) l * flagRem v (x (u r)) l = 0 := by
            have hle : flagRem v (x (u r)) l * flagRem v (x (u r)) l ≤
                dot (flagRem v (x (u r))) (flagRem v (x (u r))) :=
              Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg _)
                (Finset.mem_univ l)
            linarith [mul_self_nonneg (flagRem v (x (u r)) l)]
          exact mul_self_eq_zero.mp hsq
      have hnpos : 0 < eucNorm (flagRem v (x (u r))) := Real.sqrt_pos.mpr hpos
      let w : Fin d → ℝ := (eucNorm (flagRem v (x (u r))))⁻¹ • flagRem v (x (u r))
      have hw1 : dot w w = 1 := by
        dsimp [w]
        rw [dot_smul_left, dot_smul_right, ← eucNorm_sq]
        field_simp [hnpos.ne']
      have hw0 : ∀ i, dot (v i) w = 0 := by
        intro i
        dsimp [w]
        rw [dot_smul_right, dot_flagRem_eq_zero hv, mul_zero]
      have hle := orthonormal_le_dim (orthonormal_snoc hv hw1 hw0)
      omega
    refine ⟨k, v, 0, u, by omega, hu, hv, fun i => dot_zero_right _, ?_, htop, hrat⟩
    simpa only [hres0] using tendsto_const_nhds
  | succ m ih =>
    intro k hkd v u hv hu htop hrat hlast
    by_cases hinf : Tendsto (fun r => eucNorm (flagRem v (x (u r)))) atTop atTop
    · obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hinf.eventually (eventually_ge_atTop (1 : ℝ)))
      let α : ℕ → ℝ := fun r => eucNorm (flagRem v (x (u (r + N0))))
      let wseq : ℕ → Fin d → ℝ := fun r => (α r)⁻¹ • flagRem v (x (u (r + N0)))
      have hαge : ∀ r, 1 ≤ α r := fun r => hN0 (r + N0) (Nat.le_add_left N0 r)
      have hαpos : ∀ r, 0 < α r := fun r => lt_of_lt_of_le zero_lt_one (hαge r)
      have hw_dot : ∀ r, dot (wseq r) (wseq r) = 1 := by
        intro r
        dsimp [wseq]
        rw [dot_smul_left, dot_smul_right]
        have hsq : α r ^ 2 = dot (flagRem v (x (u (r + N0)))) (flagRem v (x (u (r + N0)))) :=
          eucNorm_sq _
        rw [← hsq]
        field_simp [(hαpos r).ne']
      have hw_ball : ∀ r, wseq r ∈ Metric.closedBall (0 : Fin d → ℝ) 1 := by
        intro r
        apply mem_closedBall_of_eucNorm_le
        simp [eucNorm, hw_dot r]
      obtain ⟨vnew, _, ψ, hψ, hψlim⟩ :=
        (isCompact_closedBall (0 : Fin d → ℝ) 1).tendsto_subseq hw_ball
      have hvnew1 : dot vnew vnew = 1 := by
        have hlim : Tendsto (fun r => dot (wseq (ψ r)) (wseq (ψ r))) atTop (𝓝 (dot vnew vnew)) :=
          continuous_dot_self.continuousAt.tendsto.comp hψlim
        have hconst : Tendsto (fun r => dot (wseq (ψ r)) (wseq (ψ r))) atTop (𝓝 (1 : ℝ)) := by
          simpa only [hw_dot] using tendsto_const_nhds
        exact tendsto_nhds_unique hlim hconst
      have hvnew0 : ∀ i, dot (v i) vnew = 0 := by
        intro i
        have hlim : Tendsto (fun r => dot (v i) (wseq (ψ r))) atTop (𝓝 (dot (v i) vnew)) :=
          (continuous_dot_right (v i)).continuousAt.tendsto.comp hψlim
        have hzero : ∀ r, dot (v i) (wseq (ψ r)) = 0 := by
          intro r
          dsimp [wseq]
          rw [dot_smul_right, dot_flagRem_eq_zero hv, mul_zero]
        have hconst : Tendsto (fun r => dot (v i) (wseq (ψ r))) atTop (𝓝 (0 : ℝ)) := by
          simpa only [hzero] using tendsto_const_nhds
        exact tendsto_nhds_unique hlim hconst
      let v' : Fin (k + 1) → Fin d → ℝ := snocVec v vnew
      let shift : ℕ → ℕ := fun r => ψ r + N0
      have hshift : StrictMono shift := fun a b hab => Nat.add_lt_add_right (hψ hab) N0
      let u' : ℕ → ℕ := u ∘ shift
      have hu' : StrictMono u' := hu.comp hshift
      have hv' : ∀ i j, dot (v' i) (v' j) = if i = j then 1 else 0 :=
        orthonormal_snoc hv hvnew1 hvnew0
      have hαlim : Tendsto (fun r => α (ψ r)) atTop atTop := hinf.comp hshift.tendsto_atTop
      let q : ℕ → ℝ := fun r => dot (wseq (ψ r)) vnew
      have hqlim : Tendsto q atTop (𝓝 1) := by
        have h := (continuous_dot_right vnew).continuousAt.tendsto.comp hψlim
        rw [hvnew1] at h
        exact h.congr fun r => dot_comm _ _
      have hlast_eq : ∀ r, dot (x (u' r)) (v' (Fin.last k)) = q r * α (ψ r) := by
        intro r
        have hvl : v' (Fin.last k) = vnew := Fin.snoc_last _ _
        rw [hvl]
        dsimp [q, wseq, u', shift]
        rw [dot_smul_left, ← dot_flagRem_of_orth hvnew0]
        field_simp [(hαpos (ψ r)).ne']
      have htop' : ∀ i : Fin (k + 1), Tendsto (fun r => dot (x (u' r)) (v' i)) atTop atTop := by
        intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · have hmul : Tendsto (fun r => q r * α (ψ r)) atTop atTop :=
            Filter.Tendsto.pos_mul_atTop zero_lt_one hqlim hαlim
          simpa only [hlast_eq] using hmul
        · simpa only [v', u', snocVec, Fin.snoc_castSucc, Function.comp_def] using
            (htop i').comp hshift.tendsto_atTop
      have hrat' : ∀ i j : Fin (k + 1), i.val + 1 = j.val →
          Tendsto (fun r => dot (x (u' r)) (v' j) / dot (x (u' r)) (v' i)) atTop (𝓝 0) := by
        intro i j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij; exfalso; simp at hij
          · intro hij
            have hik : i'.val + 1 = k := by simpa using hij
            have h1 : Tendsto (fun r => eucNorm (flagRem v (x (u (shift r)))) /
                dot (x (u (shift r))) (v i')) atTop (𝓝 0) :=
              (hlast i' hik).comp hshift.tendsto_atTop
            have h2 : Tendsto (fun r => q r * (α (ψ r) / dot (x (u (shift r))) (v i')))
                atTop (𝓝 (1 * 0)) := hqlim.mul h1
            rw [mul_zero] at h2
            refine h2.congr fun r => ?_
            simp only [v', u', snocVec, Function.comp_apply, Fin.snoc_castSucc]
            rw [show dot (x (u (shift r))) (Fin.snoc (α := fun _ => Fin d → ℝ) v vnew (Fin.last k)) =
                q r * α (ψ r) from hlast_eq r]
            ring
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij; exfalso; have := j'.isLt; simp at hij; omega
          · intro hij
            have hij' : i'.val + 1 = j'.val := by simpa using hij
            simpa only [v', u', snocVec, Fin.snoc_castSucc, Function.comp_def] using
              (hrat i' j' hij').comp hshift.tendsto_atTop
      have hlast' : ∀ i : Fin (k + 1), i.val + 1 = k + 1 →
          Tendsto (fun r => eucNorm (flagRem v' (x (u' r))) / dot (x (u' r)) (v' i))
            atTop (𝓝 0) := by
        intro i hi
        have hilast : i = Fin.last k := Fin.ext (by simpa using hi)
        subst hilast
        have hscaled_lim : Tendsto (fun r => wseq (ψ r) - q r • vnew) atTop (𝓝 0) := by
          have h := hψlim.sub (hqlim.smul (tendsto_const_nhds (x := vnew)))
          simpa [Function.comp_def] using h
        have hscaled_eq : ∀ r, (α (ψ r))⁻¹ • flagRem v' (x (u' r)) =
            wseq (ψ r) - q r • vnew := by
          intro r
          have hres := flagRem_snoc hvnew0 (x (u' r))
          change (α (ψ r))⁻¹ • flagRem (snocVec v vnew) (x (u' r)) = _
          rw [hres, smul_sub, smul_smul]
          congr 1
          dsimp [q, wseq, u', shift]
          rw [dot_smul_left]
        have hnorm_lim : Tendsto (fun r => eucNorm (flagRem v' (x (u' r))) / α (ψ r))
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun r => eucNorm (wseq (ψ r) - q r • vnew)) atTop (𝓝 0) := by
            simpa only [eucNorm_zero, Function.comp_def] using
              continuous_eucNorm.continuousAt.tendsto.comp hscaled_lim
          refine h1.congr fun r => ?_
          rw [← hscaled_eq r, eucNorm_smul (inv_nonneg.mpr (hαpos (ψ r)).le), inv_mul_eq_div]
        have hdiv : Tendsto (fun r => (eucNorm (flagRem v' (x (u' r))) / α (ψ r)) / q r)
            atTop (𝓝 (0 / 1)) := hnorm_lim.div hqlim one_ne_zero
        rw [zero_div] at hdiv
        have hqpos : ∀ᶠ r in atTop, (0 : ℝ) < q r :=
          hqlim.eventually (eventually_gt_nhds zero_lt_one)
        refine hdiv.congr' ?_
        filter_upwards [hqpos] with r hr
        rw [hlast_eq r]
        field_simp [(hαpos (ψ r)).ne', hr.ne']
      exact ih (k + 1) (by omega) v' u' hv' hu' htop' hrat' hlast'
    · rw [Filter.tendsto_atTop] at hinf
      push Not at hinf
      obtain ⟨M, hM⟩ := hinf
      have hfreq : ∃ᶠ r in atTop, eucNorm (flagRem v (x (u r))) < M := by
        simpa only [Filter.Frequently, not_lt] using hM
      obtain ⟨ψ, hψ, hψM⟩ := Filter.extraction_of_frequently_atTop hfreq
      have hball : ∀ r, flagRem v (x (u (ψ r))) ∈ Metric.closedBall (0 : Fin d → ℝ) M :=
        fun r => mem_closedBall_of_eucNorm_le (hψM r).le
      obtain ⟨c, _, σ, hσ, hσlim⟩ :=
        (isCompact_closedBall (0 : Fin d → ℝ) M).tendsto_subseq hball
      let u' : ℕ → ℕ := u ∘ ψ ∘ σ
      have hu' : StrictMono u' := hu.comp (hψ.comp hσ)
      have hcomp_tend : Tendsto (ψ ∘ σ) atTop atTop := (hψ.comp hσ).tendsto_atTop
      have hc0 : ∀ i, dot (v i) c = 0 := by
        intro i
        have hlim : Tendsto (fun r => dot (v i) (flagRem v (x (u' r)))) atTop (𝓝 (dot (v i) c)) :=
          (continuous_dot_right (v i)).continuousAt.tendsto.comp hσlim
        have hconst : Tendsto (fun r => dot (v i) (flagRem v (x (u' r)))) atTop (𝓝 (0 : ℝ)) := by
          simpa only [dot_flagRem_eq_zero hv] using tendsto_const_nhds
        exact tendsto_nhds_unique hlim hconst
      refine ⟨k, v, c, u', by omega, hu', hv, hc0, hσlim, ?_, ?_⟩
      · intro i
        exact (htop i).comp hcomp_tend
      · intro i j hij
        exact (hrat i j hij).comp hcomp_tend

theorem OMA.solution : OMA.R_mo_53609_R1.H4 := by
  intro input x hx
  obtain ⟨k, v, c, u, hk, hu, hortho, hperp, hres, htop, hrat⟩ :=
    extract_flag x input.1 0 (Nat.zero_add input.1) Fin.elim0 id
      (fun i => Fin.elim0 i) strictMono_id
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  refine ⟨k, v, c, hk, hortho, hperp, ?_, u, hu, ?_⟩
  · intro T hT
    have hTpos : 0 < T := by linarith
    have hsq_pos : 0 < (1 / T) ^ 2 := by positivity
    have hnear : ∀ᶠ r in atTop,
        (∑ l, (flagRem v (x (u r)) l - c l) ^ 2) < (1 / T) ^ 2 := by
      have hcont : Continuous (fun z : Fin input.1 → ℝ => ∑ l, (z l - c l) ^ 2) := by
        fun_prop
      have hlim : Tendsto (fun r => ∑ l, (flagRem v (x (u r)) l - c l) ^ 2) atTop (𝓝 0) := by
        simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp hres
      exact hlim.eventually (eventually_lt_nhds hsq_pos)
    have hgt : ∀ᶠ r in atTop, ∀ i : Fin k, T < dot (x (u r)) (v i) :=
      Filter.eventually_all.2 fun i => (htop i).eventually (eventually_gt_atTop T)
    have hgap : ∀ᶠ r in atTop, ∀ i j : Fin k, i.val + 1 = j.val →
        T * dot (x (u r)) (v j) < dot (x (u r)) (v i) := by
      refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
      by_cases hij : i.val + 1 = j.val
      · have h1 : ∀ᶠ r in atTop,
            dot (x (u r)) (v j) / dot (x (u r)) (v i) < 1 / T :=
          (hrat i j hij).eventually (eventually_lt_nhds (div_pos one_pos hTpos))
        have h2 : ∀ᶠ r in atTop, 0 < dot (x (u r)) (v i) :=
          (htop i).eventually (eventually_gt_atTop 0)
        filter_upwards [h1, h2] with r hr1 hr2 _
        have hmul := (div_lt_iff₀ hr2).1 hr1
        have hmul' : T * dot (x (u r)) (v j) < T * (1 / T * dot (x (u r)) (v i)) :=
          mul_lt_mul_of_pos_left hmul hTpos
        have hcancel : T * (1 / T * dot (x (u r)) (v i)) = dot (x (u r)) (v i) := by
          field_simp [hTpos.ne']
        linarith
      · exact Eventually.of_forall fun _ h => (hij h).elim
    obtain ⟨r, hrnear, hrgt, hrgap⟩ := (hnear.and (hgt.and hgap)).exists
    refine ⟨x (u r), fun i => dot (x (u r)) (v i), hx (u r), ?_, hrgt, hrgap⟩
    convert hrnear using 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [flagRem]
    ring
  · intro l hl
    have hcont : Continuous (fun z : Fin input.1 → ℝ => ∑ j, (l j : ℝ) * z j) := by
      fun_prop
    have hlim : Tendsto (fun r => ∑ j, (l j : ℝ) * flagRem v (x (u r)) j) atTop
        (𝓝 (∑ j, (l j : ℝ) * c j)) :=
      hcont.continuousAt.tendsto.comp hres
    refine hlim.congr fun r => ?_
    have heq : (∑ j, (l j : ℝ) * flagRem v (x (u r)) j) =
        (∑ j, (l j : ℝ) * x (u r) j) -
          ∑ i, dot (x (u r)) (v i) * (∑ j, (l j : ℝ) * v i j) := by
      simp only [flagRem, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    simp [hl]
