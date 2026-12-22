import OMAStatements.S_mo_160065
import Mathlib

-- Problem: mo-160065
-- Upstream: https://mathoverflow.net/questions/160065
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_160065
open Polynomial Filter Topology OMA.S_mo_160065

lemma descent (x y z : ℤ) (h : x^4 + y^4 = 3*z^4) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  induction heq : z.natAbs using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    by_cases hz : z = 0
    · subst z
      norm_num at h
      have hx : x^4 = 0 := by nlinarith [sq_nonneg (x^2), sq_nonneg (y^2)]
      have hy : y^4 = 0 := by linarith
      exact ⟨eq_zero_of_pow_eq_zero hx, eq_zero_of_pow_eq_zero hy, rfl⟩
    have test : ∀ a b c : ZMod 4, a^4 + b^4 = 3*c^4 →
        2*a = 0 ∧ 2*b = 0 ∧ 2*c = 0 := by decide
    have div (a : ℤ) (ha : 2*(a : ZMod 4) = 0) : (2 : ℤ) ∣ a := by
      have hd : (4 : ℤ) ∣ 2*a := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
        simpa using ha
      omega
    obtain ⟨ha,hb,hc⟩ := test x y z (by simpa using congrArg (fun t : ℤ => (t : ZMod 4)) h)
    obtain ⟨a,rfl⟩ := div x ha
    obtain ⟨b,rfl⟩ := div y hb
    obtain ⟨c,rfl⟩ := div z hc
    have hn : c.natAbs < n := by
      rw [Int.natAbs_mul] at heq
      norm_num at heq
      omega
    obtain ⟨ha',hb',hc'⟩ := ih _ hn a b c (by linarith) rfl
    simp [ha',hb',hc']

lemma cross {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h : f a * f b < 0) : ∃ t ∈ Set.Ioo a b, f t = 0 := by
  rcases mul_neg_iff.mp h with h | h
  · exact intermediate_value_Ioo' hab hf.continuousOn (show 0 ∈ Set.Ioo (f b) (f a) from ⟨h.2,h.1⟩)
  · exact intermediate_value_Ioo hab hf.continuousOn (show 0 ∈ Set.Ioo (f a) (f b) from h)

lemma quartic :
    let P : Polynomial ℚ := C 2 * X ^ 4 - C 4 * X ^ 2 + 1
    P.natDegree = 4 ∧ HasAllRealRoots P ∧
      ∀ α : ℝ, (P.map (algebraMap ℚ ℝ)).eval α = 0 →
        α ^ 4 + (2 * α ^ 3 - 3 * α) ^ 4 = 3 := by
  intro P
  have hd : P.natDegree = 4 := by
    unfold P
    compute_degree!
  have ev (t : ℝ) : (P.map (algebraMap ℚ ℝ)).eval t = 2*t^4 - 4*t^2 + 1 := by
    simp [P]
  refine ⟨hd, ?_, ?_⟩
  · unfold HasAllRealRoots
    rw [hd]
    let f := fun t : ℝ => 2*t^4 - 4*t^2 + 1
    have hf : Continuous f := by unfold f; fun_prop
    obtain ⟨a,ha,ea⟩ := cross hf (show (-2 : ℝ) ≤ -1 by norm_num) (by norm_num [f])
    obtain ⟨b,hb,eb⟩ := cross hf (show (-1 : ℝ) ≤ 0 by norm_num) (by norm_num [f])
    obtain ⟨c,hc,ec⟩ := cross hf (show (0 : ℝ) ≤ 1 by norm_num) (by norm_num [f])
    obtain ⟨d,hd',ed⟩ := cross hf (show (1 : ℝ) ≤ 2 by norm_num) (by norm_num [f])
    refine ⟨![a,b,c,d], Fin.strictMono_iff_lt_succ.mpr ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ha.2.trans hb.1
      · exact hb.2.trans hc.1
      · exact hc.2.trans hd'.1
    · intro i
      rw [ev]
      fin_cases i
      · exact ea
      · exact eb
      · exact ec
      · exact ed
  · intro t ht
    rw [ev] at ht
    have e : (2*t^3 - 3*t)^2 = 2-t^2 := by
      linear_combination (2*t^2-2)*ht
    rw [show (2*t^3-3*t)^4 = ((2*t^3-3*t)^2)^2 by ring, e]
    linarith

lemma small {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {x : ℝ}
    (h : f x < g x) : ∀ᶠ t in 𝓝 x, f t < g t :=
  (isOpen_lt hf hg).mem_nhds h

lemma signChange {p : Polynomial ℝ} (hp : p ≠ 0) {n : ℕ} (hd : p.natDegree = n)
    (u : Fin n → ℝ) (hu : StrictMono u) (he : ∀ i, p.eval (u i) = 0) (i : Fin n) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p.eval (u i - t) * p.eval (u i + t) < 0 := by
  classical
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot (u i) from he i)
  have hn : q ≠ 0 := by intro h; simp [hq,h] at hp
  have hi : q.eval (u i) ≠ 0 := by
    intro h
    have sub : (Finset.univ.image u).val ⊆ q.roots := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
      apply (mem_roots hn).mpr
      by_cases hj : j = i
      · subst j; exact h
      have e := he j
      rw [hq, eval_mul, eval_sub, eval_X, eval_C] at e
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (hu.injective.ne hj))
    have hc := card_le_degree_of_subset_roots sub
    rw [Finset.card_image_of_injective _ hu.injective, Finset.card_univ, Fintype.card_fin] at hc
    rw [hq, natDegree_mul (X_sub_C_ne_zero _) hn, natDegree_X_sub_C] at hd
    omega
  have pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < q.eval (u i - t) * q.eval (u i + t) := by
    apply small continuous_const
    · exact (q.continuous.comp (continuous_const.sub continuous_id)).mul
        (q.continuous.comp (continuous_const.add continuous_id))
    · simpa using mul_self_pos.mpr hi
  filter_upwards [pos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  rw [hq, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C]
  have hneg := mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos ht')) ht
  linarith only [hneg]

lemma contSlice (F : Polynomial (Polynomial ℚ)) (y : ℝ) :
    Continuous fun x => (realSlice F x).eval y := by
  induction F using Polynomial.induction_on with
  | C a => simpa [realSlice] using (a.map (algebraMap ℚ ℝ)).continuous
  | add p q hp hq => simp [realSlice]; exact hp.add hq
  | monomial n a _ =>
    simp only [realSlice, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, eval_mul, eval_C, eval_pow, eval_X]
    exact (a.map (algebraMap ℚ ℝ)).continuous.mul
      (continuous_const (y := y^(n+1)))

lemma castEval (f : Polynomial ℚ) (r : ℚ) :
    (f.map (algebraMap ℚ ℝ)).eval (r : ℝ) = (↑(f.eval r) : ℝ) := by
  rw [eval_map]
  exact eval₂_at_apply (algebraMap ℚ ℝ) r

lemma stable (F : Polynomial (Polynomial ℚ)) (hm : F.Monic) (x : ℝ)
    (u : Fin F.natDegree → ℝ) (hu : StrictMono u)
    (he : ∀ i, (realSlice F x).eval (u i) = 0) :
    ∀ᶠ y in 𝓝 x, ∃ v : Fin F.natDegree → ℝ, StrictMono v ∧
      ∀ i, (realSlice F y).eval (v i) = 0 := by
  have sep : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, i < j → u i + t < u j - t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · have e : ∀ᶠ t in 𝓝 (0 : ℝ), u i + t < u j - t :=
        small (continuous_const.add continuous_id) (continuous_const.sub continuous_id)
          (by simpa using hu h)
      exact (e.filter_mono nhdsWithin_le_nhds).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have hp : (realSlice F x).Monic := hm.map _
  have hd : (realSlice F x).natDegree = F.natDegree := hm.natDegree_map _
  obtain ⟨t,ht,hs,hc⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (sep.and (eventually_all.mpr (signChange hp.ne_zero hd u hu he)))).exists
  have near : ∀ᶠ y in 𝓝 x, ∀ i,
      (realSlice F y).eval (u i - t) * (realSlice F y).eval (u i + t) < 0 :=
    eventually_all.mpr fun i => small ((contSlice F _).mul (contSlice F _)) continuous_const (hc i)
  filter_upwards [near] with y hy
  choose v hv hv' using fun i => cross (realSlice F y).continuous
    (show u i - t ≤ u i + t by linarith) (hy i)
  exact ⟨v, fun i j h => (hv i).2.trans ((hs i j h).trans (hv j).1), hv'⟩

end OMA.Aux_mo_160065

open OMA.Aux_mo_160065 OMA.S_mo_160065 Polynomial Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_160065.main := by
  refine ⟨⟨descent, quartic⟩, ?_, ?_⟩
  · intro f x hx
    obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
      (small continuous_const (f.map (algebraMap ℚ ℝ)).continuous hx)
    refine ⟨δ,hδ, fun r hr => ?_⟩
    have h := hd (y := (r : ℝ)) (by rwa [Real.dist_eq])
    change 0 < (f.map (algebraMap ℚ ℝ)).eval (r : ℝ) at h
    rw [castEval] at h
    unfold HasAllRealRoots
    rw [natDegree_X_pow_sub_C]
    let a := Real.sqrt ↑(f.eval r)
    have ha : 0 < a := Real.sqrt_pos.mpr h
    have hs : a^2 = ↑(f.eval r) := Real.sq_sqrt h.le
    refine ⟨![-a,a], Fin.strictMono_iff_lt_succ.mpr ?_, ?_⟩
    · intro i
      fin_cases i
      exact neg_lt_self ha
    · intro i
      fin_cases i <;> simp [hs]
  · rintro F hm _ x ⟨u,hu,he⟩
    obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (stable F hm x u hu he)
    refine ⟨δ,hδ, fun r hr => ?_⟩
    have deg : (ratSlice F r).natDegree = F.natDegree := hm.natDegree_map _
    refine ⟨deg, ?_⟩
    have eq : (ratSlice F r).map (algebraMap ℚ ℝ) = realSlice F r := by
      unfold ratSlice realSlice
      rw [Polynomial.map_map]
      congr 1
      apply RingHom.ext
      intro p
      exact (castEval p r).symm
    unfold HasAllRealRoots
    rw [deg, eq]
    exact hd (by rwa [Real.dist_eq])
