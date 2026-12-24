import OMAStatements.S_mo_486040
import Mathlib

namespace MO486040

open OMA.S_mo_486040 Set

variable {X : Type*} [MetricSpace X]

def scons (b : Bool) (s : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | j + 1 => s j

lemma scons_const (b : Bool) : scons b (fun _ => b) = fun _ => b := by
  funext i; cases i <;> rfl

lemma scons_head_tail (s : ℕ → Bool) : scons (s 0) (fun i => s (i + 1)) = s := by
  funext i; cases i <;> rfl

noncomputable def geoR (geo : X → X → unitInterval → X) (x y : X) (t : ℝ) : X :=
  geo x y (projIcc 0 1 zero_le_one t)

section geo
variable {geo : X → X → unitInterval → X} (hg : ∀ x y, IsConstantSpeedGeodesic x y (geo x y))
include hg

lemma geoR_zero (x y : X) : geoR geo x y 0 = x := by
  unfold geoR
  rw [show projIcc (0:ℝ) 1 zero_le_one 0 = (0 : unitInterval) from Subtype.ext (by simp)]
  exact (hg x y).1

lemma geoR_one (x y : X) : geoR geo x y 1 = y := by
  unfold geoR
  rw [show projIcc (0:ℝ) 1 zero_le_one 1 = (1 : unitInterval) from Subtype.ext (by simp)]
  exact (hg x y).2.1

lemma geo_cont (x y : X) : Continuous (geo x y) := by
  apply LipschitzWith.continuous (K := Real.toNNReal (dist x y))
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [(hg x y).2.2 s t, Real.coe_toNNReal _ dist_nonneg, mul_comm]

lemma geoR_cont (x y : X) : Continuous (geoR geo x y) :=
  (geo_cont hg x y).comp continuous_projIcc

lemma geoR_close (x y : X) (t : ℝ) : dist (geoR geo x y t) x ≤ dist x y := by
  unfold geoR
  have h := (hg x y).2.2 (projIcc 0 1 zero_le_one t) 0
  rw [(hg x y).1] at h
  rw [h]
  have : dist (projIcc (0:ℝ) 1 zero_le_one t) (0 : unitInterval) ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have h1 := (projIcc (0:ℝ) 1 zero_le_one t).2
    simp only [Set.mem_Icc] at h1
    simp only [Set.Icc.coe_zero, sub_zero]
    rw [abs_of_nonneg h1.1]; exact h1.2
  calc _ ≤ 1 * dist x y := mul_le_mul_of_nonneg_right this dist_nonneg
    _ = _ := one_mul _

end geo

lemma glue_cont {A M C : ℝ → X} (hA : Continuous A) (hM : Continuous M) (hC : Continuous C)
    (h1 : A 1 = M 0) (h2 : M 1 = C 0) :
    Continuous (fun t : ℝ => if t ≤ 1/3 then A (3 * t) else
      if t ≤ 2/3 then M (3 * t - 1) else C (3 * t - 2)) := by
  apply Continuous.if_le (hA.comp (continuous_const.mul continuous_id))
  · apply Continuous.if_le (hM.comp ((continuous_const.mul continuous_id).sub continuous_const))
      (hC.comp ((continuous_const.mul continuous_id).sub continuous_const)) continuous_id
      continuous_const
    intro x hx; have hx' : x = 2/3 := hx; subst hx'; norm_num [h2]
  · exact continuous_id
  · exact continuous_const
  · intro x hx; have hx' : x = 1/3 := hx; subst hx'; norm_num [h1]

noncomputable def Phi (geo : X → X → unitInterval → X) : ℕ → ((ℕ → Bool) → X) → ℝ → X
  | 0, f, t => geoR geo (f fun _ => false) (f fun _ => true) t
  | n + 1, f, t => if t ≤ 1/3 then Phi geo n (fun s => f (scons false s)) (3 * t)
      else if t ≤ 2/3 then
        geoR geo (f (scons false fun _ => true)) (f (scons true fun _ => false)) (3 * t - 1)
      else Phi geo n (fun s => f (scons true s)) (3 * t - 2)

section phi
variable {geo : X → X → unitInterval → X} (hg : ∀ x y, IsConstantSpeedGeodesic x y (geo x y))
include hg

lemma Phi_zero_pt : ∀ (n : ℕ) (f : (ℕ → Bool) → X), Phi geo n f 0 = f (fun _ => false)
  | 0, f => geoR_zero hg _ _
  | n + 1, f => by
      simp only [Phi]; rw [if_pos (by norm_num), mul_zero, Phi_zero_pt n, scons_const]

lemma Phi_one_pt : ∀ (n : ℕ) (f : (ℕ → Bool) → X), Phi geo n f 1 = f (fun _ => true)
  | 0, f => geoR_one hg _ _
  | n + 1, f => by
      simp only [Phi]; rw [if_neg (by norm_num), if_neg (by norm_num),
        show (3:ℝ) * 1 - 2 = 1 by norm_num, Phi_one_pt n, scons_const]

lemma Phi_cont : ∀ (n : ℕ) (f : (ℕ → Bool) → X), Continuous (Phi geo n f)
  | 0, f => geoR_cont hg _ _
  | n + 1, f => by
      have := glue_cont (Phi_cont n (fun s => f (scons false s))) (geoR_cont hg
        (f (scons false fun _ => true)) (f (scons true fun _ => false)))
        (Phi_cont n (fun s => f (scons true s)))
        (by rw [Phi_one_pt hg, geoR_zero hg]) (by rw [Phi_zero_pt hg, geoR_one hg])
      convert this using 1
      funext t; rfl

lemma Phi_right (n : ℕ) (f : (ℕ → Bool) → X) (t : ℝ) (ht : 2/3 ≤ t) :
    Phi geo (n + 1) f t = Phi geo n (fun s => f (scons true s)) (3 * t - 2) := by
  simp only [Phi]
  rw [if_neg (by linarith)]
  rcases ht.lt_or_eq with h | h
  · rw [if_neg (by linarith)]
  · subst h; rw [if_pos le_rfl, show (3:ℝ) * (2/3) - 1 = 1 by norm_num,
      show (3:ℝ) * (2/3) - 2 = 0 by norm_num, geoR_one hg, Phi_zero_pt hg]

end phi


def P (f : (ℕ → Bool) → X) (N : ℕ) (ε : ℝ) : Prop :=
  ∀ s s' : ℕ → Bool, (∀ i < N, s i = s' i) → dist (f s) (f s') ≤ ε

lemma P_cons {f : (ℕ → Bool) → X} {N : ℕ} {ε : ℝ} (h : P f (N + 1) ε) (b : Bool) :
    P (fun s => f (scons b s)) N ε := by
  intro s s' hs; apply h; intro i hi
  cases i with
  | zero => rfl
  | succ j => exact hs j (by omega)

lemma P_zero {f : (ℕ → Bool) → X} {ε : ℝ} (h : P f 0 ε) (b : Bool) :
    P (fun s => f (scons b s)) 0 ε :=
  fun s s' _ => h _ _ (fun i hi => absurd hi (Nat.not_lt_zero i))

lemma P_nonneg {f : (ℕ → Bool) → X} {N : ℕ} {ε : ℝ} (h : P f N ε) : 0 ≤ ε :=
  dist_nonneg.trans (h (fun _ => false) (fun _ => false) (fun _ _ => rfl))

section lim
variable {geo : X → X → unitInterval → X} (hg : ∀ x y, IsConstantSpeedGeodesic x y (geo x y))
include hg

lemma near : ∀ (m : ℕ) (f : (ℕ → Bool) → X) (ε : ℝ), P f 0 ε → ∀ t,
    ∃ s, dist (Phi geo m f t) (f s) ≤ ε
  | 0, f, ε, h, t => ⟨fun _ => false, (geoR_close hg _ _ t).trans
      (h _ _ (fun i hi => absurd hi (Nat.not_lt_zero i)))⟩
  | m + 1, f, ε, h, t => by
      simp only [Phi]
      split_ifs
      · obtain ⟨s, hs⟩ := near m _ ε (P_zero h false) (3 * t)
        exact ⟨scons false s, hs⟩
      · exact ⟨scons false fun _ => true, (geoR_close hg _ _ _).trans
          (h _ _ (fun i hi => absurd hi (Nat.not_lt_zero i)))⟩
      · obtain ⟨s, hs⟩ := near m _ ε (P_zero h true) (3 * t - 2)
        exact ⟨scons true s, hs⟩

lemma cauchy : ∀ (n : ℕ) (f : (ℕ → Bool) → X) (ε : ℝ), P f n ε → ∀ m, n ≤ m → ∀ t,
    dist (Phi geo n f t) (Phi geo m f t) ≤ 3 * ε
  | 0, f, ε, h, m, _, t => by
      obtain ⟨s1, h1⟩ := near hg 0 f ε h t
      obtain ⟨s2, h2⟩ := near hg m f ε h t
      have h3 := h s1 s2 (fun i hi => absurd hi (Nat.not_lt_zero i))
      calc _ ≤ dist (Phi geo 0 f t) (f s1) + dist (f s1) (f s2) + dist (f s2) (Phi geo m f t) :=
            dist_triangle4 _ _ _ _
        _ ≤ ε + ε + ε := by rw [dist_comm (f s2)]; linarith
        _ = 3 * ε := by ring
  | n + 1, f, ε, h, m, hm, t => by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Phi]
      split_ifs
      · exact cauchy n _ ε (P_cons h false) m' (by omega) _
      · rw [dist_self]; have := P_nonneg h; linarith
      · exact cauchy n _ ε (P_cons h true) m' (by omega) _

lemma surj_approx : ∀ (n : ℕ) (f : (ℕ → Bool) → X) (ε : ℝ), P f n ε → ∀ s,
    ∃ t ∈ Icc (0:ℝ) 1, dist (Phi geo n f t) (f s) ≤ ε
  | 0, f, ε, h, s => ⟨0, ⟨le_rfl, zero_le_one⟩, by
      rw [Phi_zero_pt hg]; exact h _ _ (fun i hi => absurd hi (Nat.not_lt_zero i))⟩
  | n + 1, f, ε, h, s => by
      rw [← scons_head_tail s]
      cases hs0 : s 0
      · obtain ⟨t, ht, hd⟩ := surj_approx n _ ε (P_cons h false) (fun i => s (i + 1))
        refine ⟨t / 3, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        simp only [Phi]
        rw [if_pos (by linarith [ht.2]), show 3 * (t / 3) = t by ring]; exact hd
      · obtain ⟨t, ht, hd⟩ := surj_approx n _ ε (P_cons h true) (fun i => s (i + 1))
        refine ⟨(t + 2) / 3, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        rw [Phi_right hg n f _ (by linarith [ht.1]), show 3 * ((t + 2) / 3) - 2 = t by ring]
        exact hd

end lim

lemma unif {f : (ℕ → Bool) → X} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) : ∃ N, P f N ε := by
  have hu := CompactSpace.uniformContinuous_of_continuous hf
  have hm := hu (Metric.dist_mem_uniformity hε)
  rw [Filter.mem_map, Pi.uniformity, Filter.mem_iInf] at hm
  obtain ⟨I, hI, V, hV, hEq⟩ := hm
  obtain ⟨N, hN⟩ : ∃ N, ∀ i ∈ I, i < N :=
    ⟨hI.toFinset.sup id + 1, fun i hi =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (hI.mem_toFinset.mpr hi))⟩
  refine ⟨N, fun s s' hss => ?_⟩
  have : (s, s') ∈ ⋂ i, V i := by
    rw [Set.mem_iInter]; intro i
    obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp (hV i)
    apply hts
    show (s i.1, s' i.1) ∈ t
    rw [hss i.1 (hN i.1 i.2)]
    exact refl_mem_uniformity ht
  rw [← hEq] at this
  exact le_of_lt this

theorem exists_surj [CompactSpace X] [Nonempty X] {geo : X → X → unitInterval → X}
    (hg : ∀ x y, IsConstantSpeedGeodesic x y (geo x y)) :
    ∃ F : C(unitInterval, X), Function.Surjective F := by
  obtain ⟨f, hfc, hfs⟩ := exists_nat_bool_continuous_surjective_of_compact X
  let Φc : ℕ → C(unitInterval, X) := fun n =>
    ⟨fun t => Phi geo n f t, (Phi_cont hg n f).comp continuous_subtype_val⟩
  have hcs : CauchySeq Φc := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := unif hfc (ε := ε / 4) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have : dist (Φc n) (Φc N) ≤ 3 * (ε / 4) := by
      rw [ContinuousMap.dist_le (by positivity)]
      intro t; rw [dist_comm]; exact cauchy hg N f _ hN n hn t
    linarith
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨F, ?_⟩
  have hclose : ∀ N ε, P f N ε → ∀ t : unitInterval, dist (F t) (Phi geo N f t) ≤ 3 * ε := by
    intro N ε hN t
    have h1 : dist F (Φc N) ≤ 3 * ε := by
      apply le_of_tendsto (hF.dist tendsto_const_nhds)
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      rw [ContinuousMap.dist_le (by have := P_nonneg hN; linarith)]
      intro t; rw [dist_comm]; exact cauchy hg N f ε hN n hn t
    exact (ContinuousMap.dist_apply_le_dist t).trans h1
  intro x
  obtain ⟨s, rfl⟩ := hfs x
  have hcl : IsClosed (Set.range F) := (isCompact_range F.continuous).isClosed
  have : f s ∈ closure (Set.range F) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := unif hfc (ε := ε / 5) (by positivity)
    obtain ⟨t, ht, hd⟩ := surj_approx hg N f _ hN s
    refine ⟨F ⟨t, ht⟩, ⟨_, rfl⟩, ?_⟩
    have h2 := hclose N _ hN ⟨t, ht⟩
    have h3 := dist_triangle (f s) (Phi geo N f t) (F ⟨t, ht⟩)
    have h4 := dist_comm (f s) (Phi geo N f t)
    have h5 := dist_comm (Phi geo N f t) (F ⟨t, ht⟩)
    simp only at h2
    linarith
  rw [hcl.closure_eq] at this
  exact this


theorem exists_surj_ends [CompactSpace X] [Nonempty X] {geo : X → X → unitInterval → X}
    (hg : ∀ x y, IsConstantSpeedGeodesic x y (geo x y)) (a b : X) :
    ∃ p : C(unitInterval, X), Function.Surjective p ∧ p 0 = a ∧ p 1 = b := by
  obtain ⟨F, hF⟩ := exists_surj hg
  let F' : ℝ → X := fun t => F (projIcc 0 1 zero_le_one t)
  have hF' : Continuous F' := F.continuous.comp continuous_projIcc
  have hW := glue_cont (geoR_cont hg a (F' 0)) hF' (geoR_cont hg (F' 1) b)
    (geoR_one hg _ _) (geoR_zero hg _ _).symm
  refine ⟨⟨_, hW.comp continuous_subtype_val⟩, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨u, rfl⟩ := hF x
    have hu := u.2
    simp only [Set.mem_Icc] at hu
    refine ⟨⟨(u.val + 1) / 3, by constructor <;> linarith [hu.1, hu.2]⟩, ?_⟩
    simp only [ContinuousMap.coe_mk, Function.comp_apply]
    split_ifs with h1 h2
    · have h0 : u.val = 0 := by linarith [hu.1]
      rw [show 3 * ((u.val + 1) / 3) = 1 by rw [h0]; ring, geoR_one hg]
      simp only [F']; congr 1; apply Subtype.ext; simp [h0]
    · rw [show 3 * ((u.val + 1) / 3) - 1 = u.val by ring]
      simp only [F']; rw [Set.projIcc_val]
    · exfalso; linarith [hu.2]
  · simp only [ContinuousMap.coe_mk, Function.comp_apply, Set.Icc.coe_zero]
    rw [if_pos (by norm_num), mul_zero, geoR_zero hg]
  · simp only [ContinuousMap.coe_mk, Function.comp_apply, Set.Icc.coe_one]
    rw [if_neg (by norm_num), if_neg (by norm_num), show (3:ℝ) * 1 - 2 = 1 by norm_num,
      geoR_one hg]

lemma simplex_one (w : stdSimplex ℝ (Fin 1)) : w.val 0 = 1 := by
  have := w.2.2; simpa using this

lemma case1 [Nonempty X] : AdmitsTiling X 1 ↔ Finite X := by
  constructor
  · rintro ⟨η, -, hv, m, tiles, -, hcov, -⟩
    have hw : ∀ w : stdSimplex ℝ (Fin 1), w = vertex 0 := by
      intro w; apply Subtype.ext; funext i
      fin_cases i
      simp [vertex, simplex_one w]
    refine Finite.of_surjective (fun j : Fin m => tiles j 0) ?_
    intro a
    obtain ⟨j, w, hj⟩ := hcov a
    exact ⟨j, by rw [← hj, hw w, hv]⟩
  · intro hX
    let e : Fin (Nat.card X) ≃ X := (Finite.equivFin X).symm
    refine ⟨fun _ x => x 0, fun x => uniformContinuous_const, fun x i => ?_, Nat.card X,
      fun j _ => e j, fun j a b _ => Subsingleton.elim a b, fun a => ⟨e.symm a, vertex 0, ?_⟩, ?_⟩
    · fin_cases i; rfl
    · simp
    · intro j k _
      rw [Set.disjoint_left]
      rintro _ ⟨w, hw, -⟩
      exfalso
      have := (hw 0).2
      rw [simplex_one w] at this
      exact lt_irrefl _ this

lemma casen [CompactSpace X] [Nonempty X] {n : ℕ} (hn : 0 < n) (h1 : n ≠ 1)
    {geo : X → X → unitInterval → X} (hg : ∀ x y, IsConstantSpeedGeodesic x y (geo x y)) :
    AdmitsTiling X n ↔ Nonempty (Fin n ↪ X) := by
  constructor
  · rintro ⟨η, -, -, m, tiles, hinj, hcov, -⟩
    obtain ⟨j, -, -⟩ := hcov (Classical.arbitrary X)
    exact ⟨⟨tiles j, hinj j⟩⟩
  · rintro ⟨e⟩
    have hn2 : 2 ≤ n := by omega
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hab : e i0 ≠ e i1 := e.injective.ne hi01
    obtain ⟨p, hps, hp0, hp1⟩ := exists_surj_ends hg (e i0) (e i1)
    classical
    let τ : (Fin n → X) → Fin n → ℝ := fun x i =>
      if x i = e i0 then 0 else if x i = e i1 then 1 else (Function.surjInv hps (x i)).val
    have hτ : ∀ x i, p (projIcc 0 1 zero_le_one (τ x i)) = x i := by
      intro x i
      simp only [τ]
      split_ifs with ha hb
      · rw [ha, ← hp0]; congr 1; apply Subtype.ext; simp
      · rw [hb, ← hp1]; congr 1; apply Subtype.ext; simp
      · rw [Set.projIcc_val]; exact Function.surjInv_eq hps (x i)
    let η : stdSimplex ℝ (Fin n) → (Fin n → X) → X := fun w x =>
      p (projIcc 0 1 zero_le_one (∑ i, w.val i * τ x i))
    refine ⟨η, ?_, ?_, 1, fun _ => e, fun _ => e.injective, ?_, ?_⟩
    · intro x
      apply CompactSpace.uniformContinuous_of_continuous
      exact p.continuous.comp (continuous_projIcc.comp (continuous_finset_sum _ fun i _ =>
        ((continuous_apply i).comp continuous_subtype_val).mul continuous_const))
    · intro x i
      simp only [η, vertex]
      have : ∑ j, (Pi.single i (1:ℝ) : Fin n → ℝ) j * τ x j = τ x i := by
        simp [Pi.single_apply]
      rw [this, hτ]
    · intro z
      obtain ⟨u, rfl⟩ := hps z
      have hu := u.2
      simp only [Set.mem_Icc] at hu
      let wv : Fin n → ℝ := fun i => if i = i0 then 1 - u.val else if i = i1 then u.val else 0
      have hsum : ∀ g : Fin n → ℝ, ∑ i, wv i * g i = (1 - u.val) * g i0 + u.val * g i1 := by
        intro g
        rw [Finset.sum_eq_add i0 i1 hi01]
        · simp [wv, hi01.symm]
        · intro c _ hc; simp [wv, hc.1, hc.2]
        · simp
        · simp
      have hw : wv ∈ stdSimplex ℝ (Fin n) := by
        refine ⟨fun i => ?_, ?_⟩
        · simp only [wv]; split_ifs <;> linarith [hu.1, hu.2]
        · have := hsum (fun _ => 1); simp only [mul_one] at this; rw [this]; ring
      refine ⟨0, ⟨wv, hw⟩, ?_⟩
      simp only [η]
      rw [hsum]
      have t0 : τ e i0 = 0 := by simp [τ]
      have t1 : τ e i1 = 1 := by simp [τ, hab.symm]
      rw [t0, t1, show (1 - u.val) * 0 + u.val * 1 = u.val by ring, Set.projIcc_val]
    · intro j k hjk; exact absurd (Subsingleton.elim j k) hjk

end MO486040

theorem OMA.solution : type_of% @OMA.S_mo_486040.main := by
  intro X _ _ _ n hn hgeo
  choose geo hg using fun x y => (hgeo x y).exists
  by_cases h1 : n = 1
  · subst h1; rw [if_pos rfl]; exact MO486040.case1
  · rw [if_neg h1]; exact MO486040.casen hn h1 hg
