import OMAStatements.S_mo_346888
import Mathlib

open Filter Set

/-!
Both directions of the splitting-number characterization.
(→) A splitting family `s` gives the {0,1}-valued indicator sequence `f n a = [n ∈ s a]` in ℝ;
along any subsequence some coordinate is frequently 0 and frequently 1, so it cannot converge.
(←) Reindex by `A ≃ A × ℕ` (A infinite) and use the sets `{n | f n a ∈ ball (dᵢ) (1/(k+1))}` for a
dense sequence `d`. A non-split subsequence makes each such membership eventually constant;
a cluster point (from compactness of the closure of the totally bounded range) is then a limit.
-/

theorem OMA.solution : type_of% @OMA.S_mo_346888.main := by
  intro A _
  constructor
  · rintro hP ⟨s, hs⟩
    classical
    let f : ℕ → A → ℝ := fun n a => if n ∈ s a then 1 else 0
    have hfin : ∀ a, (range fun n => f n a) ⊆ ({0, 1} : Set ℝ) := by
      rintro a x ⟨n, rfl⟩
      simp only [f]
      split_ifs <;> simp
    obtain ⟨σ, g, hσ, hg⟩ := hP ℝ f (fun a => ((Set.toFinite _).subset (hfin a)).totallyBounded)
    obtain ⟨a, h1, h0⟩ := hs σ hσ
    have e1 : g a ∈ ({1} : Set ℝ) := isClosed_singleton.mem_of_frequently_of_tendsto
      (h1.mono fun n hn => by simp [f, hn]) (hg a)
    have e0 : g a ∈ ({0} : Set ℝ) := isClosed_singleton.mem_of_frequently_of_tendsto
      (h0.mono fun n hn => by simp [f, hn]) (hg a)
    rw [Set.mem_singleton_iff] at e1 e0
    rw [e1] at e0
    norm_num at e0
  · intro hns X _ _ _ f htb
    classical
    obtain ⟨a0⟩ := (inferInstance : Nonempty A)
    have : Nonempty X := ⟨f 0 a0⟩
    let d := TopologicalSpace.denseSeq X
    have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq X
    have hcard : Cardinal.mk (A × ℕ) = Cardinal.mk A := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
      exact Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk A)
    obtain ⟨e⟩ := Cardinal.eq.mp hcard
    let s : A → Set ℕ := fun b =>
      {n | f n (e.symm b).1 ∈ Metric.ball (d (Nat.unpair (e.symm b).2).1)
        (1 / (((Nat.unpair (e.symm b).2).2 : ℝ) + 1))}
    obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ b, (∃ᶠ n in atTop, σ n ∈ s b) → ∀ᶠ n in atTop, σ n ∈ s b := by
      by_contra hc
      apply hns ⟨s, ?_⟩
      intro σ hσ
      by_contra hb
      apply hc ⟨σ, hσ, fun b hfr => ?_⟩
      by_contra hev
      exact hb ⟨b, hfr, Filter.not_eventually.mp hev⟩
    have key : ∀ a (i k : ℕ),
        (∃ᶠ n in atTop, f (σ n) a ∈ Metric.ball (d i) (1 / ((k : ℝ) + 1))) →
        ∀ᶠ n in atTop, f (σ n) a ∈ Metric.ball (d i) (1 / ((k : ℝ) + 1)) := by
      intro a i k h
      have := hσs (e (a, Nat.pair i k))
      simp only [s, Equiv.symm_apply_apply, Nat.unpair_pair, Set.mem_ofPred_eq] at this
      exact this h
    have hclus : ∀ a, ∃ x, MapClusterPt x atTop (fun n => f (σ n) a) := by
      intro a
      have hK : IsCompact (closure (range fun n => f n a)) :=
        (htb a).closure.isCompact_of_isClosed isClosed_closure
      obtain ⟨x, -, hx⟩ := hK.exists_mapClusterPt (f := atTop) (u := fun n => f (σ n) a) (by
        rw [Filter.le_principal_iff]
        exact Filter.mem_map.mpr (Filter.univ_mem' fun n => subset_closure ⟨σ n, rfl⟩))
      exact ⟨x, hx⟩
    choose g hg using hclus
    refine ⟨σ, g, hσ, fun a => ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨i, hi⟩ := hd.exists_dist_lt (g a) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
    have hfr : ∃ᶠ n in atTop, f (σ n) a ∈ Metric.ball (d i) (1 / ((k : ℝ) + 1)) :=
      (hg a).frequently (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball]; exact hi))
    filter_upwards [key a i k hfr] with n hn
    rw [Metric.mem_ball] at hn
    calc dist (f (σ n) a) (g a) ≤ dist (f (σ n) a) (d i) + dist (d i) (g a) := dist_triangle _ _ _
      _ < 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by rw [dist_comm (d i)]; exact add_lt_add hn hi
      _ < ε := by linarith
