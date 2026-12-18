import OMAStatements.S_arxiv_2410_04069
import Mathlib
-- Lemma 2.2 of arXiv:2410.04069. The continuous function z -> d(z, T z) attains its minimum at
-- some p; proximality of (x, T x) makes the infimum 0, so T p = p. For a minimal point x with
-- positive orbit closure O, minimality gives T(O) = O, so the backward orbit also stays in O;
-- proximality of (x, p) then puts p in O, and the invariant set {p} must be all of O.
namespace OMA.Proof_arxiv_2410_04069
open OMA.S_arxiv_2410_04069 Filter
theorem fixed_minimal {X : Type*} [MetricSpace X] (T : X → X) (p : X) (hp : T p = p) :
    IsMinimalPoint T p := by
  intro A _ hne _ hsub
  rw [show (Set.range fun n : ℕ => T^[n] p) = {p} by ext z; simp [Function.iterate_fixed hp],
    closure_singleton] at hsub ⊢
  exact (Set.Nonempty.subset_singleton_iff hne).mp hsub
end OMA.Proof_arxiv_2410_04069
open OMA.S_arxiv_2410_04069 OMA.Proof_arxiv_2410_04069 Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_04069.main := by
  intro X _ _ _ T h
  obtain ⟨p, -, hpmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (f := fun z : X => dist z (T z)) (by fun_prop : Continuous fun z : X => dist z (T z)).continuousOn
  have hmin : ∀ a : X, dist p (T p) ≤ dist a (T a) := fun a => hpmin (Set.mem_univ a)
  have hp : T p = p := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have key : ∀ ε > 0, dist p (T p) < ε := by
      intro ε hε
      obtain ⟨S, hc, h1⟩ : ∃ S : X → X, Function.Commute T S ∧ PosProximal S x (T x) := by
        rcases h x (T x) with h1 | h1
        · exact ⟨T, Function.Commute.refl _, h1⟩
        · exact ⟨T.symm, fun z => by simp, h1⟩
      obtain ⟨n, hn⟩ := (h1 ε hε).exists
      exact lt_of_le_of_lt (hmin _) (by rw [(hc.iterate_right n).eq x]; exact hn)
    by_contra hne
    exact lt_irrefl _ (key _ (dist_pos.2 (Ne.symm hne)))
  have huniq : ∀ x : X, IsMinimalPoint T x → x = p := by
    intro x hx
    set O := closure (Set.range fun n : ℕ => T^[n] x) with hO
    have hxO : x ∈ O := subset_closure ⟨0, rfl⟩
    have hinv : T '' O ⊆ O := by
      refine (image_closure_subset_closure_image T.continuous).trans (closure_mono ?_)
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n + 1, Function.iterate_succ_apply' T n x⟩
    have hTO : T '' O = O :=
      hx (T '' O) ((isClosed_closure.isCompact.image T.continuous).isClosed)
        (Set.Nonempty.image _ ⟨x, hxO⟩) (Set.image_mono hinv) hinv
    have hback : ∀ n : ℕ, T.symm^[n] x ∈ O := by
      intro n
      induction n with
      | zero => exact hxO
      | succ n ih =>
        obtain ⟨z, hz, hzz⟩ : T.symm^[n] x ∈ T '' O := hTO.symm ▸ ih
        rwa [Function.iterate_succ_apply', ← hzz, T.symm_apply_apply]
    have hpO : p ∈ O := by
      obtain ⟨S, h1, hSp, hmem⟩ :
          ∃ S : X → X, PosProximal S x p ∧ S p = p ∧ ∀ n, S^[n] x ∈ O := by
        rcases h x p with h1 | h1
        · exact ⟨T, h1, hp, fun n => subset_closure ⟨n, rfl⟩⟩
        · exact ⟨T.symm, h1, T.symm_apply_eq.2 hp.symm, hback⟩
      have h3 : p ∈ closure O := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := (h1 ε hε).exists
        rw [Function.iterate_fixed hSp] at hn
        exact ⟨_, hmem n, by rwa [dist_comm]⟩
      rwa [isClosed_closure.closure_eq] at h3
    exact (hx {p} isClosed_singleton (Set.singleton_nonempty p) (by simp [hp])
      (by simpa using hpO)).symm.subset hxO
  exact ⟨p, hp, fun q hq => huniq q (fixed_minimal T q hq), fixed_minimal T p hp, huniq⟩
