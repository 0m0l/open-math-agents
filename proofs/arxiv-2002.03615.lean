import OMAStatements.S_arxiv_2002_03615
import Mathlib

open Dynamics OMA.S_arxiv_2002_03615

lemma exists_large (b C : ℝ) (hb : b < 1) :
    ∃ n : ℕ, 2 ≤ n ∧ C * (n : ℝ) ^ b < n := by
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - b)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn1, hn2⟩ := ((h1.eventually_gt_atTop C).and (Filter.eventually_ge_atTop 2)).exists
  refine ⟨n, hn2, ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hbpos : 0 < (n : ℝ) ^ b := Real.rpow_pos_of_pos hnpos b
  calc C * (n : ℝ) ^ b < (n : ℝ) ^ (1 - b) * (n : ℝ) ^ b := mul_lt_mul_of_pos_right hn1 hbpos
    _ = n := by rw [← Real.rpow_add hnpos]; simp

lemma core {X : Type*} [MetricSpace X] (f : X ≃ₜ X) (ε : ℝ) (n : ℕ) (x : X)
    (s : X) (a b : ℕ) (hab : a < b) (hbn : b < n)
    (ha : ∀ t < n, dist ((⇑f)^[t] ((⇑f)^[a] ((⇑f.symm)^[n - 1] x))) ((⇑f)^[t] s) < ε / 2)
    (hb : ∀ t < n, dist ((⇑f)^[t] ((⇑f)^[b] ((⇑f.symm)^[n - 1] x))) ((⇑f)^[t] s) < ε / 2) :
    dist x ((⇑f)^[b - a] x) ≤ ε := by
  have h1 := ha (n - 1 - a) (by omega)
  have h2 := hb (n - 1 - a) (by omega)
  have l : Function.LeftInverse (⇑f) (⇑f.symm) := f.apply_symm_apply
  have e1 : (⇑f)^[n - 1 - a] ((⇑f)^[a] ((⇑f.symm)^[n - 1] x)) = x := by
    rw [← Function.iterate_add_apply, show n - 1 - a + a = n - 1 by omega]
    exact (l.iterate (n - 1)) x
  have e2 : (⇑f)^[n - 1 - a] ((⇑f)^[b] ((⇑f.symm)^[n - 1] x)) = (⇑f)^[b - a] x := by
    rw [← Function.iterate_add_apply, show n - 1 - a + b = (b - a) + (n - 1) by omega,
      Function.iterate_add_apply, (l.iterate (n - 1)) x]
  rw [e1] at h1
  rw [e2] at h2
  have := dist_triangle_right x ((⇑f)^[b - a] x) ((⇑f)^[n - 1 - a] s)
  linarith [dist_comm ((⇑f)^[b - a] x) ((⇑f)^[n - 1 - a] s)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03615.main := by
  intro X _ _ f hf ε hε
  obtain ⟨b, hb0, hb1, hcov⟩ := hf
  obtain ⟨C, hC, hS⟩ := hcov (ε / 2) (by positivity)
  obtain ⟨n, hn2, hn⟩ := exists_large b C hb1
  obtain ⟨S, hSc, hSle⟩ := hS n (by omega)
  refine ⟨n - 1, by omega, fun x => ?_⟩
  have hcard : S.card < (Finset.range n).card := by
    rw [Finset.card_range]
    exact_mod_cast lt_of_le_of_lt hSle hn
  have hcov' : ∀ i : ℕ, ∃ s ∈ S, ∀ t < n,
      dist ((⇑f)^[t] ((⇑f)^[i] ((⇑f.symm)^[n - 1] x))) ((⇑f)^[t] s) < ε / 2 := by
    intro i
    obtain ⟨s, hs, hrel⟩ := hSc (Set.mem_univ ((⇑f)^[i] ((⇑f.symm)^[n - 1] x)))
    exact ⟨s, by simpa using hs, fun t ht => by simpa using (mem_dynEntourage.mp hrel) t ht⟩
  choose s hsS hsd using hcov'
  obtain ⟨a, ha, b', hb', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := s) (fun i _ => hsS i)
  have han := Finset.mem_range.1 ha
  have hbn := Finset.mem_range.1 hb'
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨b' - a, by omega, by omega, core f ε n x (s a) a b' h hbn (hsd a) ?_⟩
    rw [heq] at *; exact hsd b'
  · refine ⟨a - b', by omega, by omega, core f ε n x (s b') b' a h han (hsd b') ?_⟩
    rw [← heq]; exact hsd a
