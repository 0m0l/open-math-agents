import OMAStatements.S_arxiv_2611_19679
import Mathlib

open Set OMA.S_arxiv_2611_19679

private lemma time_eq {Z : Prediction} {T s c : ℝ} {x : State} (h : firstContact Z T s x c) : ttc Z T s x = c - s := by
  rcases h with ⟨⟨hm, hl⟩, ht, hn⟩
  unfold ttc
  congr 1
  apply IsLeast.csInf_eq
  constructor
  · exact Or.inr ⟨hm.1, hm.2, hn⟩
  · intro r hr
    rcases hr with he | hr
    · simpa [he] using ht.le
    · exact hl ⟨hr.1, hr.2.1⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19679.main := by
  intro Z T hi hf hC s x hd k hk hkt
  obtain ⟨hs, hst, hx, c, hc⟩ := hd
  have et := time_eq hc
  rw [et] at hkt
  obtain ⟨⟨hm, hl⟩, ht, hn⟩ := hc
  have ha : s + k < c := by linarith
  have hsI : s ∈ Icc 0 (T+1) := ⟨hs, by linarith⟩
  have hkI : s+k ∈ Icc 0 (T+1) := ⟨by linarith, by linarith⟩
  have flow := hf s hsI x (s+k) hkI
  have ec := flow c ⟨by linarith, by linarith⟩
  have hc' : firstContact Z T (s+k) (Z s x (s+k)) c := by
    refine ⟨⟨⟨⟨ha.le, ht.le⟩, ?_⟩, ?_⟩, ht, ?_⟩
    · rw [ec]; exact hm.2
    · intro r hr
      have h1 := hr.1.1
      have h2 := hr.1.2
      have hz := hr.2
      rw [flow r ⟨by linarith, by linarith⟩] at hz
      exact hl ⟨⟨by linarith, h2⟩, hz⟩
    · rwa [ec]
  refine ⟨⟨by linarith, by linarith, ?_, c, hc'⟩, ?_⟩
  · by_contra! hb
    have hcI := (hC s hsI x).mono (Icc_subset_Icc hs hkI.2)
    have hstart : 0 ≤ (Z s x s).1 := by rw [hi s hsI x]; exact hx.le
    obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' (show s ≤ s+k by linarith) hcI (show 0 ∈ Icc (Z s x (s+k)).1 (Z s x s).1 from ⟨hb, hstart⟩)
    have hcr := hl (a := r) ⟨⟨hr.1, by linarith [hr.2]⟩, hz⟩
    linarith [hr.2]
  · rw [time_eq hc', et]; ring
