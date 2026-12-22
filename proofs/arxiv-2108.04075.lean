import OMAStatements.S_arxiv_2108_04075
import Mathlib

open OMA.S_arxiv_2108_04075

private lemma pen {X : Type} (f : X → ℝ) (g : X → ℤ) (z : X) (B : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hz : g z = 0) (hB : f z < B) (x : X) :
    (∀ y, f x + B * g x ≤ f y + B * g y) ↔ g x = 0 ∧ ∀ y, g y = 0 → f x ≤ f y := by
  have bad (y : X) (hy : g y ≠ 0) : f z < f y + B * g y := by
    have h1 : (1 : ℝ) ≤ g y := mod_cast (by have := hg y; omega : (1 : ℤ) ≤ g y)
    nlinarith [mul_nonneg ((hf z).trans_lt hB).le (sub_nonneg.2 h1), hf y]
  refine ⟨fun h => ?_, fun ⟨hx, h⟩ y => ?_⟩
  · have hx : g x = 0 := by_contra fun hn => (bad x hn).not_ge (by simpa [hz] using h z)
    exact ⟨hx, fun y hy => by simpa [hx, hy] using h y⟩
  · by_cases hy : g y = 0
    · simpa [hx, hy] using h y hy
    · simpa [hx] using (h z hz).trans (bad y hy).le

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_04075.main := by
  intro V _ _ E w c hw hc z B hb
  have en (S : Finset V) : quadratic E w c S = loss E w c S := by
    unfold quadratic loss; rw [Finset.sum_filter]; congr 1
    · exact Finset.sum_congr rfl fun e _ => by by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> simp [bit, h1, h2]
    · simp [bit, Finset.sum_ite_mem]
  have hf (S : Finset V) : 0 ≤ loss E w c S :=
    add_nonneg (Finset.sum_nonneg fun e he => hw e (Finset.mem_filter.1 he).1) (Finset.sum_nonneg fun i _ => hc i)
  have zh (D : Finset ℕ) (S : Finset V) (Y : Finset D) : oneHot D S Y = 0 ↔ ∃ k : D, Y = {k} ∧ k.val = S.card :=
    ⟨fun h => by
      unfold oneHot at h
      obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 <| Int.ofNat_inj.1 <| by
        have he := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ((∑ k ∈ Y, (k.val : ℤ)) - S.card)] : (1 - (Y.card : ℤ)) ^ 2 = 0)
        push_cast; linarith
      exact ⟨k, rfl, by simpa [sub_eq_zero] using h⟩, by rintro ⟨k, rfl, h⟩; simp [oneHot, h]⟩
  refine ⟨en, fun s hsz S => ?_, fun D hdz S Y => ?_⟩
  · have hz (T : Finset V) : fixed s T = 0 ↔ T.card = s := by simp [fixed, sub_eq_zero]
    simpa only [en, hz] using pen (loss E w c) (fixed s) z B hf (fun _ => sq_nonneg _) ((hz z).2 hsz) hb S
  · let k₀ : D := ⟨z.card, hdz⟩
    have H := pen (fun t : Finset V × Finset D => loss E w c t.1) (fun t => oneHot D t.1 t.2)
      (z, {k₀}) B (fun t => hf t.1) (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      ((zh ..).2 ⟨k₀, rfl, rfl⟩) hb (S, Y)
    simp only [Prod.forall, zh] at H
    simp only [en, H, and_congr_right_iff]
    exact fun _ => ⟨fun h T ht => h T {⟨T.card, ht⟩} ⟨⟨T.card, ht⟩, rfl, rfl⟩,
      fun h T _ ⟨k, _, hc⟩ => h T (hc ▸ k.2)⟩
