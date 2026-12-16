import OMAStatements.S_mo_389731
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_389731.main := by
  intro O M _ _ HO idOp circ HM lcirc rcirc hO hM
  obtain ⟨hgO, hid, hadd1, hadd2, hclos, hassoc, hlu, hru⟩ := hO
  obtain ⟨hgM, hladd1, hladd2, hradd1, hradd2, hlclos, hrclos, hMa1, hMa2, hMa3, hMlu, hMru⟩ := hM
  have hr0 : ∀ n g, rcirc n 0 g = 0 := fun n g => by
    have h := hradd1 n 0 0 g
    rw [add_zero] at h
    simpa using h
  have hrneg : ∀ n x g, rcirc n (-x) g = -(rcirc n x g) := fun n x g => by
    have h := hradd1 n (-x) x g
    rw [neg_add_cancel, hr0] at h
    rw [eq_neg_iff_add_eq_zero]
    exact h.symm
  have hl0 : ∀ n f, lcirc n f 0 = 0 := fun n f => by
    have h := hladd2 n f 0 0
    rw [add_zero] at h
    simpa using h
  have hlneg : ∀ n f x, lcirc n f (-x) = -(lcirc n f x) := fun n f x => by
    have h := hladd2 n f (-x) x
    rw [neg_add_cancel, hl0] at h
    rw [eq_neg_iff_add_eq_zero]
    exact h.symm
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro k l i j f g hf hg hi hj
    exact ⟨hclos k l i f g hf hg hi, by omega⟩
  · intro k l i j r f g h hf hg hi hj
    rw [hassoc k l i j f g h hf hg hi hj, Nat.add_assoc]
  · intro i f
    rw [hlu, Nat.zero_add]
  · intro k i f hf hi
    rw [hru k i f hf hi, Nat.add_zero]
  · intro k l i j r f g x hf hg hi hj
    rw [hMa1 k l i j f g x hf hg hi hj, Nat.add_assoc]
  · intro k l i j r f x g hf hx hi hj
    rw [hMa2 k l i j f x g hf hx hi hj, Nat.add_assoc]
  · intro k l i j r x g h hx hg hi hj
    rw [hMa3 k l i j x g h hx hg hi hj, Nat.add_assoc]
  · intro i x
    rw [hMlu, Nat.zero_add]
  · intro k i x hx hi
    rw [hMru k i x hx hi, Nat.add_zero]
  · intro D hD
    have h := hD.2 0 0 0 idOp idOp hid hid (le_refl 0)
    rw [hlu, hMru 0 0 (D idOp) (hD.1 0 idOp hid) (le_refl 0), hMlu] at h
    simpa using h
  · intro μ hμ k l m i j f g h hf hg hh hi hj
    have e := hμ.2 k l m i j f g h hf hg hh hi hj
    have e2 := eq_sub_of_add_eq e
    rw [e2]
    abel
  · intro η hη
    refine ⟨?_, ?_⟩
    · intro k l i f g hf hg hi
      show HM (k + l) (lcirc i f (η g) + -(η (circ i f g)) + rcirc i (η f) g)
      have h1 : HM (k + l) (lcirc i f (η g)) := hlclos k l i f (η g) hf (hη l g hg) hi
      have h2 : HM (k + l) (η (circ i f g)) := hη (k + l) _ (hclos k l i f g hf hg hi)
      have h3 : HM (k + l) (rcirc i (η f) g) := hrclos k l i (η f) g (hη k f hf) hg hi
      exact (hgM (k + l)).2.1 _ _ ((hgM (k + l)).2.1 _ _ h1 ((hgM (k + l)).2.2 _ h2)) h3
    · intro k l m i j f g h hf hg hh hi hj
      show (lcirc (i + j) (circ i f g) (η h) + -(η (circ (i + j) (circ i f g) h)) +
          rcirc (i + j) (η (circ i f g)) h) +
          rcirc (i + j) (lcirc i f (η g) + -(η (circ i f g)) + rcirc i (η f) g) h =
        (lcirc i f (η (circ j g h)) + -(η (circ i f (circ j g h))) +
          rcirc i (η f) (circ j g h)) +
          lcirc i f (lcirc j g (η h) + -(η (circ j g h)) + rcirc j (η g) h)
      rw [hradd1, hradd1, hrneg, hladd2, hladd2, hlneg]
      rw [hMa1 k l i j f g (η h) hf hg hi hj, hMa2 k l i j f (η g) h hf (hη l g hg) hi hj,
        hMa3 k l i j (η f) g h (hη k f hf) hg hi hj, hassoc k l i j f g h hf hg hi hj]
      abel
  · intro η hη
    constructor
    · intro H
      refine ⟨hη, ?_⟩
      intro k l i f g hf hg hi
      have e := H k l i f g hf hg hi
      have e' : η (circ i f g) - (rcirc i (η f) g + lcirc i f (η g)) =
          -(lcirc i f (η g) + -(η (circ i f g)) + rcirc i (η f) g) := by abel
      have e'' : lcirc i f (η g) + -(η (circ i f g)) + rcirc i (η f) g = 0 := e
      rw [e'', neg_zero] at e'
      exact sub_eq_zero.mp e'
    · intro hD k l i f g hf hg hi
      show lcirc i f (η g) + -(η (circ i f g)) + rcirc i (η f) g = 0
      rw [hD.2 k l i f g hf hg hi]
      abel
