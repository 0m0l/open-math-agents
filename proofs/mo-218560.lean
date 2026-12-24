import OMAStatements.S_mo_218560

open OMA.S_mo_218560

namespace SignConstraints

private theorem differ : ∀ a b c d e f g : Bool,
    noABA a b c → noABA b (!a) (!d) → noABA (!g) (!c) b →
    noABA d e b → noABA b f g → noABA (!f) b (!e) → a ≠ c := by
  unfold noABA
  decide +kernel

private theorem agree : ∀ a b c d e f g : Bool,
    noABA b a c → noABA (!a) b (!d) → noABA (!c) (!g) b →
    noABA e d b → noABA f b g → noABA b (!f) (!e) → a = c := by
  unfold noABA
  decide +kernel

end SignConstraints

open SignConstraints

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_218560.main := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · rintro ⟨s, h⟩
    have hn := differ (s 2 3 6 7) (s 2 4 6 7) (s 2 6 7 8)
      (s 2 3 4 6) (s 2 4 5 6) (s 4 5 6 7) (s 4 6 7 8)
      (h.1 2 6 7 3 4 8 (by decide))
      (h.2 2 6 3 4 7 (by decide))
      (h.2 6 7 2 4 8 (by decide))
      (h.1 2 4 6 3 5 7 (by decide))
      (h.1 4 6 7 2 5 8 (by decide))
      (h.2 4 6 2 5 7 (by decide))
    apply hn
    exact agree (s 2 3 6 7) (s 0 2 6 7) (s 2 6 7 8)
      (s 0 2 3 6) (s 0 1 2 6) (s 0 1 6 7) (s 0 6 7 8)
      (h.1 2 6 7 0 3 8 (by decide))
      (h.2 2 6 0 3 7 (by decide))
      (h.2 6 7 0 2 8 (by decide))
      (h.1 0 2 6 1 3 7 (by decide))
      (h.1 0 6 7 1 2 8 (by decide))
      (h.2 0 6 1 2 7 (by decide))
