import OMAStatements.S_mo_236125
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_236125

theorem OMA.solution : type_of% @OMA.S_mo_236125.main := by
  intro A Q _ _ G D _ _ t u r p j hj hker hproj hr
  have hcoh (g : G) : coherent t (fun i => p i g) :=
    (hproj _).2 ⟨g, fun _ => rfl⟩
  constructor
  · constructor
    · rintro ⟨hG, hQ⟩
      refine ⟨?_, ?_, ?_⟩
      · intro d
        have hz := (hker (j d)).2 ⟨d, rfl⟩
        obtain ⟨n, hn, he⟩ := hG (j d) (fun i => by rw [hz i, map_zero])
        refine ⟨n, hn, hj ?_⟩
        rw [map_nsmul, he, map_zero]
      · intro a ha ht
        obtain ⟨g, hg⟩ := (hproj a).1 ha
        obtain ⟨n, hn, hz⟩ := hG g (fun i => by rw [hg i]; exact (hr i _).2 (ht i))
        refine ⟨n, hn, fun i => ?_⟩
        rw [← hg i, ← map_nsmul, hz, map_zero]
      · intro q hq
        obtain ⟨n, g, hn, he⟩ := hQ q hq
        exact ⟨n, _, hn, hcoh g, he⟩
    · rintro ⟨hD, hA, hQ⟩
      constructor
      · intro g hg
        obtain ⟨n, hn, hz⟩ := hA _ (hcoh g) (fun i => (hr i _).1 (hg i))
        obtain ⟨d, hd⟩ := (hker (n • g)).1 (fun i => by rw [map_nsmul]; exact hz i)
        obtain ⟨m, hm, hdz⟩ := hD d
        refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
        rw [mul_nsmul, ← hd, ← map_nsmul, hdz, map_zero]
      · intro q hq
        obtain ⟨n, a, hn, ha, he⟩ := hQ q hq
        obtain ⟨g, hg⟩ := (hproj a).1 ha
        exact ⟨n, g, hn, fun i => by rw [hg i]; exact he i⟩
  · rintro ⟨n, hn, h⟩
    exact (Nat.not_succ_le_self n) (Nat.le_of_dvd hn (h n))
