import OMAStatements.S_mo_475905
import Mathlib

-- Problem: mo-475905
-- Upstream: https://mathoverflow.net/questions/475905
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_475905.main := by
  intro T A x hinj hne
  have zgres : ∀ u v (h : OMA.S_mo_475905.Sub T v u) s y,
      OMA.S_mo_475905.ZeroGerm A u s y → T.mem v y →
      OMA.S_mo_475905.ZeroGerm A v (A.res h s) y := by
    intro u v h s y ⟨w, hw, hyw, hz⟩ hyv
    have k : OMA.S_mo_475905.Sub T (T.meet w v) v := fun z hz => ((T.mem_meet _ _ _).1 hz).2
    have k2 : OMA.S_mo_475905.Sub T (T.meet w v) w := fun z hz => ((T.mem_meet _ _ _).1 hz).1
    have l : OMA.S_mo_475905.Sub T (T.meet w v) u := fun z hz => h z (k z hz)
    refine ⟨T.meet w v, k, (T.mem_meet _ _ _).2 ⟨hyw, hyv⟩, ?_⟩
    rw [A.trans h k l, ← A.trans hw k2 l, hz, A.res_zero]
  let P : Nat → ∀ u, A.M u → Prop := fun n u s =>
    ∀ i, i < n → T.mem u (x i) → OMA.S_mo_475905.ZeroGerm A u s (x i)
  let mk : Nat → OMA.S_mo_475905.Subsheaf A := fun n =>
    { has := P n
      zero := by
        intro u i _ hm
        exact ⟨u, fun _ h => h, hm, A.res_zero _⟩
      sub := by
        intro u s t hs ht i hi hm
        obtain ⟨v1, h1, m1, z1⟩ := hs i hi hm
        obtain ⟨v2, h2, m2, z2⟩ := ht i hi hm
        have k1 : OMA.S_mo_475905.Sub T (T.meet v1 v2) v1 := fun z hz => ((T.mem_meet _ _ _).1 hz).1
        have k2 : OMA.S_mo_475905.Sub T (T.meet v1 v2) v2 := fun z hz => ((T.mem_meet _ _ _).1 hz).2
        have l : OMA.S_mo_475905.Sub T (T.meet v1 v2) u := fun z hz => h1 z (k1 z hz)
        refine ⟨T.meet v1 v2, l, (T.mem_meet _ _ _).2 ⟨m1, m2⟩, ?_⟩
        rw [A.res_sub, ← A.trans h1 k1 l, ← A.trans h2 k2 l, z1, z2, A.res_zero, A.res_zero, A.sub_zero]
      act := by
        intro u d s hs i hi hm
        obtain ⟨v, h, m, z⟩ := hs i hi hm
        exact ⟨v, h, m, by rw [A.res_act, z, A.act_zero]⟩
      restrict := by
        intro u v h s hs i hi hm
        exact zgres u v h s _ (hs i hi (h _ hm)) hm
      glue := by
        intro u s hg i hi hm
        obtain ⟨v, h, m, hv⟩ := hg _ hm
        obtain ⟨w, k, mw, z⟩ := hv i hi m
        have l : OMA.S_mo_475905.Sub T w u := fun z hz => h z (k z hz)
        exact ⟨w, l, mw, by rw [← A.trans h k l, z]⟩ }
  have hmk : ∀ n u s, (mk n).has u s ↔ P n u s := fun _ _ _ => Iff.rfl
  let W : Nat → T.U := fun n => Nat.rec T.whole (fun i w => T.meet w (T.withoutPoint (x i))) n
  have hW : ∀ n y, T.mem (W n) y ↔ ∀ i, i < n → y ≠ x i := by
    intro n
    induction n with
    | zero => intro y; exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero _), fun _ => T.all_mem y⟩
    | succ n ih =>
      intro y
      change T.mem (T.meet (W n) (T.withoutPoint (x n))) y ↔ _
      rw [T.mem_meet, ih, T.mem_withoutPoint]
      constructor
      · rintro ⟨a, b⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact a i h
        · subst h; exact b
      · intro a
        exact ⟨fun i hi => a i (Nat.lt_succ_of_lt hi), a n (Nat.lt_succ_self n)⟩
  refine ⟨mk, hmk, fun n => ⟨fun u s h i hi => h i (Nat.lt_succ_of_lt hi), ?_⟩⟩
  obtain ⟨u, hu, s, hs⟩ := hne n
  have k : OMA.S_mo_475905.Sub T (T.meet u (W n)) u := fun z hz => ((T.mem_meet _ _ _).1 hz).1
  refine ⟨T.meet u (W n), A.res k s, ?_, ?_⟩
  · intro i hi hm
    exact absurd rfl (((hW n _).1 ((T.mem_meet _ _ _).1 hm).2) i hi)
  · intro h
    have hm : T.mem (T.meet u (W n)) (x n) :=
      (T.mem_meet _ _ _).2 ⟨hu, (hW n _).2 fun i hi he => absurd (hinj _ _ he) (Nat.ne_of_gt hi)⟩
    obtain ⟨w, k2, mw, z⟩ := h n (Nat.lt_succ_self n) hm
    have l : OMA.S_mo_475905.Sub T w u := fun z hz => k z (k2 z hz)
    exact hs ⟨w, l, mw, by rw [← A.trans k k2 l, z]⟩
