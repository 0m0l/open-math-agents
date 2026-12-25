import OMAStatements.S_mo_379592

open OMA.S_mo_379592

namespace OMA.P_mo_379592

theorem color {K : Type} (U : (K → Prop) → Prop) (c : K → Nat) (hU : IsUltrafilter U) :
    ∀ m : Nat, U (fun x => c x < m) → ∃ k, k < m ∧ U (fun x => c x = k) := by
  obtain ⟨⟨_, hF, hup, hint⟩, hult⟩ := hU
  intro m
  induction m with
  | zero =>
    intro h
    exact absurd (hup _ _ h (fun x hx => absurd hx (Nat.not_lt_zero _))) hF
  | succ m ih =>
    intro h
    rcases hult (fun x => c x = m) with hm | hm
    · exact ⟨m, Nat.lt_succ_self m, hm⟩
    · have h2 := hint _ _ h hm
      have h3 : U (fun x => c x < m) := hup _ _ h2 (fun x hx => by
        obtain ⟨a, b⟩ := hx
        omega)
      obtain ⟨k, hk, hk2⟩ := ih h3
      exact ⟨k, Nat.lt_succ_of_lt hk, hk2⟩

end OMA.P_mo_379592

theorem OMA.solution : type_of% @OMA.S_mo_379592.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K I U M hU hM hMc
    obtain ⟨⟨⟨hT, hF, hup, hint⟩, hult⟩, hc, hnp⟩ := hU
    obtain ⟨hMT, hMn, hMi⟩ := hM
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro A h
      exact h.1
    · exact ⟨hMT, hT⟩
    · intro h
      exact hF h.2
    · intro A B hA hB hAB
      exact ⟨hB, hup A B hA.2 hAB⟩
    · intro A B hA hB
      exact ⟨hMi A B hA.1 hB.1, hint A B hA.2 hB.2⟩
    · intro A hA
      rcases hult A with h | h
      · exact Or.inl ⟨hA, h⟩
      · exact Or.inr ⟨hMn A hA, h⟩
    · intro f hf
      exact ⟨hMc f (fun i => (hf i).1), hc f (fun i => (hf i).2)⟩
    · intro x h
      exact hnp x h.2
  · intro K I M U hM hU hc hnp
    obtain ⟨⟨_, hT, hF, hup, hint⟩, hult⟩ := hU
    exact ⟨⟨⟨hT, hF, fun A B hA hAB => hup A B hA (hM B) hAB, hint⟩,
      fun A => hult A (hM A)⟩, hc, hnp⟩
  · intro K F S T hFf hST hdis hS hT
    obtain ⟨hFT, hFF, hup, hint⟩ := hFf
    have ext : ∀ R R' : K → Prop, (∀ x, R x ∨ R' x) → ¬ F R' → IsFilter (FilterExt F R) := by
      intro R R' hRR hR'
      refine ⟨⟨fun _ => True, hFT, fun _ _ _ => trivial⟩, ?_, ?_, ?_⟩
      · intro h
        obtain ⟨A, hA, hA2⟩ := h
        apply hR'
        refine hup A R' hA ?_
        intro x hx
        rcases hRR x with h1 | h1
        · exact absurd (hA2 x hx h1) id
        · exact h1
      · intro A B hA hAB
        obtain ⟨C, hC, hC2⟩ := hA
        exact ⟨C, hC, fun x h1 h2 => hAB x (hC2 x h1 h2)⟩
      · intro A B hA hB
        obtain ⟨C, hC, hC2⟩ := hA
        obtain ⟨D, hD, hD2⟩ := hB
        exact ⟨fun x => C x ∧ D x, hint C D hC hD,
          fun x h1 h2 => ⟨hC2 x h1.1 h2, hD2 x h1.2 h2⟩⟩
    refine ⟨ext S T hST hT, ext T S (fun x => (hST x).symm) hS, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA
      exact ⟨A, hA, fun x h _ => h⟩
    · intro A hA
      exact ⟨A, hA, fun x h _ => h⟩
    · exact ⟨fun _ => True, hFT, fun x _ h => h⟩
    · exact ⟨fun _ => True, hFT, fun x _ h => h⟩
    · intro G hG hGS hGT
      obtain ⟨_, hGF, hGup, hGint⟩ := hG
      exact hGF (hGup _ _ (hGint S T hGS hGT) (fun x h => hdis x h))
  · intro K U n c hU hc
    have hT := hU.1.1
    have hup := hU.1.2.2.1
    exact OMA.P_mo_379592.color U c hU n (hup _ _ hT (fun x _ => hc x))
  · intro P Q leP leQ hP hQ
    refine ⟨?_, ?_⟩
    · intro G hG
      obtain ⟨⟨pq, hpq⟩, hup, hdir⟩ := hG
      refine ⟨⟨⟨pq.1, pq.2, hpq⟩, ?_, ?_⟩, ⟨⟨pq.2, pq.1, hpq⟩, ?_, ?_⟩⟩
      · intro p p' h hle
        obtain ⟨q, hq⟩ := h
        exact ⟨q, hup (p, q) (p', q) hq ⟨hle, hQ q⟩⟩
      · intro p p' h h'
        obtain ⟨q, hq⟩ := h
        obtain ⟨q', hq'⟩ := h'
        obtain ⟨r, hr, hr1, hr2⟩ := hdir _ _ hq hq'
        exact ⟨r.1, ⟨r.2, hr⟩, hr1.1, hr2.1⟩
      · intro q q' h hle
        obtain ⟨p, hp⟩ := h
        exact ⟨p, hup (p, q) (p, q') hp ⟨hP p, hle⟩⟩
      · intro q q' h h'
        obtain ⟨p, hp⟩ := h
        obtain ⟨p', hp'⟩ := h'
        obtain ⟨r, hr, hr1, hr2⟩ := hdir _ _ hp hp'
        exact ⟨r.2, ⟨r.1, hr⟩, hr1.2, hr2.2⟩
    · intro GP GQ hGP hGQ
      obtain ⟨⟨p0, hp0⟩, hupP, hdirP⟩ := hGP
      obtain ⟨⟨q0, hq0⟩, hupQ, hdirQ⟩ := hGQ
      refine ⟨⟨⟨(p0, q0), hp0, hq0⟩, ?_, ?_⟩, ?_⟩
      · intro a b ha hab
        exact ⟨hupP _ _ ha.1 hab.1, hupQ _ _ ha.2 hab.2⟩
      · intro a b ha hb
        obtain ⟨r1, hr1, hr1a, hr1b⟩ := hdirP _ _ ha.1 hb.1
        obtain ⟨r2, hr2, hr2a, hr2b⟩ := hdirQ _ _ ha.2 hb.2
        exact ⟨(r1, r2), ⟨hr1, hr2⟩, ⟨hr1a, hr2a⟩, ⟨hr1b, hr2b⟩⟩
      · intro D
        constructor
        · intro h
          obtain ⟨p, hp, hD⟩ := h
          exact ⟨(p, q0), ⟨hp, hq0⟩, hD⟩
        · intro h
          obtain ⟨pq, ⟨hp, _⟩, hD⟩ := h
          exact ⟨pq.1, hp, hD⟩
