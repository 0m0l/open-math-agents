import OMAStatements.S_mo_311019
import Mathlib

open OMA.S_mo_311019 in
/-- Standard density arguments: pull dense sets back/forward along the projection, iterate
finite/countable decisions (closure gives lower bounds of the decision chain), and in Col(ω, 2^ω)
diagonalize, use length-dense sets, and an unbounded constant chain. -/
theorem OMA.solution : type_of% @OMA.S_mo_311019.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro ℙ Q1 π
    constructor
    · intro H hH
      obtain ⟨⟨hTop, hUp, hDir⟩, hGen⟩ := hH
      have hF : IsFilter Q1 (projFilter π H) := by
        refine ⟨⟨ℙ.top, hTop, by rw [π.map_top]; exact Q1.le_refl _⟩, ?_, ?_⟩
        · rintro p q ⟨x, hx, hle⟩ hq
          exact ⟨x, hx, Q1.le_trans hle hq⟩
        · rintro q1 q2 ⟨p1, h1, l1⟩ ⟨p2, h2, l2⟩
          obtain ⟨r, hr, r1, r2⟩ := hDir h1 h2
          exact ⟨π.proj r, ⟨r, hr, Q1.le_refl _⟩, Q1.le_trans (π.mono r1) l1,
            Q1.le_trans (π.mono r2) l2⟩
      refine ⟨⟨hF, ?_⟩, ?_⟩
      · rintro q D ⟨p, hp, hpq⟩ hD
        obtain ⟨r, hr, d, hd, hrd⟩ := hGen p (fun r => ∃ d, D d ∧ Q1.le (π.proj r) d) hp (by
          intro r hrp
          obtain ⟨d, hd1, hd2⟩ := hD (π.proj r) (Q1.le_trans (π.mono hrp) hpq)
          obtain ⟨r', hr'1, hr'2⟩ := π.lift r d hd1
          exact ⟨r', hr'1, d, hd2, hr'2⟩)
        exact ⟨d, ⟨r, hr, hrd⟩, hd⟩
      · intro hTop'
        refine ⟨hTop, fun h1 h2 => hUp h1 h2, ?_⟩
        intro x y h1 h2
        obtain ⟨r, hr, r1, r2⟩ := hDir h1 h2
        exact ⟨⟨r, ⟨r, hr, Q1.le_refl _⟩⟩, hr, r1, r2⟩
    · intro G hG H hH
      refine ⟨⟨⟨(QuotientPoset π G hG.1.1).top.2, hH.1.1⟩, ?_, ?_⟩, ?_⟩
      · rintro p q ⟨h, hp⟩ hpq
        exact ⟨hG.1.2.1 h (π.mono hpq), hH.1.2.1 hp hpq⟩
      · rintro p q ⟨h1, hp1⟩ ⟨h2, hp2⟩
        obtain ⟨r, hr, r1, r2⟩ := hH.1.2.2 hp1 hp2
        exact ⟨r.1, ⟨r.2, hr⟩, r1, r2⟩
      · rintro p D ⟨hp, Hp⟩ hD
        obtain ⟨x, hx, hDx⟩ := hH.2 ⟨p, hp⟩ (fun x => D x.1) Hp (by
          intro x hx
          obtain ⟨s, hs, q, hDq, hqx, hsq⟩ := hG.2 (π.proj x.1)
            (fun s => ∃ q, D q ∧ ℙ.le q x.1 ∧ Q1.le s (π.proj q)) x.2 (by
              intro s hs
              obtain ⟨r, hr1, hr2⟩ := π.lift x.1 s hs
              obtain ⟨q, hq1, hq2⟩ := hD r (ℙ.le_trans hr1 hx)
              exact ⟨π.proj q, Q1.le_trans (π.mono hq1) hr2, q, hq2, ℙ.le_trans hq1 hr1,
                Q1.le_refl _⟩)
          exact ⟨⟨q, hG.1.2.1 hs hsq⟩, hqx, hDq⟩)
        exact ⟨x.1, ⟨x.2, hx⟩, hDx⟩
  · intro a b hab Q
    refine ⟨⟨fun p i => p ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩, fun h i => h _, rfl, ?_⟩,
      fun p i => rfl⟩
    intro p q hq
    refine ⟨fun j => if h : j.1 < a then q ⟨j.1, h⟩ else p j, ?_, ?_⟩
    · intro j
      dsimp only
      split
      · next h => exact hq ⟨j.1, h⟩
      · exact (Q j).le_refl _
    · intro i
      dsimp only
      rw [dif_pos i.2]
      exact (Q _).le_refl _
  · intro ℙ k I τ hτ p
    have key : ∀ m, m ≤ k → ∃ q, ℙ.le q p ∧ ∀ a : Fin k, a.1 < m → ∃ i, τ a i q := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨p, ℙ.le_refl p, fun a h => absurd h (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro hm
        obtain ⟨q, hq, hd⟩ := ih (by omega)
        obtain ⟨q', hq', i, hi⟩ := (hτ ⟨m, by omega⟩).1.1 q
        refine ⟨q', ℙ.le_trans hq' hq, fun a ha => ?_⟩
        by_cases h : a.1 < m
        · obtain ⟨j, hj⟩ := hd a h
          exact ⟨j, (hτ a).2 hq' hj⟩
        · have : a = ⟨m, by omega⟩ := Fin.ext (by simp; omega)
          rw [this]
          exact ⟨i, hi⟩
    obtain ⟨q, hq, hd⟩ := key k le_rfl
    exact ⟨q, hq, fun a => (hd a a.2).choose, fun a => (hd a a.2).choose_spec⟩
  · intro ℙ hcc
    have dist : IsCountablyDistributive ℙ := by
      intro D hD p
      let f : Nat → ℙ.P := fun n =>
        Nat.rec (motive := fun _ => ℙ.P) p (fun n x => ((hD n).1 x).choose) n
      have hf : ∀ n, ℙ.le (f (n + 1)) (f n) ∧ D n (f (n + 1)) :=
        fun n => ((hD n).1 (f n)).choose_spec
      obtain ⟨q, hq⟩ := hcc f (fun n => (hf n).1)
      exact ⟨q, hq 0, fun n => (hD n).2 (hq (n + 1)) (hf n).2⟩
    refine ⟨dist, fun I τ hτ p => ?_⟩
    obtain ⟨q, hq, hall⟩ := dist (fun n p => ∃ i, τ n i p) (fun n => (hτ n).1) p
    exact ⟨q, hq, fun n => (hall n).choose, fun n => (hall n).choose_spec⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro g
      constructor
      · intro p
        change List (Nat → Bool) at p
        let x : Nat → Bool := fun m => !(g m m)
        refine ⟨p ++ [x], ⟨[x], rfl⟩, List.length p, x, by simp, fun m h => ?_⟩
        have := congrFun h m
        simp [x] at this
      · rintro p q ⟨r, hr⟩ ⟨k, x, hk, hx⟩
        change List (Nat → Bool) at p q
        refine ⟨k, x, ?_, hx⟩
        rw [← hr]
        have hk' : k < List.length p := by
          by_contra h
          rw [List.getElem?_eq_none (by omega)] at hk
          cases hk
        rw [List.getElem?_append_left hk']
        exact hk
    · intro hd
      obtain ⟨q, _, hq⟩ := hd (fun n p => n < List.length p)
        (fun n => ⟨fun (p : List (Nat → Bool)) => ⟨p ++ (List.replicate (n + 1) (fun _ => true)),
          ⟨_, rfl⟩, by
            show n < List.length (List.append p (List.replicate (n + 1) (fun _ => true)))
            rw [List.append_eq, List.length_append, List.length_replicate]; omega⟩,
          fun {p q} hqp h => by
            change List (Nat → Bool) at p q
            obtain ⟨r, hr⟩ := hqp
            change n < List.length p at h
            change n < List.length q
            rw [← hr, List.length_append]; omega⟩) []
      exact absurd (hq (List.length q)) (lt_irrefl _)
    · intro hcc
      obtain ⟨q, hq⟩ := hcc (fun n => List.replicate n (fun _ => true))
        (fun n => ⟨[fun _ => true], by simp [List.replicate_succ']⟩)
      obtain ⟨r, hr⟩ := hq (List.length q + 1)
      have := congrArg List.length hr
      simp at this
      omega
