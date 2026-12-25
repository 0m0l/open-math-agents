import OMAStatements.S_mo_116540
import Mathlib

open OMA.S_mo_116540

theorem OMA.solution : type_of% @OMA.S_mo_116540.main := by
  intro R M _ _ _ T f hf
  constructor
  · obtain ⟨d, hd⟩ := hf
    have hex : ∃ p, Division T f p := by
      induction d generalizing f with
      | zero =>
        refine ⟨(0, fun _ => 0), ⟨0, fun _ _ => rfl⟩, ?_, ?_⟩
        · simp [hd 0 le_rfl]
        · intro n
          simp [hd (n+1) (Nat.zero_le _)]
      | succ d ih =>
        obtain ⟨⟨c, g⟩, ⟨b, hb⟩, h0, hs⟩ :=
          ih (fun n => f (n+1)) (fun n hn => hd _ (Nat.succ_le_succ hn))
        let q : ℕ → M := fun n => Nat.casesOn (motive := fun _ => M) n c g
        refine ⟨(f 0 + T c, q), ⟨b+1, ?_⟩, ?_, ?_⟩
        · rintro (_ | n) hn
          · omega
          · exact hb n (Nat.le_of_succ_le_succ hn)
        · exact (add_sub_cancel_right (f 0) (T c)).symm
        · rintro (_ | n)
          · exact h0
          · exact hs n
    obtain ⟨p, hp⟩ := hex
    refine ⟨p, hp, ?_⟩
    intro q hq
    obtain ⟨⟨a, ha⟩, hp0, hps⟩ := hp
    obtain ⟨⟨b, hb⟩, hq0, hqs⟩ := hq
    have he : q.2 = p.2 := by
      funext n
      suffices ∀ k n : ℕ, a + b ≤ n + k → q.2 n = p.2 n from
        this (a+b) n (by omega)
      intro k
      induction k with
      | zero =>
        intro i hi
        rw [hb i (by omega), ha i (by omega)]
      | succ k ih =>
        intro i hi
        have h := (hqs i).symm.trans (hps i)
        rw [ih (i+1) (by omega)] at h
        exact sub_left_inj.mp h
    refine Prod.ext ?_ he
    rw [he] at hq0
    exact sub_left_inj.mp (hq0.symm.trans hp0)
  · intro N _ _ S u hu p hp
    obtain ⟨⟨d, hd⟩, h0, hs⟩ := hp
    refine ⟨⟨d, ?_⟩, ?_, ?_⟩
    · intro n hn
      simp [hd n hn]
    · simp [h0, map_sub, hu]
    · intro n
      simp [hs n, map_sub, hu]
