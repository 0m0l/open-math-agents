import OMAStatements.S_oeis_a300119

open OMA.S_oeis_a300119 Function

private theorem hit (hc : Converges) (n : ℕ+) : (collatz^[height n]) n = 1 :=
  Nat.sInf_mem (hc n)

private theorem minimal (n : ℕ+) {i : ℕ} (hi : (collatz^[i]) n = 1) : height n ≤ i :=
  Nat.sInf_le hi

private theorem h_one : height 1 = 0 :=
  Nat.eq_zero_of_le_zero (minimal 1 (i := 0) rfl)

private theorem h_zero (hc : Converges) {n : ℕ+} (h : height n = 0) : n = 1 := by
  simpa [h] using hit hc n

private theorem anc_top (n : ℕ+) : ancestor n (height n) = n := by
  simp [ancestor]

private theorem anc_zero (hc : Converges) (n : ℕ+) : ancestor n 0 = 1 := by
  simpa [ancestor] using hit hc n

private theorem h_anc (hc : Converges) (n : ℕ+) {d : ℕ} (hd : d ≤ height n) :
    height (ancestor n d) = d := by
  have hsum : d + (height n - d) = height n := by omega
  have hreach : (collatz^[d]) (ancestor n d) = 1 := by
    rw [ancestor, ← iterate_add_apply, hsum]
    exact hit hc n
  have hu := minimal (ancestor n d) hreach
  have hl : height n ≤ height (ancestor n d) + (height n - d) := by
    apply minimal
    rw [iterate_add_apply]
    exact hit hc (ancestor n d)
  omega

private theorem anc_anc (hc : Converges) (n : ℕ+) {d e : ℕ}
    (hd : d ≤ height n) (he : e ≤ d) :
    ancestor (ancestor n d) e = ancestor n e := by
  unfold ancestor at *
  have hh := h_anc hc n hd
  unfold ancestor at hh
  rw [hh, ← iterate_add_apply]
  congr 2
  omega

private def Below (a b : ℕ+) : Prop :=
  height a ≤ height b ∧ ancestor b (height a) = a

private theorem br (a : ℕ+) : Below a a := ⟨le_rfl, anc_top a⟩

private theorem bt (hc : Converges) {a b c : ℕ+} (hab : Below a b) (hbc : Below b c) :
    Below a c := by
  refine ⟨hab.1.trans hbc.1, ?_⟩
  rw [← anc_anc hc c hbc.1 hab.1, hbc.2, hab.2]

private theorem ba {a b : ℕ+} (hab : Below a b) (hba : Below b a) : a = b := by
  have he := le_antisymm hab.1 hba.1
  have hh := hab.2
  rw [he, anc_top] at hh
  exact hh.symm

private theorem meet_mem (hc : Converges) (a b : ℕ+) :
    sSup (meetingLevels a b) ∈ meetingLevels a b := by
  apply Nat.sSup_mem
  · exact ⟨0, Nat.zero_le _, Nat.zero_le _, by rw [anc_zero hc, anc_zero hc]⟩
  · exact ⟨height a, fun _ h => h.1⟩

private theorem meet_spec (hc : Converges) (a b : ℕ+) :
    Below (T a b) a ∧ Below (T a b) b ∧
      ∀ c, Below c a → Below c b → Below c (T a b) := by
  have hm := meet_mem hc a b
  have hh : height (T a b) = sSup (meetingLevels a b) := h_anc hc a hm.1
  refine ⟨⟨hh ▸ hm.1, ?_⟩, ⟨hh ▸ hm.2.1, ?_⟩, ?_⟩
  · rw [hh]; rfl
  · rw [hh, ← hm.2.2]; rfl
  · intro c ha hb
    have hd : height c ≤ sSup (meetingLevels a b) :=
      le_csSup (⟨height a, fun _ h => h.1⟩ : BddAbove (meetingLevels a b))
        (show height c ∈ meetingLevels a b from ⟨ha.1, hb.1, ha.2.trans hb.2.symm⟩)
    refine ⟨hh.symm ▸ hd, ?_⟩
    unfold T
    rw [anc_anc hc a hm.1 hd, ha.2]

private theorem meet_left (hc : Converges) {a b : ℕ+} (hab : Below a b) : T a b = a :=
  ba (meet_spec hc a b).1 ((meet_spec hc a b).2.2 a (br a) hab)

private theorem meet_right (hc : Converges) {a b : ℕ+} (hab : Below b a) : T a b = b :=
  ba (meet_spec hc a b).2.1 ((meet_spec hc a b).2.2 b hab (br b))

private theorem one_low (hc : Converges) (a : ℕ+) : Below 1 a := by
  rw [Below, h_one, anc_zero hc]
  exact ⟨Nat.zero_le _, rfl⟩

private theorem step_low (hc : Converges) {a : ℕ+} (hne : a ≠ 1) :
    Below (collatz a) a := by
  have hh : 1 ≤ height a := by
    by_contra! h
    exact hne (h_zero hc (by omega))
  have he : ancestor a (height a - 1) = collatz a := by
    unfold ancestor
    rw [show height a - (height a - 1) = 1 by omega]
    rfl
  have hd := h_anc hc a (d := height a - 1) (by omega)
  rw [he] at hd
  exact ⟨by omega, by rw [hd, he]⟩

private theorem double_low (hc : Converges) (a : ℕ+) : Below a (a * 2) := by
  have hne : a * 2 ≠ 1 := by
    intro h
    have hh := congrArg PNat.val h
    change (a : ℕ) * 2 = 1 at hh
    omega
  have he : collatz (a * 2) = a := by
    apply PNat.coe_injective
    change (if (a.val * 2) % 2 = 0 then a.val * 2 / 2 else 3 * (a.val * 2) + 1) = a.val
    split <;> omega
  simpa only [he] using step_low hc hne

private theorem pow_low (hc : Converges) (a : ℕ+) (i : ℕ) : Below a (a * 2 ^ i) := by
  induction i with
  | zero => simpa using br a
  | succ i ih =>
    rw [pow_succ, ← mul_assoc]
    exact bt hc ih (double_low hc _)

private theorem two_low (hc : Converges) {a : ℕ+} (hne : a ≠ 1) : Below 2 a := by
  have hd : 1 ≤ height a := by
    by_contra! h
    exact hne (h_zero hc (by omega))
  have hh := h_anc hc a hd
  have ht : collatz (ancestor a 1) = 1 := by simpa [hh] using hit hc (ancestor a 1)
  have he : ancestor a 1 = 2 := by
    apply PNat.coe_injective
    have hp := (ancestor a 1).pos
    have hv := congrArg PNat.val ht
    change (if (ancestor a 1).val % 2 = 0 then (ancestor a 1).val / 2 else
      3 * (ancestor a 1).val + 1) = 1 at hv
    change (ancestor a 1).val = 2
    split at hv <;> omega
  rw [he] at hh
  exact ⟨hh.symm ▸ hd, by rw [hh, he]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a300119.main := by
  intro hc m n k
  have mn := meet_spec hc m n
  have nk := meet_spec hc n k
  have l := meet_spec hc m (T n k)
  have r := meet_spec hc (T m n) k
  refine ⟨meet_left hc (br n), ?_, ?_, meet_right hc (one_low hc n),
    meet_right hc (pow_low hc n k.val), ?_⟩
  · have kn := meet_spec hc k n
    exact ba (kn.2.2 _ nk.2.1 nk.1) (nk.2.2 _ kn.2.1 kn.1)
  · exact ba (r.2.2 _ (mn.2.2 _ l.1 (bt hc l.2.1 nk.1)) (bt hc l.2.1 nk.2.1))
      (l.2.2 _ (bt hc r.1 mn.1) (nk.2.2 _ (bt hc r.1 mn.2.1) r.2.1))
  · constructor
    · intro h
      by_contra! hn
      have hb := nk.2.2 2 (two_low hc hn.1) (two_low hc hn.2)
      rw [h] at hb
      have he := ba hb (one_low hc 2)
      exact (by decide : (2 : ℕ+) ≠ 1) he
    · rintro (rfl | rfl)
      · exact meet_left hc (one_low hc k)
      · exact meet_right hc (one_low hc n)
