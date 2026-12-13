import OMAReductions.R_oeis_a252486_R1

namespace OMA.SixthPowerInterval

private def Represents (k x : ℕ) : Prop :=
  ∃ l : List ℕ, (∀ z ∈ l, 0 < z) ∧ l.length ≤ k ∧ (l.map (· ^ 6)).sum = x

private theorem relax {k x : ℕ} (h : Represents k x) : Represents (k + 1) x := by
  obtain ⟨l, hp, hl, hs⟩ := h
  exact ⟨l, hp, hl.trans (Nat.le_succ k), hs⟩

private theorem prepend {k x a : ℕ} (ha : 0 < a) (hle : a ^ 6 ≤ x)
    (h : Represents k (x - a ^ 6)) : Represents (k + 1) x := by
  obtain ⟨l, hp, hl, hs⟩ := h
  refine ⟨a :: l, ?_, Nat.succ_le_succ hl, ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · exact ha
    · exact hp z hm
  · simpa only [List.map_cons, List.sum_cons, hs] using Nat.add_sub_of_le hle

/-- A set bit represents a sum. Shifting adds one sixth power to each sum. -/
private def shifts (bits : ℕ) : List ℕ → ℕ
  | [] => bits
  | a :: as => (bits <<< a ^ 6) ||| shifts bits as

private theorem shifts_sound (bits x : ℕ) (as : List ℕ)
    (h : (shifts bits as).testBit x = true) :
    bits.testBit x = true ∨ ∃ a ∈ as, a ^ 6 ≤ x ∧ bits.testBit (x - a ^ 6) = true := by
  induction as with
  | nil => exact Or.inl h
  | cons a as ih =>
    simp only [shifts, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hle, hs⟩ | htail
    · exact Or.inr ⟨a, List.mem_cons_self, hle, hs⟩
    · rcases ih htail with ho | ⟨b, hm, hle, hs⟩
      · exact Or.inl ho
      · exact Or.inr ⟨b, List.mem_cons_of_mem a hm, hle, hs⟩

private def sums : ℕ → ℕ
  | 0 => 1
  | k + 1 => shifts (sums k) [1, 2, 3, 4, 5, 6, 7, 8, 9] % 2 ^ 788806

private theorem sums_sound (k x : ℕ) (h : (sums k).testBit x = true) : Represents k x := by
  induction k generalizing x with
  | zero =>
    change (2 ^ 0 : ℕ).testBit x = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    subst x
    exact ⟨[], by simp, by simp, by simp⟩
  | succ k ih =>
    simp only [sums, Nat.testBit_mod_two_pow, Bool.and_eq_true] at h
    rcases shifts_sound _ _ _ h.2 with ho | ⟨a, ha, hle, hs⟩
    · exact relax (ih x ho)
    · have hp : 0 < a := by
        by_contra! hn
        have hz : a = 0 := by omega
        subst a
        simp at ha
      exact prepend hp hle (ih _ hs)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem seed_bits :
    (sums 26 >>> 518805) % 2 ^ 270001 = 2 ^ 270001 - 1 := by
  decide +kernel

private def Covers (width k : ℕ) : Prop :=
  ∀ x : ℕ, 518805 ≤ x → x ≤ 518805 + width → Represents k x

private theorem seed : Covers 270000 26 := by
  intro x hlo hhi
  have hb := congrArg (fun s : ℕ => s.testBit (x - 518805)) seed_bits
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at hb
  have hlt : x - 518805 < 270001 := by omega
  apply sums_sound 26
  simpa only [hlt, decide_true, Bool.true_and, Nat.add_sub_of_le hlo] using hb

private def increment (a : ℕ) : ℕ := 6 * a ^ 5 + 15 * a ^ 4 + 20 * a ^ 3 + 15 * a ^ 2 + 6 * a + 1

private theorem sixth_succ (a : ℕ) : (a + 1) ^ 6 = a ^ 6 + increment a := by
  unfold increment
  ring

private theorem increment_mono : Monotone increment := by
  intro a b h
  unfold increment
  gcongr

/-- Consecutive translated intervals meet whenever the sixth-power gaps fit the old width. -/
private theorem extend {w k a : ℕ} (hc : Covers w k)
    (hgap : a ^ 6 ≤ (a - 1) ^ 6 + w + 1) : Covers (w + a ^ 6) (k + 1) := by
  have subcover (i : ℕ) (hi : i ≤ a) : Covers (w + i ^ 6) (k + 1) := by
    induction i with
    | zero =>
      intro x hlo hhi
      exact relax (hc x hlo (by simpa using hhi))
    | succ i ih =>
      intro x hlo hhi
      by_cases hsmall : x ≤ 518805 + (w + i ^ 6)
      · exact ih (by omega) x hlo hsmall
      have hpos : 0 < a := by omega
      have ha : a = a - 1 + 1 := by omega
      have ha_pow : a ^ 6 = (a - 1) ^ 6 + increment (a - 1) := by
        conv_lhs => rw [ha]
        exact sixth_succ (a - 1)
      have hstep := increment_mono (show i ≤ a - 1 by omega)
      rw [ha_pow] at hgap
      have hx : 518805 + (i + 1) ^ 6 ≤ x := by
        rw [sixth_succ]
        omega
      exact prepend (a := i + 1) (by omega) (by omega) (hc _ (by omega) (by omega))
  exact subcover a le_rfl

private def growth (w : ℕ) : List ℕ → ℕ
  | [] => w
  | a :: as => growth (w + a ^ 6) as

private def valid (w : ℕ) : List ℕ → Bool
  | [] => true
  | a :: as => decide (a ^ 6 ≤ (a - 1) ^ 6 + w + 1) && valid (w + a ^ 6) as

private theorem grow (as : List ℕ) (w k : ℕ) (hv : valid w as = true)
    (hc : Covers w k) : Covers (growth w as) (k + as.length) := by
  induction as generalizing w k with
  | nil => simpa [growth] using hc
  | cons a as ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simpa [growth, Nat.add_right_comm, Nat.add_assoc] using
      ih (w + a ^ 6) (k + 1) hv.2 (extend hc hv.1)

private def points : List ℕ :=
  [9,
   11,
   13,
   17,
   22,
   30,
   43,
   65,
   107,
   192,
   386,
   890,
   2422,
   8046,
   33973,
   191314,
   1522189,
   18337173,
   363386373,
   13086156687,
   965037720957,
   168198801512578,
   82291925881011300,
   138930763187398477042,
   1036878467283467837222226,
   46051435951646977003273460113,
   17388477669266510691427376802810733,
   85641373588510777621795238791655774668612,
   9195812319756581160282621061723610631977699747261,
   39872904153192208152287780782636126802947085882205081796732,
   14627940745506274985325535093753833378899097127637344628411778511022175,
   1103035730846168117506718409257993224237912932502394626692936578104764298785555773771,
   49599494112151851138834998050476273146732709771882803110033753534798293127561660063321823507919710265,
   4774659945306126252049672337336216382877525339922073799192392881431644575255468460899622256177999281282331432896402099408,
   4561426543362519706653949016395631206696027928858625160220297089124738352467796190162710638976290449535502838949200167922065402490127866152148162,
   272452358932893159726468560538562243215267278507343453701332787033665946690590215718474100279499492024863923696785496899384451997803932229199543210118779145235924907990029341,
   9262291329346243841741948450856367565869921577814980649403742187695738871533742312776731242474550707484148326709045559293751626442752398453450872770191999732595587162912601446277568324472273259365892465163708]

private theorem certificate :
    valid 270000 points = true ∧ 26 + points.length ≤ 63 ∧ (10 ^ 200) ^ 6 ≤ 518805 + growth 270000 points := by
  decide +kernel

theorem result (x : ℕ) (hlo : 518805 ≤ x) (hhi : x ≤ (10 ^ 200) ^ 6) : Represents 63 x := by
  obtain ⟨l, hp, hlen, hsum⟩ :=
    grow points 270000 26 certificate.1 seed x hlo (hhi.trans certificate.2.2)
  exact ⟨l, hp, hlen.trans certificate.2.1, hsum⟩

end OMA.SixthPowerInterval

theorem OMA.solution : OMA.R_oeis_a252486_R1.H1 := by
  exact OMA.SixthPowerInterval.result
