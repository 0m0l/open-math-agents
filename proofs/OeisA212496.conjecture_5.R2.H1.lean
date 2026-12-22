import OMAReductions.R_OeisA212496_conjecture_5_R2

/-!
# Proof of `OeisA212496.conjecture_5.R2.H1`

`OeisA212496.b n < 0` and `1 < n * b n ^ 2` for all `2 ≤ n ≤ 1000` (reduction R2 by @bigdegenenergy).

Credit: this is the method of the merged proof proofs/OeisA212496.conjecture_5.R1.H1.lean (the case
`n ≤ 80` of reduction R1), extended from 80 to 1000: a verified table of `Ω(k)` (smallest prime
factors, checked by `decide +kernel`) and a scaled integer upper bound `S * b n ≤ bUp n < 0` with
`S ^ 2 < n * bUp n ^ 2`, here with `S = 10 ^ 9`. The lemma structure follows that file; the
tables, the bounds and the final rational argument are adapted to this range and statement.
-/

section

open scoped ArithmeticFunction.Omega

/-- Smallest prime factors of `0, 1, ..., 1000`, 10 bits each (lowest first; 0 for `k < 2`). -/
private def spP : ℕ :=
  0x200c02f94020140200c02f7c0205c0200c0201402f5c0200c0202c02f440200c0201c02f2c0200c02f1c020140200c0207c0201c0200c0201402ee40200c0203402ecc0200c0205c02eb40200c02ea4020140200c0201c02e840200c02014020340200c02e5c0201c0200c0202c02e3c0200c02e2c020140200c02044020740200c020140204c0200c0201c02ddc0200c02dcc02dc40200c02db4020140200c020340202c0200c0201402d7c0200c02d6c02d640200c02d540205c0200c0201c020140200c0207402d1c0200c020140201c0200c02cf402cec0200c02cdc02cd40200c0204c020140200c02cac02ca40200c020140202c0200c0204402c740200c020340201c0200c02c4c020140200c0202c0204c0200c0201402c140200c02c04020340200c0201c02be40200c02bd4020140200c02bbc0201c0200c0201402b9c0200c02b8c0202c0200c02b74020440200c02b5c020140200c0201c02b3c0200c020140205c0200c02b140201c0200c0204c02af40200c02044020140200c02acc020340200c0201402aac0200c0201c02a940200c02a840202c0200c0205c020140200c02a5402a4c0200c0201402a340200c0202c02a1c0200c02a0c02a040200c0201c020140200c029dc020440200c020140201c0200c029ac029a40200c02994020340200c0297c020140200c029640295c0200c02014029440200c0204c0292c0200c0202c0201c0200c02904020140200c028ec028e40200c02014028cc0200c02034028b40200c0201c0204c0200c0288c020140200c028740201c0200c02014020340200c0205c020440200c0282c028240200c0202c020140200c0201c027f40200c02014027dc0200c027cc0201c0200c02044027ac0200c0279c020140200c020340277c0200c020140202c0200c0201c0274c0200c0273c027340200c02724020140200c0202c027040200c02014026ec0200c026dc0204c0200c026c4026bc0200c0201c020140200c026940268c0200c020140201c0200c026640202c0200c02034026440200c02634020140200c02044026140200c02014025fc0200c025ec020340200c025d40201c0200c025bc020140200c0204c0259c0200c02014025840200c025740256c0200c0201c0202c0200c02544020140200c0252c0201c0200c02014020440200c0202c024f40200c024e4024dc0200c024cc020140200c0201c020340200c02014024940200c020440201c0200c0246c024640200c02454020140200c0243c024340200c020140241c0200c0201c024040200c0202c023ec0200c02034020140200c023c4023bc0200c02014023a40200c023940238c0200c0237c020340200c0201c020140200c0234c0202c0200c020140201c0200c0231c023140200c02304022fc0200c0202c020140200c022d4022cc0200c02014022b40200c020340229c0200c0228c0201c0200c02274020140200c0225c022540200c020140202c0200c0222c022240200c0201c0220c0200c021fc020140200c0202c0201c0200c02014021c40200c021b4021ac0200c0219c021940200c02184020140200c0201c021640200c020140214c0200c0213c0201c0200c021240211c0200c0210c020140200c020f4020ec0200c02014020d40200c0201c020bc0200c020ac020a40200c02094020140200c0207c020740200c020140205c0200c0204c020440200c020340202c0200c0201c020140200c0200000

/-- `Ω` of `0, 1, ..., 1000`, 4 bits each (lowest first). -/
private def omP : ℕ :=
  0x64214232615243325123523154227133514233328223324152424135523142316322334163235222515233226143313243326223823235325123415162214433424243228123414144314242534332226124423372315134413144226232416142334223724133226232313264325223434132419224323153216232515243225133414264214236514332327122334243314223725152225224314252425132523145217232324343215133523133427133413183334222415233246224413153215233613333316132335152325124423242318332414145224123624133225243314262216322423243326224314152324224924133326122513254324142416243227123433242325123514144215322325172224134513233317133323343215132624232315235323163215222524133238122415244314233513243226123323164414123434242316223314242236232723134215132414252225224424132327233313153214323515132325123423183225142423335316132324143314124613242226222314253224222514143217134323242315122533133325123315262214233414133226222413144224132714332225223323152315123413143316222324142224124513233215132313263214122424132325123313142214222513133224122313142213122312121100

private def spF (k : ℕ) : ℕ := (spP >>> (10 * k)) % 1024

private def omF (k : ℕ) : ℕ := (omP >>> (4 * k)) % 16

/-- Trial division by every `d < 32`, enough for `n < 1024`. -/
private def isPrimeLt1024 (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 32).all (fun d => decide (d < 2) || decide (n ≤ d) || decide (n % d ≠ 0))

private lemma prime_of_isPrimeLt1024 (n : ℕ) (hn : n < 1024) (hb : isPrimeLt1024 n = true) :
    n.Prime := by
  simp only [isPrimeLt1024, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨h2, hall⟩
  by_contra hnp
  have hn1 : n ≠ 1 := by omega
  set d := n.minFac
  have hd_ge2 : 2 ≤ d := (Nat.minFac_prime hn1).two_le
  have hd_dvd : d ∣ n := Nat.minFac_dvd n
  have hd_sq : d * d ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hd_lt32 : d < 32 := by nlinarith
  have hd_lt_n : d < n := by
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd
    rcases eq_or_lt_of_le hd_le with heq | hlt
    · exact absurd (heq ▸ Nat.minFac_prime hn1) hnp
    · exact hlt
  have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
  rcases hall d hd_lt32 with (h | h) | h <;> omega

/-- The table check at one `k`: `spF` gives a prime factor and `omF` satisfies `Ω`'s recursion. -/
private def okAt (k : ℕ) : Bool :=
  isPrimeLt1024 (spF k) && decide (spF k < 1024) && (k % spF k == 0) &&
    decide (spF k ≤ k) && (omF k == 1 + omF (k / spF k))

private def okUpTo : ℕ → Bool
  | 0 => true
  | m + 1 => okAt (m + 2) && okUpTo m

private lemma okUpTo_true : okUpTo 999 = true := by decide +kernel

private lemma okUpTo_sound : ∀ m : ℕ, okUpTo m = true → ∀ k, 2 ≤ k → k ≤ m + 1 → okAt k = true := by
  intro m
  induction m with
  | zero => intro _ k h1 h2; omega
  | succ m ih =>
    intro h k h1 h2
    simp only [okUpTo, Bool.and_eq_true] at h
    by_cases hk : k = m + 2
    · subst hk; exact h.1
    · exact ih h.2 k h1 (by omega)

private lemma spF_ok (k : ℕ) (h2 : 2 ≤ k) (hk : k ≤ 1000) :
    isPrimeLt1024 (spF k) = true ∧ spF k < 1024 ∧ k % spF k = 0 ∧
      spF k ≤ k ∧ omF k = 1 + omF (k / spF k) := by
  have h := okUpTo_sound 999 okUpTo_true k h2 (by omega)
  simp only [okAt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma omega_eq_omF (k : ℕ) (hk0 : 0 < k) (hkN : k ≤ 1000) :
    Ω k = omF k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : omF 1 = 0 := by decide +kernel
      rw [h1]
      simp
    · have hk2 : 2 ≤ k := by omega
      have hok := spF_ok k hk2 hkN
      rcases hok with ⟨hpb, hp1024, hmod, hple, hom⟩
      set p := spF k
      have hp : p.Prime := prime_of_isPrimeLt1024 p hp1024 hpb
      have hdvd : p ∣ k := Nat.dvd_of_mod_eq_zero hmod
      have hmul : p * (k / p) = k := Nat.mul_div_cancel' hdvd
      have hq_pos : 0 < k / p := Nat.div_pos (Nat.le_of_dvd hk0 hdvd) hp.pos
      have hq_lt : k / p < k := by
        have := hp.two_le
        nlinarith
      conv_lhs => rw [← hmul]
      rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq_pos.ne',
        ArithmeticFunction.cardFactors_apply_prime hp, ih (k / p) hq_lt hq_pos (by omega)]
      exact hom.symm

private def scaleS : ℕ := 1000000000

private def bUp : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
    bUp k + (if (k + 1 + omF (k + 1)) % 2 = 0 then (((scaleS + k) / (k + 1) : ℕ) : ℤ)
      else -((scaleS / (k + 1) : ℕ) : ℤ))

private lemma scaleS_mul_b_le (n : ℕ) (hn : n ≤ 1000) :
    (scaleS : ℚ) * OeisA212496.b n ≤ (bUp n : ℚ) := by
  induction n with
  | zero => simp [OeisA212496.b, bUp]
  | succ k ih =>
    unfold OeisA212496.b at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, bUp, Int.cast_add,
      omega_eq_omF (k + 1) (by omega) hn]
    have hk_pos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    refine add_le_add (ih (by omega)) ?_
    split_ifs
    · rw [Int.cast_natCast, mul_one_div, div_le_iff₀ hk_pos]
      have hnat : scaleS ≤ ((scaleS + k) / (k + 1)) * (k + 1) := by
        have h1 := Nat.div_add_mod (scaleS + k) (k + 1)
        have h2 := Nat.mod_lt (scaleS + k) (Nat.succ_pos k)
        nlinarith
      exact_mod_cast hnat
    · rw [Int.cast_neg, Int.cast_natCast]
      have hnat : (scaleS / (k + 1)) * (k + 1) ≤ scaleS := by
        rw [mul_comm]; exact Nat.mul_div_le scaleS (k + 1)
      have hq : ((scaleS / (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) ≤ (scaleS : ℚ) := by
        exact_mod_cast hnat
      have hdiv : ((scaleS / (k + 1) : ℕ) : ℚ) ≤ (scaleS : ℚ) / ((k + 1 : ℕ) : ℚ) :=
        (le_div_iff₀ hk_pos).mpr hq
      have hlhs : (scaleS : ℚ) * ((-1 : ℚ) / ((k + 1 : ℕ) : ℚ)) = -((scaleS : ℚ) / ((k + 1 : ℕ) : ℚ)) := by
        ring
      linarith

private def checkB : ℕ → ℤ → Bool
  | 0, _ => true
  | m + 1, acc =>
    let k := 1000 - m
    let acc' := acc + (if (k + omF k) % 2 = 0 then (((scaleS + (k - 1)) / k : ℕ) : ℤ)
      else -((scaleS / k : ℕ) : ℤ))
    (decide (k ≤ 1) || (decide (acc' < 0) && decide ((scaleS : ℤ) * scaleS < (k : ℤ) * (acc' * acc')))) &&
      checkB m acc'

set_option maxRecDepth 20000 in
private lemma checkB_ok : checkB 1000 0 = true := by decide +kernel

private lemma checkB_sound :
    ∀ m : ℕ, m ≤ 1000 → checkB m (bUp (1000 - m)) = true →
      ∀ n : ℕ, 1000 - m < n → n ≤ 1000 → 1 < n →
        bUp n < 0 ∧ (scaleS : ℤ) * scaleS < (n : ℤ) * (bUp n * bUp n) := by
  intro m
  induction m with
  | zero => intro _ _ n h1 h2; omega
  | succ m ih =>
    intro hm hchk n hn1 hn2 hn1'
    simp only [checkB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    have hstep : 1000 - (m + 1) + 1 = 1000 - m := by omega
    have hsub : 1000 - m - 1 = 1000 - (m + 1) := by omega
    have hacc : bUp (1000 - (m + 1)) +
        (if (1000 - m + omF (1000 - m)) % 2 = 0 then (((scaleS + (1000 - m - 1)) / (1000 - m) : ℕ) : ℤ)
          else -((scaleS / (1000 - m) : ℕ) : ℤ)) =
        bUp (1000 - m) := by
      rw [hsub, ← hstep]
      rfl
    rw [hacc] at hchk
    by_cases hnk : n = 1000 - m
    · subst hnk
      rcases hchk.1 with hle | hok
      · omega
      · exact hok
    · exact ih (by omega) hchk.2 n (by omega) hn2 hn1'

theorem OMA.solution : OMA.R_OeisA212496_conjecture_5_R2.H1 := by
  intro n hn2 hnN
  obtain ⟨hneg, hsq⟩ := checkB_sound 1000 (le_refl 1000) checkB_ok n (by omega) hnN (by omega)
  have hle : (scaleS : ℚ) * OeisA212496.b n ≤ (bUp n : ℚ) := scaleS_mul_b_le n hnN
  have hnegQ : (bUp n : ℚ) < 0 := by exact_mod_cast hneg
  have hsqQ : (scaleS : ℚ) * (scaleS : ℚ) < (n : ℚ) * ((bUp n : ℚ) * (bUp n : ℚ)) := by
    exact_mod_cast hsq
  have hS : (0 : ℚ) < (scaleS : ℚ) := by norm_num [scaleS]
  have hn0 : (0 : ℚ) ≤ (n : ℚ) := by positivity
  have hSb : (scaleS : ℚ) * OeisA212496.b n < 0 := lt_of_le_of_lt hle hnegQ
  have hb : OeisA212496.b n < 0 := by
    by_contra h
    have := mul_nonneg hS.le (not_lt.mp h)
    linarith
  refine ⟨hb, ?_⟩
  have h1 : (bUp n : ℚ) * (bUp n : ℚ) ≤
      ((scaleS : ℚ) * OeisA212496.b n) * ((scaleS : ℚ) * OeisA212496.b n) := by
    nlinarith
  have h2 : (scaleS : ℚ) * (scaleS : ℚ) <
      (n : ℚ) * (((scaleS : ℚ) * OeisA212496.b n) * ((scaleS : ℚ) * OeisA212496.b n)) :=
    lt_of_lt_of_le hsqQ (mul_le_mul_of_nonneg_left h1 hn0)
  have h3 : (scaleS : ℚ) * (scaleS : ℚ) * 1 <
      (scaleS : ℚ) * (scaleS : ℚ) * ((n : ℚ) * OeisA212496.b n ^ 2) := by
    calc (scaleS : ℚ) * (scaleS : ℚ) * 1 = (scaleS : ℚ) * (scaleS : ℚ) := by ring
      _ < (n : ℚ) * (((scaleS : ℚ) * OeisA212496.b n) * ((scaleS : ℚ) * OeisA212496.b n)) := h2
      _ = (scaleS : ℚ) * (scaleS : ℚ) * ((n : ℚ) * OeisA212496.b n ^ 2) := by ring
  exact lt_of_mul_lt_mul_left h3 (by positivity)

end
