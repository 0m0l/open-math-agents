import OMAReductions.R_oeis_a096021_R1

open OMA.S_oeis_a096021

private def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > p then true
    else if p % d == 0 then false
    else noDiv p fuel (d + 1)

private lemma noDiv_true_sound (p : ℕ) :
    ∀ fuel d, noDiv p fuel d = true → p < (d + fuel) * (d + fuel) →
      ∀ k, d ≤ k → k * k ≤ p → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ hlt k hdk hkk; nlinarith
  | succ fuel ih =>
    intro d hnd hlt k hdk hkk hdvd
    simp only [noDiv] at hnd
    split_ifs at hnd with h1 h2
    · nlinarith
    · by_cases hkd : k = d
      · subst hkd
        simp only [beq_iff_eq] at h2
        exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) hnd (by ring_nf at hlt ⊢; omega) k (by omega) hkk hdvd

private lemma prime_of_noDiv {p : ℕ} (hp2 : 2 ≤ p) (hplt : p < 484)
    (hnd : noDiv p 20 2 = true) : p.Prime := by
  by_contra hcomp
  have hp1 : p ≠ 1 := by omega
  have hr : p.minFac.Prime := Nat.minFac_prime hp1
  have hrd : p.minFac ∣ p := Nat.minFac_dvd p
  have hrsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hcomp
    nlinarith
  exact noDiv_true_sound p 20 2 hnd (by omega) p.minFac hr.two_le hrsq hrd

private lemma dvd_both_of_sq_add_sq {p b c : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hd : p ∣ b ^ 2 + c ^ 2) : p ∣ b ∧ p ∣ c := by
  have _ : Fact p.Prime := ⟨hp⟩
  have h0 : (b : ZMod p) ^ 2 + (c : ZMod p) ^ 2 = 0 := by
    have h1 : ((b ^ 2 + c ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    push_cast at h1; exact h1
  have hc0 : (c : ZMod p) = 0 := by
    by_contra hne
    have hsq : ((b : ZMod p) * (c : ZMod p)⁻¹) ^ 2 = -1 := by
      rw [mul_pow, inv_pow]
      have hbc : (b : ZMod p) ^ 2 = -((c : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left h0
      rw [hbc, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hne)]
    have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp ⟨(b : ZMod p) * (c : ZMod p)⁻¹, by rw [← sq]; exact hsq.symm⟩
    exact hne3 hp3
  have hb0 : (b : ZMod p) = 0 := by
    rw [hc0, zero_pow (by decide : 2 ≠ 0), add_zero] at h0
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h0
  exact ⟨(ZMod.natCast_eq_zero_iff b p).mp hb0, (ZMod.natCast_eq_zero_iff c p).mp hc0⟩

private lemma no_sum_two_sq_of_prime34 {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) :
    ∀ e N : ℕ, p ^ (2 * e + 1) ∣ N → ¬ p ^ (2 * e + 2) ∣ N →
      ∀ b c : ℕ, b ^ 2 + c ^ 2 ≠ N := by
  intro e
  induction e with
  | zero =>
    intro N hd1 hd2 b c hbc
    have hpd : p ∣ b ^ 2 + c ^ 2 := by simpa [hbc] using hd1
    obtain ⟨hpb, hpc⟩ := dvd_both_of_sq_add_sq hp hp3 hpd
    rcases hpb with ⟨b', rfl⟩
    rcases hpc with ⟨c', rfl⟩
    apply hd2
    rw [← hbc]
    exact ⟨b' ^ 2 + c' ^ 2, by ring⟩
  | succ e ih =>
    intro N hd1 hd2 b c hbc
    have hpd : p ∣ b ^ 2 + c ^ 2 := by
      rw [hbc]
      exact dvd_trans (dvd_pow_self p (by omega)) hd1
    obtain ⟨hpb, hpc⟩ := dvd_both_of_sq_add_sq hp hp3 hpd
    rcases hpb with ⟨b', rfl⟩
    rcases hpc with ⟨c', rfl⟩
    have hN : N = p ^ 2 * (b' ^ 2 + c' ^ 2) := by rw [← hbc]; ring
    have hd1' : p ^ (2 * e + 1) ∣ b' ^ 2 + c' ^ 2 := by
      rw [hN] at hd1
      have hpow : p ^ (2 * (e + 1) + 1) = p ^ 2 * p ^ (2 * e + 1) := by rw [← pow_add]; congr 1; omega
      rw [hpow] at hd1
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2)).mp hd1
    have hd2' : ¬ p ^ (2 * e + 2) ∣ b' ^ 2 + c' ^ 2 := by
      intro hd
      apply hd2
      rw [hN]
      have hpow : p ^ (2 * (e + 1) + 2) = p ^ 2 * p ^ (2 * e + 2) := by rw [← pow_add]; congr 1; omega
      rw [hpow]
      exact Nat.mul_dvd_mul_left (p ^ 2) hd
    exact ih (b' ^ 2 + c' ^ 2) hd1' hd2' b' c' rfl

private lemma sq_mod8 (x : ℕ) : x ^ 2 % 8 = if x % 2 = 1 then 1 else if x % 4 = 2 then 4 else 0 := by
  have h : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by rw [Nat.pow_mod]
  rw [h]
  have hx : x % 8 < 8 := Nat.mod_lt x (by decide)
  have h2 : (x % 8) % 2 = x % 2 := by omega
  have h4 : (x % 8) % 4 = x % 4 := by omega
  rw [← h2, ← h4]
  generalize x % 8 = y at hx
  interval_cases y <;> decide

private lemma all_odd_of_mod8 {m a b c : ℕ} (hm : m % 8 = 3) (h : a ^ 2 + b ^ 2 + c ^ 2 = m) :
    a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 := by
  have hsum : (a ^ 2 % 8 + b ^ 2 % 8 + c ^ 2 % 8) % 8 = 3 := by
    have h1 : (a ^ 2 + b ^ 2 + c ^ 2) % 8 = 3 := by rw [h, hm]
    rw [Nat.add_mod, Nat.add_mod (a ^ 2)] at h1
    simpa [Nat.add_mod, Nat.mod_mod] using h1
  rw [sq_mod8 a, sq_mod8 b, sq_mod8 c] at hsum
  split_ifs at hsum <;> omega

private def stepC (rem c : ℕ) : ℕ :=
  if c * c ≤ rem then c
  else if (c - 1) * (c - 1) ≤ rem then c - 1
  else c - 2

private def scanB1 (N : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, cnt => some cnt
  | fuel + 1, b, c, cnt =>
    if b * b + (b + 2) * (b + 2) > N then some cnt
    else
      let rem := N - b * b
      let c' := stepC rem c
      if c' * c' ≤ rem && rem < (c' + 1) * (c' + 1) then
        if c' * c' == rem && b < c' then scanB1 N fuel (b + 2) c' (cnt + 1)
        else scanB1 N fuel (b + 2) c' cnt
      else none

private def scanBChunks (N : ℕ) : ℕ → List ℕ → ℕ → Option ℕ
  | b, [], cnt => if b * b + (b + 2) * (b + 2) > N then some cnt else none
  | b, c0 :: rest, cnt =>
    match scanB1 N 16 b c0 0 with
    | none => none
    | some d => scanBChunks N (b + 32) rest (cnt + d)

private def pairsForA (m a bMin : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc bMin m ×ˢ Finset.Icc 1 m).filter (fun p =>
    p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.1 < p.2 ∧ a ^ 2 + p.1 ^ 2 + p.2 ^ 2 = m)

private lemma pairsForA_empty_of_gt {m a b : ℕ} (hgt : b * b + (b + 2) * (b + 2) > m - a ^ 2) :
    pairsForA m a b = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ hx
  simp only [pairsForA, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
  have hy : b + 2 ≤ y := by omega
  have hx2 : b * b ≤ x ^ 2 := by rw [sq]; exact Nat.mul_le_mul hx.1.1.1 hx.1.1.1
  have hy2 : (b + 2) * (b + 2) ≤ y ^ 2 := by rw [sq]; exact Nat.mul_le_mul hy hy
  omega

private lemma scanB1_partial_sound {m a : ℕ} (ha_sq : a ^ 2 ≤ m) (hmod8 : m % 8 = 3) :
    ∀ fuel b c cnt out,
      b % 2 = 1 →
      scanB1 (m - a ^ 2) fuel b c cnt = some out →
      out + (pairsForA m a (b + 2 * fuel)).card = cnt + (pairsForA m a b).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro b c cnt out _ h
    simp only [scanB1, Option.some.injEq] at h
    subst h
    simp
  | succ fuel ih =>
    intro b c cnt out hb_odd h
    simp only [scanB1] at h
    by_cases hdone : b * b + (b + 2) * (b + 2) > m - a ^ 2
    · simp only [hdone, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hgt2 : (b + 2 * (fuel + 1)) * (b + 2 * (fuel + 1)) +
          (b + 2 * (fuel + 1) + 2) * (b + 2 * (fuel + 1) + 2) > m - a ^ 2 := by
        have h1 : b ≤ b + 2 * (fuel + 1) := by omega
        have h2 : b + 2 ≤ b + 2 * (fuel + 1) + 2 := by omega
        have h3 := Nat.mul_le_mul h1 h1
        have h4 := Nat.mul_le_mul h2 h2
        omega
      rw [pairsForA_empty_of_gt hdone, pairsForA_empty_of_gt hgt2]
    · simp only [hdone, ↓reduceIte] at h
      set rem := m - a ^ 2 - b * b
      set c' := stepC rem c
      by_cases hsq : (c' * c' ≤ rem && rem < (c' + 1) * (c' + 1)) = true
      · simp only [hsq, ↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsq
        have hpart : ∀ x y, (x, y) ∈ pairsForA m a b ↔
            (x = b ∧ y = c' ∧ c' * c' = rem ∧ b < c') ∨ (x, y) ∈ pairsForA m a (b + 2) := by
          intro x y
          simp only [pairsForA, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hxodd, hyodd, hxy, hsum⟩
            by_cases hxb : x = b
            · left
              subst hxb
              have hy_sq : y * y = rem := by
                have : x ^ 2 = x * x := sq x
                have : y ^ 2 = y * y := sq y
                omega
              have hy_eq : y = c' := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt'
                · have h1 : y + 1 ≤ c' := hlt
                  have h2 : (y + 1) * (y + 1) ≤ c' * c' := Nat.mul_le_mul h1 h1
                  nlinarith
                · have h1 : c' + 1 ≤ y := hgt'
                  have h2 : (c' + 1) * (c' + 1) ≤ y * y := Nat.mul_le_mul h1 h1
                  omega
              subst hy_eq
              exact ⟨rfl, rfl, hy_sq, hxy⟩
            · right
              refine ⟨⟨⟨by omega, hx2⟩, ⟨hy1, hy2⟩⟩, hxodd, hyodd, hxy, hsum⟩
          · rintro (⟨hxb, hyc, hcsq, hbc⟩ | ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hxodd, hyodd, hxy, hsum⟩)
            · rw [hxb, hyc]
              have hsum : a ^ 2 + b ^ 2 + c' ^ 2 = m := by
                have : b ^ 2 = b * b := sq b
                have : c' ^ 2 = c' * c' := sq c'
                omega
              have hcodd : c' % 2 = 1 := (all_odd_of_mod8 hmod8 hsum).2.2
              have hbm : b ≤ m := by nlinarith
              have hcm : c' ≤ m := by nlinarith
              refine ⟨⟨⟨le_refl b, hbm⟩, ⟨by omega, hcm⟩⟩, hb_odd, hcodd, hbc, hsum⟩
            · exact ⟨⟨⟨by omega, hx2⟩, ⟨hy1, hy2⟩⟩, hxodd, hyodd, hxy, hsum⟩
        have hbstep : b + 2 + 2 * fuel = b + 2 * (fuel + 1) := by omega
        by_cases hhit : c' * c' = rem ∧ b < c'
        · have hbcond : (c' * c' == rem && b < c') = true := by simp [hhit.1, hhit.2]
          rw [if_pos hbcond] at h
          have hrec := ih (b + 2) c' (cnt + 1) out (by omega) h
          rw [hbstep] at hrec
          have hset : pairsForA m a b = insert (b, c') (pairsForA m a (b + 2)) := by
            ext ⟨x, y⟩
            rw [hpart, Finset.mem_insert, Prod.mk.injEq]
            tauto
          have hnotmem : (b, c') ∉ pairsForA m a (b + 2) := by
            simp only [pairsForA, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            omega
          rw [hset, Finset.card_insert_of_notMem hnotmem]
          omega
        · have hbcond : (c' * c' == rem && b < c') = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
            tauto
          rw [hbcond] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hrec := ih (b + 2) c' cnt out (by omega) h
          rw [hbstep] at hrec
          have hset : pairsForA m a b = pairsForA m a (b + 2) := by
            ext ⟨x, y⟩
            rw [hpart]
            tauto
          rw [hset]; exact hrec
      · simp [hsq] at h

private lemma scanBChunks_sound {m a : ℕ} (ha_sq : a ^ 2 ≤ m) (hmod8 : m % 8 = 3) :
    ∀ (cs : List ℕ) (b cnt out : ℕ), b % 2 = 1 →
      scanBChunks (m - a ^ 2) b cs cnt = some out →
      out = cnt + (pairsForA m a b).card := by
  intro cs
  induction cs with
  | nil =>
    intro b cnt out _ h
    simp only [scanBChunks] at h
    split_ifs at h with hgt
    simp only [Option.some.injEq] at h
    rw [pairsForA_empty_of_gt hgt, Finset.card_empty, add_zero, h]
  | cons c0 rest ih =>
    intro b cnt out hb_odd h
    simp only [scanBChunks] at h
    cases hd : scanB1 (m - a ^ 2) 16 b c0 0 with
    | none => rw [hd] at h; simp at h
    | some d =>
      rw [hd] at h
      have h1 := scanB1_partial_sound ha_sq hmod8 16 b c0 0 d hb_odd hd
      have h2 := ih (b + 32) (cnt + d) out (by omega) h
      have h32 : b + 2 * 16 = b + 32 := by omega
      rw [h32] at h1
      omega

private inductive ACert where
  | p (q e : ℕ)
  | s (cs : List ℕ)

private def checkACert (m a : ℕ) : ACert → Option ℕ
  | .p q e =>
    if 2 ≤ q && q < 484 && q % 4 == 3 && noDiv q 20 2 &&
       (m - a * a) % (q ^ (2 * e + 1)) == 0 &&
       (m - a * a) % (q ^ (2 * e + 2)) != 0 then some 0
    else none
  | .s cs => scanBChunks (m - a * a) (a + 2) cs 0

private lemma checkACert_sound {m a cnt : ℕ} {ac : ACert} (hmod8 : m % 8 = 3)
    (ha_odd : a % 2 = 1) (ha_sq : a ^ 2 ≤ m)
    (h : checkACert m a ac = some cnt) :
    cnt = (pairsForA m a (a + 2)).card := by
  cases ac with
  | p q e =>
    simp only [checkACert] at h
    split_ifs at h with hcond
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hq2, hqlt⟩, hq3⟩, hqnd⟩, hd1⟩, hd2⟩
    have hqp : q.Prime := prime_of_noDiv hq2 hqlt hqnd
    have hno := no_sum_two_sq_of_prime34 hqp hq3 e (m - a * a)
      (Nat.dvd_of_mod_eq_zero hd1) (fun hd => hd2 (Nat.mod_eq_zero_of_dvd hd))
    have hemp : pairsForA m a (a + 2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨b, c⟩ hbc
      simp only [pairsForA, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hbc
      apply hno b c
      have : a ^ 2 = a * a := sq a
      omega
    rw [hemp, Finset.card_empty]
  | s cs =>
    simp only [checkACert] at h
    have hsq : a ^ 2 = a * a := sq a
    rw [← hsq] at h
    have hres := scanBChunks_sound ha_sq hmod8 cs (a + 2) 0 cnt (by omega) h
    omega

private def checkAStep (m a acc : ℕ) (ac : ACert) : Option ℕ :=
  if a * a ≤ m then
    match checkACert m a ac with
    | none => none
    | some c => some (acc + c)
  else none

private def checkAllA1 (m : ℕ) : ℕ → ℕ → List ACert → Option ℕ
  | a, acc, [] => if a * a + (a + 2) * (a + 2) + (a + 4) * (a + 4) > m then some acc else none
  | a, acc, ac :: rest =>
    if a * a ≤ m then
      match checkACert m a ac with
      | none => none
      | some c => checkAllA1 m (a + 2) (acc + c) rest
    else none

private def checkAllA (m : ℕ) : ℕ → ℕ → List ACert → Option ℕ
  | a, acc, [] => checkAllA1 m a acc []
  | a, acc, [ac1] => checkAllA1 m a acc [ac1]
  | a, acc, [ac1, ac2] => checkAllA1 m a acc [ac1, ac2]
  | a, acc, [ac1, ac2, ac3] => checkAllA1 m a acc [ac1, ac2, ac3]
  | a, acc, ac1 :: ac2 :: ac3 :: ac4 :: rest =>
    match checkAStep m a acc ac1 with
    | none => none
    | some s1 => match checkAStep m (a + 2) s1 ac2 with
      | none => none
      | some s2 => match checkAStep m (a + 4) s2 ac3 with
        | none => none
        | some s3 => match checkAStep m (a + 6) s3 ac4 with
          | none => none
          | some s4 => checkAllA m (a + 8) s4 rest

private lemma checkAllA1_cons (m a acc : ℕ) (ac : ACert) (rest : List ACert) :
    checkAllA1 m a acc (ac :: rest) =
      match checkAStep m a acc ac with
      | none => none
      | some s => checkAllA1 m (a + 2) s rest := by
  simp only [checkAllA1, checkAStep]
  by_cases h : a * a ≤ m
  · simp only [h, ↓reduceIte]
    cases checkACert m a ac <;> rfl
  · simp [h]

private lemma checkAllA_eq_1 (m : ℕ) :
    ∀ (l : List ACert) (a acc : ℕ), checkAllA m a acc l = checkAllA1 m a acc l
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | [_, _], _, _ => rfl
  | [_, _, _], _, _ => rfl
  | ac1 :: ac2 :: ac3 :: ac4 :: rest, a, acc => by
      rw [checkAllA, checkAllA1_cons]
      cases checkAStep m a acc ac1 with
      | none => rfl
      | some s1 =>
        dsimp only; rw [checkAllA1_cons]
        cases checkAStep m (a + 2) s1 ac2 with
        | none => rfl
        | some s2 =>
          dsimp only; rw [checkAllA1_cons]
          cases checkAStep m (a + 4) s2 ac3 with
          | none => rfl
          | some s3 =>
            dsimp only; rw [checkAllA1_cons]
            cases checkAStep m (a + 6) s3 ac4 with
            | none => rfl
            | some s4 => dsimp only; exact checkAllA_eq_1 m rest (a + 8) s4
termination_by l => l.length

private def triplesFrom (m aMin : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc aMin m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun t =>
    t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2 % 2 = 1 ∧
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m)

private lemma checkAllA1_sound {m : ℕ} (hmod8 : m % 8 = 3) :
    ∀ (l : List ACert) (a acc out : ℕ), a % 2 = 1 →
      checkAllA1 m a acc l = some out →
      out = acc + (triplesFrom m a).card := by
  intro l
  induction l with
  | nil =>
    intro a acc out ha_odd h
    simp only [checkAllA1] at h
    split_ifs at h with hgt
    simp only [Option.some.injEq] at h
    have hemp : triplesFrom m a = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨x, y, z⟩ ht
      simp only [triplesFrom, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
      have hy : a + 2 ≤ y := by omega
      have hz : a + 4 ≤ z := by omega
      have hx2 : a * a ≤ x ^ 2 := by rw [sq]; exact Nat.mul_le_mul ht.1.1.1 ht.1.1.1
      have hy2 : (a + 2) * (a + 2) ≤ y ^ 2 := by rw [sq]; exact Nat.mul_le_mul hy hy
      have hz2 : (a + 4) * (a + 4) ≤ z ^ 2 := by rw [sq]; exact Nat.mul_le_mul hz hz
      omega
    rw [hemp, Finset.card_empty, add_zero, h]
  | cons ac rest ih =>
    intro a acc out ha_odd h
    simp only [checkAllA1] at h
    split_ifs at h with hasq
    cases hc : checkACert m a ac with
    | none => rw [hc] at h; simp at h
    | some c =>
      rw [hc] at h
      have hc_eq : c = (pairsForA m a (a + 2)).card :=
        checkACert_sound hmod8 ha_odd (by rwa [sq]) hc
      have hrec := ih (a + 2) (acc + c) out (by omega) h
      have hbij : (triplesFrom m a).card = (pairsForA m a (a + 2)).card + (triplesFrom m (a + 2)).card := by
        have hunion : triplesFrom m a =
            (pairsForA m a (a + 2)).image (fun p => (a, p.1, p.2)) ∪ triplesFrom m (a + 2) := by
          ext ⟨x, y, z⟩
          simp only [triplesFrom, pairsForA, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩, hxodd, hyodd, hzodd, hxy, hyz, hsum⟩
            by_cases hxa : x = a
            · left
              subst hxa
              exact ⟨(y, z), ⟨⟨⟨by omega, hy2⟩, ⟨hz1, hz2⟩⟩, hyodd, hzodd, hyz, hsum⟩, rfl, rfl, rfl⟩
            · right
              exact ⟨⟨⟨by omega, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩, hxodd, hyodd, hzodd, hxy, hyz, hsum⟩
          · rintro (⟨⟨y', z'⟩, ⟨⟨⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩, hyodd, hzodd, hyz, hsum⟩, rfl, rfl, rfl⟩ |
                    ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩, hxodd, hyodd, hzodd, hxy, hyz, hsum⟩)
            · exact ⟨⟨⟨le_refl a, by nlinarith⟩, ⟨by omega, hy2⟩, ⟨hz1, hz2⟩⟩,
                ha_odd, hyodd, hzodd, by omega, hyz, hsum⟩
            · exact ⟨⟨⟨by omega, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩,
                hxodd, hyodd, hzodd, hxy, hyz, hsum⟩
        have hdisj : Disjoint ((pairsForA m a (a + 2)).image (fun p => (a, p.1, p.2)))
                              (triplesFrom m (a + 2)) := by
          rw [Finset.disjoint_left]
          rintro ⟨x, y, z⟩ h1 h2
          simp only [Finset.mem_image, Prod.mk.injEq] at h1
          rcases h1 with ⟨_, _, rfl, _, _⟩
          simp only [triplesFrom, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h2
          omega
        have hinj : Function.Injective (fun p : ℕ × ℕ => (a, p.1, p.2)) := by
          intro p1 p2 h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2
        rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj]
      omega

private def checkSegA1 (m : ℕ) : ℕ → ℕ → List ACert → Option ℕ
  | _, acc, [] => some acc
  | a, acc, ac :: rest =>
    match checkAStep m a acc ac with
    | none => none
    | some s => checkSegA1 m (a + 2) s rest

private def checkSegA (m : ℕ) : ℕ → ℕ → List ACert → Option ℕ
  | _, acc, [] => some acc
  | a, acc, [ac1] => checkAStep m a acc ac1
  | a, acc, [ac1, ac2] =>
      match checkAStep m a acc ac1 with
      | none => none
      | some s1 => checkAStep m (a + 2) s1 ac2
  | a, acc, [ac1, ac2, ac3] =>
      match checkAStep m a acc ac1 with
      | none => none
      | some s1 =>
        match checkAStep m (a + 2) s1 ac2 with
        | none => none
        | some s2 => checkAStep m (a + 4) s2 ac3
  | a, acc, ac1 :: ac2 :: ac3 :: ac4 :: rest =>
      match checkAStep m a acc ac1 with
      | none => none
      | some s1 =>
        match checkAStep m (a + 2) s1 ac2 with
        | none => none
        | some s2 =>
          match checkAStep m (a + 4) s2 ac3 with
          | none => none
          | some s3 =>
            match checkAStep m (a + 6) s3 ac4 with
            | none => none
            | some s4 => checkSegA m (a + 8) s4 rest

private lemma checkSegA_eq_1 (m : ℕ) :
    ∀ (l : List ACert) (a acc : ℕ), checkSegA m a acc l = checkSegA1 m a acc l
  | [], _, _ => rfl
  | [ac1], a, acc => by simp only [checkSegA, checkSegA1]; cases checkAStep m a acc ac1 <;> rfl
  | [ac1, ac2], a, acc => by
      simp only [checkSegA, checkSegA1]
      cases checkAStep m a acc ac1 with
      | none => rfl
      | some s1 => dsimp only; cases checkAStep m (a + 2) s1 ac2 <;> rfl
  | [ac1, ac2, ac3], a, acc => by
      simp only [checkSegA, checkSegA1]
      cases checkAStep m a acc ac1 with
      | none => rfl
      | some s1 =>
        dsimp only
        cases checkAStep m (a + 2) s1 ac2 with
        | none => rfl
        | some s2 => dsimp only; cases checkAStep m (a + 4) s2 ac3 <;> rfl
  | ac1 :: ac2 :: ac3 :: ac4 :: rest, a, acc => by
      simp only [checkSegA, checkSegA1]
      cases checkAStep m a acc ac1 with
      | none => rfl
      | some s1 =>
        dsimp only
        cases checkAStep m (a + 2) s1 ac2 with
        | none => rfl
        | some s2 =>
          dsimp only
          cases checkAStep m (a + 4) s2 ac3 with
          | none => rfl
          | some s3 =>
            dsimp only
            cases checkAStep m (a + 6) s3 ac4 with
            | none => rfl
            | some s4 => dsimp only; exact checkSegA_eq_1 m rest (a + 8) s4
termination_by l => l.length

private lemma checkAllA1_of_seg (m : ℕ) :
    ∀ (l1 l2 : List ACert) (a acc s : ℕ),
      checkSegA1 m a acc l1 = some s →
      checkAllA1 m a acc (l1 ++ l2) = checkAllA1 m (a + 2 * l1.length) s l2
  | [], l2, a, acc, s, h => by
      simp only [checkSegA1, Option.some.injEq] at h
      subst h; simp
  | ac :: rest, l2, a, acc, s, h => by
      simp only [checkSegA1] at h
      cases hs : checkAStep m a acc ac with
      | none => rw [hs] at h; simp at h
      | some s1 =>
        rw [hs] at h
        rw [List.cons_append, checkAllA1_cons, hs]
        dsimp only
        rw [checkAllA1_of_seg m rest l2 (a + 2) s1 s h]
        congr 1; simp; omega

private lemma checkAllA_tail {m a acc : ℕ} (hgt : a * a + (a + 2) * (a + 2) + (a + 4) * (a + 4) > m) :
    checkAllA1 m a acc [] = some acc := by
  simp [checkAllA1, hgt]

private lemma checkAllA_step {m a acc s b out : ℕ} {seg rest : List ACert}
    (hb : a + 2 * seg.length = b)
    (hseg : checkSegA m a acc seg = some s)
    (hrest : checkAllA1 m b s rest = some out) :
    checkAllA1 m a acc (seg ++ rest) = some out := by
  rw [checkAllA1_of_seg m seg rest a acc s (by rwa [← checkSegA_eq_1]), hb, hrest]

private lemma r_eq_of_cert {m n : ℕ} {l : List ACert} (hmod8 : m % 8 = 3)
    (h : checkAllA1 m 1 0 l = some n) : ¬ 4 ∣ m ∧ r m = n := by
  refine ⟨by intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega, ?_⟩
  have hcard := checkAllA1_sound hmod8 l 1 0 n (by decide) h
  have heq : triplesFrom m 1 =
      (Finset.Icc 1 m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun t =>
        t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m) := by
    ext ⟨x, y, z⟩
    simp only [triplesFrom, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨hmem, _, _, _, h1, h2, h3⟩; exact ⟨hmem, h1, h2, h3⟩
    · rintro ⟨hmem, h1, h2, h3⟩
      obtain ⟨hx, hy, hz⟩ := all_odd_of_mod8 hmod8 h3
      exact ⟨hmem, hx, hy, hz, h1, h2, h3⟩
  unfold r
  rw [← heq]
  omega

private theorem case_1 : ¬ 4 ∣ 1507 ∧ r 1507 = 1 := by
  have hs0 : checkSegA 1507 1 0 [.p 3 0,.p 7 0,.p 3 0,.s [37],.p 23 0,.p 7 0,.p 3 0,.s [31],.p 3 0,.p 3 0] = some 1 := by rfl
  have htail : checkAllA1 1507 21 1 [] = some 1 := checkAllA_tail (by omega)
  have ha0 := checkAllA_step (b := 21) (by rfl) hs0 htail
  exact r_eq_of_cert (by decide) ha0

private theorem case_2 : ¬ 4 ∣ 4323 ∧ r 4323 = 2 := by
  have hs0 : checkSegA 4323 1 0 [.s [65,55],.p 3 0,.p 7 0,.s [64,50],.p 3 0,.p 11 0,.p 31 0,.p 3 0,.s [60],.p 7 0,.p 3 0,.p 7 0,.s [54],.p 3 0,.s [50],.s [47],.p 3 0,.s [41]] = some 2 := by rfl
  have htail : checkAllA1 4323 37 2 [] = some 2 := checkAllA_tail (by omega)
  have ha0 := checkAllA_step (b := 37) (by rfl) hs0 htail
  exact r_eq_of_cert (by decide) ha0

private theorem case_3 : ¬ 4 ∣ 5947 ∧ r 5947 = 3 := by
  have hs0 : checkSegA 5947 1 0 [.p 3 0,.s [76,67],.p 7 0,.p 3 0,.p 7 0,.p 3 0,.p 3 1,.s [73,57],.p 3 0,.p 3 0,.s [70],.p 7 0,.p 3 0,.s [66],.p 3 0,.s [62],.p 7 0,.p 3 0,.p 3 0,.s [52]] = some 3 := by rfl
  have hs1 : checkSegA 5947 41 3 [.p 3 1] = some 3 := by rfl
  have htail : checkAllA1 5947 43 3 [] = some 3 := checkAllA_tail (by omega)
  have ha1 := checkAllA_step (b := 43) (by rfl) hs1 htail
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_4 : ¬ 4 ∣ 10707 ∧ r 10707 = 4 := by
  have hs0 : checkSegA 10707 1 0 [.s [103,97,78],.p 3 0,.s [103,95,75],.s [102,94],.p 3 0,.p 67 0,.p 11 0,.p 3 0,.s [100,88],.p 7 0,.p 3 0,.p 7 0,.s [96,81],.p 3 0,.s [94,76],.p 11 0,.p 3 0,.p 11 0,.p 7 0,.p 3 0] = some 4 := by rfl
  have hs1 : checkSegA 10707 41 4 [.s [84],.p 43 0,.p 3 0,.p 7 0,.s [75],.p 3 0,.p 11 0,.p 23 0,.p 3 0] = some 4 := by rfl
  have htail : checkAllA1 10707 59 4 [] = some 4 := checkAllA_tail (by omega)
  have ha1 := checkAllA_step (b := 59) (by rfl) hs1 htail
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_5 : ¬ 4 ∣ 19723 ∧ r 19723 = 5 := by
  have hs0 : checkSegA 19723 1 0 [.p 3 0,.s [140,135,122],.p 3 0,.s [139,134,119],.p 7 0,.s [139,132,116],.p 3 0,.s [138,130,113],.p 3 0,.p 3 0,.p 31 0,.p 3 0,.s [135,124,104],.s [134,123,101],.s [133,122,99],.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 19 0] = some 5 := by rfl
  have hs1 : checkSegA 19723 41 5 [.p 3 0,.p 3 1,.s [124,107],.p 7 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [113],.p 3 0,.p 7 0,.s [107],.p 3 1,.p 3 0,.s [99],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 7 0] = some 5 := by rfl
  have htail : checkAllA1 19723 81 5 [] = some 5 := checkAllA_tail (by omega)
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 htail
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_6 : ¬ 4 ∣ 30067 ∧ r 30067 = 6 := by
  have hs0 : checkSegA 30067 1 0 [.p 3 0,.p 7 0,.s [173,168,158,139],.p 3 0,.p 11 0,.p 3 0,.p 11 0,.p 43 0,.p 3 0,.p 3 0,.s [170,163,148,124],.p 3 1,.p 3 0,.s [168,160,143],.p 3 0,.p 3 1,.s [166,156,138],.p 3 0,.p 3 0,.p 7 0] = some 3 := by rfl
  have hs1 : checkSegA 30067 41 3 [.p 19 0,.p 3 0,.p 7 0,.p 3 0,.s [158,144,120],.p 31 0,.p 3 0,.p 3 0,.p 11 0,.p 7 0,.p 3 0,.s [147,129],.p 3 0,.s [144,124],.s [142,121],.p 3 0,.p 3 0,.s [136,112],.s [133],.p 3 0] = some 6 := by rfl
  have hs2 : checkSegA 30067 81 6 [.p 7 0,.p 3 0,.p 3 2,.p 7 0,.p 3 0,.p 3 0,.s [111],.p 7 0,.p 3 0] = some 6 := by rfl
  have htail : checkAllA1 30067 99 6 [] = some 6 := checkAllA_tail (by omega)
  have ha2 := checkAllA_step (b := 99) (by rfl) hs2 htail
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_7 : ¬ 4 ∣ 34483 ∧ r 34483 = 7 := by
  have hs0 : checkSegA 34483 1 0 [.p 3 0,.p 11 0,.p 3 0,.s [185,180,170,153],.p 103 0,.p 23 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [183,176,162,141],.p 3 0,.p 11 0,.p 7 0,.p 3 1,.p 3 0,.p 59 0,.p 3 0,.p 3 0,.s [176,166,148]] = some 3 := by rfl
  have hs1 : checkSegA 34483 41 3 [.p 3 0,.s [174,163,144],.s [173,161,141],.p 11 0,.p 3 0,.p 19 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.s [163,147],.p 11 0,.s [160,143],.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 47 0,.p 3 0,.p 3 1] = some 6 := by rfl
  have hs2 : checkSegA 34483 81 6 [.p 23 0,.p 3 1,.p 3 0,.s [137],.p 3 0,.p 3 0,.s [129],.p 3 0,.p 7 0,.p 7 0,.p 19 0,.p 3 0,.s [109]] = some 7 := by rfl
  have htail : checkAllA1 34483 107 7 [] = some 7 := checkAllA_tail (by omega)
  have ha2 := checkAllA_step (b := 107) (by rfl) hs2 htail
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_8 : ¬ 4 ∣ 47107 ∧ r 47107 = 8 := by
  have hs0 : checkSegA 47107 1 0 [.s [217,214,206,193,173],.s [216,213,205,192,171],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 11 0,.s [215,210,199,183,158],.s [215,209,198,181,156],.s [214,208,197,180,154],.p 3 0,.p 3 0,.s [213,206,194,175],.p 3 0,.p 3 0,.p 7 0,.s [210,202,188,167],.p 3 1,.p 23 0] = some 5 := by rfl
  have hs1 : checkSegA 47107 41 5 [.p 3 0,.p 3 0,.s [207,197,181,156],.p 3 0,.p 3 0,.p 7 0,.p 23 0,.p 31 0,.s [200,188,169],.p 3 0,.p 3 0,.s [197,183,162],.p 3 0,.p 3 0,.p 31 0,.p 3 1,.p 11 0,.p 7 0,.p 3 0,.p 3 0] = some 7 := by rfl
  have hs2 : checkSegA 47107 81 7 [.p 11 0,.p 3 0,.p 3 0,.s [177,157],.p 7 0,.p 3 1,.p 7 0,.p 3 0,.p 3 0,.p 23 0,.p 3 0,.p 3 0,.s [156],.p 7 0,.p 19 0,.s [148],.p 3 0,.p 3 0,.p 11 0,.p 3 0] = some 8 := by rfl
  have hs3 : checkSegA 47107 121 8 [.p 3 0,.p 59 0] = some 8 := by rfl
  have htail : checkAllA1 47107 125 8 [] = some 8 := checkAllA_tail (by omega)
  have ha3 := checkAllA_step (b := 125) (by rfl) hs3 htail
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_9 : ¬ 4 ∣ 58843 ∧ r 58843 = 9 := by
  have hs0 : checkSegA 58843 1 0 [.p 7 0,.p 23 0,.p 3 0,.p 3 0,.p 11 0,.p 3 0,.p 3 0,.p 7 0,.s [241,236,227,212,192],.s [240,235,226,211,190],.s [240,235,225,210,188],.p 3 0,.p 3 0,.s [239,233,222,206,182],.p 3 0,.p 3 0,.p 67 0,.p 3 1,.p 31 0,.s [235,228,215,196]] = some 4 := by rfl
  have hs1 : checkSegA 58843 41 4 [.p 3 0,.p 3 0,.s [233,224,210,190],.p 3 0,.p 3 0,.s [231,221,206,184],.p 11 0,.p 7 0,.p 7 0,.p 3 0,.p 3 0,.s [225,213,195,170],.p 3 0,.p 3 0,.p 7 0,.s [220,206,187],.p 3 1,.p 11 0,.p 3 0,.p 3 0] = some 8 := by rfl
  have hs2 : checkSegA 58843 81 8 [.s [213,197,175],.p 3 0,.p 3 0,.p 31 0,.p 3 1,.s [204,186,160],.s [202,184],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [190,168],.s [188,165],.s [186,162],.p 7 0,.p 3 0,.p 3 0,.p 107 0,.p 3 0] = some 9 := by rfl
  have hs3 : checkSegA 58843 121 9 [.p 3 0,.p 11 0,.s [164],.p 3 1,.s [158],.p 3 0,.p 3 0,.p 23 0,.p 3 0] = some 9 := by rfl
  have htail : checkAllA1 58843 139 9 [] = some 9 := checkAllA_tail (by omega)
  have ha3 := checkAllA_step (b := 139) (by rfl) hs3 htail
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_10 : ¬ 4 ∣ 77683 ∧ r 77683 = 10 := by
  have hs0 : checkSegA 77683 1 0 [.p 3 0,.p 71 0,.p 3 0,.p 19 0,.p 7 0,.p 31 0,.p 3 0,.s [277,273,266,254,237,214],.p 3 0,.p 3 0,.p 11 0,.p 3 0,.p 3 1,.s [275,270,261,247,228,203],.p 3 1,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [272,266,255,239,218]] = some 4 := by rfl
  have hs1 : checkSegA 77683 41 4 [.p 3 0,.p 11 0,.p 11 0,.p 7 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [266,257,243,224,198],.p 3 0,.p 7 0,.s [263,253,238,218],.p 7 0,.p 3 0,.s [260,249,233,212],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.s [254,242,224,200]] = some 7 := by rfl
  have hs2 : checkSegA 77683 81 7 [.p 43 0,.p 19 0,.p 3 0,.p 11 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.s [241,226,204],.s [240,224,201],.p 23 0,.p 3 0,.s [234,217,193],.p 3 0,.p 3 0,.p 11 0,.p 3 0,.s [225,205],.s [223,202],.s [221,200]] = some 9 := by rfl
  have hs3 : checkSegA 77683 121 9 [.p 3 0,.s [216,194],.p 3 0,.p 3 0,.p 23 0,.p 3 0,.p 3 1,.p 7 0,.p 3 1,.p 3 0,.s [193],.p 3 0,.p 3 0,.s [184],.p 3 0,.s [177],.p 11 0,.p 11 0,.p 3 0] = some 10 := by rfl
  have htail : checkAllA1 77683 159 10 [] = some 10 := checkAllA_tail (by omega)
  have ha3 := checkAllA_step (b := 159) (by rfl) hs3 htail
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_11 : ¬ 4 ∣ 111763 ∧ r 111763 = 11 := by
  have hs0 : checkSegA 111763 1 0 [.p 7 0,.p 71 0,.p 3 0,.p 3 0,.p 19 0,.p 3 0,.p 3 0,.p 7 0,.p 11 0,.p 3 1,.s [332,329,322,311,297,278,255],.p 3 0,.p 3 0,.p 11 0,.p 3 0,.p 3 0,.s [330,325,317,305,290,269,243],.p 3 1,.s [329,324,315,303,287,266,238],.p 11 0] = some 3 := by rfl
  have hs1 : checkSegA 111763 41 3 [.p 3 0,.p 3 0,.s [327,321,312,298,281,258],.p 3 0,.p 3 0,.s [326,319,308,294,276,252],.s [325,318,307,293,274,250],.p 7 0,.p 7 0,.p 3 0,.p 3 0,.s [321,313,301,286,265,239],.p 3 0,.p 3 0,.p 7 0,.s [318,309,296,279,257],.s [317,308,295,277,255],.s [316,307,293,276,253],.p 3 0,.p 3 0] = some 8 := by rfl
  have hs2 : checkSegA 111763 81 8 [.p 23 0,.p 3 0,.p 3 0,.p 59 0,.s [309,297,282,262,236],.s [307,296,280,260,233],.p 11 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 11 0,.s [297,283,265,241],.p 31 0,.p 7 0,.p 3 0,.p 3 0,.s [289,274,254,227],.p 3 0] = some 10 := by rfl
  have hs3 : checkSegA 111763 121 10 [.p 3 0,.p 19 0,.s [282,266,244],.p 3 1,.p 199 0,.p 3 0,.p 3 0,.s [273,254,230],.p 3 0,.p 3 0,.p 7 0,.p 3 1,.s [262,242,214],.s [260,239],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 11 0] = some 11 := by rfl
  have hs4 : checkSegA 111763 161 11 [.p 19 0,.s [240,215],.p 43 0,.p 3 0,.p 3 0,.p 11 1,.p 3 0,.p 3 0,.p 131 0,.p 43 0,.p 3 1,.p 7 0,.p 3 0,.p 3 0,.s [198],.p 3 0] = some 11 := by rfl
  have htail : checkAllA1 111763 193 11 [] = some 11 := checkAllA_tail (by omega)
  have ha4 := checkAllA_step (b := 193) (by rfl) hs4 htail
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_12 : ¬ 4 ∣ 106723 ∧ r 106723 = 12 := by
  have hs0 : checkSegA 106723 1 0 [.s [326,324,319,311,299,283,262,234],.s [326,324,319,310,298,281,260,232],.p 3 0,.p 3 0,.p 71 0,.p 3 0,.p 3 0,.p 7 0,.s [325,322,315,305,291,272,248],.p 19 0,.p 11 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [323,318,309,297,281,260,232],.s [322,317,308,296,279,258],.p 3 1,.p 23 0] = some 4 := by rfl
  have hs1 : checkSegA 106723 41 4 [.p 3 0,.p 3 0,.p 11 0,.p 3 0,.p 3 0,.p 79 0,.p 23 0,.p 7 0,.p 7 0,.p 3 0,.p 3 0,.p 83 0,.p 3 0,.p 3 0,.p 7 0,.p 3 1,.p 43 0,.s [308,298,284,266,243],.p 3 0,.p 3 0] = some 5 := by rfl
  have hs2 : checkSegA 106723 81 5 [.s [305,294,280,261,235],.p 3 0,.p 3 0,.p 11 0,.p 11 0,.p 3 1,.s [298,286,269,248],.p 3 0,.p 3 0,.p 23 0,.p 3 0,.p 3 0,.p 59 0,.p 67 0,.p 11 0,.p 7 0,.p 3 0,.p 3 0,.s [280,265,244],.p 3 0] = some 8 := by rfl
  have hs3 : checkSegA 106723 121 8 [.p 3 0,.s [275,258,236],.p 3 1,.p 7 0,.s [270,252,228],.p 3 0,.p 3 0,.s [264,244,219],.p 3 0,.p 3 0,.p 7 0,.s [255,234],.s [253,231],.s [250,228],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 43 0] = some 12 := by rfl
  have hs4 : checkSegA 106723 161 12 [.s [232,206],.s [230,203],.s [227],.p 3 0,.p 3 0,.p 19 0,.p 3 0,.p 3 0,.p 11 0,.s [204],.p 7 0,.p 7 0,.p 3 0] = some 12 := by rfl
  have htail : checkAllA1 106723 187 12 [] = some 12 := checkAllA_tail (by omega)
  have ha4 := checkAllA_step (b := 187) (by rfl) hs4 htail
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_13 : ¬ 4 ∣ 126043 ∧ r 126043 = 13 := by
  have hs0 : checkSegA 126043 1 0 [.p 3 0,.s [354,353,348,340,329,314,295,271],.s [354,352,347,339,328,313,293,269],.p 3 0,.s [354,352,346,338,326,311,291,265],.p 3 0,.p 3 2,.p 7 0,.p 3 0,.p 3 0,.s [353,350,343,333,320,303,281,254],.p 19 0,.p 3 0,.p 7 0,.p 3 0,.s [352,347,340,329,314,296,272],.s [351,347,339,328,313,294,270],.p 3 0,.p 3 0,.p 23 0] = some 8 := by rfl
  have hs1 : checkSegA 126043 41 8 [.p 3 1,.p 3 0,.p 59 0,.p 3 0,.s [347,341,332,319,302,281,254],.p 11 0,.p 3 0,.p 3 0,.p 7 1,.p 11 0,.p 3 0,.p 67 0,.p 3 0,.p 3 1,.p 7 0,.p 3 0,.p 3 0,.s [338,329,317,300,279,253],.s [337,328,315,299,277,250],.p 3 0] = some 8 := by rfl
  have hs2 : checkSegA 126043 81 8 [.p 11 0,.p 3 0,.p 7 0,.s [332,322,308,290,267],.p 3 0,.p 3 0,.p 79 0,.p 3 1,.p 3 0,.p 7 0,.p 3 0,.s [323,310,294,273,247],.p 131 0,.p 3 0,.p 3 0,.p 7 0,.p 7 0,.p 3 0,.p 11 0,.p 3 0] = some 11 := by rfl
  have hs3 : checkSegA 126043 121 11 [.p 3 1,.s [308,293,274,249],.p 3 0,.p 3 0,.p 19 0,.p 23 0,.p 3 0,.p 31 0,.p 3 0,.s [294,277,254],.p 7 0,.p 3 0,.p 3 0,.p 11 0,.s [284,265,240],.p 3 0,.p 7 0,.p 3 0,.p 43 0,.p 83 0] = some 12 := by rfl
  have hs4 : checkSegA 126043 161 12 [.p 3 0,.p 3 0,.s [266,243],.p 7 0,.p 3 0,.s [258,234],.p 3 0,.p 19 0,.p 23 0,.p 3 0,.p 3 0,.p 7 0,.s [238],.p 3 0,.s [232],.p 3 0,.s [225],.p 7 0,.p 3 0,.p 3 0] = some 13 := by rfl
  have hs5 : checkSegA 126043 201 13 [.s [210]] = some 13 := by rfl
  have htail : checkAllA1 126043 203 13 [] = some 13 := checkAllA_tail (by omega)
  have ha5 := checkAllA_step (b := 203) (by rfl) hs5 htail
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_14 : ¬ 4 ∣ 166147 ∧ r 166147 = 14 := by
  have hs0 : checkSegA 166147 1 0 [.p 3 0,.p 7 0,.p 11 0,.p 3 0,.p 43 0,.p 3 0,.s [407,404,399,391,381,367,350,329,304],.p 23 0,.p 3 0,.p 3 0,.s [406,403,397,389,378,363,345,323,296],.p 3 1,.p 3 0,.p 11 0,.p 3 0,.p 3 1,.s [404,400,394,384,372,356,336,313],.p 3 0,.p 3 0,.p 7 0] = some 4 := by rfl
  have hs1 : checkSegA 166147 41 4 [.s [403,398,391,380,367,351,330,305],.p 3 0,.p 7 0,.p 3 0,.p 11 0,.s [400,395,387,375,361,343,321,294],.p 3 0,.p 3 0,.p 79 0,.p 7 0,.p 3 0,.p 131 0,.p 3 0,.p 7 0,.p 19 0,.p 3 0,.p 3 0,.p 83 0,.p 23 0,.p 3 0] = some 5 := by rfl
  have hs2 : checkSegA 166147 81 5 [.p 7 0,.p 3 0,.s [389,380,368,354,335,312,284],.p 7 0,.p 3 0,.p 3 0,.p 11 0,.p 7 0,.p 3 0,.s [382,372,359,342,322,297],.p 3 0,.s [380,369,356,339,318,292],.s [379,368,354,337,316,289],.p 3 0,.p 3 0,.s [375,364,349,331,309,281],.s [374,363,348,329,307,278],.p 3 0,.p 31 0,.p 3 0] = some 10 := by rfl
  have hs3 : checkSegA 166147 121 10 [.p 19 0,.p 23 0,.p 3 0,.p 3 0,.p 7 0,.p 3 1,.p 3 0,.s [359,345,327,305,278],.p 3 0,.p 3 1,.s [354,340,321,298],.p 3 0,.p 3 0,.s [349,334,314,290],.p 11 0,.p 3 0,.p 23 0,.p 3 0,.p 7 0,.p 11 0] = some 12 := by rfl
  have hs4 : checkSegA 166147 161 12 [.p 3 0,.p 3 0,.p 7 0,.s [331,312,289],.p 3 0,.p 11 0,.p 3 0,.s [322,303,278],.s [320,300,275],.p 3 0,.p 3 0,.p 19 0,.p 3 1,.p 3 0,.s [306,284],.p 3 0,.p 3 1,.s [298,275],.p 3 0,.p 3 0] = some 13 := by rfl
  have hs5 : checkSegA 166147 201 13 [.s [290,265],.p 11 0,.p 3 0,.p 7 0,.p 3 0,.s [276,248],.p 7 0,.p 3 0,.p 3 0,.s [263],.p 7 1,.p 3 0,.p 11 0,.p 3 0,.s [245],.s [241],.p 3 0] = some 14 := by rfl
  have htail : checkAllA1 166147 235 14 [] = some 14 := checkAllA_tail (by omega)
  have ha5 := checkAllA_step (b := 235) (by rfl) hs5 htail
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_15 : ¬ 4 ∣ 164803 ∧ r 164803 = 15 := by
  have hs0 : checkSegA 164803 1 0 [.p 3 0,.p 7 0,.p 3 0,.s [405,403,399,392,382,369,352,332,307],.s [405,403,398,391,381,368,351,330,305],.p 7 0,.p 3 0,.p 19 0,.p 3 0,.p 3 0,.p 11 0,.p 3 0,.p 7 0,.s [404,400,394,385,373,358,339,316,287],.s [403,399,393,384,372,357,337,314],.p 3 0,.p 23 0,.p 3 0,.p 3 0,.p 7 0] = some 3 := by rfl
  have hs1 : checkSegA 164803 41 3 [.p 3 0,.p 11 0,.p 11 0,.p 3 1,.p 3 0,.s [399,393,385,374,359,341,319,292],.p 3 0,.p 3 0,.s [397,391,382,370,355,337,313,285],.p 3 0,.p 3 1,.p 47 0,.p 11 0,.p 3 0,.s [393,386,376,363,347,326,301],.p 3 0,.p 3 0,.s [391,383,373,359,342,320,294],.p 3 0,.p 23 0] = some 6 := by rfl
  have hs2 : checkSegA 164803 81 6 [.p 7 0,.p 31 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 163 0,.p 3 0,.s [381,371,358,342,322,297],.p 19 0,.p 3 1,.p 3 0,.p 23 0,.p 3 0,.p 3 0,.p 11 0,.p 3 0,.p 3 1,.s [370,358,342,323,300],.s [368,356,341,321,297]] = some 9 := by rfl
  have hs3 : checkSegA 164803 121 9 [.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 11 0,.p 83 0,.p 7 0,.p 3 0,.s [352,338,319,296],.p 3 0,.p 3 0,.s [347,332,312,288],.p 3 0,.p 7 1,.p 11 0,.p 11 0,.p 3 0,.s [337,319,298,271]] = some 12 := by rfl
  have hs4 : checkSegA 164803 161 12 [.p 3 0,.p 3 0,.p 7 0,.p 3 0,.s [327,308,284],.p 7 0,.p 59 0,.p 3 0,.p 11 0,.p 3 0,.p 3 0,.s [311,290,263],.p 3 0,.s [306,284,256],.s [304,281],.s [301,278],.p 3 0,.s [296,272],.p 3 0,.p 3 0] = some 15 := by rfl
  have hs5 : checkSegA 164803 201 15 [.s [288,263],.p 3 0,.p 19 0,.p 7 0,.p 3 1,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 11 0,.p 3 0,.p 3 1,.s [250],.p 7 0,.p 3 0,.s [239]] = some 15 := by rfl
  have htail : checkAllA1 164803 233 15 [] = some 15 := checkAllA_tail (by omega)
  have ha5 := checkAllA_step (b := 233) (by rfl) hs5 htail
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_16 : ¬ 4 ∣ 222643 ∧ r 222643 = 16 := by
  have hs0 : checkSegA 222643 1 0 [.p 3 1,.s [471,470,466,460,452,442,428,412,393,369,342],.p 3 0,.p 3 0,.s [471,469,465,459,450,439,425,409,388,364,336],.p 3 0,.p 3 0,.p 7 0,.p 11 0,.s [471,468,463,456,447,435,420,402,381,356],.s [470,468,463,456,446,434,419,401,379,354],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [469,465,460,452,441,428,412,393,369,342],.s [469,465,459,451,440,427,411,391,368,340],.p 19 0,.p 11 0] = some 8 := by rfl
  have hs1 : checkSegA 222643 41 8 [.p 3 0,.p 3 0,.p 47 0,.p 3 0,.p 3 0,.s [466,461,454,444,432,417,400,378,352],.p 23 0,.p 3 1,.p 7 0,.p 3 0,.p 3 0,.p 31 0,.p 3 0,.p 3 0,.p 7 0,.p 7 0,.s [460,453,444,433,419,402,382,357],.p 19 0,.p 3 0,.p 3 0] = some 9 := by rfl
  have hs2 : checkSegA 222643 81 9 [.s [457,450,440,429,414,396,374,349],.p 3 0,.p 3 0,.s [455,447,437,425,409,391,368,342],.p 79 0,.s [453,445,435,422,406,387,364,337],.p 11 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 11 0,.p 3 1,.s [445,436,424,409,391,370,344],.p 7 0,.p 3 0,.p 3 0,.p 191 0,.p 3 0] = some 13 := by rfl
  have hs3 : checkSegA 222643 121 13 [.p 3 0,.p 31 0,.p 7 0,.p 7 0,.s [434,423,409,393,372,348],.p 3 0,.p 3 0,.p 179 0,.p 3 0,.p 3 0,.s [426,414,399,381,359,333],.p 47 0,.p 23 0,.s [422,410,394,375,352,324],.p 3 0,.p 3 0,.p 19 0,.p 3 0,.p 3 0,.p 11 0] = some 13 := by rfl
  have hs4 : checkSegA 222643 161 13 [.p 3 1,.p 3 1,.p 199 0,.p 3 0,.p 3 0,.p 11 0,.p 3 0,.p 3 0,.p 23 0,.s [397,381,361,337],.p 7 0,.p 7 0,.p 3 0,.p 3 0,.p 19 0,.p 3 0,.p 3 0,.p 7 0,.p 7 0,.s [377,358,335,307]] = some 14 := by rfl
  have hs5 : checkSegA 222643 201 14 [.s [375,356,333,304],.p 3 0,.p 3 0,.s [368,348,324],.p 3 0,.p 3 0,.p 151 0,.s [359,338,312],.p 3 1,.p 167 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [339,314],.p 47 0,.p 71 0,.p 7 0,.p 3 0] = some 15 := by rfl
  have hs6 : checkSegA 222643 241 15 [.p 3 0,.s [321,294],.p 3 0,.p 3 0,.p 31 0,.s [309],.p 7 0,.s [302],.p 3 0,.p 3 0,.s [292],.p 3 0,.p 3 0,.p 7 0,.p 3 1] = some 16 := by rfl
  have htail : checkAllA1 222643 271 16 [] = some 16 := checkAllA_tail (by omega)
  have ha6 := checkAllA_step (b := 271) (by rfl) hs6 htail
  have ha5 := checkAllA_step (b := 241) (by rfl) hs5 ha6
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_17 : ¬ 4 ∣ 217627 ∧ r 217627 = 17 := by
  have hs0 : checkSegA 217627 1 0 [.p 3 0,.s [466,465,461,455,447,436,422,406,386,363,334],.p 7 0,.p 3 0,.p 7 0,.p 3 0,.p 3 1,.p 71 0,.p 3 0,.p 3 0,.s [465,462,457,450,440,428,413,395,373,347],.p 7 0,.p 3 0,.p 11 0,.p 3 0,.s [464,460,455,447,436,423,407,388,364,337],.p 7 0,.p 3 0,.p 3 0,.p 19 0] = some 3 := by rfl
  have hs1 : checkSegA 217627 41 3 [.p 31 0,.p 3 0,.p 23 0,.p 3 0,.p 11 0,.p 7 0,.p 3 0,.p 3 0,.s [459,453,446,436,423,407,389,366,339],.s [458,453,445,435,422,406,387,364,337],.p 3 0,.s [457,451,443,433,420,403,384,360,332],.p 3 0,.p 3 1,.s [455,449,441,430,416,399,379,354],.p 3 0,.p 3 0,.p 7 0,.p 19 0,.p 3 0] = some 8 := by rfl
  have hs2 : checkSegA 217627 81 8 [.s [451,444,435,423,408,389,368,341],.p 3 0,.s [450,442,433,420,405,386,364,337],.p 127 0,.p 3 0,.p 3 0,.p 7 0,.p 3 1,.p 3 0,.s [444,436,424,411,394,373,349],.p 3 0,.p 7 0,.p 11 0,.p 3 0,.p 3 0,.s [438,429,417,402,383,361,335],.p 19 0,.p 3 0,.s [435,425,412,397,378,355,327],.p 3 0] = some 12 := by rfl
  have hs3 : checkSegA 217627 121 12 [.p 7 0,.p 103 0,.p 3 0,.p 3 0,.s [428,417,403,386,365,341],.p 7 0,.p 3 0,.p 7 0,.p 3 0,.p 23 0,.s [421,408,393,375,352,325],.p 3 0,.p 3 0,.s [416,404,388,368,345,317],.p 3 1,.p 3 0,.s [412,399,382,362,337],.p 3 0,.p 71 0,.p 7 0] = some 14 := by rfl
  have hs4 : checkSegA 217627 161 14 [.p 3 0,.p 3 0,.p 31 0,.p 83 0,.p 3 0,.p 11 0,.p 3 0,.p 3 1,.s [392,376,356,332],.p 3 0,.p 3 0,.p 23 0,.p 23 0,.p 3 0,.p 19 0,.p 3 0,.p 11 0,.s [375,356,333,306],.p 3 0,.p 3 0] = some 15 := by rfl
  have hs5 : checkSegA 217627 201 15 [.p 7 0,.s [366,346,322],.p 3 0,.p 31 0,.p 3 0,.p 59 0,.p 43 0,.p 3 0,.p 3 0,.p 7 0,.s [345,322,293],.p 3 0,.p 11 0,.p 3 0,.p 3 1,.p 23 0,.p 3 0,.p 3 0,.p 11 0,.s [320,293]] = some 16 := by rfl
  have hs6 : checkSegA 217627 241 16 [.p 3 0,.p 7 0,.p 3 0,.p 7 0,.s [304],.p 3 0,.p 3 0,.s [294],.p 3 1,.p 3 0,.p 7 0,.p 3 0,.p 19 0,.p 19 0] = some 17 := by rfl
  have htail : checkAllA1 217627 269 17 [] = some 17 := checkAllA_tail (by omega)
  have ha6 := checkAllA_step (b := 269) (by rfl) hs6 htail
  have ha5 := checkAllA_step (b := 241) (by rfl) hs5 ha6
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_18 : ¬ 4 ∣ 232243 ∧ r 232243 = 18 := by
  have hs0 : checkSegA 232243 1 0 [.p 3 0,.p 83 0,.p 7 0,.p 3 0,.p 23 0,.p 3 0,.s [481,479,475,468,460,448,435,418,398,374,346],.s [481,479,474,468,459,447,433,417,396,372,344],.p 3 0,.p 3 0,.s [480,478,473,466,457,445,430,413,392,367],.p 3 1,.p 3 0,.s [480,477,472,464,454,442,427,409,387,361],.p 3 0,.p 3 1,.p 7 0,.p 3 0,.p 3 0,.s [478,474,468,460,449,436,420,400,377,349]] = some 4 := by rfl
  have hs1 : checkSegA 232243 41 4 [.s [478,474,468,459,448,435,418,399,375,347],.p 3 0,.p 59 0,.p 3 0,.s [476,472,465,456,444,430,413,392,368],.p 7 0,.p 3 0,.p 3 0,.s [474,469,462,452,440,425,407,385,360],.p 71 0,.p 3 0,.p 311 0,.p 3 0,.s [472,466,458,447,434,418,399,376,349],.p 107 0,.p 3 0,.p 3 0,.p 7 0,.p 11 0,.p 3 0] = some 8 := by rfl
  have hs2 : checkSegA 232243 81 8 [.p 19 0,.p 3 0,.p 3 2,.s [465,458,448,436,421,403,381,355],.p 3 0,.p 3 0,.p 7 0,.s [462,454,444,431,415,396,373,346],.p 3 0,.p 11 0,.p 3 0,.p 7 0,.s [458,449,438,424,407,387,363,334],.p 3 0,.p 3 0,.s [455,445,434,419,402,381,356],.s [454,444,432,418,400,379,353],.p 3 0,.p 7 0,.p 3 0] = some 13 := by rfl
  have hs3 : checkSegA 232243 121 13 [.p 7 0,.s [448,438,425,410,391,368,341],.p 3 0,.p 3 0,.p 23 0,.p 3 1,.p 3 0,.p 7 0,.p 3 0,.p 3 1,.s [438,426,411,394,372,347],.p 3 0,.p 3 0,.p 19 0,.p 7 0,.p 3 0,.s [429,416,401,381,358,331],.p 3 0,.p 19 0,.p 7 0] = some 14 := by rfl
  have hs4 : checkSegA 232243 161 14 [.p 3 0,.p 3 0,.p 11 0,.s [419,404,387,366,340],.p 3 0,.s [416,401,383,361,335],.p 3 0,.p 23 0,.p 7 0,.p 3 0,.p 3 0,.s [405,389,369,346,317],.p 3 1,.p 3 0,.s [400,383,362,337],.p 3 0,.p 3 1,.s [394,376,355,329],.p 3 0,.p 3 0] = some 15 := by rfl
  have hs5 : checkSegA 232243 201 15 [.p 7 0,.s [386,367,344,316],.p 3 0,.s [381,362,338,310],.p 3 0,.s [377,357,333],.p 223 0,.p 3 0,.p 3 0,.p 7 0,.p 23 0,.p 3 0,.p 71 0,.p 3 0,.p 7 0,.p 11 0,.p 3 0,.p 3 0,.s [344,320],.p 23 0] = some 18 := by rfl
  have hs6 : checkSegA 232243 241 18 [.p 3 0,.p 7 0,.p 3 0,.p 7 0,.s [327,300],.p 3 0,.p 3 0,.s [318],.p 7 0,.p 3 0,.p 7 0,.p 3 0,.s [301],.p 23 0,.p 3 0,.p 3 0,.s [286],.p 7 0] = some 18 := by rfl
  have htail : checkAllA1 232243 277 18 [] = some 18 := checkAllA_tail (by omega)
  have ha6 := checkAllA_step (b := 277) (by rfl) hs6 htail
  have ha5 := checkAllA_step (b := 241) (by rfl) hs5 ha6
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_19 : ¬ 4 ∣ 289963 ∧ r 289963 = 19 := by
  have hs0 : checkSegA 289963 1 0 [.s [538,537,534,529,522,513,501,488,472,453,430,404],.p 7 0,.p 3 0,.p 3 0,.s [538,536,533,527,520,510,498,484,467,447,424,397],.p 3 0,.p 3 0,.s [538,536,532,526,518,508,496,481,463,443,419,391],.p 7 0,.p 3 1,.s [537,535,530,524,516,505,493,478,460,439,414,385],.p 3 0,.p 3 0,.p 11 0,.p 3 0,.p 3 0,.p 43 0,.p 3 1,.s [535,532,527,519,510,498,485,468,448,426,399],.p 7 0] = some 6 := by rfl
  have hs1 : checkSegA 289963 41 6 [.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 23 0,.p 7 0,.p 19 0,.s [532,527,521,512,501,488,472,454,433,407],.p 3 0,.p 3 0,.p 151 0,.p 3 0,.p 3 0,.s [529,524,516,507,495,481,464,445,422,395],.p 11 0,.p 7 0,.s [527,521,514,504,492,477,460,440,416,388],.p 3 0,.p 3 0] = some 9 := by rfl
  have hs2 : checkSegA 289963 81 9 [.p 7 0,.p 3 0,.p 3 0,.p 7 0,.s [523,516,507,497,483,468,449,427,402],.s [522,515,506,495,482,466,447,425,399],.p 11 0,.p 3 0,.p 3 0,.p 127 0,.p 3 0,.p 3 0,.p 11 0,.s [516,508,498,486,471,454,433,409,381],.p 7 0,.s [514,506,496,483,468,450,429,405,376],.p 3 0,.p 3 0,.p 107 0,.p 3 0] = some 11 := by rfl
  have hs3 : checkSegA 289963 121 11 [.p 3 0,.p 7 0,.s [508,499,487,473,457,438,415,388],.p 3 1,.s [506,496,485,470,454,434,411,383],.p 3 0,.p 3 0,.p 19 0,.p 3 0,.p 3 0,.p 83 0,.p 3 1,.p 67 0,.s [496,485,472,456,437,415,389],.p 3 0,.p 3 0,.s [492,481,467,451,431,409,382],.p 3 0,.p 3 0,.p 11 0] = some 15 := by rfl
  have hs4 : checkSegA 289963 161 15 [.s [487,475,460,443,423,399,371],.s [485,473,459,441,421,397,368],.p 7 1,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [476,462,446,427,405,379],.p 7 0,.p 3 1,.s [471,457,440,421,398,370],.p 3 0,.p 3 0,.p 23 0,.p 3 0,.p 3 0,.p 103 0,.p 3 1,.p 7 0] = some 16 := by rfl
  have hs5 : checkSegA 289963 201 16 [.s [456,440,422,400,374],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 7 0,.p 11 0,.p 103 0,.s [439,421,400,376],.p 3 0,.p 3 0,.p 23 0,.p 3 0,.p 3 0,.s [426,407,385,358],.s [424,405,382,355],.p 7 0,.p 11 0,.p 3 0] = some 18 := by rfl
  have hs6 : checkSegA 289963 241 18 [.p 3 0,.p 263 0,.p 3 0,.p 3 0,.p 7 0,.p 3 2,.s [401,378,352],.p 7 0,.p 3 0,.p 3 0,.s [390,367,338],.p 3 0,.p 3 0,.p 31 0,.p 7 0,.p 23 0,.s [373,348],.p 3 0,.p 3 0,.p 67 0] = some 19 := by rfl
  have hs7 : checkSegA 289963 281 19 [.p 3 0,.p 3 0,.s [355,327],.p 19 0,.p 3 1,.p 7 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 11 0,.p 3 1,.p 83 0] = some 19 := by rfl
  have htail : checkAllA1 289963 309 19 [] = some 19 := checkAllA_tail (by omega)
  have ha7 := checkAllA_step (b := 309) (by rfl) hs7 htail
  have ha6 := checkAllA_step (b := 281) (by rfl) hs6 ha7
  have ha5 := checkAllA_step (b := 241) (by rfl) hs5 ha6
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_20 : ¬ 4 ∣ 319243 ∧ r 319243 = 20 := by
  have hs0 : checkSegA 319243 1 0 [.p 3 0,.s [564,563,560,555,549,540,529,516,501,483,462,437,409],.p 3 0,.p 3 1,.p 19 0,.s [564,563,559,554,547,537,526,512,496,478,456,431,401],.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 11 0,.p 3 0,.p 31 0,.p 7 0,.s [563,560,556,549,541,530,518,503,485,465,441,414],.p 3 0,.p 271 0,.p 3 0,.p 3 0,.p 23 0] = some 1 := by rfl
  have hs1 : checkSegA 319243 41 1 [.p 3 0,.p 7 0,.p 11 0,.p 19 0,.p 3 0,.p 67 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 1,.s [557,553,546,537,527,514,499,481,460,436,408],.p 11 0,.p 3 0,.s [556,551,544,535,524,511,495,476,455,430,401],.p 3 0,.p 3 0,.s [554,549,541,532,521,507,491,472,450,424],.p 3 0,.s [553,547,540,530,518,504,488,469,446,420]] = some 6 := by rfl
  have hs2 : checkSegA 319243 81 6 [.p 79 0,.p 7 0,.p 3 0,.p 11 0,.p 3 0,.p 3 0,.s [549,542,534,523,510,495,477,456,432,404],.p 3 0,.p 7 0,.p 7 0,.p 3 1,.p 3 0,.p 19 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.s [540,532,522,510,495,478,458,435,408],.s [539,531,521,509,494,477,456,433,406],.s [538,530,520,507,493,475,455,431,403]] = some 12 := by rfl
  have hs3 : checkSegA 319243 121 12 [.p 3 0,.p 19 0,.p 3 0,.p 3 0,.p 71 0,.p 3 0,.p 11 0,.p 59 0,.s [530,520,509,495,478,459,436,410],.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [524,514,502,487,470,449,425,398],.p 3 0,.p 43 0,.p 7 0,.p 3 1,.p 3 0,.p 103 0] = some 13 := by rfl
  have hs4 : checkSegA 319243 161 13 [.p 3 0,.p 3 0,.s [513,502,488,472,452,430,403],.p 3 0,.p 3 1,.p 83 0,.s [508,496,481,464,444,420,393],.p 3 0,.p 11 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.s [498,485,469,450,428,403],.s [497,483,467,448,426,400],.p 23 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0] = some 14 := by rfl
  have hs5 : checkSegA 319243 201 14 [.p 107 0,.p 3 0,.s [484,469,451,430,406,377],.s [482,467,449,428,403,374],.p 3 4,.p 3 0,.s [477,461,442,420,395],.p 3 0,.p 3 0,.p 19 0,.p 3 0,.p 3 1,.s [465,448,428,405,377],.p 107 0,.p 3 0,.s [459,442,421,397,368],.p 3 0,.p 3 0,.p 7 0,.p 3 0] = some 16 := by rfl
  have hs6 : checkSegA 319243 241 16 [.p 11 0,.p 11 0,.s [445,425,403,376],.p 3 0,.s [440,420,397,369],.p 3 0,.p 3 0,.s [433,413,388,360],.p 3 0,.s [429,407,382],.s [426,405,379],.p 3 1,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 31 0,.p 3 0,.p 3 2,.p 7 0] = some 19 := by rfl
  have hs7 : checkSegA 319243 281 19 [.p 7 0,.p 3 0,.p 11 0,.p 3 0,.p 3 0,.s [385,359],.p 3 0,.p 7 0,.p 71 0,.s [373,344],.p 3 0,.s [366],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 19 0,.p 23 0,.p 3 1,.p 3 0] = some 20 := by rfl
  have hs8 : checkSegA 319243 321 20 [.p 7 0,.p 3 0] = some 20 := by rfl
  have htail : checkAllA1 319243 325 20 [] = some 20 := checkAllA_tail (by omega)
  have ha8 := checkAllA_step (b := 325) (by rfl) hs8 htail
  have ha7 := checkAllA_step (b := 321) (by rfl) hs7 ha8
  have ha6 := checkAllA_step (b := 281) (by rfl) hs6 ha7
  have ha5 := checkAllA_step (b := 241) (by rfl) hs5 ha6
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_21 : ¬ 4 ∣ 300787 ∧ r 300787 = 21 := by
  have hs0 : checkSegA 300787 1 0 [.p 3 0,.s [548,547,544,539,532,523,511,498,482,463,441,416],.p 11 0,.p 3 0,.p 7 0,.p 3 0,.p 3 1,.p 67 0,.p 3 0,.p 3 0,.p 263 0,.p 7 0,.p 3 0,.p 11 0,.p 3 0,.s [546,543,538,532,523,512,499,483,465,443,418,389],.p 7 0,.p 3 0,.p 3 0,.p 11 0] = some 3 := by rfl
  have hs1 : checkSegA 300787 41 3 [.p 3 1,.p 3 0,.s [544,540,535,527,517,505,491,474,454,431,405],.p 3 0,.s [543,539,534,526,516,503,489,471,451,428,400],.p 7 0,.p 3 0,.p 3 0,.p 31 0,.p 83 0,.p 3 0,.p 19 0,.p 3 0,.p 31 0,.s [539,534,527,517,506,492,476,457,434,408],.p 3 0,.p 3 0,.p 7 0,.s [537,531,523,514,502,487,470,450,427,400],.p 3 0] = some 6 := by rfl
  have hs2 : checkSegA 300787 81 6 [.p 131 0,.p 3 0,.p 47 0,.s [534,527,519,508,496,480,462,441,417,388],.p 3 0,.p 3 0,.p 11 0,.s [531,524,515,504,491,475,456,434,408],.p 3 0,.s [529,522,513,502,488,472,452,430,404],.p 3 0,.p 7 1,.p 11 0,.p 3 0,.p 3 0,.p 23 0,.s [524,516,505,493,478,460,440,416,387],.p 3 0,.p 7 0,.p 3 0] = some 10 := by rfl
  have hs3 : checkSegA 300787 121 10 [.p 3 1,.s [519,510,499,486,470,452,430,404],.p 3 0,.p 3 0,.p 31 0,.p 7 0,.p 3 0,.p 7 0,.p 3 0,.p 19 0,.s [510,500,487,473,455,434,410,382],.p 3 0,.p 3 0,.s [506,496,483,468,449,428,403],.p 3 1,.p 3 0,.p 331 0,.p 3 0,.s [500,489,475,459,440,417,391],.p 7 0] = some 15 := by rfl
  have hs4 : checkSegA 300787 161 15 [.p 3 0,.p 3 0,.p 19 0,.s [494,482,467,450,429,405,377],.p 3 0,.p 11 0,.p 3 0,.p 3 1,.p 7 0,.p 3 0,.p 3 0,.s [482,469,453,433,411,385],.p 59 0,.p 3 0,.s [478,464,447,427,404,376],.p 3 0,.s [474,460,443,422,399,370],.s [473,458,441,420,396,367],.p 3 0,.p 3 0] = some 18 := by rfl
  have hs5 : checkSegA 300787 201 18 [.s [468,452,434,413,388],.p 3 1,.p 3 0,.s [462,447,428,406,379],.p 3 0,.p 23 0,.s [457,440,421,398,371],.p 3 0,.p 3 0,.p 7 0,.s [449,432,411,387,358],.p 3 0,.p 11 0,.p 3 0,.p 3 2,.s [439,420,399,373],.p 3 0,.p 3 0,.p 11 0,.s [430,411,388,360]] = some 20 := by rfl
  have hs6 : checkSegA 300787 241 20 [.p 3 0,.p 7 0,.p 3 0,.p 7 0,.p 23 0,.p 3 0,.p 3 0,.s [411,390,364],.p 7 0,.p 3 0,.p 7 0,.p 3 0,.s [399,375,347],.s [396,372,344],.p 3 0,.p 3 0,.p 47 0,.p 7 0,.p 3 0,.p 19 0] = some 21 := by rfl
  have hs7 : checkSegA 300787 281 21 [.p 3 0,.p 3 1,.p 7 0,.p 3 0,.p 3 0,.p 19 0,.s [357],.p 3 0,.s [350],.p 3 0,.s [344],.p 7 0,.p 3 0,.p 3 0,.s [329],.p 3 1,.p 3 0] = some 21 := by rfl
  have htail : checkAllA1 300787 315 21 [] = some 21 := checkAllA_tail (by omega)
  have ha7 := checkAllA_step (b := 315) (by rfl) hs7 htail
  have ha6 := checkAllA_step (b := 281) (by rfl) hs6 ha7
  have ha5 := checkAllA_step (b := 241) (by rfl) hs5 ha6
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_22 : ¬ 4 ∣ 319867 ∧ r 319867 = 22 := by
  have hs0 : checkSegA 319867 1 0 [.p 3 0,.p 7 0,.p 3 1,.p 3 0,.p 127 0,.p 3 0,.s [565,563,559,554,547,537,526,512,496,477,455,430],.p 71 0,.p 3 0,.p 3 0,.p 59 0,.s [564,562,558,551,543,533,521,507,490,470,447,420],.p 3 0,.s [564,561,557,550,542,532,519,505,487,467,444,417],.p 3 0,.p 7 0,.s [563,560,555,549,540,529,516,501,483,463,439,411],.p 3 0,.p 3 0,.p 7 0] = some 5 := by rfl
  have hs1 : checkSegA 319867 41 5 [.p 11 0,.p 3 0,.p 7 0,.p 3 0,.p 3 1,.s [560,556,550,543,533,521,507,490,470,448,422],.p 3 0,.p 3 0,.p 23 0,.p 7 0,.p 3 0,.p 11 0,.p 3 0,.p 7 0,.p 11 0,.p 3 0,.p 3 0,.p 47 0,.p 107 0,.p 3 0] = some 6 := by rfl
  have hs2 : checkSegA 319867 81 6 [.p 23 0,.p 3 0,.p 11 0,.p 7 0,.p 3 0,.p 3 0,.s [549,543,534,524,511,496,478,457,433,405],.p 7 0,.p 3 0,.s [547,540,531,520,507,491,473,452,427,398],.p 3 0,.p 23 0,.p 307 0,.p 3 0,.p 3 0,.p 367 0,.p 3 1,.p 3 0,.s [540,532,522,509,495,477,457,434,406],.p 3 0] = some 10 := by rfl
  have hs3 : checkSegA 319867 121 10 [.p 31 0,.p 7 0,.p 3 0,.p 3 0,.p 7 0,.p 67 0,.p 3 0,.p 11 0,.p 3 0,.p 59 0,.s [528,519,507,492,475,456,433,406],.p 3 0,.p 3 0,.s [525,515,502,488,470,450,426,398],.p 23 0,.p 3 0,.s [521,511,498,483,465,444,419,390],.p 3 0,.p 3 1,.s [518,507,493,478,459,437,412]] = some 15 := by rfl
  have hs4 : checkSegA 319867 161 15 [.p 3 0,.p 3 0,.p 7 0,.p 3 1,.p 3 0,.p 7 0,.p 3 0,.s [507,495,480,463,442,419,391],.s [506,493,479,461,440,416,388],.p 3 0,.p 3 0,.s [502,489,473,455,434,409,379],.p 7 0,.p 3 0,.p 31 0,.p 3 0,.p 7 0,.p 11 0,.p 3 0,.p 3 0] = some 16 := by rfl
  have hs5 : checkSegA 319867 201 16 [.p 11 0,.s [486,471,454,433,409,381],.p 3 0,.p 7 0,.p 3 0,.p 3 1,.s [477,462,443,421,396],.p 3 0,.p 3 0,.s [472,455,436,414,387],.p 7 0,.p 3 0,.p 103 0,.p 3 0,.p 83 0,.s [460,443,422,397,369],.p 3 0,.p 3 0,.s [454,436,414,389],.p 11 0] = some 19 := by rfl
  have hs6 : checkSegA 319867 241 19 [.p 3 0,.s [448,429,406,380],.p 3 0,.s [443,424,401,373],.p 7 0,.p 3 0,.p 3 0,.p 7 0,.p 59 0,.p 3 0,.p 11 0,.p 3 0,.p 23 0,.p 11 0,.p 3 0,.p 3 0,.s [411,388,361],.p 3 1,.p 3 0,.s [403,379,350]] = some 22 := by rfl
  have hs7 : checkSegA 319867 281 22 [.p 3 0,.p 7 0,.s [395,369],.p 3 0,.p 3 0,.p 7 0,.s [383,356],.p 3 0,.p 7 0,.p 3 0,.p 47 0,.s [367],.p 3 0,.p 3 0,.p 151 0,.p 11 0,.p 3 0,.s [346],.p 3 0,.p 3 1] = some 22 := by rfl
  have hs8 : checkSegA 319867 321 22 [.s [335],.p 3 0] = some 22 := by rfl
  have htail : checkAllA1 319867 325 22 [] = some 22 := checkAllA_tail (by omega)
  have ha8 := checkAllA_step (b := 325) (by rfl) hs8 htail
  have ha7 := checkAllA_step (b := 321) (by rfl) hs7 ha8
  have ha6 := checkAllA_step (b := 281) (by rfl) hs6 ha7
  have ha5 := checkAllA_step (b := 241) (by rfl) hs5 ha6
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_23 : ¬ 4 ∣ 462883 ∧ r 462883 = 23 := by
  have hs0 : checkSegA 462883 1 0 [.p 3 0,.p 199 0,.p 3 0,.s [680,679,676,672,666,658,649,639,626,612,595,576,555,531,503],.s [680,678,676,671,665,658,649,638,625,611,594,575,553,529,502],.p 47 0,.p 3 0,.s [679,678,675,670,664,656,647,636,623,607,590,571,549,524,496],.p 3 0,.p 3 0,.p 59 0,.p 3 0,.s [679,677,673,668,661,653,643,631,618,602,584,564,541,515,486],.p 7 0,.p 7 0,.p 3 0,.p 23 0,.p 3 0,.p 3 0,.p 11 0] = some 5 := by rfl
  have hs1 : checkSegA 462883 41 5 [.p 3 0,.p 7 0,.p 131 0,.p 3 1,.p 3 0,.s [676,673,668,661,653,644,632,619,603,586,566,544,518,490],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 1,.s [674,670,665,658,649,638,626,612,596,578,557,533,507],.p 83 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [671,667,661,653,644,633,620,605,588,569,547,522,494],.p 3 0,.p 23 0] = some 11 := by rfl
  have hs2 : checkSegA 462883 81 11 [.p 151 0,.p 11 0,.p 3 0,.p 251 0,.p 3 0,.p 3 0,.s [667,661,654,646,636,623,609,593,575,554,531,504],.p 3 0,.p 7 0,.p 7 0,.p 3 1,.p 3 0,.p 11 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 1,.p 79 0,.s [658,652,643,633,621,608,592,574,553,530,504]] = some 14 := by rfl
  have hs3 : checkSegA 462883 121 14 [.p 3 0,.p 19 0,.p 3 0,.p 3 0,.p 347 0,.p 3 0,.s [653,645,636,625,613,598,581,562,540,516,488],.s [652,645,635,624,611,597,580,560,538,513,485],.p 11 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [647,639,629,617,603,588,570,549,526,500],.p 3 0,.p 23 0,.p 7 0,.p 7 0,.p 3 0,.p 11 0] = some 17 := by rfl
  have hs4 : checkSegA 462883 161 17 [.p 3 0,.p 3 0,.s [638,629,618,605,590,573,553,531,506,478],.p 3 0,.p 7 0,.p 11 0,.p 67 0,.p 3 0,.p 47 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.s [626,615,603,588,572,553,531,507,479],.p 43 0,.s [623,613,600,585,568,549,527,502,474],.p 3 0,.p 7 0,.p 3 0,.p 3 0] = some 18 := by rfl
  have hs5 : checkSegA 462883 201 18 [.s [617,606,592,577,559,539,516,490],.p 3 0,.p 103 0,.p 103 0,.p 3 1,.p 3 0,.p 107 0,.p 3 0,.p 3 0,.p 19 0,.p 3 0,.p 3 1,.p 7 0,.s [599,585,570,552,532,509,483],.p 3 0,.p 83 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0] = some 18 := by rfl
  have hs6 : checkSegA 462883 241 18 [.p 43 0,.p 23 0,.s [584,570,553,534,512,487,458],.p 3 0,.p 227 0,.p 3 0,.p 3 0,.s [576,560,542,522,499,473],.p 3 0,.p 11 0,.s [570,554,536,515,491,464],.p 3 1,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [559,542,522,500,475,446],.p 3 0,.p 3 1,.s [553,535,515,492,466]] = some 21 := by rfl
  have hs7 : checkSegA 462883 281 21 [.p 7 0,.p 3 0,.s [547,529,508,484,457],.p 3 0,.p 3 0,.p 11 0,.p 3 0,.p 7 0,.s [534,514,492,467,438],.s [531,512,490,464,435],.p 3 0,.p 11 0,.p 3 0,.p 3 0,.p 23 0,.p 3 0,.p 11 0,.s [513,491,467,439],.s [510,489,464,436],.p 3 0] = some 23 := by rfl
  have hs8 : checkSegA 462883 321 23 [.p 7 0,.p 3 0,.p 3 0,.p 43 0,.p 3 0,.p 3 2,.p 19 0,.p 7 0,.p 3 0,.s [481,456,428],.p 3 0,.p 3 0,.s [472,447,418],.p 3 0,.p 7 0,.p 7 0,.s [460,434],.p 3 0,.p 11 0,.p 3 0] = some 23 := by rfl
  have hs9 : checkSegA 462883 361 23 [.p 3 0,.p 7 0,.p 3 0,.s [438,409],.p 11 0,.p 3 1,.p 3 0,.p 59 0,.p 3 0,.p 3 0,.p 23 0,.p 3 0,.p 3 1,.p 47 0,.p 19 0] = some 23 := by rfl
  have htail : checkAllA1 462883 391 23 [] = some 23 := checkAllA_tail (by omega)
  have ha9 := checkAllA_step (b := 391) (by rfl) hs9 htail
  have ha8 := checkAllA_step (b := 361) (by rfl) hs8 ha9
  have ha7 := checkAllA_step (b := 321) (by rfl) hs7 ha8
  have ha6 := checkAllA_step (b := 281) (by rfl) hs6 ha7
  have ha5 := checkAllA_step (b := 241) (by rfl) hs5 ha6
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_24 : ¬ 4 ∣ 393187 ∧ r 393187 = 24 := by
  have hs0 : checkSegA 393187 1 0 [.p 3 0,.s [627,625,623,618,612,604,595,583,570,554,536,515,491,464],.p 3 0,.s [626,625,622,618,611,603,593,582,568,552,533,512,488,460],.p 7 0,.p 3 1,.p 3 0,.s [626,624,621,616,609,601,591,578,564,547,528,506,481,453],.p 3 0,.p 3 0,.p 359 0,.p 3 0,.s [625,623,619,614,607,597,587,574,558,541,521,498,472],.p 11 0,.p 71 0,.p 3 0,.s [625,622,618,612,604,595,583,570,554,536,515,492,465],.p 3 0,.p 3 0,.p 11 0] = some 7 := by rfl
  have hs1 : checkSegA 393187 41 7 [.p 3 0,.p 3 1,.s [623,620,615,608,600,590,577,563,547,528,506,481,453],.p 7 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [621,617,612,604,595,584,571,556,539,519,496,470],.p 3 0,.p 7 0,.s [620,616,610,602,593,581,568,552,534,514,490,464],.s [620,615,609,601,592,580,567,551,533,512,489,461],.p 3 0,.s [619,614,608,600,590,578,565,549,530,509,485,457],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 7 0] = some 14 := by rfl
  have hs2 : checkSegA 393187 81 14 [.p 79 0,.p 11 0,.p 3 0,.p 23 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 23 0,.s [610,604,596,587,575,561,545,527,505,481,454],.s [610,603,595,585,574,560,544,525,504,479,451],.p 3 0,.p 11 0,.p 3 0,.p 3 0,.p 31 0,.p 3 0,.p 11 0,.p 7 0,.p 3 1] = some 14 := by rfl
  have hs3 : checkSegA 393187 121 14 [.p 3 0,.s [602,594,585,573,560,544,526,506,482,455],.p 3 0,.p 3 0,.s [599,591,581,570,556,540,521,500,476,448],.p 3 0,.p 23 0,.p 7 0,.p 11 0,.p 3 0,.s [594,585,574,562,547,530,510,488,462,433],.p 3 0,.p 3 0,.s [591,582,571,558,543,525,505,482,455],.p 3 0,.p 3 1,.p 19 0,.s [586,577,565,552,536,518,497,473,445],.p 3 0,.p 7 0] = some 19 := by rfl
  have hs4 : checkSegA 393187 161 19 [.p 3 0,.p 3 0,.s [581,571,559,544,528,508,486,461,432],.p 3 0,.p 47 0,.p 11 0,.p 3 1,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [570,559,545,529,511,490,466,438],.p 3 0,.p 7 0,.p 19 0,.p 7 0,.p 3 0,.p 311 0,.p 3 0,.p 3 0] = some 19 := by rfl
  have hs5 : checkSegA 393187 201 19 [.p 7 0,.p 3 0,.p 3 1,.p 47 0,.s [552,538,523,505,484,460,432],.p 3 0,.s [549,535,519,501,479,455,426],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.s [541,526,509,490,467,441],.p 11 0,.p 3 2,.p 3 0,.s [534,519,501,481,457,430],.p 3 0,.p 3 0,.p 11 0,.p 3 0] = some 20 := by rfl
  have hs6 : checkSegA 393187 241 20 [.s [525,509,490,469,444,415],.p 7 0,.p 83 0,.p 3 0,.p 43 0,.p 3 0,.p 3 0,.p 71 0,.p 3 0,.p 3 2,.p 31 0,.p 47 0,.p 3 0,.p 19 0,.p 3 0,.p 3 0,.p 283 0,.p 3 0,.s [488,468,445,419],.s [486,466,443,416]] = some 22 := by rfl
  have hs7 : checkSegA 393187 281 22 [.p 3 1,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 11 0,.p 3 0,.s [466,444,419],.p 31 0,.p 7 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [448,424,396],.p 3 0,.p 3 1,.p 103 0,.p 7 0,.p 3 0] = some 23 := by rfl
  have hs8 : checkSegA 393187 321 23 [.p 239 0,.p 3 0,.p 3 0,.p 23 0,.p 3 0,.p 7 0,.p 191 0,.p 3 1,.p 3 0,.s [402],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.s [384],.s [381],.p 43 0,.p 3 0,.p 11 0,.p 3 0] = some 24 := by rfl
  have htail : checkAllA1 393187 361 24 [] = some 24 := checkAllA_tail (by omega)
  have ha8 := checkAllA_step (b := 361) (by rfl) hs8 htail
  have ha7 := checkAllA_step (b := 321) (by rfl) hs7 ha8
  have ha6 := checkAllA_step (b := 281) (by rfl) hs6 ha7
  have ha5 := checkAllA_step (b := 241) (by rfl) hs5 ha6
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_25 : ¬ 4 ∣ 546067 ∧ r 546067 = 25 := by
  have hs0 : checkSegA 546067 1 0 [.p 23 0,.s [738,738,735,732,726,720,712,702,691,678,663,647,628,607,583,557,527],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 11 0,.p 3 2,.p 7 0,.s [738,736,733,729,723,715,706,696,683,670,654,636,616,594,569,540],.p 3 0,.p 3 0,.p 19 0,.p 3 0,.p 3 0,.p 67 0,.s [737,734,731,726,719,711,701,690,677,662,646,627,606,582,556,526],.p 3 1,.p 31 0] = some 3 := by rfl
  have hs1 : checkSegA 546067 41 3 [.p 3 0,.p 3 0,.p 23 0,.p 3 0,.p 3 0,.p 7 0,.s [735,731,727,721,713,705,694,682,668,652,634,614,592,566,538],.s [734,731,726,720,713,704,693,681,667,651,633,612,590,565,536],.s [734,731,726,720,712,703,692,680,666,649,631,611,588,563,534],.p 3 0,.p 3 0,.p 47 0,.p 3 0,.p 3 0,.s [732,728,723,716,708,698,687,674,659,642,623,601,578,551,521],.p 3 1,.p 11 0,.p 7 0,.p 3 0,.p 3 0] = some 7 := by rfl
  have hs2 : checkSegA 546067 81 7 [.p 11 0,.p 3 0,.p 3 0,.p 19 0,.p 7 0,.p 3 1,.p 7 0,.p 3 0,.p 3 0,.s [725,720,713,705,695,684,671,656,639,620,599,575,548],.p 3 0,.p 3 0,.s [723,718,711,702,692,680,667,652,635,615,593,569,542],.p 7 0,.p 59 0,.p 103 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0] = some 9 := by rfl
  have hs3 : checkSegA 546067 121 9 [.p 3 0,.p 71 0,.p 3 1,.p 59 0,.s [715,709,701,691,679,666,651,635,616,594,570,544],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 19 0,.s [710,703,694,683,671,657,641,624,604,581,556,527],.p 7 0,.p 11 0,.p 3 0,.p 3 0,.s [706,698,688,677,665,650,634,615,594,571,545,515],.p 3 0,.p 3 0,.p 7 0] = some 13 := by rfl
  have hs4 : checkSegA 546067 161 13 [.p 11 0,.p 19 0,.s [700,692,682,670,657,641,624,604,583,558,530],.p 3 0,.p 3 0,.s [697,689,678,666,652,637,619,599,576,551,523],.p 3 0,.p 3 0,.p 7 0,.p 19 0,.s [692,683,672,659,645,629,610,589,566,539,510],.p 11 0,.p 3 0,.p 3 0,.s [688,678,667,654,639,622,603,581,557,530],.p 3 0,.p 3 0,.s [685,674,663,649,634,616,597,575,550,522],.s [683,673,661,648,632,615,595,573,547,519],.p 3 1] = some 18 := by rfl
  have hs5 : checkSegA 546067 201 18 [.p 7 0,.p 3 0,.p 3 0,.s [677,667,654,640,624,605,585,561,535,506],.p 3 0,.p 3 0,.s [674,663,650,635,618,600,578,554,528],.p 7 0,.p 19 0,.p 7 0,.p 3 0,.p 3 0,.p 31 0,.p 3 0,.p 3 0,.p 23 0,.p 3 1,.p 11 0,.s [657,645,630,614,595,575,551,524],.p 3 0] = some 20 := by rfl
  have hs6 : checkSegA 546067 241 20 [.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 11 0,.p 47 0,.p 3 1,.p 19 0,.p 3 0,.p 3 0,.s [639,625,609,590,570,546,520,490],.p 3 0,.p 3 0,.s [634,619,603,584,563,539,512],.s [632,617,601,582,560,536,509],.p 7 0,.p 43 0,.p 3 0,.p 3 0,.p 11 0] = some 21 := by rfl
  have hs7 : checkSegA 546067 281 21 [.p 3 0,.p 3 0,.p 7 0,.p 3 1,.p 7 0,.s [612,596,577,556,533,506],.p 3 0,.p 3 0,.s [607,590,571,549,524,497],.p 3 0,.p 3 0,.p 7 0,.s [598,581,561,539,513,484],.s [596,579,559,536,510,481],.s [594,577,556,533,507,478],.p 3 0,.p 3 0,.p 11 0,.p 3 0,.p 3 0] = some 23 := by rfl
  have hs8 : checkSegA 546067 321 23 [.p 23 0,.p 11 0,.s [577,558,536,511,483],.s [575,555,533,508,479],.p 3 0,.p 3 0,.p 31 0,.p 3 0,.p 3 0,.s [561,540,516,490],.p 7 0,.s [556,535,511,483],.p 7 0,.p 3 0,.p 3 0,.s [546,524,498,470],.p 3 0,.p 3 0,.s [538,515,489,459],.p 11 0] = some 25 := by rfl
  have hs9 : checkSegA 546067 361 25 [.p 3 1,.p 59 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [513,488,459],.s [510,484,455],.p 79 0,.p 11 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [485,457],.p 3 1,.p 7 0,.s [475,446]] = some 25 := by rfl
  have hs10 : checkSegA 546067 401 25 [.p 3 0,.p 3 0,.s [465],.p 3 0,.p 3 0,.p 7 0,.p 23 0,.p 3 1,.p 379 0,.p 3 0,.p 3 0,.s [431]] = some 25 := by rfl
  have htail : checkAllA1 546067 425 25 [] = some 25 := checkAllA_tail (by omega)
  have ha10 := checkAllA_step (b := 425) (by rfl) hs10 htail
  have ha9 := checkAllA_step (b := 401) (by rfl) hs9 ha10
  have ha8 := checkAllA_step (b := 361) (by rfl) hs8 ha9
  have ha7 := checkAllA_step (b := 321) (by rfl) hs7 ha8
  have ha6 := checkAllA_step (b := 281) (by rfl) hs6 ha7
  have ha5 := checkAllA_step (b := 241) (by rfl) hs5 ha6
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_26 : ¬ 4 ∣ 532123 ∧ r 532123 = 26 := by
  have hs0 : checkSegA 532123 1 0 [.p 3 0,.p 11 0,.p 7 0,.p 3 0,.s [729,728,725,721,716,709,700,690,678,665,649,632,613,591,566,539],.p 3 0,.p 3 1,.p 23 0,.p 3 0,.p 3 0,.s [728,727,723,719,713,705,696,686,673,659,643,625,605,582,556,527],.p 7 0,.p 3 0,.p 43 0,.p 3 0,.p 23 0,.p 7 0,.p 3 0,.p 3 0,.p 359 0] = some 3 := by rfl
  have hs1 : checkSegA 532123 41 3 [.p 3 1,.p 3 0,.p 127 0,.p 3 0,.s [726,723,718,712,705,696,686,673,659,644,626,606,583,558,529],.p 7 0,.p 3 0,.p 3 0,.s [724,721,716,710,702,693,682,669,655,639,620,599,576,550,521],.p 43 0,.p 3 0,.p 11 0,.p 3 0,.s [723,719,714,707,699,689,677,664,649,632,613,591,567,540],.p 11 0,.p 3 0,.p 3 0,.p 7 0,.p 23 0,.p 3 0] = some 5 := by rfl
  have hs2 : checkSegA 532123 81 5 [.s [720,715,709,702,693,683,670,656,640,622,602,579,554,525],.p 3 0,.s [719,714,708,701,691,681,668,654,638,619,599,576,550,521],.s [718,714,707,700,690,680,667,653,636,618,597,574,548,519],.p 3 0,.p 3 0,.p 7 0,.s [716,711,705,697,687,676,663,648,631,612,590,567,540],.p 3 0,.p 179 0,.p 3 0,.p 7 0,.s [713,708,701,692,682,670,657,641,623,604,582,557,529],.p 3 0,.p 3 0,.p 19 0,.p 11 0,.p 3 0,.p 7 0,.p 3 0] = some 11 := by rfl
  have hs3 : checkSegA 532123 121 11 [.p 3 1,.p 23 0,.p 3 0,.p 3 0,.p 11 0,.p 7 0,.p 3 0,.p 7 0,.p 3 0,.p 31 0,.s [701,693,685,674,662,648,632,614,594,571,545,516],.p 3 0,.p 3 0,.p 47 0,.p 3 1,.p 3 0,.p 23 0,.p 3 0,.s [694,686,676,665,652,636,619,600,579,554,527],.p 7 0] = some 13 := by rfl
  have hs4 : checkSegA 532123 161 13 [.p 3 0,.p 3 0,.s [690,682,671,660,646,630,613,593,570,545,517],.s [689,681,670,658,645,629,611,591,568,543,514],.p 3 0,.p 31 0,.p 3 0,.p 3 1,.p 7 0,.p 3 0,.p 3 0,.s [681,671,660,647,632,616,597,575,551,524],.p 139 0,.p 3 0,.s [678,668,656,643,628,610,591,569,544,516],.p 3 0,.p 19 0,.p 11 0,.p 3 0,.p 3 0] = some 17 := by rfl
  have hs5 : checkSegA 532123 201 17 [.p 7 0,.p 3 1,.p 3 0,.s [667,656,644,629,612,594,573,549,522],.p 3 0,.p 103 0,.p 199 0,.p 3 0,.p 3 0,.p 7 0,.s [658,646,633,617,600,580,557,532,503],.p 3 0,.p 19 0,.p 3 0,.p 7 0,.p 19 0,.p 3 0,.p 3 0,.s [647,634,619,603,584,562,538,511],.p 11 0] = some 18 := by rfl
  have hs6 : checkSegA 532123 241 18 [.p 3 0,.p 7 0,.p 3 0,.p 7 0,.s [638,624,609,591,571,548,523,494],.p 3 0,.p 3 0,.s [633,619,603,585,564,541,515,485],.p 3 2,.p 3 0,.p 7 0,.p 3 0,.p 67 0,.p 11 0,.p 3 0,.p 3 0,.s [618,602,585,565,543,518,489],.p 7 0,.p 3 0,.s [612,596,579,558,535,509,480]] = some 23 := by rfl
  have hs7 : checkSegA 532123 281 23 [.p 3 0,.p 3 1,.p 43 0,.p 3 0,.p 3 0,.p 23 0,.s [599,582,563,541,517,489],.p 3 0,.s [595,578,558,536,511,482],.p 3 0,.p 19 0,.s [589,571,551,528,502,473],.p 3 0,.p 3 0,.s [583,564,544,520,493],.p 3 1,.p 3 0,.p 263 0,.p 3 0,.s [572,552,531,506,478]] = some 26 := by rfl
  have hs8 : checkSegA 532123 321 26 [.s [569,550,528,503,475],.p 3 0,.p 3 0,.p 7 0,.s [560,540,517,491,461],.p 3 0,.p 11 0,.p 3 0,.p 3 1,.p 19 0,.p 3 0,.p 3 0,.p 7 0,.s [538,516,491,462],.p 3 0,.s [533,510,484,455],.p 3 0,.p 7 0,.p 31 0,.p 3 0] = some 26 := by rfl
  have hs9 : checkSegA 532123 361 26 [.p 3 0,.s [516,492,465],.p 3 1,.p 3 0,.p 7 0,.p 3 0,.p 7 0,.s [499,473,443],.p 3 0,.p 3 0,.p 163 0,.p 19 0,.p 3 0,.p 7 0,.p 3 0,.s [474,445],.p 11 0,.p 3 0,.p 3 0,.p 23 0] = some 26 := by rfl
  have hs10 : checkSegA 532123 401 26 [.s [457],.p 3 0,.s [449],.p 3 0,.s [442],.p 7 0,.p 3 0,.p 3 0,.p 47 0,.p 31 0] = some 26 := by rfl
  have htail : checkAllA1 532123 421 26 [] = some 26 := checkAllA_tail (by omega)
  have ha10 := checkAllA_step (b := 421) (by rfl) hs10 htail
  have ha9 := checkAllA_step (b := 401) (by rfl) hs9 ha10
  have ha8 := checkAllA_step (b := 361) (by rfl) hs8 ha9
  have ha7 := checkAllA_step (b := 321) (by rfl) hs7 ha8
  have ha6 := checkAllA_step (b := 281) (by rfl) hs6 ha7
  have ha5 := checkAllA_step (b := 241) (by rfl) hs5 ha6
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_27 : ¬ 4 ∣ 502483 ∧ r 502483 = 27 := by
  have hs0 : checkSegA 502483 1 0 [.p 3 0,.p 7 0,.p 3 0,.p 103 0,.s [708,707,704,700,695,687,679,668,656,642,626,608,588,565,540,511],.p 7 0,.p 3 0,.p 107 0,.p 3 0,.p 3 0,.p 283 0,.p 3 0,.s [707,705,702,697,691,683,673,662,649,634,617,598,577,552,525],.p 11 0,.s [707,705,701,696,690,682,672,660,647,632,615,595,573,549,521],.p 3 0,.p 31 0,.p 3 0,.p 3 0,.p 7 0] = some 3 := by rfl
  have hs1 : checkSegA 502483 41 3 [.p 3 0,.p 3 1,.p 7 0,.s [705,702,698,692,684,675,664,652,638,621,603,582,559,532,503],.p 3 0,.p 23 0,.p 3 0,.p 3 0,.s [704,700,695,689,681,671,660,647,632,615,596,574,550,523],.p 3 0,.s [703,699,694,688,679,670,658,645,630,612,593,571,546,518],.s [703,699,694,687,679,669,657,644,628,611,591,569,544,516],.p 3 1,.p 3 0,.s [701,697,692,685,676,666,654,640,625,607,587,564,539,510],.p 3 0,.p 3 0,.p 71 0,.p 3 0,.p 19 0] = some 7 := by rfl
  have hs2 : checkSegA 502483 81 7 [.p 7 0,.p 11 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 11 0,.p 3 0,.p 3 1,.s [694,689,682,673,663,651,637,622,604,584,561,536,507],.p 7 0,.p 3 0,.p 11 0,.p 3 0,.p 3 0,.p 19 0,.p 3 0,.p 7 0,.s [688,682,674,665,654,641,626,609,590,568,544,516],.p 3 1] = some 10 := by rfl
  have hs3 : checkSegA 502483 121 10 [.p 3 0,.s [686,680,672,662,650,637,621,604,584,562,537,509],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 23 0,.s [682,675,666,655,643,629,613,594,574,551,524,495],.p 7 0,.p 3 0,.p 227 0,.p 3 0,.p 3 0,.s [677,669,659,648,635,620,603,584,562,538,510],.p 3 0,.p 7 0,.p 31 0,.p 19 0,.p 3 0,.p 11 0] = some 12 := by rfl
  have hs4 : checkSegA 502483 161 12 [.p 3 0,.p 3 0,.p 7 0,.p 3 0,.s [666,657,647,634,620,603,584,563,539,513],.p 11 0,.s [664,655,644,631,617,600,581,559,535,508],.p 3 0,.s [662,653,641,628,613,596,577,555,530,503],.p 3 0,.p 3 0,.s [659,649,637,624,609,591,571,549,523,495],.p 3 0,.p 19 0,.p 23 0,.s [654,644,632,618,602,584,563,540,514,484],.p 3 0,.p 263 0,.p 3 0,.p 3 0] = some 18 := by rfl
  have hs5 : checkSegA 502483 201 18 [.s [648,637,625,610,593,574,553,528,501],.p 3 0,.p 3 1,.p 7 0,.p 71 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 31 0,.p 3 0,.s [634,621,607,591,572,551,528,501],.p 11 0,.p 3 1,.p 3 0,.p 19 0,.p 3 0,.p 3 0,.p 11 0,.p 3 0] = some 20 := by rfl
  have hs6 : checkSegA 502483 241 20 [.p 7 0,.s [619,605,589,571,551,528,502,472],.p 47 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 1,.s [604,589,572,552,530,505,476],.p 7 0,.p 3 0,.p 167 0,.p 3 0,.p 3 0,.s [593,577,559,538,515,488],.p 3 0,.p 7 0,.s [587,571,552,531,507,479]] = some 23 := by rfl
  have hs7 : checkSegA 502483 281 23 [.p 3 1,.p 3 0,.p 347 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.s [572,554,533,510,484],.p 7 0,.s [567,549,529,505,478],.p 3 0,.s [563,545,523,499,472],.p 3 0,.p 3 0,.s [557,537,516,491,462],.p 3 0,.p 11 0,.s [550,530,508,482,453],.p 23 0,.p 3 0] = some 26 := by rfl
  have hs8 : checkSegA 502483 321 26 [.s [543,522,499,473],.p 3 0,.p 3 0,.p 23 0,.p 3 0,.p 83 0,.p 7 0,.p 3 2,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 19 0,.p 3 0,.s [507,483,456],.p 71 0,.p 7 0,.p 3 0,.p 11 0,.p 3 0] = some 26 := by rfl
  have hs9 : checkSegA 502483 361 26 [.p 3 0,.p 23 0,.p 3 0,.p 3 1,.p 11 0,.s [475,448],.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.s [452,422],.s [448],.p 3 1,.p 3 0,.s [438],.p 3 0,.p 3 0,.s [427]] = some 27 := by rfl
  have hs10 : checkSegA 502483 401 27 [.p 3 0,.p 7 0,.p 31 0,.s [411]] = some 27 := by rfl
  have htail : checkAllA1 502483 409 27 [] = some 27 := checkAllA_tail (by omega)
  have ha10 := checkAllA_step (b := 409) (by rfl) hs10 htail
  have ha9 := checkAllA_step (b := 401) (by rfl) hs9 ha10
  have ha8 := checkAllA_step (b := 361) (by rfl) hs8 ha9
  have ha7 := checkAllA_step (b := 321) (by rfl) hs7 ha8
  have ha6 := checkAllA_step (b := 281) (by rfl) hs6 ha7
  have ha5 := checkAllA_step (b := 241) (by rfl) hs5 ha6
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_28 : ¬ 4 ∣ 615883 ∧ r 615883 = 28 := by
  have hs0 : checkSegA 615883 1 0 [.p 3 0,.p 7 0,.p 3 0,.s [784,783,781,777,772,766,758,749,738,726,712,696,679,659,637,613,586,556],.p 11 0,.p 3 2,.p 3 0,.s [784,783,780,776,771,764,756,746,735,722,708,692,674,654,632,607,579],.p 3 0,.p 3 0,.p 127 0,.p 3 0,.p 7 0,.s [783,781,778,774,768,761,752,742,730,717,702,685,666,645,622,596,567],.p 47 0,.p 3 0,.s [783,781,777,773,766,759,750,740,728,714,699,681,662,641,617,591,561],.p 3 0,.p 3 0,.s [782,780,776,771,765,757,748,737,725,711,695,678,658,636,612,585,555]] = some 6 := by rfl
  have hs1 : checkSegA 615883 41 6 [.p 3 0,.p 3 1,.p 7 0,.p 103 0,.p 3 0,.p 19 0,.p 3 0,.p 3 0,.p 11 0,.p 3 0,.p 71 0,.p 19 0,.p 3 1,.p 3 0,.p 59 0,.p 3 0,.p 3 0,.p 11 0,.p 3 0,.p 11 0] = some 6 := by rfl
  have hs2 : checkSegA 615883 81 6 [.p 7 0,.p 23 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [773,768,762,755,746,736,724,710,695,678,659,638,614,588,558],.p 3 0,.p 3 1,.p 67 0,.p 7 0,.p 3 0,.s [770,765,758,750,741,730,717,703,687,669,650,627,603,575],.p 3 0,.p 3 0,.p 307 0,.p 3 0,.p 7 0,.p 211 0,.p 3 1] = some 8 := by rfl
  have hs3 : checkSegA 615883 121 8 [.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 167 0,.p 151 0,.s [760,753,745,736,725,712,698,682,664,644,621,596,568],.p 3 0,.p 11 0,.p 3 0,.p 3 0,.p 23 0,.p 3 0,.p 7 0,.s [753,746,737,727,715,702,687,669,650,629,605,579,549],.p 131 0,.p 3 0,.p 47 0] = some 10 := by rfl
  have hs4 : checkSegA 615883 161 10 [.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 67 0,.p 7 0,.s [745,736,727,715,702,688,671,653,632,609,583,555],.p 3 0,.p 19 0,.p 3 0,.p 3 0,.s [740,731,721,709,696,680,663,644,622,598,572,542],.p 3 0,.p 59 0,.p 11 0,.s [736,727,716,704,690,674,656,636,614,589,562],.p 3 0,.s [734,724,713,701,687,671,653,632,610,585,557],.p 3 0,.p 3 0] = some 13 := by rfl
  have hs5 : checkSegA 615883 201 13 [.p 167 0,.p 3 0,.p 3 1,.p 7 0,.p 83 0,.p 3 0,.p 7 0,.p 3 0,.p 3 0,.s [720,709,697,683,667,650,630,608,583,555],.p 3 0,.p 71 0,.s [716,705,693,678,662,644,624,601,576,547],.p 3 1,.p 3 0,.s [712,701,688,674,657,638,617,594,568,539],.p 3 0,.p 3 0,.s [708,697,684,668,651,632,611,587,560,531],.p 3 0] = some 17 := by rfl
  have hs6 : checkSegA 615883 241 17 [.p 7 0,.p 139 0,.s [703,691,677,661,644,624,602,577,550],.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 7 1,.p 3 0,.p 3 1,.s [691,678,663,647,628,607,583,557,527],.p 7 0,.p 3 0,.p 23 0,.p 3 0,.p 3 0,.s [682,668,653,635,615,593,568,540],.p 3 0,.p 7 0,.p 19 0] = some 20 := by rfl
  have hs7 : checkSegA 615883 281 20 [.p 3 1,.p 3 0,.p 23 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 11 0,.p 7 0,.p 11 0,.p 3 0,.p 67 0,.p 3 0,.p 3 0,.s [650,634,616,595,572,546,517],.p 3 0,.p 23 0,.s [645,628,609,588,564,537],.p 11 0,.p 3 0] = some 22 := by rfl
  have hs8 : checkSegA 615883 321 22 [.p 11 0,.p 3 0,.p 3 0,.s [633,615,595,573,547,519],.p 3 0,.p 23 0,.s [626,608,588,565,539,509],.s [624,606,585,562,536,506],.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 71 0,.p 3 0,.s [609,589,567,542,514],.s [606,586,564,539,511],.s [604,584,561,536,507],.p 3 0,.s [599,579,556,530,501],.p 3 0] = some 26 := by rfl
  have hs9 : checkSegA 615883 361 26 [.p 3 0,.s [592,571,547,521],.p 3 0,.p 3 1,.p 131 0,.s [582,560,535,508],.p 3 0,.p 7 0,.p 3 0,.p 3 0,.p 7 0,.p 3 0,.s [563,540,514],.p 11 0,.p 3 1,.p 3 0,.p 19 0,.p 3 0,.p 3 0,.s [543,518,490]] = some 26 := by rfl
  have hs10 : checkSegA 615883 401 26 [.p 3 0,.p 7 0,.p 11 0,.s [531,505,475],.p 3 0,.s [525,498],.p 3 0,.p 3 0,.p 7 0,.p 3 0,.p 3 1,.p 7 0,.s [502,473],.p 3 0,.s [496,466],.p 3 0,.p 3 0,.s [485],.p 3 0,.s [478]] = some 28 := by rfl
  have hs11 : checkSegA 615883 441 28 [.p 47 0,.p 3 1,.p 3 0,.s [463],.p 3 0,.p 3 0] = some 28 := by rfl
  have htail : checkAllA1 615883 453 28 [] = some 28 := checkAllA_tail (by omega)
  have ha11 := checkAllA_step (b := 453) (by rfl) hs11 htail
  have ha10 := checkAllA_step (b := 441) (by rfl) hs10 ha11
  have ha9 := checkAllA_step (b := 401) (by rfl) hs9 ha10
  have ha8 := checkAllA_step (b := 361) (by rfl) hs8 ha9
  have ha7 := checkAllA_step (b := 321) (by rfl) hs7 ha8
  have ha6 := checkAllA_step (b := 281) (by rfl) hs6 ha7
  have ha5 := checkAllA_step (b := 241) (by rfl) hs5 ha6
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_29 : ¬ 4 ∣ 662803 ∧ r 662803 = 29 := by
  have hs0 : checkSegA 662803 1 0 [.p 3 0,.p 11 0,.s [814,813,811,807,802,796,789,780,770,758,745,730,714,695,675,652,627,599],.p 3 0,.p 23 0,.p 3 0,.p 3 1,.s [813,812,809,806,800,794,786,777,766,754,740,725,708,689,668,644,618,589],.p 3 0,.p 3 0,.p 67 0,.s [813,811,808,804,799,792,784,774,763,751,737,721,703,683,662,638,611,581],.p 3 0,.p 7 0,.p 3 0,.p 83 0,.s [812,810,807,802,796,789,781,771,759,746,731,715,697,676,654,629,602],.p 3 0,.p 3 0,.s [812,809,806,801,795,787,779,768,757,743,728,711,693,672,649,624,596]] = some 5 := by rfl
  have hs1 : checkSegA 662803 41 5 [.p 7 0,.p 3 0,.s [811,809,805,800,793,786,776,766,754,740,725,708,689,668,644,618,590],.p 3 0,.p 19 0,.s [810,808,804,798,792,784,774,763,751,737,721,704,685,663,639,613,583],.p 3 0,.p 3 0,.p 7 0,.s [809,806,802,796,789,781,771,760,747,733,717,699,679,657,632,605,575],.p 3 0,.p 11 0,.p 3 0,.p 3 1,.p 7 0,.p 3 0,.p 3 0,.s [807,803,798,791,784,775,764,752,739,723,706,687,666,643,617,589],.s [806,802,797,791,783,774,763,751,738,722,705,686,665,641,615,586],.p 3 0] = some 10 := by rfl
  have hs2 : checkSegA 662803 81 10 [.s [805,801,796,790,782,772,761,749,735,720,702,683,661,638,611,582],.p 3 0,.p 7 0,.p 19 0,.p 3 0,.p 3 0,.p 379 0,.p 3 1,.p 3 0,.p 7 0,.p 3 0,.p 19 0,.s [800,795,789,781,772,761,749,736,721,704,685,664,640,615,586],.p 3 0,.p 3 0,.p 7 0,.p 11 0,.p 3 0,.s [796,791,784,776,766,755,743,729,713,695,675,653,629,602,572],.p 3 0] = some 11 := by rfl
  have hs3 : checkSegA 662803 121 11 [.s [795,790,783,774,764,753,740,726,710,692,672,650,625,598],.s [795,789,782,773,763,752,739,725,708,690,670,648,623,595],.p 3 0,.p 3 0,.p 11 0,.s [792,786,778,770,759,748,734,719,703,684,663,640,615,586],.p 3 0,.p 11 0,.p 3 0,.p 7 0,.p 7 0,.p 3 0,.p 3 0,.p 23 0,.p 3 1,.p 3 0,.p 7 0,.p 3 0,.s [782,775,767,757,745,732,717,701,682,662,639,614,585],.p 151 0] = some 14 := by rfl
  have hs4 : checkSegA 662803 161 14 [.p 3 0,.p 3 0,.s [779,771,763,752,740,727,711,694,675,654,631,605,576],.p 7 0,.p 3 0,.p 43 0,.p 3 0,.p 3 1,.p 71 0,.p 3 0,.p 3 0,.p 7 0,.p 47 0,.p 3 0,.s [768,759,749,738,724,709,693,674,653,630,604,576],.p 3 0,.p 23 0,.p 7 0,.p 3 0,.p 3 0] = some 16 := by rfl
  have hs5 : checkSegA 662803 201 16 [.p 11 0,.p 3 2,.p 3 0,.s [759,749,738,725,711,695,677,657,635,610,583],.p 3 0,.s [756,747,735,723,708,692,673,653,631,606,578],.s [755,745,734,721,706,690,672,651,628,603,575],.p 3 0,.p 3 0,.s [752,742,730,717,702,685,666,645,622,596,567],.p 23 0,.p 3 0,.p 7 0,.p 3 0,.p 3 1,.s [745,734,721,707,692,674,654,632,608,581],.p 3 0,.p 3 0,.p 7 0,.p 7 0] = some 22 := by rfl
  have hs6 : checkSegA 662803 241 22 [.p 3 0,.s [737,725,712,698,681,663,642,619,593,565],.p 3 0,.p 67 0,.p 71 0,.p 3 0,.p 3 0,.p 19 0,.p 3 1,.p 3 0,.p 11 0,.p 3 0,.p 7 0,.p 7 0,.p 3 0,.p 3 0,.p 223 0,.s [714,701,686,669,650,629,605,579,550],.p 3 0,.p 47 0] = some 23 := by rfl
  have hs7 : checkSegA 662803 281 23 [.p 3 0,.p 3 2,.p 23 0,.p 3 0,.p 3 0,.p 79 0,.p 7 0,.p 3 0,.s [696,681,665,646,626,603,577,548],.p 3 0,.p 83 0,.s [691,676,659,640,619,595,569,539],.p 3 0,.p 3 0,.p 7 1,.p 3 1,.p 3 0,.p 19 0,.p 3 0,.p 71 0] = some 24 := by rfl
  have hs8 : checkSegA 662803 321 24 [.p 7 0,.p 3 0,.p 3 0,.s [669,652,633,612,589,562,533],.s [667,650,631,610,586,559,530],.p 3 0,.p 11 0,.p 3 0,.p 3 1,.s [656,639,619,597,572,544],.p 3 0,.p 3 0,.p 43 0,.s [648,630,609,586,561,532],.p 3 0,.p 7 0,.p 3 0,.p 11 0,.s [637,618,597,573,546],.p 3 0] = some 27 := by rfl
  have hs9 : checkSegA 662803 361 27 [.p 3 0,.p 7 0,.p 7 0,.p 3 0,.p 19 0,.p 3 0,.p 47 0,.s [616,595,572,546,516],.p 3 0,.p 3 0,.p 67 0,.s [606,585,560,533],.p 3 0,.s [601,579,554,527],.p 3 0,.p 3 1,.p 7 0,.p 3 0,.p 3 0,.s [585,562,536,506]] = some 29 := by rfl
  have hs10 : checkSegA 662803 401 29 [.s [582,559,532,502],.p 3 0,.p 7 0,.p 3 0,.s [571,547,519],.s [568,543,516],.p 3 0,.p 3 0,.s [559,534,505],.p 3 1,.p 3 0,.p 23 0,.p 3 0,.s [544,517],.p 19 0,.p 3 0,.p 3 0,.p 7 0,.p 11 0,.p 3 0] = some 29 := by rfl
  have hs11 : checkSegA 662803 441 29 [.s [521,492],.p 3 0,.p 19 0,.p 7 0,.p 3 0,.p 3 0,.s [500],.s [496],.p 3 0,.p 11 0,.p 3 0,.p 7 0,.p 11 0,.p 3 0] = some 29 := by rfl
  have htail : checkAllA1 662803 469 29 [] = some 29 := checkAllA_tail (by omega)
  have ha11 := checkAllA_step (b := 469) (by rfl) hs11 htail
  have ha10 := checkAllA_step (b := 441) (by rfl) hs10 ha11
  have ha9 := checkAllA_step (b := 401) (by rfl) hs9 ha10
  have ha8 := checkAllA_step (b := 361) (by rfl) hs8 ha9
  have ha7 := checkAllA_step (b := 321) (by rfl) hs7 ha8
  have ha6 := checkAllA_step (b := 281) (by rfl) hs6 ha7
  have ha5 := checkAllA_step (b := 241) (by rfl) hs5 ha6
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

private theorem case_30 : ¬ 4 ∣ 606643 ∧ r 606643 = 30 := by
  have hs0 : checkSegA 606643 1 0 [.p 3 0,.p 7 0,.p 67 0,.p 3 0,.p 11 0,.p 3 0,.p 3 1,.p 23 0,.p 3 0,.p 3 0,.s [778,776,773,769,763,756,748,738,726,713,698,682,663,643,619,594,565],.p 151 0,.p 3 0,.p 71 0,.p 3 0,.p 7 0,.p 31 0,.p 3 0,.p 3 0,.p 7 0] = some 2 := by rfl
  have hs1 : checkSegA 606643 41 2 [.p 3 1,.p 3 0,.p 7 0,.p 3 0,.s [775,772,768,763,756,748,738,727,714,699,683,664,644,621,596,567],.p 59 0,.p 3 0,.p 3 0,.p 11 0,.p 7 0,.p 3 0,.s [773,770,765,759,751,743,732,720,706,691,674,654,633,609,582,552],.p 3 0,.p 7 0,.p 19 0,.p 3 0,.p 3 0,.p 11 0,.p 23 0,.p 3 0] = some 5 := by rfl
  have hs2 : checkSegA 606643 81 5 [.p 7 0,.p 3 0,.s [769,765,759,752,743,733,722,709,694,677,658,637,614,588,559],.s [768,764,758,751,742,732,721,707,692,675,657,636,612,586,557],.p 3 0,.p 3 0,.s [767,762,756,749,740,730,718,704,689,671,652,631,607,580,550],.p 7 0,.p 3 0,.s [765,761,754,747,737,727,714,700,685,667,647,625,601,574],.p 3 0,.s [764,759,753,745,736,725,712,698,682,664,644,622,597,569],.s [764,759,752,744,735,724,711,697,681,663,642,620,595,567],.p 3 0,.p 3 0,.s [762,757,750,742,732,720,708,693,676,658,637,614,589,560],.s [762,756,749,741,731,719,706,692,675,656,636,613,587,558],.p 3 0,.s [760,755,747,739,729,717,704,689,672,653,632,609,583,553],.p 3 0] = some 14 := by rfl
  have hs3 : checkSegA 606643 121 14 [.p 3 1,.p 7 0,.p 3 0,.p 3 0,.p 7 0,.s [756,749,742,732,722,709,695,679,661,642,619,595,567],.p 3 0,.p 239 0,.p 3 0,.p 67 0,.p 11 0,.p 3 0,.p 3 0,.s [750,743,734,724,712,699,684,667,648,627,604,577,548],.p 3 1,.p 3 0,.p 23 0,.p 3 0,.p 7 0,.p 19 0] = some 16 := by rfl
  have hs4 : checkSegA 606643 161 16 [.p 3 0,.p 3 0,.p 7 0,.p 11 0,.p 3 0,.p 7 0,.p 3 0,.p 3 1,.s [737,728,718,706,693,678,661,642,621,597,571,541],.p 3 0,.p 3 0,.p 19 0,.p 11 0,.p 3 0,.p 11 0,.p 3 0,.p 7 0,.s [727,718,707,694,680,664,645,625,602,577,548],.p 3 0,.p 3 0] = some 18 := by rfl
  have hs5 : checkSegA 606643 201 18 [.s [724,714,703,690,675,659,640,619,596,570,541],.p 3 1,.p 3 0,.p 11 0,.p 3 0,.p 11 0,.p 7 0,.p 3 0,.p 3 0,.p 31 0,.p 7 0,.p 3 0,.s [710,699,686,672,655,637,616,593,568,539],.p 3 0,.p 11 0,.s [706,695,681,667,650,631,610,586,560,530],.p 3 0,.p 3 0,.s [702,690,677,662,644,625,603,579,552],.s [701,689,675,660,642,623,601,577,550]] = some 22 := by rfl
  have hs6 : checkSegA 606643 241 22 [.p 3 0,.s [698,686,672,656,639,619,597,572,544],.p 3 0,.s [695,683,669,653,635,615,592,567,539],.p 7 0,.p 3 0,.p 3 0,.p 7 0,.p 47 0,.p 3 0,.s [685,671,656,640,621,599,575,548],.p 3 0,.s [682,668,653,636,616,595,570,543],.s [680,666,651,634,614,592,568,540],.p 3 0,.p 3 0,.p 11 0,.s [674,659,644,626,605,583,557,529],.p 3 0,.p 103 0] = some 26 := by rfl
  have hs7 : checkSegA 606643 281 26 [.p 3 0,.p 3 1,.s [665,650,634,615,594,570,544,514],.p 3 0,.p 3 0,.p 7 0,.s [658,643,626,606,584,560,532],.p 3 0,.p 7 0,.p 3 0,.s [651,635,617,597,574,549,520],.p 59 0,.p 3 0,.p 3 0,.p 131 0,.p 3 1,.p 3 0,.s [637,620,601,580,556,529],.p 3 0,.p 7 0] = some 28 := by rfl
  have hs8 : checkSegA 606643 321 28 [.s [631,614,594,572,547,519],.p 3 0,.p 3 0,.s [625,607,587,564,539,510],.s [623,605,585,562,536,507],.p 3 0,.p 7 0,.p 3 0,.p 3 1,.p 7 0,.p 3 0,.p 3 0,.s [605,586,564,539,511],.p 7 0,.p 3 0,.p 47 0,.p 3 0,.s [594,573,550,524,495],.s [591,571,547,521,491],.p 3 0] = some 29 := by rfl
  have hs9 : checkSegA 606643 361 29 [.p 3 0,.p 283 0,.p 3 1,.p 3 0,.s [576,555,530,502],.p 3 0,.p 19 0,.p 7 0,.p 3 0,.p 3 0,.s [561,537,511,481],.p 11 0,.p 3 0,.p 11 0,.p 3 0,.s [547,522,494],.p 311 0,.p 3 0,.p 3 0,.p 23 0] = some 30 := by rfl
  have hs10 : checkSegA 606643 401 30 [.p 31 0,.p 3 0,.p 31 0,.p 3 0,.p 7 0,.p 19 0,.p 3 0,.p 3 0,.p 7 0,.p 3 2,.p 3 0,.p 7 0,.p 3 0,.p 11 0,.p 23 0,.p 3 0,.p 3 0,.s [475],.p 7 0,.p 3 0] = some 30 := by rfl
  have hs11 : checkSegA 606643 441 30 [.s [464],.p 3 0,.p 3 1,.s [453]] = some 30 := by rfl
  have htail : checkAllA1 606643 449 30 [] = some 30 := checkAllA_tail (by omega)
  have ha11 := checkAllA_step (b := 449) (by rfl) hs11 htail
  have ha10 := checkAllA_step (b := 441) (by rfl) hs10 ha11
  have ha9 := checkAllA_step (b := 401) (by rfl) hs9 ha10
  have ha8 := checkAllA_step (b := 361) (by rfl) hs8 ha9
  have ha7 := checkAllA_step (b := 321) (by rfl) hs7 ha8
  have ha6 := checkAllA_step (b := 281) (by rfl) hs6 ha7
  have ha5 := checkAllA_step (b := 241) (by rfl) hs5 ha6
  have ha4 := checkAllA_step (b := 201) (by rfl) hs4 ha5
  have ha3 := checkAllA_step (b := 161) (by rfl) hs3 ha4
  have ha2 := checkAllA_step (b := 121) (by rfl) hs2 ha3
  have ha1 := checkAllA_step (b := 81) (by rfl) hs1 ha2
  have ha0 := checkAllA_step (b := 41) (by rfl) hs0 ha1
  exact r_eq_of_cert (by decide) ha0

theorem OMA.solution : OMA.R_oeis_a096021_R1.H1 := by
  intro n hn1 hn30
  interval_cases n
  · exact case_1
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
  · exact case_11
  · exact case_12
  · exact case_13
  · exact case_14
  · exact case_15
  · exact case_16
  · exact case_17
  · exact case_18
  · exact case_19
  · exact case_20
  · exact case_21
  · exact case_22
  · exact case_23
  · exact case_24
  · exact case_25
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
