import OMAReductions.R_oeis_a000166_R3_H3_R1

-- Step oeis-a000166.R3.H3.R1.H1: hypothesis H1 of reduction oeis-a000166.R3.H3.R1
-- Credit: @chrisneeley

namespace OMA_A000166_H1

private inductive BTree where
  | f
  | t
  | n (l r : BTree)

private def BTree.get : BTree → ℕ → Bool
  | .f, _ => false
  | .t, _ => true
  | .n l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)

private def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, q => 1 % q
  | fuel + 1, a, e, q =>
    if e == 0 then 1 % q
    else
      let h := modPowAux fuel a (e / 2) q
      if e % 2 == 0 then (h * h) % q else (a * ((h * h) % q)) % q

private def modPow (a e q : ℕ) : ℕ := modPowAux 13 a e q

private theorem modPowAux_lt (fuel a e q : ℕ) (hq : 0 < q) : modPowAux fuel a e q < q := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hq
  | succ f =>
    simp only [modPowAux]
    split_ifs <;> exact Nat.mod_lt _ hq

private theorem modPowAux_cast : ∀ (fuel a e q : ℕ), e < 2 ^ fuel →
    ((modPowAux fuel a e q : ℕ) : ZMod q) = (a : ZMod q) ^ e
  | 0, a, e, q, he => by
    have : e = 0 := by omega
    subst this; simp [modPowAux]
  | fuel + 1, a, e, q, he => by
    simp only [modPowAux]
    by_cases h0 : e == 0
    · simp only [h0, ↓reduceIte]
      have : e = 0 := by simpa using h0
      subst this; simp
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hene : e ≠ 0 := by simpa using h0
      have hdiv : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ihh := modPowAux_cast fuel a (e / 2) q hdiv
      split_ifs with hev
      · have hmod : e % 2 = 0 := by simpa using hev
        have hsq : e = e / 2 + e / 2 := by omega
        rw [ZMod.natCast_mod]
        push_cast
        rw [ihh, ← pow_add, ← hsq]
      · have hmod : e % 2 = 1 := by
          have : e % 2 ≠ 0 := by simpa using hev
          omega
        rw [ZMod.natCast_mod]
        push_cast
        rw [ZMod.natCast_mod]
        push_cast
        rw [ihh, ← pow_add, ← pow_succ', show (e / 2 + e / 2) + 1 = e by omega]

private theorem modPow_cast (a e q : ℕ) (he : e < 8192) :
    ((modPow a e q : ℕ) : ZMod q) = (a : ZMod q) ^ e :=
  modPowAux_cast 13 a e q he

private def checkDerangTreeAux (q t : ℕ) (good : BTree) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, r, d0, d1 =>
    let ok := !(good.get r) || (d0 != 0 && modPow d0 t q != 1)
    if ok then
      let d2 := ((r + 1) * (d0 + d1)) % q
      checkDerangTreeAux q t good rem (r + 1) d1 d2
    else false

private def checkExtraPrime (k q t : ℕ) (good : BTree) : Bool :=
  (k * t == q - 1) && checkDerangTreeAux q t good q 0 (1 % q) 0

private def checkDerangBadAux (q t : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | rem + 1, r, d0, d1, bad =>
    let (ok, bad') :=
      match bad with
      | h :: tl =>
        if h == r then (true, tl)
        else (d0 != 0 && modPow d0 t q != 1, h :: tl)
      | [] => (d0 != 0 && modPow d0 t q != 1, [])
    if ok then
      let d2 := ((r + 1) * (d0 + d1)) % q
      checkDerangBadAux q t rem (r + 1) d1 d2 bad'
    else false

private def checkBasePrime (k q t : ℕ) (bad : List ℕ) : Bool :=
  (k * t == q - 1) && checkDerangBadAux q t q 0 (1 % q) 0 bad

private def checkAllBase (k : ℕ) : List (ℕ × ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | (q, t, _, bad) :: rest => checkBasePrime k q t bad && checkAllBase k rest

private def checkAllExtra (k : ℕ) : List (ℕ × ℕ × BTree) → Bool
  | [] => true
  | (q, t, tree) :: rest => checkExtraPrime k q t tree && checkAllExtra k rest

private theorem good_of_check (q t r d0 : ℕ) (hq : q.Prime) (ht : t < 8192)
    (hd0 : d0 = numDerangements r % q)
    (hok : (d0 != 0 && modPow d0 t q != 1) = true) :
    ¬ q ∣ numDerangements r ∧ (numDerangements r : ZMod q) ^ t ≠ 1 := by
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
  rcases hok with ⟨hd0_ne, hpow_ne⟩
  constructor
  · intro hdvd; apply hd0_ne; rw [hd0]; exact Nat.mod_eq_zero_of_dvd hdvd
  · intro h1; apply hpow_ne
    have hcast : ((modPow d0 t q : ℕ) : ZMod q) = (1 : ZMod q) := by
      rw [modPow_cast d0 t q ht, hd0, ZMod.natCast_mod, h1]
    have hlt : modPow d0 t q < q := modPowAux_lt 13 d0 t q hq.pos
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one'' hq.ne_one] at hval
    exact hval

private theorem derang_step (q r d0 d1 : ℕ)
    (hd0 : d0 = numDerangements r % q) (hd1 : d1 = numDerangements (r + 1) % q) :
    ((r + 1) * (d0 + d1)) % q = numDerangements (r + 1 + 1) % q := by
  rw [numDerangements_add_two, hd0, hd1]
  simp [Nat.mul_mod, Nat.add_mod]

private theorem checkDerangTreeAux_sound (q t : ℕ) (hq : q.Prime) (ht : t < 8192) (good : BTree) :
    ∀ (rem r d0 d1 : ℕ),
      d0 = numDerangements r % q →
      d1 = numDerangements (r + 1) % q →
      checkDerangTreeAux q t good rem r d0 d1 = true →
      ∀ j < rem, good.get (r + j) = true →
        ¬ q ∣ numDerangements (r + j) ∧ (numDerangements (r + j) : ZMod q) ^ t ≠ 1 := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ j hj; omega
  | succ rem ih =>
    intro r d0 d1 hd0 hd1 hchk j hj hgood
    simp only [checkDerangTreeAux] at hchk
    by_cases hok : (!(good.get r) || (d0 != 0 && modPow d0 t q != 1)) = true
    · simp only [hok, ↓reduceIte] at hchk
      cases j with
      | zero =>
        simp only [Nat.add_zero] at hgood ⊢
        rw [hgood] at hok
        simp only [Bool.not_true, Bool.false_or] at hok
        exact good_of_check q t r d0 hq ht hd0 hok
      | succ j' =>
        have hres := ih (r + 1) d1 (((r + 1) * (d0 + d1)) % q) hd1 (derang_step q r d0 d1 hd0 hd1) hchk j' (by omega)
          (by simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hgood)
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hres
    · simp [hok] at hchk

private theorem checkDerangBadAux_sound (q t : ℕ) (hq : q.Prime) (ht : t < 8192) :
    ∀ (rem r d0 d1 : ℕ) (bad : List ℕ),
      d0 = numDerangements r % q →
      d1 = numDerangements (r + 1) % q →
      checkDerangBadAux q t rem r d0 d1 bad = true →
      ∀ j < rem, (r + j) ∈ bad ∨
        (¬ q ∣ numDerangements (r + j) ∧ (numDerangements (r + j) : ZMod q) ^ t ≠ 1) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ j hj; omega
  | succ rem ih =>
    intro r d0 d1 bad hd0 hd1 hchk j hj
    simp only [checkDerangBadAux] at hchk
    cases bad with
    | nil =>
      simp only [] at hchk
      by_cases hok : (d0 != 0 && modPow d0 t q != 1) = true
      · simp only [hok, ↓reduceIte] at hchk
        cases j with
        | zero =>
          right; simp only [Nat.add_zero]
          exact good_of_check q t r d0 hq ht hd0 hok
        | succ j' =>
          have hres := ih (r + 1) d1 (((r + 1) * (d0 + d1)) % q) [] hd1 (derang_step q r d0 d1 hd0 hd1) hchk j' (by omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hres
      · simp [hok] at hchk
    | cons h tl =>
      simp only [] at hchk
      by_cases hhr : h == r
      · simp only [hhr, ↓reduceIte] at hchk
        cases j with
        | zero =>
          left; simp only [Nat.add_zero]
          have : h = r := by simpa using hhr
          simp [this]
        | succ j' =>
          have hres := ih (r + 1) d1 (((r + 1) * (d0 + d1)) % q) tl hd1 (derang_step q r d0 d1 hd0 hd1) hchk j' (by omega)
          rcases hres with hmem | hgood
          · left; exact List.mem_cons_of_mem _ (by simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hmem)
          · right; simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hgood
      · simp only [hhr, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hok : (d0 != 0 && modPow d0 t q != 1) = true
        · simp only [hok, ↓reduceIte] at hchk
          cases j with
          | zero =>
            right; simp only [Nat.add_zero]
            exact good_of_check q t r d0 hq ht hd0 hok
          | succ j' =>
            have hres := ih (r + 1) d1 (((r + 1) * (d0 + d1)) % q) (h :: tl) hd1 (derang_step q r d0 d1 hd0 hd1) hchk j' (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hres
        · simp [hok] at hchk

private def anyExtraGood (n : ℕ) : List (ℕ × ℕ × BTree) → Bool
  | [] => false
  | (q, _, tree) :: rest => tree.get (n % q) || anyExtraGood n rest

private def checkLiftsAux (c M lo hi : ℕ) (extra : List (ℕ × ℕ × BTree)) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, j =>
    let n := c + j * M
    if n < lo || hi < n || anyExtraGood n extra then
      checkLiftsAux c M lo hi extra rem (j + 1)
    else false

private def checkCoverAux (lo hi : ℕ) (extra : List (ℕ × ℕ × BTree)) (M c : ℕ) :
    List (ℕ × ℕ × ℕ × List ℕ) → Bool
  | [] => checkLiftsAux c M lo hi extra (hi / M + 1) 0
  | (q, _, inv, bad) :: rest =>
    ((M * inv) % q == 1 % q) &&
    bad.all (fun b =>
      let u := ((b + q - c % q) * inv) % q
      checkCoverAux lo hi extra (M * q) (c + M * u) rest)

private def checkCover (lo hi : ℕ) (base : List (ℕ × ℕ × ℕ × List ℕ)) (extra : List (ℕ × ℕ × BTree)) : Bool :=
  checkCoverAux lo hi extra 1 0 base

private theorem checkLiftsAux_sound (c M lo hi : ℕ) (extra : List (ℕ × ℕ × BTree)) :
    ∀ rem j, checkLiftsAux c M lo hi extra rem j = true →
      ∀ i, j ≤ i → i < j + rem →
        lo ≤ c + i * M → c + i * M ≤ hi → anyExtraGood (c + i * M) extra = true := by
  intro rem
  induction rem with
  | zero => intro j _ i h1 h2; omega
  | succ rem ih =>
    intro j hchk i hji hilt hlo hhi
    simp only [checkLiftsAux] at hchk
    by_cases hok : (c + j * M < lo || hi < c + j * M || anyExtraGood (c + j * M) extra) = true
    · simp only [hok, ↓reduceIte] at hchk
      by_cases heq : i = j
      · subst heq
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
        rcases hok with (h1 | h2) | h3
        · omega
        · omega
        · exact h3
      · exact ih (j + 1) hchk i (by omega) (by omega) hlo hhi
    · simp [hok] at hchk

private theorem crt_step (n M q c inv b : ℕ) (_hM : 0 < M) (hq : 1 < q)
    (hc : c < M) (hb : b < q) (hnM : n % M = c) (hnq : n % q = b)
    (hinv : (M * inv) % q = 1 % q) :
    let u := ((b + q - c % q) * inv) % q
    c + M * u < M * q ∧ n % (M * q) = c + M * u := by
  intro u
  have hu : u < q := Nat.mod_lt _ (by omega)
  have hlt : c + M * u < M * q := by
    calc c + M * u < M + M * u := by omega
      _ = M * (u + 1) := by ring
      _ ≤ M * q := Nat.mul_le_mul_left M (by omega)
  refine ⟨hlt, ?_⟩
  have hcop : Nat.Coprime M q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd M q ∣ M * inv := dvd_mul_of_dvd_left (Nat.gcd_dvd_left M q) inv
    have hd2 : Nat.gcd M q ∣ q := Nat.gcd_dvd_right M q
    have h1mod : 1 % q = 1 := Nat.mod_eq_of_lt hq
    rw [h1mod] at hinv
    have hdiv : Nat.gcd M q ∣ 1 := by
      have := (Nat.dvd_mod_iff hd2).mpr hd1
      rwa [hinv] at this
    exact Nat.eq_one_of_dvd_one hdiv
  have hmodM : n ≡ c + M * u [MOD M] := by
    rw [Nat.ModEq, hnM, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have hmodq : n ≡ c + M * u [MOD q] := by
    rw [Nat.ModEq, hnq]
    symm
    have hcm : c % q < q := Nat.mod_lt _ (by omega)
    have hcast : ((c + M * u : ℕ) : ZMod q) = (b : ZMod q) := by
      have hinvZ : ((M : ZMod q) * (inv : ZMod q)) = 1 := by
        have := congrArg (Nat.cast (R := ZMod q)) hinv
        simpa [ZMod.natCast_mod] using this
      have huZ : (u : ZMod q) = ((b + q - c % q : ℕ) : ZMod q) * (inv : ZMod q) := by
        dsimp [u]; rw [ZMod.natCast_mod]; push_cast; rfl
      have hsub : ((b + q - c % q : ℕ) : ZMod q) + ((c % q : ℕ) : ZMod q) = (b : ZMod q) := by
        have : (b + q - c % q) + c % q = b + q := by omega
        have h1 := congrArg (Nat.cast (R := ZMod q)) this
        push_cast at h1
        simpa [ZMod.natCast_self] using h1
      push_cast
      rw [huZ]
      have hring : (c : ZMod q) + (M : ZMod q) * (((b + q - c % q : ℕ) : ZMod q) * (inv : ZMod q)) =
          (c : ZMod q) + ((M : ZMod q) * (inv : ZMod q)) * ((b + q - c % q : ℕ) : ZMod q) := by ring
      rw [hring, hinvZ, one_mul]
      have hcmod : (c : ZMod q) = ((c % q : ℕ) : ZMod q) := by rw [ZMod.natCast_mod]
      rw [hcmod, add_comm, hsub]
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hb] at hval
    exact hval
  have hmodMq : n ≡ c + M * u [MOD M * q] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmodM, hmodq⟩
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hmodMq
  exact hmodMq

private theorem checkCoverAux_sound (k lo hi : ℕ) (hk : 1 ≤ k) (extra : List (ℕ × ℕ × BTree)) (n : ℕ)
    (hlo : lo ≤ n) (hhi : n ≤ hi) :
    ∀ (base : List (ℕ × ℕ × ℕ × List ℕ)) (M c : ℕ),
      0 < M → c < M → n % M = c →
      (∀ x ∈ base, x.1.Prime ∧ x.1 < 5000) →
      checkAllBase k base = true →
      checkCoverAux lo hi extra M c base = true →
      (∃ q t : ℕ, q.Prime ∧ q < 5000 ∧ k * t = q - 1 ∧
        ¬ q ∣ numDerangements (n % q) ∧ (numDerangements (n % q) : ZMod q) ^ t ≠ 1) ∨
      anyExtraGood n extra = true := by
  intro base
  induction base with
  | nil =>
    intro M c hM hc hnM _ _ hcov
    right
    simp only [checkCoverAux] at hcov
    have hdiv : n = c + (n / M) * M := by
      have := Nat.div_add_mod n M
      rw [hnM] at this
      linarith
    have hj : n / M < hi / M + 1 := by
      have : n / M ≤ hi / M := Nat.div_le_div_right hhi
      omega
    have hres := checkLiftsAux_sound c M lo hi extra (hi / M + 1) 0 hcov (n / M) (Nat.zero_le _) (by omega)
    rw [← hdiv] at hres
    exact hres hlo hhi
  | cons hd tl ih =>
    rcases hd with ⟨q, t, inv, bad⟩
    intro M c hM hc hnM hprimes hbase hcov
    have hq_info := hprimes (q, t, inv, bad) (by simp)
    dsimp only at hq_info
    rcases hq_info with ⟨hq_prime, hq_lt⟩
    simp only [checkAllBase, Bool.and_eq_true] at hbase
    rcases hbase with ⟨hb_hd, hb_tl⟩
    simp only [checkBasePrime, Bool.and_eq_true, beq_iff_eq] at hb_hd
    rcases hb_hd with ⟨hkt, hder⟩
    have ht_lt : t < 8192 := by have : t ≤ k * t := Nat.le_mul_of_pos_left t hk; omega
    have hstep := checkDerangBadAux_sound q t hq_prime ht_lt q 0 (1 % q) 0 bad
      (by simp) (by simp) hder (n % q) (Nat.mod_lt _ hq_prime.pos)
    simp only [Nat.zero_add] at hstep
    rcases hstep with hmem | hgood
    · simp only [checkCoverAux, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcov
      rcases hcov with ⟨hinv, hall⟩
      have hcrt := crt_step n M q c inv (n % q) hM hq_prime.one_lt hc (Nat.mod_lt _ hq_prime.pos) hnM rfl hinv
      rcases hcrt with ⟨hlt', hmod'⟩
      have htl_cov := hall (n % q) hmem
      exact ih (M * q) (c + M * (((n % q + q - c % q) * inv) % q))
        (Nat.mul_pos hM hq_prime.pos) hlt' hmod'
        (fun x hx => hprimes x (List.mem_cons_of_mem _ hx)) hb_tl htl_cov
    · left
      exact ⟨q, t, hq_prime, hq_lt, hkt, hgood.1, hgood.2⟩

private theorem anyExtraGood_sound (k n : ℕ) (hk : 1 ≤ k) :
    ∀ (extra : List (ℕ × ℕ × BTree)),
      (∀ x ∈ extra, x.1.Prime ∧ x.1 < 5000) →
      checkAllExtra k extra = true →
      anyExtraGood n extra = true →
      ∃ q t : ℕ, q.Prime ∧ q < 5000 ∧ k * t = q - 1 ∧
        ¬ q ∣ numDerangements (n % q) ∧ (numDerangements (n % q) : ZMod q) ^ t ≠ 1 := by
  intro extra
  induction extra with
  | nil => intro _ _ h; simp [anyExtraGood] at h
  | cons hd tl ih =>
    rcases hd with ⟨q, t, tree⟩
    intro hprimes hextra hany
    have hq_info := hprimes (q, t, tree) (by simp)
    dsimp only at hq_info
    rcases hq_info with ⟨hq_prime, hq_lt⟩
    simp only [checkAllExtra, Bool.and_eq_true] at hextra
    rcases hextra with ⟨he_hd, he_tl⟩
    simp only [anyExtraGood, Bool.or_eq_true] at hany
    rcases hany with hthis | hrest
    · simp only [checkExtraPrime, Bool.and_eq_true, beq_iff_eq] at he_hd
      rcases he_hd with ⟨hkt, hder⟩
      have ht_lt : t < 8192 := by have : t ≤ k * t := Nat.le_mul_of_pos_left t hk; omega
      have hgood := checkDerangTreeAux_sound q t hq_prime ht_lt tree q 0 (1 % q) 0
        (by simp) (by simp) hder (n % q) (Nat.mod_lt _ hq_prime.pos) (by simpa using hthis)
      simp only [Nat.zero_add] at hgood
      exact ⟨q, t, hq_prime, hq_lt, hkt, hgood.1, hgood.2⟩
    · exact ih (fun x hx => hprimes x (List.mem_cons_of_mem _ hx)) he_tl hrest

private theorem solve_of_cert (k lo hi : ℕ) (hk : 1 ≤ k)
    (base : List (ℕ × ℕ × ℕ × List ℕ)) (extra : List (ℕ × ℕ × BTree))
    (hpb : ∀ x ∈ base, x.1.Prime ∧ x.1 < 5000)
    (hpe : ∀ x ∈ extra, x.1.Prime ∧ x.1 < 5000)
    (hcb : checkAllBase k base = true)
    (hce : checkAllExtra k extra = true)
    (hcov : checkCover lo hi base extra = true)
    (n : ℕ) (hlo : lo ≤ n) (hhi : n ≤ hi) :
    ∃ q t : ℕ, q.Prime ∧ q < 5000 ∧ k * t = q - 1 ∧
      ¬ q ∣ numDerangements (n % q) ∧ (numDerangements (n % q) : ZMod q) ^ t ≠ 1 := by
  have h := checkCoverAux_sound k lo hi hk extra n hlo hhi base 1 0
    Nat.one_pos Nat.one_pos (Nat.mod_one n) hpb hcb hcov
  rcases h with hbase | hextra
  · exact hbase
  · exact anyExtraGood_sound k n hk extra hpe hce hextra

private def base_3 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (229, 76, 1, [0, 1, 2, 3, 5, 7, 8, 9, 10, 15, 16, 21, 25, 27, 37, 41, 49, 54, 57, 62, 69, 70, 75, 78, 86, 87, 88, 103, 105, 106, 108, 116, 117, 119, 121, 126, 127, 128, 129, 130, 131, 134, 135, 136, 140, 145, 148, 149, 150, 154, 155, 162, 166, 169, 170, 174, 183, 184, 192, 194, 198, 204, 205, 206, 207, 213, 218, 223, 225]),
  (61, 20, 4, [0, 1, 2, 4, 7, 9, 10, 16, 18, 20, 25, 27, 28, 33, 35, 39, 50, 54, 57]),
  (73, 24, 59, [0, 1, 2, 4, 6, 9, 10, 13, 15, 26, 30, 32, 34, 42, 44, 46, 47, 48, 50, 51, 52, 54, 56, 63, 70])
]

private def extra_3 : List (ℕ × ℕ × BTree) := [
  (271, 90, (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n .t (.n .f .t)) .t)) (.n (.n (.n (.n .f .t) (.n .f .t)) (.n (.n .t .f) .f)) (.n (.n .t (.n .t .f)) .f))) (.n (.n (.n (.n (.n (.n .f .t) .t) (.n .t .f)) (.n .f .t)) (.n (.n (.n .f .t) (.n .t .f)) .t)) (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n (.n .f .t) .t))))) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n .t .f)) (.n .t (.n .f .t))) (.n (.n .t .f) (.n .t (.n .t .f)))) (.n (.n .t (.n (.n .f .t) .t)) (.n (.n (.n .t .f) (.n .f .t)) .t))) (.n (.n (.n (.n (.n .t .f) (.n .f .t)) (.n (.n .t .f) .t)) (.n (.n (.n .t .f) .f) .t)) (.n (.n .t (.n .t (.n .f .t))) (.n (.n .t (.n .t .f)) .t))))) (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .f) .t) .t) (.n .t (.n .t (.n .t .f)))) (.n (.n (.n (.n (.n .t .f) .t) (.n .f .t)) (.n (.n .f .t) .t)) (.n .t (.n .t (.n .f .t))))) (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .t .f) .t)) (.n (.n .t (.n .t .f)) .t)) (.n (.n (.n (.n (.n .t .f) .t) .t) .t) (.n (.n .t (.n .t .f)) (.n (.n .f .t) (.n .t .f)))))) (.n (.n (.n (.n (.n (.n (.n .t .f) .t) (.n .f .t)) (.n (.n .f .t) .f)) (.n (.n .t (.n .t .f)) (.n .f .t))) (.n (.n (.n (.n .t .f) .t) (.n .t .f)) (.n (.n (.n .f .t) (.n .t .f)) (.n (.n .t .f) .t)))) (.n (.n (.n (.n (.n .t .f) (.n .t .f)) (.n (.n .t .f) .t)) (.n (.n .f (.n .f .t)) (.n .t (.n .f .t)))) (.n (.n (.n (.n .t .f) .t) .t) (.n (.n .f .t) .t))))))),
  (181, 60, (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n .t .f)) (.n (.n .t .f) (.n (.n .t .f) .t))) (.n (.n .t (.n (.n .t .f) .t)) .t)) (.n (.n (.n .t (.n .t .f)) (.n (.n .f .t) (.n .t .f))) (.n .t (.n (.n (.n .t .f) .t) (.n .t .f))))) (.n (.n (.n (.n (.n (.n .f .t) .f) .t) (.n .f (.n .t .f))) (.n (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t)) (.n (.n .t .f) .t))) (.n (.n (.n (.n (.n .t .f) .t) (.n (.n .t .f) .f)) (.n .f .t)) (.n (.n .t (.n .t .f)) (.n (.n .t .f) (.n .f .t)))))) (.n (.n (.n (.n (.n (.n (.n .f .t) .f) (.n (.n .t .f) .f)) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .t .f) .t) .t))) (.n (.n .t (.n .t (.n .t .f))) (.n (.n (.n (.n .t .f) .t) (.n (.n .t .f) .f)) (.n (.n (.n .t .f) .f) (.n .t .f))))) (.n (.n (.n (.n (.n (.n .t .f) .t) (.n .t .f)) (.n (.n .t .f) .t)) (.n (.n .f .t) (.n .t (.n .t .f)))) (.n (.n (.n (.n (.n .t .f) .t) .t) .t) (.n (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t)) (.n .t (.n .t .f)))))))),
  (409, 136, (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n (.n .f .t) .f)) (.n (.n (.n .t .f) .t) (.n .t .f))) (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .f .t) .f))) (.n (.n (.n (.n .t (.n .t .f)) (.n .t .f)) .t) (.n (.n (.n (.n .t .f) (.n .t .f)) (.n .t .f)) (.n (.n (.n .t .f) .f) .t)))) (.n (.n (.n (.n (.n (.n .t .f) .t) .t) (.n (.n .f .t) (.n .t .f))) (.n (.n (.n .t .f) (.n .f .t)) (.n .f (.n (.n .t .f) .t)))) (.n (.n (.n (.n (.n .t .f) (.n .f .t)) (.n (.n .f .t) .t)) (.n (.n (.n .t .f) .t) (.n .t .f))) (.n (.n (.n (.n .t .f) .f) (.n (.n .t .f) .t)) (.n (.n .t .f) .t))))) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t)) (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t))) (.n (.n (.n .t (.n .t .f)) (.n (.n .t .f) .t)) (.n (.n .t .f) .f))) (.n (.n (.n (.n .t (.n .f .t)) (.n (.n .f .t) .t)) (.n (.n (.n .f .t) .t) .t)) (.n (.n (.n (.n .f .t) .t) (.n .t .f)) (.n .f .t)))) (.n (.n (.n (.n (.n (.n .t .f) .t) .t) (.n (.n (.n .f .t) .t) (.n (.n .t .f) .t))) (.n (.n .t (.n (.n .f .t) .t)) (.n .t (.n (.n .t .f) .t)))) (.n (.n (.n (.n .f .t) (.n (.n .t .f) .f)) (.n .t (.n (.n .t .f) .t))) (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .f .t) .t)))))) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n (.n (.n .t .f) .f) .t)) (.n (.n (.n .t (.n .f .t)) .t) (.n .f (.n .f .t)))) (.n (.n (.n (.n .f (.n .f .t)) (.n (.n .t .f) .t)) (.n (.n (.n .t .f) .t) (.n (.n .t .f) .t))) (.n (.n .t (.n .f .t)) (.n (.n .f .t) (.n (.n .f .t) .t))))) (.n (.n (.n .t (.n .t (.n (.n .t .f) .t))) (.n (.n .t (.n .t .f)) .t)) (.n (.n (.n (.n (.n .t .f) .t) (.n .t .f)) (.n .t (.n .f .t))) (.n (.n (.n (.n .f .t) .f) .t) .t)))) (.n (.n (.n (.n (.n (.n (.n .t .f) .t) (.n (.n .f .t) .f)) (.n (.n (.n .f .t) .t) .t)) (.n (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t)) (.n .t (.n .t .f)))) (.n (.n (.n .t (.n (.n .t .f) .t)) (.n (.n (.n .f .t) .t) (.n (.n .f .t) .f))) (.n (.n (.n (.n .f .t) .f) (.n (.n .t .f) .f)) (.n (.n (.n .f .t) .f) (.n .t .f))))) (.n (.n (.n (.n (.n .t .f) .t) (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t))) (.n (.n .t (.n .f .t)) (.n (.n (.n .t .f) .t) .t))) (.n (.n (.n (.n .t .f) (.n .t .f)) .t) (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .f .t) .t) (.n .t .f))))))))),
  (397, 132, (.n (.n (.n (.n (.n (.n (.n (.n .f (.n .t .f)) .t) (.n (.n (.n .t .f) .f) (.n .t .f))) (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .t .f) .t))) (.n (.n (.n (.n .t (.n .f .t)) (.n (.n .f .t) .t)) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n .t .f) (.n (.n .t .f) .t)) .t))) (.n (.n (.n .t (.n (.n (.n .f .t) .f) (.n (.n .t .f) .t))) (.n (.n (.n (.n .t .f) .f) .t) (.n (.n (.n .t .f) .f) (.n .t .f)))) (.n (.n .t (.n (.n .t .f) .t)) (.n (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t)) (.n (.n .f .t) (.n .f .t)))))) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n (.n .t .f) .t)) (.n (.n .f .t) (.n (.n .f .t) .f))) (.n (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t)) (.n (.n (.n .f .t) .f) .t))) (.n (.n (.n .t (.n (.n .t .f) .t)) (.n .t (.n (.n .f .t) .f))) (.n (.n .t (.n (.n .f .t) .t)) (.n (.n (.n .t .f) .t) (.n .t .f))))) (.n (.n (.n (.n .t (.n (.n .f .t) .t)) (.n (.n .f .t) (.n (.n .t .f) .f))) (.n (.n .t (.n (.n .f .t) .f)) (.n (.n .f .t) (.n .f .t)))) (.n (.n (.n (.n (.n .t .f) .t) .f) (.n .t (.n .t .f))) (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .f .t) .t) .t)))))) (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t))) (.n (.n .t (.n .t .f)) (.n (.n .t .f) (.n (.n .f .t) .t)))) (.n (.n (.n (.n .t (.n .t .f)) (.n (.n .f .t) .f)) (.n (.n .t .f) (.n (.n .t .f) .f))) (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .f .t) (.n (.n .f .t) .t))))) (.n (.n (.n (.n (.n .t (.n .t .f)) (.n (.n .t .f) .t)) (.n .t (.n (.n .f .t) .t))) (.n (.n (.n (.n .t .f) .f) (.n (.n .f .t) .t)) (.n (.n (.n .t .f) .t) (.n (.n .t .f) .t)))) (.n (.n .t (.n .t (.n .t .f))) (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .t .f) .t) .t))))) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n .f .t))) (.n (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t)) (.n (.n (.n .t .f) .t) (.n .t .f)))) (.n (.n (.n (.n (.n .f .t) (.n .t .f)) (.n .t .f)) (.n (.n .f .t) (.n (.n .f .t) .t))) (.n (.n .t (.n (.n .f .t) .f)) (.n .t .f)))) (.n (.n (.n (.n (.n (.n .t .f) .t) (.n (.n .t .f) .t)) (.n (.n (.n .f .t) .t) (.n (.n .t .f) .t))) (.n (.n (.n (.n .f .t) .t) (.n (.n .t .f) .t)) (.n (.n .f .t) (.n .f .t)))) (.n (.n (.n (.n (.n .t .f) .f) (.n (.n .f .t) .f)) (.n .t (.n .t .f))) (.n (.n (.n .t .f) (.n (.n .t .f) .f)) .t))))))),
  (97, 32, (.n (.n (.n (.n (.n (.n (.n .f .t) (.n .f .t)) .t) (.n (.n (.n .f .t) .t) (.n (.n .t .f) .t))) (.n (.n (.n (.n .t .f) .t) .t) (.n (.n .t .f) (.n (.n .f .t) .f)))) (.n (.n (.n (.n (.n .f .t) .f) (.n (.n .t .f) .t)) (.n (.n .f .t) .t)) (.n (.n (.n .t .f) .t) (.n (.n (.n .f .t) .f) .t)))) (.n (.n (.n (.n (.n (.n .f .t) .f) (.n (.n .f .t) .f)) (.n .t (.n (.n .f .t) .f))) (.n (.n (.n (.n .t .f) .t) (.n (.n .t .f) .f)) (.n (.n (.n .t .f) .t) (.n (.n .t .f) .t)))) (.n (.n (.n (.n .t .f) .t) (.n (.n (.n .t .f) .t) (.n .t .f))) (.n (.n (.n .t .f) .t) (.n (.n (.n .f .t) .f) (.n .f .t))))))),
  (79, 26, (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n .t .f)) (.n (.n .t .f) .t)) (.n (.n (.n .t .f) .f) (.n (.n .t .f) .t))) (.n (.n (.n (.n (.n .f .t) .t) (.n .f .t)) (.n .t (.n .f .t))) (.n (.n (.n .t .f) .t) (.n (.n (.n .f .t) .t) (.n .f .t))))) (.n (.n (.n (.n (.n (.n .f .t) .f) .t) (.n .f (.n .f .t))) (.n (.n (.n (.n .t .f) .f) (.n .t .f)) (.n .t .f))) (.n (.n (.n (.n .t .f) .f) (.n .t (.n .t .f))) (.n .t (.n (.n .t .f) .t)))))),
  (421, 140, (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) (.n .f .t)) (.n .f .t)) (.n .t (.n .t .f))) (.n (.n (.n (.n .f .t) (.n .f .t)) .t) (.n (.n .f .t) .t))) (.n (.n (.n (.n (.n .t .f) .t) (.n (.n .t .f) .t)) (.n (.n .t .f) (.n (.n .f .t) .t))) (.n (.n (.n (.n .f .t) (.n .t .f)) .t) (.n .f (.n (.n .f .t) .t))))) (.n (.n (.n .t (.n (.n (.n .t .f) .f) .t)) (.n (.n (.n .f .t) (.n (.n .t .f) .t)) (.n (.n (.n .t .f) .t) .t))) (.n (.n (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t)) (.n (.n (.n .f .t) .f) .t)) (.n (.n (.n (.n .f .t) .t) (.n (.n .t .f) .t)) (.n (.n .f .t) (.n (.n .f .t) .t)))))) (.n (.n (.n (.n (.n (.n (.n .f .t) (.n .t .f)) (.n (.n .t .f) .t)) (.n (.n .t (.n .t .f)) .t)) (.n (.n (.n .t (.n .f .t)) (.n .t .f)) (.n (.n .f .t) .t))) (.n (.n (.n .t (.n (.n .f .t) .t)) (.n .f (.n (.n .f .t) .t))) (.n (.n (.n (.n .t .f) .t) (.n (.n .f .t) .f)) (.n (.n .t .f) .t)))) (.n (.n (.n .t (.n .t (.n .t .f))) (.n (.n (.n .t (.n .f .t)) (.n (.n .f .t) .t)) (.n (.n .t .f) (.n (.n .t .f) .t)))) (.n (.n (.n (.n (.n .t .f) (.n .f .t)) .t) (.n (.n (.n .t .f) .f) .t)) (.n (.n .t (.n .t .f)) (.n (.n (.n .t .f) .f) (.n (.n .t .f) .t))))))) (.n (.n (.n (.n (.n (.n (.n .f .t) (.n .f .t)) (.n (.n (.n .f .t) .t) (.n (.n .t .f) .f))) (.n (.n (.n (.n .t .f) (.n .t .f)) .t) (.n (.n (.n .f .t) .f) (.n .t .f)))) (.n (.n (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t)) (.n .f (.n (.n .f .t) .t))) (.n (.n (.n .t .f) (.n .t .f)) .t))) (.n (.n (.n (.n (.n (.n .f .t) (.n .t .f)) (.n (.n .t .f) .t)) (.n .t (.n .t .f))) (.n (.n (.n .t (.n .f .t)) .t) (.n .f (.n (.n .f .t) .f)))) (.n (.n (.n (.n (.n .t .f) .f) (.n (.n .f .t) .t)) (.n .t (.n .t .f))) (.n (.n (.n .t (.n .f .t)) (.n (.n .f .t) .f)) (.n (.n (.n .t .f) .t) (.n (.n .t .f) .t)))))) (.n (.n (.n (.n (.n (.n (.n .t .f) .t) (.n (.n .t .f) .t)) (.n (.n .t (.n .f .t)) (.n (.n .t .f) .f))) (.n (.n (.n (.n .f .t) (.n .f .t)) (.n (.n .f .t) .f)) (.n (.n (.n .t .f) .f) (.n (.n .t .f) .t)))) (.n (.n (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t)) .t) (.n (.n (.n (.n .f .t) (.n .t .f)) .t) (.n .t (.n (.n .f .t) .t))))) (.n (.n (.n (.n .t (.n (.n .f .t) .t)) (.n .f .t)) (.n (.n (.n (.n .t .f) (.n .t .f)) .t) (.n .t (.n (.n .f .t) .t)))) (.n (.n (.n .t (.n .t .f)) (.n (.n .t .f) (.n (.n .t .f) .f))) (.n (.n (.n (.n .f .t) .t) (.n (.n .f .t) .f)) (.n (.n .t .f) (.n (.n .t .f) .t))))))))),
  (37, 12, (.n (.n (.n (.n (.n .f .t) (.n .t .f)) (.n .t .f)) (.n (.n (.n (.n .f .t) .f) .f) (.n .f (.n .f .t)))) (.n (.n (.n (.n .f .t) .f) (.n (.n .t .f) .t)) (.n (.n (.n .t .f) .f) .t))))
]

set_option maxRecDepth 20000 in
private theorem check_base_3 : checkAllBase 3 base_3 = true := by decide

set_option maxRecDepth 20000 in
private theorem check_extra_3 : checkAllExtra 3 extra_3 = true := by decide

private def bad3_c0 : List ℕ := [0, 1, 2, 3, 5, 7, 8, 9, 10]
private theorem check_cover_3_c0 :
    bad3_c0.all (fun b =>
      let u := ((b + 229 - 0 % 229) * 1) % 229
      checkCoverAux 10001 1000000 extra_3 (1 * 229) (0 + 1 * u) [(61, 20, 4, [0, 1, 2, 4, 7, 9, 10, 16, 18, 20, 25, 27, 28, 33, 35, 39, 50, 54, 57]), (73, 24, 59, [0, 1, 2, 4, 6, 9, 10, 13, 15, 26, 30, 32, 34, 42, 44, 46, 47, 48, 50, 51, 52, 54, 56, 63, 70])]) = true := by decide

private def bad3_c1 : List ℕ := [15, 16, 21, 25, 27, 37, 41, 49, 54]
private theorem check_cover_3_c1 :
    bad3_c1.all (fun b =>
      let u := ((b + 229 - 0 % 229) * 1) % 229
      checkCoverAux 10001 1000000 extra_3 (1 * 229) (0 + 1 * u) [(61, 20, 4, [0, 1, 2, 4, 7, 9, 10, 16, 18, 20, 25, 27, 28, 33, 35, 39, 50, 54, 57]), (73, 24, 59, [0, 1, 2, 4, 6, 9, 10, 13, 15, 26, 30, 32, 34, 42, 44, 46, 47, 48, 50, 51, 52, 54, 56, 63, 70])]) = true := by decide

private def bad3_c2 : List ℕ := [57, 62, 69, 70, 75, 78, 86, 87, 88]
private theorem check_cover_3_c2 :
    bad3_c2.all (fun b =>
      let u := ((b + 229 - 0 % 229) * 1) % 229
      checkCoverAux 10001 1000000 extra_3 (1 * 229) (0 + 1 * u) [(61, 20, 4, [0, 1, 2, 4, 7, 9, 10, 16, 18, 20, 25, 27, 28, 33, 35, 39, 50, 54, 57]), (73, 24, 59, [0, 1, 2, 4, 6, 9, 10, 13, 15, 26, 30, 32, 34, 42, 44, 46, 47, 48, 50, 51, 52, 54, 56, 63, 70])]) = true := by decide

private def bad3_c3 : List ℕ := [103, 105, 106, 108, 116, 117, 119, 121, 126]
private theorem check_cover_3_c3 :
    bad3_c3.all (fun b =>
      let u := ((b + 229 - 0 % 229) * 1) % 229
      checkCoverAux 10001 1000000 extra_3 (1 * 229) (0 + 1 * u) [(61, 20, 4, [0, 1, 2, 4, 7, 9, 10, 16, 18, 20, 25, 27, 28, 33, 35, 39, 50, 54, 57]), (73, 24, 59, [0, 1, 2, 4, 6, 9, 10, 13, 15, 26, 30, 32, 34, 42, 44, 46, 47, 48, 50, 51, 52, 54, 56, 63, 70])]) = true := by decide

private def bad3_c4 : List ℕ := [127, 128, 129, 130, 131, 134, 135, 136, 140]
private theorem check_cover_3_c4 :
    bad3_c4.all (fun b =>
      let u := ((b + 229 - 0 % 229) * 1) % 229
      checkCoverAux 10001 1000000 extra_3 (1 * 229) (0 + 1 * u) [(61, 20, 4, [0, 1, 2, 4, 7, 9, 10, 16, 18, 20, 25, 27, 28, 33, 35, 39, 50, 54, 57]), (73, 24, 59, [0, 1, 2, 4, 6, 9, 10, 13, 15, 26, 30, 32, 34, 42, 44, 46, 47, 48, 50, 51, 52, 54, 56, 63, 70])]) = true := by decide

private def bad3_c5 : List ℕ := [145, 148, 149, 150, 154, 155, 162, 166, 169]
private theorem check_cover_3_c5 :
    bad3_c5.all (fun b =>
      let u := ((b + 229 - 0 % 229) * 1) % 229
      checkCoverAux 10001 1000000 extra_3 (1 * 229) (0 + 1 * u) [(61, 20, 4, [0, 1, 2, 4, 7, 9, 10, 16, 18, 20, 25, 27, 28, 33, 35, 39, 50, 54, 57]), (73, 24, 59, [0, 1, 2, 4, 6, 9, 10, 13, 15, 26, 30, 32, 34, 42, 44, 46, 47, 48, 50, 51, 52, 54, 56, 63, 70])]) = true := by decide

private def bad3_c6 : List ℕ := [170, 174, 183, 184, 192, 194, 198, 204, 205]
private theorem check_cover_3_c6 :
    bad3_c6.all (fun b =>
      let u := ((b + 229 - 0 % 229) * 1) % 229
      checkCoverAux 10001 1000000 extra_3 (1 * 229) (0 + 1 * u) [(61, 20, 4, [0, 1, 2, 4, 7, 9, 10, 16, 18, 20, 25, 27, 28, 33, 35, 39, 50, 54, 57]), (73, 24, 59, [0, 1, 2, 4, 6, 9, 10, 13, 15, 26, 30, 32, 34, 42, 44, 46, 47, 48, 50, 51, 52, 54, 56, 63, 70])]) = true := by decide

private def bad3_c7 : List ℕ := [206, 207, 213, 218, 223, 225]
private theorem check_cover_3_c7 :
    bad3_c7.all (fun b =>
      let u := ((b + 229 - 0 % 229) * 1) % 229
      checkCoverAux 10001 1000000 extra_3 (1 * 229) (0 + 1 * u) [(61, 20, 4, [0, 1, 2, 4, 7, 9, 10, 16, 18, 20, 25, 27, 28, 33, 35, 39, 50, 54, 57]), (73, 24, 59, [0, 1, 2, 4, 6, 9, 10, 13, 15, 26, 30, 32, 34, 42, 44, 46, 47, 48, 50, 51, 52, 54, 56, 63, 70])]) = true := by decide

private theorem check_cover_3 : checkCover 10001 1000000 base_3 extra_3 = true := by
  rw [checkCover, base_3, checkCoverAux, Bool.and_eq_true]
  refine ⟨by decide, ?_⟩
  have hsplit : [0, 1, 2, 3, 5, 7, 8, 9, 10, 15, 16, 21, 25, 27, 37, 41, 49, 54, 57, 62, 69, 70, 75, 78, 86, 87, 88, 103, 105, 106, 108, 116, 117, 119, 121, 126, 127, 128, 129, 130, 131, 134, 135, 136, 140, 145, 148, 149, 150, 154, 155, 162, 166, 169, 170, 174, 183, 184, 192, 194, 198, 204, 205, 206, 207, 213, 218, 223, 225] = bad3_c0 ++ bad3_c1 ++ bad3_c2 ++ bad3_c3 ++ bad3_c4 ++ bad3_c5 ++ bad3_c6 ++ bad3_c7 := rfl
  rw [hsplit]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨check_cover_3_c0, check_cover_3_c1⟩, check_cover_3_c2⟩, check_cover_3_c3⟩, check_cover_3_c4⟩, check_cover_3_c5⟩, check_cover_3_c6⟩, check_cover_3_c7⟩

private theorem primes_base_3 : ∀ x ∈ base_3, x.1.Prime ∧ x.1 < 5000 := by
  intro x hx
  simp only [base_3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

private theorem primes_extra_3 : ∀ x ∈ extra_3, x.1.Prime ∧ x.1 < 5000 := by
  intro x hx
  simp only [extra_3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem solve_3 (n : ℕ) (hlo : 10001 ≤ n) (hhi : n ≤ 1000000) :
    ∃ q t : ℕ, q.Prime ∧ q < 5000 ∧ 3 * t = q - 1 ∧
      ¬ q ∣ numDerangements (n % q) ∧ (numDerangements (n % q) : ZMod q) ^ t ≠ 1 :=
  solve_of_cert 3 10001 1000000 (by omega) base_3 extra_3
    primes_base_3 primes_extra_3 check_base_3 check_extra_3 check_cover_3 n hlo hhi

private def base_5 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (251, 50, 1, [0, 1, 2, 3, 12, 17, 27, 35, 42, 47, 48, 51, 54, 57, 68, 69, 81, 82, 84, 86, 89, 91, 96, 107, 111, 124, 130, 141, 150, 153, 170, 171, 173, 181, 185, 188, 204, 215, 217, 222, 230]),
  (61, 12, 35, [0, 1, 2, 6, 11, 26, 32, 44, 46, 54, 59]),
  (71, 14, 17, [0, 1, 2, 14, 17, 23, 32, 33, 38, 40, 48, 51, 56, 60, 64, 66])
]

private def extra_5 : List (ℕ × ℕ × BTree) := [
  (541, 108, (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n .t (.n .t .f)) (.n .t (.n .t .f)))) (.n (.n (.n (.n (.n .t .f) .t) .t) (.n .t (.n .t .f))) (.n .t (.n (.n .f .t) .t)))) (.n (.n (.n (.n .t .f) (.n (.n .f .t) .t)) (.n (.n .f (.n .f .t)) (.n .t (.n .f .t)))) .t)) (.n (.n (.n .t (.n .t (.n .t (.n .f .t)))) (.n .t (.n (.n (.n .t .f) .t) (.n .t (.n .t .f))))) (.n (.n (.n .t (.n (.n .f .t) (.n .t .f))) (.n (.n (.n .t .f) .t) .t)) (.n (.n .t (.n (.n .f .t) (.n .f .t))) (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t)))))) (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n .f .t))) (.n .t (.n (.n .t .f) .t))) (.n (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t)) (.n (.n (.n .t .f) (.n .f .t)) (.n .t (.n .f .t))))) (.n (.n (.n (.n (.n (.n .t .f) .t) .t) .t) (.n .t (.n .t .f))) (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n .t (.n .t .f)) (.n (.n .f .t) (.n .t .f)))))) (.n (.n (.n (.n .t (.n (.n .t .f) (.n .f .t))) (.n (.n .t (.n .t .f)) (.n .t (.n .f .t)))) (.n (.n (.n (.n (.n .t .f) .f) .t) .t) (.n (.n .f .t) .t))) (.n (.n (.n (.n .t (.n .t .f)) .t) (.n (.n (.n .t .f) (.n .t .f)) (.n .t .f))) (.n (.n (.n (.n .f .t) (.n .f .t)) (.n (.n .t .f) (.n .t .f))) .t))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .f) .t) .t) .t) (.n (.n (.n (.n .t .f) (.n .t .f)) .t) .t)) (.n (.n .t (.n (.n .t .f) .t)) (.n (.n .t (.n (.n .t .f) .t)) (.n .t (.n (.n .t .f) .t))))) (.n (.n .t (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n .t (.n (.n .t .f) (.n .t .f))))) (.n (.n (.n (.n .t (.n .f .t)) .t) (.n .t (.n .t (.n .t .f)))) (.n (.n (.n .t (.n .f .t)) .t) .t)))) (.n (.n (.n (.n .t (.n (.n .t (.n .f .t)) .t)) (.n (.n (.n .t (.n .t .f)) (.n .t (.n .t .f))) (.n .t (.n (.n .f .t) (.n .t .f))))) (.n (.n (.n (.n .t (.n .t .f)) (.n (.n .f .t) .t)) (.n (.n (.n .f .t) (.n .t .f)) .t)) .t)) (.n (.n (.n (.n (.n (.n .t .f) (.n .t .f)) .t) (.n (.n (.n .f .t) .t) .t)) (.n (.n .t (.n .t .f)) (.n (.n (.n .f .t) (.n .t .f)) (.n (.n .t .f) (.n .f .t))))) (.n (.n (.n (.n (.n (.n .t .f) .f) .t) .t) .t) (.n (.n (.n (.n .t .f) (.n .f .t)) (.n (.n .t .f) .t)) (.n (.n (.n .f .t) (.n .f .t)) .t)))))))),
  (331, 66, (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n (.n (.n .t .f) .t) .t) (.n (.n .t .f) .f))) (.n .t (.n (.n (.n (.n .t .f) .t) .t) (.n .t (.n .t .f))))) (.n (.n (.n (.n .t (.n (.n .f .t) .t)) (.n .t (.n .f .t))) (.n (.n (.n .t .f) .t) (.n (.n (.n .t .f) .t) .t))) (.n (.n (.n (.n (.n .t .f) .t) .t) (.n (.n (.n .t .f) .t) .t)) (.n (.n .t (.n .f .t)) (.n (.n (.n .f .t) .t) (.n .t .f)))))) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n .t .f)) (.n (.n (.n .t .f) .f) .t)) (.n .t (.n (.n .t .f) .t))) (.n (.n (.n (.n (.n .f .t) .f) (.n .f .t)) .t) (.n .t (.n (.n (.n .f .t) .t) .t)))) (.n (.n (.n (.n .t (.n (.n .t .f) .t)) .t) (.n (.n (.n .t .f) (.n .f .t)) (.n (.n (.n .f .t) .t) (.n .t .f)))) (.n (.n (.n .t (.n .t .f)) (.n (.n .t .f) .t)) (.n (.n .t .f) .t))))) (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n .f .t))) (.n (.n (.n .t .f) (.n .f .t)) (.n .t (.n .f .t)))) (.n (.n .t (.n (.n .f .t) .t)) (.n (.n .t (.n .t .f)) .t))) (.n (.n (.n (.n .t (.n .t .f)) (.n .t .f)) (.n .t (.n .t (.n .t .f)))) (.n (.n .t (.n .t (.n .t .f))) (.n .t (.n (.n (.n .f .t) .t) .t))))) (.n (.n (.n (.n .t (.n (.n .t .f) (.n .t .f))) (.n (.n (.n .t .f) .t) .t)) (.n (.n .t (.n (.n .t .f) .t)) (.n (.n .t (.n .f .t)) .t))) (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .f .t) .t) .t)) (.n (.n .t (.n .f .t)) .t)) (.n (.n (.n (.n .t .f) .t) (.n .t .f)) (.n (.n (.n (.n .t .f) .t) .t) (.n .t .f)))))))),
  (601, 120, (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .f .t) .t) .t)) .t) (.n (.n (.n (.n .f .t) (.n .t .f)) (.n (.n (.n .f .t) .f) .t)) (.n (.n .t (.n .t .f)) (.n (.n .f .t) (.n .t .f))))) (.n (.n (.n (.n .t .f) (.n (.n (.n .f .t) .t) .t)) (.n (.n (.n (.n .t .f) .t) .f) (.n (.n .t .f) (.n .f .t)))) (.n (.n (.n .t (.n .t .f)) (.n (.n (.n .t .f) .t) (.n .t .f))) (.n (.n (.n (.n .t .f) .t) .t) .t)))) (.n (.n (.n (.n (.n (.n (.n .t .f) .t) (.n .f .t)) .t) (.n (.n (.n (.n .f .t) .f) .t) (.n (.n .f .t) .t))) (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n .t (.n .t (.n .f .t))))) (.n (.n (.n (.n (.n .t .f) (.n .t .f)) (.n (.n .t .f) .t)) (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n .t .f)))) (.n (.n (.n .t (.n .f .t)) (.n (.n .t .f) .t)) (.n (.n (.n .f .t) .t) (.n .f .t)))))) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n (.n (.n .f .t) .t) .f)) (.n (.n .t (.n .f .t)) (.n (.n .f .t) (.n .f .t)))) (.n .t (.n (.n (.n .t .f) .t) .t))) (.n (.n (.n (.n (.n .f .t) .t) (.n (.n (.n .f .t) .t) .t)) (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n (.n (.n (.n (.n .t .f) .f) (.n .t .f)) .t) (.n (.n .t (.n .f .t)) (.n .t (.n .t .f)))))) (.n (.n (.n (.n (.n (.n (.n .t .f) .t) .t) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n (.n .t .f) .t) (.n .f .t)) (.n .t (.n .t .f)))) (.n .t (.n (.n (.n .t .f) (.n .f .t)) .t))) (.n (.n (.n (.n .t (.n .t .f)) (.n (.n .f .t) .t)) (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n .t (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t))))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .f) .t) (.n .t (.n .f .t))) (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t))) (.n (.n (.n (.n .t .f) .t) (.n (.n (.n .f .t) .t) .t)) .t)) (.n (.n (.n .t (.n (.n (.n .f .t) .t) .t)) (.n (.n (.n .f .t) .t) .t)) (.n (.n (.n (.n .t .f) .t) .t) (.n (.n (.n (.n .f .t) .t) (.n .t .f)) .t)))) (.n (.n (.n (.n (.n .t (.n .t .f)) (.n .t (.n .f .t))) (.n .t (.n .t (.n .t .f)))) (.n (.n (.n (.n (.n .t .f) .t) .t) .t) (.n .t (.n (.n .f .t) (.n .t .f))))) (.n (.n .t (.n (.n (.n (.n .f .t) .t) (.n .t .f)) (.n .t .f))) (.n (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n .t .f))) (.n (.n (.n .f .t) .t) .t))))) (.n (.n (.n (.n (.n .t (.n (.n (.n .t .f) .t) (.n .t .f))) .t) (.n (.n (.n (.n .t .f) (.n .f .t)) (.n .t (.n .f .t))) (.n (.n (.n (.n .t .f) .f) .t) (.n (.n .t .f) (.n .t .f))))) (.n (.n (.n (.n .t (.n .f .t)) .t) (.n .t (.n .t (.n .f .t)))) (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n (.n (.n .t .f) .t) .t) (.n .t .f))))) (.n (.n (.n (.n (.n (.n .t .f) .t) (.n (.n (.n .f .t) .t) (.n .f .t))) (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n (.n (.n .t (.n .f .t)) (.n (.n .t .f) .t)) .t)) (.n (.n (.n (.n (.n .f .t) (.n .t .f)) (.n (.n .t .f) .t)) (.n (.n (.n (.n .f .t) .t) .t) .t)) (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .t .f) .t)) (.n (.n (.n .t .f) (.n .t .f)) .t)))))))),
  (431, 86, (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t)) .t) (.n (.n (.n (.n .f .t) (.n .t .f)) (.n (.n .f .t) .t)) (.n (.n (.n .t .f) .t) .t))) (.n (.n (.n .t (.n (.n .t .f) .f)) (.n .t (.n (.n .f .t) .t))) (.n (.n (.n .t (.n .t .f)) (.n .t .f)) (.n (.n (.n .f .t) .t) .t)))) (.n (.n (.n (.n (.n (.n .f .t) (.n .t .f)) (.n (.n .t .f) .t)) (.n .t (.n (.n .t .f) .t))) (.n (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t)) .t)) (.n (.n .t (.n (.n .t (.n .f .t)) .t)) (.n (.n (.n (.n .f .t) .f) (.n (.n .t .f) .t)) (.n (.n .t .f) .t))))) (.n (.n (.n (.n (.n (.n (.n .f .t) (.n .t .f)) (.n (.n .f .t) .t)) (.n .t (.n (.n .t .f) .f))) (.n (.n (.n (.n .f .t) (.n .f .t)) (.n (.n .f .t) .f)) (.n (.n (.n .t .f) .t) (.n (.n .t .f) .t)))) (.n (.n (.n (.n .t (.n .t .f)) (.n .t .f)) .t) (.n (.n (.n (.n .f .t) .f) (.n (.n .t .f) .t)) (.n (.n (.n .t .f) .t) (.n .f .t))))) (.n (.n (.n (.n .t (.n (.n .f .t) .f)) (.n .t (.n (.n .f .t) .t))) (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .t .f) .t) (.n (.n .t .f) .t)))) (.n (.n (.n (.n .t (.n .f .t)) .t) (.n (.n .t (.n .t .f)) (.n (.n .t .f) .t))) (.n (.n (.n (.n .t .f) .t) .t) (.n .t (.n (.n .f .t) .t))))))) (.n (.n (.n (.n (.n (.n (.n (.n .f .t) (.n .t .f)) .t) (.n (.n .t (.n .t .f)) .t)) (.n .t (.n .t (.n .f .t)))) (.n (.n (.n .t (.n .t .f)) .t) (.n (.n (.n .f .t) .t) .t))) (.n (.n (.n (.n (.n .t (.n .f .t)) .t) (.n (.n .t (.n .f .t)) .t)) .t) (.n (.n .t (.n (.n (.n .f .t) (.n .f .t)) .t)) (.n (.n .t (.n (.n .t .f) .f)) (.n .t (.n .f .t)))))) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t)) (.n (.n (.n .t .f) (.n .f .t)) (.n .t .f))) (.n (.n .t (.n .f .t)) (.n (.n .f .t) (.n (.n .f .t) .t)))) (.n (.n (.n (.n .t (.n .t .f)) .t) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n .t (.n .t .f)) .t) (.n (.n (.n .t .f) .f) .t)))) (.n (.n (.n (.n (.n (.n .t .f) .t) (.n (.n .t .f) .f)) (.n .t (.n (.n .t .f) .t))) (.n (.n (.n .t (.n .t .f)) (.n (.n .t .f) .t)) .t)) (.n (.n (.n (.n .t (.n .f .t)) (.n .f .t)) (.n (.n (.n .f .t) .t) (.n (.n .f .t) .f))) (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .t .f) .t) .t)))))))),
  (11, 2, (.n (.n (.n (.n .f .t) .t) .f) (.n .f .t)))
]

set_option maxRecDepth 20000 in
private theorem check_base_5 : checkAllBase 5 base_5 = true := by decide

set_option maxRecDepth 20000 in
private theorem check_extra_5 : checkAllExtra 5 extra_5 = true := by decide

private theorem check_cover_5 : checkCover 10001 1000000 base_5 extra_5 = true := by decide

private theorem primes_base_5 : ∀ x ∈ base_5, x.1.Prime ∧ x.1 < 5000 := by
  intro x hx
  simp only [base_5, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

private theorem primes_extra_5 : ∀ x ∈ extra_5, x.1.Prime ∧ x.1 < 5000 := by
  intro x hx
  simp only [extra_5, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem solve_5 (n : ℕ) (hlo : 10001 ≤ n) (hhi : n ≤ 1000000) :
    ∃ q t : ℕ, q.Prime ∧ q < 5000 ∧ 5 * t = q - 1 ∧
      ¬ q ∣ numDerangements (n % q) ∧ (numDerangements (n % q) : ZMod q) ^ t ≠ 1 :=
  solve_of_cert 5 10001 1000000 (by omega) base_5 extra_5
    primes_base_5 primes_extra_5 check_base_5 check_extra_5 check_cover_5 n hlo hhi

private def base_7 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (197, 28, 1, [0, 1, 2, 6, 12, 33, 37, 52, 56, 58, 61, 76, 81, 90, 107, 116, 123, 140, 143, 151, 156, 165, 166, 174, 179, 186]),
  (113, 16, 74, [0, 1, 2, 5, 12, 26, 30, 36, 51, 58, 68, 72, 78, 79, 97, 100]),
  (29, 4, 21, [0, 1, 2, 20, 28])
]

private def extra_7 : List (ℕ × ℕ × BTree) := [
  (1009, 144, (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t)) (.n .t (.n .t (.n .f .t)))) (.n .t (.n (.n .t (.n .f .t)) .t))) (.n (.n .t (.n .t (.n .t (.n .f .t)))) (.n (.n .t (.n .t (.n .f .t))) (.n .t (.n .t (.n .f .t)))))) (.n (.n (.n .t (.n .t (.n .t (.n .t .f)))) (.n (.n (.n .f .t) (.n (.n .f .t) .t)) (.n .t (.n .t (.n .f .t))))) (.n (.n (.n .t (.n (.n .f .t) .t)) (.n (.n .t (.n .f .t)) .t)) (.n .t (.n (.n .t (.n .t .f)) .t))))) (.n (.n (.n (.n (.n .t (.n (.n .f .t) .t)) (.n (.n (.n .f .t) .t) .t)) (.n (.n (.n (.n .f .t) (.n .t .f)) .t) .t)) (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n .t (.n .t .f))))) (.n (.n (.n (.n (.n .t (.n .f .t)) .t) .t) (.n (.n (.n (.n .f .t) (.n .t .f)) (.n .t (.n .t .f))) .t)) (.n .t (.n (.n (.n .t (.n .t .f)) .t) (.n (.n (.n .t .f) .t) .t)))))) (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n (.n .f .t) .t))) (.n (.n (.n (.n .t .f) .t) .t) (.n (.n .t (.n .f .t)) (.n .t .f)))) (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n .t (.n .f .t)) .t) (.n (.n .t (.n .f .t)) .t)))) (.n (.n (.n (.n (.n .t (.n .f .t)) .t) .t) (.n .t (.n (.n (.n .f .t) .t) .t))) (.n .t (.n (.n .t (.n .t (.n .t .f))) (.n (.n (.n .t .f) .t) .t))))) (.n (.n (.n (.n (.n .t (.n (.n .f .t) (.n .t .f))) (.n (.n .t (.n .f .t)) (.n .t (.n .f .t)))) (.n (.n (.n .t .f) (.n (.n .f .t) .t)) .t)) (.n (.n (.n (.n (.n .f .t) (.n .t .f)) (.n (.n .t .f) (.n .f .t))) (.n (.n (.n .t .f) (.n .t .f)) .t)) (.n (.n (.n .t (.n .t .f)) .t) .t))) (.n (.n (.n .t (.n (.n (.n .t .f) (.n .f .t)) .t)) (.n (.n (.n .t .f) .t) .t)) (.n (.n .t (.n .t (.n (.n .t .f) .t))) (.n (.n (.n .t (.n .f .t)) .t) .t)))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n .t (.n .f .t))) .t) (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n (.n .t .f) .t)))) (.n (.n (.n (.n .t (.n .t .f)) (.n (.n .t .f) .t)) (.n (.n .t (.n .f .t)) (.n (.n .t .f) .t))) (.n (.n (.n (.n .t .f) .t) .t) (.n .t (.n (.n .f .t) .t))))) (.n (.n (.n (.n .t (.n (.n .t .f) .t)) (.n (.n (.n .t .f) .t) .t)) (.n (.n .t (.n .t (.n .f .t))) (.n (.n (.n .f .t) .t) .t))) (.n (.n (.n (.n (.n .f .t) .t) (.n (.n .t .f) (.n .t .f))) (.n (.n .t (.n .f .t)) (.n (.n .t .f) .t))) (.n (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t)) (.n (.n (.n .f .t) .t) .t))))) (.n (.n (.n (.n (.n (.n .t (.n .f .t)) .t) .t) (.n (.n (.n .t (.n .f .t)) (.n (.n .t .f) .t)) (.n .t (.n (.n .t .f) (.n .t .f))))) (.n (.n (.n (.n .t (.n .t .f)) .t) (.n (.n (.n .t .f) .t) .t)) .t)) (.n (.n (.n (.n (.n (.n .t .f) .t) .t) .t) (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n .t .f)))) (.n (.n (.n .t (.n (.n .f .t) .t)) (.n (.n (.n .t .f) .t) (.n .f .t))) (.n (.n (.n .t .f) .t) .t))))) (.n (.n (.n (.n .t (.n (.n (.n .t (.n .f .t)) .t) (.n .t (.n .t (.n .t .f))))) (.n (.n .t (.n (.n .t (.n .f .t)) .t)) (.n (.n (.n .t .f) (.n .t (.n .f .t))) .t))) (.n (.n (.n (.n .t (.n (.n .t .f) .t)) (.n (.n (.n .f .t) .t) (.n .t (.n .t .f)))) (.n (.n .t (.n .t (.n .f .t))) .t)) (.n (.n (.n .t (.n .t (.n .t .f))) .t) .t))) (.n (.n (.n (.n (.n (.n (.n .t .f) .t) .t) (.n (.n (.n .f .t) .t) .t)) .t) (.n (.n (.n (.n (.n .t .f) .t) .t) (.n (.n (.n .t .f) .t) (.n .t (.n .f .t)))) (.n (.n .t (.n .t (.n .f .t))) (.n .t (.n (.n .f .t) .t))))) (.n (.n (.n (.n (.n .t .f) .t) .t) (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .t (.n .f .t)) (.n (.n .t .f) .t)))) (.n (.n (.n .t (.n (.n .f .t) .t)) (.n (.n (.n .f .t) .t) (.n (.n .t .f) .t))) (.n .t (.n (.n (.n .t .f) .t) .t))))))))),
  (1163, 166, (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .t .f) .t))) (.n (.n (.n (.n .t .f) (.n .f .t)) (.n (.n .t .f) .t)) (.n (.n .t (.n .t .f)) .t))) (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t) (.n (.n (.n (.n (.n .t .f) .t) .t) .t) (.n (.n .t (.n .t .f)) .t)))) (.n (.n (.n .t (.n (.n (.n .t .f) .t) .t)) (.n .t (.n (.n (.n (.n .f .t) .t) .t) .t))) (.n (.n (.n (.n (.n .t .f) (.n .t .f)) (.n (.n .f .t) (.n .t .f))) .t) (.n (.n (.n (.n (.n .t .f) .t) (.n .f .t)) .t) (.n (.n (.n (.n .f .t) .t) (.n .f .t)) .t))))) (.n (.n (.n (.n (.n .t (.n .t (.n .f .t))) (.n .t (.n .t (.n .f .t)))) (.n (.n .t (.n .t (.n .f .t))) (.n (.n (.n (.n .f .t) .f) (.n .t .f)) (.n .t .f)))) (.n (.n .t (.n .t (.n .t (.n .f .t)))) (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n (.n .f .t) (.n .t .f)) .t)))) (.n (.n (.n .t (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n (.n (.n (.n (.n (.n .t .f) .t) .t) .t) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n (.n .f .t) .t) (.n (.n .t .f) .t)) (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n .t .f)))))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t) (.n (.n .t (.n (.n .f .t) .t)) (.n .t (.n (.n .f .t) (.n .f .t))))) (.n (.n .t (.n (.n (.n .t .f) .t) .t)) (.n (.n .t (.n (.n .f .t) (.n .f .t))) .t))) (.n (.n (.n (.n .t (.n .t (.n .f .t))) (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n (.n .t (.n (.n .t .f) .t)) (.n (.n (.n .t .f) (.n .f .t)) (.n .t (.n .t .f))))) (.n (.n (.n .t (.n (.n .f .t) .t)) (.n (.n (.n (.n .f .t) .f) (.n .f .t)) .t)) (.n .t (.n (.n .t (.n .f .t)) .t))))) (.n (.n (.n (.n (.n (.n (.n .t .f) .t) (.n (.n (.n .f .t) .f) .t)) (.n .t (.n (.n .t .f) .t))) (.n .t (.n (.n (.n (.n .f .t) .f) .t) .t))) (.n (.n (.n (.n (.n (.n .f .t) .t) (.n .t .f)) (.n (.n .f .t) (.n .f .t))) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t)) .t))) (.n (.n (.n .t (.n (.n .t (.n .t .f)) (.n .t (.n .f .t)))) (.n (.n (.n (.n (.n .t .f) .f) .t) (.n .t (.n .t .f))) (.n (.n (.n (.n .t .f) .f) .t) (.n .t .f)))) (.n (.n (.n .t (.n .t (.n .t .f))) .t) (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n (.n (.n .f .t) .f) .t) (.n (.n .t .f) .t)))))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n (.n (.n .t .f) .t) (.n .t .f)) .t)) (.n (.n (.n (.n (.n .t .f) .t) .t) (.n .f .t)) (.n (.n (.n .t .f) .t) .t))) (.n (.n (.n (.n (.n (.n .t .f) .t) .t) (.n .f (.n .f .t))) (.n (.n (.n (.n .t .f) .t) (.n .f .t)) .t)) (.n (.n .t (.n (.n .f .t) .t)) (.n (.n (.n (.n .f .t) .t) (.n .t .f)) (.n (.n .t .f) (.n .t .f)))))) (.n (.n (.n (.n (.n (.n (.n .t .f) .t) .t) (.n .t (.n .t .f))) .t) (.n (.n .t (.n (.n .t .f) .t)) (.n (.n .t (.n .t .f)) (.n .t (.n .t .f))))) (.n (.n (.n (.n (.n (.n .f .t) .t) (.n .t .f)) .f) .t) (.n .t (.n (.n (.n .t .f) (.n .t .f)) .t))))) (.n (.n (.n (.n (.n (.n (.n .t .f) (.n .t .f)) .t) (.n .t (.n .t (.n .t .f)))) (.n (.n (.n .t (.n .f .t)) (.n (.n .f .t) .t)) (.n .t (.n (.n .t .f) (.n .t .f))))) (.n (.n (.n .t (.n .t (.n .f .t))) .t) (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n (.n (.n .t .f) .t) .t) .t)))) (.n (.n (.n (.n .t (.n .t (.n .t .f))) .t) .t) (.n (.n (.n (.n .t (.n .t .f)) (.n .t (.n .t .f))) .t) (.n (.n (.n (.n .t .f) .t) (.n .t (.n .f .t))) .t))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .t .f) .t)) (.n (.n (.n (.n .t .f) .f) (.n .f .t)) .t)) (.n .t (.n .t (.n (.n .f .t) (.n .t .f))))) (.n (.n (.n (.n .t (.n .f .t)) (.n (.n .f .t) (.n .t .f))) (.n .t (.n (.n .t .f) .t))) (.n .t (.n .t (.n .t (.n .t .f)))))) (.n (.n (.n .t (.n (.n (.n .t .f) .t) .t)) (.n .t (.n (.n .t .f) .t))) (.n (.n .t (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n (.n .t .f) .t) .t) (.n .t (.n (.n .f .t) .t)))))) (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n .t (.n .f .t)) .t)) .t) (.n (.n (.n .t (.n (.n .t .f) .t)) .t) (.n (.n (.n (.n (.n .f .t) .t) (.n .t .f)) .t) (.n (.n (.n .t .f) (.n .f .t)) .t)))) (.n (.n (.n (.n (.n .t (.n .t .f)) .t) (.n .t (.n .t (.n .t .f)))) (.n (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t)) (.n (.n (.n (.n .t .f) .f) .t) .t))) (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n .t (.n .t (.n .t .f)))) (.n (.n .t (.n (.n .f .t) .t)) (.n (.n (.n (.n .t .f) .t) .t) (.n .t (.n .t .f))))))))))),
  (827, 118, (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) (.n .f .t)) (.n .t .f)) (.n (.n (.n .f .t) .t) (.n .t .f))) (.n (.n (.n (.n .t .f) .t) .t) (.n .t (.n (.n .f .t) .t)))) (.n (.n (.n .t (.n .t .f)) (.n .t (.n (.n .t .f) .t))) (.n .t (.n .t (.n (.n .t .f) .t))))) (.n (.n (.n .t (.n (.n (.n .f .t) .t) .t)) (.n (.n .t (.n (.n .t .f) .t)) (.n (.n (.n .f .t) .t) .t))) (.n (.n (.n (.n (.n .t .f) (.n .t .f)) .t) (.n (.n (.n .f .t) .t) .t)) (.n (.n .t (.n (.n .f .t) .t)) .t)))) (.n (.n (.n (.n (.n (.n .t (.n .t .f)) (.n .t .f)) (.n .t (.n (.n .f .t) .t))) (.n .t (.n (.n (.n .t .f) .t) .t))) (.n (.n (.n (.n (.n .t .f) .t) .t) .t) (.n (.n .t (.n .t .f)) .t))) (.n (.n (.n (.n (.n .t (.n .t .f)) .t) .t) (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n (.n (.n (.n (.n .t .f) (.n .f .t)) .t) (.n .t (.n (.n .f .t) .t))) (.n (.n .t (.n (.n .t .f) .t)) .t))))) (.n (.n (.n (.n (.n (.n (.n (.n .f .t) (.n .t .f)) (.n (.n .f .t) .t)) (.n .t (.n (.n .f .t) .t))) (.n (.n .t (.n .t .f)) (.n (.n (.n .t .f) .t) .t))) (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .f .t) .t) (.n .t .f))) (.n (.n (.n .f .t) .t) (.n .t (.n (.n .f .t) .f))))) (.n (.n (.n (.n (.n (.n .f .t) (.n .t .f)) .t) (.n (.n (.n .f .t) .t) .t)) (.n (.n .t (.n (.n .t .f) .t)) (.n (.n (.n .f .t) .t) .t))) (.n (.n .t (.n .t (.n .t .f))) (.n (.n (.n .t (.n .f .t)) (.n .f .t)) .t)))) (.n (.n (.n .t (.n .t (.n (.n (.n .f .t) .t) .t))) (.n (.n (.n (.n (.n .f .t) (.n .t .f)) (.n (.n .f .t) .t)) .t) (.n (.n (.n .t (.n .f .t)) .t) (.n (.n (.n .t .f) .t) .t)))) (.n (.n (.n (.n (.n (.n .f .t) (.n .f .t)) .t) (.n (.n .f .t) .t)) (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .t .f) .t))) (.n (.n (.n (.n (.n .t .f) (.n .t .f)) .t) .t) (.n .t (.n (.n (.n .f .t) .t) (.n .t .f)))))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n (.n (.n (.n (.n .f .t) (.n .t .f)) .t) .t) .t)) (.n (.n (.n .t (.n (.n .t .f) (.n .t .f))) (.n (.n (.n .t (.n .f .t)) .t) .t)) (.n (.n (.n (.n (.n .f .t) (.n .f .t)) .t) .t) (.n (.n (.n .t (.n .f .t)) (.n (.n .t .f) .t)) (.n .t (.n (.n .f .t) .f)))))) (.n (.n (.n .t (.n .t (.n (.n (.n .f .t) .t) (.n (.n .t .f) .t)))) (.n (.n (.n .t (.n (.n .t .f) .f)) .t) (.n (.n (.n .t (.n .t .f)) .t) (.n .t (.n (.n .t .f) .f))))) (.n .t (.n (.n (.n .t (.n .t .f)) (.n (.n (.n .t .f) .f) .t)) (.n .t (.n (.n .t .f) (.n (.n .f .t) .t))))))) (.n (.n (.n (.n .t (.n (.n .t (.n (.n .t .f) .t)) (.n (.n (.n .f .t) .f) .t))) (.n .t (.n (.n (.n (.n .t .f) .t) (.n .t .f)) (.n (.n (.n .t .f) .t) (.n (.n .t .f) .t))))) (.n (.n (.n (.n .t (.n (.n .t .f) .t)) (.n (.n (.n .f .t) .t) .t)) (.n (.n (.n .f (.n .f .t)) .t) (.n (.n (.n .t .f) .t) (.n .t .f)))) (.n .t (.n (.n .t (.n (.n .t .f) .t)) .t)))) (.n (.n (.n .t (.n (.n (.n .t (.n .t .f)) .t) (.n (.n .t .f) (.n (.n .t .f) .t)))) (.n (.n (.n .t (.n (.n .t .f) .t)) (.n .t (.n (.n .f .t) .t))) (.n (.n (.n .t (.n .t .f)) .t) (.n .t (.n .t .f))))) (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t) (.n (.n (.n (.n .t (.n .t .f)) .t) (.n (.n (.n .f .t) .t) (.n .t .f))) (.n (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t)) (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t)))))))))),
  (71, 10, (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n .f .t))) (.n .t (.n (.n .t .f) (.n .f .t)))) (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t)) (.n (.n (.n (.n (.n (.n .f .t) .t) (.n .t .f)) .t) (.n (.n .t (.n .t .f)) .t)) (.n (.n .t (.n (.n .f .t) .t)) (.n .t (.n (.n .f .t) .f))))))
]

set_option maxRecDepth 20000 in
private theorem check_base_7 : checkAllBase 7 base_7 = true := by decide

set_option maxRecDepth 20000 in
private theorem check_extra_7 : checkAllExtra 7 extra_7 = true := by decide

private theorem check_cover_7 : checkCover 10001 1000000 base_7 extra_7 = true := by decide

private theorem primes_base_7 : ∀ x ∈ base_7, x.1.Prime ∧ x.1 < 5000 := by
  intro x hx
  simp only [base_7, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

private theorem primes_extra_7 : ∀ x ∈ extra_7, x.1.Prime ∧ x.1 < 5000 := by
  intro x hx
  simp only [extra_7, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num

private theorem solve_7 (n : ℕ) (hlo : 10001 ≤ n) (hhi : n ≤ 1000000) :
    ∃ q t : ℕ, q.Prime ∧ q < 5000 ∧ 7 * t = q - 1 ∧
      ¬ q ∣ numDerangements (n % q) ∧ (numDerangements (n % q) : ZMod q) ^ t ≠ 1 :=
  solve_of_cert 7 10001 1000000 (by omega) base_7 extra_7
    primes_base_7 primes_extra_7 check_base_7 check_extra_7 check_cover_7 n hlo hhi

private def base_11 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (199, 18, 1, [0, 1, 2, 8, 28, 58, 68, 69, 110, 115, 122, 136, 151, 179]),
  (67, 6, 33, [0, 1, 2, 14, 41, 42, 47, 48, 63]),
  (89, 8, 68, [0, 1, 2, 14, 16, 26, 27, 41, 59, 80, 85, 86])
]

private def extra_11 : List (ℕ × ℕ × BTree) := [
  (1277, 116, (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t) (.n (.n .t (.n (.n (.n .f .t) .t) .t)) (.n (.n (.n (.n .f .t) .t) .t) .t))) (.n (.n .t (.n (.n .t (.n .f .t)) .t)) (.n (.n (.n (.n .t .f) .t) (.n .t (.n .t .f))) .t))) (.n (.n (.n .t (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n .t (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .f .t) .t) .t)))) (.n (.n .t (.n .t (.n .t (.n .f .t)))) (.n .t (.n (.n (.n (.n .t .f) .t) .t) .t))))) (.n (.n .t (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .t .f) .t)) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n .t (.n .f .t)) .t) (.n .t (.n (.n .t .f) (.n .f .t)))))) (.n (.n (.n (.n (.n .t (.n .f .t)) (.n (.n (.n .f .t) .t) .t)) .t) (.n .t (.n .t (.n (.n (.n .t .f) .t) .t)))) (.n (.n (.n (.n (.n .t .f) .t) .t) (.n (.n .t (.n .f .t)) (.n (.n (.n .t .f) .t) (.n .t .f)))) (.n .t (.n (.n (.n (.n .f .t) .t) .t) .t)))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .t .f) .t)) (.n (.n (.n .t .f) .t) (.n .t (.n .t .f)))) (.n .t (.n (.n .t (.n .t .f)) .t))) (.n (.n (.n (.n (.n (.n .t .f) .t) .t) (.n (.n (.n .t .f) .t) .t)) (.n .t (.n (.n .t .f) .t))) .t)) (.n (.n (.n (.n (.n (.n .t .f) .t) .t) .t) (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n (.n .t (.n (.n .t (.n .t .f)) (.n .t (.n .t .f)))) (.n (.n .t (.n .t (.n .f .t))) .t)))) (.n (.n (.n (.n (.n .t (.n .t (.n .t .f))) (.n (.n (.n .t .f) .t) .t)) .t) (.n (.n .t (.n .t (.n (.n (.n .t .f) .t) (.n .t .f)))) (.n (.n (.n .t (.n .t .f)) (.n (.n .t .f) (.n .f .t))) .t))) (.n (.n (.n .t (.n .t (.n (.n (.n .f .t) .t) .t))) (.n (.n .t (.n (.n (.n .t .f) .t) .t)) .t)) (.n (.n (.n (.n (.n (.n .t .f) .t) .t) (.n .t (.n .f .t))) (.n (.n .t (.n .f .t)) .t)) (.n .t (.n (.n (.n (.n .t .f) .t) .t) .t))))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n (.n .t .f) .t) (.n (.n (.n .f .t) .t) .t))) (.n (.n .t (.n .t (.n .t .f))) .t)) (.n (.n (.n .t (.n (.n (.n .f .t) .t) (.n .f .t))) (.n (.n .t (.n .t .f)) .t)) (.n (.n .t (.n .t (.n .t .f))) .t))) (.n (.n (.n .t (.n .t (.n (.n (.n .t .f) .t) .t))) (.n (.n .t (.n .t (.n .t .f))) (.n (.n .t (.n .t .f)) .t))) (.n (.n (.n .t (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n .t .f) (.n .t .f)) .t)) .t))) (.n (.n (.n (.n (.n (.n .t (.n .t .f)) .t) (.n (.n (.n .t .f) .t) (.n (.n (.n .t .f) .t) .t))) (.n (.n (.n .t (.n .t .f)) .t) (.n (.n (.n (.n .f .t) .t) .t) .t))) (.n .t (.n (.n .t (.n .t .f)) (.n .t (.n .t (.n .f .t)))))) (.n (.n (.n (.n (.n .t (.n .t .f)) .t) .t) .t) (.n (.n .t (.n (.n (.n (.n .f .t) .t) (.n .f .t)) .t)) (.n (.n (.n .t (.n .t .f)) .t) (.n .t (.n .t (.n .f .t)))))))) (.n (.n (.n (.n (.n .t (.n (.n .t (.n .t .f)) (.n (.n (.n .t .f) .t) .t))) .t) (.n (.n .t (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n .t (.n .t (.n .t (.n .f .t)))))) (.n (.n (.n (.n .t (.n (.n (.n .f .t) .t) .t)) .t) (.n .t (.n (.n (.n (.n .f .t) .f) .t) (.n .t (.n .t .f))))) (.n .t (.n (.n .t (.n .t (.n .f .t))) .t)))) (.n (.n (.n (.n .t (.n .t (.n (.n (.n .f .t) .t) .t))) (.n (.n .t (.n .t .f)) .t)) (.n (.n (.n .t (.n .t (.n .t .f))) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n (.n (.n .f .t) .f) .t) .t)))) (.n (.n (.n (.n (.n (.n (.n .t .f) .t) .t) .t) (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n .t (.n (.n (.n .f .t) .t) .t)))) (.n (.n (.n .t (.n .t .f)) (.n (.n (.n (.n .t .f) .t) .t) (.n (.n .t .f) .t))) (.n .t (.n (.n (.n (.n .f .t) .t) .t) .t))))))))),
  (683, 62, (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n (.n .t .f) .t)) .t) (.n (.n .t (.n (.n .t .f) .t)) .t)) (.n (.n (.n (.n .t .f) .t) (.n .t (.n .f .t))) (.n (.n (.n (.n .t .f) .t) .t) (.n .t (.n .f .t))))) (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n .t (.n (.n .f .t) .t)) (.n (.n (.n .t .f) .t) .t))) (.n .t (.n .t (.n .t (.n .t .f)))))) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .t .f) .t)) .t) (.n .t (.n .t (.n (.n (.n .t .f) .t) .t)))) (.n (.n (.n (.n (.n (.n .t .f) .t) .t) .t) .t) .t))) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n (.n (.n .f .t) .t) .t))) (.n (.n .t (.n .t .f)) (.n (.n (.n (.n .t .f) .t) .t) .t))) (.n (.n (.n (.n .t (.n (.n .f .t) .t)) .t) (.n (.n (.n (.n .f .t) .t) (.n .t .f)) .t)) (.n (.n (.n (.n .t .f) .t) (.n (.n (.n .t .f) .f) .t)) .t))) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n .t (.n (.n .f .t) .f)) (.n .t (.n .t .f)))) (.n .t (.n (.n (.n (.n .t .f) .t) .t) (.n (.n (.n .t .f) .t) .t)))) (.n .t (.n (.n (.n .t (.n (.n .f .t) .t)) (.n (.n .t .f) .t)) .t))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t) (.n (.n (.n .t (.n (.n .t .f) .t)) .t) (.n (.n .t (.n .t .f)) .t))) (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t) (.n (.n (.n .t (.n (.n .t .f) .t)) (.n .t (.n .f .t))) .t))) (.n (.n (.n (.n (.n .t (.n (.n .t .f) .t)) (.n .t (.n .t .f))) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n (.n .t .f) .t) (.n .t (.n .t .f))) (.n .t (.n .t (.n .f .t))))) (.n (.n .t (.n (.n (.n (.n .f .t) .t) .t) .t)) (.n .t (.n .t (.n (.n (.n .f .t) .t) .t)))))) (.n (.n (.n (.n (.n (.n .t (.n (.n .f .t) .t)) .t) .t) (.n (.n .t (.n .t (.n .f .t))) (.n (.n (.n (.n .t .f) .t) .t) (.n .t (.n .t .f))))) (.n (.n .t (.n (.n .t (.n .t .f)) (.n (.n (.n .t .f) .t) .t))) (.n (.n (.n .t (.n (.n .t .f) .t)) .t) .t))) (.n (.n (.n .t (.n (.n (.n .t .f) .t) (.n (.n .t .f) .t))) (.n (.n (.n (.n .t .f) (.n .t .f)) .t) (.n .t (.n (.n (.n .f .t) .t) .t)))) (.n (.n (.n .t (.n (.n (.n .f .t) .t) .t)) (.n .t (.n .t (.n .t .f)))) (.n (.n (.n .t (.n .t .f)) (.n (.n (.n .f .t) .t) .t)) .t))))))),
  (353, 32, (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n .t (.n .t (.n .f .t)))) (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n .t (.n (.n (.n .t .f) .t) (.n .t .f))))) (.n (.n (.n .t (.n .t (.n .t .f))) (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .f .t) .t) (.n .t .f)))) (.n (.n (.n (.n (.n .t .f) .f) (.n (.n .f .t) .t)) .t) (.n .t (.n (.n (.n .f .t) .f) .t))))) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t) (.n (.n (.n .t (.n .t .f)) .t) (.n (.n (.n (.n .t .f) .f) (.n (.n .t .f) .t)) .t))) (.n (.n (.n (.n .t (.n (.n .t .f) .t)) .t) (.n (.n .t (.n (.n .f .t) .t)) .t)) (.n (.n (.n (.n .t .f) .t) (.n (.n .t .f) .t)) .t)))) (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n (.n .t .f) .t) (.n .t (.n .t .f)))) (.n .t (.n (.n .t (.n (.n .f .t) .t)) .t))) (.n (.n .t (.n (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t)) (.n (.n .t .f) .t))) (.n .t (.n (.n (.n .t .f) .t) .t)))) (.n (.n (.n (.n (.n .t (.n .t .f)) .t) (.n (.n (.n .t .f) .t) (.n (.n (.n .f .t) .t) .t))) (.n (.n (.n .t (.n (.n .f .t) .t)) .t) .t)) (.n (.n (.n (.n .t (.n (.n .f .t) .t)) (.n (.n .f .t) .t)) .t) (.n (.n (.n .t (.n .t .f)) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t)) (.n (.n .t .f) .t))))))))
]

set_option maxRecDepth 20000 in
private theorem check_base_11 : checkAllBase 11 base_11 = true := by decide

set_option maxRecDepth 20000 in
private theorem check_extra_11 : checkAllExtra 11 extra_11 = true := by decide

private theorem check_cover_11 : checkCover 10001 1000000 base_11 extra_11 = true := by decide

private theorem primes_base_11 : ∀ x ∈ base_11, x.1.Prime ∧ x.1 < 5000 := by
  intro x hx
  simp only [base_11, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

private theorem primes_extra_11 : ∀ x ∈ extra_11, x.1.Prime ∧ x.1 < 5000 := by
  intro x hx
  simp only [extra_11, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

private theorem solve_11 (n : ℕ) (hlo : 10001 ≤ n) (hhi : n ≤ 1000000) :
    ∃ q t : ℕ, q.Prime ∧ q < 5000 ∧ 11 * t = q - 1 ∧
      ¬ q ∣ numDerangements (n % q) ∧ (numDerangements (n % q) : ZMod q) ^ t ≠ 1 :=
  solve_of_cert 11 10001 1000000 (by omega) base_11 extra_11
    primes_base_11 primes_extra_11 check_base_11 check_extra_11 check_cover_11 n hlo hhi

private def base_13 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (131, 10, 1, [0, 1, 2, 18, 24, 32, 76, 82, 89]),
  (53, 4, 17, [0, 1, 2, 6, 7]),
  (157, 12, 9, [0, 1, 2, 26, 54, 62, 70, 78, 81, 83, 93, 96, 105, 111, 130, 131, 137])
]

private def extra_13 : List (ℕ × ℕ × BTree) := [
  (1483, 114, (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .t .f) .t) .t)) .t) (.n (.n .t (.n (.n (.n .t .f) .t) .t)) .t)) (.n (.n (.n .t (.n .t (.n (.n .t .f) .t))) .t) (.n .t (.n (.n .t (.n .t .f)) .t)))) (.n (.n (.n .t (.n (.n .t (.n (.n .f .t) .t)) .t)) (.n .t (.n (.n .t (.n (.n .t .f) .t)) .t))) (.n (.n .t (.n (.n (.n .t .f) (.n (.n .t .f) .t)) .t)) (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t)))) (.n (.n (.n (.n (.n .t (.n (.n (.n .f .t) .t) .t)) (.n .t (.n (.n (.n .f .t) .t) (.n .t .f)))) .t) (.n (.n .t (.n (.n (.n .t .f) (.n (.n .t .f) .t)) .t)) (.n (.n (.n (.n (.n .f .t) .t) (.n (.n .t .f) .t)) .t) .t))) (.n (.n (.n .t (.n (.n .t (.n (.n .t .f) .t)) .t)) (.n (.n (.n .t (.n .t .f)) (.n .t (.n (.n .t .f) .t))) .t)) (.n (.n (.n (.n (.n (.n .t .f) .t) .t) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n .t .f) .t) (.n .t (.n .f .t)))) .t)))) (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t) .t) (.n (.n (.n .t (.n (.n .t .f) .t)) .t) .t)) (.n (.n (.n (.n .t (.n (.n .f .t) .t)) .t) (.n (.n (.n .t (.n (.n .t .f) .t)) (.n (.n (.n .f .t) .f) (.n (.n .f .t) .t))) (.n (.n (.n (.n .f .t) .t) .t) .t))) (.n (.n .t (.n .t (.n (.n .t .f) .t))) .t))) (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n .t (.n (.n .t .f) .t))) (.n (.n (.n .t (.n .t .f)) (.n (.n (.n .f .t) .t) .t)) .t)) (.n .t (.n .t (.n (.n .t (.n (.n .t .f) .t)) .t)))) (.n (.n (.n (.n .t (.n .t (.n .t .f))) .t) (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n .t (.n (.n .t (.n .t (.n (.n .f .t) .t))) .t)))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n (.n .f .t) .t) .t)) (.n .t (.n .t (.n (.n .t .f) .t)))) (.n .t (.n (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t)) .t))) .t) (.n (.n (.n (.n (.n (.n .t .f) .t) (.n (.n (.n .t .f) .t) .t)) (.n (.n .t (.n (.n .t .f) .t)) .t)) (.n .t (.n (.n (.n .t .f) .t) (.n .t (.n .f .t))))) (.n .t (.n .t (.n (.n .t (.n (.n .t .f) .t)) .t))))) (.n (.n (.n (.n (.n (.n (.n (.n .t .f) .t) .t) .t) (.n .t (.n .t (.n (.n .t .f) .t)))) (.n (.n (.n .t (.n .t .f)) .t) .t)) (.n (.n (.n .t (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n .t .f)))) (.n (.n (.n .t (.n (.n .f .t) .t)) .t) .t))) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t) (.n (.n (.n .t (.n (.n .f .t) .t)) .t) .t)) (.n (.n (.n .t (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t))) (.n .t (.n .t (.n .t .f)))) (.n (.n (.n .t (.n (.n .t .f) .t)) .t) .t))))) (.n (.n (.n (.n (.n (.n (.n .t (.n (.n .f .t) .t)) .t) .t) .t) (.n (.n (.n .t (.n .t (.n (.n .f .t) .t))) .t) (.n (.n (.n (.n .t .f) .t) .t) (.n (.n .t (.n .t .f)) (.n (.n (.n .f .t) .t) .t))))) (.n (.n (.n .t (.n .t (.n (.n (.n .t .f) .t) .t))) (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n (.n (.n .f .t) .t) (.n .t .f)) .t))) (.n (.n .t (.n .t (.n (.n (.n .t .f) .t) .t))) (.n (.n (.n (.n .t .f) .t) (.n .t (.n (.n .f .t) .t))) (.n .t (.n (.n (.n .f .t) .t) (.n .t .f))))))) (.n (.n .t (.n (.n (.n (.n (.n (.n .t .f) .t) (.n .t .f)) .t) (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n .t (.n (.n .t (.n (.n .t .f) .t)) (.n (.n .t .f) (.n .t .f)))))) (.n (.n (.n (.n .t (.n (.n (.n .t .f) .t) .t)) (.n (.n .t (.n (.n .f .t) .t)) .t)) .t) (.n .t (.n (.n .t (.n .t (.n (.n .f .t) .t))) (.n (.n (.n (.n .t .f) .f) .t) .t))))))))),
  (547, 42, (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .t .f) (.n .t .f))) (.n (.n .t (.n .t .f)) .t)) .t) (.n (.n (.n .t (.n (.n .f .t) .t)) (.n .t (.n .t (.n .f .t)))) .t)) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t) (.n (.n (.n .t (.n .f .t)) .t) (.n (.n .t (.n .t .f)) .t))) (.n (.n .t (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t)))) (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .f .t) .t)) (.n .t (.n (.n .t .f) .t))) .t) (.n .t (.n .t (.n .t (.n .t (.n .f .t)))))) (.n (.n (.n (.n .t (.n (.n .f .t) .t)) .t) .t) (.n (.n (.n .t (.n (.n .f .t) .t)) .t) (.n (.n (.n (.n .f .t) (.n .f .t)) .t) (.n (.n .t (.n .t .f)) (.n .t (.n .t .f)))))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n .f .t)) .t) .t) .t) (.n (.n .t (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t))) .t)) (.n (.n (.n (.n (.n (.n .t .f) .t) (.n (.n .t .f) (.n .f .t))) .t) (.n .t (.n .t (.n .t (.n .t .f))))) (.n (.n .t (.n (.n .t (.n .f .t)) .t)) (.n .t (.n (.n .t (.n .t .f)) .t))))) (.n (.n (.n .t (.n (.n .t (.n (.n .f .t) .t)) .t)) (.n (.n (.n .t (.n .t (.n .t .f))) (.n (.n .t (.n .f .t)) .t)) .t)) (.n (.n (.n (.n .t (.n .t (.n .f .t))) .t) .t) (.n (.n (.n (.n .t (.n .f .t)) .t) (.n (.n .t (.n .f .t)) .t)) .t)))))),
  (79, 6, (.n (.n (.n (.n (.n (.n .f .t) (.n .t .f)) .t) (.n (.n (.n .t .f) (.n .t .f)) .t)) (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n .t (.n .t (.n .f .t))))) (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t) (.n (.n (.n .t (.n .t .f)) .t) (.n .t (.n (.n .t .f) .t))))))
]

set_option maxRecDepth 20000 in
private theorem check_base_13 : checkAllBase 13 base_13 = true := by decide

set_option maxRecDepth 20000 in
private theorem check_extra_13 : checkAllExtra 13 extra_13 = true := by decide

private theorem check_cover_13 : checkCover 10001 1000000 base_13 extra_13 = true := by decide

private theorem primes_base_13 : ∀ x ∈ base_13, x.1.Prime ∧ x.1 < 5000 := by
  intro x hx
  simp only [base_13, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

private theorem primes_extra_13 : ∀ x ∈ extra_13, x.1.Prime ∧ x.1 < 5000 := by
  intro x hx
  simp only [extra_13, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

private theorem solve_13 (n : ℕ) (hlo : 10001 ≤ n) (hhi : n ≤ 1000000) :
    ∃ q t : ℕ, q.Prime ∧ q < 5000 ∧ 13 * t = q - 1 ∧
      ¬ q ∣ numDerangements (n % q) ∧ (numDerangements (n % q) : ZMod q) ^ t ≠ 1 :=
  solve_of_cert 13 10001 1000000 (by omega) base_13 extra_13
    primes_base_13 primes_extra_13 check_base_13 check_extra_13 check_cover_13 n hlo hhi

private def base_17 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (239, 14, 1, [0, 1, 2, 5, 12, 37, 103, 125, 134, 150, 203, 223, 233]),
  (137, 8, 90, [0, 1, 2, 8, 55, 67, 95, 118, 123, 130]),
  (103, 6, 28, [0, 1, 2, 7, 8, 15, 19, 20, 32, 60, 75, 95, 96])
]

private def extra_17 : List (ℕ × ℕ × BTree) := [
  (613, 36, (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .f) .t) .t) (.n .t (.n (.n .t .f) .t))) (.n .t (.n .t (.n (.n .f .t) .t)))) (.n (.n .t (.n (.n (.n (.n .t .f) .t) .t) (.n (.n .f .t) .t))) (.n (.n .t (.n (.n (.n .t .f) .t) .t)) .t))) (.n (.n .t (.n .t (.n (.n .t (.n .t .f)) .t))) (.n (.n .t (.n (.n (.n (.n .t .f) .t) .t) (.n .t (.n .t .f)))) .t))) (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t) .t) (.n (.n .t (.n .t (.n (.n .t .f) .t))) .t)) (.n (.n .t (.n .t (.n (.n .t (.n .f .t)) (.n (.n .t .f) .t)))) (.n (.n .t (.n (.n .t (.n .t .f)) .t)) (.n .t (.n (.n .t (.n .f .t)) .t)))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n .t (.n (.n .t .f) .t))) (.n .t (.n (.n (.n (.n .f .t) .t) .t) (.n (.n .t .f) .t)))) (.n .t (.n (.n (.n .t (.n .t .f)) (.n .t (.n .t .f))) .t))) (.n .t (.n .t (.n .t (.n (.n (.n (.n .f .t) .t) .t) .t))))) (.n (.n (.n (.n .t (.n .t (.n (.n .t .f) .t))) (.n (.n .t (.n .t (.n .f .t))) .t)) (.n .t (.n .t (.n (.n .t (.n .t .f)) (.n (.n .f .t) .t))))) (.n (.n .t (.n (.n (.n (.n (.n .t .f) .t) (.n .t .f)) .t) .t)) (.n (.n (.n (.n .t (.n .t .f)) .t) .t) (.n (.n (.n (.n (.n .t .f) .t) (.n .t .f)) (.n (.n (.n .f .t) .f) .t)) (.n (.n .t (.n .t .f)) .t)))))))),
  (443, 26, (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n (.n .t .f) .t))) .t) (.n .t (.n (.n .t (.n .t .f)) .t))) (.n (.n (.n .t (.n (.n (.n .f .t) .t) .t)) (.n (.n (.n .t (.n .f .t)) .t) (.n .t (.n (.n .t .f) .t)))) .t)) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n (.n .t .f) .t)) .t) .t) (.n (.n (.n .t (.n (.n .f .t) .t)) (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n .t (.n .f .t)) .t) (.n .t (.n (.n .f .t) .t))))) (.n (.n (.n (.n .t (.n (.n .f .t) .t)) .t) (.n .t (.n (.n .t (.n .f .t)) (.n (.n .f .t) .t)))) (.n .t (.n .t (.n (.n (.n .f .t) .t) .t)))))) (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t)) .t) (.n (.n (.n (.n .f .t) .t) .t) .t)) (.n (.n .t (.n (.n .t (.n .t .f)) (.n (.n .t .f) .t))) (.n (.n (.n (.n .f .t) .t) .t) .t))) (.n .t (.n (.n (.n (.n (.n .t .f) .t) .t) (.n (.n (.n .t .f) .t) .t)) .t))) (.n (.n (.n .t (.n (.n .t (.n .t .f)) (.n .t (.n (.n .t .f) .t)))) (.n (.n (.n .t (.n (.n .f .t) .t)) (.n (.n (.n .t .f) .t) .t)) (.n (.n .t (.n (.n .f .t) .t)) (.n (.n (.n .t .f) .t) (.n (.n .f .t) .t))))) .t))))
]

set_option maxRecDepth 20000 in
private theorem check_base_17 : checkAllBase 17 base_17 = true := by decide

set_option maxRecDepth 20000 in
private theorem check_extra_17 : checkAllExtra 17 extra_17 = true := by decide

private theorem check_cover_17 : checkCover 131072 1000000 base_17 extra_17 = true := by decide

private theorem primes_base_17 : ∀ x ∈ base_17, x.1.Prime ∧ x.1 < 5000 := by
  intro x hx
  simp only [base_17, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

private theorem primes_extra_17 : ∀ x ∈ extra_17, x.1.Prime ∧ x.1 < 5000 := by
  intro x hx
  simp only [extra_17, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> norm_num

private theorem solve_17 (n : ℕ) (hlo : 131072 ≤ n) (hhi : n ≤ 1000000) :
    ∃ q t : ℕ, q.Prime ∧ q < 5000 ∧ 17 * t = q - 1 ∧
      ¬ q ∣ numDerangements (n % q) ∧ (numDerangements (n % q) : ZMod q) ^ t ≠ 1 :=
  solve_of_cert 17 131072 1000000 (by omega) base_17 extra_17
    primes_base_17 primes_extra_17 check_base_17 check_extra_17 check_cover_17 n hlo hhi

private def base_19 : List (ℕ × ℕ × ℕ × List ℕ) := [
  (457, 24, 1, [0, 1, 2, 13, 14, 24, 26, 74, 121, 132, 138, 166, 218, 224, 231, 232, 238, 298, 436, 443, 454]),
  (419, 22, 408, [0, 1, 2, 39, 41, 51, 55, 56, 98, 99, 124, 133, 180, 185, 192, 198, 222, 223, 247, 267, 272, 380, 395, 409])
]

private def extra_19 : List (ℕ × ℕ × BTree) := [
  (1483, 78, (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t) (.n (.n (.n .t (.n (.n .f .t) .t)) .t) (.n (.n (.n (.n .f .t) .t) .t) .t))) (.n .t (.n (.n .t (.n .t (.n (.n .f .t) .t))) .t))) (.n (.n (.n (.n .t (.n (.n .t .f) .t)) .t) .t) (.n .t (.n .t (.n .t (.n (.n (.n .f .t) .t) .t)))))) (.n (.n (.n (.n (.n (.n (.n .t .f) .t) .t) (.n .t (.n (.n (.n .t .f) .f) .t))) (.n .t (.n (.n (.n (.n .f .t) .t) .t) .t))) (.n .t (.n .t (.n (.n (.n .t .f) .t) .t)))) (.n (.n (.n (.n (.n (.n (.n .t .f) .t) .t) .t) .t) (.n (.n .t (.n .t (.n (.n .f .t) .t))) .t)) (.n .t (.n (.n .t (.n (.n (.n .t .f) .t) .t)) .t))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n (.n .f .t) .t)) (.n (.n (.n .t .f) .t) .t)) (.n (.n .t (.n (.n .t .f) .t)) (.n .t (.n .t .f)))) .t) (.n .t (.n (.n (.n .t (.n (.n .f .t) .t)) .t) .t))) (.n (.n (.n .t (.n (.n (.n .t .f) .t) .t)) (.n .t (.n (.n (.n .t .f) .t) (.n .t (.n .f .t))))) (.n .t (.n .t (.n (.n .t (.n .t .f)) .t))))) (.n (.n (.n .t (.n (.n (.n .t (.n (.n .f .t) .t)) .t) .t)) (.n (.n (.n (.n (.n .t .f) .t) .t) .t) (.n .t (.n (.n .t (.n .t .f)) .t)))) (.n .t (.n (.n (.n .t (.n .t (.n .t .f))) (.n .t (.n (.n (.n .f .t) .t) .t))) (.n (.n (.n (.n (.n .t .f) .t) .t) .t) .t)))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) (.n .t (.n .t .f))) (.n .t (.n (.n (.n .t .f) .t) .t))) (.n (.n (.n .t (.n (.n .f .t) .t)) .t) (.n .t (.n (.n (.n .t .f) .t) .t)))) (.n (.n .t (.n (.n (.n (.n .t .f) .t) .t) .t)) .t)) (.n (.n (.n .t (.n .t (.n (.n (.n .f .t) .t) .t))) (.n .t (.n .t (.n (.n (.n .t .f) .t) .t)))) .t)) (.n (.n (.n (.n .t (.n .t (.n (.n .f .t) .t))) .t) .t) (.n .t (.n (.n (.n .t (.n (.n .t .f) .t)) .t) .t)))) (.n (.n (.n (.n (.n .t (.n (.n (.n .t .f) .t) .t)) (.n .t (.n .t (.n .t (.n .f .t))))) (.n .t (.n (.n .t (.n (.n (.n .f .t) .t) .t)) .t))) (.n (.n (.n .t (.n .t (.n .t (.n .t .f)))) .t) (.n (.n .t (.n .t (.n (.n .t .f) .t))) .t))) (.n (.n (.n (.n (.n .t (.n .t (.n (.n .t .f) .t))) (.n .t (.n .t (.n (.n .t .f) .t)))) (.n (.n (.n .t (.n (.n .t .f) .t)) .t) .t)) (.n .t (.n (.n .t (.n .t (.n (.n .f .t) .t))) .t))) (.n (.n (.n (.n .t (.n (.n (.n .f .t) .t) .t)) (.n (.n .t (.n .t .f)) .t)) (.n (.n (.n .t (.n .t .f)) (.n (.n (.n .t .f) .t) .t)) .t)) (.n (.n (.n .t (.n .t (.n (.n .t .f) .t))) (.n (.n .t (.n .t .f)) (.n .t (.n .t .f)))) (.n (.n .t (.n .t (.n (.n .t .f) .t))) .t)))))))),
  (229, 12, (.n (.n (.n (.n (.n (.n (.n (.n .f .t) .t) (.n (.n .t .f) .t)) .t) (.n .t (.n (.n (.n .t .f) .t) .t))) (.n .t (.n (.n (.n (.n .t .f) .t) .t) .t))) (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) (.n (.n (.n (.n .t .f) .t) .t) .t)) (.n (.n (.n (.n (.n .t .f) .t) .t) .t) (.n .t (.n (.n .t (.n .t .f)) (.n (.n .f .t) .t)))))) (.n (.n (.n (.n (.n (.n (.n .f .t) .t) .t) .t) .t) (.n (.n (.n .t (.n (.n .f .t) .t)) .t) (.n (.n (.n (.n .f .t) .t) .t) .t))) (.n (.n .t (.n .t (.n .t (.n .t .f)))) (.n (.n .t (.n (.n (.n .t .f) .t) .t)) (.n (.n (.n .t (.n .t .f)) (.n (.n .f .t) .t)) (.n (.n .t (.n .t .f)) .t)))))))
]

set_option maxRecDepth 20000 in
private theorem check_base_19 : checkAllBase 19 base_19 = true := by decide

set_option maxRecDepth 20000 in
private theorem check_extra_19 : checkAllExtra 19 extra_19 = true := by decide

private theorem check_cover_19 : checkCover 524288 1000000 base_19 extra_19 = true := by decide

private theorem primes_base_19 : ∀ x ∈ base_19, x.1.Prime ∧ x.1 < 5000 := by
  intro x hx
  simp only [base_19, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> norm_num

private theorem primes_extra_19 : ∀ x ∈ extra_19, x.1.Prime ∧ x.1 < 5000 := by
  intro x hx
  simp only [extra_19, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> norm_num

private theorem solve_19 (n : ℕ) (hlo : 524288 ≤ n) (hhi : n ≤ 1000000) :
    ∃ q t : ℕ, q.Prime ∧ q < 5000 ∧ 19 * t = q - 1 ∧
      ¬ q ∣ numDerangements (n % q) ∧ (numDerangements (n % q) : ZMod q) ^ t ≠ 1 :=
  solve_of_cert 19 524288 1000000 (by omega) base_19 extra_19
    primes_base_19 primes_extra_19 check_base_19 check_extra_19 check_cover_19 n hlo hhi

end OMA_A000166_H1

theorem OMA.solution : OMA.R_oeis_a000166_R3_H3_R1.H1 := by
  intro n k hnlo hnhi hk_prime hk_odd h2k
  have hk_lt : k ≤ 19 := by
    by_contra h
    push Not at h
    have : 2 ^ 20 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
    norm_num at this
    omega
  have hk_cases : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 11 ∨ k = 13 ∨ k = 17 ∨ k = 19 := by
    have hk_ge2 : 2 ≤ k := hk_prime.two_le
    interval_cases k <;> first
      | decide
      | exact absurd hk_prime (by decide)
      | exact absurd hk_odd (by decide)
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA_A000166_H1.solve_3 n (by omega) hnhi
  · exact OMA_A000166_H1.solve_5 n (by omega) hnhi
  · exact OMA_A000166_H1.solve_7 n (by omega) hnhi
  · exact OMA_A000166_H1.solve_11 n (by omega) hnhi
  · exact OMA_A000166_H1.solve_13 n (by omega) hnhi
  · exact OMA_A000166_H1.solve_17 n (by omega) hnhi
  · exact OMA_A000166_H1.solve_19 n (by omega) hnhi
