import OMAReductions.R_oeis_a103794_R1

open OMA.S_oeis_a103794

private def sq1 (m x : ℕ) : ℕ := (x * x) % m
private def sq4 (m x : ℕ) : ℕ := sq1 m (sq1 m (sq1 m (sq1 m x)))
private def sq8 (m x : ℕ) : ℕ := sq4 m (sq4 m x)
private def sq16 (m x : ℕ) : ℕ := sq8 m (sq8 m x)

private lemma sq1_eq (m x : ℕ) : sq1 m x = x ^ 2 % m := by
  simp only [sq1, sq]

private lemma sq4_eq (m x : ℕ) : sq4 m x = x ^ (2 ^ 4) % m := by
  simp only [sq4, sq1_eq]
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]
  rfl

private lemma sq8_eq (m x : ℕ) : sq8 m x = x ^ (2 ^ 8) % m := by
  simp only [sq8, sq4_eq]
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]
  rfl

private lemma sq16_eq (m x : ℕ) : sq16 m x = x ^ (2 ^ 16) % m := by
  simp only [sq16, sq8_eq]
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]
  rfl

private def powMod16 (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, c =>
    if c == 0 then 1 % m
    else
      let h := powMod16 a m k (c / 2)
      let s := (h * h) % m
      if c % 2 == 1 then (s * a) % m else s

private lemma powMod16_eq (a m : ℕ) :
    ∀ k c, c < 2 ^ k → powMod16 a m k c = a ^ c % m := by
  intro k
  induction k with
  | zero =>
    intro c hc
    have hc0 : c = 0 := by omega
    subst hc0
    simp [powMod16]
  | succ k ih =>
    intro c hc
    simp only [powMod16]
    by_cases h0 : c = 0
    · subst h0; simp
    · simp only [beq_iff_eq, h0, ↓reduceIte]
      have hdiv : c / 2 < 2 ^ k := by rw [pow_succ'] at hc; omega
      rw [ih (c / 2) hdiv]
      by_cases hodd : c % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have heq : c = 2 * (c / 2) + 1 := by omega
        calc
          ((a ^ (c / 2) % m * (a ^ (c / 2) % m)) % m * a) % m
              = ((a ^ (c / 2) * a ^ (c / 2)) * a) % m := by
                simp only [Nat.mul_mod, Nat.mod_mod]
          _ = a ^ c % m := by
                congr 1
                conv_rhs => rw [heq, pow_succ, two_mul, pow_add]
      · simp only [hodd, ↓reduceIte]
        have heq : c = 2 * (c / 2) := by omega
        calc
          (a ^ (c / 2) % m * (a ^ (c / 2) % m)) % m
              = (a ^ (c / 2) * a ^ (c / 2)) % m := by
                simp only [Nat.mul_mod, Nat.mod_mod]
          _ = a ^ c % m := by
                congr 1
                conv_rhs => rw [heq, two_mul, pow_add]

private def checkChainAux (a m eTarget vTarget : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | eAcc, vPrev, [] => eAcc == eTarget && vPrev == vTarget
  | eAcc, vPrev, (c, vNext) :: rest =>
    c < 2 ^ 16 &&
    (sq16 m vPrev * powMod16 a m 16 c) % m == vNext &&
    checkChainAux a m eTarget vTarget (eAcc * 2 ^ 16 + c) vNext rest

private def checkChain (a m eTarget vTarget : ℕ) (steps : List (ℕ × ℕ)) : Bool :=
  checkChainAux a m eTarget vTarget 0 (1 % m) steps

private lemma checkChainAux_sound (a m eTarget vTarget : ℕ) :
    ∀ steps eAcc vPrev,
      vPrev = a ^ eAcc % m →
      checkChainAux a m eTarget vTarget eAcc vPrev steps = true →
      a ^ eTarget % m = vTarget := by
  intro steps
  induction steps with
  | nil =>
    intro eAcc vPrev hv h
    simp only [checkChainAux, Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1, ← h.2, hv]
  | cons hd tl ih =>
    rcases hd with ⟨c, vNext⟩
    intro eAcc vPrev hv h
    simp only [checkChainAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hc, hvstep⟩, hrest⟩
    have hvnext : vNext = a ^ (eAcc * 2 ^ 16 + c) % m := by
      rw [← hvstep, sq16_eq, powMod16_eq a m 16 c hc, hv]
      calc
        ((a ^ eAcc % m) ^ (2 ^ 16) % m * (a ^ c % m)) % m
            = ((a ^ eAcc) ^ (2 ^ 16) * a ^ c) % m := by
              simp only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
        _ = a ^ (eAcc * 2 ^ 16 + c) % m := by
              rw [← pow_mul, ← pow_add]
    exact ih (eAcc * 2 ^ 16 + c) vNext hvnext hrest

private lemma checkChain_sound {a m eTarget vTarget : ℕ} {steps : List (ℕ × ℕ)}
    (h : checkChain a m eTarget vTarget steps = true) :
    a ^ eTarget % m = vTarget :=
  checkChainAux_sound a m eTarget vTarget steps 0 (1 % m) (by simp) h

private def smallPrimes100 : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

private lemma smallPrimes100_prime : ∀ p ∈ smallPrimes100, p.Prime := by
  intro p hp
  simp only [smallPrimes100, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private inductive PC where
  | L (p : ℕ)
  | P (p a : ℕ) (ch : List (ℕ × ℕ)) (facs : List (PC × ℕ × ℕ × ℕ × List (ℕ × ℕ)))

private def PC.val : PC → ℕ
  | .L p => p
  | .P p _ _ _ => p

private def prodFacs : List (PC × ℕ × ℕ × ℕ × List (ℕ × ℕ)) → ℕ
  | [] => 1
  | (c, e, _, _, _) :: rest => c.val ^ e * prodFacs rest

private def sortedStrict (prev : ℕ) : List (PC × ℕ × ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (c, _, _, _, _) :: rest => prev < c.val && sortedStrict c.val rest

private def checkPC : PC → Bool
  | .L p => p ∈ smallPrimes100
  | .P p a ch facs =>
    let F := prodFacs facs
    2 < p &&
    (p - 1) % F == 0 &&
    p < F * F &&
    sortedStrict 0 facs &&
    checkChain a p (p - 1) 1 ch &&
    checkFacs p a facs
where
  checkFacs (p a : ℕ) : List (PC × ℕ × ℕ × ℕ × List (ℕ × ℕ)) → Bool
    | [] => true
    | (c, _, u, v, chq) :: rest =>
      checkPC c && 1 ≤ v && (u * (v - 1)) % p == 1 &&
      checkChain a p ((p - 1) / c.val) v chq &&
      checkFacs p a rest

private lemma sortedStrict_gt :
    ∀ (prev : ℕ) (l : List (PC × ℕ × ℕ × ℕ × List (ℕ × ℕ))), sortedStrict prev l = true →
      ∀ x ∈ l, prev < x.1.val := by
  intro prev l
  induction l generalizing prev with
  | nil => intro _ _ hx; simp at hx
  | cons hd tl ih =>
    rcases hd with ⟨c, e, u, v, chq⟩
    intro h x hx
    simp only [sortedStrict, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (ih c.val h.2 x hx)

private lemma prodFacs_dvd_of_forall {d : ℕ} :
    ∀ (prev : ℕ) (l : List (PC × ℕ × ℕ × ℕ × List (ℕ × ℕ))),
      sortedStrict prev l = true →
      (∀ x ∈ l, x.1.val.Prime ∧ x.1.val ^ x.2.1 ∣ d) →
      prodFacs l ∣ d := by
  intro prev l
  induction l generalizing prev with
  | nil => intro _ _; simp [prodFacs]
  | cons hd tl ih =>
    rcases hd with ⟨c, e, u, v, chq⟩
    intro hsort hall
    simp only [sortedStrict, Bool.and_eq_true, decide_eq_true_eq] at hsort
    have hce := hall (c, e, u, v, chq) (by simp)
    have htl := ih c.val hsort.2 (fun x hx => hall x (by simp [hx]))
    have hcop : Nat.Coprime (c.val ^ e) (prodFacs tl) := by
      have hcop_base : ∀ (m : List (PC × ℕ × ℕ × ℕ × List (ℕ × ℕ))),
          (∀ x ∈ m, c.val < x.1.val ∧ x.1.val.Prime) →
          Nat.Coprime c.val (prodFacs m) := by
        intro m
        induction m with
        | nil => intro _; simp [prodFacs]
        | cons y ys ihy =>
          intro hm
          rcases y with ⟨cy, ey, uy, vy, chy⟩
          have hy := hm (cy, ey, uy, vy, chy) (by simp)
          have h1 : Nat.Coprime c.val cy.val :=
            (Nat.coprime_primes hce.1 hy.2).mpr (ne_of_lt hy.1)
          exact (h1.pow_right ey).mul_right (ihy (fun z hz => hm z (by simp [hz])))
      exact (hcop_base tl (fun x hx =>
        ⟨sortedStrict_gt c.val tl hsort.2 x hx, (hall x (by simp [hx])).1⟩)).pow_left e
    simp only [prodFacs]
    exact hcop.mul_dvd_of_dvd_of_dvd hce.2 htl

private lemma pow_dvd_prodFacs_of_mem :
    ∀ (l : List (PC × ℕ × ℕ × ℕ × List (ℕ × ℕ))) (x : PC × ℕ × ℕ × ℕ × List (ℕ × ℕ)),
      x ∈ l → x.1.val ^ x.2.1 ∣ prodFacs l := by
  intro l x hx
  induction l with
  | nil => simp at hx
  | cons hd tl ih =>
    rcases hd with ⟨c, e, u, v, chq⟩
    simp only [List.mem_cons] at hx
    simp only [prodFacs]
    rcases hx with rfl | hx
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hx) _

private lemma pocklington_step {p a : ℕ} (hp2 : 2 < p)
    (facs : List (PC × ℕ × ℕ × ℕ × List (ℕ × ℕ)))
    (hF_dvd : prodFacs facs ∣ p - 1) (hF_sq : p < prodFacs facs * prodFacs facs)
    (hsort : sortedStrict 0 facs = true)
    (hpow1 : a ^ (p - 1) % p = 1)
    (hfacs : ∀ x ∈ facs, x.1.val.Prime ∧
      1 ≤ a ^ ((p - 1) / x.1.val) % p ∧
      (x.2.2.1 * (a ^ ((p - 1) / x.1.val) % p - 1)) % p = 1) :
    p.Prime := by
  by_contra hcomp
  have hp1 : p ≠ 1 := by omega
  let r := p.minFac
  have hr : r.Prime := Nat.minFac_prime hp1
  have hrp : r ∣ p := Nat.minFac_dvd p
  have hrsq : r ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hcomp
  have _ : Fact r.Prime := ⟨hr⟩
  have ha_pow : (a : ZMod r) ^ (p - 1) = 1 := by
    rw [← Nat.cast_pow]
    have h1 : (1 : ZMod r) = ((1 : ℕ) : ZMod r) := Nat.cast_one.symm
    rw [h1, ZMod.natCast_eq_natCast_iff']
    have hm : a ^ (p - 1) % r = (a ^ (p - 1) % p) % r := (Nat.mod_mod_of_dvd _ hrp).symm
    rw [hm, hpow1]
  let d := orderOf (a : ZMod r)
  have hd_dvd_pm1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one ha_pow
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0] at hd_dvd_pm1
    have := zero_dvd_iff.mp hd_dvd_pm1
    omega)
  have ha_ne0 : (a : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : p - 1 ≠ 0)] at ha_pow
    exact zero_ne_one ha_pow
  have hd_dvd_rm1 : d ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have hd_lt_r : d < r := lt_of_le_of_lt (Nat.le_of_dvd (by have := hr.two_le; omega) hd_dvd_rm1)
    (by have := hr.two_le; omega)
  have hF_dvd_d : prodFacs facs ∣ d := by
    apply prodFacs_dvd_of_forall 0 facs hsort
    intro x hx
    obtain ⟨hq, hv1, hbez⟩ := hfacs x hx
    refine ⟨hq, ?_⟩
    by_contra hndvd
    have hqe_dvd_pm1 : x.1.val ^ x.2.1 ∣ p - 1 := dvd_trans (pow_dvd_prodFacs_of_mem facs x hx) hF_dvd
    have hlt_fac : d.factorization x.1.val < x.2.1 := by
      by_contra! hge
      exact hndvd ((hq.pow_dvd_iff_le_factorization hd_pos.ne').mpr hge)
    have hge_fac : x.2.1 ≤ (p - 1).factorization x.1.val :=
      (hq.pow_dvd_iff_le_factorization (by omega)).mp hqe_dvd_pm1
    rcases hd_dvd_pm1 with ⟨m, hm⟩
    have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hm; omega
    have hfac_add : (p - 1).factorization x.1.val = d.factorization x.1.val + m.factorization x.1.val := by
      rw [hm, Nat.factorization_mul hd_pos.ne' hm0, Finsupp.add_apply]
    have hq_dvd_m : x.1.val ∣ m :=
      (hq.dvd_iff_one_le_factorization hm0).mpr (by omega)
    rcases hq_dvd_m with ⟨t, rfl⟩
    have hdiv_eq : (p - 1) / x.1.val = d * t := by
      have : p - 1 = x.1.val * (d * t) := by rw [hm]; ring
      rw [this, Nat.mul_div_cancel_left _ hq.pos]
    have hpow_q : (a : ZMod r) ^ ((p - 1) / x.1.val) = 1 := by
      rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    have hmod_r : a ^ ((p - 1) / x.1.val) % r = 1 % r := by
      rw [← Nat.cast_pow] at hpow_q
      have h1 : (1 : ZMod r) = ((1 : ℕ) : ZMod r) := Nat.cast_one.symm
      rw [h1, ZMod.natCast_eq_natCast_iff'] at hpow_q
      exact hpow_q
    have hmod_v : (a ^ ((p - 1) / x.1.val) % p) % r = 1 % r := by
      rw [Nat.mod_mod_of_dvd _ hrp, hmod_r]
    have hr_dvd_v1 : r ∣ a ^ ((p - 1) / x.1.val) % p - 1 := by
      have hr2 : 1 < r := hr.one_lt
      rw [Nat.mod_eq_of_lt hr2] at hmod_v
      exact ⟨(a ^ ((p - 1) / x.1.val) % p) / r, by
        have := Nat.div_add_mod (a ^ ((p - 1) / x.1.val) % p) r
        omega⟩
    have hr_dvd_u : r ∣ x.2.2.1 * (a ^ ((p - 1) / x.1.val) % p - 1) := dvd_mul_of_dvd_right hr_dvd_v1 _
    have hr_dvd_1 : r ∣ 1 := by
      have hsplit : x.2.2.1 * (a ^ ((p - 1) / x.1.val) % p - 1) =
          p * (x.2.2.1 * (a ^ ((p - 1) / x.1.val) % p - 1) / p) + 1 := by
        have := Nat.div_add_mod (x.2.2.1 * (a ^ ((p - 1) / x.1.val) % p - 1)) p
        omega
      have hr_dvd_pterm : r ∣ p * (x.2.2.1 * (a ^ ((p - 1) / x.1.val) % p - 1) / p) :=
        dvd_mul_of_dvd_left hrp _
      exact (Nat.dvd_add_right hr_dvd_pterm).mp (hsplit ▸ hr_dvd_u)
    exact hr.not_dvd_one hr_dvd_1
  have hF_le_d : prodFacs facs ≤ d := Nat.le_of_dvd hd_pos hF_dvd_d
  have hF_lt_r : prodFacs facs < r := lt_of_le_of_lt hF_le_d hd_lt_r
  nlinarith

private lemma checkPC_sound : ∀ c : PC, checkPC c = true → c.val.Prime
  | .L p => by
    intro h
    simp only [checkPC, decide_eq_true_eq] at h
    exact smallPrimes100_prime p h
  | .P p a ch facs => by
    intro h
    simp only [checkPC, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hp2, hFdvd⟩, hFsq⟩, hsort⟩, hch⟩, hfacs⟩
    have hfac_props : ∀ x ∈ facs, x.1.val.Prime ∧
        1 ≤ a ^ ((p - 1) / x.1.val) % p ∧
        (x.2.2.1 * (a ^ ((p - 1) / x.1.val) % p - 1)) % p = 1 := by
      have aux : ∀ l, (∀ y ∈ l, sizeOf y < sizeOf (PC.P p a ch facs)) →
          checkPC.checkFacs p a l = true →
          ∀ x ∈ l, x.1.val.Prime ∧
            1 ≤ a ^ ((p - 1) / x.1.val) % p ∧
            (x.2.2.1 * (a ^ ((p - 1) / x.1.val) % p - 1)) % p = 1 := by
        intro l
        induction l with
        | nil => intro _ _ _ hx; simp at hx
        | cons hd tl ih =>
          rcases hd with ⟨c, e, u, v, chq⟩
          intro hsz hl x hx
          simp only [checkPC.checkFacs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · have hlt_c : sizeOf c < sizeOf (PC.P p a ch facs) := by
              have h1 := hsz (c, e, u, v, chq) (by simp)
              simp only [Prod.mk.sizeOf_spec] at h1
              omega
            have hv_eq : a ^ ((p - 1) / c.val) % p = v := checkChain_sound hl.1.2
            rw [hv_eq]
            exact ⟨checkPC_sound c hl.1.1.1.1, hl.1.1.1.2, hl.1.1.2⟩
          · exact ih (fun y hy => hsz y (by simp [hy])) hl.2 x hx
      exact aux facs (fun y hy => by
        have := List.sizeOf_lt_of_mem hy
        simp only [PC.P.sizeOf_spec]
        omega) hfacs
    exact pocklington_step hp2 facs (Nat.dvd_of_mod_eq_zero hFdvd) hFsq hsort
      (checkChain_sound hch) hfac_props
termination_by c => sizeOf c
decreasing_by exact hlt_c

private lemma nthPrime_eq {n p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = n - 1) :
    nthPrime n = p := by
  simp only [nthPrime, ← hc]
  exact Nat.nth_count hp

private def pc_1 : PC := (.L 3)
private theorem pc_1_ok : checkPC pc_1 = true := by rfl
private theorem case_1 : ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime 1 - (b - 1) ^ nthPrime 1) := by
  have hnp : nthPrime 1 = 2 := nthPrime_eq (by decide) (by decide)
  rw [hnp]
  refine ⟨2, by decide, ?_⟩
  have hp : pc_1.val.Prime := checkPC_sound pc_1 pc_1_ok
  have heq : 2 ^ 2 - (2 - 1) ^ 2 = pc_1.val := by rfl
  rw [heq]; exact hp

private def pc_2 : PC := (.L 7)
private theorem pc_2_ok : checkPC pc_2 = true := by rfl
private theorem case_2 : ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime 2 - (b - 1) ^ nthPrime 2) := by
  have hnp : nthPrime 2 = 3 := nthPrime_eq (by decide) (by decide)
  rw [hnp]
  refine ⟨2, by decide, ?_⟩
  have hp : pc_2.val.Prime := checkPC_sound pc_2 pc_2_ok
  have heq : 2 ^ 3 - (2 - 1) ^ 3 = pc_2.val := by rfl
  rw [heq]; exact hp

private def pc_3 : PC := (.L 31)
private theorem pc_3_ok : checkPC pc_3 = true := by rfl
private theorem case_3 : ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime 3 - (b - 1) ^ nthPrime 3) := by
  have hnp : nthPrime 3 = 5 := nthPrime_eq (by decide) (by decide)
  rw [hnp]
  refine ⟨2, by decide, ?_⟩
  have hp : pc_3.val.Prime := checkPC_sound pc_3 pc_3_ok
  have heq : 2 ^ 5 - (2 - 1) ^ 5 = pc_3.val := by rfl
  rw [heq]; exact hp

private def pc_4 : PC := (.P 127 3 [(126,1)] [((.L 3),2,6,107,[(42,107)]),((.L 7),1,85,4,[(18,4)])])
private theorem pc_4_ok : checkPC pc_4 = true := by rfl
private theorem case_4 : ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime 4 - (b - 1) ^ nthPrime 4) := by
  have hnp : nthPrime 4 = 7 := nthPrime_eq (by decide) (by decide)
  rw [hnp]
  refine ⟨2, by decide, ?_⟩
  have hp : pc_4.val.Prime := checkPC_sound pc_4 pc_4_ok
  have heq : 2 ^ 7 - (2 - 1) ^ 7 = pc_4.val := by rfl
  rw [heq]; exact hp

private def pc_5 : PC := (.P 313968931 2 [(4790,53009353),(51490,1)] [((.L 47),1,119495541,99555253,[(101,78764278),(61054,99555253)]),((.P 653 2 [(652,1)] [((.P 163 2 [(162,1)] [((.L 3),4,19,104,[(54,104)])]),1,566,16,[(4,16)])]),1,71972195,24643494,[(7,128),(22058,24643494)])])
private theorem pc_5_ok : checkPC pc_5 = true := by rfl
private theorem case_5 : ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime 5 - (b - 1) ^ nthPrime 5) := by
  have hnp : nthPrime 5 = 11 := nthPrime_eq (by decide) (by decide)
  rw [hnp]
  refine ⟨6, by decide, ?_⟩
  have hp : pc_5.val.Prime := checkPC_sound pc_5 pc_5_ok
  have heq : 6 ^ 11 - (6 - 1) ^ 11 = pc_5.val := by rfl
  rw [heq]; exact hp

private def pc_6 : PC := (.P 8191 7 [(8190,1)] [((.L 3),2,5430,90,[(2730,90)]),((.L 13),1,8189,4096,[(630,4096)])])
private theorem pc_6_ok : checkPC pc_6 = true := by rfl
private theorem case_6 : ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime 6 - (b - 1) ^ nthPrime 6) := by
  have hnp : nthPrime 6 = 13 := nthPrime_eq (by decide) (by decide)
  rw [hnp]
  refine ⟨2, by decide, ?_⟩
  have hp : pc_6.val.Prime := checkPC_sound pc_6 pc_6_ok
  have heq : 2 ^ 13 - (2 - 1) ^ 13 = pc_6.val := by rfl
  rw [heq]; exact hp

private def pc_7 : PC := (.P 131071 3 [(1,3),(65534,1)] [((.L 17),1,43689,32768,[(7710,32768)]),((.P 257 3 [(256,1)] [((.L 2),8,128,256,[(128,256)])]),1,53581,120519,[(510,120519)])])
private theorem pc_7_ok : checkPC pc_7 = true := by rfl
private theorem case_7 : ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime 7 - (b - 1) ^ nthPrime 7) := by
  have hnp : nthPrime 7 = 17 := nthPrime_eq (by decide) (by decide)
  rw [hnp]
  refine ⟨2, by decide, ?_⟩
  have hp : pc_7.val.Prime := checkPC_sound pc_7 pc_7_ok
  have heq : 2 ^ 17 - (2 - 1) ^ 17 = pc_7.val := by rfl
  rw [heq]; exact hp

private def pc_8 : PC := (.P 524287 3 [(7,2187),(65534,1)] [((.L 3),3,326360,69492,[(2,9),(43690,69492)]),((.L 73),1,130543,117005,[(7182,117005)])])
private theorem pc_8_ok : checkPC pc_8 = true := by rfl
private theorem case_8 : ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime 8 - (b - 1) ^ nthPrime 8) := by
  have hnp : nthPrime 8 = 19 := nthPrime_eq (by decide) (by decide)
  rw [hnp]
  refine ⟨2, by decide, ?_⟩
  have hp : pc_8.val.Prime := checkPC_sound pc_8 pc_8_ok
  have heq : 2 ^ 19 - (2 - 1) ^ 19 = pc_8.val := by rfl
  rw [heq]; exact hp

private def pc_9 : PC := (.P 777809294098524691 2 [(2763,468929690051331386),(21870,45123574354276465),(38333,25094141707728773),(27154,1)] [((.P 686098506707 2 [(159,621971912040),(48808,462862750733),(25554,1)] [((.P 2565257 2 [(39,716732),(9352,1)] [((.P 320657 2 [(4,16),(58512,1)] [((.L 7),2,271958,132520,[(45808,132520)]),((.P 409 11 [(408,1)] [((.L 2),3,204,408,[(204,408)]),((.L 17),1,392,25,[(24,25)])]),1,173875,308361,[(784,308361)])]),1,1730291,256,[(8,256)])]),1,645969578523,583453807327,[(4,16),(5314,583453807327)])]),1,400363313526854224,314168740169271829,[(17,131072),(19558,314168740169271829)])])
private theorem pc_9_ok : checkPC pc_9 = true := by rfl
private theorem case_9 : ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime 9 - (b - 1) ^ nthPrime 9) := by
  have hnp : nthPrime 9 = 23 := nthPrime_eq (by decide) (by decide)
  rw [hnp]
  refine ⟨6, by decide, ?_⟩
  have hp : pc_9.val.Prime := checkPC_sound pc_9 pc_9_ok
  have heq : 6 ^ 23 - (6 - 1) ^ 23 = pc_9.val := by rfl
  rw [heq]; exact hp

private def pc_10 : PC := (.P 68629840493971 2 [(15979,3038835007377),(8515,47910124472598),(32146,1)] [((.P 11269267733 2 [(2,4),(40883,5706338333),(24852,1)] [((.P 2817316933 2 [(42988,636792482),(55364,1)] [((.P 234776411 2 [(3582,84473144),(26458,1)] [((.L 71),1,108920526,53022107,[(50,46064338),(29910,53022107)]),((.P 1307 2 [(1306,1)] [((.P 653 2 [(652,1)] [((.P 163 2 [(162,1)] [((.L 3),4,19,104,[(54,104)])]),1,566,16,[(4,16)])]),1,436,4,[(2,4)])]),1,92850572,89679873,[(2,4),(48558,89679873)])]),1,263499972,4096,[(12,4096)])]),1,9766698702,16,[(4,16)])]),1,25637713281706,28890899574741,[(6090,28890899574741)])])
private theorem pc_10_ok : checkPC pc_10 = true := by rfl
private theorem case_10 : ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime 10 - (b - 1) ^ nthPrime 10) := by
  have hnp : nthPrime 10 = 29 := nthPrime_eq (by decide) (by decide)
  rw [hnp]
  refine ⟨3, by decide, ?_⟩
  have hp : pc_10.val.Prime := checkPC_sound pc_10 pc_10_ok
  have heq : 3 ^ 29 - (3 - 1) ^ 29 = pc_10.val := by rfl
  rw [heq]; exact hp

private def pc_11 : PC := (.P 2147483647 3 [(32767,208739080),(65534,1)] [((.P 151 3 [(150,1)] [((.L 5),2,138,59,[(30,59)])]),1,2069584139,556613938,[(217,529868730),(434,556613938)]),((.P 331 3 [(330,1)] [((.L 5),1,310,64,[(66,64)]),((.L 11),1,16,270,[(30,270)])]),1,411595504,272122089,[(98,1326400731),(65338,272122089)])])
private theorem pc_11_ok : checkPC pc_11 = true := by rfl
private theorem case_11 : ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime 11 - (b - 1) ^ nthPrime 11) := by
  have hnp : nthPrime 11 = 31 := nthPrime_eq (by decide) (by decide)
  rw [hnp]
  refine ⟨2, by decide, ?_⟩
  have hp : pc_11.val.Prime := checkPC_sound pc_11 pc_11_ok
  have heq : 2 ^ 31 - (2 - 1) ^ 31 = pc_11.val := by rfl
  rw [heq]; exact hp

private def pc_12 : PC := (.P 114867606414015793728780533209145917205659365404867510184121 2 [(18,262144),(19625,41245016972517360659982277632707299039155082548683194699635),(50369,82359765190558342962132380580476700878601863345325003219835),(37498,91902174268338868689794240236955883339359303855606299225102),(56168,45925942111790911490225901417556481810888500515419560954606),(42869,90190065139721441980194975805791562566656923705845421051622),(18537,67487177233014179560928656074332351941224293792450118508900),(3003,28450987541580333959866601270569001995017547397573776453095),(48244,65953548624188855517810435118681478942856466895552144168713),(21133,110944627666013956652488077355806477044543458891286002286719),(25655,1967082591248349285996701931773344449135522246899056482120),(2224,32511373981879844493176686769757153052305927917321058568095),(43192,1)] [((.P 400685247139061777065746508942224797 2 [(77,151115727451828646838272),(11086,261651382159908809137793014163621680),(54281,356981499769563460619850003054326496),(29517,375429666144029780568020909954571650),(29046,201676373502982598113028878521618482),(24254,146082918843906374963355602013312149),(40029,57579044026748554069895122765910116),(11676,1)] [((.P 818960405232022039484761 2 [(44395,384071244456940492404852),(61114,463411313346128822836696),(4181,473155906346712826089066),(38790,39932020476078643934585),(55640,1)] [((.P 17751259484401 2 [(4133,14666270098798),(2436,11196289985374),(4336,1)] [((.P 101 2 [(100,1)] [((.L 5),2,72,95,[(20,95)])]),1,4037264815246,12115421825526,[(40,1099511627776),(60369,3648915442175),(9776,12115421825526)]),((.P 109 3 [(108,1)] [((.L 3),3,51,63,[(36,63)])]),1,14040089780647,10558639638966,[(37,137438953472),(60147,16179255590989),(7856,10558639638966)]),((.P 2521 17 [(2520,1)] [((.L 2),3,1260,2520,[(1260,2520)]),((.L 3),2,1065,1845,[(840,1845)])]),1,6797602723666,4018131633992,[(1,2),(41906,5748720373396),(37488,4018131633992)])]),1,114361306378972556175933,585029500316119381619734,[(10,1024),(48609,474112998036329030944126),(28376,585029500316119381619734)])]),1,231253858273470292443834065978618751,260650437881065630234280427627924693,[(113,10384593717069655257060992658440192),(59959,161251833217627994359819021736041167),(51964,260650437881065630234280427627924693)])]),1,78804738798540480512518838374576268966748799262992949160219,21180517006194703270508185481064939036388815958901753189455,[(15540,28703623974974606940331734752086404174761718025857099951348),(55067,106891339625134041364648106344762575971811574956179775551633),(26749,53282325226927226280323430851651758721639534931326687534857),(31561,74153592166855513729470285122223769067014223914642828084942),(18968,21180517006194703270508185481064939036388815958901753189455)])])
private theorem pc_12_ok : checkPC pc_12 = true := by rfl
private theorem case_12 : ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime 12 - (b - 1) ^ nthPrime 12) := by
  have hnp : nthPrime 12 = 37 := nthPrime_eq (by decide) (by decide)
  rw [hnp]
  refine ⟨40, by decide, ?_⟩
  have hp : pc_12.val.Prime := checkPC_sound pc_12 pc_12_ok
  have heq : 40 ^ 37 - (40 - 1) ^ 37 = pc_12.val := by rfl
  rw [heq]; exact hp

private def pc_13 : PC := (.P 44487435359130133495783012898708551 2 [(8,256),(37222,43256006029428592315873407530182257),(24671,38200559550726636770625623386759404),(18250,15825351646859074332715635212784326),(58626,21565368927689293910003529443963488),(4329,3322481491709440555004785422627373),(50356,41801226188808049091319568621480244),(7238,1)] [((.P 37029774028471231409836573 2 [(30,1073741824),(41308,5202204986154948603614939),(4745,6759614990858868472897929),(55133,9547661298566388106538943),(47096,8990211592023640687471713),(21020,1)] [((.P 1130413 2 [(17,131072),(16300,1)] [((.P 94201 2 [(1,2),(28664,1)] [((.L 5),2,67017,39010,[(18840,39010)]),((.P 157 2 [(156,1)] [((.L 13),1,145,14,[(12,14)])]),1,32057,62977,[(600,62977)])]),1,134711,4096,[(12,4096)])]),1,10293081032455900840369687,33513222194110249127570701,[(1,2),(50842,3288753380127481806476510),(56850,5933072650516756324298127),(35489,10384770322160888731900873),(28172,33513222194110249127570701)]),((.P 8254814177 2 [(1,2),(60422,6312691451),(30688,1)] [((.P 1939571 2 [(29,1549316),(39026,1)] [((.P 193957 2 [(2,4),(62884,1)] [((.P 2309 2 [(2308,1)] [((.P 577 5 [(576,1)] [((.L 2),6,288,576,[(288,576)])]),1,154,16,[(4,16)])]),1,168541,49551,[(84,49551)])]),1,1048468,1024,[(10,1024)])]),1,731085449,1486222385,[(4256,1486222385)])]),1,5102913211459745895064947,27348710263724693752353169,[(15,32768),(61400,4441847619590500536183509),(63531,32299778351023538177258127),(58780,27348710263724693752353169)])]),1,34169233069510594246618811510153041,27980809633232934366177312032173725,[(18331,26850775159979210813270489936952126),(55934,27980809633232934366177312032173725)])])
private theorem pc_13_ok : checkPC pc_13 = true := by rfl
private theorem case_13 : ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime 13 - (b - 1) ^ nthPrime 13) := by
  have hnp : nthPrime 13 = 41 := nthPrime_eq (by decide) (by decide)
  rw [hnp]
  refine ⟨7, by decide, ?_⟩
  have hp : pc_13.val.Prime := checkPC_sound pc_13 pc_13_ok
  have heq : 7 ^ 41 - (7 - 1) ^ 41 = pc_13.val := by rfl
  rw [heq]; exact hp

private def pc_14 : PC := (.P 1136791005963704961126617632861 2 [(14,16384),(22827,326980542318017581796347944076),(31500,1023352665784299191624921909156),(25660,679944769787330986745099012284),(29078,126734451759676914442314618166),(55756,802355933241529926915096405381),(53340,1)] [((.P 94057 2 [(1,2),(28520,1)] [((.P 3919 2 [(3918,1)] [((.P 653 2 [(652,1)] [((.P 163 2 [(162,1)] [((.L 3),4,19,104,[(54,104)])]),1,566,16,[(4,16)])]),1,1804,64,[(6,64)])]),1,50369,35070,[(24,35070)])]),1,350767206729169864584051762734,298803645696642830138628352936,[(9,512),(65369,694981310692077793748961056804),(52895,126333398400483083843651289274),(32110,678379668003811838866196369607),(59482,103457333321541637593724252820),(24060,298803645696642830138628352936)]),((.P 62966605843 2 [(14,16384),(43290,6284220740),(10258,1)] [((.P 317 2 [(316,1)] [((.L 79),1,148,16,[(4,16)])]),1,6638246844,44088526274,[(3030,22095520804),(58746,44088526274)]),((.P 12413 2 [(12412,1)] [((.L 29),1,10094,10851,[(428,10851)]),((.P 107 2 [(106,1)] [((.L 53),1,36,4,[(2,4)])]),1,12056,2574,[(116,2574)])]),1,38487314152,23097162261,[(77,49448138368),(26362,23097162261)])]),1,324966959106668518603176961791,442583604144289554177591568094,[(64140,408431826468199616778945153944),(15464,430520554382512923229435676562),(22767,1071385415481179548579003290233),(12724,442583604144289554177591568094)])])
private theorem pc_14_ok : checkPC pc_14 = true := by rfl
private theorem case_14 : ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime 14 - (b - 1) ^ nthPrime 14) := by
  have hnp : nthPrime 14 = 43 := nthPrime_eq (by decide) (by decide)
  rw [hnp]
  refine ⟨5, by decide, ?_⟩
  have hp : pc_14.val.Prime := checkPC_sound pc_14 pc_14_ok
  have heq : 5 ^ 43 - (5 - 1) ^ 43 = pc_14.val := by rfl
  rw [heq]; exact hp

private def pc_15 : PC := (.P 22137406298265966315641393147750228275603823278911109 2 [(15147,12259269922988224203112546060692859385559761460982525),(1838,7429530817607666831282383972568500666680399012548870),(25993,3573309002196569476483877899710740290675002828240049),(27993,3658873823404932120821104914606771919337771210309831),(37649,15028727581427204067083847549697814195997340559387809),(57329,13205559053897545760037685225947218658970180225135948),(38237,5294037260405114545735885700084812828135015747693423),(13279,11509798569281020965797991249916290652862994394500034),(9622,13438289233005129830691341640105398050953724710168217),(47639,6429863269100614084002548000594857727454266365964930),(28292,1)] [((.P 12804709994238949 2 [(45,35184372088832),(32208,5866035392402248),(57000,732068319391898),(37860,1)] [((.P 17081965937 2 [(3,8),(64042,444820332),(7536,1)] [((.P 152517553 2 [(2327,63559950),(15280,1)] [((.L 37),2,34157027,130482346,[(62,54403403),(58864,130482346)]),((.P 211 2 [(210,1)] [((.L 5),1,2,107,[(42,107)]),((.L 7),1,36,171,[(30,171)])]),1,55726364,23638406,[(11,2048),(1936,23638406)])]),1,4674924212,10940583251,[(112,10940583251)])]),1,8740394095662285,10518431987587267,[(11,2048),(28708,10518431987587267)])]),1,4634064647498071424992706310770380984939753284484974,10824478170521754896043934767117996728495294773348457,[(332,18640497229740412618040848882704001658321258860011414),(63186,16294522169042857196378833370803371101144829808546880),(31286,6470591001808199658650975664402742650025802474574485),(21473,17181820172163159414277526266056036781231251000503005),(6620,5073503511772129886118691579787216052605882594672211),(11053,18695103968814424504316390423851735008648233540209196),(56677,6575566396960442917737604346706022160874346772151133),(37940,10824478170521754896043934767117996728495294773348457)]),((.P 774616482151934176723 2 [(41,2199023255552),(65014,341864528142966434478),(37484,91089969836214135835),(21695,97778533566949263164),(44498,1)] [((.P 2051719 2 [(31,1385574),(20102,1)] [((.P 341953 5 [(5,3125),(14272,1)] [((.L 2),6,170976,341952,[(2,25),(39904,341952)]),((.P 137 2 [(136,1)] [((.L 17),1,36,119,[(8,119)])]),1,204520,105976,[(2496,105976)])]),1,1042143,64,[(6,64)])]),1,649801578895167023580,24460169614194723165,[(1,2),(22368,546497600854393191154),(4700,539311333364760232093),(13854,24460169614194723165)]),((.P 11630501 5 [(177,2173161),(30628,1)] [((.L 5),3,5928320,9345999,[(35,7857641),(32340,9345999)]),((.P 3323 2 [(3322,1)] [((.P 151 3 [(150,1)] [((.L 5),2,138,59,[(30,59)])]),1,1340,678,[(22,678)])]),1,2348751,1353610,[(3500,1353610)])]),1,104447151773539833940,9446880643734686839,[(15507,495315678452020801308),(1550,724582765652408004744),(15850,9446880643734686839)])]),1,22083855008361516785345789520181179438450603928103122,19409847926615206025279864186330454255965481408142231,[(360,6956933762619289564450781228500934510995401653518672),(46652,10174815254514874563010213084249337080066248516486228),(18211,20251513837604389912466215499185380289884213650912135),(52763,13313745610931191915062285332729399429701576322277718),(19878,16266854515892327665360962778805606955710941870023447),(34210,16568854319176314588827833902554965040576392325356213),(4332,19409847926615206025279864186330454255965481408142231)])])
private theorem pc_15_ok : checkPC pc_15 = true := by rfl
private theorem case_15 : ∃ b : ℕ, 2 ≤ b ∧ Nat.Prime (b ^ nthPrime 15 - (b - 1) ^ nthPrime 15) := by
  have hnp : nthPrime 15 = 47 := nthPrime_eq (by decide) (by decide)
  rw [hnp]
  refine ⟨13, by decide, ?_⟩
  have hp : pc_15.val.Prime := checkPC_sound pc_15 pc_15_ok
  have heq : 13 ^ 47 - (13 - 1) ^ 47 = pc_15.val := by rfl
  rw [heq]; exact hp

theorem OMA.solution : OMA.R_oeis_a103794_R1.H1 := by
  intro n hn1 hn15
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
