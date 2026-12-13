import OMAReductions.R_OeisA218656_conjecture_3_R2

/-! Finite witness table for OeisA218656.conjecture_3.R2.H1. -/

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

private def pc_1 : PC := (.P 257 3 [(256,1)] [((.L 2),8,128,256,[(128,256)])])
private theorem pc_1_ok : checkPC pc_1 = true := by rfl
private theorem case_1 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 1 ∧ Nat.Prime (x ^ 8 + (2 * 1 + 1 - x) ^ 8) := by
  refine ⟨1, by omega, by omega, ?_⟩
  have heq : 1 ^ 8 + (2 * 1 + 1 - 1) ^ 8 = pc_1.val := by rfl
  rw [heq]; exact checkPC_sound pc_1 pc_1_ok

private def pc_2 : PC := (.P 65537 3 [(1,3),(0,1)] [((.L 2),16,32768,65536,[(32768,65536)])])
private theorem pc_2_ok : checkPC pc_2 = true := by rfl
private theorem case_2 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2 ∧ Nat.Prime (x ^ 8 + (2 * 2 + 1 - x) ^ 8) := by
  refine ⟨1, by omega, by omega, ?_⟩
  have heq : 1 ^ 8 + (2 * 2 + 1 - 1) ^ 8 = pc_2.val := by rfl
  rw [heq]; exact checkPC_sound pc_2 pc_2_ok

private def pc_5 : PC := (.P 2070241 7 [(31,775310),(38624,1)] [((.L 2),5,1035120,2070240,[(15,2039103),(52080,2070240)]),((.P 227 2 [(226,1)] [((.P 113 3 [(112,1)] [((.L 2),4,56,112,[(56,112)])]),1,76,4,[(2,4)])]),1,74947,901828,[(9120,901828)])])
private theorem pc_5_ok : checkPC pc_5 = true := by rfl
private theorem case_5 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 5 ∧ Nat.Prime (x ^ 8 + (2 * 5 + 1 - x) ^ 8) := by
  refine ⟨5, by omega, by omega, ?_⟩
  have heq : 5 ^ 8 + (2 * 5 + 1 - 5) ^ 8 = pc_5.val := by rfl
  rw [heq]; exact checkPC_sound pc_5 pc_5_ok

private def pc_6 : PC := (.P 100006561 2 [(1525,859322),(64160,1)] [((.L 37),1,42325880,41048690,[(41,78992284),(15904,41048690)]),((.P 1877 2 [(1876,1)] [((.L 67),1,869,55,[(28,55)])]),1,23837739,32469963,[(53280,32469963)])])
private theorem pc_6_ok : checkPC pc_6 = true := by rfl
private theorem case_6 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 6 ∧ Nat.Prime (x ^ 8 + (2 * 6 + 1 - x) ^ 8) := by
  refine ⟨3, by omega, by omega, ?_⟩
  have heq : 3 ^ 8 + (2 * 6 + 1 - 3) ^ 8 = pc_6.val := by rfl
  rw [heq]; exact checkPC_sound pc_6 pc_6_ok

private def pc_7 : PC := (.P 815730977 2 [(12447,234396642),(4384,1)] [((.P 111317 2 [(1,2),(45780,1)] [((.P 1637 2 [(1636,1)] [((.P 409 11 [(408,1)] [((.L 2),3,204,408,[(204,408)]),((.L 17),1,392,25,[(24,25)])]),1,764,16,[(4,16)])]),1,9675,68425,[(68,68425)])]),1,795181158,351892772,[(7328,351892772)])])
private theorem pc_7_ok : checkPC pc_7 = true := by rfl
private theorem case_7 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 7 ∧ Nat.Prime (x ^ 8 + (2 * 7 + 1 - x) ^ 8) := by
  refine ⟨2, by omega, by omega, ?_⟩
  have heq : 2 ^ 8 + (2 * 7 + 1 - 2) ^ 8 = pc_7.val := by rfl
  rw [heq]; exact checkPC_sound pc_7 pc_7_ok

private def pc_8 : PC := (.P 1475795617 2 [(22518,1303284836),(55968,1)] [((.L 37),1,582160545,1029968999,[(608,956938606),(40480,1029968999)]),((.P 14327 2 [(14326,1)] [((.L 19),1,12323,4026,[(754,4026)]),((.L 29),1,12779,12986,[(494,12986)])]),1,412377995,1388559336,[(1,2),(37472,1388559336)])])
private theorem pc_8_ok : checkPC pc_8 = true := by rfl
private theorem case_8 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 8 ∧ Nat.Prime (x ^ 8 + (2 * 8 + 1 - x) ^ 8) := by
  refine ⟨3, by omega, by omega, ?_⟩
  have heq : 3 ^ 8 + (2 * 8 + 1 - 3) ^ 8 = pc_8.val := by rfl
  rw [heq]; exact checkPC_sound pc_8 pc_8_ok

private def pc_9 : PC := (.P 435746497 2 [(6648,429976373),(63168,1)] [((.P 42821 2 [(42820,1)] [((.P 2141 2 [(2140,1)] [((.P 107 2 [(106,1)] [((.L 53),1,36,4,[(2,4)])]),1,1771,1627,[(20,1627)])]),1,22105,20872,[(20,20872)])]),1,334949711,152544605,[(10176,152544605)])])
private theorem pc_9_ok : checkPC pc_9 = true := by rfl
private theorem case_9 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 9 ∧ Nat.Prime (x ^ 8 + (2 * 9 + 1 - x) ^ 8) := by
  refine ⟨7, by omega, by omega, ?_⟩
  have heq : 7 ^ 8 + (2 * 9 + 1 - 7) ^ 8 = pc_9.val := by rfl
  rw [heq]; exact checkPC_sound pc_9 pc_9_ok

private def pc_10 : PC := (.P 6975822977 2 [(1,2),(40906,681400142),(40064,1)] [((.P 619 2 [(618,1)] [((.P 103 2 [(102,1)] [((.L 17),1,18,64,[(6,64)])]),1,226,64,[(6,64)])]),1,1380677813,2548873798,[(171,4186386565),(62848,2548873798)]),((.P 5179 2 [(5178,1)] [((.P 863 2 [(862,1)] [((.P 431 2 [(430,1)] [((.L 43),1,257,162,[(10,162)])]),1,288,4,[(2,4)])]),1,2384,64,[(6,64)])]),1,5149710383,2546706626,[(20,1048576),(36224,2546706626)])])
private theorem pc_10_ok : checkPC pc_10 = true := by rfl
private theorem case_10 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 10 ∧ Nat.Prime (x ^ 8 + (2 * 10 + 1 - x) ^ 8) := by
  refine ⟨4, by omega, by omega, ?_⟩
  have heq : 4 ^ 8 + (2 * 10 + 1 - 4) ^ 8 = pc_10.val := by rfl
  rw [heq]; exact checkPC_sound pc_10 pc_10_ok

private def pc_11 : PC := (.P 37822859617 2 [(8,256),(52843,36860893049),(2400,1)] [((.P 248887 3 [(3,27),(52278,1)] [((.L 3),3,106486,178314,[(1,3),(17426,178314)]),((.P 419 2 [(418,1)] [((.L 11),1,190,334,[(38,334)]),((.L 19),1,89,114,[(22,114)])]),1,211917,235040,[(594,235040)])]),1,20457127382,33194506325,[(2,4),(20896,33194506325)])])
private theorem pc_11_ok : checkPC pc_11 = true := by rfl
private theorem case_11 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 11 ∧ Nat.Prime (x ^ 8 + (2 * 11 + 1 - x) ^ 8) := by
  refine ⟨2, by omega, by omega, ?_⟩
  have heq : 2 ^ 8 + (2 * 11 + 1 - 2) ^ 8 = pc_11.val := by rfl
  rw [heq]; exact checkPC_sound pc_11 pc_11_ok

private def pc_12 : PC := (.P 54875880097 2 [(12,4096),(50907,29466391592),(31392,1)] [((.P 1193369 2 [(18,262144),(13720,1)] [((.L 71),1,179500,616770,[(16808,616770)]),((.P 191 2 [(190,1)] [((.L 19),1,59,69,[(10,69)])]),1,980010,983243,[(6248,983243)])]),1,50074908569,45210496103,[(45984,45210496103)])])
private theorem pc_12_ok : checkPC pc_12 = true := by rfl
private theorem case_12 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 12 ∧ Nat.Prime (x ^ 8 + (2 * 12 + 1 - x) ^ 8) := by
  refine ⟨3, by omega, by omega, ?_⟩
  have heq : 3 ^ 8 + (2 * 12 + 1 - 3) ^ 8 = pc_12.val := by rfl
  rw [heq]; exact checkPC_sound pc_12 pc_12_ok

private def pc_13 : PC := (.P 54876264161 2 [(12,4096),(50913,9913682023),(22240,1)] [((.P 342976651 2 [(5233,229009564),(26762,1)] [((.P 2286511 2 [(34,1312041),(58286,1)] [((.P 199 2 [(198,1)] [((.L 3),2,163,106,[(66,106)]),((.L 11),1,136,61,[(18,61)])]),1,1501219,1318309,[(11490,1318309)]),((.P 383 2 [(382,1)] [((.P 191 2 [(190,1)] [((.L 19),1,59,69,[(10,69)])]),1,128,4,[(2,4)])]),1,368061,891139,[(5970,891139)])]),1,202079434,174478817,[(150,174478817)])]),1,8877374311,19046810055,[(160,19046810055)])])
private theorem pc_13_ok : checkPC pc_13 = true := by rfl
private theorem case_13 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 13 ∧ Nat.Prime (x ^ 8 + (2 * 13 + 1 - x) ^ 8) := by
  refine ⟨5, by omega, by omega, ?_⟩
  have heq : 5 ^ 8 + (2 * 13 + 1 - 5) ^ 8 = pc_13.val := by rfl
  rw [heq]; exact checkPC_sound pc_13 pc_13_ok

private def pc_14 : PC := (.P 37839636577 2 [(8,256),(53099,37658947870),(2144,1)] [((.P 18769661 2 [(286,8900229),(26364,1)] [((.P 10313 2 [(10312,1)] [((.P 1289 3 [(1288,1)] [((.L 2),3,644,1288,[(644,1288)]),((.L 23),1,995,1233,[(56,1233)])]),1,3559,256,[(8,256)])]),1,11447088,9082163,[(1820,9082163)])]),1,25029189909,20422236387,[(2016,20422236387)])])
private theorem pc_14_ok : checkPC pc_14 = true := by rfl
private theorem case_14 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 14 ∧ Nat.Prime (x ^ 8 + (2 * 14 + 1 - x) ^ 8) := by
  refine ⟨8, by omega, by omega, ?_⟩
  have heq : 8 ^ 8 + (2 * 14 + 1 - 8) ^ 8 = pc_14.val := by rfl
  rw [heq]; exact checkPC_sound pc_14 pc_14_ok

private def pc_15 : PC := (.P 377802004897 2 [(87,6868870699),(63169,150866319342),(6560,1)] [((.P 983 2 [(982,1)] [((.P 491 2 [(490,1)] [((.L 7),2,448,138,[(70,138)])]),1,328,4,[(2,4)])]),1,266330100907,67242993119,[(5864,154693397110),(32608,67242993119)]),((.P 444833 2 [(6,64),(51616,1)] [((.P 13901 2 [(13900,1)] [((.P 139 2 [(138,1)] [((.L 23),1,64,64,[(6,64)])]),1,436,5453,[(100,5453)])]),1,349233,104681,[(32,104681)])]),1,276343403727,69512042395,[(12,4096),(62880,69512042395)])])
private theorem pc_15_ok : checkPC pc_15 = true := by rfl
private theorem case_15 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 15 ∧ Nat.Prime (x ^ 8 + (2 * 15 + 1 - x) ^ 8) := by
  refine ⟨3, by omega, by omega, ?_⟩
  have heq : 3 ^ 8 + (2 * 15 + 1 - 3) ^ 8 = pc_15.val := by rfl
  rw [heq]; exact checkPC_sound pc_15 pc_15_ok

private def pc_16 : PC := (.P 152604667841 2 [(35,34359738368),(34802,31993148357),(28608,1)] [((.P 476889587 2 [(7276,263313385),(49650,1)] [((.P 675481 2 [(10,1024),(20120,1)] [((.L 13),1,128018,199414,[(51960,199414)]),((.P 433 3 [(432,1)] [((.L 3),3,222,198,[(144,198)])]),1,277682,148254,[(1560,148254)])]),1,308168236,372774995,[(706,372774995)])]),1,8651562739,120460117011,[(320,120460117011)])])
private theorem pc_16_ok : checkPC pc_16 = true := by rfl
private theorem case_16 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 16 ∧ Nat.Prime (x ^ 8 + (2 * 16 + 1 - x) ^ 8) := by
  refine ⟨8, by omega, by omega, ?_⟩
  have heq : 8 ^ 8 + (2 * 16 + 1 - 8) ^ 8 = pc_16.val := by rfl
  rw [heq]; exact checkPC_sound pc_16 pc_16_ok

private def pc_17 : PC := (.P 110289673057 2 [(25,33554432),(44486,7160842251),(56160,1)] [((.P 10736923 2 [(163,10162795),(54554,1)] [((.P 255641 2 [(3,8),(59032,1)] [((.L 11),1,216215,82433,[(23240,82433)]),((.L 83),1,93219,185015,[(3080,185015)])]),1,3626076,9585690,[(42,9585690)])]),1,89999078149,97990641614,[(10272,97990641614)])])
private theorem pc_17_ok : checkPC pc_17 = true := by rfl
private theorem case_17 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 17 ∧ Nat.Prime (x ^ 8 + (2 * 17 + 1 - x) ^ 8) := by
  refine ⟨11, by omega, by omega, ?_⟩
  have heq : 11 ^ 8 + (2 * 17 + 1 - 11) ^ 8 = pc_17.val := by rfl
  rw [heq]; exact checkPC_sound pc_17 pc_17_ok

private def pc_18 : PC := (.P 282529536481 2 [(65,79561753267),(51218,192284676722),(39392,1)] [((.P 11527 2 [(11526,1)] [((.P 113 3 [(112,1)] [((.L 2),4,56,112,[(56,112)])]),1,10081,4218,[(102,4218)])]),1,269520321161,155623010900,[(373,234577594577),(65312,155623010900)]),((.P 17021 2 [(17020,1)] [((.L 23),1,16062,3391,[(740,3391)]),((.L 37),1,4600,11912,[(460,11912)])]),1,117479673095,7844684354,[(253,271279189966),(18272,7844684354)])])
private theorem pc_18_ok : checkPC pc_18 = true := by rfl
private theorem case_18 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 18 ∧ Nat.Prime (x ^ 8 + (2 * 18 + 1 - x) ^ 8) := by
  refine ⟨10, by omega, by omega, ?_⟩
  have heq : 10 ^ 8 + (2 * 18 + 1 - 10) ^ 8 = pc_18.val := by rfl
  rw [heq]; exact checkPC_sound pc_18 pc_18_ok

private def pc_19 : PC := (.P 500346412961 2 [(116,368639771221),(32504,218178738719),(24480,1)] [((.P 11625149 2 [(177,7972590),(25276,1)] [((.P 1093 2 [(1092,1)] [((.L 7),1,410,9,[(156,9)]),((.L 13),1,538,901,[(84,901)])]),1,8183176,6545555,[(10636,6545555)]),((.P 2659 2 [(2658,1)] [((.P 443 2 [(442,1)] [((.L 13),1,430,35,[(34,35)]),((.L 17),1,69,123,[(26,123)])]),1,1224,64,[(6,64)])]),1,180192,8326803,[(4372,8326803)])]),1,72786200819,101710958806,[(43040,101710958806)])])
private theorem pc_19_ok : checkPC pc_19 = true := by rfl
private theorem case_19 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 19 ∧ Nat.Prime (x ^ 8 + (2 * 19 + 1 - x) ^ 8) := by
  refine ⟨10, by omega, by omega, ?_⟩
  have heq : 10 ^ 8 + (2 * 19 + 1 - 10) ^ 8 = pc_19.val := by rfl
  rw [heq]; exact checkPC_sound pc_19 pc_19_ok

private def pc_20 : PC := (.P 117051071617 2 [(27,134217728),(16585,92967133635),(40064,1)] [((.P 541 2 [(540,1)] [((.L 3),3,317,129,[(180,129)])]),1,42738643974,38542947361,[(3301,93106624360),(26240,38542947361)]),((.P 641 3 [(640,1)] [((.L 2),7,320,640,[(320,640)])]),1,1182490999,15173563014,[(2786,60208350571),(23680,15173563014)])])
private theorem pc_20_ok : checkPC pc_20 = true := by rfl
private theorem case_20 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 20 ∧ Nat.Prime (x ^ 8 + (2 * 20 + 1 - x) ^ 8) := by
  refine ⟨17, by omega, by omega, ?_⟩
  have heq : 17 ^ 8 + (2 * 20 + 1 - 17) ^ 8 = pc_20.val := by rfl
  rw [heq]; exact checkPC_sound pc_20 pc_20_ok

private def pc_21 : PC := (.P 3512481133537 2 [(817,2341261366769),(53296,1284986708147),(46048,1)] [((.P 329624731 2 [(5029,141702192),(44186,1)] [((.L 17),2,48489701,237947562,[(295,189836964),(56570,237947562)]),((.L 23),1,36566556,27405664,[(218,268049730),(44662,27405664)]),((.L 29),1,79357429,300275301,[(173,274815986),(28642,300275301)])]),1,2837732171610,1735230933931,[(10656,1735230933931)])])
private theorem pc_21_ok : checkPC pc_21 = true := by rfl
private theorem case_21 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 21 ∧ Nat.Prime (x ^ 8 + (2 * 21 + 1 - x) ^ 8) := by
  refine ⟨6, by omega, by omega, ?_⟩
  have heq : 6 ^ 8 + (2 * 21 + 1 - 6) ^ 8 = pc_21.val := by rfl
  rw [heq]; exact checkPC_sound pc_21 pc_21_ok

private def pc_22 : PC := (.P 1786008263777 2 [(415,1764864674501),(54883,982842817963),(23648,1)] [((.P 44491 2 [(44490,1)] [((.P 1483 2 [(1482,1)] [((.L 13),1,882,191,[(114,191)]),((.L 19),1,1199,1437,[(78,1437)])]),1,42239,40521,[(30,40521)])]),1,1146220199587,255938476290,[(612,1571810138891),(35104,255938476290)]),((.P 114043 2 [(1,2),(48506,1)] [((.L 83),1,103794,109059,[(1374,109059)]),((.P 229 2 [(228,1)] [((.L 19),1,212,203,[(12,203)])]),1,99559,62416,[(498,62416)])]),1,1302851208059,1334650943560,[(238,1413500735298),(63264,1334650943560)])])
private theorem pc_22_ok : checkPC pc_22 = true := by rfl
private theorem case_22 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 22 ∧ Nat.Prime (x ^ 8 + (2 * 22 + 1 - x) ^ 8) := by
  refine ⟨11, by omega, by omega, ?_⟩
  have heq : 11 ^ 8 + (2 * 22 + 1 - 11) ^ 8 = pc_22.val := by rfl
  rw [heq]; exact checkPC_sound pc_22 pc_22_ok

private def pc_23 : PC := (.P 6553605764801 2 [(1525,6409907738826),(57687,5132614058913),(63168,1)] [((.P 2597339 2 [(39,443809),(41434,1)] [((.P 68351 2 [(1,2),(2814,1)] [((.P 1367 2 [(1366,1)] [((.P 683 3 [(682,1)] [((.L 31),1,152,347,[(22,347)])]),1,456,4,[(2,4)])]),1,5644,57271,[(50,57271)])]),1,2001049,1520574,[(38,1520574)])]),1,2230972191615,2909852417026,[(38,274877906944),(32832,2909852417026)])])
private theorem pc_23_ok : checkPC pc_23 = true := by rfl
private theorem case_23 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 23 ∧ Nat.Prime (x ^ 8 + (2 * 23 + 1 - x) ^ 8) := by
  refine ⟨7, by omega, by omega, ?_⟩
  have heq : 7 ^ 8 + (2 * 23 + 1 - 7) ^ 8 = pc_23.val := by rfl
  rw [heq]; exact checkPC_sound pc_23 pc_23_ok

private def pc_24 : PC := (.P 14048224015841 2 [(3270,7603907795960),(56166,8551246661318),(62944,1)] [((.P 21295513 2 [(324,8313451),(61848,1)] [((.L 29),1,15554820,9594994,[(11,2048),(13432,9594994)]),((.L 31),1,18182993,15915717,[(10,1024),(31592,15915717)]),((.L 47),1,11811048,8524877,[(6,64),(59880,8524877)])]),1,516957468684,4997896237896,[(10,1024),(4320,4997896237896)])])
private theorem pc_24_ok : checkPC pc_24 = true := by rfl
private theorem case_24 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 24 ∧ Nat.Prime (x ^ 8 + (2 * 24 + 1 - x) ^ 8) := by
  refine ⟨5, by omega, by omega, ?_⟩
  have heq : 5 ^ 8 + (2 * 24 + 1 - 5) ^ 8 = pc_24.val := by rfl
  rw [heq]; exact checkPC_sound pc_24 pc_24_ok

private def pc_25 : PC := (.P 7985025229121 2 [(1859,6025141070634),(10391,3220198069912),(41280,1)] [((.P 62227441 2 [(949,12557196),(33776,1)] [((.L 3),6,22899023,55757811,[(316,60245829),(33104,55757811)]),((.L 97),1,52358747,39070745,[(9,512),(51696,39070745)])]),1,532258974391,6055892709861,[(1,2),(62784,6055892709861)])])
private theorem pc_25_ok : checkPC pc_25 = true := by rfl
private theorem case_25 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 25 ∧ Nat.Prime (x ^ 8 + (2 * 25 + 1 - x) ^ 8) := by
  refine ⟨10, by omega, by omega, ?_⟩
  have heq : 10 ^ 8 + (2 * 25 + 1 - 10) ^ 8 = pc_25.val := by rfl
  rw [heq]; exact checkPC_sound pc_25 pc_25_ok

private def pc_26 : PC := (.P 28179280819681 2 [(6561,13943316672546),(5,3060400505130),(62944,1)] [((.P 58706835041 2 [(13,8192),(43827,53770677787),(13920,1)] [((.P 588953 2 [(8,256),(64664,1)] [((.P 809 2 [(808,1)] [((.P 101 2 [(100,1)] [((.L 5),2,72,95,[(20,95)])]),1,717,256,[(8,256)])]),1,54953,523460,[(728,523460)])]),1,20557090168,34131882500,[(1,2),(34144,34131882500)])]),1,3875371776454,4493863095176,[(480,4493863095176)])])
private theorem pc_26_ok : checkPC pc_26 = true := by rfl
private theorem case_26 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 26 ∧ Nat.Prime (x ^ 8 + (2 * 26 + 1 - x) ^ 8) := by
  refine ⟨5, by omega, by omega, ?_⟩
  have heq : 5 ^ 8 + (2 * 26 + 1 - 5) ^ 8 = pc_26.val := by rfl
  rw [heq]; exact checkPC_sound pc_26 pc_26_ok

private def pc_28 : PC := (.P 83733937890881 2 [(19495,55879656440346),(54175,17024517196463),(42560,1)] [((.P 12377 2 [(12376,1)] [((.L 13),1,6991,803,[(952,803)]),((.L 17),1,7959,9753,[(728,9753)])]),1,54695847343137,70850239281245,[(1,2),(37694,19323907541642),(4160,70850239281245)]),((.P 78593 2 [(1,2),(13056,1)] [((.P 307 5 [(306,1)] [((.L 3),2,210,289,[(102,289)]),((.L 17),1,142,81,[(18,81)])]),1,51863,55710,[(256,55710)])]),1,44360263791676,51734782702053,[(16256,75040107544111),(58944,51734782702053)])])
private theorem pc_28_ok : checkPC pc_28 = true := by rfl
private theorem case_28 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 28 ∧ Nat.Prime (x ^ 8 + (2 * 28 + 1 - x) ^ 8) := by
  refine ⟨2, by omega, by omega, ?_⟩
  have heq : 2 ^ 8 + (2 * 28 + 1 - 2) ^ 8 = pc_28.val := by rfl
  rw [heq]; exact checkPC_sound pc_28 pc_28_ok

private def pc_29 : PC := (.P 28179494787937 2 [(6561,17239956242255),(3270,16227877063479),(56160,1)] [((.P 1639868179 2 [(25022,1529603407),(26386,1)] [((.P 95131 3 [(1,3),(29594,1)] [((.L 3),2,53715,29115,[(31710,29115)]),((.P 151 3 [(150,1)] [((.L 5),2,138,59,[(30,59)])]),1,67668,2741,[(630,2741)])]),1,631233730,1357696839,[(17238,1357696839)])]),1,22557212416012,21016301260186,[(17184,21016301260186)])])
private theorem pc_29_ok : checkPC pc_29 = true := by rfl
private theorem case_29 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 29 ∧ Nat.Prime (x ^ 8 + (2 * 29 + 1 - x) ^ 8) := by
  refine ⟨11, by omega, by omega, ?_⟩
  have heq : 11 ^ 8 + (2 * 29 + 1 - 11) ^ 8 = pc_29.val := by rfl
  rw [heq]; exact checkPC_sound pc_29 pc_29_ok

private def pc_30 : PC := (.P 128063081724577 2 [(29817,118392933543788),(638,50479412213116),(47776,1)] [((.P 3461 2 [(3460,1)] [((.P 173 2 [(172,1)] [((.L 43),1,150,16,[(4,16)])]),1,2083,3354,[(20,3354)])]),1,7393397196274,34296160643959,[(8,256),(40314,17047624237595),(544,34296160643959)]),((.P 168533 2 [(2,4),(37460,1)] [((.P 463 2 [(462,1)] [((.L 7),1,186,118,[(66,118)]),((.L 11),1,174,158,[(42,158)])]),1,123108,43955,[(364,43955)])]),1,107032229257829,101394906710197,[(11594,32641698078813),(45088,101394906710197)])])
private theorem pc_30_ok : checkPC pc_30 = true := by rfl
private theorem case_30 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 30 ∧ Nat.Prime (x ^ 8 + (2 * 30 + 1 - x) ^ 8) := by
  refine ⟨3, by omega, by omega, ?_⟩
  have heq : 3 ^ 8 + (2 * 30 + 1 - 3) ^ 8 = pc_30.val := by rfl
  rw [heq]; exact checkPC_sound pc_30 pc_30_ok

private def pc_31 : PC := (.P 146830437669857 2 [(34186,80012173730947),(40980,67762341320937),(23520,1)] [((.P 173535463 2 [(2647,11487961),(61670,1)] [((.P 181903 2 [(2,4),(50830,1)] [((.L 61),1,42103,51224,[(2982,51224)]),((.L 71),1,26822,40075,[(2562,40075)])]),1,867485,108737702,[(954,108737702)])]),1,101386265359222,117187747254440,[(12,4096),(59680,117187747254440)])])
private theorem pc_31_ok : checkPC pc_31 = true := by rfl
private theorem case_31 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 31 ∧ Nat.Prime (x ^ 8 + (2 * 31 + 1 - x) ^ 8) := by
  refine ⟨4, by omega, by omega, ?_⟩
  have heq : 4 ^ 8 + (2 * 31 + 1 - 4) ^ 8 = pc_31.val := by rfl
  rw [heq]; exact checkPC_sound pc_31 pc_31_ok

private def pc_32 : PC := (.P 128063087482817 2 [(29817,106010385189102),(726,111027691114053),(38848,1)] [((.P 19811740019 2 [(4,16),(40159,11763626117),(10610,1)] [((.P 1415124287 2 [(21593,137583175),(5438,1)] [((.P 10560629 2 [(161,7013842),(9332,1)] [((.P 4723 2 [(4722,1)] [((.P 787 2 [(786,1)] [((.P 131 2 [(130,1)] [((.L 13),1,110,107,[(10,107)])]),1,25,64,[(6,64)])]),1,2399,64,[(6,64)])]),1,514216,8555590,[(2236,8555590)])]),1,850976947,371543037,[(134,371543037)])]),1,4057156062,16384,[(14,16384)])]),1,43583345025922,96416484507014,[(6464,96416484507014)])])
private theorem pc_32_ok : checkPC pc_32 = true := by rfl
private theorem case_32 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 32 ∧ Nat.Prime (x ^ 8 + (2 * 32 + 1 - x) ^ 8) := by
  refine ⟨7, by omega, by omega, ?_⟩
  have heq : 7 ^ 8 + (2 * 32 + 1 - 7) ^ 8 = pc_32.val := by rfl
  rw [heq]; exact checkPC_sound pc_32 pc_32_ok

private def pc_33 : PC := (.P 191707314676897 2 [(44635,16286359713426),(22116,61144330494690),(25760,1)] [((.P 2741 2 [(2740,1)] [((.P 137 2 [(136,1)] [((.L 17),1,36,119,[(8,119)])]),1,654,1514,[(20,1514)])]),1,165853280835356,151106543043154,[(16,65536),(18633,78671891120147),(38432,151106543043154)]),((.P 11789 2 [(11788,1)] [((.P 421 2 [(420,1)] [((.L 5),1,368,279,[(84,279)]),((.L 7),1,170,370,[(60,370)])]),1,9274,11715,[(28,11715)])]),1,106630336320478,48215612025194,[(3,8),(51523,139907373613686),(28448,48215612025194)])])
private theorem pc_33_ok : checkPC pc_33 = true := by rfl
private theorem case_33 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 33 ∧ Nat.Prime (x ^ 8 + (2 * 33 + 1 - x) ^ 8) := by
  refine ⟨6, by omega, by omega, ?_⟩
  have heq : 6 ^ 8 + (2 * 33 + 1 - 6) ^ 8 = pc_33.val := by rfl
  rw [heq]; exact checkPC_sound pc_33 pc_33_ok

private def pc_34 : PC := (.P 128063296076897 2 [(29817,114207991051977),(3909,35108865969946),(31840,1)] [((.P 34337 3 [(34336,1)] [((.L 2),5,17168,34336,[(17168,34336)]),((.L 37),1,29934,7511,[(928,7511)])]),1,23887383785587,42662109179950,[(56909,18984890814570),(12384,42662109179950)]),((.P 46049 2 [(46048,1)] [((.P 1439 2 [(1438,1)] [((.P 719 2 [(718,1)] [((.P 359 2 [(358,1)] [((.P 179 2 [(178,1)] [((.L 89),1,60,4,[(2,4)])]),1,120,4,[(2,4)])]),1,240,4,[(2,4)])]),1,480,4,[(2,4)])]),1,18008,23115,[(32,23115)])]),1,84342481865153,76901566620416,[(42435,110111306544694),(2144,76901566620416)])])
private theorem pc_34_ok : checkPC pc_34 = true := by rfl
private theorem case_34 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 34 ∧ Nat.Prime (x ^ 8 + (2 * 34 + 1 - x) ^ 8) := by
  refine ⟨11, by omega, by omega, ?_⟩
  have heq : 11 ^ 8 + (2 * 34 + 1 - 11) ^ 8 = pc_34.val := by rfl
  rw [heq]; exact checkPC_sound pc_34 pc_34_ok

private def pc_35 : PC := (.P 513798374428897 2 [(1,2),(54092,283190470011330),(408,411306552546719),(4320,1)] [((.P 61678937 2 [(941,17329661),(9560,1)] [((.P 700897 2 [(10,1024),(45536,1)] [((.L 7),2,287696,560646,[(1,2),(34592,560646)]),((.P 149 2 [(148,1)] [((.L 37),1,10,16,[(4,16)])]),1,559102,514264,[(4704,514264)])]),1,24839820,50467312,[(88,50467312)])]),1,217529634423202,469470705011532,[(127,276442026262266),(7136,469470705011532)])])
private theorem pc_35_ok : checkPC pc_35 = true := by rfl
private theorem case_35 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 35 ∧ Nat.Prime (x ^ 8 + (2 * 35 + 1 - x) ^ 8) := by
  refine ⟨2, by omega, by omega, ?_⟩
  have heq : 2 ^ 8 + (2 * 35 + 1 - 2) ^ 8 = pc_35.val := by rfl
  rw [heq]; exact checkPC_sound pc_35 pc_35_ok

private def pc_38 : PC := (.P 645753532925377 2 [(2,4),(19279,265882650786415),(13809,200187532954099),(17856,1)] [((.P 59005257029 2 [(13,8192),(48380,23698969803),(50500,1)] [((.P 1427 2 [(1426,1)] [((.L 23),1,1014,965,[(62,965)]),((.L 31),1,810,489,[(46,489)])]),1,12617635428,10622138592,[(630,862583309),(61484,10622138592)]),((.P 2399 2 [(2398,1)] [((.P 109 3 [(108,1)] [((.L 3),3,51,63,[(36,63)])]),1,296,852,[(22,852)])]),1,17687396134,26372819703,[(375,4852787855),(19772,26372819703)])]),1,525165056500687,177352178749746,[(10944,177352178749746)])])
private theorem pc_38_ok : checkPC pc_38 = true := by rfl
private theorem case_38 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 38 ∧ Nat.Prime (x ^ 8 + (2 * 38 + 1 - x) ^ 8) := by
  refine ⟨6, by omega, by omega, ?_⟩
  have heq : 6 ^ 8 + (2 * 38 + 1 - 6) ^ 8 = pc_38.val := by rfl
  rw [heq]; exact checkPC_sound pc_38 pc_38_ok

private def pc_39 : PC := (.P 1235736291547937 2 [(4,16),(25573,1106895596881224),(18097,1028076688038761),(39712,1)] [((.P 372457433 2 [(5683,355668319),(16344,1)] [((.P 164513 2 [(2,4),(33440,1)] [((.L 53),1,100785,159271,[(3104,159271)]),((.L 97),1,54615,48025,[(1696,48025)])]),1,17138160,292547892,[(2264,292547892)])]),1,1141225374913771,786701735984635,[(50,1125899906842624),(40992,786701735984635)])])
private theorem pc_39_ok : checkPC pc_39 = true := by rfl
private theorem case_39 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 39 ∧ Nat.Prime (x ^ 8 + (2 * 39 + 1 - x) ^ 8) := by
  refine ⟨2, by omega, by omega, ?_⟩
  have heq : 2 ^ 8 + (2 * 39 + 1 - 2) ^ 8 = pc_39.val := by rfl
  rw [heq]; exact checkPC_sound pc_39 pc_39_ok

private def pc_40 : PC := (.P 281481952468097 2 [(1,2),(1,276457228661671),(40905,157990140536569),(40064,1)] [((.P 9661 2 [(9660,1)] [((.L 7),1,2986,8274,[(1380,8274)]),((.L 23),1,1303,4420,[(420,4420)])]),1,218238902899677,170116557773693,[(6,64),(51362,31209296037256),(38528,170116557773693)]),((.P 704719 3 [(10,59049),(49358,1)] [((.L 7),2,401636,322839,[(1,3),(35138,322839)]),((.L 47),1,198747,247924,[(14994,247924)])]),1,214389248797873,223297014944698,[(6094,170608351924491),(48000,223297014944698)])])
private theorem pc_40_ok : checkPC pc_40 = true := by rfl
private theorem case_40 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 40 ∧ Nat.Prime (x ^ 8 + (2 * 40 + 1 - x) ^ 8) := by
  refine ⟨17, by omega, by omega, ?_⟩
  have heq : 17 ^ 8 + (2 * 40 + 1 - 17) ^ 8 = pc_40.val := by rfl
  rw [heq]; exact checkPC_sound pc_40 pc_40_ok

private def pc_41 : PC := (.P 645753961227457 2 [(2,4),(19279,623832224157580),(20344,81160924141607),(42176,1)] [((.P 844838453 2 [(12891,150278519),(13876,1)] [((.P 211209613 2 [(3222,147243089),(52620,1)] [((.P 128473 2 [(1,2),(62936,1)] [((.L 53),1,74457,48352,[(2424,48352)]),((.P 101 2 [(100,1)] [((.L 5),2,72,95,[(20,95)])]),1,83792,31854,[(1272,31854)])]),1,100859917,24124039,[(1644,24124039)])]),1,732193326,16,[(4,16)])]),1,380893928509933,557067724954069,[(11,2048),(43456,557067724954069)])])
private theorem pc_41_ok : checkPC pc_41 = true := by rfl
private theorem case_41 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 41 ∧ Nat.Prime (x ^ 8 + (2 * 41 + 1 - x) ^ 8) := by
  refine ⟨12, by omega, by omega, ?_⟩
  have heq : 12 ^ 8 + (2 * 41 + 1 - 12) ^ 8 = pc_41.val := by rfl
  rw [heq]; exact checkPC_sound pc_41 pc_41_ok

private def pc_42 : PC := (.P 1517108811586177 2 [(5,32),(25549,493036178683722),(27596,552942797936939),(55936,1)] [((.P 323651 2 [(4,16),(61506,1)] [((.P 6473 2 [(6472,1)] [((.P 809 2 [(808,1)] [((.P 101 2 [(100,1)] [((.L 5),2,72,95,[(20,95)])]),1,717,256,[(8,256)])]),1,330,256,[(8,256)])]),1,288217,60093,[(50,60093)])]),1,140972781671619,657955244424053,[(1,2),(5989,1413400911357954),(21376,657955244424053)]),((.P 12206989 2 [(186,1210808),(17292,1)] [((.P 107 2 [(106,1)] [((.L 53),1,36,4,[(2,4)])]),1,2644502,9340817,[(1,2),(48548,9340817)]),((.P 3169 7 [(3168,1)] [((.L 2),5,1584,3168,[(1584,3168)]),((.L 11),1,1138,1786,[(288,1786)])]),1,784347,9140018,[(3852,9140018)])]),1,630476109869425,1482006955986879,[(1896,1054834093488468),(25728,1482006955986879)])])
private theorem pc_42_ok : checkPC pc_42 = true := by rfl
private theorem case_42 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 42 ∧ Nat.Prime (x ^ 8 + (2 * 42 + 1 - x) ^ 8) := by
  refine ⟨6, by omega, by omega, ?_⟩
  have heq : 6 ^ 8 + (2 * 42 + 1 - 6) ^ 8 = pc_42.val := by rfl
  rw [heq]; exact checkPC_sound pc_42 pc_42_ok

private def pc_43 : PC := (.P 2252292232204577 2 [(8,256),(114,1143140632794545),(42606,919006516705915),(20768,1)] [((.P 289970017 2 [(4424,181980869),(38752,1)] [((.L 73),1,124560305,12378408,[(60,208964952),(40032,12378408)]),((.P 257 3 [(256,1)] [((.L 2),8,128,256,[(128,256)])]),1,46863659,75552058,[(17,131072),(14176,75552058)])]),1,1639525616959189,1921059920109215,[(118,830357683268668),(34080,1921059920109215)])])
private theorem pc_43_ok : checkPC pc_43 = true := by rfl
private theorem case_43 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 43 ∧ Nat.Prime (x ^ 8 + (2 * 43 + 1 - x) ^ 8) := by
  refine ⟨4, by omega, by omega, ?_⟩
  have heq : 4 ^ 8 + (2 * 43 + 1 - 4) ^ 8 = pc_43.val := by rfl
  rw [heq]; exact checkPC_sound pc_43 pc_43_ok

private def pc_44 : PC := (.P 3282116715437377 2 [(11,2048),(43281,2230764381567074),(22767,2883441094584477),(23872,1)] [((.P 17094357892903 2 [(3980,1248027674932),(5921,13243494189468),(16166,1)] [((.P 971093 2 [(14,16384),(53588,1)] [((.P 242773 2 [(3,8),(46164,1)] [((.P 20231 3 [(20230,1)] [((.L 17),2,1593,128,[(1190,128)])]),1,156098,4096,[(12,4096)])]),1,841614,16,[(4,16)])]),1,6822307703979,1303675265521,[(268,15202956024399),(39566,1303675265521)]),((.P 2933869 2 [(44,457987),(50284,1)] [((.L 53),1,313385,637694,[(55356,637694)]),((.P 659 2 [(658,1)] [((.L 47),1,308,568,[(14,568)])]),1,2136660,2522776,[(4452,2522776)])]),1,4612576318385,4600396881454,[(88,3620900298083),(59390,4600396881454)])]),1,1165963192368756,1796718219134989,[(192,1796718219134989)])])
private theorem pc_44_ok : checkPC pc_44 = true := by rfl
private theorem case_44 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 44 ∧ Nat.Prime (x ^ 8 + (2 * 44 + 1 - x) ^ 8) := by
  refine ⟨2, by omega, by omega, ?_⟩
  have heq : 2 ^ 8 + (2 * 44 + 1 - 2) ^ 8 = pc_44.val := by rfl
  rw [heq]; exact checkPC_sound pc_44 pc_44_ok

private def pc_45 : PC := (.P 3596345248061857 2 [(12,4096),(50907,1467975620572973),(24832,1836935458543248),(6560,1)] [((.P 237233 2 [(3,8),(40624,1)] [((.P 14827 2 [(14826,1)] [((.P 353 3 [(352,1)] [((.L 2),5,176,352,[(176,352)])]),1,9274,1822,[(42,1822)])]),1,3848,65536,[(16,65536)])]),1,744922163571843,391430303357999,[(3,8),(34708,3590037718479426),(23456,391430303357999)]),((.P 4267891 2 [(65,844165),(8050,1)] [((.L 3),4,257087,3496628,[(21,2097152),(46374,3496628)]),((.P 479 2 [(478,1)] [((.P 239 2 [(238,1)] [((.L 17),1,104,132,[(14,132)])]),1,160,4,[(2,4)])]),1,4187613,3363840,[(8910,3363840)])]),1,3155553502433570,168424355712499,[(12857,2223223349910974),(55264,168424355712499)])])
private theorem pc_45_ok : checkPC pc_45 = true := by rfl
private theorem case_45 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 45 ∧ Nat.Prime (x ^ 8 + (2 * 45 + 1 - x) ^ 8) := by
  refine ⟨3, by omega, by omega, ?_⟩
  have heq : 3 ^ 8 + (2 * 45 + 1 - 3) ^ 8 = pc_45.val := by rfl
  rw [heq]; exact checkPC_sound pc_45 pc_45_ok

private def pc_46 : PC := (.P 2724905267167841 2 [(9,512),(44617,1999603243958229),(29311,819568681489142),(608,1)] [((.P 186799069 2 [(2850,136516145),(21468,1)] [((.P 1729621 2 [(26,1383266),(25684,1)] [((.P 3203 2 [(3202,1)] [((.P 1601 3 [(1600,1)] [((.L 2),6,800,1600,[(800,1600)])]),1,1068,4,[(2,4)])]),1,820462,1377836,[(540,1377836)])]),1,74224564,183567899,[(108,183567899)])]),1,1242585657692454,1873525795483982,[(222,399572752062388),(38368,1873525795483982)])])
private theorem pc_46_ok : checkPC pc_46 = true := by rfl
private theorem case_46 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 46 ∧ Nat.Prime (x ^ 8 + (2 * 46 + 1 - x) ^ 8) := by
  refine ⟨8, by omega, by omega, ?_⟩
  have heq : 8 ^ 8 + (2 * 46 + 1 - 8) ^ 8 = pc_46.val := by rfl
  rw [heq]; exact checkPC_sound pc_46 pc_46_ok

private def pc_47 : PC := (.P 3282116732214337 2 [(11,2048),(43281,3270677309004501),(23023,3244272926810505),(23616,1)] [((.P 38242411589 2 [(8,256),(59244,12512618853),(58436,1)] [((.P 1237939 2 [(18,262144),(58290,1)] [((.L 59),1,1209687,1173747,[(20982,1173747)]),((.P 269 2 [(268,1)] [((.L 67),1,18,16,[(4,16)])]),1,328599,776601,[(4602,776601)])]),1,20046380551,26475513602,[(30892,26475513602)])]),1,2345037349144947,587909783209132,[(1,2),(20288,587909783209132)])])
private theorem pc_47_ok : checkPC pc_47 = true := by rfl
private theorem case_47 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 47 ∧ Nat.Prime (x ^ 8 + (2 * 47 + 1 - x) ^ 8) := by
  refine ⟨8, by omega, by omega, ?_⟩
  have heq : 8 ^ 8 + (2 * 47 + 1 - 8) ^ 8 = pc_47.val := by rfl
  rw [heq]; exact checkPC_sound pc_47 pc_47_ok

private def pc_48 : PC := (.P 5132188731766241 2 [(18,262144),(15282,1715326991679437),(52806,4224693262035060),(62944,1)] [((.P 599993 2 [(9,512),(10168,1)] [((.P 2027 2 [(2026,1)] [((.P 1013 3 [(1012,1)] [((.L 11),1,360,122,[(92,122)]),((.L 23),1,542,586,[(44,586)])]),1,676,4,[(2,4)])]),1,215418,590137,[(296,590137)])]),1,3921946510905269,120063554203232,[(1,2),(64983,3630164990128913),(54496,120063554203232)]),((.P 53460923 2 [(815,47523981),(49082,1)] [((.P 31337 2 [(31336,1)] [((.P 3917 2 [(3916,1)] [((.L 89),1,853,2421,[(44,2421)])]),1,10077,256,[(8,256)])]),1,14154631,36617454,[(1706,36617454)])]),1,2832800241055598,1126374892343545,[(1464,622663997599799),(54176,1126374892343545)])])
private theorem pc_48_ok : checkPC pc_48 = true := by rfl
private theorem case_48 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 48 ∧ Nat.Prime (x ^ 8 + (2 * 48 + 1 - x) ^ 8) := by
  refine ⟨5, by omega, by omega, ?_⟩
  have heq : 5 ^ 8 + (2 * 48 + 1 - 5) ^ 8 = pc_48.val := by rfl
  rw [heq]; exact checkPC_sound pc_48 pc_48_ok

private def pc_49 : PC := (.P 2992180086796577 2 [(10,1024),(41311,418200753840894),(14125,1359909545026268),(28960,1)] [((.P 7192740593261 2 [(1674,2339508450956),(45247,1350217338411),(32364,1)] [((.P 4332976261 2 [(1,2),(579,525027843),(63620,1)] [((.P 72216271 2 [(1101,44114823),(61134,1)] [((.L 79),1,69571627,7646590,[(13,8192),(62162,7646590)]),((.P 1451 2 [(1450,1)] [((.L 5),2,100,712,[(290,712)]),((.L 29),1,1321,347,[(50,347)])]),1,67014134,43345392,[(49770,43345392)])]),1,1489115435,675391402,[(60,675391402)])]),1,6070690197338,6155063636839,[(1660,6155063636839)])]),1,1468827846523894,873990465549861,[(416,873990465549861)])])
private theorem pc_49_ok : checkPC pc_49 = true := by rfl
private theorem case_49 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 49 ∧ Nat.Prime (x ^ 8 + (2 * 49 + 1 - x) ^ 8) := by
  refine ⟨13, by omega, by omega, ?_⟩
  have heq : 13 ^ 8 + (2 * 49 + 1 - 13) ^ 8 = pc_49.val := by rfl
  rw [heq]; exact checkPC_sound pc_49 pc_49_ok

private def pc_50 : PC := (.P 4304672314358881 2 [(15,32768),(19219,26584829431690),(41003,3930150578049777),(64608,1)] [((.P 65460345413 2 [(15,32768),(15805,37101532611),(39492,1)] [((.P 212533589 2 [(3243,112454608),(340,1)] [((.P 37339 3 [(37338,1)] [((.L 7),2,31723,32041,[(5334,32041)]),((.P 127 3 [(126,1)] [((.L 3),2,6,107,[(42,107)]),((.L 7),1,85,4,[(18,4)])]),1,14762,24908,[(294,24908)])]),1,136649864,111132230,[(5692,111132230)])]),1,59228629449,1086198996,[(308,1086198996)])]),1,762192532039655,506799282989145,[(1,2),(224,506799282989145)])])
private theorem pc_50_ok : checkPC pc_50 = true := by rfl
private theorem case_50 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 50 ∧ Nat.Prime (x ^ 8 + (2 * 50 + 1 - x) ^ 8) := by
  refine ⟨11, by omega, by omega, ?_⟩
  have heq : 11 ^ 8 + (2 * 50 + 1 - 11) ^ 8 = pc_50.val := by rfl
  rw [heq]; exact checkPC_sound pc_50 pc_50_ok

private def pc_51 : PC := (.P 7213895795603137 2 [(25,33554432),(41216,2018057348937446),(87,6650563406612998),(63168,1)] [((.P 9274839283 2 [(2,4),(10450,2881424794),(53490,1)] [((.P 3654389 2 [(55,493343),(49908,1)] [((.L 61),1,3355860,902933,[(59908,902933)]),((.P 881 3 [(880,1)] [((.L 2),4,440,880,[(440,880)]),((.L 11),1,824,171,[(80,171)])]),1,323,2104386,[(4148,2104386)])]),1,5966117443,6024817642,[(2538,6024817642)])]),1,3266723613738674,6882108103116852,[(11,2048),(56896,6882108103116852)])])
private theorem pc_51_ok : checkPC pc_51 = true := by rfl
private theorem case_51 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 51 ∧ Nat.Prime (x ^ 8 + (2 * 51 + 1 - x) ^ 8) := by
  refine ⟨7, by omega, by omega, ?_⟩
  have heq : 7 ^ 8 + (2 * 51 + 1 - 7) ^ 8 = pc_51.val := by rfl
  rw [heq]; exact checkPC_sound pc_51 pc_51_ok

private def pc_53 : PC := (.P 12667700813941697 2 [(45,35184372088832),(308,11579230532058973),(61218,5773176980709501),(52160,1)] [((.P 197932825217839 2 [(46084,99061527649483),(54204,38355658943450),(35630,1)] [((.P 32988804202973 2 [(7680,29898873712058),(52724,7339607637777),(49628,1)] [((.P 434063213197 2 [(101,395957829634),(4143,90861212689),(652,1)] [((.P 2127760849 2 [(32467,917507953),(3536,1)] [((.P 106303 2 [(1,2),(40766,1)] [((.P 2531 2 [(2530,1)] [((.L 11),1,1083,1055,[(230,1055)]),((.L 23),1,996,217,[(110,217)])]),1,62333,24581,[(42,24581)])]),1,1335276847,585892346,[(20016,585892346)])]),1,77396987700,157716536990,[(204,157716536990)])]),1,11066448492282,14467505991047,[(76,14467505991047)])]),1,34559699641210,64,[(6,64)])]),1,11989380519360228,2571688610440784,[(64,2571688610440784)])])
private theorem pc_53_ok : checkPC pc_53 = true := by rfl
private theorem case_53 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 53 ∧ Nat.Prime (x ^ 8 + (2 * 53 + 1 - x) ^ 8) := by
  refine ⟨4, by omega, by omega, ?_⟩
  have heq : 4 ^ 8 + (2 * 53 + 1 - 4) ^ 8 = pc_53.val := by rfl
  rw [heq]; exact checkPC_sound pc_53 pc_53_ok

private def pc_54 : PC := (.P 7837434024358657 2 [(27,134217728),(55322,5184110148287085),(52984,7758372346305247),(62208,1)] [((.P 23352384941 2 [(5,32),(28649,1579249416),(7596,1)] [((.P 37665137 2 [(574,26197266),(47472,1)] [((.P 17183 2 [(17182,1)] [((.L 11),2,16569,9544,[(1562,9544)]),((.L 71),1,8683,2724,[(242,2724)])]),1,24310121,30522700,[(2192,30522700)])]),1,14919244320,537426670,[(620,537426670)])]),1,914790410687882,7410841406503112,[(5,32),(7936,7410841406503112)])])
private theorem pc_54_ok : checkPC pc_54 = true := by rfl
private theorem case_54 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 54 ∧ Nat.Prime (x ^ 8 + (2 * 54 + 1 - x) ^ 8) := by
  refine ⟨12, by omega, by omega, ?_⟩
  have heq : 12 ^ 8 + (2 * 54 + 1 - 12) ^ 8 = pc_54.val := by rfl
  rw [heq]; exact checkPC_sound pc_54 pc_54_ok

private def pc_55 : PC := (.P 12667700830653377 2 [(45,35184372088832),(308,4318078512134467),(61473,1251938948012857),(52160,1)] [((.P 4190562223 2 [(63942,2661391940),(59310,1)] [((.P 1295783 2 [(19,524288),(50598,1)] [((.P 647891 2 [(9,512),(58066,1)] [((.P 967 2 [(966,1)] [((.L 7),1,488,431,[(138,431)]),((.L 23),1,874,916,[(42,916)])]),1,398401,569781,[(670,569781)])]),1,431928,4,[(2,4)])]),1,255259210,3800197865,[(3234,3800197865)])]),1,6845788100664525,12317354942340969,[(46,70368744177664),(8256,12317354942340969)])])
private theorem pc_55_ok : checkPC pc_55 = true := by rfl
private theorem case_55 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 55 ∧ Nat.Prime (x ^ 8 + (2 * 55 + 1 - x) ^ 8) := by
  refine ⟨8, by omega, by omega, ?_⟩
  have heq : 8 ^ 8 + (2 * 55 + 1 - 8) ^ 8 = pc_55.val := by rfl
  rw [heq]; exact checkPC_sound pc_55 pc_55_ok

private def pc_56 : PC := (.P 13685690547099457 2 [(48,281474976710656),(40720,11380343856015466),(9104,11591920330639339),(55104,1)] [((.P 965547841 2 [(14733,8804268),(5952,1)] [((.P 739 2 [(738,1)] [((.L 41),1,589,538,[(18,538)])]),1,574156850,331588682,[(19,524288),(61376,331588682)]),((.P 1361 3 [(1360,1)] [((.L 2),4,680,1360,[(680,1360)]),((.L 17),1,268,260,[(80,260)])]),1,535884708,739655111,[(10,1024),(54080,739655111)])]),1,1778072940372956,9237851774418358,[(216,74968616768622),(18240,9237851774418358)])])
private theorem pc_56_ok : checkPC pc_56 = true := by rfl
private theorem case_56 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 56 ∧ Nat.Prime (x ^ 8 + (2 * 56 + 1 - x) ^ 8) := by
  refine ⟨9, by omega, by omega, ?_⟩
  have heq : 9 ^ 8 + (2 * 56 + 1 - 9) ^ 8 = pc_56.val := by rfl
  rw [heq]; exact checkPC_sound pc_56 pc_56_ok

private def pc_57 : PC := (.P 19925626418581537 2 [(70,18181042873817711),(51776,1982465828258187),(27803,18285280585562112),(20512,1)] [((.P 27283 2 [(27282,1)] [((.P 4547 2 [(4546,1)] [((.P 2273 2 [(2272,1)] [((.L 71),1,2222,1962,[(32,1962)])]),1,1516,4,[(2,4)])]),1,20354,64,[(6,64)])]),1,17501165417874984,1569506145963102,[(170,10539903697942244),(2849,7200306184797681),(58208,1569506145963102)]),((.P 1534103 2 [(23,718093),(26774,1)] [((.P 767051 2 [(11,2048),(46154,1)] [((.L 23),2,719390,477201,[(33350,477201)]),((.L 29),1,198217,676968,[(26450,676968)])]),1,511368,4,[(2,4)])]),1,12180841530274716,2578381373647880,[(3,8),(1580,2042101771666228),(5344,2578381373647880)])])
private theorem pc_57_ok : checkPC pc_57 = true := by rfl
private theorem case_57 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 57 ∧ Nat.Prime (x ^ 8 + (2 * 57 + 1 - x) ^ 8) := by
  refine ⟨6, by omega, by omega, ?_⟩
  have heq : 6 ^ 8 + (2 * 57 + 1 - 6) ^ 8 = pc_57.val := by rfl
  rw [heq]; exact checkPC_sound pc_57 pc_57_ok

private def pc_58 : PC := (.P 24759631763338721 2 [(87,19683469569184930),(63169,9653654631927365),(5,14242114649529635),(62944,1)] [((.P 183383 2 [(2,4),(52310,1)] [((.P 91691 2 [(1,2),(26154,1)] [((.L 53),1,7126,13653,[(1730,13653)]),((.P 173 2 [(172,1)] [((.L 43),1,150,16,[(4,16)])]),1,65093,46991,[(530,46991)])]),1,61128,4,[(2,4)])]),1,5435455549638348,23901621450233670,[(31,2147483648),(28564,2091426207860714),(3360,23901621450233670)]),((.P 4240451 2 [(64,2408614),(46146,1)] [((.P 84809 2 [(1,2),(19272,1)] [((.P 10601 2 [(10600,1)] [((.L 5),2,6830,403,[(2120,403)]),((.L 53),1,9203,8820,[(200,8820)])]),1,55209,256,[(8,256)])]),1,2555913,2823836,[(50,2823836)])]),1,11725761594476928,6983325243670026,[(1,2),(23558,11127791484295220),(50336,6983325243670026)])])
private theorem pc_58_ok : checkPC pc_58 = true := by rfl
private theorem case_58 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 58 ∧ Nat.Prime (x ^ 8 + (2 * 58 + 1 - x) ^ 8) := by
  refine ⟨5, by omega, by omega, ?_⟩
  have heq : 5 ^ 8 + (2 * 58 + 1 - 5) ^ 8 = pc_58.val := by rfl
  rw [heq]; exact checkPC_sound pc_58 pc_58_ok

private def pc_59 : PC := (.P 37588592026706177 2 [(133,140380061789958),(35488,3776239212040636),(4955,16303637193144657),(57600,1)] [((.L 59),8,7883222974910386,27167200547951079,[(2,4),(17263,7372123482103942),(12302,10434621896034440),(37632,27167200547951079)])])
private theorem pc_59_ok : checkPC pc_59 = true := by rfl
private theorem case_59 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 59 ∧ Nat.Prime (x ^ 8 + (2 * 59 + 1 - x) ^ 8) := by
  refine ⟨1, by omega, by omega, ?_⟩
  have heq : 1 ^ 8 + (2 * 59 + 1 - 1) ^ 8 = pc_59.val := by rfl
  rw [heq]; exact checkPC_sound pc_59 pc_59_ok

private def pc_60 : PC := (.P 35114532758081377 2 [(124,18347141073739474),(49275,12354019478497014),(17279,32276343410252808),(53088,1)] [((.P 365776382896681 2 [(1,2),(19627,6462742167144),(62302,192849896764000),(43560,1)] [((.P 435448074877 2 [(101,56041942420),(25274,197339851441),(21116,1)] [((.P 36287339573 2 [(8,256),(29412,47435807),(56372,1)] [((.P 18749 2 [(18748,1)] [((.L 43),1,3262,14376,[(436,14376)]),((.P 109 3 [(108,1)] [((.L 3),3,51,63,[(36,63)])]),1,12720,8979,[(172,8979)])]),1,4694933690,21877645928,[(29,536870912),(34884,21877645928)]),((.P 43987 2 [(43986,1)] [((.P 7331 2 [(7330,1)] [((.P 733 2 [(732,1)] [((.L 61),1,329,431,[(12,431)])]),1,2458,1024,[(10,1024)])]),1,20248,64,[(6,64)])]),1,27797558481,22806204688,[(12,4096),(38524,22806204688)])]),1,161312510278,4096,[(12,4096)])]),1,339426641326483,32860303037126,[(840,32860303037126)])]),1,8751794458306378,14592854580436730,[(96,14592854580436730)])])
private theorem pc_60_ok : checkPC pc_60 = true := by rfl
private theorem case_60 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 60 ∧ Nat.Prime (x ^ 8 + (2 * 60 + 1 - x) ^ 8) := by
  refine ⟨4, by omega, by omega, ?_⟩
  have heq : 4 ^ 8 + (2 * 60 + 1 - 4) ^ 8 = pc_60.val := by rfl
  rw [heq]; exact checkPC_sound pc_60 pc_60_ok

private def pc_61 : PC := (.P 24759631977306977 2 [(87,19446878753076760),(63169,20622601361278817),(3270,712961910400459),(56160,1)] [((.P 2112660037 2 [(32236,1106225480),(41540,1)] [((.P 19561667 2 [(298,13493707),(31938,1)] [((.P 109897 2 [(1,2),(44360,1)] [((.L 19),1,98861,15904,[(5784,15904)]),((.P 241 7 [(240,1)] [((.L 2),4,120,240,[(120,240)])]),1,63076,94578,[(456,94578)])]),1,3601871,4384752,[(178,4384752)])]),1,1515221969,224385934,[(108,224385934)])]),1,12813284480183195,21762628657516907,[(178,9816484777233697),(54240,21762628657516907)])])
private theorem pc_61_ok : checkPC pc_61 = true := by rfl
private theorem case_61 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 61 ∧ Nat.Prime (x ^ 8 + (2 * 61 + 1 - x) ^ 8) := by
  refine ⟨11, by omega, by omega, ?_⟩
  have heq : 11 ^ 8 + (2 * 61 + 1 - 11) ^ 8 = pc_61.val := by rfl
  rw [heq]; exact checkPC_sound pc_61 pc_61_ok

private def pc_62 : PC := (.P 49077072127310497 2 [(174,24222438180938964),(23382,28282838299661701),(19139,38939870072472917),(47776,1)] [((.P 131 2 [(130,1)] [((.L 13),1,110,107,[(10,107)])]),1,6438534958761423,34441749983899064,[(1,2),(21690,40893181472821768),(20157,29418298323184352),(6368,34441749983899064)]),((.P 1009 11 [(1008,1)] [((.L 2),4,504,1008,[(504,1008)]),((.L 3),2,211,374,[(336,374)])]),1,5791570522143434,29610511995490280,[(11324,854489763853602),(47433,28265559300695358),(33952,29610511995490280)]),((.P 13613 2 [(13612,1)] [((.L 41),1,983,7036,[(332,7036)]),((.L 83),1,10062,10896,[(164,10896)])]),1,46792337590543889,36702980978069366,[(839,16005917120881992),(25704,39608255718187073),(35104,36702980978069366)])])
private theorem pc_62_ok : checkPC pc_62 = true := by rfl
private theorem case_62 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 62 ∧ Nat.Prime (x ^ 8 + (2 * 62 + 1 - x) ^ 8) := by
  refine ⟨3, by omega, by omega, ?_⟩
  have heq : 3 ^ 8 + (2 * 62 + 1 - 3) ^ 8 = pc_62.val := by rfl
  rw [heq]; exact checkPC_sound pc_62 pc_62_ok

private def pc_63 : PC := (.P 49077072127694561 2 [(174,20400071948937147),(23382,44180778783600257),(19145,5340301064623984),(38624,1)] [((.P 286780121 2 [(4375,150631712),(60120,1)] [((.L 59),1,190622225,125567471,[(74,180585117),(11016,125567471)]),((.P 11047 2 [(11046,1)] [((.P 263 2 [(262,1)] [((.P 131 2 [(130,1)] [((.L 13),1,110,107,[(10,107)])]),1,88,4,[(2,4)])]),1,11041,1842,[(42,1842)])]),1,13234081,235991032,[(25960,235991032)])]),1,23144234233153511,43377689655269217,[(2611,40736400526510158),(16864,43377689655269217)])])
private theorem pc_63_ok : checkPC pc_63 = true := by rfl
private theorem case_63 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 63 ∧ Nat.Prime (x ^ 8 + (2 * 63 + 1 - x) ^ 8) := by
  refine ⟨5, by omega, by omega, ?_⟩
  have heq : 5 ^ 8 + (2 * 63 + 1 - 5) ^ 8 = pc_63.val := by rfl
  rw [heq]; exact checkPC_sound pc_63 pc_63_ok

private def pc_64 : PC := (.P 19925652016901921 2 [(70,16664367989386095),(51782,15735317684037103),(25186,3137478308070236),(44832,1)] [((.P 1991386301 2 [(30386,687031234),(9404,1)] [((.P 19913863 2 [(303,1633643),(56454,1)] [((.P 307 5 [(306,1)] [((.L 3),2,210,289,[(102,289)]),((.L 17),1,142,81,[(18,81)])]),1,7385059,2953388,[(64866,2953388)]),((.P 569 2 [(568,1)] [((.L 71),1,270,256,[(8,256)])]),1,8989440,2791733,[(34998,2791733)])]),1,179491072,1017522882,[(100,1017522882)])]),1,1752175140279971,4149199474203357,[(152,16069432090630938),(44448,4149199474203357)])])
private theorem pc_64_ok : checkPC pc_64 = true := by rfl
private theorem case_64 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 64 ∧ Nat.Prime (x ^ 8 + (2 * 64 + 1 - x) ^ 8) := by
  refine ⟨20, by omega, by omega, ?_⟩
  have heq : 20 ^ 8 + (2 * 64 + 1 - 20) ^ 8 = pc_64.val := by rfl
  rw [heq]; exact checkPC_sound pc_64 pc_64_ok

private def pc_65 : PC := (.P 59604644777070241 2 [(211,50945797651704147),(49691,4215371880108567),(52966,27797425513641907),(36512,1)] [((.P 379744169069 2 [(88,351697647516),(27268,216165317929),(11372,1)] [((.P 8630549297 2 [(2,4),(619,563010632),(47920,1)] [((.P 193 5 [(192,1)] [((.L 2),6,96,192,[(96,192)])]),1,948117485,7775673991,[(682,7211455497),(22320,7775673991)]),((.P 1013 3 [(1012,1)] [((.L 11),1,360,122,[(92,122)]),((.L 23),1,542,586,[(44,586)])]),1,5285532500,6812673966,[(130,2025157680),(112,6812673966)])]),1,257485271341,123954267242,[(44,123954267242)])]),1,11728325113289390,23126107707256825,[(2,4),(25888,23126107707256825)])])
private theorem pc_65_ok : checkPC pc_65 = true := by rfl
private theorem case_65 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 65 ∧ Nat.Prime (x ^ 8 + (2 * 65 + 1 - x) ^ 8) := by
  refine ⟨6, by omega, by omega, ?_⟩
  have heq : 6 ^ 8 + (2 * 65 + 1 - 6) ^ 8 = pc_65.val := by rfl
  rw [heq]; exact checkPC_sound pc_65 pc_65_ok

private def pc_66 : PC := (.P 92170395205042177 5 [(327,46745057717103649),(29820,9562462949333092),(28929,15686411074406276),(0,1)] [((.L 2),16,46085197602521088,92170395205042176,[(163,37384135051748562),(47678,2347891146200978),(14464,24238927333825182),(32768,92170395205042176)]),((.L 11),8,8241091293569204,3266292914763132,[(29,80316608910505585),(50373,3069146840329375),(32419,76251112941838376),(0,3266292914763132)])])
private theorem pc_66_ok : checkPC pc_66 = true := by rfl
private theorem case_66 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 66 ∧ Nat.Prime (x ^ 8 + (2 * 66 + 1 - x) ^ 8) := by
  refine ⟨1, by omega, by omega, ?_⟩
  have heq : 1 ^ 8 + (2 * 66 + 1 - 1) ^ 8 = pc_66.val := by rfl
  rw [heq]; exact checkPC_sound pc_66 pc_66_ok

private def pc_67 : PC := (.P 17182239600317537 2 [(61,3422902771143994),(2855,13571164892477202),(59346,10220146198300437),(37984,1)] [((.P 18391663 2 [(280,14606127),(41582,1)] [((.P 1021759 2 [(15,32768),(38718,1)] [((.P 170293 2 [(2,4),(39220,1)] [((.P 617 3 [(616,1)] [((.L 2),3,308,616,[(308,616)]),((.L 11),1,144,31,[(56,31)])]),1,133649,27573,[(276,27573)])]),1,81092,64,[(6,64)])]),1,16259885,262144,[(18,262144)])]),1,6416035808929555,7363495926127087,[(14255,14705776447019769),(24992,7363495926127087)]),((.P 29195021 2 [(445,2460540),(31500,1)] [((.P 76829 2 [(1,2),(11292,1)] [((.P 19207 2 [(19206,1)] [((.L 11),1,332,3530,[(1746,3530)]),((.L 97),1,7599,5731,[(198,5731)])]),1,5122,16,[(4,16)])]),1,25117846,27668962,[(380,27668962)])]),1,9974224345934520,6716447773762834,[(8980,13036121768188094),(19936,6716447773762834)])])
private theorem pc_67_ok : checkPC pc_67 = true := by rfl
private theorem case_67 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 67 ∧ Nat.Prime (x ^ 8 + (2 * 67 + 1 - x) ^ 8) := by
  refine ⟨28, by omega, by omega, ?_⟩
  have heq : 28 ^ 8 + (2 * 67 + 1 - 28) ^ 8 = pc_67.val := by rfl
  rw [heq]; exact checkPC_sound pc_67 pc_67_ok

private def pc_68 : PC := (.P 86730203470685857 2 [(308,18756493923214085),(8361,30681147510552737),(6442,74084985990170954),(59040,1)] [((.P 4558717 2 [(69,163763),(36732,1)] [((.P 126631 2 [(1,2),(61094,1)] [((.L 3),3,32696,28541,[(42210,28541)]),((.L 67),1,45792,100198,[(1890,100198)])]),1,484652,1376678,[(36,1376678)])]),1,28251805978298376,8830171949777643,[(4,16),(28156,18645243097761149),(33568,8830171949777643)]),((.P 198178483 2 [(3023,138905076),(63154,1)] [((.P 25349 2 [(25348,1)] [((.P 6337 5 [(6336,1)] [((.L 2),6,3168,6336,[(3168,6336)]),((.L 11),1,1179,44,[(576,44)])]),1,1690,16,[(4,16)])]),1,182455777,60262222,[(7818,60262222)])]),1,35318098812494955,49608811036125936,[(6677,53460379451508819),(52960,49608811036125936)])])
private theorem pc_68_ok : checkPC pc_68 = true := by rfl
private theorem case_68 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 68 ∧ Nat.Prime (x ^ 8 + (2 * 68 + 1 - x) ^ 8) := by
  refine ⟨6, by omega, by omega, ?_⟩
  have heq : 6 ^ 8 + (2 * 68 + 1 - 6) ^ 8 = pc_68.val := by rfl
  rw [heq]; exact checkPC_sound pc_68 pc_68_ok

private def pc_69 : PC := (.P 124097929967680577 2 [(440,19199017820792343),(57960,89102623909791631),(59669,49520276421322524),(48192,1)] [((.P 1389219961 2 [(21197,160492992),(53368,1)] [((.P 609307 2 [(9,512),(19482,1)] [((.P 173 2 [(172,1)] [((.L 43),1,150,16,[(4,16)])]),1,423517,282511,[(3522,282511)]),((.P 587 2 [(586,1)] [((.P 293 2 [(292,1)] [((.L 73),1,254,16,[(4,16)])]),1,196,4,[(2,4)])]),1,165141,208623,[(1038,208623)])]),1,477321457,1302093819,[(2280,1302093819)])]),1,64418960623083635,104806439526030013,[(1363,88638989560302268),(3648,104806439526030013)])])
private theorem pc_69_ok : checkPC pc_69 = true := by rfl
private theorem case_69 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 69 ∧ Nat.Prime (x ^ 8 + (2 * 69 + 1 - x) ^ 8) := by
  refine ⟨2, by omega, by omega, ?_⟩
  have heq : 2 ^ 8 + (2 * 69 + 1 - 2) ^ 8 = pc_69.val := by rfl
  rw [heq]; exact checkPC_sound pc_69 pc_69_ok

private def pc_70 : PC := (.P 147578905600000001 7 [(524,111724906182982342),(20027,7623862491201169),(38049,129321771816915671),(0,1)] [((.L 5),8,108922741405742443,62967168285795160,[(104,92548650614367121),(56434,51938765976543489),(20717,129384891684612064),(0,62967168285795160)]),((.L 7),8,33013081054309343,12765215504629516,[(74,114113067819834308),(59034,147130743479755377),(52247,57625249474850348),(0,12765215504629516)])])
private theorem pc_70_ok : checkPC pc_70 = true := by rfl
private theorem case_70 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 70 ∧ Nat.Prime (x ^ 8 + (2 * 70 + 1 - x) ^ 8) := by
  refine ⟨1, by omega, by omega, ?_⟩
  have heq : 1 ^ 8 + (2 * 70 + 1 - 1) ^ 8 = pc_70.val := by rfl
  rw [heq]; exact checkPC_sound pc_70 pc_70_ok

private def pc_71 : PC := (.P 63527886724242817 2 [(225,2461310158872479),(45638,21955064071371366),(49543,20066880452610095),(40320,1)] [((.P 1019 2 [(1018,1)] [((.P 509 2 [(508,1)] [((.P 127 3 [(126,1)] [((.L 3),2,6,107,[(42,107)]),((.L 7),1,85,4,[(18,4)])]),1,34,16,[(4,16)])]),1,340,4,[(2,4)])]),1,26076273081860819,30905559210758953,[(14515,7635653911575394),(29182,8426026698332786),(57472,30905559210758953)]),((.P 1979 2 [(1978,1)] [((.L 23),1,1317,566,[(86,566)]),((.L 43),1,1519,599,[(46,599)])]),1,28286876257848374,17738277098528339,[(7474,50965749268911082),(6383,35327510161024329),(16512,17738277098528339)]),((.P 13451 2 [(13450,1)] [((.P 269 2 [(268,1)] [((.L 67),1,18,16,[(4,16)])]),1,9663,2057,[(50,2057)])]),1,60444643408965340,18399166335712117,[(1099,4980888317367582),(41851,36193022791305852),(2176,18399166335712117)])])
private theorem pc_71_ok : checkPC pc_71 = true := by rfl
private theorem case_71 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 71 ∧ Nat.Prime (x ^ 8 + (2 * 71 + 1 - x) ^ 8) := by
  refine ⟨17, by omega, by omega, ?_⟩
  have heq : 17 ^ 8 + (2 * 71 + 1 - 17) ^ 8 = pc_71.val := by rfl
  rw [heq]; exact checkPC_sound pc_71 pc_71_ok

private def pc_72 : PC := (.P 165312903998921377 2 [(587,47331843116892523),(20277,103710481176863480),(55204,40163517680292297),(55968,1)] [((.P 1722009416655431 2 [(6,64),(7720,354873646870020),(36756,555036582394744),(25158,1)] [((.P 24600134523649 2 [(5727,18779891572277),(43591,21026617214311),(39680,1)] [((.P 12705841 13 [(193,11243902),(57392,1)] [((.L 2),4,6352920,12705840,[(96,5058129),(61464,12705840)]),((.P 2521 17 [(2520,1)] [((.L 2),3,1260,2520,[(1260,2520)]),((.L 3),2,1065,1845,[(840,1845)])]),1,12396793,409526,[(5040,409526)])]),1,13661205484282,21146415718199,[(29,536870912),(35584,21146415718199)])]),1,557701364493680,906762031019565,[(70,906762031019565)])]),1,109764836218983869,144961874881576743,[(96,144961874881576743)])])
private theorem pc_72_ok : checkPC pc_72 = true := by rfl
private theorem case_72 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 72 ∧ Nat.Prime (x ^ 8 + (2 * 72 + 1 - x) ^ 8) := by
  refine ⟨3, by omega, by omega, ?_⟩
  have heq : 3 ^ 8 + (2 * 72 + 1 - 3) ^ 8 = pc_72.val := by rfl
  rw [heq]; exact checkPC_sound pc_72 pc_72_ok

private def pc_73 : PC := (.P 195408755062890881 3 [(694,74955165216915459),(15162,72144462362195155),(14214,47642728012492246),(24960,1)] [((.L 2),7,97704377531445440,195408755062890880,[(347,5617406741062156),(7581,103166284352511889),(7107,105024001955449227),(12480,195408755062890880)]),((.P 333336077 2 [(5086,129296729),(19980,1)] [((.L 79),1,326021381,102034564,[(64,142160253),(25140,102034564)]),((.P 941 2 [(940,1)] [((.L 47),1,619,302,[(20,302)])]),1,300417524,276548718,[(5,32),(26556,276548718)])]),1,28443365735861927,182899169857431818,[(8945,164966691551108313),(1920,182899169857431818)])])
private theorem pc_73_ok : checkPC pc_73 = true := by rfl
private theorem case_73 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 73 ∧ Nat.Prime (x ^ 8 + (2 * 73 + 1 - x) ^ 8) := by
  refine ⟨2, by omega, by omega, ?_⟩
  have heq : 2 ^ 8 + (2 * 73 + 1 - 2) ^ 8 = pc_73.val := by rfl
  rw [heq]; exact checkPC_sound pc_73 pc_73_ok

private def pc_74 : PC := (.P 103953328017390721 2 [(369,30967293451112444),(20736,73779909341155400),(17842,90875911264532993),(15488,1)] [((.P 8929 11 [(8928,1)] [((.L 2),5,4464,8928,[(4464,8928)]),((.L 31),1,732,5112,[(288,5112)])]),1,16947302499729245,78822544197125580,[(2710,38286970405830701),(43526,82433275239255198),(19584,78822544197125580)]),((.P 1038119 2 [(15,32768),(55078,1)] [((.P 1669 2 [(1668,1)] [((.P 139 2 [(138,1)] [((.L 23),1,64,64,[(6,64)])]),1,463,758,[(12,758)])]),1,472822,389631,[(622,389631)])]),1,8937856520679247,58473571302587937,[(23,8388608),(20629,89571499166805681),(44928,58473571302587937)])])
private theorem pc_74_ok : checkPC pc_74 = true := by rfl
private theorem case_74 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 74 ∧ Nat.Prime (x ^ 8 + (2 * 74 + 1 - x) ^ 8) := by
  refine ⟨15, by omega, by omega, ?_⟩
  have heq : 15 ^ 8 + (2 * 74 + 1 - 15) ^ 8 = pc_74.val := by rfl
  rw [heq]; exact checkPC_sound pc_74 pc_74_ok

private def pc_75 : PC := (.P 110324041982857921 2 [(391,65032614165463280),(62241,36891701246180530),(46226,35311914500213803),(53952,1)] [((.P 7411 2 [(7410,1)] [((.L 13),1,6714,3967,[(570,3967)]),((.L 19),1,6930,417,[(390,417)])]),1,66716158637432620,56373177026041846,[(3466,919551494756942),(2579,55078780144140212),(37440,56373177026041846)]),((.P 9933887 2 [(151,6448780),(37950,1)] [((.P 11471 3 [(11470,1)] [((.L 31),1,128,7260,[(370,7260)]),((.L 37),1,1623,5945,[(310,5945)])]),1,221072,610444,[(866,610444)])]),1,73035578684644354,95274650325373582,[(2,4),(38389,72810906470465137),(32064,95274650325373582)])])
private theorem pc_75_ok : checkPC pc_75 = true := by rfl
private theorem case_75 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 75 ∧ Nat.Prime (x ^ 8 + (2 * 75 + 1 - x) ^ 8) := by
  refine ⟨16, by omega, by omega, ?_⟩
  have heq : 16 ^ 8 + (2 * 75 + 1 - 16) ^ 8 = pc_75.val := by rfl
  rw [heq]; exact checkPC_sound pc_75 pc_75_ok

private def pc_76 : PC := (.P 284936905588473857 2 [(1012,161493671324535685),(19611,12672410807184170),(8448,268869363527763524),(0,1)] [((.L 19),8,210453758094580462,140512387948837311,[(53,9007199254740992),(18278,238504075638094956),(31488,94466860069601593),(0,140512387948837311)])])
private theorem pc_76_ok : checkPC pc_76 = true := by rfl
private theorem case_76 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 76 ∧ Nat.Prime (x ^ 8 + (2 * 76 + 1 - x) ^ 8) := by
  refine ⟨1, by omega, by omega, ?_⟩
  have heq : 1 ^ 8 + (2 * 76 + 1 - 1) ^ 8 = pc_76.val := by rfl
  rw [heq]; exact checkPC_sound pc_76 pc_76_ok

private def pc_77 : PC := (.P 230193853497931457 2 [(817,143072343532362869),(53271,202200391021161778),(4920,183582210862572015),(63168,1)] [((.P 1384974571007 2 [(322,287720564843),(30442,768557347734),(54782,1)] [((.P 20464177 2 [(312,14065394),(16944,1)] [((.L 47),2,18992810,3783177,[(6,64),(42192,3783177)]),((.P 193 5 [(192,1)] [((.L 2),6,96,192,[(96,192)])]),1,8978654,9697238,[(1,2),(40496,9697238)])]),1,244390398082,189155387704,[(1,2),(2142,189155387704)])]),1,77800758929411197,52609119686518879,[(2,4),(35136,52609119686518879)])])
private theorem pc_77_ok : checkPC pc_77 = true := by rfl
private theorem case_77 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 77 ∧ Nat.Prime (x ^ 8 + (2 * 77 + 1 - x) ^ 8) := by
  refine ⟨7, by omega, by omega, ?_⟩
  have heq : 7 ^ 8 + (2 * 77 + 1 - 7) ^ 8 = pc_77.val := by rfl
  rw [heq]; exact checkPC_sound pc_77 pc_77_ok

private def pc_78 : PC := (.P 333160561500390881 2 [(1183,257466890258676398),(40899,317907600363009816),(63846,97635938927885456),(34272,1)] [((.P 2082253509377443 2 [(7,128),(26060,1049380418327529),(27842,1573316364345581),(15778,1)] [((.P 3126506770837 2 [(727,914197535783),(62035,1433977048118),(20884,1)] [((.P 159553 5 [(2,25),(28480,1)] [((.L 2),6,79776,159552,[(1,5),(14240,159552)]),((.P 277 2 [(276,1)] [((.L 23),1,60,218,[(12,218)])]),1,78335,19703,[(576,19703)])]),1,2678185641677,783109321857,[(299,2490638104054),(148,783109321857)]),((.P 181439 2 [(2,4),(50366,1)] [((.P 1093 2 [(1092,1)] [((.L 7),1,410,9,[(156,9)]),((.L 13),1,538,901,[(84,901)])]),1,99596,80393,[(166,80393)])]),1,204164587144,1777622282859,[(262,244005385193),(61292,1777622282859)])]),1,517510897961262,1193101809361839,[(666,1193101809361839)])]),1,209676815915984917,51799459145034935,[(160,51799459145034935)])])
private theorem pc_78_ok : checkPC pc_78 = true := by rfl
private theorem case_78 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 78 ∧ Nat.Prime (x ^ 8 + (2 * 78 + 1 - x) ^ 8) := by
  refine ⟨2, by omega, by omega, ?_⟩
  have heq : 2 ^ 8 + (2 * 78 + 1 - 2) ^ 8 = pc_78.val := by rfl
  rw [heq]; exact checkPC_sound pc_78 pc_78_ok

private def pc_79 : PC := (.P 5159688515804897 2 [(18,262144),(21685,2302708470024888),(39202,4887417122890628),(57056,1)] [((.P 11160813049 2 [(2,4),(39228,6980506412),(32248,1)] [((.P 107 2 [(106,1)] [((.L 53),1,36,4,[(2,4)])]),1,1981738252,5502485364,[(1591,3967794722),(38888,5502485364)]),((.P 56443 2 [(56442,1)] [((.P 409 11 [(408,1)] [((.L 2),3,204,408,[(204,408)]),((.L 17),1,392,25,[(24,25)])]),1,9205,21266,[(138,21266)])]),1,285146943,5116369955,[(3,8),(1128,5116369955)])]),1,1661945158814975,3849657526878088,[(7,128),(3552,3849657526878088)])])
private theorem pc_79_ok : checkPC pc_79 = true := by rfl
private theorem case_79 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 79 ∧ Nat.Prime (x ^ 8 + (2 * 79 + 1 - x) ^ 8) := by
  refine ⟨68, by omega, by omega, ?_⟩
  have heq : 68 ^ 8 + (2 * 79 + 1 - 68) ^ 8 = pc_79.val := by rfl
  rw [heq]; exact checkPC_sound pc_79 pc_79_ok

private def pc_80 : PC := (.P 184884265870793857 2 [(656,94696537977922423),(55106,114586253640763865),(40905,66836367103739120),(40064,1)] [((.P 6029 2 [(6028,1)] [((.P 137 2 [(136,1)] [((.L 17),1,36,119,[(8,119)])]),1,1592,1406,[(44,1406)])]),1,60134149505160339,97401402708647001,[(7139,177323855340603087),(61868,15129184078126674),(44672,97401402708647001)]),((.P 23371063 2 [(356,22291808),(40246,1)] [((.P 27239 2 [(27238,1)] [((.P 13619 2 [(13618,1)] [((.P 619 2 [(618,1)] [((.P 103 2 [(102,1)] [((.L 17),1,18,64,[(6,64)])]),1,226,64,[(6,64)])]),1,5112,13271,[(22,13271)])]),1,9080,4,[(2,4)])]),1,258370,20851237,[(858,20851237)])]),1,23134054724968123,72278694386437435,[(1,2),(55173,101298543449956303),(34688,72278694386437435)])])
private theorem pc_80_ok : checkPC pc_80 = true := by rfl
private theorem case_80 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 80 ∧ Nat.Prime (x ^ 8 + (2 * 80 + 1 - x) ^ 8) := by
  refine ⟨17, by omega, by omega, ?_⟩
  have heq : 17 ^ 8 + (2 * 80 + 1 - 17) ^ 8 = pc_80.val := by rfl
  rw [heq]; exact checkPC_sound pc_80 pc_80_ok

private def pc_81 : PC := (.P 388379855336470241 2 [(1379,13746347597921063),(52587,355834352417939024),(45887,244969635934683635),(30432,1)] [((.P 2971082124667 2 [(691,1183306610210),(49739,2109647811017),(28026,1)] [((.P 165060118037 2 [(38,109817788907),(28249,25927320268),(34324,1)] [((.P 5701 2 [(5700,1)] [((.L 5),2,421,326,[(1140,326)]),((.L 19),1,4625,3482,[(300,3482)])]),1,91977145170,9911482240,[(441,36239237657),(51460,9911482240)]),((.P 38707 2 [(38706,1)] [((.P 6451 2 [(6450,1)] [((.L 5),2,3746,2424,[(1290,2424)]),((.L 43),1,2317,4478,[(150,4478)])]),1,3072,64,[(6,64)])]),1,81482393258,144499209223,[(65,101784869249),(4508,144499209223)])]),1,2259998126614,262144,[(18,262144)])]),1,253588179364887189,111264370006105311,[(1,2),(65184,111264370006105311)])])
private theorem pc_81_ok : checkPC pc_81 = true := by rfl
private theorem case_81 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 81 ∧ Nat.Prime (x ^ 8 + (2 * 81 + 1 - x) ^ 8) := by
  refine ⟨5, by omega, by omega, ?_⟩
  have heq : 5 ^ 8 + (2 * 81 + 1 - 5) ^ 8 = pc_81.val := by rfl
  rw [heq]; exact checkPC_sound pc_81 pc_81_ok

private def pc_82 : PC := (.P 165312982309900097 2 [(587,71499708828284172),(20296,86231552421998754),(4951,125250213757999056),(36672,1)] [((.P 6571 2 [(6570,1)] [((.L 3),2,3183,3591,[(2190,3591)]),((.L 73),1,5878,3680,[(90,3680)])]),1,14170015343656750,96664160262821714,[(5857,56895161004562111),(35715,60214394482527784),(60864,96664160262821714)]),((.P 10957 2 [(10956,1)] [((.L 11),1,7368,10439,[(996,10439)]),((.L 83),1,10724,1835,[(132,1835)])]),1,599907949012637,159841543769215020,[(3512,1576873937555908),(53496,33362794269420138),(19520,159841543769215020)]),((.P 25247 2 [(25246,1)] [((.P 971 2 [(970,1)] [((.L 97),1,915,53,[(10,53)])]),1,4775,2338,[(26,2338)])]),1,94157524593033847,79527026242631907,[(1524,113582872097537473),(35043,25686662919355765),(26816,79527026242631907)])])
private theorem pc_82_ok : checkPC pc_82 = true := by rfl
private theorem case_82 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 82 ∧ Nat.Prime (x ^ 8 + (2 * 82 + 1 - x) ^ 8) := by
  refine ⟨23, by omega, by omega, ?_⟩
  have heq : 23 ^ 8 + (2 * 82 + 1 - 23) ^ 8 = pc_82.val := by rfl
  rw [heq]; exact checkPC_sound pc_82 pc_82_ok

private def pc_83 : PC := (.P 300283485802190017 2 [(1066,296132071007976633),(53821,102932568774234993),(18215,38196652462193460),(54464,1)] [((.P 1177031059 2 [(17960,995295922),(4498,1)] [((.P 103 2 [(102,1)] [((.L 17),1,18,64,[(6,64)])]),1,116285603,11240936,[(174,236618272),(24222,11240936)]),((.P 827 2 [(826,1)] [((.L 59),1,453,671,[(14,671)])]),1,1077156473,616578330,[(21,2097152),(46998,616578330)])]),1,139814313525764561,284092915245114648,[(3892,193736086301421694),(53312,284092915245114648)])])
private theorem pc_83_ok : checkPC pc_83 = true := by rfl
private theorem case_83 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 83 ∧ Nat.Prime (x ^ 8 + (2 * 83 + 1 - x) ^ 8) := by
  refine ⟨14, by omega, by omega, ?_⟩
  have heq : 14 ^ 8 + (2 * 83 + 1 - 14) ^ 8 = pc_83.val := by rfl
  rw [heq]; exact checkPC_sound pc_83 pc_83_ok

private def pc_84 : PC := (.P 218041312343025697 2 [(774,59969342524336228),(41835,105831277829204333),(6288,205639114280099050),(59424,1)] [((.P 524178091447 2 [(122,218918287155),(2930,357084778451),(60854,1)] [((.P 3798391967 2 [(57958,1331396572),(56478,1)] [((.P 31387 2 [(31386,1)] [((.P 5231 2 [(5230,1)] [((.P 523 2 [(522,1)] [((.L 29),1,231,121,[(18,121)])]),1,496,1024,[(10,1024)])]),1,14448,64,[(6,64)])]),1,2650458312,2565136722,[(1,2),(55482,2565136722)]),((.P 60509 2 [(60508,1)] [((.P 2161 7 [(2160,1)] [((.L 2),4,1080,2160,[(1080,2160)]),((.L 3),3,522,593,[(720,593)])]),1,33442,17532,[(28,17532)])]),1,1819027628,2266025609,[(62774,2266025609)])]),1,318000453455,274504085690,[(138,274504085690)])]),1,92661821367554835,173490526080147738,[(6,64),(22752,173490526080147738)])])
private theorem pc_84_ok : checkPC pc_84 = true := by rfl
private theorem case_84 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 84 ∧ Nat.Prime (x ^ 8 + (2 * 84 + 1 - x) ^ 8) := by
  refine ⟨22, by omega, by omega, ?_⟩
  have heq : 22 ^ 8 + (2 * 84 + 1 - 22) ^ 8 = pc_84.val := by rfl
  rw [heq]; exact checkPC_sound pc_84 pc_84_ok

private def pc_85 : PC := (.P 523300059821438657 2 [(1859,297218167542669737),(8865,471760530862100630),(49304,348285017122182669),(63168,1)] [((.P 8176563434709979 2 [(29,536870912),(3210,5344998519766612),(34562,1610668421246603),(25562,1)] [((.P 17698189252619 2 [(4120,3883902492480),(44616,7626615621798),(38922,1)] [((.P 223 2 [(222,1)] [((.L 37),1,177,64,[(6,64)])]),1,9130541246082,17267314871275,[(18,262144),(31351,7745569561773),(46902,17267314871275)]),((.P 751 2 [(750,1)] [((.L 5),3,732,80,[(150,80)])]),1,1173397379873,13345667450549,[(5,32),(31911,10392449083119),(8342,13345667450549)]),((.P 1951 2 [(1950,1)] [((.L 5),2,725,1142,[(390,1142)]),((.L 13),1,1544,1650,[(150,1650)])]),1,17681797613879,7460390078713,[(2,4),(7345,10820066467716),(46006,7460390078713)])]),1,2071236019664747,5987925212148743,[(462,5987925212148743)])]),1,351210106865943022,131241979959198621,[(64,131241979959198621)])])
private theorem pc_85_ok : checkPC pc_85 = true := by rfl
private theorem case_85 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 85 ∧ Nat.Prime (x ^ 8 + (2 * 85 + 1 - x) ^ 8) := by
  refine ⟨7, by omega, by omega, ?_⟩
  have heq : 7 ^ 8 + (2 * 85 + 1 - 7) ^ 8 = pc_85.val := by rfl
  rw [heq]; exact checkPC_sound pc_85 pc_85_ok

private def pc_86 : PC := (.P 300283509926400961 2 [(1066,259480677420930692),(53826,69505102955409731),(58642,41221773666157872),(5056,1)] [((.P 3049 2 [(3048,1)] [((.P 127 3 [(126,1)] [((.L 3),2,6,107,[(42,107)]),((.L 7),1,85,4,[(18,4)])]),1,445,1618,[(24,1618)])]),1,151805061319852319,294921406949623628,[(22930,63135082496213492),(35097,204183664323614766),(56768,294921406949623628)]),((.P 74719213 2 [(1140,55332851),(8172,1)] [((.P 9011 2 [(9010,1)] [((.L 17),1,5686,5058,[(530,5058)]),((.L 53),1,7138,1401,[(170,1401)])]),1,5239973,21111396,[(8292,21111396)])]),1,46421255466187444,92812065589707883,[(61322,233214761683414173),(27328,92812065589707883)])])
private theorem pc_86_ok : checkPC pc_86 = true := by rfl
private theorem case_86 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 86 ∧ Nat.Prime (x ^ 8 + (2 * 86 + 1 - x) ^ 8) := by
  refine ⟨20, by omega, by omega, ?_⟩
  have heq : 20 ^ 8 + (2 * 86 + 1 - 20) ^ 8 = pc_86.val := by rfl
  rw [heq]; exact checkPC_sound pc_86 pc_86_ok

private def pc_87 : PC := (.P 156227637581718817 2 [(555,39257622620732445),(2101,135019915362907008),(27176,142358749027124195),(9504,1)] [((.P 6844483 2 [(104,1389719),(28738,1)] [((.L 43),1,1207807,2334626,[(2,4),(28102,2334626)]),((.P 239 2 [(238,1)] [((.L 17),1,104,132,[(14,132)])]),1,2992064,5620018,[(28638,5620018)])]),1,62356847372277989,95989088248740299,[(5,32),(20607,23646003664907922),(1120,95989088248740299)]),((.P 237763937 2 [(3627,219773082),(64864,1)] [((.P 140191 2 [(2,4),(9118,1)] [((.P 4673 2 [(4672,1)] [((.L 73),1,1356,4450,[(64,4450)])]),1,42507,18955,[(30,18955)])]),1,129274005,235726467,[(1696,235726467)])]),1,141406329885308144,149780266498326646,[(10026,15828633282299367),(6432,149780266498326646)])])
private theorem pc_87_ok : checkPC pc_87 = true := by rfl
private theorem case_87 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 87 ∧ Nat.Prime (x ^ 8 + (2 * 87 + 1 - x) ^ 8) := by
  refine ⟨34, by omega, by omega, ?_⟩
  have heq : 34 ^ 8 + (2 * 87 + 1 - 34) ^ 8 = pc_87.val := by rfl
  rw [heq]; exact checkPC_sound pc_87 pc_87_ok

private def pc_88 : PC := (.P 697575744105764801 2 [(2478,98628342118728864),(18801,639004513768570766),(32602,32935574328248989),(22464,1)] [((.P 613 2 [(612,1)] [((.L 3),2,182,65,[(204,65)]),((.L 17),1,197,586,[(36,586)])]),1,43953214329754804,578525341614026394,[(4,16),(2810,2094643917938773),(22183,486924648029612552),(40128,578525341614026394)]),((.P 67434473 2 [(1028,55597537),(63464,1)] [((.P 25621 2 [(25620,1)] [((.L 7),1,5716,4694,[(3660,4694)]),((.L 61),1,7515,16618,[(420,16618)])]),1,32904779,60967232,[(2632,60967232)])]),1,413466592786347757,34293522335698566,[(2,4),(26772,576846058717304630),(33216,34293522335698566)])])
private theorem pc_88_ok : checkPC pc_88 = true := by rfl
private theorem case_88 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 88 ∧ Nat.Prime (x ^ 8 + (2 * 88 + 1 - x) ^ 8) := by
  refine ⟨7, by omega, by omega, ?_⟩
  have heq : 7 ^ 8 + (2 * 88 + 1 - 7) ^ 8 = pc_88.val := by rfl
  rw [heq]; exact checkPC_sound pc_88 pc_88_ok

private def pc_89 : PC := (.P 802359178477771297 2 [(2850,548193948265922283),(36203,591980918927309906),(63345,508942040613522003),(6688,1)] [((.P 6800576166919 2 [(1583,2047080941210),(25069,131919039214),(15366,1)] [((.P 7621 2 [(7620,1)] [((.P 127 3 [(126,1)] [((.L 3),2,6,107,[(42,107)]),((.L 7),1,85,4,[(18,4)])]),1,597,4737,[(60,4737)])]),1,960728678264,2942166972565,[(13616,9898275182),(8782,2942166972565)]),((.P 390353 2 [(5,32),(62672,1)] [((.P 787 2 [(786,1)] [((.P 131 2 [(130,1)] [((.L 13),1,110,107,[(10,107)])]),1,25,64,[(6,64)])]),1,257384,307072,[(496,307072)])]),1,644852446904,4572526553837,[(265,5557294977697),(54566,4572526553837)])]),1,5388303931990922,400619496542517764,[(1,2),(52448,400619496542517764)])])
private theorem pc_89_ok : checkPC pc_89 = true := by rfl
private theorem case_89 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 89 ∧ Nat.Prime (x ^ 8 + (2 * 89 + 1 - x) ^ 8) := by
  refine ⟨6, by omega, by omega, ?_⟩
  have heq : 6 ^ 8 + (2 * 89 + 1 - 6) ^ 8 = pc_89.val := by rfl
  rw [heq]; exact checkPC_sound pc_89 pc_89_ok

private def pc_90 : PC := (.P 920664383502546401 2 [(3270,561391675800339742),(56161,581582069234733119),(5,803565759769605227),(62944,1)] [((.P 2556373 2 [(39,131119),(468,1)] [((.P 2341 5 [(2340,1)] [((.L 3),2,411,1106,[(780,1106)]),((.L 13),1,833,164,[(180,164)])]),1,78763,1494,[(1092,1494)])]),1,70920240935282096,475897714088201904,[(83,293126881933867796),(55885,415977366625609041),(11872,475897714088201904)]),((.P 450180971 2 [(6869,83148917),(14186,1)] [((.P 45018097 2 [(686,35468599),(60400,1)] [((.P 937877 2 [(14,16384),(20372,1)] [((.P 6337 5 [(6336,1)] [((.L 2),6,3168,6336,[(3168,6336)]),((.L 11),1,1179,44,[(576,44)])]),1,711885,354004,[(148,354004)])]),1,35551893,489611,[(48,489611)])]),1,447980673,1024,[(10,1024)])]),1,737141757378317993,915420994497388202,[(31205,368511383139415399),(47520,915420994497388202)])])
private theorem pc_90_ok : checkPC pc_90 = true := by rfl
private theorem case_90 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 90 ∧ Nat.Prime (x ^ 8 + (2 * 90 + 1 - x) ^ 8) := by
  refine ⟨5, by omega, by omega, ?_⟩
  have heq : 5 ^ 8 + (2 * 90 + 1 - 5) ^ 8 = pc_90.val := by rfl
  rw [heq]; exact checkPC_sound pc_90 pc_90_ok

private def pc_91 : PC := (.P 498311439918121121 2 [(1770,301659331456595486),(23453,404106111118188118),(19413,498277309935467146),(16544,1)] [((.P 1203195583 2 [(18359,1153472582),(20158,1)] [((.P 193 5 [(192,1)] [((.L 2),6,96,192,[(96,192)])]),1,899945260,7108342,[(95,103040976),(8254,7108342)]),((.P 7369 2 [(7368,1)] [((.P 307 5 [(306,1)] [((.L 3),2,210,289,[(102,289)]),((.L 17),1,142,81,[(18,81)])]),1,5027,5372,[(24,5372)])]),1,881327638,356124531,[(2,4),(32206,356124531)])]),1,309072650263278500,190216152631102531,[(6319,334261753745785350),(34656,190216152631102531)])])
private theorem pc_91_ok : checkPC pc_91 = true := by rfl
private theorem case_91 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 91 ∧ Nat.Prime (x ^ 8 + (2 * 91 + 1 - x) ^ 8) := by
  refine ⟨20, by omega, by omega, ?_⟩
  have heq : 20 ^ 8 + (2 * 91 + 1 - 20) ^ 8 = pc_91.val := by rfl
  rw [heq]; exact checkPC_sound pc_91 pc_91_ok

private def pc_92 : PC := (.P 1203846470694795937 2 [(4276,154645514430638705),(60412,185924317905196325),(41438,776386101036617079),(64160,1)] [((.P 94741909 2 [(1445,53681578),(42388,1)] [((.P 7895159 2 [(120,5177882),(30838,1)] [((.P 3947579 2 [(60,112896),(15418,1)] [((.P 19163 2 [(19162,1)] [((.L 13),1,18356,5890,[(1474,5890)]),((.L 67),1,16250,13000,[(286,13000)])]),1,3353469,2250030,[(206,2250030)])]),1,2631720,4,[(2,4)])]),1,60292409,4096,[(12,4096)])]),1,228956211381925542,893677553103760924,[(2,4),(62815,371043910848506843),(10272,893677553103760924)]),((.P 132360299 2 [(2019,84224778),(43114,1)] [((.P 93607 2 [(1,2),(28070,1)] [((.P 15601 7 [(15600,1)] [((.L 2),4,7800,15600,[(7800,15600)]),((.L 5),2,463,8189,[(3120,8189)])]),1,34174,64,[(6,64)])]),1,5347958,72951517,[(1414,72951517)])]),1,168242306297677124,338840295274691993,[(2,4),(7710,640171055192519632),(6112,338840295274691993)])])
private theorem pc_92_ok : checkPC pc_92 = true := by rfl
private theorem case_92 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 92 ∧ Nat.Prime (x ^ 8 + (2 * 92 + 1 - x) ^ 8) := by
  refine ⟨3, by omega, by omega, ?_⟩
  have heq : 3 ^ 8 + (2 * 92 + 1 - 3) ^ 8 = pc_92.val := by rfl
  rw [heq]; exact checkPC_sound pc_92 pc_92_ok

private def pc_93 : PC := (.P 1151936657825180257 2 [(4092,517267705431840762),(32841,235757392432326489),(32107,576823397703111084),(43616,1)] [((.P 130973 2 [(1,2),(65436,1)] [((.P 137 2 [(136,1)] [((.L 17),1,36,119,[(8,119)])]),1,118134,1725,[(956,1725)]),((.P 239 2 [(238,1)] [((.L 17),1,104,132,[(14,132)])]),1,65608,65757,[(548,65757)])]),1,679815901667273911,312853847104949226,[(2047,1077924282752099858),(52250,156226935560339898),(46560,312853847104949226)]),((.P 644867 2 [(9,512),(55042,1)] [((.P 322433 3 [(4,81),(60288,1)] [((.L 2),7,161216,322432,[(2,9),(30144,322432)]),((.P 229 2 [(228,1)] [((.L 19),1,212,203,[(12,203)])]),1,165045,36510,[(1408,36510)])]),1,214956,4,[(2,4)])]),1,864247070441761060,126748033029191333,[(415,441742280028640826),(59588,1043009175132387368),(60960,126748033029191333)])])
private theorem pc_93_ok : checkPC pc_93 = true := by rfl
private theorem case_93 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 93 ∧ Nat.Prime (x ^ 8 + (2 * 93 + 1 - x) ^ 8) := by
  refine ⟨6, by omega, by omega, ?_⟩
  have heq : 6 ^ 8 + (2 * 93 + 1 - 6) ^ 8 = pc_93.val := by rfl
  rw [heq]; exact checkPC_sound pc_93 pc_93_ok

private def pc_94 : PC := (.P 765997900368616577 2 [(2721,673523590038803258),(24328,265047096442019957),(11818,284663993613301898),(40064,1)] [((.P 352021093919401 2 [(1,2),(16425,63052664343014),(19521,81871273632667),(43688,1)] [((.P 586701823199 2 [(136,576778757678),(39463,320026205486),(23774,1)] [((.P 293350911599 2 [(68,113677986403),(19731,15789801398),(44654,1)] [((.P 5036413 2 [(76,2751351),(55676,1)] [((.P 419701 2 [(6,64),(26484,1)] [((.P 1399 2 [(1398,1)] [((.P 233 2 [(232,1)] [((.L 29),1,53,23,[(8,23)])]),1,644,64,[(6,64)])]),1,267079,33135,[(300,33135)])]),1,3699519,4096,[(12,4096)])]),1,95281866880,252415925240,[(58246,252415925240)])]),1,195567274400,4,[(2,4)])]),1,256936763642359,203112695051629,[(600,203112695051629)])]),1,128884911907200501,52225759437358620,[(2176,52225759437358620)])])
private theorem pc_94_ok : checkPC pc_94 = true := by rfl
private theorem case_94 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 94 ∧ Nat.Prime (x ^ 8 + (2 * 94 + 1 - x) ^ 8) := by
  refine ⟨17, by omega, by omega, ?_⟩
  have heq : 17 ^ 8 + (2 * 94 + 1 - 17) ^ 8 = pc_94.val := by rfl
  rw [heq]; exact checkPC_sound pc_94 pc_94_ok

private def pc_95 : PC := (.P 1628150074335205537 2 [(5784,1328197817623297506),(23005,1459551685282095457),(50630,1298433207783963418),(39072,1)] [((.P 396719 2 [(6,64),(3502,1)] [((.P 659 2 [(658,1)] [((.L 47),1,308,568,[(14,568)])]),1,184330,385918,[(602,385918)])]),1,476953008340340135,297450698166302538,[(955,1524972251747976902),(35778,708760524636525211),(47456,297450698166302538)]),((.P 837931 2 [(12,4096),(51498,1)] [((.L 31),1,546903,187262,[(27030,187262)]),((.L 53),1,438137,250858,[(15810,250858)])]),1,191238922444032109,1187156665079452335,[(452,189436045789848302),(26468,898012525205443615),(14816,1187156665079452335)])])
private theorem pc_95_ok : checkPC pc_95 = true := by rfl
private theorem case_95 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 95 ∧ Nat.Prime (x ^ 8 + (2 * 95 + 1 - x) ^ 8) := by
  refine ⟨2, by omega, by omega, ?_⟩
  have heq : 2 ^ 8 + (2 * 95 + 1 - 2) ^ 8 = pc_95.val := by rfl
  rw [heq]; exact checkPC_sound pc_95 pc_95_ok

private def pc_96 : PC := (.P 802359204076091681 2 [(2850,546802130001083904),(36209,410917008967987983),(60728,336723203113230171),(31008,1)] [((.P 9267532097 2 [(2,4),(10339,1563917901),(20800,1)] [((.P 353 3 [(352,1)] [((.L 2),5,176,352,[(176,352)])]),1,5232624488,538908064,[(400,7444014793),(39232,538908064)]),((.P 4229 2 [(4228,1)] [((.P 151 3 [(150,1)] [((.L 5),2,138,59,[(30,59)])]),1,3555,3910,[(28,3910)])]),1,6474253684,2356644256,[(33,8589934592),(28736,2356644256)])]),1,709506595518973914,447052058615541425,[(1321,764878953421553514),(4384,447052058615541425)])])
private theorem pc_96_ok : checkPC pc_96 = true := by rfl
private theorem case_96 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 96 ∧ Nat.Prime (x ^ 8 + (2 * 96 + 1 - x) ^ 8) := by
  refine ⟨20, by omega, by omega, ?_⟩
  have heq : 20 ^ 8 + (2 * 96 + 1 - 20) ^ 8 = pc_96.val := by rfl
  rw [heq]; exact checkPC_sound pc_96 pc_96_ok

private def pc_97 : PC := (.P 1053960293183681057 2 [(3744,524457317277050862),(27469,204856353531588410),(29332,673002859655212527),(29216,1)] [((.P 2267392817 2 [(34597,2172053860),(43824,1)] [((.L 19),1,230123977,1575011871,[(1820,1202467052),(60944,1575011871)]),((.P 33749 2 [(33748,1)] [((.L 13),1,3819,25991,[(2596,25991)]),((.L 59),1,29548,25612,[(572,25612)])]),1,1792581280,1701217233,[(1,2),(1648,1701217233)])]),1,290501921328807615,968531142027472010,[(7092,189380608561268605),(52256,968531142027472010)])])
private theorem pc_97_ok : checkPC pc_97 = true := by rfl
private theorem case_97 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 97 ∧ Nat.Prime (x ^ 8 + (2 * 97 + 1 - x) ^ 8) := by
  refine ⟨16, by omega, by omega, ?_⟩
  have heq : 16 ^ 8 + (2 * 97 + 1 - 16) ^ 8 = pc_97.val := by rfl
  rw [heq]; exact checkPC_sound pc_97 pc_97_ok

private def pc_98 : PC := (.P 1560496482708215617 2 [(5543,867932867975908877),(65352,55970216419181746),(32017,84844615792729843),(55104,1)] [((.P 20469775691 2 [(4,16),(50199,12896829236),(64842,1)] [((.P 22494259 2 [(343,17260603),(15410,1)] [((.P 1249681 2 [(19,524288),(4496,1)] [((.L 41),1,1227095,498800,[(30480,498800)]),((.P 127 3 [(126,1)] [((.L 3),2,6,107,[(42,107)]),((.L 7),1,85,4,[(18,4)])]),1,553329,302847,[(9840,302847)])]),1,21453137,262144,[(18,262144)])]),1,9380641622,3707573776,[(910,3707573776)])]),1,1018255254766725893,1237448600850716289,[(1163,535915591281244654),(15808,1237448600850716289)])])
private theorem pc_98_ok : checkPC pc_98 = true := by rfl
private theorem case_98 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 98 ∧ Nat.Prime (x ^ 8 + (2 * 98 + 1 - x) ^ 8) := by
  refine ⟨9, by omega, by omega, ?_⟩
  have heq : 9 ^ 8 + (2 * 98 + 1 - 9) ^ 8 = pc_98.val := by rfl
  rw [heq]; exact checkPC_sound pc_98 pc_98_ok

private def pc_99 : PC := (.P 2090628617375456161 2 [(7427,1008762279052749145),(26534,1225055819113857921),(40942,358134728552953272),(7072,1)] [((.P 4355476286198867 2 [(15,32768),(31048,3373747275648911),(22749,3056592124965650),(54354,1)] [((.P 1929163 2 [(29,563598),(28618,1)] [((.P 6841 2 [(6840,1)] [((.L 3),2,3624,2808,[(2280,2808)]),((.L 19),1,6015,324,[(360,324)])]),1,1893936,1400858,[(282,1400858)])]),1,2055364893207445,1241817618388320,[(34449,2859495589550067),(52918,1241817618388320)]),((.P 2026663 2 [(30,1637097),(60582,1)] [((.P 30707 2 [(30706,1)] [((.P 1181 2 [(1180,1)] [((.L 59),1,247,1029,[(20,1029)])]),1,11012,14069,[(26,14069)])]),1,1380087,827218,[(66,827218)])]),1,1000270518842906,998760203461836,[(32792,3950183681301059),(31070,998760203461836)])]),1,787986319171160685,1105793448944245382,[(480,1105793448944245382)])])
private theorem pc_99_ok : checkPC pc_99 = true := by rfl
private theorem case_99 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 99 ∧ Nat.Prime (x ^ 8 + (2 * 99 + 1 - x) ^ 8) := by
  refine ⟨4, by omega, by omega, ?_⟩
  have heq : 4 ^ 8 + (2 * 99 + 1 - 4) ^ 8 = pc_99.val := by rfl
  rw [heq]; exact checkPC_sound pc_99 pc_99_ok

private def pc_100 : PC := (.P 576589063302985121 2 [(2048,397937255137956700),(29874,313952714428940553),(48012,532880358049551721),(46496,1)] [((.P 67798273769 2 [(15,32768),(51479,26685474838),(36584,1)] [((.P 10247623 2 [(156,2849623),(24006,1)] [((.L 41),1,2062437,7141846,[(3,8),(53334,7141846)]),((.P 541 2 [(540,1)] [((.L 3),3,317,129,[(180,129)])]),1,9530640,3510574,[(18942,3510574)])]),1,52399287691,37671081059,[(6616,37671081059)])]),1,370636567368782001,98621440437319343,[(129,506255549313738174),(50336,98621440437319343)])])
private theorem pc_100_ok : checkPC pc_100 = true := by rfl
private theorem case_100 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 100 ∧ Nat.Prime (x ^ 8 + (2 * 100 + 1 - x) ^ 8) := by
  refine ⟨35, by omega, by omega, ?_⟩
  have heq : 35 ^ 8 + (2 * 100 + 1 - 35) ^ 8 = pc_100.val := by rfl
  rw [heq]; exact checkPC_sound pc_100 pc_100_ok

theorem OMA.solution : OMA.R_OeisA218656_conjecture_3_R2.H1 := by
  intro n hn1 hn100 hexc
  interval_cases n
  · exact case_1
  · exact case_2
  · simp at hexc
  · simp at hexc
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
  · simp at hexc
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
  · exact case_33
  · exact case_34
  · exact case_35
  · simp at hexc
  · simp at hexc
  · exact case_38
  · exact case_39
  · exact case_40
  · exact case_41
  · exact case_42
  · exact case_43
  · exact case_44
  · exact case_45
  · exact case_46
  · exact case_47
  · exact case_48
  · exact case_49
  · exact case_50
  · exact case_51
  · simp at hexc
  · exact case_53
  · exact case_54
  · exact case_55
  · exact case_56
  · exact case_57
  · exact case_58
  · exact case_59
  · exact case_60
  · exact case_61
  · exact case_62
  · exact case_63
  · exact case_64
  · exact case_65
  · exact case_66
  · exact case_67
  · exact case_68
  · exact case_69
  · exact case_70
  · exact case_71
  · exact case_72
  · exact case_73
  · exact case_74
  · exact case_75
  · exact case_76
  · exact case_77
  · exact case_78
  · exact case_79
  · exact case_80
  · exact case_81
  · exact case_82
  · exact case_83
  · exact case_84
  · exact case_85
  · exact case_86
  · exact case_87
  · exact case_88
  · exact case_89
  · exact case_90
  · exact case_91
  · exact case_92
  · exact case_93
  · exact case_94
  · exact case_95
  · exact case_96
  · exact case_97
  · exact case_98
  · exact case_99
  · exact case_100
