import OMAStatements.S_mo_75948

namespace OMA.S_mo_75948

/-! ### Basic CRing Lemmas -/

section CRingLemmas
variable (C : CRing)

private lemma cr_add_zero (a : C.R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

private lemma cr_add_right_neg (a : C.R) : C.add a (C.neg a) = C.zero := by
  rw [C.add_comm, C.add_left_neg]

private lemma cr_add_left_cancel {a b c : C.R} (h : C.add a b = C.add a c) : b = c := by
  have h1 := congrArg (C.add (C.neg a)) h
  rw [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at h1
  exact h1

private lemma cr_neg_zero : C.neg C.zero = C.zero := by
  have h := C.add_left_neg C.zero
  rw [cr_add_zero] at h
  exact h

private lemma cr_neg_neg (a : C.R) : C.neg (C.neg a) = a := by
  apply cr_add_left_cancel C (a := C.neg a)
  rw [cr_add_right_neg, C.add_left_neg]

private lemma cr_neg_add (a b : C.R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  apply cr_add_left_cancel C (a := C.add a b)
  rw [cr_add_right_neg, C.add_assoc, ← C.add_assoc b, C.add_comm b (C.neg a),
      C.add_assoc (C.neg a), cr_add_right_neg, cr_add_zero, cr_add_right_neg]

private lemma cr_mul_one (a : C.R) : C.mul a C.one = a := by
  rw [C.mul_comm, C.one_mul]

private lemma cr_right_distrib (a b c : C.R) :
    C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

private lemma cr_mul_zero (a : C.R) : C.mul a C.zero = C.zero := by
  apply cr_add_left_cancel C (a := C.mul a C.zero)
  rw [← C.left_distrib, C.zero_add, cr_add_zero]

private lemma cr_zero_mul (a : C.R) : C.mul C.zero a = C.zero := by
  rw [C.mul_comm, cr_mul_zero]

private lemma cr_mul_neg (a b : C.R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  apply cr_add_left_cancel C (a := C.mul a b)
  rw [← C.left_distrib, cr_add_right_neg, cr_mul_zero, cr_add_right_neg]

private lemma cr_neg_mul (a b : C.R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, cr_mul_neg, C.mul_comm]

private lemma cr_neg_one_mul (a : C.R) : C.mul (C.neg C.one) a = C.neg a := by
  rw [cr_neg_mul, C.one_mul]

private lemma cr_sub_eq_add_neg (a b : C.R) : crSub C a b = C.add a (C.neg b) := rfl

private lemma cr_eq_sub_of_add_eq {a b c : C.R} (h : C.add a b = c) : a = crSub C c b := by
  rw [← h, cr_sub_eq_add_neg, C.add_assoc, cr_add_right_neg, cr_add_zero]

private lemma cr_add4 (a b c d : C.R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc, ← C.add_assoc b c d, C.add_comm b c, C.add_assoc c b d, ← C.add_assoc]

end CRingLemmas

/-! ### Part 1: Fundamental q-Expansion Operator Identities -/

private lemma part1a (C : CRing) (l : Nat) (f : QExp C) (hl : 1 ≤ l) :
    opU C l (opV C l f) = f := by
  funext n
  dsimp only [opU, opV]
  have hdvd : l ∣ l * n := Nat.dvd_mul_right l n
  rw [if_pos hdvd, Nat.mul_div_cancel_left n (by omega)]

private lemma part1b (C : CRing) (p l : Nat) (cp : C.R) (f : QExp C)
    (hp : 1 ≤ p) (hl : 1 ≤ l) (hcop : Nat.gcd p l = 1) :
    opT C p cp (opV C l f) = opV C l (opT C p cp f) := by
  funext n
  dsimp only [opT, qAdd, qSmul, opU, opV]
  by_cases hln : l ∣ n
  · have hlpn : l ∣ p * n := Nat.dvd_trans hln (Nat.dvd_mul_left n p)
    rw [if_pos hlpn, if_pos hln]
    have hdiv1 : p * n / l = p * (n / l) := by
      rcases hln with ⟨k, rfl⟩
      rw [← Nat.mul_assoc, Nat.mul_comm p l, Nat.mul_assoc,
          Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv1]
    congr 1
    by_cases hpn : p ∣ n
    · have hpnl : p ∣ n / l := by
        rcases hln with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left k (by omega)]
        exact (Nat.Coprime.dvd_of_dvd_mul_left hcop) hpn
      have hlnp : l ∣ n / p := by
        rcases hpn with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left k (by omega)]
        exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp hcop)) hln
      rw [if_pos hpn, if_pos hlnp, if_pos hpnl, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
          Nat.mul_comm p l]
    · have hnpnl : ¬ (p ∣ n / l) := by
        intro h
        apply hpn
        rcases hln with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left k (by omega)] at h
        exact Nat.dvd_trans h (Nat.dvd_mul_left k l)
      rw [if_neg hpn, if_neg hnpnl]
  · have hnlpn : ¬ (l ∣ p * n) := by
      intro h
      exact hln ((Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp hcop)) h)
    rw [if_neg hnlpn, if_neg hln]
    by_cases hpn : p ∣ n
    · have hnlnp : ¬ (l ∣ n / p) := by
        intro h
        apply hln
        rcases hpn with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left k (by omega)] at h
        exact Nat.dvd_trans h (Nat.dvd_mul_left k p)
      rw [if_pos hpn, if_neg hnlnp, cr_mul_zero, C.zero_add]
    · rw [if_neg hpn, cr_mul_zero, C.zero_add]

/-! ### Part 2: Oldform Space V_f = span{f, V_l f} -/

private lemma opU_add (C : CRing) (l : Nat) (f g : QExp C) :
    opU C l (qAdd C f g) = qAdd C (opU C l f) (opU C l g) := rfl

private lemma opU_smul (C : CRing) (l : Nat) (c : C.R) (f : QExp C) :
    opU C l (qSmul C c f) = qSmul C c (opU C l f) := rfl

private lemma opV_add (C : CRing) (l : Nat) (f g : QExp C) :
    opV C l (qAdd C f g) = qAdd C (opV C l f) (opV C l g) := by
  funext n; dsimp only [opV, qAdd]
  split
  · rfl
  · exact (C.zero_add C.zero).symm

private lemma opV_smul (C : CRing) (l : Nat) (c : C.R) (f : QExp C) :
    opV C l (qSmul C c f) = qSmul C c (opV C l f) := by
  funext n; dsimp only [opV, qSmul]
  split
  · rfl
  · exact (cr_mul_zero C c).symm

private lemma opT_add (C : CRing) (p : Nat) (cp : C.R) (f g : QExp C) :
    opT C p cp (qAdd C f g) = qAdd C (opT C p cp f) (opT C p cp g) := by
  funext n; dsimp only [opT, qAdd, qSmul, opU]
  rw [opV_add, qAdd, C.left_distrib, cr_add4]

private lemma opT_smul (C : CRing) (p : Nat) (cp c : C.R) (f : QExp C) :
    opT C p cp (qSmul C c f) = qSmul C c (opT C p cp f) := by
  funext n; dsimp only [opT, qAdd, qSmul, opU]
  rw [opV_smul, qSmul, C.left_distrib, ← C.mul_assoc, C.mul_comm cp c, C.mul_assoc]

private lemma opU_of_eigen (C : CRing) (l : Nat) (al cl : C.R) (f : QExp C)
    (heig : opT C l cl f = qSmul C al f) :
    opU C l f = oldformComb C l f al (C.neg cl) := by
  funext n
  have hn : C.add (opU C l f n) (C.mul cl (opV C l f n)) = C.mul al (f n) := congrFun heig n
  have hsub := cr_eq_sub_of_add_eq C hn
  dsimp only [oldformComb, qAdd, qSmul]
  rw [hsub, cr_sub_eq_add_neg, cr_neg_mul]

private lemma opU_oldformComb (C : CRing) (l : Nat) (al cl : C.R) (f : QExp C)
    (hl : 1 ≤ l) (heig : opT C l cl f = qSmul C al f) (c1 c2 : C.R) :
    let w := matVec C (heckeMat C al cl) (c1, c2)
    opU C l (oldformComb C l f c1 c2) = oldformComb C l f w.1 w.2 := by
  dsimp only [matVec, heckeMat, oldformComb]
  rw [opU_add, opU_smul, opU_smul, part1a C l f hl, opU_of_eigen C l al cl f heig]
  funext n
  dsimp only [oldformComb, qAdd, qSmul]
  rw [C.left_distrib, ← C.mul_assoc, ← C.mul_assoc, C.one_mul, cr_zero_mul, cr_add_zero,
      cr_right_distrib, C.mul_comm c1 al, C.mul_comm c1 (C.neg cl),
      C.add_assoc, C.add_comm (C.mul (C.mul (C.neg cl) c1) (opV C l f n)), ← C.add_assoc]

private lemma part2 (C : CRing) (l : Nat) (al cl : C.R) (f : QExp C)
    (hl : 2 ≤ l) (hf1 : f 1 = C.one) (heig : opT C l cl f = qSmul C al f) :
    (∀ c1 c2, oldformComb C l f c1 c2 = qZero C → c1 = C.zero ∧ c2 = C.zero) ∧
    (∀ (p : Nat) (ap cp : C.R),
      1 ≤ p → Nat.gcd p l = 1 → opT C p cp f = qSmul C ap f →
      ∀ c1 c2, opT C p cp (oldformComb C l f c1 c2) =
        qSmul C ap (oldformComb C l f c1 c2)) ∧
    (∀ c1 c2,
      let w := matVec C (heckeMat C al cl) (c1, c2)
      opU C l (oldformComb C l f c1 c2) = oldformComb C l f w.1 w.2) ∧
    (∀ c1 c2,
      let g := oldformComb C l f c1 c2
      qAdd C (qAdd C (opU C l (opU C l g)) (qSmul C (C.neg al) (opU C l g)))
             (qSmul C cl g) = qZero C) := by
  have hl1 : 1 ≤ l := by omega
  have hmat := opU_oldformComb C l al cl f hl1 heig
  refine ⟨?_, ?_, hmat, ?_⟩
  · intro c1 c2 hcomb
    have h1 := congrFun hcomb 1
    dsimp only [oldformComb, qAdd, qSmul, opV, qZero] at h1
    have hndvd : ¬ (l ∣ 1) := by
      intro hd
      have := Nat.le_of_dvd (by decide) hd
      omega
    rw [if_neg hndvd, hf1, cr_mul_one, cr_mul_zero, cr_add_zero] at h1
    have hl_eq := congrFun hcomb l
    dsimp only [oldformComb, qAdd, qSmul, opV, qZero] at hl_eq
    rw [h1, cr_zero_mul, C.zero_add, if_pos (Nat.dvd_refl l), Nat.div_self (by omega),
        hf1, cr_mul_one] at hl_eq
    exact ⟨h1, hl_eq⟩
  · intro p ap cp hp hcop hpeig c1 c2
    dsimp only [oldformComb]
    rw [opT_add, opT_smul, opT_smul, part1b C p l cp f hp hl1 hcop, hpeig, opV_smul]
    funext n
    dsimp only [qAdd, qSmul]
    rw [C.left_distrib, ← C.mul_assoc, ← C.mul_assoc, C.mul_comm c1 ap, C.mul_comm c2 ap,
        C.mul_assoc, C.mul_assoc]
  · intro c1 c2
    dsimp only
    rw [hmat c1 c2, hmat]
    funext n
    dsimp only [matVec, heckeMat, oldformComb, qAdd, qSmul, qZero]
    rw [C.one_mul, cr_zero_mul, cr_add_zero, C.one_mul, cr_zero_mul, cr_add_zero]
    rw [C.left_distrib (C.neg al), C.left_distrib cl]
    have h1 : C.add (C.add (C.mul (C.add (C.mul al (C.add (C.mul al c1) c2)) (C.mul (C.neg cl) c1)) (f n))
        (C.mul (C.neg al) (C.mul (C.add (C.mul al c1) c2) (f n)))) (C.mul cl (C.mul c1 (f n))) = C.zero := by
      rw [← C.mul_assoc (C.neg al), ← C.mul_assoc cl, ← cr_right_distrib, ← cr_right_distrib]
      have hc : C.add (C.add (C.add (C.mul al (C.add (C.mul al c1) c2)) (C.mul (C.neg cl) c1))
          (C.mul (C.neg al) (C.add (C.mul al c1) c2))) (C.mul cl c1) = C.zero := by
        rw [cr_neg_mul C al, cr_neg_mul C cl, C.add_assoc (C.mul al _),
            C.add_comm (C.neg (C.mul cl c1)), ← C.add_assoc (C.mul al _), cr_add_right_neg,
            C.zero_add, C.add_left_neg]
      rw [hc, cr_zero_mul]
    have h2 : C.add (C.add (C.mul (C.mul (C.neg cl) (C.add (C.mul al c1) c2)) (opV C l f n))
        (C.mul (C.neg al) (C.mul (C.mul (C.neg cl) c1) (opV C l f n))))
        (C.mul cl (C.mul c2 (opV C l f n))) = C.zero := by
      rw [← C.mul_assoc (C.neg al), ← C.mul_assoc cl, ← cr_right_distrib, ← cr_right_distrib]
      have hc : C.add (C.add (C.mul (C.neg cl) (C.add (C.mul al c1) c2))
          (C.mul (C.neg al) (C.mul (C.neg cl) c1))) (C.mul cl c2) = C.zero := by
        rw [C.left_distrib (C.neg cl), cr_neg_mul C cl, cr_neg_mul C cl, cr_neg_mul C al,
            cr_neg_mul C cl c1, cr_mul_neg C al, cr_neg_neg, C.mul_comm al (C.mul cl c1),
            C.mul_assoc cl c1 al, C.mul_comm c1 al,
            C.add_assoc (C.neg (C.mul cl (C.mul al c1))),
            C.add_comm (C.neg (C.mul cl c2)), ← C.add_assoc (C.neg (C.mul cl (C.mul al c1))),
            C.add_left_neg, C.zero_add, C.add_left_neg]
      rw [hc, cr_zero_mul]
    have houter : ∀ a1 b1 a2 b2 a3 b3 : C.R,
        C.add (C.add (C.add a1 b1) (C.add a2 b2)) (C.add a3 b3) =
        C.add (C.add (C.add a1 a2) a3) (C.add (C.add b1 b2) b3) := by
      intro a1 b1 a2 b2 a3 b3
      rw [cr_add4 C a1 b1 a2 b2, cr_add4]
    rw [houter, h1, h2, C.zero_add]

/-! ### Part 3: l-Stabilizations -/

private lemma part3 (C : CRing) (l : Nat) (al cl alpha beta : C.R) (f : QExp C)
    (hl : 1 ≤ l) (heig : opT C l cl f = qSmul C al f)
    (hsum : C.add alpha beta = al) (hprod : C.mul alpha beta = cl) :
    opU C l (oldformComb C l f C.one (C.neg beta)) =
      qSmul C alpha (oldformComb C l f C.one (C.neg beta)) ∧
    opU C l (oldformComb C l f C.one (C.neg alpha)) =
      qSmul C beta (oldformComb C l f C.one (C.neg alpha)) := by
  have hstep : ∀ (a b : C.R), C.add a b = al → C.mul a b = cl →
      opU C l (oldformComb C l f C.one (C.neg b)) =
        qSmul C a (oldformComb C l f C.one (C.neg b)) := by
    intro a b hab hmul
    rw [opU_oldformComb C l al cl f hl heig C.one (C.neg b)]
    funext n
    dsimp only [matVec, heckeMat, oldformComb, qAdd, qSmul]
    rw [cr_mul_one, C.one_mul, cr_zero_mul, cr_add_zero, C.left_distrib,
        ← C.mul_assoc a C.one, cr_mul_one, ← C.mul_assoc a (C.neg b),
        ← hab, C.add_assoc, cr_add_right_neg, cr_add_zero,
        ← hmul, cr_mul_neg, cr_mul_one]
  exact ⟨hstep alpha beta hsum hprod,
    hstep beta alpha (by rw [C.add_comm]; exact hsum) (by rw [C.mul_comm]; exact hprod)⟩

/-! ### Part 4: Hecke Recurrence & Local Euler Factor -/

private lemma fpsMul_go_zero (C : CRing) (f g : QExp C) (n k : Nat)
    (h : ∀ j, j ≤ k → g (n - j) = C.zero) :
    fpsMul.go C f g n k = C.zero := by
  induction k with
  | zero =>
    dsimp only [fpsMul.go]
    have h0 : g n = C.zero := h 0 (Nat.le_refl 0)
    rw [h0, cr_mul_zero]
  | succ k ih =>
    dsimp only [fpsMul.go]
    rw [ih (fun j hj => h j (Nat.le_succ_of_le hj)), h (k + 1) (Nat.le_refl _),
        cr_mul_zero, C.zero_add]

private lemma part4 (C : CRing) (l : Nat) (al cl : C.R) (f : QExp C)
    (hl : 2 ≤ l) (hf1 : f 1 = C.one) (heig : opT C l cl f = qSmul C al f) :
    f (l ^ 0) = C.one ∧
    f (l ^ 1) = al ∧
    (∀ m : Nat, f (l ^ (m + 2)) = crSub C (C.mul al (f (l ^ (m + 1)))) (C.mul cl (f (l ^ m)))) ∧
    fpsMul C (localLSeries C l f) (eulerFactor C al cl) = fpsOne C := by
  have h0 : f (l ^ 0) = C.one := by simpa using hf1
  have h1 : f (l ^ 1) = al := by
    have hn := congrFun heig 1
    dsimp only [opT, qAdd, qSmul, opU, opV] at hn
    have hndvd : ¬ (l ∣ 1) := by
      intro hd; have := Nat.le_of_dvd (by decide) hd; omega
    rw [if_neg hndvd, cr_mul_zero, cr_add_zero, hf1, cr_mul_one, Nat.mul_one] at hn
    simpa [Nat.pow_one] using hn
  have hrec : ∀ m : Nat,
      f (l ^ (m + 2)) = crSub C (C.mul al (f (l ^ (m + 1)))) (C.mul cl (f (l ^ m))) := by
    intro m
    have hn := congrFun heig (l ^ (m + 1))
    dsimp only [opT, qAdd, qSmul, opU, opV] at hn
    have hdvd : l ∣ l ^ (m + 1) := ⟨l ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have hdiv : l ^ (m + 1) / l = l ^ m := by
      rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
    have hmul : l * l ^ (m + 1) = l ^ (m + 2) := by
      rw [Nat.pow_succ l (m + 1), Nat.mul_comm]
    rw [if_pos hdvd, hdiv, hmul] at hn
    exact cr_eq_sub_of_add_eq C hn
  refine ⟨h0, h1, hrec, ?_⟩
  funext n
  cases n with
  | zero =>
    dsimp only [fpsMul, fpsMul.go, localLSeries, eulerFactor, fpsOne]
    rw [if_pos rfl, h0, C.one_mul]
  | succ n' =>
    cases n' with
    | zero =>
      dsimp only [fpsMul, fpsMul.go, localLSeries, eulerFactor, fpsOne]
      rw [if_neg (by decide), h0, h1]
      change C.add (C.mul C.one (C.neg al)) (C.mul al C.one) = C.zero
      rw [C.one_mul, cr_mul_one, C.add_left_neg]
    | succ m =>
      dsimp only [fpsMul, fpsOne]
      rw [if_neg (by omega)]
      dsimp only [fpsMul.go]
      have hzero : fpsMul.go C (localLSeries C l f) (eulerFactor C al cl) (m + 2) m =
          C.mul (f (l ^ m)) cl := by
        cases m with
        | zero => rfl
        | succ m' =>
          dsimp only [fpsMul.go]
          have hz := fpsMul_go_zero C (localLSeries C l f) (eulerFactor C al cl) (m' + 3) m' (fun j hj => by
            have hge : ∃ t, m' + 3 - j = t + 3 := ⟨m' - j, by omega⟩
            rcases hge with ⟨t, ht⟩
            rw [ht]; rfl)
          rw [hz, C.zero_add]
          have hsub : m' + 3 - (m' + 1) = 2 := by omega
          dsimp only [localLSeries]
          rw [hsub]; rfl
      rw [hzero]
      have hsub1 : m + 2 - (m + 1) = 1 := by omega
      have hsub2 : m + 2 - (m + 2) = 0 := by omega
      dsimp only [localLSeries]
      rw [hsub1, hsub2]
      dsimp only [eulerFactor]
      rw [cr_mul_one, hrec m, cr_sub_eq_add_neg, cr_mul_neg,
          C.mul_comm (f (l ^ (m + 1))) al, C.mul_comm (f (l ^ m)) cl,
          C.add_assoc, C.add_comm (C.neg (C.mul al (f (l ^ (m + 1))))),
          ← C.add_assoc (C.mul cl (f (l ^ m))),
          C.add_comm (C.mul al (f (l ^ (m + 1)))) (C.neg (C.mul cl (f (l ^ m)))),
          ← C.add_assoc (C.mul cl (f (l ^ m))), cr_add_right_neg, C.zero_add, cr_add_right_neg]

/-! ### Part 5: Eichler-Shimura Congruence, Characteristic Polynomials, Intertwining -/

private lemma mat2_ext (C : CRing) {A B : Mat2 C}
    (h11 : A.m11 = B.m11) (h12 : A.m12 = B.m12) (h21 : A.m21 = B.m21) (h22 : A.m22 = B.m22) :
    A = B := by
  cases A; cases B; simp at h11 h12 h21 h22; subst h11; subst h12; subst h21; subst h22; rfl

private lemma charPoly_formula (C : CRing) (A : Mat2 C) (X : C.R) :
    charPoly C A X = C.add (crSub C (C.mul X X) (C.mul (matTr C A) X)) (matDet C A) := by
  dsimp only [charPoly, matDet, matTr, matAdd, matSmul, matOne, crSub]
  rw [cr_mul_one, cr_mul_zero, cr_neg_one_mul, cr_neg_one_mul, cr_neg_one_mul, cr_neg_one_mul,
      C.zero_add, C.zero_add, C.left_distrib, cr_right_distrib, cr_right_distrib,
      cr_mul_neg, cr_neg_mul, cr_neg_mul, cr_mul_neg, cr_neg_neg,
      cr_mul_neg, cr_neg_mul, cr_neg_neg, cr_right_distrib, cr_neg_add,
      C.mul_comm X A.m22]
  rw [C.add_assoc (C.mul X X), C.add_assoc (C.mul X X),
      ← C.add_assoc (C.neg (C.mul A.m11 X)) (C.neg (C.mul A.m22 X)),
      ← C.add_assoc (C.mul X X), C.add_assoc,
      C.add_assoc (C.add (C.neg (C.mul A.m11 X)) (C.neg (C.mul A.m22 X))),
      ← C.add_assoc (C.mul X X)]

private lemma recipCharPoly_formula (C : CRing) (A : Mat2 C) (T : C.R) :
    recipCharPoly C A T =
      C.add (crSub C C.one (C.mul (matTr C A) T)) (C.mul (matDet C A) (C.mul T T)) := by
  dsimp only [recipCharPoly, matDet, matTr, matAdd, matSmul, matOne, crSub]
  rw [C.zero_add, C.zero_add, C.left_distrib, cr_right_distrib, cr_right_distrib,
      C.one_mul, cr_mul_one, C.one_mul,
      cr_neg_mul, cr_neg_mul, cr_neg_mul, cr_neg_mul,
      cr_mul_neg, cr_neg_mul, cr_neg_neg, cr_neg_neg,
      cr_right_distrib, cr_right_distrib, cr_neg_add, cr_neg_mul,
      C.mul_comm T A.m11, C.mul_comm T A.m22]
  have h1 : C.mul (C.mul A.m11 T) (C.mul A.m22 T) = C.mul (C.mul A.m11 A.m22) (C.mul T T) := by
    rw [C.mul_assoc A.m11 T, ← C.mul_assoc T A.m22 T, C.mul_comm T A.m22, C.mul_assoc A.m22 T T,
        ← C.mul_assoc A.m11 A.m22]
  have h2 : C.mul (C.mul T A.m12) (C.mul T A.m21) = C.mul (C.mul A.m12 A.m21) (C.mul T T) := by
    rw [C.mul_comm T A.m12, C.mul_comm T A.m21, C.mul_assoc A.m12 T, ← C.mul_assoc T A.m21 T,
        C.mul_comm T A.m21, C.mul_assoc A.m21 T T, ← C.mul_assoc A.m12 A.m21]
  rw [cr_mul_neg, h1, h2, cr_neg_mul C (C.mul A.m12 A.m21),
      C.add_assoc C.one, C.add_assoc C.one,
      ← C.add_assoc (C.neg (C.mul A.m11 T)) (C.neg (C.mul A.m22 T)),
      ← C.add_assoc C.one, C.add_assoc,
      C.add_assoc (C.add (C.neg (C.mul A.m11 T)) (C.neg (C.mul A.m22 T))),
      ← C.add_assoc C.one]

private lemma cr_add_cancel_3 (C : CRing) (a b c : C.R) :
    C.add (C.add a (C.add b (C.add (C.neg a) (C.neg c)))) (C.add c (C.neg b)) = C.zero := by
  rw [cr_add4, C.add_comm a c, C.add_assoc b,
      C.add_comm (C.neg a) (C.neg c), ← C.add_assoc b, C.add_comm b,
      C.add_assoc (C.add (C.neg c) (C.neg a)) b (C.neg b), cr_add_right_neg, cr_add_zero,
      cr_add4, cr_add_right_neg, cr_add_right_neg, C.zero_add]

private lemma cayley_hamilton_2x2 (C : CRing) (A : Mat2 C) :
    matAdd C (matAdd C (matMul C A A) (matSmul C (C.neg (matTr C A)) A))
      (matSmul C (matDet C A) (matOne C)) = matZero C := by
  apply mat2_ext
  · dsimp only [matAdd, matMul, matSmul, matOne, matZero, matTr, matDet, crSub]
    rw [cr_mul_one, cr_neg_mul, cr_right_distrib, cr_neg_add,
        C.add_assoc (C.mul A.m11 A.m11), C.mul_comm A.m22 A.m11]
    exact cr_add_cancel_3 C (C.mul A.m11 A.m11) (C.mul A.m12 A.m21) (C.mul A.m11 A.m22)
  · dsimp only [matAdd, matMul, matSmul, matOne, matZero, matTr, matDet, crSub]
    rw [cr_mul_zero, cr_add_zero, cr_neg_mul, cr_right_distrib, cr_neg_add,
        C.mul_comm A.m12 A.m22, cr_add4, cr_add_right_neg, cr_add_right_neg, C.zero_add]
  · dsimp only [matAdd, matMul, matSmul, matOne, matZero, matTr, matDet, crSub]
    rw [cr_mul_zero, cr_add_zero, cr_neg_mul, cr_right_distrib, cr_neg_add,
        C.mul_comm A.m21 A.m11, cr_add4, cr_add_right_neg, cr_add_right_neg, C.zero_add]
  · dsimp only [matAdd, matMul, matSmul, matOne, matZero, matTr, matDet, crSub]
    rw [cr_mul_one, cr_neg_mul, cr_right_distrib, cr_neg_add,
        C.add_comm (C.mul A.m21 A.m12) (C.mul A.m22 A.m22),
        C.add_assoc (C.mul A.m22 A.m22), C.mul_comm A.m21 A.m12,
        C.add_comm (C.neg (C.mul A.m11 A.m22)) (C.neg (C.mul A.m22 A.m22))]
    exact cr_add_cancel_3 C (C.mul A.m22 A.m22) (C.mul A.m12 A.m21) (C.mul A.m11 A.m22)

private lemma matAdj_mul (C : CRing) (P : Mat2 C) :
    matMul C (matAdj C P) P = matSmul C (matDet C P) (matOne C) := by
  apply mat2_ext
  · dsimp only [matMul, matAdj, matSmul, matDet, matOne, crSub]
    rw [cr_mul_one, C.mul_comm P.m22 P.m11, cr_neg_mul]
  · dsimp only [matMul, matAdj, matSmul, matDet, matOne]
    rw [cr_mul_zero, cr_neg_mul, C.mul_comm P.m22 P.m12, cr_add_right_neg]
  · dsimp only [matMul, matAdj, matSmul, matDet, matOne]
    rw [cr_mul_zero, cr_neg_mul, C.mul_comm P.m11 P.m21, C.add_left_neg]
  · dsimp only [matMul, matAdj, matSmul, matDet, matOne, crSub]
    rw [cr_mul_one, cr_neg_mul, C.mul_comm P.m21 P.m12, C.add_comm]

private lemma matMul_assoc (C : CRing) (A B D : Mat2 C) :
    matMul C (matMul C A B) D = matMul C A (matMul C B D) := by
  apply mat2_ext <;> dsimp only [matMul] <;>
    rw [cr_right_distrib, cr_right_distrib, C.left_distrib, C.left_distrib,
        C.mul_assoc, C.mul_assoc, C.mul_assoc, C.mul_assoc, cr_add4]

private lemma matSmul_mul (C : CRing) (c : C.R) (A B : Mat2 C) :
    matMul C (matSmul C c A) B = matSmul C c (matMul C A B) := by
  apply mat2_ext <;> dsimp only [matMul, matSmul] <;>
    rw [C.left_distrib, C.mul_assoc, C.mul_assoc]

private lemma matOne_mul (C : CRing) (A : Mat2 C) : matMul C (matOne C) A = A := by
  apply mat2_ext <;> dsimp only [matMul, matOne] <;>
    simp only [C.one_mul, cr_zero_mul, cr_add_zero, C.zero_add]

private lemma matSmul_one_mul (C : CRing) (c : C.R) (A : Mat2 C) :
    matMul C (matSmul C c (matOne C)) A = matSmul C c A := by
  rw [matSmul_mul, matOne_mul]

private lemma matSmul_smul (C : CRing) (a b : C.R) (A : Mat2 C) :
    matSmul C a (matSmul C b A) = matSmul C (C.mul a b) A := by
  apply mat2_ext <;> dsimp only [matSmul] <;> rw [C.mul_assoc]

private lemma matSmul_one (C : CRing) (A : Mat2 C) : matSmul C C.one A = A := by
  apply mat2_ext <;> dsimp only [matSmul] <;> rw [C.one_mul]

private lemma part5 (C : CRing) (al cl : C.R) :
    let M := heckeMat C al cl
    matTr C M = al ∧
    matDet C M = cl ∧
    (∀ X : C.R, charPoly C M X = C.add (crSub C (C.mul X X) (C.mul al X)) cl) ∧
    (∀ T : C.R, recipCharPoly C M T = C.add (crSub C C.one (C.mul al T)) (C.mul cl (C.mul T T))) ∧
    (∀ Phi Psi : Mat2 C,
      matAdd C Phi Psi = matSmul C al (matOne C) →
      matMul C Phi Psi = matSmul C cl (matOne C) →
      matAdd C (matAdd C (matMul C Phi Phi) (matSmul C (C.neg al) Phi))
               (matSmul C cl (matOne C)) = matZero C) ∧
    (∀ Phi : Mat2 C,
      matTr C Phi = al → matDet C Phi = cl →
      (∀ X : C.R, charPoly C Phi X = charPoly C M X) ∧
      (∀ T : C.R, recipCharPoly C Phi T = recipCharPoly C M T) ∧
      (∀ v : C.R × C.R,
        let P := cyclicMat C Phi v
        matMul C Phi P = matMul C P M ∧
        ∀ invDet : C.R, C.mul invDet (matDet C P) = C.one →
          matMul C (matMul C (matSmul C invDet (matAdj C P)) Phi) P = M)) := by
  intro M
  have htrM : matTr C M = al := by dsimp only [M, matTr, heckeMat]; exact cr_add_zero C al
  have hdetM : matDet C M = cl := by
    dsimp only [M, matDet, heckeMat, crSub]
    rw [cr_mul_zero, C.zero_add, C.one_mul, cr_neg_neg]
  refine ⟨htrM, hdetM,
    fun X => by rw [charPoly_formula, htrM, hdetM],
    fun T => by rw [recipCharPoly_formula, htrM, hdetM], ?_, ?_⟩
  · intro Phi Psi hsum hmul
    have hmul_sum : matMul C Phi (matAdd C Phi Psi) = matMul C Phi (matSmul C al (matOne C)) :=
      congrArg (matMul C Phi) hsum
    have hdist : matMul C Phi (matAdd C Phi Psi) = matAdd C (matMul C Phi Phi) (matMul C Phi Psi) := by
      apply mat2_ext <;> dsimp only [matMul, matAdd] <;>
        rw [C.left_distrib, C.left_distrib, cr_add4]
    have hsmul_r : matMul C Phi (matSmul C al (matOne C)) = matSmul C al Phi := by
      apply mat2_ext <;> dsimp only [matMul, matSmul, matOne] <;>
        simp only [cr_mul_one, cr_mul_zero, cr_zero_mul, cr_add_zero, C.zero_add, C.mul_comm]
    rw [hdist, hmul, hsmul_r] at hmul_sum
    have h11 : C.add (matMul C Phi Phi).m11 (matSmul C cl (matOne C)).m11 = (matSmul C al Phi).m11 :=
      congrArg Mat2.m11 hmul_sum
    have h12 : C.add (matMul C Phi Phi).m12 (matSmul C cl (matOne C)).m12 = (matSmul C al Phi).m12 :=
      congrArg Mat2.m12 hmul_sum
    have h21 : C.add (matMul C Phi Phi).m21 (matSmul C cl (matOne C)).m21 = (matSmul C al Phi).m21 :=
      congrArg Mat2.m21 hmul_sum
    have h22 : C.add (matMul C Phi Phi).m22 (matSmul C cl (matOne C)).m22 = (matSmul C al Phi).m22 :=
      congrArg Mat2.m22 hmul_sum
    have hcancel : ∀ a b c : C.R, C.add a c = b → C.add (C.add a (C.neg b)) c = C.zero := by
      intro a b c h
      rw [C.add_assoc, C.add_comm (C.neg b) c, ← C.add_assoc, h, cr_add_right_neg]
    apply mat2_ext <;> dsimp only [matAdd, matSmul, matZero] <;> rw [cr_neg_mul]
    · exact hcancel _ _ _ h11
    · exact hcancel _ _ _ h12
    · exact hcancel _ _ _ h21
    · exact hcancel _ _ _ h22
  · intro Phi htr hdet
    refine ⟨fun X => by rw [charPoly_formula, charPoly_formula, htr, hdet, htrM, hdetM],
            fun T => by rw [recipCharPoly_formula, recipCharPoly_formula, htr, hdet, htrM, hdetM], ?_⟩
    intro v P
    have hch := cayley_hamilton_2x2 C Phi
    rw [htr, hdet] at hch
    have hPhi2 : matMul C Phi Phi = matAdd C (matSmul C al Phi) (matSmul C (C.neg cl) (matOne C)) := by
      have hsolve : ∀ x y z : C.R, C.add (C.add x (C.neg y)) z = C.zero → x = C.add y (C.neg z) := by
        intro x y z h
        have h1 := congrArg (fun t => C.add t (C.add y (C.neg z))) h
        rw [C.zero_add, C.add_assoc, ← C.add_assoc z y (C.neg z), C.add_comm z y,
            C.add_assoc y z (C.neg z), cr_add_right_neg, cr_add_zero,
            C.add_assoc x, C.add_left_neg, cr_add_zero] at h1
        exact h1
      apply mat2_ext
      · dsimp only [matAdd, matSmul, matOne]
        rw [cr_neg_mul]
        exact hsolve _ _ _ (by simpa [matAdd, matSmul, matOne, matZero, cr_neg_mul] using congrArg Mat2.m11 hch)
      · have h := congrArg Mat2.m12 hch
        dsimp only [matAdd, matSmul, matOne, matZero] at h ⊢
        rw [cr_mul_zero, cr_add_zero, cr_neg_mul] at h
        rw [cr_mul_zero, cr_add_zero]
        have h' := cr_eq_sub_of_add_eq C h
        rw [cr_sub_eq_add_neg, C.zero_add, cr_neg_neg] at h'; exact h'
      · have h := congrArg Mat2.m21 hch
        dsimp only [matAdd, matSmul, matOne, matZero] at h ⊢
        rw [cr_mul_zero, cr_add_zero, cr_neg_mul] at h
        rw [cr_mul_zero, cr_add_zero]
        have h' := cr_eq_sub_of_add_eq C h
        rw [cr_sub_eq_add_neg, C.zero_add, cr_neg_neg] at h'; exact h'
      · dsimp only [matAdd, matSmul, matOne]
        rw [cr_neg_mul]
        exact hsolve _ _ _ (by simpa [matAdd, matSmul, matOne, matZero, cr_neg_mul] using congrArg Mat2.m22 hch)
    have hmul_vec : ∀ (A B : Mat2 C) (w : C.R × C.R),
        matVec C (matMul C A B) w = matVec C A (matVec C B w) := by
      intro A B w
      apply Prod.ext <;> dsimp only [matVec, matMul] <;>
        rw [cr_right_distrib, cr_right_distrib, C.left_distrib, C.left_distrib,
            C.mul_assoc, C.mul_assoc, C.mul_assoc, C.mul_assoc, cr_add4]
    have hPhi_P : matMul C Phi P = matMul C P M := by
      have hvec : matVec C Phi (matVec C Phi v) =
          (C.add (C.mul al (matVec C Phi v).1) (C.mul (C.neg cl) v.1),
           C.add (C.mul al (matVec C Phi v).2) (C.mul (C.neg cl) v.2)) := by
        rw [← hmul_vec, hPhi2]
        apply Prod.ext
        · dsimp only [matVec, matAdd, matSmul, matOne]
          rw [cr_mul_one, cr_mul_zero, cr_add_zero, cr_right_distrib, C.left_distrib,
              C.mul_assoc, C.mul_assoc, C.add_assoc,
              C.add_comm (C.mul (C.neg cl) v.1), ← C.add_assoc]
        · dsimp only [matVec, matAdd, matSmul, matOne]
          rw [cr_mul_one, cr_mul_zero, cr_add_zero, cr_right_distrib, C.left_distrib,
              C.mul_assoc, C.mul_assoc, ← C.add_assoc]
      apply mat2_ext
      · change (matVec C Phi (matVec C Phi v)).1 =
          C.add (C.mul (matVec C Phi v).1 al) (C.mul v.1 (C.neg cl))
        rw [hvec]; dsimp only
        rw [C.mul_comm al, C.mul_comm (C.neg cl)]
      · dsimp only [P, M, matMul, cyclicMat, heckeMat, matVec]
        rw [cr_mul_one, cr_mul_zero, cr_add_zero]
      · change (matVec C Phi (matVec C Phi v)).2 =
          C.add (C.mul (matVec C Phi v).2 al) (C.mul v.2 (C.neg cl))
        rw [hvec]; dsimp only
        rw [C.mul_comm al, C.mul_comm (C.neg cl)]
      · dsimp only [P, M, matMul, cyclicMat, heckeMat, matVec]
        rw [cr_mul_one, cr_mul_zero, cr_add_zero]
    refine ⟨hPhi_P, ?_⟩
    intro invDet hinv
    rw [matMul_assoc, hPhi_P, ← matMul_assoc, matSmul_mul, matAdj_mul, matSmul_smul, hinv,
        matSmul_one_mul, matSmul_one]

end OMA.S_mo_75948

theorem OMA.solution : type_of% @OMA.S_mo_75948.main :=
  fun C =>
    ⟨OMA.S_mo_75948.part1a C,
     OMA.S_mo_75948.part1b C,
     OMA.S_mo_75948.part2 C,
     OMA.S_mo_75948.part3 C,
     OMA.S_mo_75948.part4 C,
     OMA.S_mo_75948.part5 C⟩
