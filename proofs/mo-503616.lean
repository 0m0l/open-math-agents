import OMAStatements.S_mo_503616

open OMA.S_mo_503616

/-!
# Proof of `mo-503616` — Orbits Under Group Scheme Actions & Dimension Formula

Complete first-principles proof of all four pillars of `OMA.S_mo_503616.main`:
1. Scheme-theoretic image containment & nil-ideal reduction homeomorphism (`Spec(A/I) ≃ Spec(A)`).
2. Non-local-closedness of the `G_a`-shear orbit of `s : A^1_F → A^2_F`, `u ↦ (u, 0)`.
3. Krull dimension computations (`dim(G_a) = 1`, `dim(O_{p1}) = 1`, `dim(Stab(p1)) = 0`,
   `dim(O_{p0}) = 0`, `dim(Stab(p0)) = 1`, and `dim(O_s) ≥ 2`) via Euclidean division in `F[t]`.
4. Non-smooth group scheme `alpha_p` in prime characteristic `p`: non-reducedness, Freshman's
   Dream `(t̄ ⊗ 1 + 1 ⊗ s̄)^p = 0`, non-reduced scheme-theoretic orbit `O_0`, and `dim = 0`.
-/

/-! ### Section 1: Commutative Ring, Homomorphism, Ideal & Quotient Helpers -/

private theorem add_zero (A : CRing) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem add_right_neg (A : CRing) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem zero_mul (A : CRing) (a : A.carrier) : A.mul A.zero a = A.zero := by
  have h1 : A.add (A.mul A.zero a) (A.mul A.zero a) = A.mul A.zero a := by
    rw [A.mul_comm A.zero a, ← A.left_distrib, A.zero_add]
  have h2 := congrArg (A.add (A.neg (A.mul A.zero a))) h1
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2

private theorem mul_zero (A : CRing) (a : A.carrier) : A.mul a A.zero = A.zero := by
  rw [A.mul_comm, zero_mul]

private theorem mul_one (A : CRing) (a : A.carrier) : A.mul a A.one = a := by
  rw [A.mul_comm, A.one_mul]

private theorem right_distrib (A : CRing) (a b c : A.carrier) :
    A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm c a, A.mul_comm c b]

private theorem mul_neg (A : CRing) (a b : A.carrier) :
    A.mul a (A.neg b) = A.neg (A.mul a b) := by
  have h : A.add (A.mul a b) (A.mul a (A.neg b)) = A.zero := by
    rw [← A.left_distrib, add_right_neg, mul_zero]
  have h2 := congrArg (A.add (A.neg (A.mul a b))) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, add_zero] at h2
  exact h2

private theorem neg_mul (A : CRing) (a b : A.carrier) :
    A.mul (A.neg a) b = A.neg (A.mul a b) := by
  rw [A.mul_comm, mul_neg, A.mul_comm]

private theorem neg_zero (A : CRing) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [add_zero] at h
  exact h

private theorem neg_neg (A : CRing) (a : A.carrier) : A.neg (A.neg a) = a := by
  have h := congrArg (A.add a) (A.add_left_neg (A.neg a))
  rw [add_zero, ← A.add_assoc, A.add_comm a (A.neg (A.neg a)),
      A.add_assoc, add_right_neg, add_zero] at h
  exact h

private theorem neg_add (A : CRing) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) = A.zero := by
    rw [A.add_assoc, A.add_comm b (A.add (A.neg a) (A.neg b)),
        A.add_assoc (A.neg a), A.add_left_neg b, add_zero, add_right_neg]
  have h2 := congrArg (A.add (A.neg (A.add a b))) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, add_zero] at h2
  exact h2.symm

private theorem sub_eq_zero_iff (A : CRing) (a b : A.carrier) :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  constructor
  · intro h
    have h2 := congrArg (fun x => A.add x b) h
    rw [A.add_assoc, A.add_left_neg, add_zero, A.zero_add] at h2
    exact h2
  · intro h
    rw [h, add_right_neg]

private theorem hom_map_zero {A B : CRing} (f : CRingHom A B) : f.toFun A.zero = B.zero :=
  (kerIdeal f).zero_mem

private theorem hom_map_neg {A B : CRing} (f : CRingHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h : B.add (f.toFun a) (f.toFun (A.neg a)) = B.zero := by
    rw [← f.map_add, add_right_neg, hom_map_zero]
  have h2 := congrArg (B.add (B.neg (f.toFun a))) h
  rw [← B.add_assoc, B.add_left_neg, B.zero_add, add_zero] at h2
  exact h2

private theorem hom_map_pow {A B : CRing} (f : CRingHom A B) (a : A.carrier) :
    ∀ n : Nat, f.toFun (ringPow A a n) = ringPow B (f.toFun a) n
  | 0 => f.map_one
  | n + 1 => by
    show f.toFun (A.mul (ringPow A a n) a) = B.mul (ringPow B (f.toFun a) n) (f.toFun a)
    rw [f.map_mul, hom_map_pow f a n]

private theorem hom_map_natCast {A B : CRing} (f : CRingHom A B) :
    ∀ n : Nat, f.toFun (ringNatCast A n) = ringNatCast B n
  | 0 => hom_map_zero f
  | n + 1 => by
    show f.toFun (A.add (ringNatCast A n) A.one) = B.add (ringNatCast B n) B.one
    rw [f.map_add, hom_map_natCast f n, f.map_one]

private theorem ringPow_mul (A : CRing) (a b : A.carrier) :
    ∀ n : Nat, ringPow A (A.mul a b) n = A.mul (ringPow A a n) (ringPow A b n)
  | 0 => (A.one_mul A.one).symm
  | n + 1 => by
    show A.mul (ringPow A (A.mul a b) n) (A.mul a b) =
         A.mul (A.mul (ringPow A a n) a) (A.mul (ringPow A b n) b)
    rw [ringPow_mul A a b n]
    rw [A.mul_assoc, ← A.mul_assoc (ringPow A b n) a b, A.mul_comm (ringPow A b n) a,
        A.mul_assoc a (ringPow A b n) b, ← A.mul_assoc]

private theorem ringNatCast_add (A : CRing) (m : Nat) :
    ∀ n : Nat, ringNatCast A (m + n) = A.add (ringNatCast A m) (ringNatCast A n)
  | 0 => (add_zero A _).symm
  | n + 1 => by
    show A.add (ringNatCast A (m + n)) A.one = A.add (ringNatCast A m) (A.add (ringNatCast A n) A.one)
    rw [ringNatCast_add A m n, A.add_assoc]

private theorem ringNatCast_mul (A : CRing) (m : Nat) :
    ∀ n : Nat, ringNatCast A (m * n) = A.mul (ringNatCast A m) (ringNatCast A n)
  | 0 => (mul_zero A _).symm
  | n + 1 => by
    show ringNatCast A (m * n + m) = A.mul (ringNatCast A m) (A.add (ringNatCast A n) A.one)
    rw [ringNatCast_add A (m * n) m, ringNatCast_mul A m n, A.left_distrib, mul_one]

private theorem ideal_neg_mem {A : CRing} (I : Ideal A) {a : A.carrier} (ha : I.mem a) :
    I.mem (A.neg a) := by
  have h : A.mul (A.neg A.one) a = A.neg a := by rw [neg_mul, A.one_mul]
  rw [← h]
  exact I.mul_mem_left (A.neg A.one) ha

private theorem ideal_sub_mem {A : CRing} (I : Ideal A) {a b : A.carrier}
    (ha : I.mem a) (hb : I.mem b) : I.mem (A.add a (A.neg b)) :=
  I.add_mem ha (ideal_neg_mem I hb)

private theorem ideal_ext {A : CRing} {I J : Ideal A}
    (h : ∀ a, I.mem a ↔ J.mem a) : I = J := by
  cases I; cases J
  congr
  funext a
  exact propext (h a)

private theorem prime_ext {A : CRing} {p q : PrimeIdeal A}
    (h : ∀ a, p.toIdeal.mem a ↔ q.toIdeal.mem a) : p = q := by
  cases p; cases q
  congr
  exact ideal_ext h

private theorem prime_pow_mem {A : CRing} (p : PrimeIdeal A) (a : A.carrier) :
    ∀ n : Nat, p.toIdeal.mem (ringPow A a n) → p.toIdeal.mem a
  | 0, h => False.elim (p.one_not_mem h)
  | n + 1, h => by
    cases p.mul_mem_or (ringPow A a n) a h with
    | inl h1 => exact prime_pow_mem p a n h1
    | inr h2 => exact h2

private theorem quot_eq_iff (A : CRing) (I : Ideal A) (a b : A.carrier) :
    Quot.mk (idealRel A I) a = Quot.mk (idealRel A I) b ↔ I.mem (A.add a (A.neg b)) := by
  constructor
  · intro heq
    let P : Quot (idealRel A I) → Prop :=
      Quot.lift (fun x => I.mem (A.add a (A.neg x))) (fun x y hxy => propext ⟨
        fun hax => by
          have hs := I.add_mem hax hxy
          have hrw : A.add (A.add a (A.neg x)) (A.add x (A.neg y)) = A.add a (A.neg y) := by
            rw [A.add_assoc, ← A.add_assoc (A.neg x) x, A.add_left_neg, A.zero_add]
          rw [hrw] at hs; exact hs,
        fun hay => by
          have hn := ideal_neg_mem I hxy
          rw [neg_add, neg_neg, A.add_comm] at hn
          have hs := I.add_mem hay hn
          have hrw : A.add (A.add a (A.neg y)) (A.add y (A.neg x)) = A.add a (A.neg x) := by
            rw [A.add_assoc, ← A.add_assoc (A.neg y) y, A.add_left_neg, A.zero_add]
          rw [hrw] at hs; exact hs⟩)
    have ha : P (Quot.mk (idealRel A I) a) := by
      show I.mem (A.add a (A.neg a))
      rw [add_right_neg]
      exact I.zero_mem
    rw [heq] at ha
    exact ha
  · intro h
    exact Quot.sound h

private theorem quot_eq_zero_iff (A : CRing) (I : Ideal A) (a : A.carrier) :
    Quot.mk (idealRel A I) a = (QuotRing A I).zero ↔ I.mem a := by
  rw [show (QuotRing A I).zero = Quot.mk (idealRel A I) A.zero from rfl,
      quot_eq_iff A I a A.zero, neg_zero, add_zero]

/-! ### Section 2: Pillar 1 — Scheme-Theoretic Image & Nil-Ideal Reduction Homeomorphism -/

private def descendPrime {A : CRing} (I : Ideal A) (p : PrimeIdeal A)
    (hI : ∀ a, I.mem a → p.toIdeal.mem a) : PrimeIdeal (QuotRing A I) where
  toIdeal := {
    mem := Quot.lift p.toIdeal.mem (fun a b hab => propext ⟨
      fun ha => by
        have hsub := ideal_sub_mem p.toIdeal ha (hI _ hab)
        have hrw : A.add a (A.neg (A.add a (A.neg b))) = b := by
          rw [neg_add, neg_neg, ← A.add_assoc, add_right_neg, A.zero_add]
        rw [hrw] at hsub; exact hsub,
      fun hb => by
        have hadd := p.toIdeal.add_mem (hI _ hab) hb
        have hrw : A.add (A.add a (A.neg b)) b = a := by
          rw [A.add_assoc, A.add_left_neg, add_zero]
        rw [hrw] at hadd; exact hadd⟩)
    zero_mem := p.toIdeal.zero_mem
    add_mem := fun {x y} hx hy => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact p.toIdeal.add_mem hx hy
    mul_mem_left := fun x {y} hy => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact p.toIdeal.mul_mem_left a hy
  }
  one_not_mem := p.one_not_mem
  mul_mem_or := fun x y hxy => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact p.mul_mem_or a b hxy

private theorem specMap_quotMk_inj (A : CRing) (I : Ideal A)
    (q1 q2 : PrimeIdeal (QuotRing A I))
    (h : specMap (quotMkHom A I) q1 = specMap (quotMkHom A I) q2) : q1 = q2 := by
  apply prime_ext
  intro x
  induction x using Quot.ind with | _ a =>
  have ha := congrArg (fun p => p.toIdeal.mem a) h
  exact eq_iff_iff.mp ha

private theorem nil_ideal_sub_prime {A : CRing} {I : Ideal A}
    (hNil : IsNilIdeal A I) (p : PrimeIdeal A) (a : A.carrier) (ha : I.mem a) :
    p.toIdeal.mem a := by
  rcases hNil a ha with ⟨n, hn⟩
  apply prime_pow_mem p a n
  rw [hn]
  exact p.toIdeal.zero_mem

private theorem krullDim_of_spec_bij {A B : CRing}
    (toFun : PrimeIdeal A → PrimeIdeal B)
    (invFun : PrimeIdeal B → PrimeIdeal A)
    (hmono : ∀ p q, primeStrictSub p q → primeStrictSub (toFun p) (toFun q))
    (hmonoInv : ∀ p q, primeStrictSub p q → primeStrictSub (invFun p) (invFun q))
    (d : Nat) : hasKrullDimAtLeast A d ↔ hasKrullDimAtLeast B d := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i => toFun (c i), fun i j hij => hmono _ _ (hc i j hij)⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun i => invFun (c i), fun i j hij => hmonoInv _ _ (hc i j hij)⟩

private theorem krullDimEq_of_spec_bij {A B : CRing}
    (toFun : PrimeIdeal A → PrimeIdeal B)
    (invFun : PrimeIdeal B → PrimeIdeal A)
    (hmono : ∀ p q, primeStrictSub p q → primeStrictSub (toFun p) (toFun q))
    (hmonoInv : ∀ p q, primeStrictSub p q → primeStrictSub (invFun p) (invFun q))
    (d : Nat) : hasKrullDimEq A d ↔ hasKrullDimEq B d := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(krullDim_of_spec_bij toFun invFun hmono hmonoInv d).mp h1,
           fun h => h2 ((krullDim_of_spec_bij toFun invFun hmono hmonoInv (d + 1)).mpr h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(krullDim_of_spec_bij toFun invFun hmono hmonoInv d).mpr h1,
           fun h => h2 ((krullDim_of_spec_bij toFun invFun hmono hmonoInv (d + 1)).mp h)⟩

private theorem krullDimEq_of_surj {A B : CRing} (f : CRingHom A B)
    (hsurj : ∀ b : B.carrier, ∃ a : A.carrier, f.toFun a = b) (d : Nat) :
    hasKrullDimEq (QuotRing A (kerIdeal f)) d ↔ hasKrullDimEq B d := by
  let toP : PrimeIdeal (QuotRing A (kerIdeal f)) → PrimeIdeal B := fun p => {
    toIdeal := {
      mem := fun b => ∃ a, f.toFun a = b ∧ p.toIdeal.mem (Quot.mk _ a)
      zero_mem := ⟨A.zero, hom_map_zero f, p.toIdeal.zero_mem⟩
      add_mem := fun ⟨a1, h1, hp1⟩ ⟨a2, h2, hp2⟩ =>
        ⟨A.add a1 a2, by rw [f.map_add, h1, h2], p.toIdeal.add_mem hp1 hp2⟩
      mul_mem_left := fun c _ ⟨a, ha, hpa⟩ => by
        rcases hsurj c with ⟨r, hr⟩
        exact ⟨A.mul r a, by rw [f.map_mul, hr, ha], p.toIdeal.mul_mem_left (Quot.mk _ r) hpa⟩
    }
    one_not_mem := by
      rintro ⟨a, ha, hpa⟩
      have h1 : Quot.mk (idealRel A (kerIdeal f)) a = (QuotRing A (kerIdeal f)).one := by
        apply Quot.sound
        show f.toFun (A.add a (A.neg A.one)) = B.zero
        rw [f.map_add, hom_map_neg, ha, f.map_one, add_right_neg]
      rw [h1] at hpa
      exact p.one_not_mem hpa
    mul_mem_or := fun b1 b2 ⟨a, ha, hpa⟩ => by
      rcases hsurj b1 with ⟨a1, h1⟩
      rcases hsurj b2 with ⟨a2, h2⟩
      have heq : Quot.mk (idealRel A (kerIdeal f)) a =
                 Quot.mk (idealRel A (kerIdeal f)) (A.mul a1 a2) := by
        apply Quot.sound
        show f.toFun (A.add a (A.neg (A.mul a1 a2))) = B.zero
        rw [f.map_add, hom_map_neg, f.map_mul, ha, h1, h2, add_right_neg]
      rw [heq] at hpa
      cases p.mul_mem_or (Quot.mk _ a1) (Quot.mk _ a2) hpa with
      | inl h => exact Or.inl ⟨a1, h1, h⟩
      | inr h => exact Or.inr ⟨a2, h2, h⟩
  }
  let invP : PrimeIdeal B → PrimeIdeal (QuotRing A (kerIdeal f)) := fun q =>
    descendPrime (kerIdeal f) (specMap f q) (fun a ha => by
      show q.toIdeal.mem (f.toFun a)
      rw [ha]
      exact q.toIdeal.zero_mem)
  apply krullDimEq_of_spec_bij toP invP
  · intro p1 p2 ⟨hsub, ⟨x, hx2, hx1⟩⟩
    constructor
    · rintro b ⟨a, ha, hp1⟩
      exact ⟨a, ha, hsub _ hp1⟩
    · induction x using Quot.ind with | _ a =>
      refine ⟨f.toFun a, ⟨a, rfl, hx2⟩, ?_⟩
      rintro ⟨a', ha', hp1⟩
      have heq : Quot.mk (idealRel A (kerIdeal f)) a' = Quot.mk (idealRel A (kerIdeal f)) a := by
        apply Quot.sound
        show f.toFun (A.add a' (A.neg a)) = B.zero
        rw [f.map_add, hom_map_neg, ha', add_right_neg]
      rw [heq] at hp1
      exact hx1 hp1
  · intro q1 q2 ⟨hsub, ⟨b, hb2, hb1⟩⟩
    constructor
    · intro x hx
      induction x using Quot.ind with | _ a =>
      exact hsub (f.toFun a) hx
    · rcases hsurj b with ⟨a, ha⟩
      refine ⟨Quot.mk _ a, ?_, ?_⟩
      · show q2.toIdeal.mem (f.toFun a); rw [ha]; exact hb2
      · show ¬ q1.toIdeal.mem (f.toFun a); rw [ha]; exact hb1

private theorem pillar1_proof : Pillar1SchemeImageAndReduction := by
  constructor
  · intro A B f p ⟨q, hq⟩ a ha
    rw [← hq]
    show q.toIdeal.mem (f.toFun a)
    rw [ha]
    exact q.toIdeal.zero_mem
  · intro A I hNil
    have hdesc : ∀ p : PrimeIdeal A,
        specMap (quotMkHom A I) (descendPrime I p (nil_ideal_sub_prime hNil p)) = p :=
      fun p => prime_ext (fun _ => Iff.rfl)
    refine ⟨specMap_quotMk_inj A I,
            fun p => ⟨descendPrime I p (nil_ideal_sub_prime hNil p), hdesc p⟩, ?_, ?_⟩
    · intro S
      constructor
      · rintro ⟨J, hJ⟩
        let J' : Ideal (QuotRing A I) := {
          mem := fun x => ∃ a, J.mem a ∧ Quot.mk (idealRel A I) a = x
          zero_mem := ⟨A.zero, J.zero_mem, rfl⟩
          add_mem := fun ⟨a1, h1, he1⟩ ⟨a2, h2, he2⟩ =>
            ⟨A.add a1 a2, J.add_mem h1 h2, by rw [← he1, ← he2]; rfl⟩
          mul_mem_left := fun c _ ⟨a, ha, hea⟩ => by
            induction c using Quot.ind with | _ r =>
            exact ⟨A.mul r a, J.mul_mem_left r ha, by rw [← hea]; rfl⟩
        }
        refine ⟨J', fun q => ?_⟩
        dsimp only
        rw [hJ (specMap (quotMkHom A I) q)]
        constructor
        · intro h x ⟨a, ha, hax⟩
          rw [← hax]
          exact h a ha
        · intro h a ha
          exact h (Quot.mk _ a) ⟨a, ha, rfl⟩
      · rintro ⟨J', hJ'⟩
        let J : Ideal A := {
          mem := fun a => J'.mem (Quot.mk (idealRel A I) a)
          zero_mem := J'.zero_mem
          add_mem := fun ha hb => J'.add_mem ha hb
          mul_mem_left := fun a _ hb => J'.mul_mem_left (Quot.mk _ a) hb
        }
        refine ⟨J, fun p => ?_⟩
        have hq := hJ' (descendPrime I p (nil_ideal_sub_prime hNil p))
        dsimp only at hq
        rw [hdesc p] at hq
        rw [hq]
        constructor
        · intro h a ha
          exact h (Quot.mk _ a) ha
        · intro h x hx
          induction x using Quot.ind with | _ a =>
          exact h a hx
    · intro d
      apply krullDimEq_of_spec_bij
        (specMap (quotMkHom A I))
        (fun p => descendPrime I p (nil_ideal_sub_prime hNil p))
      · intro q1 q2 ⟨hsub, ⟨x, hx2, hx1⟩⟩
        constructor
        · intro a ha; exact hsub (Quot.mk _ a) ha
        · induction x using Quot.ind with | _ a =>
          exact ⟨a, hx2, hx1⟩
      · intro p1 p2 ⟨hsub, ⟨a, ha2, ha1⟩⟩
        constructor
        · intro x hx
          induction x using Quot.ind with | _ b =>
          exact hsub b hx
        · exact ⟨Quot.mk _ a, ha2, ha1⟩

/-! ### Section 3: Integral Domains, Polynomial Coefficient Extraction & Pillar 2 -/

private def IsIntegralDomain (R : CRing) : Prop :=
  R.one ≠ R.zero ∧ ∀ a b : R.carrier, R.mul a b = R.zero → a = R.zero ∨ b = R.zero

private theorem field_isIntegralDomain (F : FieldData) : IsIntegralDomain F.toCRing := by
  refine ⟨F.one_ne_zero, fun a b hab => ?_⟩
  cases Classical.em (a = F.zero) with
  | inl ha => exact Or.inl ha
  | inr ha =>
    right
    have h := congrArg (F.mul (F.inv a)) hab
    rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, F.one_mul, mul_zero] at h
    exact h

private def polyCoeff (R : CRing) (p : (Poly R).carrier) (n : Nat) : R.carrier :=
  Quot.lift (fun l => listCoeff R l n) (fun _ _ h => h n) p

private theorem poly_ext (R : CRing) {p q : (Poly R).carrier}
    (h : ∀ n, polyCoeff R p n = polyCoeff R q n) : p = q := by
  induction p using Quot.ind with | _ l1 =>
  induction q using Quot.ind with | _ l2 =>
  exact Quot.sound h

private theorem listCoeff_add_p (R : CRing) : ∀ (l1 l2 : List R.carrier) (n : Nat),
    listCoeff R (listAdd R l1 l2) n = R.add (listCoeff R l1 n) (listCoeff R l2 n)
  | [], _, _ => (R.zero_add _).symm
  | a :: _, [], 0 => (add_zero R a).symm
  | _ :: l1, [], n + 1 => (add_zero R (listCoeff R l1 n)).symm
  | _ :: _, _ :: _, 0 => rfl
  | _ :: l1, _ :: l2, n + 1 => listCoeff_add_p R l1 l2 n

private theorem listCoeff_scale_p (R : CRing) (c : R.carrier) : ∀ (l : List R.carrier) (n : Nat),
    listCoeff R (listScale R c l) n = R.mul c (listCoeff R l n)
  | [], _ => (mul_zero R c).symm
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => listCoeff_scale_p R c l n

private theorem polyCoeff_zero (R : CRing) (n : Nat) :
    polyCoeff R (Poly R).zero n = R.zero := rfl

private theorem polyCoeff_add (R : CRing) (p q : (Poly R).carrier) (n : Nat) :
    polyCoeff R ((Poly R).add p q) n = R.add (polyCoeff R p n) (polyCoeff R q n) := by
  induction p using Quot.ind with | _ l1 =>
  induction q using Quot.ind with | _ l2 =>
  exact listCoeff_add_p R l1 l2 n

private theorem polyCoeff_C (R : CRing) (c : R.carrier) (n : Nat) :
    polyCoeff R ((polyCHom R).toFun c) n = if n = 0 then c else R.zero := by
  cases n <;> rfl

private theorem polyCoeff_C_mul (R : CRing) (c : R.carrier) (p : (Poly R).carrier) (n : Nat) :
    polyCoeff R ((Poly R).mul ((polyCHom R).toFun c) p) n = R.mul c (polyCoeff R p n) := by
  induction p using Quot.ind with | _ l =>
  show listCoeff R (listAdd R (listScale R c l) (R.zero :: [])) n = R.mul c (listCoeff R l n)
  rw [listCoeff_add_p, listCoeff_scale_p]
  cases n with
  | zero => exact add_zero R _
  | succ k =>
    show R.add (R.mul c (listCoeff R l (k + 1))) (listCoeff R [] k) = R.mul c (listCoeff R l (k + 1))
    exact add_zero R _

private theorem polyCoeff_X_mul (R : CRing) (p : (Poly R).carrier) (n : Nat) :
    polyCoeff R ((Poly R).mul (polyX R) p) n =
      match n with | 0 => R.zero | k + 1 => polyCoeff R p k := by
  induction p using Quot.ind with | _ l =>
  show listCoeff R (listAdd R (listScale R R.zero l)
    (R.zero :: listAdd R (listScale R R.one l) (R.zero :: []))) n = _
  rw [listCoeff_add_p, listCoeff_scale_p, zero_mul, R.zero_add]
  cases n with
  | zero => rfl
  | succ k =>
    show listCoeff R (listAdd R (listScale R R.one l) (R.zero :: [])) k = listCoeff R l k
    rw [listCoeff_add_p, listCoeff_scale_p, R.one_mul]
    cases k with
    | zero => exact add_zero R _
    | succ m =>
      show R.add (listCoeff R l (m + 1)) (listCoeff R [] m) = listCoeff R l (m + 1)
      exact add_zero R _

private theorem polyCoeff_X_pow_mul (R : CRing) (p : (Poly R).carrier) :
    ∀ (j n : Nat),
      polyCoeff R ((Poly R).mul (ringPow (Poly R) (polyX R) j) p) n =
        if j ≤ n then polyCoeff R p (n - j) else R.zero
  | 0, n => by
    rw [show ringPow (Poly R) (polyX R) 0 = (Poly R).one from rfl, (Poly R).one_mul]
    simp
  | j + 1, n => by
    have hmul : (Poly R).mul (ringPow (Poly R) (polyX R) (j + 1)) p =
                (Poly R).mul (polyX R) ((Poly R).mul (ringPow (Poly R) (polyX R) j) p) := by
      show (Poly R).mul ((Poly R).mul (ringPow (Poly R) (polyX R) j) (polyX R)) p = _
      rw [(Poly R).mul_comm (ringPow (Poly R) (polyX R) j) (polyX R), (Poly R).mul_assoc]
    rw [hmul, polyCoeff_X_mul]
    cases n with
    | zero => simp
    | succ k =>
      dsimp only
      rw [polyCoeff_X_pow_mul R p j k]
      by_cases h : j ≤ k
      · have h1 : j + 1 ≤ k + 1 := by omega
        have h2 : k + 1 - (j + 1) = k - j := by omega
        simp [h, h1, h2]
      · have h1 : ¬ (j + 1 ≤ k + 1) := by omega
        simp [h, h1]

private theorem poly_cons_eq (R : CRing) (a : R.carrier) (l : List R.carrier) :
    Quot.mk (polyRel R) (a :: l) =
      (Poly R).add ((polyCHom R).toFun a) ((Poly R).mul (polyX R) (Quot.mk (polyRel R) l)) := by
  apply poly_ext
  intro n
  have hx := polyCoeff_X_mul R (Quot.mk (polyRel R) l) n
  rw [polyCoeff_add, polyCoeff_C, hx]
  cases n with
  | zero => exact (add_zero R a).symm
  | succ k => exact (R.zero_add _).symm

private theorem list_exists_max_nonzero {R : CRing} (l : List R.carrier) :
    (∀ n, listCoeff R l n = R.zero) ∨
    (∃ d, listCoeff R l d ≠ R.zero ∧ ∀ n, d < n → listCoeff R l n = R.zero) := by
  induction l with
  | nil => exact Or.inl (fun _ => rfl)
  | cons a l ih =>
    cases ih with
    | inl hz =>
      cases Classical.em (a = R.zero) with
      | inl ha =>
        left
        intro n
        cases n with
        | zero => exact ha
        | succ k => exact hz k
      | inr ha =>
        right
        refine ⟨0, ha, fun n hn => ?_⟩
        cases n with
        | zero => omega
        | succ k => exact hz k
    | inr h =>
      rcases h with ⟨d, hd, hgt⟩
      right
      refine ⟨d + 1, hd, fun n hn => ?_⟩
      cases n with
      | zero => omega
      | succ k => exact hgt k (by omega)

private theorem poly_exists_deg {R : CRing} (p : (Poly R).carrier) :
    p = (Poly R).zero ∨
    (∃ d, polyCoeff R p d ≠ R.zero ∧ ∀ n, d < n → polyCoeff R p n = R.zero) := by
  induction p using Quot.ind with | _ l =>
  cases list_exists_max_nonzero (R := R) l with
  | inl hz => exact Or.inl (poly_ext R hz)
  | inr h => exact Or.inr h

private theorem listCoeff_mul_top {R : CRing} :
    ∀ (l1 l2 : List R.carrier) (d1 d2 : Nat),
      (∀ n, d1 < n → listCoeff R l1 n = R.zero) →
      (∀ n, d2 < n → listCoeff R l2 n = R.zero) →
      listCoeff R (listMul R l1 l2) (d1 + d2) = R.mul (listCoeff R l1 d1) (listCoeff R l2 d2) ∧
      ∀ n, d1 + d2 < n → listCoeff R (listMul R l1 l2) n = R.zero
  | [], l2, d1, d2, _, _ => by
    constructor
    · show R.zero = R.mul R.zero (listCoeff R l2 d2); exact (zero_mul R _).symm
    · intro _ _; rfl
  | a :: l1, l2, 0, d2, h1, h2 => by
    have hl1 : ∀ n, listCoeff R l1 n = R.zero := fun n => h1 (n + 1) (Nat.zero_lt_succ n)
    have hmul0 : ∀ k, listCoeff R (listMul R l1 l2) k = R.zero := by
      intro k
      have heq : Quot.mk (polyRel R) l1 = (Poly R).zero := Quot.sound hl1
      have h0 : (Poly R).mul (Quot.mk (polyRel R) l1) (Quot.mk (polyRel R) l2) = (Poly R).zero := by
        rw [heq]
        exact zero_mul (Poly R) _
      exact congrArg (fun p => polyCoeff R p k) h0
    constructor
    · show listCoeff R (listAdd R (listScale R a l2) (R.zero :: listMul R l1 l2)) (0 + d2) =
           R.mul a (listCoeff R l2 d2)
      rw [Nat.zero_add, listCoeff_add_p, listCoeff_scale_p]
      cases d2 with
      | zero => exact add_zero R _
      | succ k =>
        show R.add (R.mul a (listCoeff R l2 (k + 1))) (listCoeff R (listMul R l1 l2) k) = _
        rw [hmul0 k, add_zero]
    · intro n hn
      show listCoeff R (listAdd R (listScale R a l2) (R.zero :: listMul R l1 l2)) n = R.zero
      rw [listCoeff_add_p, listCoeff_scale_p, h2 n (by omega), mul_zero, R.zero_add]
      cases n with
      | zero => rfl
      | succ k => exact hmul0 k
  | a :: l1, l2, d1 + 1, d2, h1, h2 => by
    have ih := listCoeff_mul_top l1 l2 d1 d2 (fun n hn => h1 (n + 1) (by omega)) h2
    constructor
    · show listCoeff R (listAdd R (listScale R a l2) (R.zero :: listMul R l1 l2)) (d1 + 1 + d2) =
           R.mul (listCoeff R l1 d1) (listCoeff R l2 d2)
      rw [listCoeff_add_p, listCoeff_scale_p, h2 (d1 + 1 + d2) (by omega), mul_zero, R.zero_add]
      have hidx : d1 + 1 + d2 = (d1 + d2) + 1 := by omega
      rw [hidx]
      exact ih.1
    · intro n hn
      show listCoeff R (listAdd R (listScale R a l2) (R.zero :: listMul R l1 l2)) n = R.zero
      rw [listCoeff_add_p, listCoeff_scale_p, h2 n (by omega), mul_zero, R.zero_add]
      cases n with
      | zero => omega
      | succ k => exact ih.2 k (by omega)

private theorem poly_isIntegralDomain {R : CRing} (hR : IsIntegralDomain R) :
    IsIntegralDomain (Poly R) := by
  constructor
  · intro h
    exact hR.1 (congrArg (fun p => polyCoeff R p 0) h)
  · intro p q hpq
    cases poly_exists_deg p with
    | inl hp => exact Or.inl hp
    | inr hpd =>
      cases poly_exists_deg q with
      | inl hq => exact Or.inr hq
      | inr hqd =>
        rcases hpd with ⟨d1, hd1, hgt1⟩
        rcases hqd with ⟨d2, hd2, hgt2⟩
        exfalso
        induction p using Quot.ind with | _ l1 =>
        induction q using Quot.ind with | _ l2 =>
        have htop := (listCoeff_mul_top l1 l2 d1 d2 hgt1 hgt2).1
        have hz : listCoeff R (listMul R l1 l2) (d1 + d2) = R.zero :=
          congrArg (fun x => polyCoeff R x (d1 + d2)) hpq
        rw [htop] at hz
        cases hR.2 _ _ hz with
        | inl h1 => exact hd1 h1
        | inr h2 => exact hd2 h2

private def zeroPrime {R : CRing} (hR : IsIntegralDomain R) : PrimeIdeal R where
  toIdeal := {
    mem := fun a => a = R.zero
    zero_mem := rfl
    add_mem := fun ha hb => by rw [ha, hb, R.zero_add]
    mul_mem_left := fun _ _ hb => by rw [hb, mul_zero]
  }
  one_not_mem := hR.1
  mul_mem_or := hR.2

private theorem polyEval2Hom_C {A B : CRing} (φ : CRingHom A B) (b : B.carrier) (a : A.carrier) :
    (polyEval2Hom φ b).toFun ((polyCHom A).toFun a) = φ.toFun a := by
  change B.add (φ.toFun a) (B.mul b B.zero) = φ.toFun a
  rw [mul_zero, add_zero]

private theorem polyEval2Hom_X {A B : CRing} (φ : CRingHom A B) (b : B.carrier) :
    (polyEval2Hom φ b).toFun (polyX A) = b := by
  change B.add (φ.toFun A.zero) (B.mul b (B.add (φ.toFun A.one) (B.mul b B.zero))) = b
  rw [hom_map_zero φ, B.zero_add, φ.map_one, mul_zero, add_zero, mul_one]

private theorem shearOrbitMap_coeff (F : FieldData) (f : (Poly (Poly F.toCRing)).carrier) :
    ∀ j : Nat,
      polyCoeff (Poly F.toCRing) ((shearOrbitMap F).toFun f) j =
        (Poly F.toCRing).mul (ringPow (Poly F.toCRing) (polyX F.toCRing) j)
                             (polyCoeff (Poly F.toCRing) f j) := by
  induction f using Quot.ind with | _ l =>
  induction l with
  | nil =>
    intro j
    show (Poly F.toCRing).zero = (Poly F.toCRing).mul _ (Poly F.toCRing).zero
    exact (mul_zero (Poly F.toCRing) _).symm
  | cons a l ih =>
    intro j
    have hsplit : (shearOrbitMap F).toFun (Quot.mk (polyRel (Poly F.toCRing)) (a :: l)) =
        (Poly (Poly F.toCRing)).add
          ((polyCHom (Poly F.toCRing)).toFun a)
          ((Poly (Poly F.toCRing)).mul
            ((polyCHom (Poly F.toCRing)).toFun (polyX F.toCRing))
            ((Poly (Poly F.toCRing)).mul (polyX (Poly F.toCRing))
              ((shearOrbitMap F).toFun (Quot.mk (polyRel (Poly F.toCRing)) l)))) := by
      rw [poly_cons_eq (Poly F.toCRing) a l, (shearOrbitMap F).map_add]
      rw [(shearOrbitMap F).map_mul (polyX (Poly F.toCRing)) (Quot.mk (polyRel (Poly F.toCRing)) l)]
      have hC : (shearOrbitMap F).toFun ((polyCHom (Poly F.toCRing)).toFun a) =
                (polyCHom (Poly F.toCRing)).toFun a :=
        polyEval2Hom_C (polyCHom (Poly F.toCRing)) _ a
      have hX : (shearOrbitMap F).toFun (polyX (Poly F.toCRing)) =
                (Poly (Poly F.toCRing)).mul ((polyCHom (Poly F.toCRing)).toFun (polyX F.toCRing))
                                            (polyX (Poly F.toCRing)) :=
        polyEval2Hom_X (polyCHom (Poly F.toCRing)) _
      rw [hC, hX, (Poly (Poly F.toCRing)).mul_assoc]
    rw [hsplit, polyCoeff_add, polyCoeff_C, polyCoeff_C_mul, polyCoeff_X_mul]
    cases j with
    | zero =>
      dsimp only
      rw [mul_zero, add_zero]
      show a = (Poly F.toCRing).mul (Poly F.toCRing).one a
      exact ((Poly F.toCRing).one_mul a).symm
    | succ k =>
      dsimp only
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [(Poly F.toCRing).zero_add, ih k]
      show (Poly F.toCRing).mul (polyX F.toCRing)
             ((Poly F.toCRing).mul (ringPow (Poly F.toCRing) (polyX F.toCRing) k) (listCoeff (Poly F.toCRing) l k)) =
           (Poly F.toCRing).mul ((Poly F.toCRing).mul (ringPow (Poly F.toCRing) (polyX F.toCRing) k) (polyX F.toCRing))
             (listCoeff (Poly F.toCRing) l k)
      rw [← (Poly F.toCRing).mul_assoc, (Poly F.toCRing).mul_comm (polyX F.toCRing)]

private theorem shearOrbitMap_inj (F : FieldData) (f : (Poly (Poly F.toCRing)).carrier)
    (hf : (shearOrbitMap F).toFun f = (Poly (Poly F.toCRing)).zero) :
    f = (Poly (Poly F.toCRing)).zero := by
  apply poly_ext
  intro j
  have hj := congrArg (fun g => polyCoeff (Poly F.toCRing) g j) hf
  rw [shearOrbitMap_coeff F f j, polyCoeff_zero] at hj
  apply poly_ext
  intro n
  have hjn := congrArg (fun p => polyCoeff F.toCRing p (j + n)) hj
  rw [polyCoeff_X_pow_mul F.toCRing _ j (j + n), polyCoeff_zero] at hjn
  have hle : j ≤ j + n := by omega
  have hsub : j + n - j = n := by omega
  simp only [hle, ↓reduceIte, hsub] at hjn
  exact hjn

private def evX0Hom (F : FieldData) : CRingHom (Poly (Poly F.toCRing)) (Poly F.toCRing) :=
  polyEval2Hom (compHom (polyCHom F.toCRing) (polyEvalHom F.toCRing F.zero)) (polyX F.toCRing)

private theorem evX0Hom_coeff (F : FieldData) (f : (Poly (Poly F.toCRing)).carrier) :
    ∀ j : Nat, polyCoeff F.toCRing ((evX0Hom F).toFun f) j =
               polyCoeff F.toCRing (polyCoeff (Poly F.toCRing) f j) 0 := by
  induction f using Quot.ind with | _ l =>
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro j
    have hev0 : (polyEvalHom F.toCRing F.zero).toFun a = polyCoeff F.toCRing a 0 := by
      induction a using Quot.ind with | _ la =>
      cases la with
      | nil => rfl
      | cons c _ =>
        show F.add c (F.mul F.zero _) = c
        rw [zero_mul, add_zero]
    have hsplit : (evX0Hom F).toFun (Quot.mk (polyRel (Poly F.toCRing)) (a :: l)) =
        (Poly F.toCRing).add
          ((polyCHom F.toCRing).toFun (polyCoeff F.toCRing a 0))
          ((Poly F.toCRing).mul (polyX F.toCRing)
            ((evX0Hom F).toFun (Quot.mk (polyRel (Poly F.toCRing)) l))) := by
      rw [poly_cons_eq (Poly F.toCRing) a l, (evX0Hom F).map_add]
      rw [(evX0Hom F).map_mul (polyX (Poly F.toCRing)) (Quot.mk (polyRel (Poly F.toCRing)) l)]
      have hC : (evX0Hom F).toFun ((polyCHom (Poly F.toCRing)).toFun a) =
                (polyCHom F.toCRing).toFun ((polyEvalHom F.toCRing F.zero).toFun a) :=
        polyEval2Hom_C (compHom (polyCHom F.toCRing) (polyEvalHom F.toCRing F.zero)) _ a
      have hX : (evX0Hom F).toFun (polyX (Poly F.toCRing)) = polyX F.toCRing :=
        polyEval2Hom_X (compHom (polyCHom F.toCRing) (polyEvalHom F.toCRing F.zero)) _
      rw [hC, hX, hev0]
    rw [hsplit, polyCoeff_add, polyCoeff_C, polyCoeff_X_mul]
    cases j with
    | zero => dsimp only; exact add_zero F.toCRing _
    | succ k => dsimp only; simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [F.zero_add, ih k]; rfl

private def primeX (F : FieldData) : PrimeIdeal (Poly (Poly F.toCRing)) :=
  specMap (evX0Hom F) (zeroPrime (poly_isIntegralDomain (field_isIntegralDomain F)))

private def ev00Hom (F : FieldData) : CRingHom (Poly (Poly F.toCRing)) F.toCRing :=
  compHom (polyEvalHom F.toCRing F.zero) (evX0Hom F)

private def primeXY (F : FieldData) : PrimeIdeal (Poly (Poly F.toCRing)) :=
  specMap (ev00Hom F) (zeroPrime (field_isIntegralDomain F))

private theorem ev00Hom_eq (F : FieldData) (f : (Poly (Poly F.toCRing)).carrier) :
    (ev00Hom F).toFun f = polyCoeff F.toCRing (polyCoeff (Poly F.toCRing) f 0) 0 := by
  have hev : ∀ p : (Poly F.toCRing).carrier, (polyEvalHom F.toCRing F.zero).toFun p = polyCoeff F.toCRing p 0 := by
    intro p
    induction p using Quot.ind with | _ l =>
    cases l with
    | nil => rfl
    | cons c _ =>
      show F.add c (F.mul F.zero _) = c
      rw [zero_mul, add_zero]
  show (polyEvalHom F.toCRing F.zero).toFun ((evX0Hom F).toFun f) = _
  rw [hev, evX0Hom_coeff F f 0]

private theorem pillar2_proof : Pillar2OrbitNotLocallyClosed := by
  intro F hLC
  rcases hLC with ⟨U, Z, ⟨IU, hU⟩, ⟨IZ, hZ⟩, hUZ⟩
  let A := Poly (Poly F.toCRing)
  have hDomF : IsIntegralDomain F.toCRing := field_isIntegralDomain F
  have hDomA : IsIntegralDomain A := poly_isIntegralDomain (poly_isIntegralDomain hDomF)
  -- 1. `(0)` is in `specImage (shearOrbitMap F)`, hence in `Z = V(IZ)`, forcing `IZ = (0)`.
  have h0_im : specImage (shearOrbitMap F) (zeroPrime hDomA) := by
    refine ⟨zeroPrime hDomA, prime_ext fun f => ?_⟩
    show (shearOrbitMap F).toFun f = A.zero ↔ f = A.zero
    exact ⟨shearOrbitMap_inj F f, fun hf => by rw [hf, hom_map_zero]⟩
  have h0_Z : zarV A IZ (zeroPrime hDomA) := (hZ _).mp ((hUZ _).mp h0_im).2
  -- 2. `(x, y)` is in `specImage (shearOrbitMap F)`, hence in `U = D(IU)`.
  have hxy_im : specImage (shearOrbitMap F) (primeXY F) := by
    refine ⟨primeXY F, prime_ext fun f => ?_⟩
    show (ev00Hom F).toFun ((shearOrbitMap F).toFun f) = F.zero ↔ (ev00Hom F).toFun f = F.zero
    rw [ev00Hom_eq, ev00Hom_eq, shearOrbitMap_coeff F f 0]
    show polyCoeff F.toCRing ((Poly F.toCRing).mul (Poly F.toCRing).one (polyCoeff (Poly F.toCRing) f 0)) 0 = F.zero ↔ _
    rw [(Poly F.toCRing).one_mul]
  have hxy_U : ∃ g : A.carrier, IU.mem g ∧ ¬ (primeXY F).toIdeal.mem g :=
    (hU _).mp ((hUZ _).mp hxy_im).1
  rcases hxy_U with ⟨g, hgIU, hgNotXY⟩
  -- 3. `(x) ⊆ (x, y)`, so `g ∉ (x)` and `(x) ∈ U`, while `(x) ∈ Z` since `IZ ⊆ (0) ⊆ (x)`.
  have hx_U : U (primeX F) := by
    apply (hU _).mpr
    refine ⟨g, hgIU, fun hgX => hgNotXY ?_⟩
    show (ev00Hom F).toFun g = F.zero
    rw [ev00Hom_eq, ← evX0Hom_coeff F g 0]
    have hx0 : (evX0Hom F).toFun g = (Poly F.toCRing).zero := hgX
    rw [hx0]; rfl
  have hx_Z : Z (primeX F) := by
    apply (hZ _).mpr
    intro a ha
    have ha0 : a = A.zero := h0_Z a ha
    rw [ha0]
    exact (primeX F).toIdeal.zero_mem
  -- 4. Hence `(x) ∈ specImage (shearOrbitMap F)`, contradiction!
  have hx_im : specImage (shearOrbitMap F) (primeX F) := (hUZ _).mpr ⟨hx_U, hx_Z⟩
  rcases hx_im with ⟨q, hq⟩
  let xEl : A.carrier := (polyCHom (Poly F.toCRing)).toFun (polyX F.toCRing)
  let yEl : A.carrier := polyX (Poly F.toCRing)
  have hx_mem : (primeX F).toIdeal.mem xEl := by
    show (evX0Hom F).toFun xEl = (Poly F.toCRing).zero
    apply poly_ext
    intro j
    rw [evX0Hom_coeff F xEl j, polyCoeff_C]
    cases j with
    | zero => rfl
    | succ _ => rfl
  rw [← hq] at hx_mem
  have hux : q.toIdeal.mem ((shearOrbitMap F).toFun xEl) := hx_mem
  have hshX : (shearOrbitMap F).toFun xEl = xEl := by
    apply poly_ext
    intro j
    rw [shearOrbitMap_coeff F xEl j, polyCoeff_C]
    cases j with
    | zero => exact (Poly F.toCRing).one_mul _
    | succ k => exact mul_zero (Poly F.toCRing) _
  have hshY : (shearOrbitMap F).toFun yEl = A.mul xEl yEl := by
    apply poly_ext
    intro j
    rw [shearOrbitMap_coeff F yEl j, polyCoeff_C_mul]
    cases j with
    | zero =>
      show (Poly F.toCRing).mul (Poly F.toCRing).one (Poly F.toCRing).zero =
           (Poly F.toCRing).mul (polyX F.toCRing) (Poly F.toCRing).zero
      rw [mul_zero, mul_zero]
    | succ k =>
      cases k with
      | zero =>
        show (Poly F.toCRing).mul ((Poly F.toCRing).mul (Poly F.toCRing).one (polyX F.toCRing)) (Poly F.toCRing).one =
             (Poly F.toCRing).mul (polyX F.toCRing) (Poly F.toCRing).one
        rw [(Poly F.toCRing).one_mul]
      | succ m =>
        show (Poly F.toCRing).mul _ (Poly F.toCRing).zero =
             (Poly F.toCRing).mul (polyX F.toCRing) (Poly F.toCRing).zero
        rw [mul_zero, mul_zero]
  rw [hshX] at hux
  have huv : q.toIdeal.mem ((shearOrbitMap F).toFun yEl) := by
    rw [hshY, A.mul_comm]
    exact q.toIdeal.mul_mem_left yEl hux
  have hy_mem : (primeX F).toIdeal.mem yEl := by
    rw [← hq]; exact huv
  have hy1 : polyCoeff F.toCRing ((evX0Hom F).toFun yEl) 1 = F.zero :=
    congrArg (fun p => polyCoeff F.toCRing p 1) hy_mem
  rw [evX0Hom_coeff F yEl 1] at hy1
  exact F.one_ne_zero hy1

/-! ### Section 4: Euclidean Division in `F[t]` & Pillar 3 (Krull Dimensions & Stabilizer Jump) -/

private theorem field_krullDim_zero (F : FieldData) : hasKrullDimEq F.toCRing 0 := by
  constructor
  · refine ⟨fun _ => zeroPrime (field_isIntegralDomain F), fun i j hij => ?_⟩
    omega
  · rintro ⟨c, hc⟩
    have h01 := hc ⟨0, by omega⟩ ⟨1, by omega⟩ (show 0 < 1 by omega)
    rcases h01.2 with ⟨a, ha1, ha0⟩
    cases Classical.em (a = F.zero) with
    | inl hz => exact ha0 (by rw [hz]; exact (c ⟨0, by omega⟩).toIdeal.zero_mem)
    | inr hnz =>
      have h1 : (c ⟨1, by omega⟩).toIdeal.mem F.one := by
        rw [← F.mul_inv_cancel a hnz, F.mul_comm]
        exact (c ⟨1, by omega⟩).toIdeal.mul_mem_left (F.inv a) ha1
      exact (c ⟨1, by omega⟩).one_not_mem h1

private theorem poly_euclid_div (F : FieldData) (g : (Poly F.toCRing).carrier) (dg : Nat)
    (hdg : polyCoeff F.toCRing g dg ≠ F.zero)
    (hgtg : ∀ n, dg < n → polyCoeff F.toCRing g n = F.zero) :
    ∀ (m : Nat) (h : (Poly F.toCRing).carrier),
      (∀ n, m < n → polyCoeff F.toCRing h n = F.zero) →
      ∃ q r : (Poly F.toCRing).carrier,
        h = (Poly F.toCRing).add ((Poly F.toCRing).mul q g) r ∧
        ∀ n, dg ≤ n → polyCoeff F.toCRing r n = F.zero := by
  intro m
  induction m with
  | zero =>
    intro h hgt
    cases dg with
    | zero =>
      let c := F.mul (polyCoeff F.toCRing h 0) (F.inv (polyCoeff F.toCRing g 0))
      refine ⟨(polyCHom F.toCRing).toFun c, (Poly F.toCRing).zero, ?_, fun _ _ => rfl⟩
      rw [add_zero]
      apply poly_ext
      intro n
      rw [polyCoeff_C_mul]
      cases n with
      | zero =>
        show polyCoeff F.toCRing h 0 =
             F.mul (F.mul (polyCoeff F.toCRing h 0) (F.inv (polyCoeff F.toCRing g 0)))
                   (polyCoeff F.toCRing g 0)
        rw [F.mul_assoc, F.mul_comm (F.inv _) _, F.mul_inv_cancel _ hdg, mul_one]
      | succ k =>
        rw [hgt (k + 1) (Nat.zero_lt_succ k), hgtg (k + 1) (Nat.zero_lt_succ k), mul_zero]
    | succ dg' =>
      refine ⟨(Poly F.toCRing).zero, h, ?_, fun n hn => hgt n (by omega)⟩
      rw [zero_mul, (Poly F.toCRing).zero_add]
  | succ m ih =>
    intro h hgt
    by_cases hmd : m + 1 < dg
    · refine ⟨(Poly F.toCRing).zero, h, ?_, fun n hn => hgt n (by omega)⟩
      rw [zero_mul, (Poly F.toCRing).zero_add]
    · let k := m + 1 - dg
      let c := F.mul (polyCoeff F.toCRing h (m + 1)) (F.inv (polyCoeff F.toCRing g dg))
      let term := (Poly F.toCRing).mul ((polyCHom F.toCRing).toFun c)
                    (ringPow (Poly F.toCRing) (polyX F.toCRing) k)
      let h' := (Poly F.toCRing).add h ((Poly F.toCRing).neg ((Poly F.toCRing).mul term g))
      have hh' : ∀ n, m < n → polyCoeff F.toCRing h' n = F.zero := by
        intro n hn
        have hneg : ∀ p : (Poly F.toCRing).carrier,
            polyCoeff F.toCRing ((Poly F.toCRing).neg p) n = F.neg (polyCoeff F.toCRing p n) := by
          intro p
          have h0 := polyCoeff_add F.toCRing p ((Poly F.toCRing).neg p) n
          rw [add_right_neg, polyCoeff_zero] at h0
          have h2 := congrArg (F.add (F.neg (polyCoeff F.toCRing p n))) h0.symm
          rw [← F.add_assoc, F.add_left_neg, F.zero_add, add_zero] at h2
          exact h2
        rw [polyCoeff_add, hneg, (Poly F.toCRing).mul_assoc, polyCoeff_C_mul,
            polyCoeff_X_pow_mul F.toCRing g k n]
        by_cases hkn : k ≤ n
        · simp only [hkn, ↓reduceIte]
          by_cases hnm : n = m + 1
          · subst hnm
            have hsub : m + 1 - k = dg := by omega
            rw [hsub, F.mul_assoc, F.mul_comm (F.inv _) _, F.mul_inv_cancel _ hdg, mul_one,
                add_right_neg]
          · rw [hgt n (by omega), hgtg (n - k) (by omega), mul_zero, neg_zero, F.zero_add]
        · simp only [hkn, ↓reduceIte]
          rw [hgt n (by omega), mul_zero, neg_zero, F.zero_add]
      rcases ih h' hh' with ⟨q', r, hqr, hr⟩
      refine ⟨(Poly F.toCRing).add term q', r, ?_, hr⟩
      rw [right_distrib, (Poly F.toCRing).add_assoc, ← hqr]
      show h = (Poly F.toCRing).add ((Poly F.toCRing).mul term g)
                 ((Poly F.toCRing).add h ((Poly F.toCRing).neg ((Poly F.toCRing).mul term g)))
      rw [(Poly F.toCRing).add_comm h _, ← (Poly F.toCRing).add_assoc,
          add_right_neg, (Poly F.toCRing).zero_add]

private theorem nat_min_witness (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ d, P d ∧ ∀ m, m < d → ¬ P m := by
  have hstrong : ∀ n, P n → ∃ d, P d ∧ ∀ m, m < d → ¬ P m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      cases Classical.em (∃ m, m < n ∧ P m) with
      | inl hex =>
        rcases hex with ⟨m, hmn, hm⟩
        exact ih m hmn hm
      | inr hno =>
        exact ⟨n, hn, fun m hmn hm => hno ⟨m, hmn, hm⟩⟩
  rcases h with ⟨n, hn⟩
  exact hstrong n hn

private theorem poly_krullDim_one (F : FieldData) : hasKrullDimEq (Poly F.toCRing) 1 := by
  let P := Poly F.toCRing
  have hDomF := field_isIntegralDomain F
  have hDomP := poly_isIntegralDomain hDomF
  constructor
  · -- `dim(F[t]) ≥ 1` via `(0) ⊊ (t)`.
    let p0 : PrimeIdeal P := zeroPrime hDomP
    let p1 : PrimeIdeal P := specMap (polyEvalHom F.toCRing F.zero) (zeroPrime hDomF)
    refine ⟨fun i => if i.val = 0 then p0 else p1, fun i j hij => ?_⟩
    have hi : i.val = 0 := by omega
    have hj : j.val ≠ 0 := by omega
    simp only [hi, hj, ↓reduceIte]
    refine ⟨fun a ha => by rw [ha]; exact p1.toIdeal.zero_mem, ⟨polyX F.toCRing, ?_, ?_⟩⟩
    · show F.add F.zero (F.mul F.zero (F.add F.one (F.mul F.zero F.zero))) = F.zero
      rw [zero_mul, F.zero_add]
    · intro hx
      exact F.one_ne_zero (congrArg (fun p => polyCoeff F.toCRing p 1) hx)
  · -- `¬ dim(F[t]) ≥ 2`: every nonzero prime ideal in `F[t]` is maximal.
    rintro ⟨c, hc⟩
    have h01 := hc ⟨0, by omega⟩ ⟨1, by omega⟩ (show 0 < 1 by omega)
    have h12 := hc ⟨1, by omega⟩ ⟨2, by omega⟩ (show 1 < 2 by omega)
    let p1 := c ⟨1, by omega⟩
    let p2 := c ⟨2, by omega⟩
    rcases h01.2 with ⟨g0, hg0_in, hg0_not0⟩
    have hg0_nz : g0 ≠ P.zero := fun hz => hg0_not0 (by rw [hz]; exact (c ⟨0, by omega⟩).toIdeal.zero_mem)
    rcases h12.2 with ⟨h, hh_in2, hh_not1⟩
    -- Consider the ideal `I = p1 + (h) ⊆ p2`, and pick a nonzero element `d ∈ I` of minimal degree.
    let I : Ideal P := {
      mem := fun x => ∃ a b : P.carrier, p1.toIdeal.mem a ∧ x = P.add a (P.mul b h)
      zero_mem := ⟨P.zero, P.zero, p1.toIdeal.zero_mem, by rw [zero_mul, P.zero_add]⟩
      add_mem := fun ⟨a1, b1, ha1, h1⟩ ⟨a2, b2, ha2, h2⟩ =>
        ⟨P.add a1 a2, P.add b1 b2, p1.toIdeal.add_mem ha1 ha2, by
          rw [h1, h2, right_distrib, P.add_assoc a1, ← P.add_assoc (P.mul b1 h) a2,
              P.add_comm (P.mul b1 h) a2, P.add_assoc a2, ← P.add_assoc a1 a2]⟩
      mul_mem_left := fun r _ ⟨a, b, ha, hx⟩ =>
        ⟨P.mul r a, P.mul r b, p1.toIdeal.mul_mem_left r ha, by
          rw [hx, P.left_distrib, P.mul_assoc]⟩
    }
    have hI_sub : ∀ x, I.mem x → p2.toIdeal.mem x := by
      rintro x ⟨a, b, ha, rfl⟩
      exact p2.toIdeal.add_mem (h12.1 a ha) (p2.toIdeal.mul_mem_left b hh_in2)
    have hHasDeg : ∃ d, ∃ f : P.carrier, I.mem f ∧ polyCoeff F.toCRing f d ≠ F.zero ∧
        ∀ n, d < n → polyCoeff F.toCRing f n = F.zero := by
      cases poly_exists_deg g0 with
      | inl hz => exact False.elim (hg0_nz hz)
      | inr hd =>
        rcases hd with ⟨d, hd1, hd2⟩
        exact ⟨d, g0, ⟨g0, P.zero, hg0_in, by rw [zero_mul, add_zero]⟩, hd1, hd2⟩
    rcases nat_min_witness _ hHasDeg with ⟨dmin, ⟨g, hgI, hdg, hgtg⟩, hmin⟩
    have hdiv_I : ∀ x : P.carrier, I.mem x → ∃ q : P.carrier, x = P.mul q g := by
      intro x hxI
      cases poly_exists_deg x with
      | inl hx0 => exact ⟨P.zero, by rw [hx0, zero_mul]⟩
      | inr hxd =>
        rcases hxd with ⟨dx, _, hgtx⟩
        rcases poly_euclid_div F g dmin hdg hgtg dx x hgtx with ⟨q, r, hqr, hrg⟩
        have hrI : I.mem r := by
          have hsub := ideal_sub_mem I hxI (I.mul_mem_left q hgI)
          have hrw : P.add x (P.neg (P.mul q g)) = r := by
            rw [hqr, P.add_comm (P.mul q g) r, P.add_assoc, add_right_neg, add_zero]
          rw [hrw] at hsub
          exact hsub
        cases poly_exists_deg r with
        | inl hr0 => exact ⟨q, by rw [hqr, hr0, add_zero]⟩
        | inr hrd =>
          rcases hrd with ⟨dr, hdr1, hdr2⟩
          exfalso
          have hdr_lt : dr < dmin := by
            cases Classical.em (dmin ≤ dr) with
            | inl hle => exact False.elim (hdr1 (hrg dr hle))
            | inr hlt => omega
          exact hmin dr hdr_lt ⟨r, hrI, hdr1, hdr2⟩
    -- Similarly, pick a nonzero element `u ∈ p1` of minimal degree `du`.
    have hHasDeg1 : ∃ d, ∃ f : P.carrier, p1.toIdeal.mem f ∧ polyCoeff F.toCRing f d ≠ F.zero ∧
        ∀ n, d < n → polyCoeff F.toCRing f n = F.zero := by
      cases poly_exists_deg g0 with
      | inl hz => exact False.elim (hg0_nz hz)
      | inr hd => rcases hd with ⟨d, hd1, hd2⟩; exact ⟨d, g0, hg0_in, hd1, hd2⟩
    rcases nat_min_witness _ hHasDeg1 with ⟨du, ⟨u, hu1, hdu, hgtu⟩, hmin1⟩
    have huI : I.mem u := ⟨u, P.zero, hu1, by rw [zero_mul, add_zero]⟩
    rcases hdiv_I u huI with ⟨q, hq⟩
    have hq_nz : q ≠ P.zero := by
      intro hqz
      rw [hqz, zero_mul] at hq
      exact hdu (by rw [hq]; rfl)
    cases p1.mul_mem_or q g (by rw [← hq]; exact hu1) with
    | inr hg1 =>
      -- `g ∈ p1`, and `g | h` since `h ∈ I`, so `h ∈ p1`, contradiction!
      have hhI : I.mem h := ⟨P.zero, P.one, p1.toIdeal.zero_mem, by rw [P.one_mul, P.zero_add]⟩
      rcases hdiv_I h hhI with ⟨qh, hqh⟩
      exact hh_not1 (by rw [hqh]; exact p1.toIdeal.mul_mem_left qh hg1)
    | inl hq1 =>
      -- `q ∈ p1`, so `deg(q) ≥ du`, forcing `dmin = 0`, hence `g` is a nonzero constant in `p2`!
      cases poly_exists_deg q with
      | inl hqz => exact False.elim (hq_nz hqz)
      | inr hqd =>
        rcases hqd with ⟨dq, hdq1, hdq2⟩
        have hdu_le_dq : du ≤ dq := by
          cases Classical.em (dq < du) with
          | inl hlt => exact False.elim (hmin1 dq hlt ⟨q, hq1, hdq1, hdq2⟩)
          | inr hge => omega
        have hdq_add : dq + dmin ≤ du := by
          cases Classical.em (du < dq + dmin) with
          | inl hlt =>
            exfalso
            have hu_zero : polyCoeff F.toCRing u (dq + dmin) = F.zero := hgtu (dq + dmin) hlt
            rw [hq] at hu_zero
            induction q using Quot.ind with | _ lq =>
            induction g using Quot.ind with | _ lg =>
            have htop := (listCoeff_mul_top lq lg dq dmin hdq2 hgtg).1
            have hz : F.mul (listCoeff F.toCRing lq dq) (listCoeff F.toCRing lg dmin) = F.zero := by
              rw [← htop]; exact hu_zero
            cases hDomF.2 _ _ hz with
            | inl h1 => exact hdq1 h1
            | inr h2 => exact hdg h2
          | inr hle => omega
        have hdmin0 : dmin = 0 := by omega
        subst hdmin0
        have hg_const : g = (polyCHom F.toCRing).toFun (polyCoeff F.toCRing g 0) := by
          apply poly_ext
          intro n
          rw [polyCoeff_C]
          cases n with
          | zero => rfl
          | succ k => exact hgtg (k + 1) (Nat.zero_lt_succ k)
        have h1_p2 : p2.toIdeal.mem P.one := by
          have hgp2 : p2.toIdeal.mem g := hI_sub g hgI
          let c0 := polyCoeff F.toCRing g 0
          have hmul1 : P.mul ((polyCHom F.toCRing).toFun (F.inv c0)) g = P.one := by
            conv => lhs; arg 3; rw [hg_const]
            rw [← (polyCHom F.toCRing).map_mul, F.mul_comm, F.mul_inv_cancel c0 hdg,
                (polyCHom F.toCRing).map_one]
          rw [← hmul1]
          exact p2.toIdeal.mul_mem_left _ hgp2
        exact p2.one_not_mem h1_p2

private theorem shearOrbitP1_surj (F : FieldData) (p : (Poly F.toCRing).carrier) :
    ∃ f : (Poly (Poly F.toCRing)).carrier, (shearOrbitP1 F).toFun f = p := by
  induction p using Quot.ind with | _ l =>
  induction l with
  | nil => exact ⟨(Poly (Poly F.toCRing)).zero, hom_map_zero (shearOrbitP1 F)⟩
  | cons a l ih =>
    rcases ih with ⟨f, hf⟩
    refine ⟨(Poly (Poly F.toCRing)).add
              ((polyCHom (Poly F.toCRing)).toFun ((polyCHom F.toCRing).toFun a))
              ((Poly (Poly F.toCRing)).mul (polyX (Poly F.toCRing)) f), ?_⟩
    rw [(shearOrbitP1 F).map_add, (shearOrbitP1 F).map_mul, hf]
    have hC : (shearOrbitP1 F).toFun
        ((polyCHom (Poly F.toCRing)).toFun ((polyCHom F.toCRing).toFun a)) =
        (polyCHom F.toCRing).toFun a := by
      show (Poly F.toCRing).add
             ((polyCHom F.toCRing).toFun (F.add a (F.mul F.one F.zero)))
             ((Poly F.toCRing).mul (polyX F.toCRing) (Poly F.toCRing).zero) = _
      rw [mul_zero, add_zero, mul_zero, add_zero]
    have hX : (shearOrbitP1 F).toFun (polyX (Poly F.toCRing)) = polyX F.toCRing := by
      show (Poly F.toCRing).add
             ((polyCHom F.toCRing).toFun ((polyEvalHom F.toCRing F.one).toFun (Poly F.toCRing).zero))
             ((Poly F.toCRing).mul (polyX F.toCRing)
               ((Poly F.toCRing).add
                 ((polyCHom F.toCRing).toFun ((polyEvalHom F.toCRing F.one).toFun (Poly F.toCRing).one))
                 ((Poly F.toCRing).mul (polyX F.toCRing) (Poly F.toCRing).zero))) = _
      rw [hom_map_zero (polyEvalHom F.toCRing F.one), hom_map_zero (polyCHom F.toCRing),
          (Poly F.toCRing).zero_add, (polyEvalHom F.toCRing F.one).map_one,
          (polyCHom F.toCRing).map_one, mul_zero, add_zero, mul_one]
    rw [hC, hX, ← poly_cons_eq F.toCRing a l]

private theorem ev00Hom_surj (F : FieldData) (c : F.carrier) :
    ∃ f : (Poly (Poly F.toCRing)).carrier, (ev00Hom F).toFun f = c := by
  refine ⟨(polyCHom (Poly F.toCRing)).toFun ((polyCHom F.toCRing).toFun c), ?_⟩
  rw [ev00Hom_eq]
  rfl

private theorem ker_shearOrbitP0_eq_ev00 (F : FieldData) :
    kerIdeal (shearOrbitP0 F) = kerIdeal (ev00Hom F) := by
  apply ideal_ext
  intro f
  have hsh0 : (shearOrbitP0 F).toFun f = (polyCHom F.toCRing).toFun ((ev00Hom F).toFun f) := by
    induction f using Quot.ind with | _ l =>
    cases l with
    | nil =>
      show (Poly F.toCRing).zero = (polyCHom F.toCRing).toFun ((ev00Hom F).toFun (Poly (Poly F.toCRing)).zero)
      rw [hom_map_zero (ev00Hom F), hom_map_zero (polyCHom F.toCRing)]
    | cons a l =>
      have hev := ev00Hom_eq F (Quot.mk (polyRel (Poly F.toCRing)) (a :: l))
      rw [hev]
      show (Poly F.toCRing).add
             ((polyCHom F.toCRing).toFun ((polyEvalHom F.toCRing F.zero).toFun a))
             ((Poly F.toCRing).mul (Poly F.toCRing).zero _) =
           (polyCHom F.toCRing).toFun (polyCoeff F.toCRing a 0)
      rw [zero_mul, add_zero]
      congr 1
      induction a using Quot.ind with | _ la =>
      cases la with
      | nil => rfl
      | cons c _ =>
        show F.add c (F.mul F.zero _) = c
        rw [zero_mul, add_zero]
  show (shearOrbitP0 F).toFun f = (Poly F.toCRing).zero ↔ (ev00Hom F).toFun f = F.zero
  rw [hsh0]
  constructor
  · intro h
    exact congrArg (fun p => polyCoeff F.toCRing p 0) h
  · intro h
    rw [h]
    exact hom_map_zero (polyCHom F.toCRing)

private theorem ker_evalZero_eq_principalX (F : FieldData) :
    kerIdeal (polyEvalHom F.toCRing F.zero) = principalIdeal (Poly F.toCRing) (polyX F.toCRing) := by
  apply ideal_ext
  intro p
  constructor
  · intro hp
    induction p using Quot.ind with | _ l =>
    cases l with
    | nil => exact ⟨(Poly F.toCRing).zero, (zero_mul (Poly F.toCRing) _).symm⟩
    | cons a l =>
      have ha : a = F.zero := by
        have h0 : F.add a (F.mul F.zero (listEval2 (idHom F.toCRing) F.zero l)) = F.zero := hp
        rw [zero_mul, add_zero] at h0
        exact h0
      refine ⟨Quot.mk (polyRel F.toCRing) l, ?_⟩
      rw [poly_cons_eq F.toCRing a l, ha, hom_map_zero (polyCHom F.toCRing),
          (Poly F.toCRing).zero_add]
      exact (Poly F.toCRing).mul_comm (polyX F.toCRing) (Quot.mk (polyRel F.toCRing) l)
  · rintro ⟨r, rfl⟩
    show (polyEvalHom F.toCRing F.zero).toFun ((Poly F.toCRing).mul r (polyX F.toCRing)) = F.zero
    rw [(polyEvalHom F.toCRing F.zero).map_mul]
    have hx0 : (polyEvalHom F.toCRing F.zero).toFun (polyX F.toCRing) = F.zero := by
      show F.add F.zero (F.mul F.zero (F.add F.one (F.mul F.zero F.zero))) = F.zero
      rw [zero_mul, F.zero_add]
    rw [hx0, mul_zero]

private theorem pillar3_proof : Pillar3DimensionFormulaAndJump := by
  intro F
  have hdimF := field_krullDim_zero F
  have hdimPoly := poly_krullDim_one F
  have hP1 := pillar1_proof.2
  refine ⟨hdimPoly, ?_, ?_, ?_, ?_, ?_⟩
  · -- `dim(O_{p1}) = 1`
    exact (krullDimEq_of_surj (shearOrbitP1 F) (shearOrbitP1_surj F) 1).mpr hdimPoly
  · -- `dim(Stab(p1)) = 0`
    show hasKrullDimEq (QuotRing (Poly F.toCRing) (principalIdeal (Poly F.toCRing) (polyX F.toCRing))) 0
    rw [← ker_evalZero_eq_principalX F]
    have hsurj : ∀ c : F.carrier, ∃ p, (polyEvalHom F.toCRing F.zero).toFun p = c := fun c =>
      ⟨(polyCHom F.toCRing).toFun c, by
        show F.add c (F.mul F.zero F.zero) = c
        rw [zero_mul, add_zero]⟩
    exact (krullDimEq_of_surj (polyEvalHom F.toCRing F.zero) hsurj 0).mpr hdimF
  · -- `dim(O_{p0}) = 0`
    rw [ker_shearOrbitP0_eq_ev00 F]
    exact (krullDimEq_of_surj (ev00Hom F) (ev00Hom_surj F) 0).mpr hdimF
  · -- `dim(Stab(p0)) = 1`
    have hNil0 : IsNilIdeal (Poly F.toCRing) (principalIdeal (Poly F.toCRing) (Poly F.toCRing).zero) := by
      rintro a ⟨r, rfl⟩
      exact ⟨1, by show (Poly F.toCRing).mul (Poly F.toCRing).one ((Poly F.toCRing).mul r (Poly F.toCRing).zero) = _; rw [mul_zero, mul_zero]⟩
    exact ((hP1 (Poly F.toCRing) _ hNil0).2.2.2 1).mpr hdimPoly
  · -- `dim(O_s) ≥ 2` via `(0) ⊊ (x) ⊊ (x, y)` in `F[x, y]`
    have hNilS : IsNilIdeal (Poly (Poly F.toCRing)) (kerIdeal (shearOrbitMap F)) := fun f hf =>
      ⟨1, by
        have hf0 := shearOrbitMap_inj F f hf
        show (Poly (Poly F.toCRing)).mul (Poly (Poly F.toCRing)).one f = _
        rw [hf0, mul_zero]⟩
    have hge2 : hasKrullDimAtLeast (Poly (Poly F.toCRing)) 2 := by
      let A := Poly (Poly F.toCRing)
      have hDomA : IsIntegralDomain A := poly_isIntegralDomain (poly_isIntegralDomain (field_isIntegralDomain F))
      let p0 : PrimeIdeal A := zeroPrime hDomA
      let p1 : PrimeIdeal A := primeX F
      let p2 : PrimeIdeal A := primeXY F
      have h01 : primeStrictSub p0 p1 := by
        refine ⟨fun a ha => by rw [ha]; exact p1.toIdeal.zero_mem,
                ⟨(polyCHom (Poly F.toCRing)).toFun (polyX F.toCRing), ?_, ?_⟩⟩
        · show (evX0Hom F).toFun ((polyCHom (Poly F.toCRing)).toFun (polyX F.toCRing)) = (Poly F.toCRing).zero
          apply poly_ext
          intro j
          rw [evX0Hom_coeff F _ j, polyCoeff_C]
          cases j <;> rfl
        · intro hx
          have h0 := congrArg (fun f => polyCoeff F.toCRing (polyCoeff (Poly F.toCRing) f 0) 1) hx
          exact F.one_ne_zero h0
      have h12 : primeStrictSub p1 p2 := by
        refine ⟨fun a ha => ?_, ⟨polyX (Poly F.toCRing), ?_, ?_⟩⟩
        · show (ev00Hom F).toFun a = F.zero
          rw [ev00Hom_eq, ← evX0Hom_coeff F a 0]
          have ha0 : (evX0Hom F).toFun a = (Poly F.toCRing).zero := ha
          rw [ha0]; rfl
        · show (ev00Hom F).toFun (polyX (Poly F.toCRing)) = F.zero
          rw [ev00Hom_eq]; rfl
        · intro hy
          have h1 := congrArg (fun p => polyCoeff F.toCRing p 1) hy
          rw [evX0Hom_coeff F (polyX (Poly F.toCRing)) 1] at h1
          exact F.one_ne_zero h1
      have h02 : primeStrictSub p0 p2 :=
        ⟨fun a ha => h12.1 a (h01.1 a ha),
         let ⟨a, ha1, ha0⟩ := h01.2; ⟨a, h12.1 a ha1, ha0⟩⟩
      refine ⟨fun i => if i.val = 0 then p0 else if i.val = 1 then p1 else p2, fun i j hij => ?_⟩
      match i, j with
      | ⟨0, _⟩, ⟨1, _⟩ => exact h01
      | ⟨0, _⟩, ⟨2, _⟩ => exact h02
      | ⟨1, _⟩, ⟨2, _⟩ => exact h12
      | ⟨0, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
      | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
      | ⟨1, _⟩, ⟨1, _⟩ => dsimp only at hij; omega
      | ⟨2, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
      | ⟨2, _⟩, ⟨1, _⟩ => dsimp only at hij; omega
      | ⟨2, _⟩, ⟨2, _⟩ => dsimp only at hij; omega
    have hbij := (krullDim_of_spec_bij
      (specMap (quotMkHom (Poly (Poly F.toCRing)) (kerIdeal (shearOrbitMap F))))
      (fun p => descendPrime (kerIdeal (shearOrbitMap F)) p (nil_ideal_sub_prime hNilS p))
      (fun q1 q2 ⟨hsub, ⟨x, hx2, hx1⟩⟩ =>
        ⟨fun a ha => hsub (Quot.mk _ a) ha, by
          induction x using Quot.ind with | _ a => exact ⟨a, hx2, hx1⟩⟩)
      (fun p1 p2 ⟨hsub, ⟨a, ha2, ha1⟩⟩ =>
        ⟨fun x hx => by induction x using Quot.ind with | _ b => exact hsub b hx,
         ⟨Quot.mk _ a, ha2, ha1⟩⟩)
      2)
    exact hbij.mpr hge2

/-! ### Section 5: Binomial Theorem in Characteristic `p` & Pillar 4 (`alpha_p`) -/

private def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

private def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

private theorem natChoose_zero : ∀ n : Nat, natChoose n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

private theorem natChoose_eq_zero {n k : Nat} (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      show natChoose n k + natChoose n (k + 1) = 0
      rw [ih (by omega), ih (by omega)]

private theorem natChoose_self (n : Nat) : natChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show natChoose n n + natChoose n (n + 1) = 1
    rw [ih, natChoose_eq_zero (Nat.lt_succ_self n)]

private theorem natChoose_fact_mul (n : Nat) :
    ∀ k : Nat, k ≤ n → natChoose n k * natFact k * natFact (n - k) = natFact n := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      show 1 * 1 * natFact (n + 1) = natFact (n + 1)
      omega
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        rw [natChoose_self (k + 1)]
        have hsub : k + 1 - (k + 1) = 0 := by omega
        rw [hsub]
        show 1 * natFact (k + 1) * 1 = natFact (k + 1)
        omega
      · have h1 := ih k (by omega)
        have h2 := ih (k + 1) (by omega)
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub1]
        show (natChoose n k + natChoose n (k + 1)) * ((k + 1) * natFact k) * natFact (n - k) =
             (n + 1) * natFact n
        have hL1 : natChoose n k * ((k + 1) * natFact k) * natFact (n - k) = (k + 1) * natFact n := by
          have : natChoose n k * ((k + 1) * natFact k) * natFact (n - k) =
                 (k + 1) * (natChoose n k * natFact k * natFact (n - k)) := by
            rw [Nat.mul_comm (natChoose n k) ((k + 1) * natFact k),
                Nat.mul_assoc (k + 1) (natFact k) (natChoose n k),
                Nat.mul_comm (natFact k) (natChoose n k),
                Nat.mul_assoc (k + 1)]
          rw [this, h1]
        have hL2 : natChoose n (k + 1) * ((k + 1) * natFact k) * natFact (n - k) = (n - k) * natFact n := by
          have hf : natFact (n - k) = (n - k) * natFact (n - (k + 1)) := by
            conv => lhs; rw [hsub2]
            show (n - (k + 1) + 1) * natFact (n - (k + 1)) = (n - k) * natFact (n - (k + 1))
            rw [← hsub2]
          have : natChoose n (k + 1) * ((k + 1) * natFact k) * natFact (n - k) =
                 (n - k) * (natChoose n (k + 1) * natFact (k + 1) * natFact (n - (k + 1))) := by
            rw [hf]
            show natChoose n (k + 1) * natFact (k + 1) * ((n - k) * natFact (n - (k + 1))) = _
            rw [Nat.mul_comm (n - k) (natFact (n - (k + 1))), ← Nat.mul_assoc,
                Nat.mul_comm _ (n - k), Nat.mul_assoc]
          rw [this, h2]
        rw [Nat.add_mul, Nat.add_mul, hL1, hL2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum]

private theorem prime_dvd_mul {p a b : Nat} (hp : IsNatPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hgcd := Nat.gcd_dvd_left p a
  cases hp.2 (Nat.gcd p a) hgcd with
  | inr hgp =>
    left
    rw [← hgp]
    exact Nat.gcd_dvd_right p a
  | inl hg1 =>
    right
    have hcop : Nat.Coprime p a := hg1
    exact hcop.dvd_of_dvd_mul_left h

private theorem prime_not_dvd_fact {p : Nat} (hp : IsNatPrime p) :
    ∀ k : Nat, k < p → ¬ (p ∣ natFact k)
  | 0, _, h => by
    rcases h with ⟨m, hm⟩
    have : 2 ≤ p := hp.1
    change 1 = p * m at hm
    cases m with
    | zero => simp at hm
    | succ m' =>
      have : p ≤ p * (m' + 1) := Nat.le_mul_of_pos_right p (Nat.zero_lt_succ m')
      omega
  | k + 1, hk, h => by
    cases prime_dvd_mul hp h with
    | inl h1 =>
      rcases h1 with ⟨m, hm⟩
      have : 2 ≤ p := hp.1
      cases m with
      | zero => simp at hm
      | succ m' =>
        have : p ≤ p * (m' + 1) := Nat.le_mul_of_pos_right p (Nat.zero_lt_succ m')
        omega
    | inr h2 => exact prime_not_dvd_fact hp k (by omega) h2

private theorem prime_dvd_choose {p k : Nat} (hp : IsNatPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ natChoose p k := by
  have heq := natChoose_fact_mul p k (by omega)
  have hpdvd : p ∣ natChoose p k * natFact k * natFact (p - k) := by
    rw [heq]
    have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
    conv => rhs; rw [hp1]
    exact ⟨natFact (p - 1), by show (p - 1 + 1) * natFact (p - 1) = p * natFact (p - 1); rw [← hp1]⟩
  cases prime_dvd_mul hp hpdvd with
  | inr h => exact False.elim (prime_not_dvd_fact hp (p - k) (by omega) h)
  | inl h1 =>
    cases prime_dvd_mul hp h1 with
    | inl h => exact h
    | inr h => exact False.elim (prime_not_dvd_fact hp k hkp h)

private def ringSumFin (A : CRing) : (n : Nat) → (Fin n → A.carrier) → A.carrier
  | 0, _ => A.zero
  | n + 1, f => A.add (ringSumFin A n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

private theorem ringSumFin_add (A : CRing) : ∀ (n : Nat) (f g : Fin n → A.carrier),
    ringSumFin A n (fun i => A.add (f i) (g i)) = A.add (ringSumFin A n f) (ringSumFin A n g)
  | 0, _, _ => (A.zero_add A.zero).symm
  | n + 1, f, g => by
    show A.add (ringSumFin A n (fun i => A.add (f ⟨i.val, _⟩) (g ⟨i.val, _⟩)))
               (A.add (f ⟨n, _⟩) (g ⟨n, _⟩)) =
         A.add (A.add (ringSumFin A n _) (f ⟨n, _⟩)) (A.add (ringSumFin A n _) (g ⟨n, _⟩))
    rw [ringSumFin_add A n]
    rw [A.add_assoc, ← A.add_assoc (ringSumFin A n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        A.add_comm (ringSumFin A n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩),
        A.add_assoc (f ⟨n, Nat.lt_succ_self n⟩), ← A.add_assoc]

private theorem ringSumFin_mul_right (A : CRing) (c : A.carrier) :
    ∀ (n : Nat) (f : Fin n → A.carrier),
      A.mul (ringSumFin A n f) c = ringSumFin A n (fun i => A.mul (f i) c)
  | 0, _ => zero_mul A c
  | n + 1, f => by
    show A.mul (A.add (ringSumFin A n _) (f ⟨n, _⟩)) c =
         A.add (ringSumFin A n (fun i => A.mul (f ⟨i.val, _⟩) c)) (A.mul (f ⟨n, _⟩) c)
    rw [right_distrib, ringSumFin_mul_right A c n]

private theorem ringSumFin_zero (A : CRing) : ∀ (n : Nat) (f : Fin n → A.carrier),
    (∀ i, f i = A.zero) → ringSumFin A n f = A.zero
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    show A.add (ringSumFin A n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
               (f ⟨n, Nat.lt_succ_self n⟩) = A.zero
    rw [ringSumFin_zero A n _ (fun i => hf _), hf _, A.zero_add]

private theorem ringSumFin_split_first (A : CRing) : ∀ (n : Nat) (f : Fin (n + 1) → A.carrier),
    ringSumFin A (n + 1) f =
      A.add (f ⟨0, Nat.zero_lt_succ n⟩)
            (ringSumFin A n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
  | 0, f => by
    show A.add A.zero (f ⟨0, _⟩) = A.add (f ⟨0, _⟩) A.zero
    rw [A.zero_add, add_zero]
  | n + 1, f => by
    show A.add (ringSumFin A (n + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
               (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
         A.add (f ⟨0, Nat.zero_lt_succ (n + 1)⟩)
               (A.add (ringSumFin A n (fun i => f ⟨i.val + 1, _⟩)) (f ⟨n + 1, _⟩))
    rw [ringSumFin_split_first A n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), A.add_assoc]

private theorem ringPow_add_binomial (A : CRing) (a b : A.carrier) :
    ∀ n : Nat,
      ringPow A (A.add a b) n =
        ringSumFin A (n + 1) (fun k =>
          A.mul (ringNatCast A (natChoose n k.val))
                (A.mul (ringPow A a k.val) (ringPow A b (n - k.val))))
  | 0 => by
    show A.one = A.add A.zero (A.mul (A.add A.zero A.one) (A.mul A.one A.one))
    rw [A.zero_add, A.zero_add, A.one_mul, A.one_mul]
  | n + 1 => by
    show A.mul (ringPow A (A.add a b) n) (A.add a b) = _
    rw [ringPow_add_binomial A a b n, A.left_distrib,
        ringSumFin_mul_right A a (n + 1), ringSumFin_mul_right A b (n + 1)]
    let f : Nat → A.carrier := fun k =>
      A.mul (ringNatCast A (natChoose (n + 1) k))
            (A.mul (ringPow A a k) (ringPow A b (n + 1 - k)))
    have hRHS : ringSumFin A (n + 2) (fun k => f k.val) =
        A.add (A.add (f 0) (ringSumFin A n (fun i => f (i.val + 1)))) (f (n + 1)) := by
      show A.add (ringSumFin A (n + 1) (fun k => f k.val)) (f (n + 1)) = _
      rw [ringSumFin_split_first A n (fun k => f k.val)]
    rw [hRHS]
    -- Split the `a`-sum at the top (`k = n`) and the `b`-sum at the bottom (`k = 0`).
    have hA : ringSumFin A (n + 1) (fun k =>
        A.mul (A.mul (ringNatCast A (natChoose n k.val))
                     (A.mul (ringPow A a k.val) (ringPow A b (n - k.val)))) a) =
        A.add (ringSumFin A n (fun i =>
          A.mul (ringNatCast A (natChoose n i.val))
                (A.mul (ringPow A a (i.val + 1)) (ringPow A b (n - i.val)))))
              (f (n + 1)) := by
      show A.add _ _ = _
      congr 1
      · congr 1; funext i
        dsimp only
        rw [A.mul_assoc, A.mul_assoc (ringPow A a i.val), A.mul_comm (ringPow A b (n - i.val)) a,
            ← A.mul_assoc (ringPow A a i.val) a]
        rfl
      · show A.mul (A.mul (ringNatCast A (natChoose n n)) (A.mul (ringPow A a n) (ringPow A b (n - n)))) a =
             A.mul (ringNatCast A (natChoose (n + 1) (n + 1))) (A.mul (ringPow A a (n + 1)) (ringPow A b (n + 1 - (n + 1))))
        rw [natChoose_self n, natChoose_self (n + 1)]
        have h1 : n - n = 0 := by omega
        have h2 : n + 1 - (n + 1) = 0 := by omega
        rw [h1, h2]
        show A.mul (A.mul (ringNatCast A 1) (A.mul (ringPow A a n) A.one)) a =
             A.mul (ringNatCast A 1) (A.mul (A.mul (ringPow A a n) a) A.one)
        rw [mul_one, mul_one, A.mul_assoc]
    have hB : ringSumFin A (n + 1) (fun k =>
        A.mul (A.mul (ringNatCast A (natChoose n k.val))
                     (A.mul (ringPow A a k.val) (ringPow A b (n - k.val)))) b) =
        A.add (f 0)
              (ringSumFin A n (fun i =>
                A.mul (ringNatCast A (natChoose n (i.val + 1)))
                      (A.mul (ringPow A a (i.val + 1)) (ringPow A b (n - i.val))))) := by
      rw [ringSumFin_split_first A n]
      congr 1
      · dsimp only [f]
        rw [natChoose_zero n, natChoose_zero (n + 1)]
        show A.mul (A.mul (ringNatCast A 1) (A.mul A.one (ringPow A b (n - 0)))) b =
             A.mul (ringNatCast A 1) (A.mul A.one (ringPow A b (n + 1 - 0)))
        have h1 : n - 0 = n := by omega
        have h2 : n + 1 - 0 = n + 1 := by omega
        rw [h1, h2, A.one_mul, A.one_mul, A.mul_assoc]
        rfl
      · congr 1; funext i
        have hsub : n - (i.val + 1) + 1 = n - i.val := by omega
        rw [A.mul_assoc, A.mul_assoc (ringPow A a (i.val + 1))]
        show A.mul (ringNatCast A (natChoose n (i.val + 1)))
               (A.mul (ringPow A a (i.val + 1)) (ringPow A b (n - (i.val + 1) + 1))) = _
        rw [hsub]
    rw [hA, hB]
    have hmid : A.add
        (ringSumFin A n (fun i =>
          A.mul (ringNatCast A (natChoose n i.val))
                (A.mul (ringPow A a (i.val + 1)) (ringPow A b (n - i.val)))))
        (ringSumFin A n (fun i =>
          A.mul (ringNatCast A (natChoose n (i.val + 1)))
                (A.mul (ringPow A a (i.val + 1)) (ringPow A b (n - i.val))))) =
        ringSumFin A n (fun i => f (i.val + 1)) := by
      rw [← ringSumFin_add A n]
      congr 1; funext i
      show A.add _ _ = A.mul (ringNatCast A (natChoose n i.val + natChoose n (i.val + 1)))
                             (A.mul (ringPow A a (i.val + 1)) (ringPow A b (n + 1 - (i.val + 1))))
      have hsub : n + 1 - (i.val + 1) = n - i.val := by omega
      rw [hsub, ringNatCast_add, right_distrib]
    rw [A.add_comm (f 0), ← A.add_assoc, A.add_assoc (ringSumFin A n _),
        A.add_comm (f (n + 1)) (ringSumFin A n _), ← A.add_assoc, hmid,
        A.add_assoc, A.add_comm (f (n + 1)) (f 0), ← A.add_assoc,
        A.add_comm (ringSumFin A n _) (f 0)]

private theorem freshman_dream (A : CRing) (p : Nat) (hp : IsNatPrime p)
    (hchar : ringNatCast A p = A.zero) (a b : A.carrier) :
    ringPow A (A.add a b) p = A.add (ringPow A a p) (ringPow A b p) := by
  have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
  rw [ringPow_add_binomial A a b p]
  have hsplit : ringSumFin A (p + 1) (fun k =>
      A.mul (ringNatCast A (natChoose p k.val))
            (A.mul (ringPow A a k.val) (ringPow A b (p - k.val)))) =
      A.add (A.add (ringPow A b p)
                   (ringSumFin A (p - 1) (fun i =>
                     A.mul (ringNatCast A (natChoose p (i.val + 1)))
                           (A.mul (ringPow A a (i.val + 1)) (ringPow A b (p - (i.val + 1)))))))
            (ringPow A a p) := by
    have hlast : ringSumFin A (p + 1) (fun k =>
        A.mul (ringNatCast A (natChoose p k.val))
              (A.mul (ringPow A a k.val) (ringPow A b (p - k.val)))) =
      A.add (ringSumFin A p (fun k =>
        A.mul (ringNatCast A (natChoose p k.val))
              (A.mul (ringPow A a k.val) (ringPow A b (p - k.val)))))
            (ringPow A a p) := by
      show A.add _ _ = _
      congr 1
      dsimp only
      rw [natChoose_self p]
      have h0 : p - p = 0 := by omega
      rw [h0]
      show A.mul (A.add A.zero A.one) (A.mul (ringPow A a p) A.one) = ringPow A a p
      rw [A.zero_add, A.one_mul, mul_one]
    rw [hlast]
    congr 1
    have hpf : ∀ (m : Nat) (hm : p = m + 1),
        ringSumFin A p (fun k =>
          A.mul (ringNatCast A (natChoose p k.val))
                (A.mul (ringPow A a k.val) (ringPow A b (p - k.val)))) =
        A.add (ringPow A b p)
              (ringSumFin A m (fun i =>
                A.mul (ringNatCast A (natChoose p (i.val + 1)))
                      (A.mul (ringPow A a (i.val + 1)) (ringPow A b (p - (i.val + 1)))))) := by
      intro m hm
      subst hm
      rw [ringSumFin_split_first A m]
      congr 1
      have h0 : m + 1 - 0 = m + 1 := by omega
      rw [h0]
      show A.mul (A.add A.zero A.one) (A.mul A.one (ringPow A b (m + 1))) = ringPow A b (m + 1)
      rw [A.zero_add, A.one_mul, A.one_mul]
    exact hpf (p - 1) hp1
  rw [hsplit]
  have hmid0 : ringSumFin A (p - 1) (fun i =>
      A.mul (ringNatCast A (natChoose p (i.val + 1)))
            (A.mul (ringPow A a (i.val + 1)) (ringPow A b (p - (i.val + 1))))) = A.zero := by
    apply ringSumFin_zero
    intro i
    rcases prime_dvd_choose hp (Nat.zero_lt_succ i.val) (by omega) with ⟨q, hq⟩
    rw [hq, ringNatCast_mul, hchar, zero_mul, zero_mul]
  rw [hmid0, add_zero, A.add_comm]

private theorem alphaPRing_not_reduced (F : FieldData) (p : Nat) (hp : 2 ≤ p) :
    ¬ IsReduced (alphaPRing F p) := by
  intro hRed
  let I := principalIdeal (Poly F.toCRing) (ringPow (Poly F.toCRing) (polyX F.toCRing) p)
  let tBar : (alphaPRing F p).carrier := Quot.mk (idealRel (Poly F.toCRing) I) (polyX F.toCRing)
  have htPow : ringPow (alphaPRing F p) tBar p = (alphaPRing F p).zero := by
    change ringPow (QuotRing (Poly F.toCRing) I) ((quotMkHom (Poly F.toCRing) I).toFun (polyX F.toCRing)) p = _
    rw [← hom_map_pow (quotMkHom (Poly F.toCRing) I) (polyX F.toCRing) p]
    exact (quot_eq_zero_iff (Poly F.toCRing) I _).mpr ⟨(Poly F.toCRing).one, ((Poly F.toCRing).one_mul _).symm⟩
  have ht0 : tBar = (alphaPRing F p).zero := hRed tBar p htPow
  have hXmem : I.mem (polyX F.toCRing) := (quot_eq_zero_iff (Poly F.toCRing) I _).mp ht0
  rcases hXmem with ⟨r, hr⟩
  have h1 := congrArg (fun f => polyCoeff F.toCRing f 1) hr
  rw [(Poly F.toCRing).mul_comm, polyCoeff_X_pow_mul F.toCRing r p 1] at h1
  have hnotle : ¬ (p ≤ 1) := by omega
  simp only [hnotle, ↓reduceIte] at h1
  exact F.one_ne_zero h1

private theorem alphaPRing_krullDim_zero (F : FieldData) (p : Nat) (hp : 2 ≤ p) :
    hasKrullDimEq (alphaPRing F p) 0 := by
  let I := principalIdeal (Poly F.toCRing) (ringPow (Poly F.toCRing) (polyX F.toCRing) p)
  let tBar : (alphaPRing F p).carrier := Quot.mk (idealRel (Poly F.toCRing) I) (polyX F.toCRing)
  let J := principalIdeal (alphaPRing F p) tBar
  have htPow : ringPow (alphaPRing F p) tBar p = (alphaPRing F p).zero := by
    change ringPow (QuotRing (Poly F.toCRing) I) ((quotMkHom (Poly F.toCRing) I).toFun (polyX F.toCRing)) p = _
    rw [← hom_map_pow (quotMkHom (Poly F.toCRing) I) (polyX F.toCRing) p]
    exact (quot_eq_zero_iff (Poly F.toCRing) I _).mpr ⟨(Poly F.toCRing).one, ((Poly F.toCRing).one_mul _).symm⟩
  have hNilJ : IsNilIdeal (alphaPRing F p) J := by
    rintro x ⟨r, rfl⟩
    exact ⟨p, by rw [ringPow_mul, htPow, mul_zero]⟩
  -- Define `ev0 : alphaPRing F p → F` (surjective with kernel `J`).
  have hev_xp : (polyEvalHom F.toCRing F.zero).toFun (ringPow (Poly F.toCRing) (polyX F.toCRing) p) = F.zero := by
    rw [hom_map_pow]
    have hx0 : (polyEvalHom F.toCRing F.zero).toFun (polyX F.toCRing) = F.zero := by
      show F.add F.zero (F.mul F.zero (F.add F.one (F.mul F.zero F.zero))) = F.zero
      rw [zero_mul, F.zero_add]
    rw [hx0]
    have hp1 : p = (p - 1) + 1 := by omega
    rw [hp1]
    exact mul_zero F.toCRing _
  let ev0 : CRingHom (alphaPRing F p) F.toCRing := {
    toFun := Quot.lift (polyEvalHom F.toCRing F.zero).toFun (fun a b ⟨r, hr⟩ => by
      have h0 : (polyEvalHom F.toCRing F.zero).toFun ((Poly F.toCRing).add a ((Poly F.toCRing).neg b)) = F.zero := by
        rw [hr, (polyEvalHom F.toCRing F.zero).map_mul, hev_xp, mul_zero]
      rw [(polyEvalHom F.toCRing F.zero).map_add, hom_map_neg] at h0
      exact (sub_eq_zero_iff F.toCRing _ _).mp h0)
    map_one := (polyEvalHom F.toCRing F.zero).map_one
    map_add := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact (polyEvalHom F.toCRing F.zero).map_add a b
    map_mul := fun x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact (polyEvalHom F.toCRing F.zero).map_mul a b
  }
  have hker : kerIdeal ev0 = J := by
    apply ideal_ext
    intro x
    induction x using Quot.ind with | _ a =>
    constructor
    · intro ha
      have hX : (principalIdeal (Poly F.toCRing) (polyX F.toCRing)).mem a := by
        rw [← ker_evalZero_eq_principalX F]
        exact ha
      rcases hX with ⟨r, rfl⟩
      exact ⟨Quot.mk _ r, rfl⟩
    · rintro ⟨r, hr⟩
      induction r using Quot.ind with | _ q =>
      rw [hr]
      show (polyEvalHom F.toCRing F.zero).toFun ((Poly F.toCRing).mul q (polyX F.toCRing)) = F.zero
      rw [(polyEvalHom F.toCRing F.zero).map_mul]
      have hx0 : (polyEvalHom F.toCRing F.zero).toFun (polyX F.toCRing) = F.zero := by
        show F.add F.zero (F.mul F.zero (F.add F.one (F.mul F.zero F.zero))) = F.zero
        rw [zero_mul, F.zero_add]
      rw [hx0, mul_zero]
  have hsurj : ∀ c : F.carrier, ∃ x, ev0.toFun x = c := fun c =>
    ⟨Quot.mk _ ((polyCHom F.toCRing).toFun c), by
      show F.add c (F.mul F.zero F.zero) = c
      rw [zero_mul, add_zero]⟩
  have hQ0 : hasKrullDimEq (QuotRing (alphaPRing F p) J) 0 := by
    rw [← hker]
    exact (krullDimEq_of_surj ev0 hsurj 0).mpr (field_krullDim_zero F)
  exact ((pillar1_proof.2 (alphaPRing F p) J hNilJ).2.2.2 0).mp hQ0

private theorem ker_alphaPOrbitZero_eq (F : FieldData) (p : Nat) :
    kerIdeal (alphaPOrbitZero F p) =
      principalIdeal (Poly F.toCRing) (ringPow (Poly F.toCRing) (polyX F.toCRing) p) := by
  apply ideal_ext
  intro a
  exact quot_eq_zero_iff (Poly F.toCRing) _ a

private theorem pillar4_proof : Pillar4NonSmoothAlphaP := by
  intro p F hp hchar
  have hNotRed := alphaPRing_not_reduced F p hp.1
  have hDim0 := alphaPRing_krullDim_zero F p hp.1
  have hKerEq := ker_alphaPOrbitZero_eq F p
  refine ⟨hNotRed, ?_, ?_, hDim0, ?_⟩
  · -- `(t̄ ⊗ 1 + 1 ⊗ s̄)^p = 0` in `alphaPProdRing F p`
    let R := alphaPRing F p
    let P := Poly R
    let IP := principalIdeal P (ringPow P (polyX R) p)
    let Q := alphaPProdRing F p
    have hcharR : ringNatCast R p = R.zero := by
      let f : CRingHom F.toCRing R := compHom (quotMkHom (Poly F.toCRing) _) (polyCHom F.toCRing)
      rw [← hom_map_natCast f p, hchar, hom_map_zero f]
    have hcharQ : ringNatCast Q p = Q.zero := by
      let g : CRingHom R Q := compHom (quotMkHom P IP) (polyCHom R)
      rw [← hom_map_natCast g p, hcharR, hom_map_zero g]
    let qR : CRingHom (Poly F.toCRing) R :=
      quotMkHom (Poly F.toCRing) (principalIdeal (Poly F.toCRing) (ringPow (Poly F.toCRing) (polyX F.toCRing) p))
    let g : CRingHom R Q := compHom (quotMkHom P IP) (polyCHom R)
    let a : Q.carrier := g.toFun (qR.toFun (polyX F.toCRing))
    let b : Q.carrier := (quotMkHom P IP).toFun (polyX R)
    have haPow : ringPow Q a p = Q.zero := by
      change ringPow Q (g.toFun (qR.toFun (polyX F.toCRing))) p = Q.zero
      rw [← hom_map_pow g (qR.toFun (polyX F.toCRing)) p, ← hom_map_pow qR (polyX F.toCRing) p]
      have h0 : qR.toFun (ringPow (Poly F.toCRing) (polyX F.toCRing) p) = R.zero :=
        (quot_eq_zero_iff (Poly F.toCRing) _ _).mpr ⟨(Poly F.toCRing).one, ((Poly F.toCRing).one_mul _).symm⟩
      rw [h0, hom_map_zero g]
    have hbPow : ringPow Q b p = Q.zero := by
      change ringPow (QuotRing P IP) ((quotMkHom P IP).toFun (polyX R)) p = _
      rw [← hom_map_pow (quotMkHom P IP) (polyX R) p]
      exact (quot_eq_zero_iff P IP _).mpr ⟨P.one, (P.one_mul _).symm⟩
    show ringPow Q (Q.add a b) p = Q.zero
    rw [freshman_dream Q p hp hcharQ a b, haPow, hbPow, Q.zero_add]
  · -- `¬ IsReduced (QuotRing (Poly F) (kerIdeal (alphaPOrbitZero F p)))`
    rw [hKerEq]
    exact hNotRed
  · -- `hasKrullDimEq (QuotRing (Poly F) (kerIdeal (alphaPOrbitZero F p))) 0`
    rw [hKerEq]
    exact hDim0

/-! ### Main Theorem Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_503616.main := by
  exact ⟨pillar1_proof, pillar2_proof, pillar3_proof, pillar4_proof⟩
