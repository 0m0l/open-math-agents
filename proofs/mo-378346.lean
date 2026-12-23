import OMAStatements.S_mo_378346

open OMA.S_mo_378346

/-!
# Proof of MathOverflow 378346: Sheaf cohomology on the formal completion of $\mathbb{P}^1_k$ at its north pole

All helper declarations are `private`. The proof is organized into seven sections:
1. Elementary commutative ring, module, and tensor product infrastructure (including right-exactness).
2. Part 1(a): Ring-level Beauville-Laszlo / Milnor excision sequence
   $0 \to k[t] \to k[[t]] \oplus k[t, t^{-1}] \to k((t)) \to 0$.
3. Part 3 (EDIT Part A): Bijectivity of $k[[t]] \otimes_{k[t]} k[t, t^{-1}] \to k((t))$.
4. Part 1(b): Polynomial Euclidean division, freeness of finitely generated submodules of
   torsion-free $k[t]$-modules, and flatness of $k[[t]]$ and $k((t))$ over $k[t]$.
5. Part 1(c): Base-changed excision sequence for every $k[t]$-module $M$ via free presentation
   and the Snake Lemma.
6. Part 2: Quasi-isomorphism $C(\mathcal{F}) \to C_{\mathrm{for}}(\mathcal{F})$ on $H^0$ and $H^1$.
7. Part 4 (EDIT Part B): Non-rationality of the lacunary series $\sum_{n \ge 0} t^{n^2}$ and
   non-injectivity of $k[[t]] \otimes_{k[t]} k[[t]] \to k[[t]]$.
-/

section Helpers

/-! ## Section 1: Elementary ring, module, and tensor product helpers -/

private lemma cring_add_zero (R : CRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma cring_add_right_neg (R : CRing) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private lemma cring_add_left_cancel (R : CRing) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private lemma cring_neg_zero (R : CRing) : R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rw [cring_add_zero] at h
  exact h

private lemma cring_neg_neg (R : CRing) (a : R.Carrier) : R.neg (R.neg a) = a := by
  apply cring_add_left_cancel R (a := R.neg a)
  rw [cring_add_right_neg, R.add_left_neg]

private lemma cring_sub_eq_zero (R : CRing) {a b : R.Carrier}
    (h : R.add a (R.neg b) = R.zero) : a = b := by
  have h1 := congrArg (fun u => R.add u b) h
  rw [R.add_assoc, R.add_left_neg, cring_add_zero, R.zero_add] at h1
  exact h1

private lemma cring_mul_one (R : CRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private lemma cring_right_distrib (R : CRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma cring_mul_zero (R : CRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, cring_add_zero]
  exact cring_add_left_cancel R h1

private lemma cring_zero_mul (R : CRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, cring_mul_zero]

private lemma cring_mul_neg (R : CRing) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply cring_add_left_cancel R (a := R.mul a b)
  rw [← R.left_distrib, cring_add_right_neg, cring_mul_zero, cring_add_right_neg]

private lemma cring_neg_mul (R : CRing) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, cring_mul_neg, R.mul_comm]

private lemma rmod_add_zero {R : CRing} (M : RMod R) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private lemma rmod_add_right_neg {R : CRing} (M : RMod R) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private lemma rmod_add_left_cancel {R : CRing} (M : RMod R) {x y z : M.Carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private lemma rmod_neg_zero {R : CRing} (M : RMod R) : M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [rmod_add_zero] at h
  exact h

private lemma rmod_neg_neg {R : CRing} (M : RMod R) (x : M.Carrier) : M.neg (M.neg x) = x := by
  apply rmod_add_left_cancel M (x := M.neg x)
  rw [rmod_add_right_neg, M.add_left_neg]

private lemma rmod_neg_add {R : CRing} (M : RMod R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply rmod_add_left_cancel M (x := M.add x y)
  rw [rmod_add_right_neg]
  calc M.zero = M.add M.zero M.zero := (M.zero_add M.zero).symm
    _ = M.add (M.add x (M.neg x)) (M.add y (M.neg y)) := by
        rw [rmod_add_right_neg, rmod_add_right_neg]
    _ = M.add (M.add x y) (M.add (M.neg x) (M.neg y)) := by
        rw [M.add_assoc, M.add_assoc, ← M.add_assoc (M.neg x) y,
            M.add_comm (M.neg x) y, M.add_assoc, ← M.add_assoc]

private lemma rmod_sub_eq_zero_iff {R : CRing} (M : RMod R) (x y : M.Carrier) :
    M.add x (M.neg y) = M.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun u => M.add u y) h
    rw [M.add_assoc, M.add_left_neg, rmod_add_zero, M.zero_add] at h1
    exact h1
  · intro h; subst h; exact rmod_add_right_neg M x

private lemma rmod_smul_zero {R : CRing} (M : RMod R) (r : R.Carrier) :
    M.smul r M.zero = M.zero := by
  have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
    rw [← M.smul_add, M.zero_add, rmod_add_zero]
  exact rmod_add_left_cancel M h1

private lemma rmod_zero_smul {R : CRing} (M : RMod R) (x : M.Carrier) :
    M.smul R.zero x = M.zero := by
  have h1 : M.add (M.smul R.zero x) (M.smul R.zero x) = M.add (M.smul R.zero x) M.zero := by
    rw [← M.add_smul, R.zero_add, rmod_add_zero]
  exact rmod_add_left_cancel M h1

private lemma rmod_smul_neg {R : CRing} (M : RMod R) (r : R.Carrier) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply rmod_add_left_cancel M (x := M.smul r x)
  rw [← M.smul_add, rmod_add_right_neg, rmod_smul_zero, rmod_add_right_neg]

private lemma rmod_neg_smul {R : CRing} (M : RMod R) (r : R.Carrier) (x : M.Carrier) :
    M.smul (R.neg r) x = M.neg (M.smul r x) := by
  apply rmod_add_left_cancel M (x := M.smul r x)
  rw [← M.add_smul, cring_add_right_neg, rmod_zero_smul, rmod_add_right_neg]

private lemma rmodHom_map_zero {R : CRing} {M N : RMod R} (f : RModHom M N) :
    f.toFun M.zero = N.zero := by
  have h1 : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
    rw [← f.map_add, M.zero_add, rmod_add_zero]
  exact rmod_add_left_cancel N h1

private lemma rmodHom_map_neg {R : CRing} {M N : RMod R} (f : RModHom M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply rmod_add_left_cancel N (x := f.toFun x)
  rw [← f.map_add, rmod_add_right_neg, rmodHom_map_zero, rmod_add_right_neg]

/-! ### Tensor product universal property and elementary lemmas -/

private lemma tensor_add_left {R : CRing} {M N : RMod R} (m1 m2 : M.Carrier) (n : N.Carrier) :
    tmk (R := R) (M := M) (N := N) (M.add m1 m2) n =
      (tensorMod R M N).add (tmk m1 n) (tmk m2 n) :=
  Quot.sound (TensorRel.add_left m1 m2 n)

private lemma tensor_add_right {R : CRing} {M N : RMod R} (m : M.Carrier) (n1 n2 : N.Carrier) :
    tmk (R := R) (M := M) (N := N) m (N.add n1 n2) =
      (tensorMod R M N).add (tmk m n1) (tmk m n2) :=
  Quot.sound (TensorRel.add_right m n1 n2)

private lemma tensor_smul_mid {R : CRing} {M N : RMod R} (r : R.Carrier) (m : M.Carrier) (n : N.Carrier) :
    tmk (R := R) (M := M) (N := N) (M.smul r m) n = tmk m (N.smul r n) :=
  Quot.sound (TensorRel.smul_mid r m n)

private lemma tensor_zero_left {R : CRing} {M N : RMod R} (n : N.Carrier) :
    tmk (R := R) (M := M) (N := N) M.zero n = (tensorMod R M N).zero :=
  Quot.sound (TensorRel.zero_left n)

private lemma tensor_zero_right {R : CRing} {M N : RMod R} (m : M.Carrier) :
    tmk (R := R) (M := M) (N := N) m N.zero = (tensorMod R M N).zero :=
  Quot.sound (TensorRel.zero_right m)

private lemma tensor_mk_cons {R : CRing} {M N : RMod R} (p : M.Carrier × N.Carrier)
    (l : List (M.Carrier × N.Carrier)) :
    Quot.mk (TensorRel R M N) (p :: l) =
      (tensorMod R M N).add (tmk p.1 p.2) (Quot.mk (TensorRel R M N) l) := rfl

private lemma tensor_ind {R : CRing} {M N : RMod R} {P : TensorProd R M N → Prop}
    (h0 : P (tensorMod R M N).zero)
    (hmk : ∀ m n, P (tmk m n))
    (hadd : ∀ x y, P x → P y → P ((tensorMod R M N).add x y)) :
    ∀ x, P x := by
  intro x
  induction x using Quot.ind with | _ l =>
  induction l with
  | nil => exact h0
  | cons p t ih =>
    rw [tensor_mk_cons]
    exact hadd _ _ (hmk p.1 p.2) ih

private def tensorLift {R : CRing} {M N P : RMod R}
    (b : M.Carrier → N.Carrier → P.Carrier)
    (haddL : ∀ m1 m2 n, b (M.add m1 m2) n = P.add (b m1 n) (b m2 n))
    (haddR : ∀ m n1 n2, b m (N.add n1 n2) = P.add (b m n1) (b m n2))
    (hsmulL : ∀ r m n, b (M.smul r m) n = P.smul r (b m n))
    (hsmulR : ∀ r m n, b m (N.smul r n) = P.smul r (b m n)) :
    RModHom (tensorMod R M N) P := by
  have hb0L : ∀ n, b M.zero n = P.zero := fun n => by
    have h1 : P.add (b M.zero n) (b M.zero n) = P.add (b M.zero n) P.zero := by
      rw [← haddL, M.zero_add, rmod_add_zero]
    exact rmod_add_left_cancel P h1
  have hb0R : ∀ m, b m N.zero = P.zero := fun m => by
    have h1 : P.add (b m N.zero) (b m N.zero) = P.add (b m N.zero) P.zero := by
      rw [← haddR, N.zero_add, rmod_add_zero]
    exact rmod_add_left_cancel P h1
  let step : P.Carrier → (M.Carrier × N.Carrier) → P.Carrier := fun acc p => P.add acc (b p.1 p.2)
  have hshift : ∀ (l : List (M.Carrier × N.Carrier)) (init : P.Carrier),
      l.foldl step init = P.add init (l.foldl step P.zero) := by
    intro l
    induction l with
    | nil => intro init; simp only [List.foldl_nil]; exact (rmod_add_zero P init).symm
    | cons p t ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih, ih (step P.zero p)]
      dsimp only [step]
      rw [P.zero_add, P.add_assoc]
  refine
    { toFun := Quot.lift (fun l => l.foldl step P.zero) (fun l1 l2 h => by
        induction h with
        | refl _ => rfl
        | symm _ ih => exact ih.symm
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
        | app _ _ ih1 ih2 =>
          rename_i l1a l2a r1a r2a _ _
          rw [List.foldl_append, List.foldl_append, ih1, hshift r1a, hshift r2a, ih2]
        | swap p q =>
          simp only [List.foldl_cons, List.foldl_nil, step, P.zero_add]
          exact P.add_comm _ _
        | add_left m1 m2 n =>
          simp only [List.foldl_cons, List.foldl_nil, step, P.zero_add]
          exact haddL m1 m2 n
        | add_right m n1 n2 =>
          simp only [List.foldl_cons, List.foldl_nil, step, P.zero_add]
          exact haddR m n1 n2
        | smul_mid r m n =>
          simp only [List.foldl_cons, List.foldl_nil, step, P.zero_add]
          rw [hsmulL, hsmulR]
        | zero_left n =>
          simp only [List.foldl_cons, List.foldl_nil, step, P.zero_add]
          exact hb0L n
        | zero_right m =>
          simp only [List.foldl_cons, List.foldl_nil, step, P.zero_add]
          exact hb0R m)
      map_add := fun x y => by
        induction x using Quot.ind with | _ l1 =>
        induction y using Quot.ind with | _ l2 =>
        change (l1 ++ l2).foldl step P.zero = P.add (l1.foldl step P.zero) (l2.foldl step P.zero)
        rw [List.foldl_append, hshift l2]
      map_smul := fun r x => by
        induction x using Quot.ind with | _ l =>
        change (l.map (fun p => (M.smul r p.1, p.2))).foldl step P.zero =
          P.smul r (l.foldl step P.zero)
        induction l with
        | nil => simp only [List.map_nil, List.foldl_nil]; exact (rmod_smul_zero P r).symm
        | cons p t ih =>
          simp only [List.map_cons, List.foldl_cons]
          rw [hshift (t.map _), hshift t, ih]
          dsimp only [step]
          rw [P.zero_add, P.zero_add, P.smul_add, hsmulL] }

/-! ## Section 2: Part 1(a) — Ring-level excision $0 \to k[t] \to k[[t]] \oplus k[t, t^{-1}] \to k((t)) \to 0$ -/

private lemma finSum_zero (R : CRing) (m : Nat) (f : Nat → R.Carrier)
    (hf : ∀ i < m, f i = R.zero) : finSum R.add R.zero m f = R.zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf m (Nat.lt_succ_self m), R.zero_add]

private lemma finSum_single (R : CRing) (m j : Nat) (hj : j < m) (f : Nat → R.Carrier)
    (h0 : ∀ i < m, i ≠ j → f i = R.zero) :
    finSum R.add R.zero m f = f j := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [finSum]
    by_cases hjm : j = m
    · subst hjm
      rw [finSum_zero R j f (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (by omega)), R.zero_add]
    · have hlt : j < m := by omega
      rw [ih hlt (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
          h0 m (Nat.lt_succ_self m) (fun hc => hjm hc.symm), cring_add_zero]

private lemma psT_mul_coeff (K : FieldK) (f : (powerSeriesRing K).Carrier) (n : Nat) :
    (powerSeriesRing K).mul (psT K) f n = if n = 0 then K.zero else f (n - 1) := by
  cases n with
  | zero =>
    change K.add K.zero (K.mul (psT K 0) (f 0)) = K.zero
    simp [psT, cring_zero_mul, K.zero_add]
  | succ n =>
    change finSum K.add K.zero (n + 2) (fun i => K.mul (psT K i) (f (n + 1 - i))) =
      if n + 1 = 0 then K.zero else f (n + 1 - 1)
    have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp only [hne, ite_false, Nat.add_sub_cancel]
    rw [finSum_single K.toCRing (n + 2) 1 (by omega)]
    · simp [psT, K.one_mul]
    · intro i _ hi
      simp [psT, hi, cring_zero_mul]

private lemma powR_psT_coeff (K : FieldK) (d : Nat) (f : (powerSeriesRing K).Carrier) (n : Nat) :
    (powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) d) f n =
      if n < d then K.zero else f (n - d) := by
  induction d generalizing n with
  | zero =>
    change (powerSeriesRing K).mul (powerSeriesRing K).one f n = if n < 0 then K.zero else f (n - 0)
    rw [(powerSeriesRing K).one_mul]
    simp
  | succ d ih =>
    change (powerSeriesRing K).mul ((powerSeriesRing K).mul (psT K) (powR (powerSeriesRing K) (psT K) d)) f n = _
    rw [(powerSeriesRing K).mul_assoc, psT_mul_coeff]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [ih n]
      by_cases h : n < d
      · have h1 : n + 1 < d + 1 := Nat.succ_lt_succ h
        simp [h, h1]
      · have h1 : ¬ n + 1 < d + 1 := by omega
        have hsub : n + 1 - (d + 1) = n - d := by omega
        simp [h, h1, hsub]

private lemma powR_psT_inj (K : FieldK) (d : Nat) (f g : (powerSeriesRing K).Carrier)
    (h : (powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) d) f =
         (powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) d) g) :
    f = g := by
  funext n
  have hn := congrFun h (n + d)
  rw [powR_psT_coeff, powR_psT_coeff] at hn
  have hlt : ¬ n + d < d := by omega
  simp only [hlt, ite_false, Nat.add_sub_cancel] at hn
  exact hn

private lemma powR_add (R : CRing) (t : R.Carrier) (m n : Nat) :
    powR R t (m + n) = R.mul (powR R t m) (powR R t n) := by
  induction m with
  | zero => simp [powR, R.one_mul]
  | succ m ih => rw [Nat.succ_add]; simp only [powR, ih, R.mul_assoc]

private lemma locRel_equiv_of_pow_inj (R : CRing) (t : R.Carrier)
    (hpow : ∀ d a b, R.mul (powR R t d) a = R.mul (powR R t d) b → a = b) :
    Equivalence (LocRel R t) := by
  refine ⟨fun _ => rfl, fun h => h.symm, fun {a b c} hab hbc => ?_⟩
  apply hpow b.2
  calc R.mul (powR R t b.2) (R.mul (powR R t c.2) a.1)
      = R.mul (powR R t c.2) (R.mul (powR R t b.2) a.1) := by
        rw [← R.mul_assoc, R.mul_comm (powR R t b.2), R.mul_assoc]
    _ = R.mul (powR R t c.2) (R.mul (powR R t a.2) b.1) := by rw [hab]
    _ = R.mul (powR R t a.2) (R.mul (powR R t c.2) b.1) := by
        rw [← R.mul_assoc, R.mul_comm (powR R t c.2), R.mul_assoc]
    _ = R.mul (powR R t a.2) (R.mul (powR R t b.2) c.1) := by rw [hbc]
    _ = R.mul (powR R t b.2) (R.mul (powR R t a.2) c.1) := by
        rw [← R.mul_assoc, R.mul_comm (powR R t a.2), R.mul_assoc]

private lemma quot_exact_of_equiv {α : Type} {r : α → α → Prop}
    (hE : Equivalence r) {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop := Quot.lift (r a)
    (fun _ _ hxy => propext ⟨fun hax => hE.trans hax hxy, fun hay => hE.trans hay (hE.symm hxy)⟩)
  have ha : P (Quot.mk r a) := hE.refl a
  rw [h] at ha
  exact ha

private lemma locMk_eq_iff_of_pow_inj (R : CRing) (t : R.Carrier)
    (hpow : ∀ d a b, R.mul (powR R t d) a = R.mul (powR R t d) b → a = b)
    (a b : R.Carrier × Nat) :
    locMk R t a.1 a.2 = locMk R t b.1 b.2 ↔ LocRel R t a b :=
  ⟨quot_exact_of_equiv (locRel_equiv_of_pow_inj R t hpow), Quot.sound⟩

private lemma part1a_ring_excision (K : FieldK) :
    (∀ p1 p2 : (polyRing K).Carrier,
      (polyToPowerSeries K).toFun p1 = (polyToPowerSeries K).toFun p2 →
      (polyToLaurentPoly K).toFun p1 = (polyToLaurentPoly K).toFun p2 →
      p1 = p2) ∧
    (∀ (f : (powerSeriesRing K).Carrier) (g : (laurentPolyRing K).Carrier),
      (powerSeriesToLaurentSeries K).toFun f = (laurentPolyToLaurentSeries K).toFun g ↔
      ∃ p : (polyRing K).Carrier,
        (polyToPowerSeries K).toFun p = f ∧ (polyToLaurentPoly K).toFun p = g) ∧
    (∀ h : (laurentSeriesRing K).Carrier,
      ∃ (f : (powerSeriesRing K).Carrier) (g : (laurentPolyRing K).Carrier),
        (laurentSeriesRing K).add ((powerSeriesToLaurentSeries K).toFun f)
          ((laurentSeriesRing K).neg ((laurentPolyToLaurentSeries K).toFun g)) = h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p1 p2 hps _
    exact Subtype.ext hps
  · intro f g
    constructor
    · intro hfg
      induction g using Quot.ind with | _ a =>
      rcases a with ⟨p, d⟩
      let p0 : Poly K := p
      have hrel : LocRel (powerSeriesRing K) (psT K) (f, 0) (p0.1, d) :=
        (locMk_eq_iff_of_pow_inj (powerSeriesRing K) (psT K) (powR_psT_inj K) (f, 0) (p.1, d)).mp hfg
      change (powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) d) f =
        (powerSeriesRing K).mul (powerSeriesRing K).one p0.1 at hrel
      have hone : (powerSeriesRing K).mul (powerSeriesRing K).one p0.1 = p0.1 :=
        (powerSeriesRing K).one_mul p0.1
      rw [hone] at hrel
      rcases p0.2 with ⟨Np, hp⟩
      have hf_supp : ∃ N, ∀ n, N ≤ n → f n = K.zero := by
        refine ⟨Np, fun n hn => ?_⟩
        have hc := congrFun hrel (n + d)
        rw [powR_psT_coeff] at hc
        have hlt : ¬ n + d < d := by omega
        simp only [hlt, ite_false, Nat.add_sub_cancel] at hc
        rw [hc]
        exact hp (n + d) (by omega)
      refine ⟨⟨f, hf_supp⟩, rfl, ?_⟩
      apply Quot.sound
      change (polyRing K).mul (powR (polyRing K) (polyT K) d) ⟨f, hf_supp⟩ =
        (polyRing K).mul (polyRing K).one p
      rw [(polyRing K).one_mul]
      apply Subtype.ext
      have hpow : ∀ n, (powR (polyRing K) (polyT K) n).1 = powR (powerSeriesRing K) (psT K) n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          change (powerSeriesRing K).mul (psT K) (powR (polyRing K) (polyT K) n).1 = _
          rw [ih]; rfl
      change (powerSeriesRing K).mul (powR (polyRing K) (polyT K) d).1 f = p0.1
      rw [hpow d]
      exact hrel
    · rintro ⟨p, rfl, rfl⟩
      rfl
  · intro h
    induction h using Quot.ind with | _ a =>
    rcases a with ⟨u, d⟩
    let f : (powerSeriesRing K).Carrier := fun n => u (n + d)
    let p : (polyRing K).Carrier :=
      ⟨fun n => if n < d then K.neg (u n) else K.zero,
       ⟨d, fun n hn => by
         have hlt : ¬ n < d := by omega
         simp [hlt]⟩⟩
    let g : (laurentPolyRing K).Carrier := locMk (polyRing K) (polyT K) p d
    refine ⟨f, g, ?_⟩
    apply Quot.sound
    change (powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) d)
      ((powerSeriesRing K).add
        ((powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) d) f)
        ((powerSeriesRing K).mul (powerSeriesRing K).one ((powerSeriesRing K).neg p.1))) =
      (powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) (0 + d)) u
    rw [Nat.zero_add, (powerSeriesRing K).one_mul]
    apply congrArg ((powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) d))
    funext n
    change K.add ((powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) d) f n) (K.neg (p.1 n)) = u n
    rw [powR_psT_coeff]
    by_cases hn : n < d
    · simp only [hn, ite_true, p]
      rw [K.zero_add, cring_neg_neg K.toCRing]
    · simp only [hn, ite_false, p, f]
      have hsub : n - d + d = n := by omega
      rw [hsub, cring_neg_zero K.toCRing, cring_add_zero K.toCRing]

/-! ## Section 3: Part 3 (EDIT Part A) — $k[[t]] \otimes_{k[t]} k[t, t^{-1}] \cong k((t))$ -/

private def lpMk (K : FieldK) (p : (polyRing K).Carrier) (d : Nat) :
    (ringAsMod (polyToLaurentPoly K)).Carrier :=
  locMk (polyRing K) (polyT K) p d

private def fiberProdInv (K : FieldK) :
    (laurentSeriesRing K).Carrier →
    TensorProd (polyRing K) (ringAsMod (polyToPowerSeries K)) (ringAsMod (polyToLaurentPoly K)) :=
  Quot.lift
    (fun a => tmk a.1 (lpMk K (polyRing K).one a.2))
    (fun a b hab => by
      have hpow_val : ∀ n, (powR (polyRing K) (polyT K) n).1 = powR (powerSeriesRing K) (psT K) n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          change (powerSeriesRing K).mul (psT K) (powR (polyRing K) (polyT K) n).1 = _
          rw [ih]; rfl
      have hloc_smul : ∀ (m n : Nat),
          lpMk K (polyRing K).one m =
          (ringAsMod (polyToLaurentPoly K)).smul (powR (polyRing K) (polyT K) n)
            (lpMk K (polyRing K).one (m + n)) := by
        intro m n
        apply Quot.sound
        change (polyRing K).mul (powR (polyRing K) (polyT K) (0 + (m + n))) (polyRing K).one =
          (polyRing K).mul (powR (polyRing K) (polyT K) m)
            ((polyRing K).mul (powR (polyRing K) (polyT K) n) (polyRing K).one)
        rw [Nat.zero_add, cring_mul_one, cring_mul_one, powR_add]
      have h1 : tmk (R := polyRing K) (M := ringAsMod (polyToPowerSeries K))
          (N := ringAsMod (polyToLaurentPoly K))
          a.1 (lpMk K (polyRing K).one a.2) =
          tmk ((ringAsMod (polyToPowerSeries K)).smul (powR (polyRing K) (polyT K) b.2) a.1)
              (lpMk K (polyRing K).one (a.2 + b.2)) := by
        rw [hloc_smul a.2 b.2, ← tensor_smul_mid]
      have h2 : tmk (R := polyRing K) (M := ringAsMod (polyToPowerSeries K))
          (N := ringAsMod (polyToLaurentPoly K))
          b.1 (lpMk K (polyRing K).one b.2) =
          tmk ((ringAsMod (polyToPowerSeries K)).smul (powR (polyRing K) (polyT K) a.2) b.1)
              (lpMk K (polyRing K).one (b.2 + a.2)) := by
        rw [hloc_smul b.2 a.2, ← tensor_smul_mid]
      rw [h1, h2, Nat.add_comm a.2 b.2]
      have heq : (ringAsMod (polyToPowerSeries K)).smul (powR (polyRing K) (polyT K) b.2) a.1 =
          (ringAsMod (polyToPowerSeries K)).smul (powR (polyRing K) (polyT K) a.2) b.1 := by
        change (powerSeriesRing K).mul (powR (polyRing K) (polyT K) b.2).1 a.1 =
          (powerSeriesRing K).mul (powR (polyRing K) (polyT K) a.2).1 b.1
        rw [hpow_val b.2, hpow_val a.2]
        exact hab
      rw [heq])

private lemma fiberProdInv_add (K : FieldK) (x y : (laurentSeriesRing K).Carrier) :
    fiberProdInv K ((laurentSeriesRing K).add x y) =
      (tensorMod (polyRing K) (ringAsMod (polyToPowerSeries K)) (ringAsMod (polyToLaurentPoly K))).add
        (fiberProdInv K x) (fiberProdInv K y) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  have hpow_val : ∀ n, (powR (polyRing K) (polyT K) n).1 = powR (powerSeriesRing K) (psT K) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change (powerSeriesRing K).mul (psT K) (powR (polyRing K) (polyT K) n).1 = _
      rw [ih]; rfl
  have hloc_smul : ∀ (m n : Nat),
      lpMk K (polyRing K).one m =
      (ringAsMod (polyToLaurentPoly K)).smul (powR (polyRing K) (polyT K) n)
        (lpMk K (polyRing K).one (m + n)) := by
    intro m n
    apply Quot.sound
    change (polyRing K).mul (powR (polyRing K) (polyT K) (0 + (m + n))) (polyRing K).one =
      (polyRing K).mul (powR (polyRing K) (polyT K) m)
        ((polyRing K).mul (powR (polyRing K) (polyT K) n) (polyRing K).one)
    rw [Nat.zero_add, cring_mul_one, cring_mul_one, powR_add]
  change tmk (R := polyRing K) (M := ringAsMod (polyToPowerSeries K)) (N := ringAsMod (polyToLaurentPoly K)) ((powerSeriesRing K).add
      ((powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) b.2) a.1)
      ((powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) a.2) b.1))
    (lpMk K (polyRing K).one (a.2 + b.2)) = _
  rw [tensor_add_left]
  have h1 : tmk (R := polyRing K) (M := ringAsMod (polyToPowerSeries K))
      (N := ringAsMod (polyToLaurentPoly K))
      ((powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) b.2) a.1)
      (lpMk K (polyRing K).one (a.2 + b.2)) =
      tmk a.1 (lpMk K (polyRing K).one a.2) := by
    rw [← hpow_val b.2]
    change tmk ((ringAsMod (polyToPowerSeries K)).smul (powR (polyRing K) (polyT K) b.2) a.1) _ = _
    rw [tensor_smul_mid, ← hloc_smul a.2 b.2]
  have h2 : tmk (R := polyRing K) (M := ringAsMod (polyToPowerSeries K))
      (N := ringAsMod (polyToLaurentPoly K))
      ((powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) a.2) b.1)
      (lpMk K (polyRing K).one (a.2 + b.2)) =
      tmk b.1 (lpMk K (polyRing K).one b.2) := by
    rw [← hpow_val a.2, Nat.add_comm a.2 b.2]
    change tmk ((ringAsMod (polyToPowerSeries K)).smul (powR (polyRing K) (polyT K) a.2) b.1) _ = _
    rw [tensor_smul_mid, ← hloc_smul b.2 a.2]
  rw [h1, h2]; rfl

private lemma fiberProdMul_add (K : FieldK)
    (x y : TensorProd (polyRing K) (ringAsMod (polyToPowerSeries K)) (ringAsMod (polyToLaurentPoly K))) :
    fiberProdMul K ((tensorMod (polyRing K) (ringAsMod (polyToPowerSeries K)) (ringAsMod (polyToLaurentPoly K))).add x y) =
      (laurentSeriesRing K).add (fiberProdMul K x) (fiberProdMul K y) := by
  let step : (laurentSeriesRing K).Carrier →
      ((powerSeriesRing K).Carrier × (laurentPolyRing K).Carrier) →
      (laurentSeriesRing K).Carrier :=
    fun acc p => (laurentSeriesRing K).add acc
      ((laurentSeriesRing K).mul
        ((powerSeriesToLaurentSeries K).toFun p.1)
        ((laurentPolyToLaurentSeries K).toFun p.2))
  have hshift : ∀ (l : List ((powerSeriesRing K).Carrier × (laurentPolyRing K).Carrier))
      (init : (laurentSeriesRing K).Carrier),
      l.foldl step init = (laurentSeriesRing K).add init (l.foldl step (laurentSeriesRing K).zero) := by
    intro l
    induction l with
    | nil => intro init; simp only [List.foldl_nil]; exact (cring_add_zero (laurentSeriesRing K) init).symm
    | cons p t ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih, ih (step (laurentSeriesRing K).zero p)]
      dsimp only [step]
      rw [(laurentSeriesRing K).zero_add, (laurentSeriesRing K).add_assoc]
  induction x using Quot.ind with | _ l1 =>
  induction y using Quot.ind with | _ l2 =>
  change (l1 ++ l2).foldl step (laurentSeriesRing K).zero =
    (laurentSeriesRing K).add (l1.foldl step (laurentSeriesRing K).zero) (l2.foldl step (laurentSeriesRing K).zero)
  rw [List.foldl_append, hshift l2]

private lemma part3_fiber_product_bij (K : FieldK) :
    (∀ x y, fiberProdMul K x = fiberProdMul K y → x = y) ∧
    (∀ h : (laurentSeriesRing K).Carrier, ∃ x, fiberProdMul K x = h) := by
  have hleft : ∀ x, fiberProdInv K (fiberProdMul K x) = x := by
    refine tensor_ind ?_ ?_ ?_
    · change tmk (R := polyRing K) (M := ringAsMod (polyToPowerSeries K)) (N := ringAsMod (polyToLaurentPoly K)) (powerSeriesRing K).zero (lpMk K (polyRing K).one 0) = _
      exact tensor_zero_left _
    · intro f g
      induction g using Quot.ind with | _ a =>
      rcases a with ⟨p, d⟩
      have hmul_val : fiberProdMul K (tmk (R := polyRing K) (M := ringAsMod (polyToPowerSeries K)) (N := ringAsMod (polyToLaurentPoly K)) f (lpMk K p d)) =
          locMk (powerSeriesRing K) (psT K) ((powerSeriesRing K).mul f p.1) d := by
        change (laurentSeriesRing K).add (laurentSeriesRing K).zero
          ((laurentSeriesRing K).mul (locMk (powerSeriesRing K) (psT K) f 0)
            (locMk (powerSeriesRing K) (psT K) p.1 d)) = _
        rw [(laurentSeriesRing K).zero_add]
        apply Quot.sound
        change (powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) d) ((powerSeriesRing K).mul f p.1) =
          (powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) (0 + d)) ((powerSeriesRing K).mul f p.1)
        rw [Nat.zero_add]
      change fiberProdInv K (fiberProdMul K (tmk (R := polyRing K) (M := ringAsMod (polyToPowerSeries K)) (N := ringAsMod (polyToLaurentPoly K)) f (lpMk K p d))) = _
      rw [hmul_val]
      change tmk (R := polyRing K) (M := ringAsMod (polyToPowerSeries K)) (N := ringAsMod (polyToLaurentPoly K))
        ((powerSeriesRing K).mul f p.1) (lpMk K (polyRing K).one d) = _
      rw [(powerSeriesRing K).mul_comm f p.1]
      change tmk ((ringAsMod (polyToPowerSeries K)).smul p f) _ = _
      rw [tensor_smul_mid]
      apply congrArg (tmk f)
      apply Quot.sound
      change (polyRing K).mul (powR (polyRing K) (polyT K) d) ((polyRing K).mul p (polyRing K).one) =
        (polyRing K).mul (powR (polyRing K) (polyT K) (0 + d)) p
      rw [Nat.zero_add, cring_mul_one]
    · intro x y ihx ihy
      rw [fiberProdMul_add, fiberProdInv_add, ihx, ihy]
  have hright : ∀ h, fiberProdMul K (fiberProdInv K h) = h := by
    intro h
    induction h using Quot.ind with | _ a =>
    rcases a with ⟨f, d⟩
    change (laurentSeriesRing K).add (laurentSeriesRing K).zero
      ((laurentSeriesRing K).mul (locMk (powerSeriesRing K) (psT K) f 0)
        (locMk (powerSeriesRing K) (psT K) (powerSeriesRing K).one d)) =
      locMk (powerSeriesRing K) (psT K) f d
    rw [(laurentSeriesRing K).zero_add]
    apply Quot.sound
    change (powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) d)
        ((powerSeriesRing K).mul f (powerSeriesRing K).one) =
      (powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) (0 + d)) f
    rw [Nat.zero_add, cring_mul_one]
  refine ⟨fun x y hxy => by rw [← hleft x, ← hleft y, hxy], fun h => ⟨fiberProdInv K h, hright h⟩⟩

/-! ## Section 4: Part 1(b) — Flatness of $k[[t]]$ and $k((t))$ over $k[t]$ -/

section Flatness

open Classical

private lemma field_mul_eq_zero (K : FieldK) {a b : K.Carrier}
    (h : K.mul a b = K.zero) : a = K.zero ∨ b = K.zero := by
  by_cases ha : a = K.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (K.mul (K.inv a)) h
    rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv_cancel a ha, K.one_mul, cring_mul_zero K.toCRing] at h1
    exact h1

private lemma finSum_congr_rmod {R : CRing} (M : RMod R) (k : Nat) (a b : Nat → M.Carrier)
    (hab : ∀ i < k, a i = b i) :
    finSum M.add M.zero k a = finSum M.add M.zero k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => hab i (Nat.lt_succ_of_lt hi)), hab k (Nat.lt_succ_self k)]

private lemma finSum_zero_rmod {R : CRing} (M : RMod R) (k : Nat) (a : Nat → M.Carrier)
    (ha : ∀ i < k, a i = M.zero) :
    finSum M.add M.zero k a = M.zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => ha i (Nat.lt_succ_of_lt hi)), ha k (Nat.lt_succ_self k), M.zero_add]

private lemma finSum_add_rmod {R : CRing} (M : RMod R) (k : Nat) (a b : Nat → M.Carrier) :
    finSum M.add M.zero k (fun i => M.add (a i) (b i)) =
      M.add (finSum M.add M.zero k a) (finSum M.add M.zero k b) := by
  induction k with
  | zero => exact (M.zero_add M.zero).symm
  | succ k ih =>
    simp only [finSum, ih]
    rw [M.add_assoc, M.add_assoc, ← M.add_assoc (finSum M.add M.zero k b) (a k),
        M.add_comm (finSum M.add M.zero k b) (a k), M.add_assoc, ← M.add_assoc]

private lemma finSum_neg_rmod {R : CRing} (M : RMod R) (k : Nat) (a : Nat → M.Carrier) :
    finSum M.add M.zero k (fun i => M.neg (a i)) = M.neg (finSum M.add M.zero k a) := by
  induction k with
  | zero => exact (rmod_neg_zero M).symm
  | succ k ih =>
    simp only [finSum, ih, rmod_neg_add]

private lemma finSum_smul_rmod {R : CRing} (M : RMod R) (r : R.Carrier) (k : Nat) (a : Nat → M.Carrier) :
    M.smul r (finSum M.add M.zero k a) = finSum M.add M.zero k (fun i => M.smul r (a i)) := by
  induction k with
  | zero => exact rmod_smul_zero M r
  | succ k ih => simp only [finSum, M.smul_add, ih]

private lemma finSum_single_rmod {R : CRing} (M : RMod R) (k j : Nat) (hj : j < k)
    (a : Nat → M.Carrier) (ha : ∀ i < k, i ≠ j → a i = M.zero) :
    finSum M.add M.zero k a = a j := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [finSum]
    by_cases hjk : j = k
    · subst hjk
      rw [finSum_zero_rmod M j a (fun i hi => ha i (Nat.lt_succ_of_lt hi) (by omega)), M.zero_add]
    · have hj' : j < k := by omega
      rw [ih hj' (fun i hi hij => ha i (Nat.lt_succ_of_lt hi) hij),
          ha k (Nat.lt_succ_self k) (fun h => hjk h.symm), rmod_add_zero]

private lemma finSum_zero_K (K : FieldK) (k : Nat) (a : Nat → K.Carrier)
    (ha : ∀ i < k, a i = K.zero) :
    finSum K.add K.zero k a = K.zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => ha i (Nat.lt_succ_of_lt hi)), ha k (Nat.lt_succ_self k), K.zero_add]

private lemma finSum_single_K (K : FieldK) (k j : Nat) (hj : j < k)
    (a : Nat → K.Carrier) (ha : ∀ i < k, i ≠ j → a i = K.zero) :
    finSum K.add K.zero k a = a j := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [finSum]
    by_cases hjk : j = k
    · subst hjk
      rw [finSum_zero_K K j a (fun i hi => ha i (Nat.lt_succ_of_lt hi) (by omega)), K.zero_add]
    · have hj' : j < k := by omega
      rw [ih hj' (fun i hi hij => ha i (Nat.lt_succ_of_lt hi) hij),
          ha k (Nat.lt_succ_self k) (fun h => hjk h.symm), cring_add_zero K.toCRing]

private lemma ps_mul_eq_zero (K : FieldK) {f g : (powerSeriesRing K).Carrier}
    (h : (powerSeriesRing K).mul f g = (powerSeriesRing K).zero) :
    f = (powerSeriesRing K).zero ∨ g = (powerSeriesRing K).zero := by
  by_cases hf : f = (powerSeriesRing K).zero
  · exact Or.inl hf
  · by_cases hg : g = (powerSeriesRing K).zero
    · exact Or.inr hg
    · exfalso
      have hexF : ∃ n, f n ≠ K.zero := Classical.byContradiction (fun hall => by
        apply hf; funext n
        exact Classical.byContradiction (fun hn => hall ⟨n, hn⟩))
      have hexG : ∃ n, g n ≠ K.zero := Classical.byContradiction (fun hall => by
        apply hg; funext n
        exact Classical.byContradiction (fun hn => hall ⟨n, hn⟩))
      have hleast : ∀ (P : Nat → Prop), (∃ n, P n) → ∃ n, P n ∧ ∀ m < n, ¬ P m := by
        intro P hex
        have haux : ∀ N, (∃ n ≤ N, P n) → ∃ n, P n ∧ ∀ m < n, ¬ P m := by
          intro N
          induction N with
          | zero =>
            rintro ⟨n, hn, hPn⟩
            have hn0 : n = 0 := by omega
            subst hn0
            exact ⟨0, hPn, fun _ hm => False.elim (Nat.not_lt_zero _ hm)⟩
          | succ N ih =>
            rintro ⟨n, hn, hPn⟩
            by_cases hexN : ∃ m ≤ N, P m
            · exact ih hexN
            · have hn_eq : n = N + 1 := by
                by_cases hle : n ≤ N
                · exact False.elim (hexN ⟨n, hle, hPn⟩)
                · omega
              subst hn_eq
              exact ⟨N + 1, hPn, fun m hm hPm => hexN ⟨m, by omega, hPm⟩⟩
        rcases hex with ⟨N, hPN⟩
        exact haux N ⟨N, Nat.le_refl N, hPN⟩
      rcases hleast (fun n => f n ≠ K.zero) hexF with ⟨i, hi, hminF'⟩
      rcases hleast (fun n => g n ≠ K.zero) hexG with ⟨j, hj, hminG'⟩
      have hminF : ∀ m < i, f m = K.zero := fun m hm => Classical.byContradiction (hminF' m hm)
      have hminG : ∀ m < j, g m = K.zero := fun m hm => Classical.byContradiction (hminG' m hm)
      have hcoef := congrFun h (i + j)
      change finSum K.add K.zero (i + j + 1) (fun r => K.mul (f r) (g (i + j - r))) = K.zero at hcoef
      have hsingle : finSum K.add K.zero (i + j + 1) (fun r => K.mul (f r) (g (i + j - r))) =
          K.mul (f i) (g (i + j - i)) := by
        apply finSum_single_K K (i + j + 1) i (by omega)
        intro r hr hri
        by_cases hlt : r < i
        · rw [hminF r hlt, cring_zero_mul K.toCRing]
        · have hgt : i + j - r < j := by omega
          rw [hminG (i + j - r) hgt, cring_mul_zero K.toCRing]
      rw [hsingle, Nat.add_sub_cancel_left] at hcoef
      rcases field_mul_eq_zero K hcoef with h1 | h2
      · exact hi h1
      · exact hj h2

private lemma poly_mul_eq_zero (K : FieldK) {p q : (polyRing K).Carrier}
    (h : (polyRing K).mul p q = (polyRing K).zero) :
    p = (polyRing K).zero ∨ q = (polyRing K).zero := by
  have h1 : (powerSeriesRing K).mul p.1 q.1 = (powerSeriesRing K).zero := congrArg Subtype.val h
  rcases ps_mul_eq_zero K h1 with hp | hq
  · exact Or.inl (Subtype.ext hp)
  · exact Or.inr (Subtype.ext hq)

private lemma ps_torsionFree (K : FieldK) (p : (polyRing K).Carrier) (f : (ringAsMod (polyToPowerSeries K)).Carrier)
    (hp : p ≠ (polyRing K).zero) (h : (ringAsMod (polyToPowerSeries K)).smul p f = (ringAsMod (polyToPowerSeries K)).zero) :
    f = (ringAsMod (polyToPowerSeries K)).zero := by
  have hp1 : p.1 ≠ (powerSeriesRing K).zero := fun h0 => hp (Subtype.ext h0)
  rcases ps_mul_eq_zero K h with h1 | h2
  · exact False.elim (hp1 h1)
  · exact h2

private lemma ls_torsionFree (K : FieldK) (p : (polyRing K).Carrier) (x : (ringAsMod (polyToLaurentSeries K)).Carrier)
    (hp : p ≠ (polyRing K).zero) (h : (ringAsMod (polyToLaurentSeries K)).smul p x = (ringAsMod (polyToLaurentSeries K)).zero) :
    x = (ringAsMod (polyToLaurentSeries K)).zero := by
  induction x using Quot.ind with | _ a =>
  rcases a with ⟨f, d⟩
  have hrel : LocRel (powerSeriesRing K) (psT K) ((powerSeriesRing K).mul p.1 f, 0 + d) ((powerSeriesRing K).zero, 0) :=
    (locMk_eq_iff_of_pow_inj (powerSeriesRing K) (psT K) (powR_psT_inj K) _ _).mp h
  change (powerSeriesRing K).mul (powerSeriesRing K).one ((powerSeriesRing K).mul p.1 f) =
    (powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) (0 + d)) (powerSeriesRing K).zero at hrel
  rw [(powerSeriesRing K).one_mul, cring_mul_zero] at hrel
  have hf : f = (powerSeriesRing K).zero := ps_torsionFree K p f hp hrel
  subst hf
  apply Quot.sound
  change (powerSeriesRing K).mul (powerSeriesRing K).one (powerSeriesRing K).zero =
    (powerSeriesRing K).mul (powR (powerSeriesRing K) (psT K) d) (powerSeriesRing K).zero
  rw [cring_mul_zero, cring_mul_zero]

/-! ### Polynomial degree and Euclidean division in $k[t]$ -/

private noncomputable def findDeg (K : FieldK) (f : Nat → K.Carrier) : Nat → Nat
  | 0 => 0
  | n + 1 => if f n ≠ K.zero then n else findDeg K f n

private lemma findDeg_above (K : FieldK) (f : Nat → K.Carrier) (N : Nat)
    (hN : ∀ n, N ≤ n → f n = K.zero) :
    ∀ n, findDeg K f N < n → f n = K.zero := by
  induction N with
  | zero => intro n _; exact hN n (Nat.zero_le n)
  | succ N ih =>
    intro n hn
    simp only [findDeg] at hn
    by_cases h : f N ≠ K.zero
    · rw [if_pos h] at hn
      exact hN n (by omega)
    · rw [if_neg h] at hn
      have hfN : f N = K.zero := Classical.byContradiction h
      apply ih (fun m hm => by
        by_cases hmN : m = N
        · subst hmN; exact hfN
        · exact hN m (by omega)) n hn

private lemma findDeg_ne_zero (K : FieldK) (f : Nat → K.Carrier) (N : Nat)
    (hN : ∀ n, N ≤ n → f n = K.zero) (hf : f ≠ (powerSeriesRing K).zero) :
    f (findDeg K f N) ≠ K.zero := by
  induction N with
  | zero =>
    exfalso; apply hf; funext n; exact hN n (Nat.zero_le n)
  | succ N ih =>
    simp only [findDeg]
    by_cases h : f N ≠ K.zero
    · rw [if_pos h]; exact h
    · rw [if_neg h]
      have hfN : f N = K.zero := Classical.byContradiction h
      exact ih (fun m hm => by
        by_cases hmN : m = N
        · subst hmN; exact hfN
        · exact hN m (by omega))

private noncomputable def polyDeg (K : FieldK) (p : (polyRing K).Carrier) : Nat :=
  findDeg K p.1 (Classical.choose p.2)

private lemma polyDeg_above (K : FieldK) (p : (polyRing K).Carrier) :
    ∀ n, polyDeg K p < n → p.1 n = K.zero :=
  findDeg_above K p.1 (Classical.choose p.2) (Classical.choose_spec p.2)

private lemma polyDeg_coeff_ne_zero (K : FieldK) (p : (polyRing K).Carrier)
    (hp : p ≠ (polyRing K).zero) : p.1 (polyDeg K p) ≠ K.zero :=
  findDeg_ne_zero K p.1 (Classical.choose p.2) (Classical.choose_spec p.2)
    (fun h0 => hp (Subtype.ext h0))

private lemma polyDeg_le_of_above (K : FieldK) (p : (polyRing K).Carrier) (m : Nat)
    (hp : p ≠ (polyRing K).zero) (hm : ∀ n, m < n → p.1 n = K.zero) :
    polyDeg K p ≤ m :=
  Classical.byContradiction (fun hgt => by
    have hlt : m < polyDeg K p := by omega
    exact polyDeg_coeff_ne_zero K p hp (hm (polyDeg K p) hlt))

private def polyMono (K : FieldK) (c : K.Carrier) (d : Nat) : (polyRing K).Carrier :=
  ⟨fun n => if n = d then c else K.zero,
   ⟨d + 1, fun n hn => by
     have hne : n ≠ d := by omega
     simp [hne]⟩⟩

private lemma polyMono_mul_coeff (K : FieldK) (c : K.Carrier) (d : Nat)
    (b : (polyRing K).Carrier) (n : Nat) :
    ((polyRing K).mul (polyMono K c d) b).1 n =
      if n < d then K.zero else K.mul c (b.1 (n - d)) := by
  change finSum K.add K.zero (n + 1) (fun i => K.mul (if i = d then c else K.zero) (b.1 (n - i))) = _
  by_cases hlt : n < d
  · simp only [hlt, ite_true]
    apply finSum_zero_K K (n + 1)
    intro i hi
    have hne : i ≠ d := by omega
    simp only [hne, ite_false, cring_zero_mul K.toCRing]
  · simp only [hlt, ite_false]
    have hsingle : finSum K.add K.zero (n + 1)
        (fun i => K.mul (if i = d then c else K.zero) (b.1 (n - i))) =
        K.mul (if d = d then c else K.zero) (b.1 (n - d)) := by
      apply finSum_single_K K (n + 1) d (by omega)
      intro i _ hne
      simp only [hne, ite_false, cring_zero_mul K.toCRing]
    rw [hsingle]
    simp only [ite_true]

private lemma poly_div_mod_aux (K : FieldK) (b : (polyRing K).Carrier) (hb : b ≠ (polyRing K).zero) :
    ∀ (N : Nat) (a : (polyRing K).Carrier),
      (∀ n, N < n → a.1 n = K.zero) →
      ∃ q r : (polyRing K).Carrier,
        a = (polyRing K).add ((polyRing K).mul q b) r ∧
        (r = (polyRing K).zero ∨ polyDeg K r < polyDeg K b) := by
  intro N
  induction N with
  | zero =>
    intro a ha
    by_cases ha0 : a = (polyRing K).zero
    · exact ⟨(polyRing K).zero, (polyRing K).zero, by rw [ha0, cring_zero_mul, (polyRing K).zero_add], Or.inl rfl⟩
    · by_cases hdb : polyDeg K b = 0
      · let c := K.mul (a.1 0) (K.inv (b.1 0))
        let q := polyMono K c 0
        refine ⟨q, (polyRing K).zero, ?_, Or.inl rfl⟩
        rw [cring_add_zero]
        apply Subtype.ext; funext n
        rw [polyMono_mul_coeff]
        by_cases hn0 : n = 0
        · subst hn0
          have hb0 : b.1 0 ≠ K.zero := by rw [← hdb]; exact polyDeg_coeff_ne_zero K b hb
          simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero, c]
          rw [K.mul_assoc, K.mul_comm (K.inv (b.1 0)), K.mul_inv_cancel (b.1 0) hb0, cring_mul_one K.toCRing]
        · have hgt : 0 < n := by omega
          have hbn : b.1 n = K.zero := polyDeg_above K b n (by omega)
          simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero, hbn, cring_mul_zero K.toCRing]
          exact ha n hgt
      · refine ⟨(polyRing K).zero, a, by rw [cring_zero_mul, (polyRing K).zero_add], Or.inr ?_⟩
        have hda : polyDeg K a ≤ 0 := polyDeg_le_of_above K a 0 ha0 ha
        omega
  | succ N ih =>
    intro a ha
    by_cases hlt : N + 1 < polyDeg K b
    · by_cases ha0 : a = (polyRing K).zero
      · exact ⟨(polyRing K).zero, (polyRing K).zero, by rw [ha0, cring_zero_mul, (polyRing K).zero_add], Or.inl rfl⟩
      · refine ⟨(polyRing K).zero, a, by rw [cring_zero_mul, (polyRing K).zero_add], Or.inr ?_⟩
        have hda : polyDeg K a ≤ N + 1 := polyDeg_le_of_above K a (N + 1) ha0 ha
        omega
    · let d := (N + 1) - polyDeg K b
      let c := K.mul (a.1 (N + 1)) (K.inv (b.1 (polyDeg K b)))
      let q1 := polyMono K c d
      let a' := (polyRing K).add a ((polyRing K).neg ((polyRing K).mul q1 b))
      have ha' : ∀ n, N < n → a'.1 n = K.zero := by
        intro n hn
        change K.add (a.1 n) (K.neg (((polyRing K).mul q1 b).1 n)) = K.zero
        rw [polyMono_mul_coeff]
        by_cases hne : n = N + 1
        · subst hne
          have hnd : ¬ N + 1 < d := by omega
          have hsub : N + 1 - d = polyDeg K b := by omega
          have hb_lead : b.1 (polyDeg K b) ≠ K.zero := polyDeg_coeff_ne_zero K b hb
          simp only [hnd, ite_false, hsub, c]
          rw [K.mul_assoc, K.mul_comm (K.inv (b.1 (polyDeg K b))), K.mul_inv_cancel _ hb_lead,
              cring_mul_one K.toCRing, cring_add_right_neg K.toCRing]
        · have hgt : N + 1 < n := by omega
          have han : a.1 n = K.zero := ha n hgt
          have hnd : ¬ n < d := by omega
          have hsub : polyDeg K b < n - d := by omega
          have hbn : b.1 (n - d) = K.zero := polyDeg_above K b (n - d) hsub
          simp only [hnd, ite_false, han, hbn, cring_mul_zero K.toCRing, cring_neg_zero K.toCRing, K.zero_add]
      rcases ih a' ha' with ⟨q2, r, hdiv, hr⟩
      refine ⟨(polyRing K).add q1 q2, r, ?_, hr⟩
      have ha_eq : a = (polyRing K).add ((polyRing K).mul q1 b) a' := by
        dsimp only [a']
        rw [(polyRing K).add_comm a, ← (polyRing K).add_assoc, cring_add_right_neg, (polyRing K).zero_add]
      rw [ha_eq, hdiv, cring_right_distrib, (polyRing K).add_assoc]

private lemma poly_div_mod (K : FieldK) (a b : (polyRing K).Carrier) (hb : b ≠ (polyRing K).zero) :
    ∃ q r : (polyRing K).Carrier,
      a = (polyRing K).add ((polyRing K).mul q b) r ∧
      (r = (polyRing K).zero ∨ polyDeg K r < polyDeg K b) :=
  poly_div_mod_aux K b hb (polyDeg K a) a (polyDeg_above K a)

/-! ### Finitely generated torsion-free $k[t]$-modules are free -/

private def LinearIndep {R : CRing} {B : RMod R} (k : Nat) (es : Nat → B.Carrier) : Prop :=
  ∀ cs : Nat → R.Carrier,
    finSum B.add B.zero k (fun i => B.smul (cs i) (es i)) = B.zero →
    ∀ i < k, cs i = R.zero

private def InSpan {R : CRing} {B : RMod R} (k : Nat) (es : Nat → B.Carrier) (b : B.Carrier) : Prop :=
  ∃ cs : Nat → R.Carrier, b = finSum B.add B.zero k (fun i => B.smul (cs i) (es i))

private lemma inSpan_zero {R : CRing} {B : RMod R} (k : Nat) (es : Nat → B.Carrier) :
    InSpan k es B.zero :=
  ⟨fun _ => R.zero, (finSum_zero_rmod B k _ (fun i _ => rmod_zero_smul B (es i))).symm⟩

private lemma inSpan_add {R : CRing} {B : RMod R} {k : Nat} {es : Nat → B.Carrier}
    {x y : B.Carrier} (hx : InSpan k es x) (hy : InSpan k es y) :
    InSpan k es (B.add x y) := by
  rcases hx with ⟨cx, rfl⟩
  rcases hy with ⟨cy, rfl⟩
  refine ⟨fun i => R.add (cx i) (cy i), ?_⟩
  rw [← finSum_add_rmod]
  apply finSum_congr_rmod B k
  intro i _
  exact (B.add_smul (cx i) (cy i) (es i)).symm

private lemma inSpan_smul {R : CRing} {B : RMod R} {k : Nat} {es : Nat → B.Carrier}
    (r : R.Carrier) {x : B.Carrier} (hx : InSpan k es x) :
    InSpan k es (B.smul r x) := by
  rcases hx with ⟨cx, rfl⟩
  refine ⟨fun i => R.mul r (cx i), ?_⟩
  rw [finSum_smul_rmod]
  apply finSum_congr_rmod B k
  intro i _
  exact (B.mul_smul r (cx i) (es i)).symm

private lemma inSpan_finSum {R : CRing} {B : RMod R} {k m : Nat} {es : Nat → B.Carrier}
    (v : Nat → B.Carrier) (hv : ∀ i < m, InSpan k es (v i)) :
    InSpan k es (finSum B.add B.zero m v) := by
  induction m with
  | zero => exact inSpan_zero k es
  | succ m ih =>
    simp only [finSum]
    exact inSpan_add (ih (fun i hi => hv i (Nat.lt_succ_of_lt hi))) (hv m (Nat.lt_succ_self m))

private lemma inSpan_gen {R : CRing} {B : RMod R} (k : Nat) (es : Nat → B.Carrier) (j : Nat) (hj : j < k) :
    InSpan k es (es j) := by
  refine ⟨fun i => if i = j then R.one else R.zero, ?_⟩
  symm
  have h1 : finSum B.add B.zero k (fun i => B.smul (if i = j then R.one else R.zero) (es i)) =
      B.smul (if j = j then R.one else R.zero) (es j) := by
    apply finSum_single_rmod B k j hj
    intro i _ hij
    simp only [hij, ite_false, rmod_zero_smul]
  rw [h1, if_pos rfl, B.one_smul]

private lemma replace_one_aux (K : FieldK) (B : RMod (polyRing K))
    (hTF : ∀ (p : (polyRing K).Carrier) (b : B.Carrier),
      p ≠ (polyRing K).zero → B.smul p b = B.zero → b = B.zero)
    (k : Nat) :
    ∀ (degBound : Nat) (es : Nat → B.Carrier) (b0 : B.Carrier)
      (p : (polyRing K).Carrier) (cs : Nat → (polyRing K).Carrier),
      LinearIndep k es →
      p ≠ (polyRing K).zero →
      polyDeg K p ≤ degBound →
      B.smul p b0 = finSum B.add B.zero k (fun i => B.smul (cs i) (es i)) →
      ∃ es' : Nat → B.Carrier,
        LinearIndep k es' ∧
        InSpan k es' b0 ∧
        (∀ i < k, InSpan k es' (es i)) := by
  intro degBound
  induction degBound with
  | zero =>
    intro es b0 p cs hLI hp hdeg hrel
    let q : Nat → (polyRing K).Carrier := fun i => Classical.choose (poly_div_mod K (cs i) p hp)
    let r : Nat → (polyRing K).Carrier := fun i => Classical.choose (Classical.choose_spec (poly_div_mod K (cs i) p hp))
    have hqr : ∀ i, cs i = (polyRing K).add ((polyRing K).mul (q i) p) (r i) ∧
        (r i = (polyRing K).zero ∨ polyDeg K (r i) < polyDeg K p) :=
      fun i => Classical.choose_spec (Classical.choose_spec (poly_div_mod K (cs i) p hp))
    have hr0 : ∀ i, r i = (polyRing K).zero := fun i => by
      rcases (hqr i).2 with h0 | hlt
      · exact h0
      · omega
    let b1 := B.add b0 (B.neg (finSum B.add B.zero k (fun i => B.smul (q i) (es i))))
    have hb1_zero : B.smul p b1 = B.zero := by
      dsimp only [b1]
      rw [B.smul_add, rmod_smul_neg, hrel, finSum_smul_rmod]
      have heq : finSum B.add B.zero k (fun i => B.smul (cs i) (es i)) =
          finSum B.add B.zero k (fun i => B.smul p (B.smul (q i) (es i))) := by
        apply finSum_congr_rmod B k
        intro i _
        have hci := (hqr i).1
        rw [hr0 i, cring_add_zero, (polyRing K).mul_comm] at hci
        rw [hci, B.mul_smul]
      rw [heq, rmod_add_right_neg]
    have hb1 : b1 = B.zero := hTF p b1 hp hb1_zero
    have hb0 : b0 = finSum B.add B.zero k (fun i => B.smul (q i) (es i)) :=
      (rmod_sub_eq_zero_iff B b0 _).mp hb1
    exact ⟨es, hLI, ⟨q, hb0⟩, fun i hi => inSpan_gen k es i hi⟩
  | succ degBound ih =>
    intro es b0 p cs hLI hp hdeg hrel
    let q : Nat → (polyRing K).Carrier := fun i => Classical.choose (poly_div_mod K (cs i) p hp)
    let r : Nat → (polyRing K).Carrier := fun i => Classical.choose (Classical.choose_spec (poly_div_mod K (cs i) p hp))
    have hqr : ∀ i, cs i = (polyRing K).add ((polyRing K).mul (q i) p) (r i) ∧
        (r i = (polyRing K).zero ∨ polyDeg K (r i) < polyDeg K p) :=
      fun i => Classical.choose_spec (Classical.choose_spec (poly_div_mod K (cs i) p hp))
    let b1 := B.add b0 (B.neg (finSum B.add B.zero k (fun i => B.smul (q i) (es i))))
    have hb1_rel : B.smul p b1 = finSum B.add B.zero k (fun i => B.smul (r i) (es i)) := by
      dsimp only [b1]
      rw [B.smul_add, rmod_smul_neg, hrel, finSum_smul_rmod, ← finSum_neg_rmod, ← finSum_add_rmod]
      apply finSum_congr_rmod B k
      intro i _
      have hci := (hqr i).1
      rw [hci, B.add_smul, (polyRing K).mul_comm (q i) p, B.mul_smul,
          B.add_comm (B.smul p (B.smul (q i) (es i))), B.add_assoc,
          rmod_add_right_neg, rmod_add_zero]
    by_cases hall : ∀ i < k, r i = (polyRing K).zero
    · have hb1_zero : B.smul p b1 = B.zero := by
        rw [hb1_rel]
        exact finSum_zero_rmod B k _ (fun i hi => by rw [hall i hi, rmod_zero_smul])
      have hb1 : b1 = B.zero := hTF p b1 hp hb1_zero
      have hb0 : b0 = finSum B.add B.zero k (fun i => B.smul (q i) (es i)) :=
        (rmod_sub_eq_zero_iff B b0 _).mp hb1
      exact ⟨es, hLI, ⟨q, hb0⟩, fun i hi => inSpan_gen k es i hi⟩
    · have hex : ∃ j, j < k ∧ r j ≠ (polyRing K).zero := Classical.byContradiction (fun hno => by
        apply hall; intro i hi
        exact Classical.byContradiction (fun hne => hno ⟨i, hi, hne⟩))
      rcases hex with ⟨j, hj, hrj⟩
      have hdeg_rj : polyDeg K (r j) ≤ degBound := by
        rcases (hqr j).2 with h0 | hlt
        · exact False.elim (hrj h0)
        · omega
      let es_new : Nat → B.Carrier := fun i => if i = j then b1 else es i
      have hLI_new : LinearIndep k es_new := by
        intro ds hds
        have hmul : B.smul p (finSum B.add B.zero k (fun i => B.smul (ds i) (es_new i))) = B.zero := by
          rw [hds, rmod_smul_zero]
        rw [finSum_smul_rmod] at hmul
        have hexpand : finSum B.add B.zero k (fun i => B.smul p (B.smul (ds i) (es_new i))) =
            finSum B.add B.zero k (fun i =>
              B.smul (if i = j then (polyRing K).mul (ds j) (r j)
                      else (polyRing K).add ((polyRing K).mul p (ds i)) ((polyRing K).mul (ds j) (r i))) (es i)) := by
          have h1 : finSum B.add B.zero k (fun i => B.smul p (B.smul (ds i) (es_new i))) =
              B.add
                (finSum B.add B.zero k (fun i => if i = j then B.zero else B.smul ((polyRing K).mul p (ds i)) (es i)))
                (finSum B.add B.zero k (fun i => if i = j then B.smul p (B.smul (ds j) b1) else B.zero)) := by
            rw [← finSum_add_rmod]
            apply finSum_congr_rmod B k
            intro i _
            dsimp only [es_new]
            by_cases hij : i = j
            · subst hij; simp only [ite_true, B.zero_add]
            · simp only [hij, ite_false, rmod_add_zero, B.mul_smul]
          rw [h1]
          have h2 : finSum B.add B.zero k (fun i => if i = j then B.smul p (B.smul (ds j) b1) else B.zero) =
              finSum B.add B.zero k (fun i => B.smul ((polyRing K).mul (ds j) (r i)) (es i)) := by
            rw [finSum_single_rmod B k j hj _ (fun i _ hij => by simp [hij])]
            simp only [ite_true]
            rw [← B.mul_smul, (polyRing K).mul_comm p (ds j), B.mul_smul, hb1_rel, finSum_smul_rmod]
            apply finSum_congr_rmod B k
            intro i _
            rw [← B.mul_smul]
          rw [h2, ← finSum_add_rmod]
          apply finSum_congr_rmod B k
          intro i _
          by_cases hij : i = j
          · subst hij; simp only [ite_true, B.zero_add]
          · simp only [hij, ite_false, B.add_smul]
        rw [hexpand] at hmul
        have hcoeff_j := hLI _ hmul j hj
        simp only [ite_true] at hcoeff_j
        have hdj : ds j = (polyRing K).zero := by
          rcases poly_mul_eq_zero K hcoeff_j with h0 | h0
          · exact h0
          · exact False.elim (hrj h0)
        intro i hi
        by_cases hij : i = j
        · subst hij; exact hdj
        · have hci := hLI _ hmul i hi
          simp only [hij, ite_false, hdj, cring_zero_mul, cring_add_zero] at hci
          rcases poly_mul_eq_zero K hci with h0 | h0
          · exact False.elim (hp h0)
          · exact h0
      let cs_new : Nat → (polyRing K).Carrier :=
        fun i => if i = j then p else (polyRing K).neg (r i)
      have hrel_new : B.smul (r j) (es j) =
          finSum B.add B.zero k (fun i => B.smul (cs_new i) (es_new i)) := by
        have hsub : B.add (B.smul p b1) (B.neg (finSum B.add B.zero k (fun i => B.smul (r i) (es i)))) = B.zero := by
          rw [hb1_rel, rmod_add_right_neg]
        have hrhs : B.add (B.smul (r j) (es j))
            (B.neg (finSum B.add B.zero k (fun i => B.smul (cs_new i) (es_new i)))) = B.zero := by
          have h1 : finSum B.add B.zero k (fun i => B.smul (cs_new i) (es_new i)) =
              B.add
                (finSum B.add B.zero k (fun i => if i = j then B.smul p b1 else B.zero))
                (finSum B.add B.zero k (fun i => if i = j then B.zero else B.smul ((polyRing K).neg (r i)) (es i))) := by
            rw [← finSum_add_rmod]
            apply finSum_congr_rmod B k
            intro i _
            dsimp only [cs_new, es_new]
            by_cases hij : i = j
            · subst hij; simp only [ite_true, rmod_add_zero]
            · simp only [hij, ite_false, B.zero_add]
          rw [h1, finSum_single_rmod B k j hj _ (fun i _ hij => by simp [hij])]
          simp only [ite_true]
          have h2 : finSum B.add B.zero k (fun i => B.smul (r i) (es i)) =
              B.add (B.smul (r j) (es j))
                (finSum B.add B.zero k (fun i => if i = j then B.zero else B.smul (r i) (es i))) := by
            have h3 : B.smul (r j) (es j) =
                finSum B.add B.zero k (fun i => if i = j then B.smul (r i) (es i) else B.zero) := by
              rw [finSum_single_rmod B k j hj _ (fun i _ hij => by simp [hij])]
              simp only [ite_true]
            rw [h3, ← finSum_add_rmod]
            apply finSum_congr_rmod B k
            intro i _
            by_cases hij : i = j
            · subst hij; simp only [ite_true, rmod_add_zero]
            · simp only [hij, ite_false, B.zero_add]
          have hneg : finSum B.add B.zero k (fun i => if i = j then B.zero else B.smul ((polyRing K).neg (r i)) (es i)) =
              B.neg (finSum B.add B.zero k (fun i => if i = j then B.zero else B.smul (r i) (es i))) := by
            rw [← finSum_neg_rmod]
            apply finSum_congr_rmod B k
            intro i _
            by_cases hij : i = j
            · simp only [hij, ite_true, rmod_neg_zero]
            · simp only [hij, ite_false, rmod_neg_smul]
          rw [hneg, rmod_neg_add, rmod_neg_neg, B.add_comm (B.neg (B.smul p b1)), ← B.add_assoc,
              ← h2, ← hb1_rel, rmod_add_right_neg]
        exact (rmod_sub_eq_zero_iff B _ _).mp hrhs
      rcases ih es_new (es j) (r j) cs_new hLI_new hrj hdeg_rj hrel_new with ⟨es', hLI', hspan_ej, hspan_new⟩
      have hspan_es : ∀ i < k, InSpan k es' (es i) := by
        intro i hi
        by_cases hij : i = j
        · subst hij; exact hspan_ej
        · have h := hspan_new i hi
          dsimp only [es_new] at h
          simp only [hij, ite_false] at h
          exact h
      have hspan_b1 : InSpan k es' b1 := by
        have h := hspan_new j hj
        dsimp only [es_new] at h
        simp only [ite_true] at h
        exact h
      have hb0_eq : b0 = B.add b1 (finSum B.add B.zero k (fun i => B.smul (q i) (es i))) := by
        dsimp only [b1]
        rw [B.add_assoc, B.add_left_neg, rmod_add_zero]
      have hspan_b0 : InSpan k es' b0 := by
        rw [hb0_eq]
        exact inSpan_add hspan_b1 (inSpan_finSum _ (fun i hi => inSpan_smul (q i) (hspan_es i hi)))
      exact ⟨es', hLI', hspan_b0, hspan_es⟩

private lemma fg_torsionFree_free (K : FieldK) (B : RMod (polyRing K))
    (hTF : ∀ (p : (polyRing K).Carrier) (b : B.Carrier),
      p ≠ (polyRing K).zero → B.smul p b = B.zero → b = B.zero)
    (L : List B.Carrier) :
    ∃ (k : Nat) (es : Nat → B.Carrier),
      LinearIndep k es ∧ (∀ b ∈ L, InSpan k es b) := by
  induction L with
  | nil =>
    exact ⟨0, fun _ => B.zero, fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi), fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons b0 L' ih =>
    rcases ih with ⟨k, es, hLI, hSpan⟩
    by_cases hdep : ∃ (p : (polyRing K).Carrier) (cs : Nat → (polyRing K).Carrier),
        p ≠ (polyRing K).zero ∧ B.smul p b0 = finSum B.add B.zero k (fun i => B.smul (cs i) (es i))
    · rcases hdep with ⟨p, cs, hp, hrel⟩
      rcases replace_one_aux K B hTF k (polyDeg K p) es b0 p cs hLI hp (Nat.le_refl _) hrel with
        ⟨es', hLI', hspan_b0, hspan_es⟩
      refine ⟨k, es', hLI', fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hspan_b0
      · rcases hSpan b hb' with ⟨cs', rfl⟩
        exact inSpan_finSum _ (fun i hi => inSpan_smul (cs' i) (hspan_es i hi))
    · let es' : Nat → B.Carrier := fun i => if i < k then es i else b0
      have hLI' : LinearIndep (k + 1) es' := by
        intro ds hds
        simp only [finSum] at hds
        have hlt_k : ¬ k < k := Nat.lt_irrefl k
        dsimp only [es'] at hds
        simp only [hlt_k, ite_false] at hds
        have hsum_eq : finSum B.add B.zero k (fun i => B.smul (ds i) (if i < k then es i else b0)) =
            finSum B.add B.zero k (fun i => B.smul (ds i) (es i)) :=
          finSum_congr_rmod B k _ _ (fun i hi => by simp only [hi, ite_true])
        rw [hsum_eq] at hds
        have hdk : ds k = (polyRing K).zero := Classical.byContradiction (fun hne => by
          apply hdep
          refine ⟨ds k, fun i => (polyRing K).neg (ds i), hne, ?_⟩
          apply (rmod_sub_eq_zero_iff B _ _).mp
          rw [← finSum_neg_rmod]
          have h1 : finSum B.add B.zero k (fun i => B.neg (B.smul ((polyRing K).neg (ds i)) (es i))) =
              finSum B.add B.zero k (fun i => B.smul (ds i) (es i)) :=
            finSum_congr_rmod B k _ _ (fun i _ => by rw [rmod_neg_smul, rmod_neg_neg])
          rw [h1, B.add_comm]
          exact hds)
        rw [hdk, rmod_zero_smul, rmod_add_zero] at hds
        intro i hi
        by_cases hik : i < k
        · exact hLI ds hds i hik
        · have heq : i = k := by omega
          subst heq; exact hdk
      refine ⟨k + 1, es', hLI', fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · have h := inSpan_gen (k + 1) es' k (Nat.lt_succ_self k)
        dsimp only [es'] at h
        have hlt_k : ¬ k < k := Nat.lt_irrefl k
        simp only [hlt_k, ite_false] at h
        exact h
      · rcases hSpan b hb' with ⟨cs', rfl⟩
        refine ⟨fun i => if i < k then cs' i else (polyRing K).zero, ?_⟩
        simp only [finSum]
        have hlt_k : ¬ k < k := Nat.lt_irrefl k
        simp only [hlt_k, ite_false, rmod_zero_smul, rmod_add_zero]
        apply finSum_congr_rmod B k
        intro i hi
        dsimp only [es']
        simp only [hi, ite_true]

/-! ### Coordinate evaluation on `TensorRel` and flatness of torsion-free $k[t]$-modules -/

private noncomputable def coord {R : CRing} {B : RMod R} (k : Nat) (es : Nat → B.Carrier)
    (b : B.Carrier) (j : Nat) : R.Carrier :=
  if h : InSpan k es b then Classical.choose h j else R.zero

private lemma coord_unique {R : CRing} {B : RMod R} {k : Nat} {es : Nat → B.Carrier}
    (hLI : LinearIndep k es) {b : B.Carrier} (cs : Nat → R.Carrier)
    (hb : b = finSum B.add B.zero k (fun i => B.smul (cs i) (es i))) :
    ∀ j < k, coord k es b j = cs j := by
  have hsp : InSpan k es b := ⟨cs, hb⟩
  have hch : b = finSum B.add B.zero k (fun i => B.smul (Classical.choose hsp i) (es i)) :=
    Classical.choose_spec hsp
  have hdiff : finSum B.add B.zero k (fun i => B.smul (R.add (Classical.choose hsp i) (R.neg (cs i))) (es i)) = B.zero := by
    have h1 : finSum B.add B.zero k (fun i => B.smul (R.add (Classical.choose hsp i) (R.neg (cs i))) (es i)) =
        B.add (finSum B.add B.zero k (fun i => B.smul (Classical.choose hsp i) (es i)))
              (B.neg (finSum B.add B.zero k (fun i => B.smul (cs i) (es i)))) := by
      rw [← finSum_neg_rmod, ← finSum_add_rmod]
      apply finSum_congr_rmod B k
      intro i _
      rw [B.add_smul, rmod_neg_smul]
    rw [h1, ← hch, ← hb, rmod_add_right_neg]
  intro j hj
  have h0 := hLI _ hdiff j hj
  have heq := cring_sub_eq_zero R h0
  dsimp only [coord]
  simp only [hsp, dite_true]
  exact heq

private lemma coord_zero {R : CRing} {B : RMod R} {k : Nat} {es : Nat → B.Carrier}
    (hLI : LinearIndep k es) (j : Nat) (hj : j < k) :
    coord k es B.zero j = R.zero :=
  coord_unique hLI (fun _ => R.zero)
    (finSum_zero_rmod B k _ (fun i _ => rmod_zero_smul B (es i))).symm j hj

private lemma coord_add {R : CRing} {B : RMod R} {k : Nat} {es : Nat → B.Carrier}
    (hLI : LinearIndep k es) {b1 b2 : B.Carrier} (h1 : InSpan k es b1) (h2 : InSpan k es b2)
    (j : Nat) (hj : j < k) :
    coord k es (B.add b1 b2) j = R.add (coord k es b1 j) (coord k es b2 j) := by
  let c1 := Classical.choose h1
  let c2 := Classical.choose h2
  have hb1 : b1 = finSum B.add B.zero k (fun i => B.smul (c1 i) (es i)) := Classical.choose_spec h1
  have hb2 : b2 = finSum B.add B.zero k (fun i => B.smul (c2 i) (es i)) := Classical.choose_spec h2
  have hsum : B.add b1 b2 = finSum B.add B.zero k (fun i => B.smul (R.add (c1 i) (c2 i)) (es i)) := by
    calc B.add b1 b2
        = B.add (finSum B.add B.zero k (fun i => B.smul (c1 i) (es i)))
                (finSum B.add B.zero k (fun i => B.smul (c2 i) (es i))) := Eq.trans (congrArg (fun x => B.add x b2) hb1) (congrArg (B.add _) hb2)
      _ = finSum B.add B.zero k (fun i => B.add (B.smul (c1 i) (es i)) (B.smul (c2 i) (es i))) :=
          (finSum_add_rmod B k _ _).symm
      _ = finSum B.add B.zero k (fun i => B.smul (R.add (c1 i) (c2 i)) (es i)) :=
          finSum_congr_rmod B k _ _ (fun i _ => (B.add_smul _ _ _).symm)
  rw [coord_unique hLI _ hsum j hj]
  dsimp only [coord, c1, c2]
  rw [dif_pos h1, dif_pos h2]

private lemma coord_smul {R : CRing} {B : RMod R} {k : Nat} {es : Nat → B.Carrier}
    (hLI : LinearIndep k es) (r : R.Carrier) {b : B.Carrier} (hb : InSpan k es b)
    (j : Nat) (hj : j < k) :
    coord k es (B.smul r b) j = R.mul r (coord k es b j) := by
  let cb := Classical.choose hb
  have hb_eq : b = finSum B.add B.zero k (fun i => B.smul (cb i) (es i)) := Classical.choose_spec hb
  have hsm : B.smul r b = finSum B.add B.zero k (fun i => B.smul (R.mul r (cb i)) (es i)) := by
    calc B.smul r b
        = B.smul r (finSum B.add B.zero k (fun i => B.smul (cb i) (es i))) := congrArg (B.smul r) hb_eq
      _ = finSum B.add B.zero k (fun i => B.smul r (B.smul (cb i) (es i))) := finSum_smul_rmod B r k _
      _ = finSum B.add B.zero k (fun i => B.smul (R.mul r (cb i)) (es i)) :=
          finSum_congr_rmod B k _ _ (fun i _ => (B.mul_smul _ _ _).symm)
  rw [coord_unique hLI _ hsm j hj]
  dsimp only [coord, cb]
  rw [dif_pos hb]

private noncomputable def evalCoord {R : CRing} (M B : RMod R) (k : Nat) (es : Nat → B.Carrier)
    (j : Nat) (l : List (M.Carrier × B.Carrier)) : M.Carrier :=
  l.foldl (fun acc p => M.add acc (M.smul (coord k es p.2 j) p.1)) M.zero

private lemma evalCoord_append {R : CRing} (M B : RMod R) (k : Nat) (es : Nat → B.Carrier)
    (j : Nat) (l1 l2 : List (M.Carrier × B.Carrier)) :
    evalCoord M B k es j (l1 ++ l2) =
      M.add (evalCoord M B k es j l1) (evalCoord M B k es j l2) := by
  let step : M.Carrier → (M.Carrier × B.Carrier) → M.Carrier :=
    fun acc p => M.add acc (M.smul (coord k es p.2 j) p.1)
  have hshift : ∀ (l : List (M.Carrier × B.Carrier)) (init : M.Carrier),
      l.foldl step init = M.add init (l.foldl step M.zero) := by
    intro l
    induction l with
    | nil => intro init; simp only [List.foldl_nil]; exact (rmod_add_zero M init).symm
    | cons p t ih =>
      intro init; simp only [List.foldl_cons]
      rw [ih, ih (step M.zero p)]
      dsimp only [step]
      rw [M.zero_add, M.add_assoc]
  change (l1 ++ l2).foldl step M.zero = M.add (l1.foldl step M.zero) (l2.foldl step M.zero)
  rw [List.foldl_append, hshift l2]

private lemma tensorRel_coord_eq {R : CRing} {M B : RMod R}
    {l1 l2 : List (M.Carrier × B.Carrier)} (h : TensorRel R M B l1 l2) :
    ∃ S : List B.Carrier,
      ∀ (k : Nat) (es : Nat → B.Carrier),
        LinearIndep k es →
        (∀ b ∈ S, InSpan k es b) →
        ∀ j < k, evalCoord M B k es j l1 = evalCoord M B k es j l2 := by
  induction h with
  | refl _ => exact ⟨[], fun _ _ _ _ _ _ => rfl⟩
  | symm _ ih =>
    rcases ih with ⟨S, hS⟩
    exact ⟨S, fun k es hLI hSp j hj => (hS k es hLI hSp j hj).symm⟩
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨S1, hS1⟩
    rcases ih2 with ⟨S2, hS2⟩
    refine ⟨S1 ++ S2, fun k es hLI hSp j hj => ?_⟩
    exact (hS1 k es hLI (fun b hb => hSp b (List.mem_append_left S2 hb)) j hj).trans
          (hS2 k es hLI (fun b hb => hSp b (List.mem_append_right S1 hb)) j hj)
  | app _ _ ih1 ih2 =>
    rcases ih1 with ⟨S1, hS1⟩
    rcases ih2 with ⟨S2, hS2⟩
    refine ⟨S1 ++ S2, fun k es hLI hSp j hj => ?_⟩
    rw [evalCoord_append, evalCoord_append,
        hS1 k es hLI (fun b hb => hSp b (List.mem_append_left S2 hb)) j hj,
        hS2 k es hLI (fun b hb => hSp b (List.mem_append_right S1 hb)) j hj]
  | swap a b =>
    refine ⟨[], fun k es _ _ j _ => ?_⟩
    simp only [evalCoord, List.foldl_cons, List.foldl_nil, M.zero_add]
    exact M.add_comm _ _
  | add_left m1 m2 n =>
    refine ⟨[], fun k es _ _ j _ => ?_⟩
    simp only [evalCoord, List.foldl_cons, List.foldl_nil, M.zero_add]
    exact M.smul_add _ _ _
  | add_right m n1 n2 =>
    refine ⟨[n1, n2], fun k es hLI hSp j hj => ?_⟩
    simp only [evalCoord, List.foldl_cons, List.foldl_nil, M.zero_add]
    have h1 : InSpan k es n1 := hSp n1 (by simp)
    have h2 : InSpan k es n2 := hSp n2 (by simp)
    rw [coord_add hLI h1 h2 j hj, M.add_smul]
  | smul_mid r m n =>
    refine ⟨[n], fun k es hLI hSp j hj => ?_⟩
    simp only [evalCoord, List.foldl_cons, List.foldl_nil, M.zero_add]
    have hn : InSpan k es n := hSp n (by simp)
    rw [coord_smul hLI r hn j hj, ← M.mul_smul, R.mul_comm]
  | zero_left n =>
    refine ⟨[], fun k es _ _ j _ => ?_⟩
    simp only [evalCoord, List.foldl_cons, List.foldl_nil, M.zero_add]
    exact rmod_smul_zero M _
  | zero_right m =>
    refine ⟨[], fun k es hLI _ j hj => ?_⟩
    simp only [evalCoord, List.foldl_cons, List.foldl_nil, M.zero_add]
    rw [coord_zero hLI j hj, rmod_zero_smul]

private lemma evalCoord_map_hom {R : CRing} {M1 M2 B : RMod R} (f : RModHom M1 M2)
    (k : Nat) (es : Nat → B.Carrier) (j : Nat) (l : List (M1.Carrier × B.Carrier)) :
    evalCoord M2 B k es j (l.map (fun p => (f.toFun p.1, p.2))) =
      f.toFun (evalCoord M1 B k es j l) := by
  induction l with
  | nil => simp only [List.map_nil, evalCoord, List.foldl_nil, rmodHom_map_zero]
  | cons p t ih =>
    have hcons : (p :: t) = [p] ++ t := rfl
    rw [hcons, List.map_append, evalCoord_append, evalCoord_append, f.map_add, ih]
    apply congrArg (fun u => M2.add u _)
    simp only [List.map_cons, List.map_nil, evalCoord, List.foldl_cons, List.foldl_nil,
               M1.zero_add, M2.zero_add, f.map_smul]

private lemma tensor_eq_finSum_coord {R : CRing} {M B : RMod R}
    (k : Nat) (es : Nat → B.Carrier)
    (l : List (M.Carrier × B.Carrier)) (hSp : ∀ p ∈ l, InSpan k es p.2) :
    (Quot.mk (TensorRel R M B) l : TensorProd R M B) =
      finSum (tensorMod R M B).add (tensorMod R M B).zero k
        (fun j => tmk (evalCoord M B k es j l) (es j)) := by
  induction l with
  | nil =>
    symm
    exact finSum_zero_rmod (tensorMod R M B) k _ (fun j _ => by
      simp only [evalCoord, List.foldl_nil]
      exact tensor_zero_left (es j))
  | cons p t ih =>
    have hcons : (p :: t) = [p] ++ t := rfl
    have h1 : (Quot.mk (TensorRel R M B) (p :: t) : TensorProd R M B) =
        (tensorMod R M B).add (tmk p.1 p.2) (Quot.mk (TensorRel R M B) t) := rfl
    rw [h1, ih (fun q hq => hSp q (List.mem_cons_of_mem p hq))]
    have hp : InSpan k es p.2 := hSp p (List.mem_cons_self ..)
    have hp_eq : p.2 = finSum B.add B.zero k (fun j => B.smul (coord k es p.2 j) (es j)) := by
      let cp := Classical.choose hp
      have hch : p.2 = finSum B.add B.zero k (fun j => B.smul (cp j) (es j)) := Classical.choose_spec hp
      calc p.2 = finSum B.add B.zero k (fun j => B.smul (cp j) (es j)) := hch
        _ = finSum B.add B.zero k (fun j => B.smul (coord k es p.2 j) (es j)) :=
            finSum_congr_rmod B k _ _ (fun j _ => by dsimp only [coord, cp]; rw [dif_pos hp])
    have htmk_expand : ∀ (m : Nat) (v : Nat → B.Carrier),
        tmk (R := R) (M := M) (N := B) p.1 (finSum B.add B.zero m v) =
        finSum (tensorMod R M B).add (tensorMod R M B).zero m (fun j => tmk p.1 (v j)) := by
      intro m v
      induction m with
      | zero => exact tensor_zero_right p.1
      | succ m ihm => simp only [finSum]; rw [tensor_add_right, ihm]
    have hp_tmk : tmk (R := R) (M := M) (N := B) p.1 p.2 =
        finSum (tensorMod R M B).add (tensorMod R M B).zero k
          (fun j => (tmk (M.smul (coord k es p.2 j) p.1) (es j) : (tensorMod R M B).Carrier)) := by
      have h_a : tmk (R := R) (M := M) (N := B) p.1 p.2 =
          tmk p.1 (finSum B.add B.zero k (fun j => B.smul (coord k es p.2 j) (es j))) :=
        congrArg (tmk p.1) hp_eq
      rw [h_a, htmk_expand k _]
      apply finSum_congr_rmod (tensorMod R M B) k
      intro j _
      exact (tensor_smul_mid (coord k es p.2 j) p.1 (es j)).symm
    rw [hp_tmk]
    have hadd_f : (tensorMod R M B).add
        (finSum (tensorMod R M B).add (tensorMod R M B).zero k
          (fun j => (tmk (M.smul (coord k es p.2 j) p.1) (es j) : (tensorMod R M B).Carrier)))
        (finSum (tensorMod R M B).add (tensorMod R M B).zero k
          (fun j => (tmk (evalCoord M B k es j t) (es j) : (tensorMod R M B).Carrier))) =
        finSum (tensorMod R M B).add (tensorMod R M B).zero k
          (fun j => (tensorMod R M B).add
            (tmk (M.smul (coord k es p.2 j) p.1) (es j))
            (tmk (evalCoord M B k es j t) (es j))) :=
      (finSum_add_rmod (tensorMod R M B) k _ _).symm
    rw [hadd_f]
    apply finSum_congr_rmod (tensorMod R M B) k
    intro j _
    rw [← tensor_add_left]
    apply congrArg (fun u => tmk u (es j))
    rw [hcons, evalCoord_append]
    simp only [evalCoord, List.foldl_cons, List.foldl_nil, M.zero_add]

private lemma torsionFree_isFlat (K : FieldK) (B : RMod (polyRing K))
    (hTF : ∀ (p : (polyRing K).Carrier) (b : B.Carrier),
      p ≠ (polyRing K).zero → B.smul p b = B.zero → b = B.zero) :
    IsFlatOver B := by
  intro M1 M2 f hf u v huv
  let T1 := tensorMod (polyRing K) M1 B
  let T2 := tensorMod (polyRing K) M2 B
  let F := tensorMap f (rModHomId B)
  have hsub : F.toFun (T1.add u (T1.neg v)) = T2.zero := by
    rw [F.map_add, rmodHom_map_neg, huv, rmod_add_right_neg]
  suffices hzero : T1.add u (T1.neg v) = T1.zero by
    exact (rmod_sub_eq_zero_iff T1 u v).mp hzero
  generalize hw : T1.add u (T1.neg v) = w at hsub ⊢
  clear hw huv u v
  induction w using Quot.ind with | _ l =>
  have hrel : TensorRel (polyRing K) M2 B (l.map (fun p => (f.toFun p.1, p.2))) [] :=
    quot_exact_of_equiv ⟨TensorRel.refl, TensorRel.symm, TensorRel.trans⟩ hsub
  rcases tensorRel_coord_eq hrel with ⟨S, hS⟩
  rcases fg_torsionFree_free K B hTF (S ++ l.map Prod.snd) with ⟨k, es, hLI, hSp⟩
  have hSpS : ∀ b ∈ S, InSpan k es b := fun b hb => hSp b (List.mem_append_left _ hb)
  have hSpl : ∀ p ∈ l, InSpan k es p.2 := fun p hp => hSp p.2 (List.mem_append_right S (List.mem_map.mpr ⟨p, hp, rfl⟩))
  rw [tensor_eq_finSum_coord k es l hSpl]
  apply finSum_zero_rmod T1 k
  intro j hj
  have hev := hS k es hLI hSpS j hj
  rw [evalCoord_map_hom] at hev
  have hev0 : f.toFun (evalCoord M1 B k es j l) = f.toFun M1.zero := by
    rw [hev, rmodHom_map_zero]; rfl
  have hm0 : evalCoord M1 B k es j l = M1.zero := hf _ _ hev0
  rw [hm0]
  exact tensor_zero_left (es j)

private lemma part1b_flatness (K : FieldK) :
    IsFlatOver (ringAsMod (polyToPowerSeries K)) ∧
    IsFlatOver (ringAsMod (polyToLaurentSeries K)) :=
  ⟨torsionFree_isFlat K (ringAsMod (polyToPowerSeries K)) (ps_torsionFree K),
   torsionFree_isFlat K (ringAsMod (polyToLaurentSeries K)) (ls_torsionFree K)⟩

end Flatness

/-! ## Section 5: Part 1(c) — Base-changed excision sequence for every $k[t]$-module $M$ -/

section ModExcision

open Classical

private def listSum {α : Type} {R : CRing} (M : RMod R) : List α → (α → M.Carrier) → M.Carrier
  | [], _ => M.zero
  | a :: t, f => M.add (f a) (listSum M t f)

private lemma listSum_zero {α : Type} {R : CRing} (M : RMod R) (L : List α) (f : α → M.Carrier)
    (hf : ∀ a ∈ L, f a = M.zero) : listSum M L f = M.zero := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [listSum]
    rw [hf a (List.mem_cons_self ..), M.zero_add, ih (fun b hb => hf b (List.mem_cons_of_mem a hb))]

private lemma listSum_congr {α : Type} {R : CRing} (M : RMod R) (L : List α) (f g : α → M.Carrier)
    (hfg : ∀ a ∈ L, f a = g a) : listSum M L f = listSum M L g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [listSum]
    rw [hfg a (List.mem_cons_self ..), ih (fun b hb => hfg b (List.mem_cons_of_mem a hb))]

private lemma listSum_add {α : Type} {R : CRing} (M : RMod R) (L : List α) (f g : α → M.Carrier) :
    listSum M L (fun a => M.add (f a) (g a)) = M.add (listSum M L f) (listSum M L g) := by
  induction L with
  | nil => exact (M.zero_add M.zero).symm
  | cons a t ih =>
    simp only [listSum, ih]
    rw [M.add_assoc, M.add_assoc, ← M.add_assoc (g a) (listSum M t f),
        M.add_comm (g a) (listSum M t f), M.add_assoc, ← M.add_assoc]

private lemma listSum_smul {α : Type} {R : CRing} (M : RMod R) (r : R.Carrier) (L : List α) (f : α → M.Carrier) :
    M.smul r (listSum M L f) = listSum M L (fun a => M.smul r (f a)) := by
  induction L with
  | nil => exact rmod_smul_zero M r
  | cons a t ih => simp only [listSum, M.smul_add, ih]

private def listNodup {α : Type} : List α → Prop
  | [] => True
  | a :: t => a ∉ t ∧ listNodup t

private noncomputable def dedup {α : Type} : List α → List α
  | [] => []
  | a :: t => if a ∈ t then dedup t else a :: dedup t

private lemma mem_dedup {α : Type} (L : List α) (x : α) : x ∈ dedup L ↔ x ∈ L := by
  induction L with
  | nil => simp [dedup]
  | cons a t ih =>
    simp only [dedup]
    by_cases ha : a ∈ t
    · rw [if_pos ha, ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem a hx
      · intro hx; rcases List.mem_cons.mp hx with rfl | ht
        · exact ha
        · exact ht
    · rw [if_neg ha]
      simp only [List.mem_cons, ih]

private lemma nodup_dedup {α : Type} (L : List α) : listNodup (dedup L) := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    simp only [dedup]
    by_cases ha : a ∈ t
    · rw [if_pos ha]; exact ih
    · rw [if_neg ha]
      exact ⟨fun h => ha ((mem_dedup t a).mp h), ih⟩

private noncomputable def eraseOne {α : Type} (x : α) : List α → List α
  | [] => []
  | a :: t => if a = x then t else a :: eraseOne x t

private lemma mem_eraseOne_of_ne {α : Type} {x y : α} {L : List α} (hy : y ∈ L) (hne : y ≠ x) :
    y ∈ eraseOne x L := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hy)
  | cons a t ih =>
    simp only [eraseOne]
    by_cases hax : a = x
    · rw [if_pos hax]
      rcases List.mem_cons.mp hy with rfl | ht
      · exact False.elim (hne hax)
      · exact ht
    · rw [if_neg hax]
      rcases List.mem_cons.mp hy with rfl | ht
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (ih ht)

private lemma mem_of_mem_eraseOne {α : Type} {x y : α} {L : List α} (hy : y ∈ eraseOne x L) :
    y ∈ L := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hy)
  | cons a t ih =>
    simp only [eraseOne] at hy
    by_cases hax : a = x
    · rw [if_pos hax] at hy
      exact List.mem_cons_of_mem a hy
    · rw [if_neg hax] at hy
      rcases List.mem_cons.mp hy with rfl | ht
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (ih ht)

private lemma nodup_eraseOne {α : Type} (x : α) (L : List α) (hL : listNodup L) :
    listNodup (eraseOne x L) := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    simp only [eraseOne]
    by_cases hax : a = x
    · rw [if_pos hax]; exact hL.2
    · rw [if_neg hax]
      exact ⟨fun h => hL.1 (mem_of_mem_eraseOne h), ih hL.2⟩

private lemma listSum_eraseOne {α : Type} {R : CRing} (M : RMod R) (x : α) (L : List α)
    (hx : x ∈ L) (f : α → M.Carrier) :
    listSum M L f = M.add (f x) (listSum M (eraseOne x L) f) := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons a t ih =>
    simp only [listSum, eraseOne]
    by_cases hax : a = x
    · subst hax; rw [if_pos rfl]
    · rw [if_neg hax]
      rcases List.mem_cons.mp hx with rfl | ht
      · exact False.elim (hax rfl)
      · rw [ih ht, listSum, ← M.add_assoc, M.add_comm (f a) (f x), M.add_assoc]

private lemma listSum_eq_of_supp {α : Type} {R : CRing} (M : RMod R)
    (L1 L2 : List α) (f : α → M.Carrier)
    (h1 : listNodup L1) (h2 : listNodup L2)
    (hs1 : ∀ a, f a ≠ M.zero → a ∈ L1)
    (hs2 : ∀ a, f a ≠ M.zero → a ∈ L2) :
    listSum M L1 f = listSum M L2 f := by
  induction L1 generalizing L2 f with
  | nil =>
    simp only [listSum]
    symm
    exact listSum_zero M L2 f (fun a _ => Classical.byContradiction (fun hne => List.not_mem_nil (hs1 a hne)))
  | cons a t ih =>
    simp only [listSum]
    by_cases hfa : f a = M.zero
    · rw [hfa, M.zero_add]
      apply ih L2 f h1.2 h2
      · intro b hfb
        rcases List.mem_cons.mp (hs1 b hfb) with rfl | ht
        · exact False.elim (hfb hfa)
        · exact ht
      · exact hs2
    · have ha2 : a ∈ L2 := hs2 a hfa
      rw [listSum_eraseOne M a L2 ha2 f]
      apply congrArg (M.add (f a))
      let f' : α → M.Carrier := fun b => if b = a then M.zero else f b
      have ht_eq : listSum M t f = listSum M t f' :=
        listSum_congr M t f f' (fun b hb => by
          have hba : b ≠ a := fun h => h1.1 (h ▸ hb)
          dsimp only [f']; rw [if_neg hba])
      have he_eq : listSum M (eraseOne a L2) f = listSum M (eraseOne a L2) f' :=
        listSum_congr M (eraseOne a L2) f f' (fun b hb => by
          have hba : b ≠ a := by
            intro h; subst h
            have : ∀ L, listNodup L → b ∉ eraseOne b L := by
              intro L hL
              induction L with
              | nil => exact List.not_mem_nil
              | cons c u ihu =>
                simp only [eraseOne]
                by_cases hcb : c = b
                · subst hcb; rw [if_pos rfl]; exact hL.1
                · rw [if_neg hcb]
                  intro hmem
                  rcases List.mem_cons.mp hmem with rfl | hu
                  · exact hcb rfl
                  · exact ihu hL.2 hu
            exact this L2 h2 hb
          dsimp only [f']; rw [if_neg hba])
      rw [ht_eq, he_eq]
      apply ih (eraseOne a L2) f' h1.2 (nodup_eraseOne a L2 h2)
      · intro b hfb
        dsimp only [f'] at hfb
        by_cases hba : b = a
        · rw [if_pos hba] at hfb; exact False.elim (hfb rfl)
        · rw [if_neg hba] at hfb
          rcases List.mem_cons.mp (hs1 b hfb) with rfl | ht
          · exact False.elim (hba rfl)
          · exact ht
      · intro b hfb
        dsimp only [f'] at hfb
        by_cases hba : b = a
        · rw [if_pos hba] at hfb; exact False.elim (hfb rfl)
        · rw [if_neg hba] at hfb
          exact mem_eraseOne_of_ne (hs2 b hfb) hba

/-! ### Free module on a type $\alpha$ and natural isomorphism $F(\alpha) \otimes_R A \cong \operatorname{FinSupp}(\alpha, A)$ -/

private abbrev finSuppMod {R : CRing} (α : Type) (A : RMod R) : RMod R where
  Carrier := { g : α → A.Carrier // ∃ L : List α, ∀ a, g a ≠ A.zero → a ∈ L }
  zero := ⟨fun _ => A.zero, ⟨[], fun _ h => False.elim (h rfl)⟩⟩
  add := fun g1 g2 => ⟨fun a => A.add (g1.1 a) (g2.1 a), by
    rcases g1.2 with ⟨L1, h1⟩
    rcases g2.2 with ⟨L2, h2⟩
    refine ⟨L1 ++ L2, fun a ha => ?_⟩
    by_cases h1a : g1.1 a = A.zero
    · have h2a : g2.1 a ≠ A.zero := by
        intro h; apply ha; dsimp only; rw [h1a, h, A.zero_add]
      exact List.mem_append_right L1 (h2 a h2a)
    · exact List.mem_append_left L2 (h1 a h1a)⟩
  neg := fun g => ⟨fun a => A.neg (g.1 a), by
    rcases g.2 with ⟨L, hL⟩
    refine ⟨L, fun a ha => hL a (fun h0 => ha (by dsimp only; rw [h0, rmod_neg_zero]))⟩⟩
  smul := fun r g => ⟨fun a => A.smul r (g.1 a), by
    rcases g.2 with ⟨L, hL⟩
    refine ⟨L, fun a ha => hL a (fun h0 => ha (by dsimp only; rw [h0, rmod_smul_zero]))⟩⟩
  add_assoc := fun a b c => Subtype.ext (funext fun x => A.add_assoc (a.1 x) (b.1 x) (c.1 x))
  zero_add := fun a => Subtype.ext (funext fun x => A.zero_add (a.1 x))
  add_comm := fun a b => Subtype.ext (funext fun x => A.add_comm (a.1 x) (b.1 x))
  add_left_neg := fun a => Subtype.ext (funext fun x => A.add_left_neg (a.1 x))
  one_smul := fun a => Subtype.ext (funext fun x => A.one_smul (a.1 x))
  mul_smul := fun r s a => Subtype.ext (funext fun x => A.mul_smul r s (a.1 x))
  smul_add := fun r a b => Subtype.ext (funext fun x => A.smul_add r (a.1 x) (b.1 x))
  add_smul := fun r s a => Subtype.ext (funext fun x => A.add_smul r s (a.1 x))

private abbrev ringSelfMod (R : CRing) : RMod R where
  Carrier := R.Carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_comm := R.add_comm
  add_left_neg := R.add_left_neg
  one_smul := R.one_mul
  mul_smul := R.mul_assoc
  smul_add := R.left_distrib
  add_smul := fun r s a => cring_right_distrib R r s a

private abbrev freeMod (R : CRing) (α : Type) : RMod R :=
  finSuppMod α (ringSelfMod R)

private noncomputable def freeSingle (R : CRing) {α : Type} (x : α) : (freeMod R α).Carrier :=
  ⟨fun a => if a = x then R.one else R.zero,
   ⟨[x], fun a ha => by
     by_cases h : a = x
     · subst h; exact List.mem_cons_self ..
     · dsimp only at ha; rw [if_neg h] at ha; exact False.elim (ha rfl)⟩⟩

private noncomputable def freeEval {R : CRing} {α : Type} (M : RMod R) (f : α → M.Carrier) :
    RModHom (freeMod R α) M where
  toFun := fun g => listSum M (dedup (Classical.choose g.2)) (fun a => M.smul (g.1 a) (f a))
  map_add := fun g1 g2 => by
    let L := dedup (Classical.choose g1.2 ++ Classical.choose g2.2)
    have hnod : listNodup L := nodup_dedup _
    have h1 : listSum M (dedup (Classical.choose g1.2)) (fun a => M.smul (g1.1 a) (f a)) =
        listSum M L (fun a => M.smul (g1.1 a) (f a)) :=
      listSum_eq_of_supp M _ L _ (nodup_dedup _) hnod
        (fun a ha => (mem_dedup _ a).mpr (Classical.choose_spec g1.2 a (fun h0 => ha (by rw [h0, rmod_zero_smul]))))
        (fun a ha => (mem_dedup _ a).mpr (List.mem_append_left _ (Classical.choose_spec g1.2 a (fun h0 => ha (by rw [h0, rmod_zero_smul])))))
    have h2 : listSum M (dedup (Classical.choose g2.2)) (fun a => M.smul (g2.1 a) (f a)) =
        listSum M L (fun a => M.smul (g2.1 a) (f a)) :=
      listSum_eq_of_supp M _ L _ (nodup_dedup _) hnod
        (fun a ha => (mem_dedup _ a).mpr (Classical.choose_spec g2.2 a (fun h0 => ha (by rw [h0, rmod_zero_smul]))))
        (fun a ha => (mem_dedup _ a).mpr (List.mem_append_right _ (Classical.choose_spec g2.2 a (fun h0 => ha (by rw [h0, rmod_zero_smul])))))
    have h12 : listSum M (dedup (Classical.choose ((freeMod R α).add g1 g2).2))
          (fun a => M.smul (((freeMod R α).add g1 g2).1 a) (f a)) =
        listSum M L (fun a => M.smul (((freeMod R α).add g1 g2).1 a) (f a)) :=
      listSum_eq_of_supp M _ L _ (nodup_dedup _) hnod
        (fun a ha => (mem_dedup _ a).mpr (Classical.choose_spec ((freeMod R α).add g1 g2).2 a (fun h0 => ha (by rw [h0, rmod_zero_smul]))))
        (fun a ha => (mem_dedup _ a).mpr (by
          by_cases h1a : g1.1 a = R.zero
          · have h2a : g2.1 a ≠ R.zero := by
              intro h; apply ha; change M.smul (R.add (g1.1 a) (g2.1 a)) (f a) = M.zero
              rw [h1a, h, R.zero_add, rmod_zero_smul]
            exact List.mem_append_right _ (Classical.choose_spec g2.2 a h2a)
          · exact List.mem_append_left _ (Classical.choose_spec g1.2 a h1a)))
    rw [h1, h2, h12, ← listSum_add]
    apply listSum_congr M L
    intro a _; exact M.add_smul (g1.1 a) (g2.1 a) (f a)
  map_smul := fun r g => by
    let L := dedup (Classical.choose g.2)
    have hnod : listNodup L := nodup_dedup _
    have hs : listSum M (dedup (Classical.choose ((freeMod R α).smul r g).2))
          (fun a => M.smul (((freeMod R α).smul r g).1 a) (f a)) =
        listSum M L (fun a => M.smul (((freeMod R α).smul r g).1 a) (f a)) :=
      listSum_eq_of_supp M _ L _ (nodup_dedup _) hnod
        (fun a ha => (mem_dedup _ a).mpr (Classical.choose_spec ((freeMod R α).smul r g).2 a (fun h0 => ha (by rw [h0, rmod_zero_smul]))))
        (fun a ha => (mem_dedup _ a).mpr (Classical.choose_spec g.2 a (fun h0 => ha (by
          change M.smul (R.mul r (g.1 a)) (f a) = M.zero
          rw [h0, cring_mul_zero, rmod_zero_smul]))))
    rw [hs, listSum_smul]
    apply listSum_congr M L
    intro a _; exact M.mul_smul r (g.1 a) (f a)

private lemma freeEval_single {R : CRing} {α : Type} (M : RMod R) (f : α → M.Carrier) (x : α) :
    (freeEval M f).toFun (freeSingle R x) = f x := by
  have hnod : listNodup ([x] : List α) := ⟨List.not_mem_nil, trivial⟩
  have h := listSum_eq_of_supp M (dedup (Classical.choose (freeSingle R x).2)) [x]
    (fun a => M.smul ((freeSingle R x).1 a) (f a)) (nodup_dedup _) hnod
    (fun a ha => (mem_dedup _ a).mpr (Classical.choose_spec (freeSingle R x).2 a (fun h0 => ha (by rw [h0, rmod_zero_smul]))))
    (fun a ha => by
      dsimp only [freeSingle] at ha
      by_cases hax : a = x
      · subst hax; exact List.mem_cons_self ..
      · rw [if_neg hax, rmod_zero_smul] at ha; exact False.elim (ha rfl))
  change listSum M (dedup (Classical.choose (freeSingle R x).2)) (fun a => M.smul ((freeSingle R x).1 a) (f a)) = f x
  rw [h]
  simp only [listSum, freeSingle, rmod_add_zero]; rw [if_pos trivial, M.one_smul]

private lemma freeMod_eq_listSum {R : CRing} {α : Type} (g : (freeMod R α).Carrier) :
    g = listSum (freeMod R α) (dedup (Classical.choose g.2)) (fun a => (freeMod R α).smul (g.1 a) (freeSingle R a)) := by
  apply Subtype.ext; funext x
  have hval : ∀ (L : List α) (h : α → (freeMod R α).Carrier),
      (listSum (freeMod R α) L h).1 x = listSum (ringSelfMod R) L (fun a => (h a).1 x) := by
    intro L h
    induction L with
    | nil => rfl
    | cons a t ih => change R.add ((h a).1 x) ((listSum (freeMod R α) t h).1 x) = _; rw [ih]; rfl
  rw [hval]
  by_cases hgx : g.1 x = R.zero
  · rw [hgx]; symm
    apply listSum_zero (ringSelfMod R)
    intro a _
    change R.mul (g.1 a) (if x = a then R.one else R.zero) = R.zero
    by_cases hxa : x = a
    · subst hxa; rw [hgx, cring_zero_mul]
    · rw [if_neg hxa, cring_mul_zero]
  · have hxL : x ∈ dedup (Classical.choose g.2) := (mem_dedup _ x).mpr (Classical.choose_spec g.2 x hgx)
    rw [listSum_eraseOne (ringSelfMod R) x _ hxL]
    have hfirst : R.mul (g.1 x) (if x = x then R.one else R.zero) = g.1 x := by
      rw [if_pos rfl, cring_mul_one]
    have hrest : listSum (ringSelfMod R) (eraseOne x (dedup (Classical.choose g.2)))
        (fun a => ((freeMod R α).smul (g.1 a) (freeSingle R a)).1 x) = R.zero := by
      apply listSum_zero (ringSelfMod R)
      intro a ha
      have hxa : x ≠ a := by
        intro h; subst h
        have hnot : ∀ L, listNodup L → x ∉ eraseOne x L := by
          intro L hL
          induction L with
          | nil => exact List.not_mem_nil
          | cons c u ihu =>
            simp only [eraseOne]
            by_cases hcx : c = x
            · subst hcx; rw [if_pos rfl]; exact hL.1
            · rw [if_neg hcx]
              intro hmem
              rcases List.mem_cons.mp hmem with rfl | hu
              · exact hcx rfl
              · exact ihu hL.2 hu
        exact hnot _ (nodup_dedup _) ha
      change R.mul (g.1 a) (if x = a then R.one else R.zero) = R.zero
      rw [if_neg hxa, cring_mul_zero]
    change g.1 x = R.add (R.mul (g.1 x) (if x = x then R.one else R.zero)) _
    rw [hfirst, hrest, cring_add_zero]

private noncomputable def freeTensorToFinSupp {R : CRing} (α : Type) (A : RMod R) :
    RModHom (tensorMod R (freeMod R α) A) (finSuppMod α A) :=
  tensorLift (R := R) (M := freeMod R α) (N := A) (P := finSuppMod α A)
    (fun g a => ⟨fun x => A.smul (g.1 x) a, by
      rcases g.2 with ⟨L, hL⟩
      exact ⟨L, fun x hx => hL x (fun h0 => hx (by dsimp only; rw [h0, rmod_zero_smul]))⟩⟩)
    (fun g1 g2 a => Subtype.ext (funext fun x => A.add_smul (g1.1 x) (g2.1 x) a))
    (fun g a1 a2 => Subtype.ext (funext fun x => A.smul_add (g.1 x) a1 a2))
    (fun r g a => Subtype.ext (funext fun x => by
      change A.smul (R.mul r (g.1 x)) a = A.smul r (A.smul (g.1 x) a)
      rw [A.mul_smul]))
    (fun r g a => Subtype.ext (funext fun x => by
      change A.smul (g.1 x) (A.smul r a) = A.smul r (A.smul (g.1 x) a)
      rw [← A.mul_smul, R.mul_comm, A.mul_smul]))

private noncomputable def finSuppToFreeTensor {R : CRing} (α : Type) (A : RMod R)
    (h : (finSuppMod α A).Carrier) : TensorProd R (freeMod R α) A :=
  listSum (tensorMod R (freeMod R α) A) (dedup (Classical.choose h.2))
    (fun a => tmk (freeSingle R a) (h.1 a))

private lemma freeTensor_left_inv {R : CRing} (α : Type) (A : RMod R)
    (z : TensorProd R (freeMod R α) A) :
    finSuppToFreeTensor α A ((freeTensorToFinSupp α A).toFun z) = z := by
  have hadd : ∀ h1 h2 : (finSuppMod α A).Carrier,
      finSuppToFreeTensor α A ((finSuppMod α A).add h1 h2) =
      (tensorMod R (freeMod R α) A).add (finSuppToFreeTensor α A h1) (finSuppToFreeTensor α A h2) := by
    intro h1 h2
    let T := tensorMod R (freeMod R α) A
    let L := dedup (Classical.choose h1.2 ++ Classical.choose h2.2)
    have hnod : listNodup L := nodup_dedup _
    have e1 : finSuppToFreeTensor α A h1 = listSum T L (fun a => tmk (freeSingle R a) (h1.1 a)) :=
      listSum_eq_of_supp T _ L _ (nodup_dedup _) hnod
        (fun a ha => (mem_dedup _ a).mpr (Classical.choose_spec h1.2 a (fun h0 => ha (by rw [h0]; exact tensor_zero_right _))))
        (fun a ha => (mem_dedup _ a).mpr (List.mem_append_left _ (Classical.choose_spec h1.2 a (fun h0 => ha (by rw [h0]; exact tensor_zero_right _)))))
    have e2 : finSuppToFreeTensor α A h2 = listSum T L (fun a => tmk (freeSingle R a) (h2.1 a)) :=
      listSum_eq_of_supp T _ L _ (nodup_dedup _) hnod
        (fun a ha => (mem_dedup _ a).mpr (Classical.choose_spec h2.2 a (fun h0 => ha (by rw [h0]; exact tensor_zero_right _))))
        (fun a ha => (mem_dedup _ a).mpr (List.mem_append_right _ (Classical.choose_spec h2.2 a (fun h0 => ha (by rw [h0]; exact tensor_zero_right _)))))
    have e12 : finSuppToFreeTensor α A ((finSuppMod α A).add h1 h2) =
        listSum T L (fun a => tmk (freeSingle R a) (((finSuppMod α A).add h1 h2).1 a)) :=
      listSum_eq_of_supp T _ L _ (nodup_dedup _) hnod
        (fun a ha => (mem_dedup _ a).mpr (Classical.choose_spec ((finSuppMod α A).add h1 h2).2 a (fun h0 => ha (by rw [h0]; exact tensor_zero_right _))))
        (fun a ha => (mem_dedup _ a).mpr (by
          by_cases h1a : h1.1 a = A.zero
          · have h2a : h2.1 a ≠ A.zero := by
              intro h; apply ha; change tmk (freeSingle R a) (A.add (h1.1 a) (h2.1 a)) = T.zero
              rw [h1a, h, A.zero_add]; exact tensor_zero_right _
            exact List.mem_append_right _ (Classical.choose_spec h2.2 a h2a)
          · exact List.mem_append_left _ (Classical.choose_spec h1.2 a h1a)))
    rw [e1, e2, e12]
    have hsa := (listSum_add T L (fun a => (tmk (freeSingle R a) (h1.1 a) : T.Carrier)) (fun a => (tmk (freeSingle R a) (h2.1 a) : T.Carrier))).symm
    rw [hsa]
    apply listSum_congr T L
    intro a _; exact tensor_add_right (freeSingle R a) (h1.1 a) (h2.1 a)
  revert z
  refine tensor_ind ?_ ?_ ?_
  · rw [rmodHom_map_zero]
    apply listSum_zero (tensorMod R (freeMod R α) A)
    intro a _; exact tensor_zero_right (freeSingle R a)
  · intro g a
    let T := tensorMod R (freeMod R α) A
    let h := (freeTensorToFinSupp α A).toFun (tmk g a)
    have hval : ∀ x, h.1 x = A.smul (g.1 x) a := fun x => by
      change A.add A.zero (A.smul (g.1 x) a) = _; exact A.zero_add _
    have hL : finSuppToFreeTensor α A h =
        listSum T (dedup (Classical.choose g.2)) (fun x => tmk (freeSingle R x) (h.1 x)) :=
      listSum_eq_of_supp T _ _ _ (nodup_dedup _) (nodup_dedup _)
        (fun x hx => (mem_dedup _ x).mpr (Classical.choose_spec h.2 x (fun h0 => hx (by rw [h0]; exact tensor_zero_right _))))
        (fun x hx => (mem_dedup _ x).mpr (Classical.choose_spec g.2 x (fun h0 => hx (by
          rw [hval x, h0, rmod_zero_smul]; exact tensor_zero_right _))))
    rw [hL]
    have hstep : listSum T (dedup (Classical.choose g.2)) (fun x => tmk (freeSingle R x) (h.1 x)) =
        listSum T (dedup (Classical.choose g.2)) (fun x => tmk ((freeMod R α).smul (g.1 x) (freeSingle R x)) a) := by
      apply listSum_congr T _
      intro x _
      rw [hval x]
      exact (tensor_smul_mid (g.1 x) (freeSingle R x) a).symm
    rw [hstep]
    have htmk_sum : ∀ (L : List α) (v : α → (freeMod R α).Carrier),
        listSum T L (fun x => tmk (v x) a) = tmk (listSum (freeMod R α) L v) a := by
      intro L v
      induction L with
      | nil => exact (tensor_zero_left a).symm
      | cons x t iht => simp only [listSum, iht]; exact (tensor_add_left (v x) (listSum (freeMod R α) t v) a).symm
    rw [htmk_sum, ← freeMod_eq_listSum g]
  · intro x y ihx ihy
    change finSuppToFreeTensor α A ((freeTensorToFinSupp α A).toFun ((tensorMod R (freeMod R α) A).add x y)) = _
    have hma := (freeTensorToFinSupp α A).map_add x y
    rw [hma, hadd, ihx, ihy]

private lemma freeTensor_right_inv {R : CRing} (α : Type) (A : RMod R)
    (h : (finSuppMod α A).Carrier) :
    (freeTensorToFinSupp α A).toFun (finSuppToFreeTensor α A h) = h := by
  have hmap : ∀ (L : List α) (v : α → TensorProd R (freeMod R α) A),
      (freeTensorToFinSupp α A).toFun (listSum (tensorMod R (freeMod R α) A) L v) =
      listSum (finSuppMod α A) L (fun a => (freeTensorToFinSupp α A).toFun (v a)) := by
    intro L v
    induction L with
    | nil => exact rmodHom_map_zero _
    | cons a t ih => simp only [listSum]; have hma := (freeTensorToFinSupp α A).map_add (v a) (listSum (tensorMod R (freeMod R α) A) t v); rw [hma, ih]
  dsimp only [finSuppToFreeTensor]
  rw [hmap]
  apply Subtype.ext; funext x
  have hval : ∀ (L : List α) (u : α → (finSuppMod α A).Carrier),
      (listSum (finSuppMod α A) L u).1 x = listSum A L (fun a => (u a).1 x) := by
    intro L u
    induction L with
    | nil => rfl
    | cons a t ih => change A.add ((u a).1 x) ((listSum (finSuppMod α A) t u).1 x) = _; rw [ih]; rfl
  rw [hval]
  have hterm : ∀ a, ((freeTensorToFinSupp α A).toFun (tmk (freeSingle R a) (h.1 a))).1 x =
      if x = a then h.1 a else A.zero := by
    intro a
    change A.add A.zero (A.smul (if x = a then R.one else R.zero) (h.1 a)) = _
    rw [A.zero_add]
    by_cases hxa : x = a
    · rw [if_pos hxa, if_pos hxa, A.one_smul]
    · rw [if_neg hxa, if_neg hxa, rmod_zero_smul]
  rw [listSum_congr A _ _ _ (fun a _ => hterm a)]
  by_cases hhx : h.1 x = A.zero
  · rw [hhx]
    apply listSum_zero A
    intro a _
    by_cases hxa : x = a
    · subst hxa; rw [if_pos rfl, hhx]
    · rw [if_neg hxa]
  · have hxL : x ∈ dedup (Classical.choose h.2) := (mem_dedup _ x).mpr (Classical.choose_spec h.2 x hhx)
    rw [listSum_eraseOne A x _ hxL, if_pos rfl]
    have hrest : listSum A (eraseOne x (dedup (Classical.choose h.2))) (fun a => if x = a then h.1 a else A.zero) = A.zero := by
      apply listSum_zero A
      intro a ha
      have hxa : x ≠ a := by
        intro heq; subst heq
        have hnot : ∀ L, listNodup L → x ∉ eraseOne x L := by
          intro L hL
          induction L with
          | nil => exact List.not_mem_nil
          | cons c u ihu =>
            simp only [eraseOne]
            by_cases hcx : c = x
            · subst hcx; rw [if_pos rfl]; exact hL.1
            · rw [if_neg hcx]
              intro hmem
              rcases List.mem_cons.mp hmem with rfl | hu
              · exact hcx rfl
              · exact ihu hL.2 hu
        exact hnot _ (nodup_dedup _) ha
      rw [if_neg hxa]
    rw [hrest, rmod_add_zero]

/-! ### Exactness of the excision sequence for free $k[t]$-modules -/

private lemma free_excision (K : FieldK) (α : Type) :
    let F := freeMod (polyRing K) α
    (∀ x1 x2 : F.Carrier, iotaFor K F x1 = iotaFor K F x2 → iotaLoc K F x1 = iotaLoc K F x2 → x1 = x2) ∧
    (∀ (u : (baseChange (polyToPowerSeries K) F).Carrier) (v : (baseChange (polyToLaurentPoly K) F).Carrier),
      (jFor K F).toFun u = (jLoc K F).toFun v ↔ ∃ x : F.Carrier, iotaFor K F x = u ∧ iotaLoc K F x = v) ∧
    (∀ w : (baseChange (polyToLaurentSeries K) F).Carrier,
      ∃ (u : (baseChange (polyToPowerSeries K) F).Carrier) (v : (baseChange (polyToLaurentPoly K) F).Carrier),
        (baseChange (polyToLaurentSeries K) F).add ((jFor K F).toFun u)
          ((baseChange (polyToLaurentSeries K) F).neg ((jLoc K F).toFun v)) = w) := by
  intro F
  rcases part1a_ring_excision K with ⟨h1a_inj, h1a_mid, h1a_surj⟩
  let φA := freeTensorToFinSupp α (ringAsMod (polyToPowerSeries K))
  let φB := freeTensorToFinSupp α (ringAsMod (polyToLaurentPoly K))
  let φC := freeTensorToFinSupp α (ringAsMod (polyToLaurentSeries K))
  have hφA_iota : ∀ (x : F.Carrier) (a : α), (φA.toFun (iotaFor K F x)).1 a = (polyToPowerSeries K).toFun (x.1 a) := by
    intro x a
    change (powerSeriesRing K).add (powerSeriesRing K).zero
      ((powerSeriesRing K).mul ((polyToPowerSeries K).toFun (x.1 a)) (powerSeriesRing K).one) = _
    rw [(powerSeriesRing K).zero_add, cring_mul_one]
  have hφB_iota : ∀ (x : F.Carrier) (a : α), (φB.toFun (iotaLoc K F x)).1 a = (polyToLaurentPoly K).toFun (x.1 a) := by
    intro x a
    change (laurentPolyRing K).add (laurentPolyRing K).zero
      ((laurentPolyRing K).mul ((polyToLaurentPoly K).toFun (x.1 a)) (laurentPolyRing K).one) = _
    rw [(laurentPolyRing K).zero_add, cring_mul_one]
  have hφC_jFor : ∀ (u : (baseChange (polyToPowerSeries K) F).Carrier) (a : α),
      (φC.toFun ((jFor K F).toFun u)).1 a = (powerSeriesToLaurentSeries K).toFun ((φA.toFun u).1 a) := by
    refine tensor_ind ?_ ?_ ?_
    · intro a
      change (φC.toFun ((jFor K F).toFun (baseChange (polyToPowerSeries K) F).zero)).1 a =
        (powerSeriesToLaurentSeries K).toFun ((φA.toFun (tensorMod (polyRing K) F (ringAsMod (polyToPowerSeries K))).zero).1 a)
      rw [rmodHom_map_zero (jFor K F), rmodHom_map_zero φA]
      dsimp only [baseChange]
      rw [rmodHom_map_zero φC]
      exact ((powerSeriesToLaurentSeries K).map_zero).symm
    · intro g f a
      change (laurentSeriesRing K).add (laurentSeriesRing K).zero
          ((laurentSeriesRing K).mul ((polyToLaurentSeries K).toFun (g.1 a)) ((powerSeriesToLaurentSeries K).toFun f)) =
        (powerSeriesToLaurentSeries K).toFun ((powerSeriesRing K).add (powerSeriesRing K).zero
          ((powerSeriesRing K).mul ((polyToPowerSeries K).toFun (g.1 a)) f))
      rw [(laurentSeriesRing K).zero_add, (powerSeriesRing K).zero_add, (powerSeriesToLaurentSeries K).map_mul]
      rfl
    · intro u1 u2 ih1 ih2 a
      have h1 := (jFor K F).map_add u1 u2
      have h2 := φA.map_add u1 u2
      change (φC.toFun ((jFor K F).toFun ((baseChange (polyToPowerSeries K) F).add u1 u2))).1 a =
        (powerSeriesToLaurentSeries K).toFun ((φA.toFun ((tensorMod (polyRing K) F (ringAsMod (polyToPowerSeries K))).add u1 u2)).1 a)
      rw [h1, h2]; dsimp only [baseChange]; rw [φC.map_add]
      change (laurentSeriesRing K).add ((φC.toFun ((jFor K F).toFun u1)).1 a) ((φC.toFun ((jFor K F).toFun u2)).1 a) =
        (powerSeriesToLaurentSeries K).toFun ((powerSeriesRing K).add ((φA.toFun u1).1 a) ((φA.toFun u2).1 a))
      rw [ih1 a, ih2 a, (powerSeriesToLaurentSeries K).map_add]
  have hφC_jLoc : ∀ (v : (baseChange (polyToLaurentPoly K) F).Carrier) (a : α),
      (φC.toFun ((jLoc K F).toFun v)).1 a = (laurentPolyToLaurentSeries K).toFun ((φB.toFun v).1 a) := by
    refine tensor_ind ?_ ?_ ?_
    · intro a
      change (φC.toFun ((jLoc K F).toFun (baseChange (polyToLaurentPoly K) F).zero)).1 a =
        (laurentPolyToLaurentSeries K).toFun ((φB.toFun (tensorMod (polyRing K) F (ringAsMod (polyToLaurentPoly K))).zero).1 a)
      rw [rmodHom_map_zero (jLoc K F), rmodHom_map_zero φB]
      dsimp only [baseChange]
      rw [rmodHom_map_zero φC]
      exact ((laurentPolyToLaurentSeries K).map_zero).symm
    · intro g f a
      change (laurentSeriesRing K).add (laurentSeriesRing K).zero
          ((laurentSeriesRing K).mul ((polyToLaurentSeries K).toFun (g.1 a)) ((laurentPolyToLaurentSeries K).toFun f)) =
        (laurentPolyToLaurentSeries K).toFun ((laurentPolyRing K).add (laurentPolyRing K).zero
          ((laurentPolyRing K).mul ((polyToLaurentPoly K).toFun (g.1 a)) f))
      rw [(laurentSeriesRing K).zero_add, (laurentPolyRing K).zero_add, (laurentPolyToLaurentSeries K).map_mul]
      rfl
    · intro v1 v2 ih1 ih2 a
      have h1 := (jLoc K F).map_add v1 v2
      have h2 := φB.map_add v1 v2
      change (φC.toFun ((jLoc K F).toFun ((baseChange (polyToLaurentPoly K) F).add v1 v2))).1 a =
        (laurentPolyToLaurentSeries K).toFun ((φB.toFun ((tensorMod (polyRing K) F (ringAsMod (polyToLaurentPoly K))).add v1 v2)).1 a)
      rw [h1, h2]; dsimp only [baseChange]; rw [φC.map_add]
      change (laurentSeriesRing K).add ((φC.toFun ((jLoc K F).toFun v1)).1 a) ((φC.toFun ((jLoc K F).toFun v2)).1 a) =
        (laurentPolyToLaurentSeries K).toFun ((laurentPolyRing K).add ((φB.toFun v1).1 a) ((φB.toFun v2).1 a))
      rw [ih1 a, ih2 a, (laurentPolyToLaurentSeries K).map_add]
  refine ⟨?_, ?_, ?_⟩
  · intro x1 x2 hfor hloc
    apply Subtype.ext; funext a
    have h1 : (polyToPowerSeries K).toFun (x1.1 a) = (polyToPowerSeries K).toFun (x2.1 a) := by
      rw [← hφA_iota, ← hφA_iota, hfor]
    have h2 : (polyToLaurentPoly K).toFun (x1.1 a) = (polyToLaurentPoly K).toFun (x2.1 a) := by
      rw [← hφB_iota, ← hφB_iota, hloc]
    exact h1a_inj _ _ h1 h2
  · intro u v
    constructor
    · intro huv
      have hpt : ∀ a, ∃ p : (polyRing K).Carrier,
          (polyToPowerSeries K).toFun p = (φA.toFun u).1 a ∧
          (polyToLaurentPoly K).toFun p = (φB.toFun v).1 a := by
        intro a
        apply (h1a_mid ((φA.toFun u).1 a) ((φB.toFun v).1 a)).mp
        rw [← hφC_jFor u a, ← hφC_jLoc v a, huv]
      let p : α → (polyRing K).Carrier := fun a => Classical.choose (hpt a)
      have hp_spec : ∀ a, (polyToPowerSeries K).toFun (p a) = (φA.toFun u).1 a ∧
          (polyToLaurentPoly K).toFun (p a) = (φB.toFun v).1 a :=
        fun a => Classical.choose_spec (hpt a)
      have hp_supp : ∃ L : List α, ∀ a, p a ≠ (polyRing K).zero → a ∈ L := by
        rcases (φA.toFun u).2 with ⟨Lu, hLu⟩
        refine ⟨Lu, fun a ha => hLu a (fun h0 => ha ?_)⟩
        apply Subtype.ext
        change (polyToPowerSeries K).toFun (p a) = (powerSeriesRing K).zero
        rw [(hp_spec a).1, h0]
      let x : F.Carrier := ⟨p, hp_supp⟩
      refine ⟨x, ?_, ?_⟩
      · rw [← freeTensor_left_inv α (ringAsMod (polyToPowerSeries K)) (iotaFor K F x),
            ← freeTensor_left_inv α (ringAsMod (polyToPowerSeries K)) u]
        apply congrArg (finSuppToFreeTensor α (ringAsMod (polyToPowerSeries K)))
        apply Subtype.ext; funext a
        rw [hφA_iota x a]; exact (hp_spec a).1
      · rw [← freeTensor_left_inv α (ringAsMod (polyToLaurentPoly K)) (iotaLoc K F x),
            ← freeTensor_left_inv α (ringAsMod (polyToLaurentPoly K)) v]
        apply congrArg (finSuppToFreeTensor α (ringAsMod (polyToLaurentPoly K)))
        apply Subtype.ext; funext a
        rw [hφB_iota x a]; exact (hp_spec a).2
    · rintro ⟨x, rfl, rfl⟩
      rw [← freeTensor_left_inv α (ringAsMod (polyToLaurentSeries K)) ((jFor K F).toFun (iotaFor K F x)),
          ← freeTensor_left_inv α (ringAsMod (polyToLaurentSeries K)) ((jLoc K F).toFun (iotaLoc K F x))]
      apply congrArg (finSuppToFreeTensor α (ringAsMod (polyToLaurentSeries K)))
      apply Subtype.ext; funext a
      rw [hφC_jFor, hφC_jLoc, hφA_iota, hφB_iota]; rfl
  · intro w
    rcases (φC.toFun w).2 with ⟨Lw, hLw⟩
    let uf : α → (powerSeriesRing K).Carrier := fun a =>
      if (φC.toFun w).1 a = (laurentSeriesRing K).zero then (powerSeriesRing K).zero
      else Classical.choose (h1a_surj ((φC.toFun w).1 a))
    let vf : α → (laurentPolyRing K).Carrier := fun a =>
      if (φC.toFun w).1 a = (laurentSeriesRing K).zero then (laurentPolyRing K).zero
      else Classical.choose (Classical.choose_spec (h1a_surj ((φC.toFun w).1 a)))
    have huf_supp : ∃ L : List α, ∀ a, uf a ≠ (powerSeriesRing K).zero → a ∈ L :=
      ⟨Lw, fun a ha => hLw a (fun h0 => ha (by dsimp only [uf]; rw [if_pos h0]))⟩
    have hvf_supp : ∃ L : List α, ∀ a, vf a ≠ (laurentPolyRing K).zero → a ∈ L :=
      ⟨Lw, fun a ha => hLw a (fun h0 => ha (by dsimp only [vf]; rw [if_pos h0]))⟩
    let u := finSuppToFreeTensor α (ringAsMod (polyToPowerSeries K)) ⟨uf, huf_supp⟩
    let v := finSuppToFreeTensor α (ringAsMod (polyToLaurentPoly K)) ⟨vf, hvf_supp⟩
    refine ⟨u, v, ?_⟩
    rw [← freeTensor_left_inv α (ringAsMod (polyToLaurentSeries K))
          ((baseChange (polyToLaurentSeries K) F).add ((jFor K F).toFun u)
            ((baseChange (polyToLaurentSeries K) F).neg ((jLoc K F).toFun v))),
        ← freeTensor_left_inv α (ringAsMod (polyToLaurentSeries K)) w]
    apply congrArg (finSuppToFreeTensor α (ringAsMod (polyToLaurentSeries K)))
    apply Subtype.ext; funext a
    have haddC := φC.map_add ((jFor K F).toFun u) ((tensorMod (polyRing K) F (ringAsMod (polyToLaurentSeries K))).neg ((jLoc K F).toFun v))
    have hnegC := rmodHom_map_neg φC ((jLoc K F).toFun v)
    change (φC.toFun ((tensorMod (polyRing K) F (ringAsMod (polyToLaurentSeries K))).add ((jFor K F).toFun u) ((tensorMod (polyRing K) F (ringAsMod (polyToLaurentSeries K))).neg ((jLoc K F).toFun v)))).1 a = (φC.toFun w).1 a
    rw [haddC, hnegC]
    change (laurentSeriesRing K).add ((φC.toFun ((jFor K F).toFun u)).1 a)
      ((laurentSeriesRing K).neg ((φC.toFun ((jLoc K F).toFun v)).1 a)) = (φC.toFun w).1 a
    rw [hφC_jFor u a, hφC_jLoc v a]
    have hu_eq : (φA.toFun u).1 a = uf a :=
      congrFun (congrArg Subtype.val (freeTensor_right_inv α (ringAsMod (polyToPowerSeries K)) ⟨uf, huf_supp⟩)) a
    have hv_eq : (φB.toFun v).1 a = vf a :=
      congrFun (congrArg Subtype.val (freeTensor_right_inv α (ringAsMod (polyToLaurentPoly K)) ⟨vf, hvf_supp⟩)) a
    rw [hu_eq, hv_eq]
    dsimp only [uf, vf]
    by_cases hw0 : (φC.toFun w).1 a = (laurentSeriesRing K).zero
    · rw [if_pos hw0, if_pos hw0, (powerSeriesToLaurentSeries K).map_zero,
          (laurentPolyToLaurentSeries K).map_zero, cring_neg_zero, (laurentSeriesRing K).zero_add, hw0]
    · rw [if_neg hw0, if_neg hw0]
      exact Classical.choose_spec (Classical.choose_spec (h1a_surj ((φC.toFun w).1 a)))

/-! ### Right-exactness of `TensorProd` and Snake Lemma for `part1c_mod_excision` -/

private lemma tensor_surj_left {R : CRing} {F M A : RMod R} (π : RModHom F M)
    (hsurj : ∀ m : M.Carrier, ∃ x : F.Carrier, π.toFun x = m) :
    ∀ u : TensorProd R M A, ∃ u' : TensorProd R F A, (tensorMap π (rModHomId A)).toFun u' = u := by
  refine tensor_ind ?_ ?_ ?_
  · exact ⟨(tensorMod R F A).zero, rmodHom_map_zero _⟩
  · intro m a
    rcases hsurj m with ⟨x, hx⟩
    exact ⟨tmk x a, by change tmk (π.toFun x) a = tmk m a; rw [hx]⟩
  · intro u1 u2 ih1 ih2
    rcases ih1 with ⟨v1, hv1⟩
    rcases ih2 with ⟨v2, hv2⟩
    exact ⟨(tensorMod R F A).add v1 v2, by have h := (tensorMap π (rModHomId A)).map_add v1 v2; rw [h, hv1, hv2]⟩

private lemma tensor_ker_left {R : CRing} {K_M F M A : RMod R}
    (ι : RModHom K_M F) (π : RModHom F M)
    (hsurj : ∀ m : M.Carrier, ∃ x : F.Carrier, π.toFun x = m)
    (hker : ∀ x : F.Carrier, π.toFun x = M.zero → ∃ k : K_M.Carrier, ι.toFun k = x)
    (u : TensorProd R F A)
    (hu : (tensorMap π (rModHomId A)).toFun u = (tensorMod R M A).zero) :
    ∃ z : TensorProd R K_M A, (tensorMap ι (rModHomId A)).toFun z = u := by
  let TFA := tensorMod R F A
  let TKA := tensorMod R K_M A
  let I := tensorMap ι (rModHomId A)
  let SubRel : TFA.Carrier → TFA.Carrier → Prop :=
    fun x y => ∃ z : TKA.Carrier, TFA.add x (TFA.neg y) = I.toFun z
  have hEq : Equivalence SubRel :=
    ⟨fun x => ⟨TKA.zero, by rw [rmod_add_right_neg, rmodHom_map_zero]⟩,
     fun {x y} hxy => by
       rcases hxy with ⟨z, hz⟩
       refine ⟨TKA.neg z, ?_⟩
       rw [rmodHom_map_neg, ← hz, rmod_neg_add, rmod_neg_neg, TFA.add_comm],
     fun {x y w} hxy hyw => by
       rcases hxy with ⟨z1, hz1⟩
       rcases hyw with ⟨z2, hz2⟩
       refine ⟨TKA.add z1 z2, ?_⟩
       rw [I.map_add, ← hz1, ← hz2]
       calc TFA.add x (TFA.neg w)
           = TFA.add x (TFA.add TFA.zero (TFA.neg w)) := by rw [TFA.zero_add]
         _ = TFA.add x (TFA.add (TFA.add (TFA.neg y) y) (TFA.neg w)) := by rw [TFA.add_left_neg]
         _ = TFA.add (TFA.add x (TFA.neg y)) (TFA.add y (TFA.neg w)) := by
             rw [TFA.add_assoc, TFA.add_assoc, ← TFA.add_assoc (TFA.neg y)]⟩
  have hSubAdd : ∀ {x1 x2 y1 y2}, SubRel x1 x2 → SubRel y1 y2 →
      SubRel (TFA.add x1 y1) (TFA.add x2 y2) := by
    rintro x1 x2 y1 y2 ⟨z1, hz1⟩ ⟨z2, hz2⟩
    refine ⟨TKA.add z1 z2, ?_⟩
    rw [I.map_add, ← hz1, ← hz2, rmod_neg_add, TFA.add_assoc, TFA.add_assoc,
        ← TFA.add_assoc y1 (TFA.neg x2), TFA.add_comm y1 (TFA.neg x2), TFA.add_assoc, ← TFA.add_assoc]
  let tmkF : F.Carrier → A.Carrier → TFA.Carrier := tmk
  have hSubTmk : ∀ (x1 x2 : F.Carrier) (a : A.Carrier), π.toFun x1 = π.toFun x2 →
      SubRel (tmkF x1 a) (tmkF x2 a) := by
    intro x1 x2 a hpx
    have h0 : π.toFun (F.add x1 (F.neg x2)) = M.zero := by
      rw [π.map_add, rmodHom_map_neg, hpx, rmod_add_right_neg]
    rcases hker _ h0 with ⟨k, hk⟩
    refine ⟨tmk k a, ?_⟩
    have hneg : TFA.neg (tmkF x2 a) = tmkF (F.neg x2) a := by
      apply rmod_add_left_cancel TFA (x := tmkF x2 a)
      rw [rmod_add_right_neg TFA (tmkF x2 a)]
      change TFA.zero = (tensorMod R F A).add (tmk x2 a) (tmk (F.neg x2) a)
      rw [← tensor_add_left, rmod_add_right_neg, tensor_zero_left]
    rw [hneg]
    change (tensorMod R F A).add (tmk x1 a) (tmk (F.neg x2) a) = _
    rw [← tensor_add_left, ← hk]; rfl
  let sec : M.Carrier → F.Carrier := fun m => Classical.choose (hsurj m)
  have hsec : ∀ m, π.toFun (sec m) = m := fun m => Classical.choose_spec (hsurj m)
  let evalL : List (M.Carrier × A.Carrier) → TFA.Carrier :=
    fun l => listSum TFA l (fun p => tmkF (sec p.1) p.2)
  have heval_app : ∀ l1 l2, evalL (l1 ++ l2) = TFA.add (evalL l1) (evalL l2) := by
    intro l1 l2
    induction l1 with
    | nil => simp only [List.nil_append, evalL, listSum, TFA.zero_add]
    | cons p t ih =>
      simp only [List.cons_append, evalL, listSum, ih]
      exact (TFA.add_assoc _ _ _).symm
  let ψ : TensorProd R M A → Quot SubRel :=
    Quot.lift (fun l => Quot.mk SubRel (evalL l)) (fun l1 l2 h => by
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | app _ _ ih1 ih2 =>
        rename_i l1a l2a r1a r2a _ _
        rw [heval_app l1a r1a, heval_app l2a r2a]
        exact Quot.sound (hSubAdd (quot_exact_of_equiv hEq ih1) (quot_exact_of_equiv hEq ih2))
      | swap a b =>
        dsimp only [evalL, listSum]
        rw [rmod_add_zero TFA, rmod_add_zero TFA, TFA.add_comm]
      | add_left m1 m2 a =>
        dsimp only [evalL, listSum]
        rw [rmod_add_zero TFA, rmod_add_zero TFA]
        have hl : TFA.add (tmkF (sec m1) a) (tmkF (sec m2) a) = tmkF (F.add (sec m1) (sec m2)) a :=
          (tensor_add_left (sec m1) (sec m2) a).symm
        rw [hl]
        apply Quot.sound
        apply hSubTmk
        rw [π.map_add, hsec, hsec, hsec]
      | add_right m a1 a2 =>
        dsimp only [evalL, listSum]
        rw [rmod_add_zero TFA, rmod_add_zero TFA]
        exact congrArg (Quot.mk SubRel) (tensor_add_right (sec m) a1 a2)
      | smul_mid r m a =>
        dsimp only [evalL, listSum]
        rw [rmod_add_zero TFA, rmod_add_zero TFA]
        have hs : tmkF (sec m) (A.smul r a) = tmkF (F.smul r (sec m)) a :=
          (tensor_smul_mid r (sec m) a).symm
        rw [hs]
        apply Quot.sound
        apply hSubTmk
        rw [π.map_smul, hsec, hsec]
      | zero_left a =>
        dsimp only [evalL, listSum]
        rw [rmod_add_zero TFA]
        have h0 := hSubTmk (sec M.zero) F.zero a (by rw [hsec, rmodHom_map_zero])
        have hz : tmkF F.zero a = TFA.zero := tensor_zero_left a
        rw [hz] at h0
        exact Quot.sound h0
      | zero_right m =>
        dsimp only [evalL, listSum]
        rw [rmod_add_zero TFA]
        exact congrArg (Quot.mk SubRel) (tensor_zero_right (sec m)))
  let qAdd : Quot SubRel → Quot SubRel → Quot SubRel :=
    Quot.lift (fun a => Quot.lift (fun b => Quot.mk SubRel (TFA.add a b))
        (fun b1 b2 hb => Quot.sound (hSubAdd (hEq.refl a) hb)))
      (fun a1 a2 ha => funext fun q => by induction q using Quot.ind with | _ b => exact Quot.sound (hSubAdd ha (hEq.refl b)))
  have hψ_add : ∀ x y : TensorProd R M A,
      ψ ((tensorMod R M A).add x y) = qAdd (ψ x) (ψ y) := by
    intro x y
    induction x using Quot.ind with | _ l1 =>
    induction y using Quot.ind with | _ l2 =>
    change Quot.mk SubRel (evalL (l1 ++ l2)) = Quot.mk SubRel (TFA.add (evalL l1) (evalL l2))
    rw [heval_app]
  have hψ_comp : ∀ v : TFA.Carrier, ψ ((tensorMap π (rModHomId A)).toFun v) = Quot.mk SubRel v := by
    refine tensor_ind ?_ ?_ ?_
    · rw [rmodHom_map_zero]; rfl
    · intro x a
      change Quot.mk SubRel (TFA.add (tmkF (sec (π.toFun x)) a) TFA.zero) = Quot.mk SubRel (tmkF x a)
      rw [rmod_add_zero TFA]
      exact Quot.sound (hSubTmk (sec (π.toFun x)) x a (hsec (π.toFun x)))
    · intro v1 v2 ih1 ih2
      have hma := (tensorMap π (rModHomId A)).map_add v1 v2
      have hadd := hψ_add ((tensorMap π (rModHomId A)).toFun v1) ((tensorMap π (rModHomId A)).toFun v2)
      rw [hma, hadd, ih1, ih2]
  let uF : TFA.Carrier := u
  have hq : Quot.mk SubRel uF = Quot.mk SubRel TFA.zero := by
    rw [← hψ_comp uF, hu]; rfl
  rcases quot_exact_of_equiv hEq hq with ⟨z, hz⟩
  rw [rmod_neg_zero TFA, rmod_add_zero TFA] at hz
  exact ⟨z, hz.symm⟩

private def kerSubMod {R : CRing} {F M : RMod R} (π : RModHom F M) : RMod R where
  Carrier := { x : F.Carrier // π.toFun x = M.zero }
  zero := ⟨F.zero, rmodHom_map_zero π⟩
  add := fun x y => ⟨F.add x.1 y.1, by rw [π.map_add, x.2, y.2, M.zero_add]⟩
  neg := fun x => ⟨F.neg x.1, by rw [rmodHom_map_neg, x.2, rmod_neg_zero]⟩
  smul := fun r x => ⟨F.smul r x.1, by rw [π.map_smul, x.2, rmod_smul_zero]⟩
  add_assoc := fun a b c => Subtype.ext (F.add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (F.zero_add a.1)
  add_comm := fun a b => Subtype.ext (F.add_comm a.1 b.1)
  add_left_neg := fun a => Subtype.ext (F.add_left_neg a.1)
  one_smul := fun a => Subtype.ext (F.one_smul a.1)
  mul_smul := fun r s a => Subtype.ext (F.mul_smul r s a.1)
  smul_add := fun r a b => Subtype.ext (F.smul_add r a.1 b.1)
  add_smul := fun r s a => Subtype.ext (F.add_smul r s a.1)

private def kerIncl {R : CRing} {F M : RMod R} (π : RModHom F M) : RModHom (kerSubMod π) F where
  toFun := Subtype.val
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private lemma baseChange_jFor_nat {K : FieldK} {M1 M2 : RMod (polyRing K)} (f : RModHom M1 M2)
    (u : (baseChange (polyToPowerSeries K) M1).Carrier) :
    (jFor K M2).toFun ((tensorMap f (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun u) =
      (tensorMap f (rModHomId (ringAsMod (polyToLaurentSeries K)))).toFun ((jFor K M1).toFun u) := by
  revert u
  refine tensor_ind ?_ ?_ ?_
  · rw [rmodHom_map_zero (tensorMap f (rModHomId (ringAsMod (polyToPowerSeries K))))]
    change (jFor K M2).toFun (baseChange (polyToPowerSeries K) M2).zero =
      (tensorMap f (rModHomId (ringAsMod (polyToLaurentSeries K)))).toFun ((jFor K M1).toFun (baseChange (polyToPowerSeries K) M1).zero)
    rw [rmodHom_map_zero (jFor K M2), rmodHom_map_zero (jFor K M1)]
    dsimp only [baseChange]
    rw [rmodHom_map_zero (tensorMap f (rModHomId (ringAsMod (polyToLaurentSeries K))))]
  · intro m s; rfl
  · intro u1 u2 ih1 ih2
    have h1 := (tensorMap f (rModHomId (ringAsMod (polyToPowerSeries K)))).map_add u1 u2
    have h2 := (jFor K M1).map_add u1 u2
    change (jFor K M2).toFun ((tensorMap f (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun ((tensorMod (polyRing K) M1 (ringAsMod (polyToPowerSeries K))).add u1 u2)) =
      (tensorMap f (rModHomId (ringAsMod (polyToLaurentSeries K)))).toFun ((jFor K M1).toFun ((baseChange (polyToPowerSeries K) M1).add u1 u2))
    rw [h1, h2]
    dsimp only [baseChange]
    have h3 := (jFor K M2).map_add ((tensorMap f (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun u1)
      ((tensorMap f (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun u2)
    have h4 := (tensorMap f (rModHomId (ringAsMod (polyToLaurentSeries K)))).map_add ((jFor K M1).toFun u1) ((jFor K M1).toFun u2)
    dsimp only [baseChange] at h3
    rw [h3, h4, ih1, ih2]

private lemma baseChange_jLoc_nat {K : FieldK} {M1 M2 : RMod (polyRing K)} (f : RModHom M1 M2)
    (v : (baseChange (polyToLaurentPoly K) M1).Carrier) :
    (jLoc K M2).toFun ((tensorMap f (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun v) =
      (tensorMap f (rModHomId (ringAsMod (polyToLaurentSeries K)))).toFun ((jLoc K M1).toFun v) := by
  revert v
  refine tensor_ind ?_ ?_ ?_
  · rw [rmodHom_map_zero (tensorMap f (rModHomId (ringAsMod (polyToLaurentPoly K))))]
    change (jLoc K M2).toFun (baseChange (polyToLaurentPoly K) M2).zero =
      (tensorMap f (rModHomId (ringAsMod (polyToLaurentSeries K)))).toFun ((jLoc K M1).toFun (baseChange (polyToLaurentPoly K) M1).zero)
    rw [rmodHom_map_zero (jLoc K M2), rmodHom_map_zero (jLoc K M1)]
    dsimp only [baseChange]
    rw [rmodHom_map_zero (tensorMap f (rModHomId (ringAsMod (polyToLaurentSeries K))))]
  · intro m s; rfl
  · intro v1 v2 ih1 ih2
    have h1 := (tensorMap f (rModHomId (ringAsMod (polyToLaurentPoly K)))).map_add v1 v2
    have h2 := (jLoc K M1).map_add v1 v2
    change (jLoc K M2).toFun ((tensorMap f (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun ((tensorMod (polyRing K) M1 (ringAsMod (polyToLaurentPoly K))).add v1 v2)) =
      (tensorMap f (rModHomId (ringAsMod (polyToLaurentSeries K)))).toFun ((jLoc K M1).toFun ((baseChange (polyToLaurentPoly K) M1).add v1 v2))
    rw [h1, h2]
    dsimp only [baseChange]
    have h3 := (jLoc K M2).map_add ((tensorMap f (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun v1)
      ((tensorMap f (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun v2)
    have h4 := (tensorMap f (rModHomId (ringAsMod (polyToLaurentSeries K)))).map_add ((jLoc K M1).toFun v1) ((jLoc K M1).toFun v2)
    dsimp only [baseChange] at h3
    rw [h3, h4, ih1, ih2]

private lemma mod_excision_surj (K : FieldK) (M : RMod (polyRing K))
    (w : (baseChange (polyToLaurentSeries K) M).Carrier) :
    ∃ (u : (baseChange (polyToPowerSeries K) M).Carrier)
      (v : (baseChange (polyToLaurentPoly K) M).Carrier),
      (baseChange (polyToLaurentSeries K) M).add ((jFor K M).toFun u)
        ((baseChange (polyToLaurentSeries K) M).neg ((jLoc K M).toFun v)) = w := by
  let F := freeMod (polyRing K) M.Carrier
  let π : RModHom F M := freeEval M id
  have hsurj : ∀ m : M.Carrier, ∃ x : F.Carrier, π.toFun x = m :=
    fun m => ⟨freeSingle (polyRing K) m, freeEval_single M id m⟩
  rcases tensor_surj_left (A := ringAsMod (polyToLaurentSeries K)) π hsurj w with ⟨w', hw'⟩
  rcases (free_excision K M.Carrier).2.2 w' with ⟨u', v', huv'⟩
  let u := (tensorMap π (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun u'
  let v := (tensorMap π (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun v'
  refine ⟨u, v, ?_⟩
  rw [baseChange_jFor_nat, baseChange_jLoc_nat]
  dsimp only [baseChange]
  rw [← rmodHom_map_neg (tensorMap π (rModHomId (ringAsMod (polyToLaurentSeries K)))),
      ← (tensorMap π (rModHomId (ringAsMod (polyToLaurentSeries K)))).map_add]
  exact Eq.trans (congrArg (tensorMap π (rModHomId (ringAsMod (polyToLaurentSeries K)))).toFun huv') hw'

private lemma mod_excision_mid (K : FieldK) (M : RMod (polyRing K))
    (u : (baseChange (polyToPowerSeries K) M).Carrier)
    (v : (baseChange (polyToLaurentPoly K) M).Carrier) :
    (jFor K M).toFun u = (jLoc K M).toFun v ↔
    ∃ m : M.Carrier, iotaFor K M m = u ∧ iotaLoc K M m = v := by
  constructor
  · intro huv
    let F := freeMod (polyRing K) M.Carrier
    let π : RModHom F M := freeEval M id
    let KM := kerSubMod π
    let ι : RModHom KM F := kerIncl π
    have hsurj : ∀ m : M.Carrier, ∃ x : F.Carrier, π.toFun x = m :=
      fun m => ⟨freeSingle (polyRing K) m, freeEval_single M id m⟩
    have hker : ∀ x : F.Carrier, π.toFun x = M.zero → ∃ k : KM.Carrier, ι.toFun k = x :=
      fun x hx => ⟨⟨x, hx⟩, rfl⟩
    rcases tensor_surj_left (A := ringAsMod (polyToPowerSeries K)) π hsurj u with ⟨u', hu'⟩
    rcases tensor_surj_left (A := ringAsMod (polyToLaurentPoly K)) π hsurj v with ⟨v', hv'⟩
    let FC := baseChange (polyToLaurentSeries K) F
    let diff := FC.add ((jFor K F).toFun u') (FC.neg ((jLoc K F).toFun v'))
    have hdiff0 : (tensorMap π (rModHomId (ringAsMod (polyToLaurentSeries K)))).toFun diff =
        (baseChange (polyToLaurentSeries K) M).zero := by
      dsimp only [diff, FC, baseChange]
      rw [(tensorMap π (rModHomId (ringAsMod (polyToLaurentSeries K)))).map_add,
          rmodHom_map_neg (tensorMap π (rModHomId (ringAsMod (polyToLaurentSeries K))))]
      have h1 := (baseChange_jFor_nat π u').symm
      have h2 := (baseChange_jLoc_nat π v').symm
      rw [h1, h2, hu', hv', huv]
      exact rmod_add_right_neg (baseChange (polyToLaurentSeries K) M) _
    rcases tensor_ker_left ι π hsurj hker diff hdiff0 with ⟨z, hz⟩
    rcases mod_excision_surj K KM z with ⟨a, b, hab⟩
    let FA := baseChange (polyToPowerSeries K) F
    let FB := baseChange (polyToLaurentPoly K) F
    let u'A : FA.Carrier := u'
    let v'B : FB.Carrier := v'
    let u'' := FA.add u'A (FA.neg ((tensorMap ι (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun a))
    let v'' := FB.add v'B (FB.neg ((tensorMap ι (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun b))
    have hju'' : (jFor K F).toFun u'' = (jLoc K F).toFun v'' := by
      apply (rmod_sub_eq_zero_iff FC _ _).mp
      dsimp only [u'', v'']
      have hja := (jFor K F).map_add u'A (FA.neg ((tensorMap ι (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun a))
      have hjn := rmodHom_map_neg (jFor K F) ((tensorMap ι (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun a)
      have hjb := (jLoc K F).map_add v'B (FB.neg ((tensorMap ι (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun b))
      have hjm := rmodHom_map_neg (jLoc K F) ((tensorMap ι (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun b)
      rw [hja, hjn, hjb, hjm, baseChange_jFor_nat, baseChange_jLoc_nat]
      have h1 : FC.add (FC.add ((jFor K F).toFun u'A) (FC.neg ((tensorMap ι (rModHomId (ringAsMod (polyToLaurentSeries K)))).toFun ((jFor K KM).toFun a))))
          (FC.neg (FC.add ((jLoc K F).toFun v'B) (FC.neg ((tensorMap ι (rModHomId (ringAsMod (polyToLaurentSeries K)))).toFun ((jLoc K KM).toFun b))))) =
          FC.add diff (FC.neg ((tensorMap ι (rModHomId (ringAsMod (polyToLaurentSeries K)))).toFun
            ((baseChange (polyToLaurentSeries K) KM).add ((jFor K KM).toFun a)
              ((baseChange (polyToLaurentSeries K) KM).neg ((jLoc K KM).toFun b))))) := by
        let ja : (tensorMod (polyRing K) KM (ringAsMod (polyToLaurentSeries K))).Carrier := (jFor K KM).toFun a
        let jb : (tensorMod (polyRing K) KM (ringAsMod (polyToLaurentSeries K))).Carrier := (jLoc K KM).toFun b
        let fι := tensorMap ι (rModHomId (ringAsMod (polyToLaurentSeries K)))
        let fja : FC.Carrier := fι.toFun ja
        let fjb : FC.Carrier := fι.toFun jb
        have hia : fι.toFun ((baseChange (polyToLaurentSeries K) KM).add ja ((baseChange (polyToLaurentSeries K) KM).neg jb)) =
            FC.add fja (FC.neg fjb) := by
          exact (fι.map_add ja ((tensorMod (polyRing K) KM (ringAsMod (polyToLaurentSeries K))).neg jb)).trans
            (congrArg (FC.add fja) (rmodHom_map_neg fι jb))
        change FC.add (FC.add ((jFor K F).toFun u'A) (FC.neg fja))
            (FC.neg (FC.add ((jLoc K F).toFun v'B) (FC.neg fjb))) =
          FC.add diff (FC.neg (fι.toFun ((baseChange (polyToLaurentSeries K) KM).add ja ((baseChange (polyToLaurentSeries K) KM).neg jb))))
        rw [hia, rmod_neg_add FC, rmod_neg_add FC, rmod_neg_neg FC]
        dsimp only [diff, u'A, v'B]
        rw [FC.add_assoc, FC.add_assoc,
            ← FC.add_assoc (FC.neg fja) (FC.neg ((jLoc K F).toFun v')),
            FC.add_comm (FC.neg fja) (FC.neg ((jLoc K F).toFun v')),
            FC.add_assoc, ← FC.add_assoc]
      rw [h1, hab, hz, rmod_add_right_neg]
    rcases ((free_excision K M.Carrier).2.1 u'' v'').mp hju'' with ⟨x, hxu, hxv⟩
    refine ⟨π.toFun x, ?_, ?_⟩
    · have hιπ : ∀ w : (baseChange (polyToPowerSeries K) KM).Carrier,
          (tensorMap π (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun
            ((tensorMap ι (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun w) =
          (baseChange (polyToPowerSeries K) M).zero := by
        refine tensor_ind ?_ ?_ ?_
        · rw [rmodHom_map_zero, rmodHom_map_zero]; rfl
        · intro k s; change tmk (π.toFun k.1) s = _; rw [k.2]; exact tensor_zero_left s
        · intro w1 w2 ih1 ih2
          have h1 := (tensorMap ι (rModHomId (ringAsMod (polyToPowerSeries K)))).map_add w1 w2
          have h2 := (tensorMap π (rModHomId (ringAsMod (polyToPowerSeries K)))).map_add
            ((tensorMap ι (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun w1)
            ((tensorMap ι (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun w2)
          rw [h1, h2, ih1, ih2]
          dsimp only [baseChange]
          exact (tensorMod (polyRing K) M (ringAsMod (polyToPowerSeries K))).zero_add _
      have hiota : iotaFor K M (π.toFun x) = (tensorMap π (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun (iotaFor K F x) := rfl
      rw [hiota, hxu]
      let fπ := tensorMap π (rModHomId (ringAsMod (polyToPowerSeries K)))
      let u'T : (tensorMod (polyRing K) F (ringAsMod (polyToPowerSeries K))).Carrier := u'
      let iaT : (tensorMod (polyRing K) F (ringAsMod (polyToPowerSeries K))).Carrier :=
        (tensorMap ι (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun a
      have hstep : fπ.toFun u'' = (baseChange (polyToPowerSeries K) M).add (fπ.toFun u'T)
          ((baseChange (polyToPowerSeries K) M).neg (fπ.toFun iaT)) :=
        (fπ.map_add u'T ((tensorMod (polyRing K) F (ringAsMod (polyToPowerSeries K))).neg iaT)).trans
          (congrArg ((tensorMod (polyRing K) M (ringAsMod (polyToPowerSeries K))).add (fπ.toFun u'T)) (rmodHom_map_neg fπ iaT))
      rw [hstep, hu', hιπ a, rmod_neg_zero, rmod_add_zero]
    · have hιπ : ∀ w : (baseChange (polyToLaurentPoly K) KM).Carrier,
          (tensorMap π (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun
            ((tensorMap ι (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun w) =
          (baseChange (polyToLaurentPoly K) M).zero := by
        refine tensor_ind ?_ ?_ ?_
        · rw [rmodHom_map_zero, rmodHom_map_zero]; rfl
        · intro k s; change tmk (π.toFun k.1) s = _; rw [k.2]; exact tensor_zero_left s
        · intro w1 w2 ih1 ih2
          have h1 := (tensorMap ι (rModHomId (ringAsMod (polyToLaurentPoly K)))).map_add w1 w2
          have h2 := (tensorMap π (rModHomId (ringAsMod (polyToLaurentPoly K)))).map_add
            ((tensorMap ι (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun w1)
            ((tensorMap ι (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun w2)
          rw [h1, h2, ih1, ih2]
          dsimp only [baseChange]
          exact (tensorMod (polyRing K) M (ringAsMod (polyToLaurentPoly K))).zero_add _
      have hiota : iotaLoc K M (π.toFun x) = (tensorMap π (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun (iotaLoc K F x) := rfl
      rw [hiota, hxv]
      let fπ := tensorMap π (rModHomId (ringAsMod (polyToLaurentPoly K)))
      let v'T : (tensorMod (polyRing K) F (ringAsMod (polyToLaurentPoly K))).Carrier := v'
      let ibT : (tensorMod (polyRing K) F (ringAsMod (polyToLaurentPoly K))).Carrier :=
        (tensorMap ι (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun b
      have hstep : fπ.toFun v'' = (baseChange (polyToLaurentPoly K) M).add (fπ.toFun v'T)
          ((baseChange (polyToLaurentPoly K) M).neg (fπ.toFun ibT)) :=
        (fπ.map_add v'T ((tensorMod (polyRing K) F (ringAsMod (polyToLaurentPoly K))).neg ibT)).trans
          (congrArg ((tensorMod (polyRing K) M (ringAsMod (polyToLaurentPoly K))).add (fπ.toFun v'T)) (rmodHom_map_neg fπ ibT))
      rw [hstep, hv', hιπ b, rmod_neg_zero, rmod_add_zero]
  · rintro ⟨m, rfl, rfl⟩
    rfl

private lemma part1c_mod_excision (K : FieldK) (M : RMod (polyRing K)) :
    (∀ m1 m2 : M.Carrier,
      iotaFor K M m1 = iotaFor K M m2 →
      iotaLoc K M m1 = iotaLoc K M m2 →
      m1 = m2) ∧
    (∀ (u : (baseChange (polyToPowerSeries K) M).Carrier)
       (v : (baseChange (polyToLaurentPoly K) M).Carrier),
      (jFor K M).toFun u = (jLoc K M).toFun v ↔
      ∃ m : M.Carrier, iotaFor K M m = u ∧ iotaLoc K M m = v) ∧
    (∀ w : (baseChange (polyToLaurentSeries K) M).Carrier,
      ∃ (u : (baseChange (polyToPowerSeries K) M).Carrier)
        (v : (baseChange (polyToLaurentPoly K) M).Carrier),
        (baseChange (polyToLaurentSeries K) M).add ((jFor K M).toFun u)
          ((baseChange (polyToLaurentSeries K) M).neg ((jLoc K M).toFun v)) = w) := by
  refine ⟨?_, mod_excision_mid K M, mod_excision_surj K M⟩
  intro m1 m2 hfor hloc
  let m := M.add m1 (M.neg m2)
  have hm_for : iotaFor K M m = (baseChange (polyToPowerSeries K) M).zero := by
    change tmk (R := polyRing K) (M := M) (N := ringAsMod (polyToPowerSeries K)) (M.add m1 (M.neg m2)) (powerSeriesRing K).one = _
    rw [tensor_add_left]
    have hneg : tmk (R := polyRing K) (M := M) (N := ringAsMod (polyToPowerSeries K)) (M.neg m2) (powerSeriesRing K).one =
        (baseChange (polyToPowerSeries K) M).neg (iotaFor K M m2) := by
      apply rmod_add_left_cancel (baseChange (polyToPowerSeries K) M) (x := iotaFor K M m2)
      have h1 : (baseChange (polyToPowerSeries K) M).add (iotaFor K M m2)
          (tmk (R := polyRing K) (M := M) (N := ringAsMod (polyToPowerSeries K)) (M.neg m2) (powerSeriesRing K).one) =
          (baseChange (polyToPowerSeries K) M).zero := by
        change (tensorMod (polyRing K) M (ringAsMod (polyToPowerSeries K))).add (tmk m2 (powerSeriesRing K).one) (tmk (M.neg m2) (powerSeriesRing K).one) = _
        rw [← tensor_add_left, rmod_add_right_neg, tensor_zero_left]; rfl
      exact h1.trans (rmod_add_right_neg (baseChange (polyToPowerSeries K) M) (iotaFor K M m2)).symm
    rw [hneg, ← hfor]
    exact rmod_add_right_neg (baseChange (polyToPowerSeries K) M) (iotaFor K M m1)
  have hm_loc : iotaLoc K M m = (baseChange (polyToLaurentPoly K) M).zero := by
    change tmk (R := polyRing K) (M := M) (N := ringAsMod (polyToLaurentPoly K)) (M.add m1 (M.neg m2)) (laurentPolyRing K).one = _
    rw [tensor_add_left]
    have hneg : tmk (R := polyRing K) (M := M) (N := ringAsMod (polyToLaurentPoly K)) (M.neg m2) (laurentPolyRing K).one =
        (baseChange (polyToLaurentPoly K) M).neg (iotaLoc K M m2) := by
      apply rmod_add_left_cancel (baseChange (polyToLaurentPoly K) M) (x := iotaLoc K M m2)
      have h1 : (baseChange (polyToLaurentPoly K) M).add (iotaLoc K M m2)
          (tmk (R := polyRing K) (M := M) (N := ringAsMod (polyToLaurentPoly K)) (M.neg m2) (laurentPolyRing K).one) =
          (baseChange (polyToLaurentPoly K) M).zero := by
        change (tensorMod (polyRing K) M (ringAsMod (polyToLaurentPoly K))).add (tmk m2 (laurentPolyRing K).one) (tmk (M.neg m2) (laurentPolyRing K).one) = _
        rw [← tensor_add_left, rmod_add_right_neg, tensor_zero_left]; rfl
      exact h1.trans (rmod_add_right_neg (baseChange (polyToLaurentPoly K) M) (iotaLoc K M m2)).symm
    rw [hneg, ← hloc]
    exact rmod_add_right_neg (baseChange (polyToLaurentPoly K) M) (iotaLoc K M m1)
  suffices hm0 : m = M.zero by exact (rmod_sub_eq_zero_iff M m1 m2).mp hm0
  let F := freeMod (polyRing K) M.Carrier
  let π : RModHom F M := freeEval M id
  let KM := kerSubMod π
  let ι : RModHom KM F := kerIncl π
  have hsurj : ∀ y : M.Carrier, ∃ x : F.Carrier, π.toFun x = y :=
    fun y => ⟨freeSingle (polyRing K) y, freeEval_single M id y⟩
  have hker : ∀ x : F.Carrier, π.toFun x = M.zero → ∃ k : KM.Carrier, ι.toFun k = x :=
    fun x hx => ⟨⟨x, hx⟩, rfl⟩
  rcases hsurj m with ⟨x, hx⟩
  have hx_for : (tensorMap π (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun (iotaFor K F x) =
      (baseChange (polyToPowerSeries K) M).zero := by
    change iotaFor K M (π.toFun x) = _; rw [hx, hm_for]
  have hx_loc : (tensorMap π (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun (iotaLoc K F x) =
      (baseChange (polyToLaurentPoly K) M).zero := by
    change iotaLoc K M (π.toFun x) = _; rw [hx, hm_loc]
  rcases tensor_ker_left ι π hsurj hker (iotaFor K F x) hx_for with ⟨a, ha⟩
  rcases tensor_ker_left ι π hsurj hker (iotaLoc K F x) hx_loc with ⟨b, hb⟩
  have hι_inj : ∀ k1 k2 : KM.Carrier, ι.toFun k1 = ι.toFun k2 → k1 = k2 :=
    fun _ _ h => Subtype.ext h
  have hflatC := (part1b_flatness K).2 KM F ι hι_inj
  have hab : (jFor K KM).toFun a = (jLoc K KM).toFun b := by
    apply hflatC
    have h1 := (baseChange_jFor_nat ι a).symm
    have h2 := (baseChange_jLoc_nat ι b).symm
    rw [h1, h2, ha, hb]; rfl
  rcases (mod_excision_mid K KM a b).mp hab with ⟨k, hka, hkb⟩
  have hx_eq : ι.toFun k = x := by
    apply (free_excision K M.Carrier).1
    · change (tensorMap ι (rModHomId (ringAsMod (polyToPowerSeries K)))).toFun (iotaFor K KM k) = iotaFor K F x
      rw [hka, ha]
    · change (tensorMap ι (rModHomId (ringAsMod (polyToLaurentPoly K)))).toFun (iotaLoc K KM k) = iotaLoc K F x
      rw [hkb, hb]
  rw [← hx, ← hx_eq]
  exact k.2

end ModExcision

/-! ## Section 6: Part 2 — Quasi-isomorphism $C(\mathcal{F}) \to C_{\mathrm{for}}(\mathcal{F})$ -/

private lemma part2_quasi_iso (K : FieldK) (F : QCohP1 K) :
    (∀ x : F.M_south.Carrier × F.M_north.Carrier,
      dFor F (comp0 F x) = comp1 F (dZar F x)) ∧
    ((∀ x1 x2 : F.M_south.Carrier × F.M_north.Carrier,
        dZar F x1 = (baseChange (polyToLaurentPoly K) F.M_north).zero →
        dZar F x2 = (baseChange (polyToLaurentPoly K) F.M_north).zero →
        comp0 F x1 = comp0 F x2 → x1 = x2) ∧
     (∀ y : F.M_south.Carrier × (baseChange (polyToPowerSeries K) F.M_north).Carrier,
        dFor F y = (baseChange (polyToLaurentSeries K) F.M_north).zero →
        ∃ x : F.M_south.Carrier × F.M_north.Carrier,
          dZar F x = (baseChange (polyToLaurentPoly K) F.M_north).zero ∧
          comp0 F x = y)) ∧
    ((∀ v : (baseChange (polyToLaurentPoly K) F.M_north).Carrier,
        (∃ y : F.M_south.Carrier × (baseChange (polyToPowerSeries K) F.M_north).Carrier,
          dFor F y = comp1 F v) →
        ∃ x : F.M_south.Carrier × F.M_north.Carrier, dZar F x = v) ∧
     (∀ w : (baseChange (polyToLaurentSeries K) F.M_north).Carrier,
        ∃ (v : (baseChange (polyToLaurentPoly K) F.M_north).Carrier)
          (y : F.M_south.Carrier × (baseChange (polyToPowerSeries K) F.M_north).Carrier),
          (baseChange (polyToLaurentSeries K) F.M_north).add (comp1 F v) (dFor F y) = w)) := by
  rcases part1c_mod_excision K F.M_north with ⟨h1c_inj, h1c_mid, h1c_surj⟩
  let Nloc := baseChange (polyToLaurentPoly K) F.M_north
  let Nfor := baseChange (polyToPowerSeries K) F.M_north
  let Nls := baseChange (polyToLaurentSeries K) F.M_north
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x
    dsimp only [dFor, comp0, comp1, dZar]
    rw [(jLoc K F.M_north).map_add, rmodHom_map_neg]
    rfl
  · intro x1 x2 h1 h2 hc
    dsimp only [comp0] at hc
    rcases Prod.mk.inj hc with ⟨hs, hf⟩
    have hloc1 : F.southToOverlap x1.1 = iotaLoc K F.M_north x1.2 := (rmod_sub_eq_zero_iff Nloc _ _).mp h1
    have hloc2 : F.southToOverlap x2.1 = iotaLoc K F.M_north x2.2 := (rmod_sub_eq_zero_iff Nloc _ _).mp h2
    have hloc : iotaLoc K F.M_north x1.2 = iotaLoc K F.M_north x2.2 := by rw [← hloc1, ← hloc2, hs]
    have hn : x1.2 = x2.2 := h1c_inj x1.2 x2.2 hf hloc
    exact Prod.ext hs hn
  · intro y hy
    have heq : (jLoc K F.M_north).toFun (F.southToOverlap y.1) = (jFor K F.M_north).toFun y.2 :=
      (rmod_sub_eq_zero_iff Nls _ _).mp hy
    rcases (h1c_mid y.2 (F.southToOverlap y.1)).mp heq.symm with ⟨m, hm_for, hm_loc⟩
    refine ⟨(y.1, m), ?_, ?_⟩
    · dsimp only [dZar]; rw [hm_loc, rmod_add_right_neg]
    · dsimp only [comp0]; rw [hm_for]
  · rintro v ⟨y, hy⟩
    have h1 : (jFor K F.M_north).toFun y.2 = (jLoc K F.M_north).toFun (Nloc.add (F.southToOverlap y.1) (Nloc.neg v)) := by
      rw [(jLoc K F.M_north).map_add, rmodHom_map_neg]
      apply (rmod_sub_eq_zero_iff Nls _ _).mp
      rw [rmod_neg_add, rmod_neg_neg, Nls.add_comm ((jFor K F.M_north).toFun y.2),
          Nls.add_assoc, Nls.add_comm ((jLoc K F.M_north).toFun v), ← Nls.add_assoc]
      have h2 : Nls.add (Nls.neg ((jLoc K F.M_north).toFun (F.southToOverlap y.1))) ((jFor K F.M_north).toFun y.2) =
          Nls.neg (dFor F y) := by
        dsimp only [dFor]
        rw [rmod_neg_add, rmod_neg_neg]
      rw [h2, hy]
      exact Nls.add_left_neg (comp1 F v)
    rcases (h1c_mid y.2 _).mp h1 with ⟨m, _, hm_loc⟩
    refine ⟨(y.1, m), ?_⟩
    dsimp only [dZar]
    rw [hm_loc, rmod_neg_add, rmod_neg_neg, ← Nloc.add_assoc, rmod_add_right_neg, Nloc.zero_add]
  · intro w
    rcases h1c_surj w with ⟨u, v, huv⟩
    refine ⟨Nloc.neg v, (F.M_south.zero, Nfor.neg u), ?_⟩
    dsimp only [comp1, dFor]
    rw [F.southToOverlap_zero, rmodHom_map_zero, rmodHom_map_neg, rmodHom_map_neg,
        rmod_neg_neg, Nls.zero_add, Nls.add_comm, huv]

/-! ## Section 7: Part 4 (EDIT Part B) — Non-injectivity of $k[[t]] \otimes_{k[t]} k[[t]] \to k[[t]]$ -/

section SelfIntersection

open Classical

private noncomputable def lacunaryPS (K : FieldK) : (powerSeriesRing K).Carrier :=
  fun n => if ∃ m : Nat, m * m = n then K.one else K.zero

private lemma lacunary_not_rational (K : FieldK) (q p : (polyRing K).Carrier)
    (hq : q ≠ (polyRing K).zero) :
    (powerSeriesRing K).mul q.1 (lacunaryPS K) ≠ p.1 := by
  intro heq
  let dq := polyDeg K q
  let dp := polyDeg K p
  let m := dq + dp + 2
  let n := m * m + dq
  have hcoef := congrFun heq n
  have hpn : p.1 n = K.zero := by
    apply polyDeg_above K p n
    have hle : m ≤ m * m := Nat.le_mul_self m
    omega
  change finSum K.add K.zero (n + 1) (fun i => K.mul (q.1 i) (lacunaryPS K (n - i))) = p.1 n at hcoef
  rw [hpn] at hcoef
  have hsingle : finSum K.add K.zero (n + 1) (fun i => K.mul (q.1 i) (lacunaryPS K (n - i))) =
      K.mul (q.1 dq) (lacunaryPS K (n - dq)) := by
    apply finSum_single_K K (n + 1) dq (by omega)
    intro i _ hidq
    by_cases hgt : dq < i
    · rw [polyDeg_above K q i hgt, cring_zero_mul K.toCRing]
    · have hlt : i < dq := by omega
      have hnsq : ¬ ∃ k : Nat, k * k = n - i := by
        rintro ⟨k, hk⟩
        by_cases hkm : k ≤ m
        · have h1 : k * k ≤ m * m := Nat.mul_le_mul hkm hkm
          omega
        · have hkm1 : m + 1 ≤ k := by omega
          have h1 : (m + 1) * (m + 1) ≤ k * k := Nat.mul_le_mul hkm1 hkm1
          have h2 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_one]
            omega
          omega
      dsimp only [lacunaryPS]
      rw [if_neg hnsq, cring_mul_zero K.toCRing]
  rw [hsingle] at hcoef
  have hsub : n - dq = m * m := by omega
  rw [hsub] at hcoef
  dsimp only [lacunaryPS] at hcoef
  rw [if_pos ⟨m, rfl⟩, cring_mul_one K.toCRing] at hcoef
  exact polyDeg_coeff_ne_zero K q hq hcoef

private lemma part4_self_inter_not_inj (K : FieldK) :
    ∃ z : TensorProd (polyRing K)
        (ringAsMod (polyToPowerSeries K))
        (ringAsMod (polyToPowerSeries K)),
      z ≠ (tensorMod (polyRing K)
            (ringAsMod (polyToPowerSeries K))
            (ringAsMod (polyToPowerSeries K))).zero ∧
      selfInterMul K z = (powerSeriesRing K).zero := by
  let B := ringAsMod (polyToPowerSeries K)
  let f : B.Carrier := lacunaryPS K
  let oneB : B.Carrier := (powerSeriesRing K).one
  let negOneB : B.Carrier := (powerSeriesRing K).neg oneB
  let l : List (B.Carrier × B.Carrier) := [(f, oneB), (negOneB, f)]
  let z : TensorProd (polyRing K) B B := Quot.mk (TensorRel (polyRing K) B B) l
  refine ⟨z, ?_, ?_⟩
  · intro hz0
    have hrel : TensorRel (polyRing K) B B l [] :=
      quot_exact_of_equiv ⟨TensorRel.refl, TensorRel.symm, TensorRel.trans⟩ hz0
    rcases tensorRel_coord_eq hrel with ⟨S, hS⟩
    rcases fg_torsionFree_free K B (ps_torsionFree K) (oneB :: f :: S) with ⟨k, es, hLI, hSp⟩
    have hSpS : ∀ b ∈ S, InSpan k es b := fun b hb => hSp b (List.mem_cons_of_mem oneB (List.mem_cons_of_mem f hb))
    have hSp1 : InSpan k es oneB := hSp oneB (List.mem_cons_self ..)
    have hex_j : ∃ j, j < k ∧ coord k es oneB j ≠ (polyRing K).zero :=
      Classical.byContradiction (fun hno => by
        have hall : ∀ j < k, coord k es oneB j = (polyRing K).zero :=
          fun j hj => Classical.byContradiction (fun hne => hno ⟨j, hj, hne⟩)
        let c1 := Classical.choose hSp1
        have h1eq : oneB = finSum B.add B.zero k (fun j => B.smul (c1 j) (es j)) := Classical.choose_spec hSp1
        have h1zero : oneB = B.zero := by
          rw [h1eq]
          apply finSum_zero_rmod B k
          intro j hj
          have hcj : c1 j = (polyRing K).zero := by
            have h := hall j hj
            dsimp only [coord] at h
            rw [dif_pos hSp1] at h
            exact h
          rw [hcj, rmod_zero_smul]
        have h01 := congrFun h1zero 0
        change K.one = K.zero at h01
        exact K.zero_ne_one h01.symm)
    rcases hex_j with ⟨j, hj, hcj⟩
    have hev := hS k es hLI hSpS j hj
    simp only [evalCoord, l, List.foldl_cons, List.foldl_nil, B.zero_add] at hev
    have hmul : (powerSeriesRing K).mul (coord k es oneB j).1 f = (coord k es f j).1 := by
      have h1 : (powerSeriesRing K).add
          ((powerSeriesRing K).mul (coord k es oneB j).1 f)
          ((powerSeriesRing K).neg ((coord k es f j).1)) = (powerSeriesRing K).zero := by
        have hneg : B.smul (coord k es f j) negOneB = (powerSeriesRing K).neg ((coord k es f j).1) := by
          let qf : (powerSeriesRing K).Carrier := (coord k es f j).1
          change (powerSeriesRing K).mul qf ((powerSeriesRing K).neg (powerSeriesRing K).one) = (powerSeriesRing K).neg qf
          rw [cring_mul_neg (powerSeriesRing K) qf, cring_mul_one (powerSeriesRing K) qf]
        rw [← hneg]
        exact hev
      exact cring_sub_eq_zero (powerSeriesRing K) h1
    exact lacunary_not_rational K (coord k es oneB j) (coord k es f j) hcj hmul
  · change (powerSeriesRing K).add
      ((powerSeriesRing K).add (powerSeriesRing K).zero ((powerSeriesRing K).mul f oneB))
      ((powerSeriesRing K).mul negOneB f) = (powerSeriesRing K).zero
    rw [(powerSeriesRing K).zero_add, cring_mul_one, cring_neg_mul, (powerSeriesRing K).one_mul,
        cring_add_right_neg]

end SelfIntersection

end Helpers

/-- Full proof of MathOverflow 378346 matching `OMA.S_mo_378346.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_378346.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K
    exact ⟨part1a_ring_excision K, part1b_flatness K, part1c_mod_excision K⟩
  · intro K F
    exact part2_quasi_iso K F
  · intro K
    exact part3_fiber_product_bij K
  · intro K
    exact part4_self_inter_not_inj K
