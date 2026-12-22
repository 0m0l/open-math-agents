import OMAStatements.S_mo_294772

open OMA.S_mo_294772

namespace Mo294772Proof

/-! ## Section 1: Basic FieldData & Poly2 Algebra -/

private theorem add_zero (K : FieldData) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem neg_add (K : FieldData) (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem neg_zero (K : FieldData) : K.neg K.zero = K.zero := by
  have h := K.add_neg K.zero
  rw [K.zero_add] at h
  exact h

private theorem neg_neg (K : FieldData) (a : K.Carrier) : K.neg (K.neg a) = a := by
  have h1 : K.add (K.neg (K.neg a)) (K.add (K.neg a) a) = K.neg (K.neg a) := by
    rw [neg_add, add_zero]
  rw [← K.add_assoc, neg_add, K.zero_add] at h1
  exact h1.symm

private theorem add_eq_zero_iff (K : FieldData) (a b : K.Carrier) :
    K.add a b = K.zero ↔ a = K.neg b := by
  constructor
  · intro h
    have h1 := congrArg (fun t => K.add t (K.neg b)) h
    rw [K.add_assoc, K.add_neg, add_zero, K.zero_add] at h1
    exact h1
  · intro h; rw [h, neg_add]

private theorem add_neg_eq_zero_iff (K : FieldData) (a b : K.Carrier) :
    K.add a (K.neg b) = K.zero ↔ a = b := by
  rw [add_eq_zero_iff, neg_neg]

private theorem mul_zero (K : FieldData) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (fun t => K.add t (K.neg (K.mul a K.zero))) h1
  rw [K.add_assoc, K.add_neg, add_zero] at h2
  exact h2

private theorem zero_mul (K : FieldData) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mul_zero]

private theorem mul_one (K : FieldData) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem right_distrib (K : FieldData) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem finSum_zero (K : FieldData) (n : Nat) (f : Nat → K.Carrier)
    (hf : ∀ k, k < n → f k = K.zero) : finSum K n f = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K.add (finSum K n f) (f n) = K.zero
    rw [ih (fun k hk => hf k (by omega)), hf n (by omega), K.zero_add]

private theorem finSum_congr (K : FieldData) (n : Nat) (f g : Nat → K.Carrier)
    (h : ∀ k, k < n → f k = g k) : finSum K n f = finSum K n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K.add (finSum K n f) (f n) = K.add (finSum K n g) (g n)
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

private theorem finSum_add (K : FieldData) (n : Nat) (f g : Nat → K.Carrier) :
    finSum K n (fun k => K.add (f k) (g k)) = K.add (finSum K n f) (finSum K n g) := by
  induction n with
  | zero => exact (K.zero_add K.zero).symm
  | succ n ih =>
    change K.add (finSum K n (fun k => K.add (f k) (g k))) (K.add (f n) (g n)) =
      K.add (K.add (finSum K n f) (f n)) (K.add (finSum K n g) (g n))
    rw [ih]
    rw [K.add_assoc, K.add_assoc, ← K.add_assoc (finSum K n g), K.add_comm (finSum K n g) (f n),
      K.add_assoc]

private theorem finSum_mul_left (K : FieldData) (n : Nat) (c : K.Carrier) (f : Nat → K.Carrier) :
    finSum K n (fun k => K.mul c (f k)) = K.mul c (finSum K n f) := by
  induction n with
  | zero => exact (mul_zero K c).symm
  | succ n ih =>
    change K.add (finSum K n (fun k => K.mul c (f k))) (K.mul c (f n)) =
      K.mul c (K.add (finSum K n f) (f n))
    rw [ih, K.left_distrib]

private theorem finSum_mul_right (K : FieldData) (n : Nat) (f : Nat → K.Carrier) (c : K.Carrier) :
    finSum K n (fun k => K.mul (f k) c) = K.mul (finSum K n f) c := by
  induction n with
  | zero => exact (zero_mul K c).symm
  | succ n ih =>
    change K.add (finSum K n (fun k => K.mul (f k) c)) (K.mul (f n) c) =
      K.mul (K.add (finSum K n f) (f n)) c
    rw [ih, right_distrib]

private theorem finSum_swap (K : FieldData) (m n : Nat) (f : Nat → Nat → K.Carrier) :
    finSum K m (fun i => finSum K n (fun j => f i j)) =
      finSum K n (fun j => finSum K m (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero K n _ (fun _ _ => rfl)).symm
  | succ m ih =>
    change K.add (finSum K m (fun i => finSum K n (fun j => f i j))) (finSum K n (fun j => f m j)) =
      finSum K n (fun j => K.add (finSum K m (fun i => f i j)) (f m j))
    rw [ih, finSum_add]

private theorem poly2_ext {K : FieldData} {f g : Poly2 K}
    (h : ∀ i j, f.coeff i j = g.coeff i j) : f = g := by
  cases f; cases g
  congr; funext i j; exact h i j

private theorem evenPoly_ext {K : FieldData} {f g : EvenPoly K}
    (h : ∀ i j, f.1.coeff i j = g.1.coeff i j) : f = g :=
  Subtype.ext (poly2_ext h)

private theorem oddPoly_ext {K : FieldData} {f g : OddPoly K}
    (h : ∀ i j, f.1.coeff i j = g.1.coeff i j) : f = g :=
  Subtype.ext (poly2_ext h)

private def poly2One (K : FieldData) : Poly2 K where
  coeff i j := if i = 0 ∧ j = 0 then K.one else K.zero
  supp := ⟨0, fun i j hij => by
    have : ¬ (i = 0 ∧ j = 0) := by omega
    simp [this]⟩

private def evenOne (K : FieldData) : EvenPoly K :=
  ⟨poly2One K, fun i j hij => by
    have : ¬ (i = 0 ∧ j = 0) := by omega
    change (if i = 0 ∧ j = 0 then K.one else K.zero) = K.zero
    simp [this]⟩

private def poly2X (K : FieldData) : Poly2 K := poly2MulX K (poly2One K)

private theorem poly2Mul_zero_right (K : FieldData) (f : Poly2 K) :
    poly2Mul K f (poly2Zero K) = poly2Zero K := by
  apply poly2_ext; intro i j
  change finSum K (i + 1) (fun a => finSum K (j + 1) (fun b => K.mul (f.coeff a b) K.zero)) = K.zero
  apply finSum_zero; intro a _
  apply finSum_zero; intro b _
  exact mul_zero K _

private theorem poly2Mul_one_right (K : FieldData) (f : Poly2 K) :
    poly2Mul K f (poly2One K) = f := by
  apply poly2_ext; intro i j
  change finSum K (i + 1) (fun a => finSum K (j + 1) (fun b =>
    K.mul (f.coeff a b) (if i - a = 0 ∧ j - b = 0 then K.one else K.zero))) = f.coeff i j
  have h1 : ∀ a, a < i → finSum K (j + 1) (fun b =>
      K.mul (f.coeff a b) (if i - a = 0 ∧ j - b = 0 then K.one else K.zero)) = K.zero := by
    intro a ha
    apply finSum_zero; intro b _
    have : ¬ (i - a = 0 ∧ j - b = 0) := by omega
    simp [this, mul_zero]
  change K.add (finSum K i _) (finSum K (j + 1) (fun b =>
    K.mul (f.coeff i b) (if i - i = 0 ∧ j - b = 0 then K.one else K.zero))) = f.coeff i j
  rw [finSum_zero K i _ h1, K.zero_add]
  have h2 : ∀ b, b < j →
      K.mul (f.coeff i b) (if i - i = 0 ∧ j - b = 0 then K.one else K.zero) = K.zero := by
    intro b hb
    have hne : ¬ (i - i = 0 ∧ j - b = 0) := by omega
    rw [if_neg hne, mul_zero]
  change K.add (finSum K j _) (K.mul (f.coeff i j) (if i - i = 0 ∧ j - j = 0 then K.one else K.zero)) =
    f.coeff i j
  rw [finSum_zero K j _ h2, K.zero_add]
  have : i - i = 0 ∧ j - j = 0 := by omega
  simp [this, mul_one]

private theorem poly2Mul_add_right (K : FieldData) (f g h : Poly2 K) :
    poly2Mul K f (poly2Add K g h) = poly2Add K (poly2Mul K f g) (poly2Mul K f h) := by
  apply poly2_ext; intro i j
  change finSum K (i + 1) (fun a => finSum K (j + 1) (fun b =>
    K.mul (f.coeff a b) (K.add (g.coeff (i - a) (j - b)) (h.coeff (i - a) (j - b))))) =
    K.add (finSum K (i + 1) (fun a => finSum K (j + 1) (fun b =>
      K.mul (f.coeff a b) (g.coeff (i - a) (j - b)))))
      (finSum K (i + 1) (fun a => finSum K (j + 1) (fun b =>
        K.mul (f.coeff a b) (h.coeff (i - a) (j - b)))))
  rw [← finSum_add]
  apply finSum_congr; intro a _
  rw [← finSum_add]
  apply finSum_congr; intro b _
  exact K.left_distrib _ _ _

private theorem poly2Mul_mulX_left (K : FieldData) (f : Poly2 K) :
    poly2Mul K (poly2X K) f = poly2MulX K f := by
  apply poly2_ext; intro i j
  cases i with
  | zero =>
    change K.add K.zero (finSum K (j + 1) (fun b => K.mul K.zero (f.coeff 0 (j - b)))) = K.zero
    rw [K.zero_add]
    apply finSum_zero; intro b _; exact zero_mul K _
  | succ i' =>
    change finSum K (i' + 2) (fun a => finSum K (j + 1) (fun b =>
      K.mul ((poly2X K).coeff a b) (f.coeff (i' + 1 - a) (j - b)))) = f.coeff i' j
    have hX : ∀ a b, (poly2X K).coeff a b = if a = 1 ∧ b = 0 then K.one else K.zero := by
      intro a b
      cases a with
      | zero => simp [poly2X, poly2MulX]
      | succ a' =>
        change (if a' = 0 ∧ b = 0 then K.one else K.zero) = if a' + 1 = 1 ∧ b = 0 then K.one else K.zero
        have : (a' = 0 ∧ b = 0) ↔ (a' + 1 = 1 ∧ b = 0) := by omega
        simp [this]
    have hinner : ∀ a, finSum K (j + 1) (fun b =>
        K.mul ((poly2X K).coeff a b) (f.coeff (i' + 1 - a) (j - b))) =
        if a = 1 then f.coeff i' j else K.zero := by
      intro a
      by_cases ha : a = 1
      · subst ha
        simp only [↓reduceIte]
        have hzero : ∀ m, 1 ≤ m →
            finSum K m (fun b => K.mul ((poly2X K).coeff 1 b) (f.coeff (i' + 1 - 1) (j - b))) =
            f.coeff i' j := by
          intro m hm
          induction m with
          | zero => omega
          | succ m' ihm =>
            cases m' with
            | zero =>
              change K.add K.zero (K.mul ((poly2X K).coeff 1 0) (f.coeff (i' + 1 - 1) (j - 0))) =
                f.coeff i' j
              rw [hX]; simp [K.zero_add, K.one_mul]
            | succ m'' =>
              change K.add (finSum K (m'' + 1) _)
                (K.mul ((poly2X K).coeff 1 (m'' + 1)) (f.coeff (i' + 1 - 1) (j - (m'' + 1)))) =
                f.coeff i' j
              rw [ihm (by omega), hX]
              have hne : ¬ (1 = 1 ∧ m'' + 1 = 0) := by omega
              rw [if_neg hne, zero_mul, add_zero]
        exact hzero (j + 1) (by omega)
      · simp only [ha, ↓reduceIte]
        apply finSum_zero; intro b _
        rw [hX]; have : ¬ (a = 1 ∧ b = 0) := by omega
        simp [this, zero_mul]
    rw [finSum_congr K (i' + 2) _ _ (fun a _ => hinner a)]
    have hsum1 : ∀ m, 2 ≤ m →
        finSum K m (fun a => if a = 1 then f.coeff i' j else K.zero) = f.coeff i' j := by
      intro m hm
      induction m with
      | zero => omega
      | succ m' ihm =>
        cases m' with
        | zero => omega
        | succ m'' =>
          cases m'' with
          | zero =>
            change K.add (K.add K.zero K.zero) (f.coeff i' j) = f.coeff i' j
            rw [K.zero_add, K.zero_add]
          | succ m''' =>
            change K.add (finSum K (m''' + 2) _) (if m''' + 2 = 1 then f.coeff i' j else K.zero) =
              f.coeff i' j
            rw [ihm (by omega)]
            have : ¬ (m''' + 2 = 1) := by omega
            simp [this, add_zero]
    exact hsum1 (i' + 2) (by omega)

private theorem poly2Mul_coeff_00 (K : FieldData) (f g : Poly2 K) :
    (poly2Mul K f g).coeff 0 0 = K.mul (f.coeff 0 0) (g.coeff 0 0) := by
  change K.add K.zero (K.add K.zero (K.mul (f.coeff 0 0) (g.coeff 0 0))) = _
  rw [K.zero_add, K.zero_add]

private theorem poly2Mul_coeff_10 (K : FieldData) (f g : Poly2 K) :
    (poly2Mul K f g).coeff 1 0 =
      K.add (K.mul (f.coeff 0 0) (g.coeff 1 0)) (K.mul (f.coeff 1 0) (g.coeff 0 0)) := by
  change K.add (K.add K.zero (K.add K.zero (K.mul (f.coeff 0 0) (g.coeff 1 0))))
    (K.add K.zero (K.mul (f.coeff 1 0) (g.coeff 0 0))) = _
  rw [K.zero_add, K.zero_add, K.zero_add]

private theorem poly2Mul_even_odd (K : FieldData) (f g : Poly2 K)
    (hf : IsEvenPoly K f) (hg : IsOddPoly K g) : IsOddPoly K (poly2Mul K f g) := by
  intro i j hij
  apply finSum_zero; intro a ha
  apply finSum_zero; intro b hb
  by_cases hp : (a + b) % 2 = 1
  · rw [hf a b hp, zero_mul]
  · rw [hg (i - a) (j - b) (by omega), mul_zero]

private theorem poly2Mul_odd_even (K : FieldData) (f g : Poly2 K)
    (hf : IsOddPoly K f) (hg : IsEvenPoly K g) : IsOddPoly K (poly2Mul K f g) := by
  intro i j hij
  apply finSum_zero; intro a ha
  apply finSum_zero; intro b hb
  by_cases hp : (a + b) % 2 = 0
  · rw [hf a b hp, zero_mul]
  · rw [hg (i - a) (j - b) (by omega), mul_zero]

/-! ## Section 2: Koszul Complex Exactness on `K[x, y]` (Parts 1a and 2) -/

private theorem koszulAlpha_inj (K : FieldData) (f1 f2 : Poly2 K)
    (h : koszulAlpha K f1 = koszulAlpha K f2) : f1 = f2 := by
  have hx : poly2MulX K f1 = poly2MulX K f2 := congrArg Prod.snd h
  apply poly2_ext; intro i j
  have h1 := congrArg (fun p : Poly2 K => p.coeff (i + 1) j) hx
  exact h1

private theorem koszulBeta_alpha (K : FieldData) (f : Poly2 K) :
    koszulBeta K (koszulAlpha K f) = poly2Zero K := by
  apply poly2_ext; intro i j
  cases i with
  | zero =>
    cases j with
    | zero => exact K.zero_add K.zero
    | succ j' => exact K.zero_add K.zero
  | succ i' =>
    cases j with
    | zero =>
      change K.add (K.neg K.zero) K.zero = K.zero
      rw [neg_zero, K.zero_add]
    | succ j' =>
      change K.add (K.neg (f.coeff i' j')) (f.coeff i' j') = K.zero
      exact neg_add K _

private theorem koszul_exact_mid (K : FieldData) (p : Poly2 K × Poly2 K) :
    koszulBeta K p = poly2Zero K ↔ ∃ f, koszulAlpha K f = p := by
  constructor
  · intro h
    let f : Poly2 K := {
      coeff := fun i j => p.2.coeff (i + 1) j
      supp := by
        rcases p.2.supp with ⟨d, hd⟩
        exact ⟨d, fun i j hij => hd (i + 1) j (by omega)⟩
    }
    refine ⟨f, Prod.ext ?_ ?_⟩
    · apply poly2_ext; intro i j
      cases j with
      | zero =>
        have h0 := congrArg (fun q : Poly2 K => q.coeff (i + 1) 0) h
        change K.add (p.1.coeff i 0) K.zero = K.zero at h0
        rw [add_zero] at h0
        change K.neg K.zero = p.1.coeff i 0
        rw [neg_zero, h0]
      | succ j' =>
        have h1 := congrArg (fun q : Poly2 K => q.coeff (i + 1) (j' + 1)) h
        change K.add (p.1.coeff i (j' + 1)) (p.2.coeff (i + 1) j') = K.zero at h1
        exact ((add_eq_zero_iff K _ _).mp h1).symm
    · apply poly2_ext; intro i j
      cases i with
      | zero =>
        have h0 := congrArg (fun q : Poly2 K => q.coeff 0 (j + 1)) h
        change K.add K.zero (p.2.coeff 0 j) = K.zero at h0
        rw [K.zero_add] at h0
        exact h0.symm
      | succ i' => rfl
  · rintro ⟨f, rfl⟩
    exact koszulBeta_alpha K f

private theorem koszul_exact_zero (K : FieldData) (f : Poly2 K) :
    koszulEps K f = K.zero ↔ ∃ p, koszulBeta K p = f := by
  constructor
  · intro hf0
    let g : Poly2 K := {
      coeff := fun i j => f.coeff (i + 1) j
      supp := by
        rcases f.supp with ⟨d, hd⟩
        exact ⟨d, fun i j hij => hd (i + 1) j (by omega)⟩
    }
    let h : Poly2 K := {
      coeff := fun i j => match i with
        | 0 => f.coeff 0 (j + 1)
        | _ + 1 => K.zero
      supp := by
        rcases f.supp with ⟨d, hd⟩
        refine ⟨d, fun i j hij => ?_⟩
        cases i with
        | zero => exact hd 0 (j + 1) (by omega)
        | succ _ => rfl
    }
    refine ⟨(g, h), poly2_ext (fun i j => ?_)⟩
    cases i with
    | zero =>
      cases j with
      | zero =>
        change K.add K.zero K.zero = f.coeff 0 0
        rw [K.zero_add]; exact hf0.symm
      | succ j' =>
        change K.add K.zero (f.coeff 0 (j' + 1)) = f.coeff 0 (j' + 1)
        exact K.zero_add _
    | succ i' =>
      cases j with
      | zero =>
        change K.add (f.coeff (i' + 1) 0) K.zero = f.coeff (i' + 1) 0
        exact add_zero K _
      | succ j' =>
        change K.add (f.coeff (i' + 1) (j' + 1)) K.zero = f.coeff (i' + 1) (j' + 1)
        exact add_zero K _
  · rintro ⟨⟨g, h⟩, rfl⟩
    exact K.zero_add K.zero

/-! ## Section 3: Part 1a — 1-Periodic Resolution of `M = K[x, y]_{odd}` -/

private def oddIota (K : FieldData) (c : OddPoly K) : EvenPoly K × EvenPoly K :=
  (⟨poly2Neg K (poly2MulY K c.1), fun i j hij => by
      cases j with
      | zero => exact neg_zero K
      | succ j' =>
        change K.neg (c.1.coeff i j') = K.zero
        rw [c.2 i j' (by omega), neg_zero]⟩,
   ⟨poly2MulX K c.1, fun i j hij => by
      cases i with
      | zero => rfl
      | succ i' => exact c.2 i' j (by omega)⟩)

private def oddPi (K : FieldData) (p : EvenPoly K × EvenPoly K) : OddPoly K :=
  ⟨poly2Add K (poly2MulX K p.1.1) (poly2MulY K p.2.1), fun i j hij => by
    change K.add ((poly2MulX K p.1.1).coeff i j) ((poly2MulY K p.2.1).coeff i j) = K.zero
    have h1 : (poly2MulX K p.1.1).coeff i j = K.zero := by
      cases i with
      | zero => rfl
      | succ i' => exact p.1.2 i' j (by omega)
    have h2 : (poly2MulY K p.2.1).coeff i j = K.zero := by
      cases j with
      | zero => rfl
      | succ j' => exact p.2.2 i j' (by omega)
    rw [h1, h2, K.zero_add]⟩

private theorem part1a (K : FieldData) :
    ∃ (ι : OddPoly K → EvenPoly K × EvenPoly K) (π : EvenPoly K × EvenPoly K → OddPoly K),
      (∀ c1 c2, ι c1 = ι c2 → c1 = c2) ∧
      (∀ c, ∃ p, π p = c) ∧
      (∀ p, π p = ⟨poly2Zero K, fun _ _ _ => rfl⟩ ↔ ∃ c, ι c = p) ∧
      (∀ c, evenEval0 K (ι c).1 = K.zero ∧ evenEval0 K (ι c).2 = K.zero) := by
  refine ⟨oddIota K, oddPi K, ?_, ?_, ?_, ?_⟩
  · intro c1 c2 h
    have hx : poly2MulX K c1.1 = poly2MulX K c2.1 := congrArg (fun p => p.2.1) h
    apply oddPoly_ext; intro i j
    exact congrArg (fun q : Poly2 K => q.coeff (i + 1) j) hx
  · intro c
    have hc0 : koszulEps K c.1 = K.zero := c.2 0 0 rfl
    -- Build even g, h directly
    let g : EvenPoly K := ⟨{
      coeff := fun i j => c.1.coeff (i + 1) j
      supp := by
        rcases c.1.supp with ⟨d, hd⟩
        exact ⟨d, fun i j hij => hd (i + 1) j (by omega)⟩
    }, fun i j hij => c.2 (i + 1) j (by omega)⟩
    let h : EvenPoly K := ⟨{
      coeff := fun i j => match i with
        | 0 => c.1.coeff 0 (j + 1)
        | _ + 1 => K.zero
      supp := by
        rcases c.1.supp with ⟨d, hd⟩
        refine ⟨d, fun i j hij => ?_⟩
        cases i with
        | zero => exact hd 0 (j + 1) (by omega)
        | succ _ => rfl
    }, fun i j hij => by
      cases i with
      | zero => exact c.2 0 (j + 1) (by omega)
      | succ _ => rfl⟩
    refine ⟨(g, h), oddPoly_ext (fun i j => ?_)⟩
    cases i with
    | zero =>
      cases j with
      | zero =>
        change K.add K.zero K.zero = c.1.coeff 0 0
        rw [K.zero_add]; exact hc0.symm
      | succ j' => exact K.zero_add _
    | succ i' =>
      cases j with
      | zero => exact add_zero K _
      | succ j' => exact add_zero K _
  · intro p
    constructor
    · intro hp
      have h0 : koszulBeta K (p.1.1, p.2.1) = poly2Zero K := congrArg Subtype.val hp
      rcases (koszul_exact_mid K (p.1.1, p.2.1)).mp h0 with ⟨f, hf⟩
      have hfodd : IsOddPoly K f := by
        intro i j hij
        have hx : poly2MulX K f = p.2.1 := congrArg Prod.snd hf
        have h1 := congrArg (fun q : Poly2 K => q.coeff (i + 1) j) hx
        exact h1.trans (p.2.2 (i + 1) j (by omega))
      refine ⟨⟨f, hfodd⟩, Prod.ext ?_ ?_⟩
      · exact Subtype.ext (congrArg Prod.fst hf)
      · exact Subtype.ext (congrArg Prod.snd hf)
    · rintro ⟨c, rfl⟩
      exact Subtype.ext (koszulBeta_alpha K c.1)
  · intro c
    exact ⟨neg_zero K, rfl⟩

/-! ## Section 4: Part 1b — `FiniteFreeResS K m → False` -/

private def evenBasis (K : FieldData) (a : Nat) (i : Fin a) : Fin a → EvenPoly K :=
  fun k => if k = i then evenOne K else evenZero K

private def oddZero (K : FieldData) : OddPoly K :=
  ⟨poly2Zero K, fun _ _ _ => rfl⟩

private def oddAdd (K : FieldData) (f g : OddPoly K) : OddPoly K :=
  ⟨poly2Add K f.1 g.1, fun i j hij => by
    change K.add (f.1.coeff i j) (g.1.coeff i j) = K.zero
    rw [f.2 i j hij, g.2 i j hij, K.zero_add]⟩

private def evenNeg (K : FieldData) (f : EvenPoly K) : EvenPoly K :=
  ⟨poly2Neg K f.1, fun i j hij => by
    change K.neg (f.1.coeff i j) = K.zero
    rw [f.2 i j hij, neg_zero]⟩

private def oddNeg (K : FieldData) (f : OddPoly K) : OddPoly K :=
  ⟨poly2Neg K f.1, fun i j hij => by
    change K.neg (f.1.coeff i j) = K.zero
    rw [f.2 i j hij, neg_zero]⟩

private def evenOddMul (K : FieldData) (s : EvenPoly K) (m : OddPoly K) : OddPoly K :=
  ⟨poly2Mul K s.1 m.1, poly2Mul_even_odd K s.1 m.1 s.2 m.2⟩

private def oddFinSum (K : FieldData) : (n : Nat) → (Fin n → OddPoly K) → OddPoly K
  | 0, _ => oddZero K
  | n + 1, f => oddAdd K (oddFinSum K n (fun i => f ⟨i.1, by omega⟩)) (f ⟨n, by omega⟩)

private def evenFinSum (K : FieldData) : (n : Nat) → (Fin n → EvenPoly K) → EvenPoly K
  | 0, _ => evenZero K
  | n + 1, f => evenAdd K (evenFinSum K n (fun i => f ⟨i.1, by omega⟩)) (f ⟨n, by omega⟩)

private theorem oddFinSum_coeff (K : FieldData) (n : Nat) (f : Fin n → OddPoly K) (i j : Nat) :
    (oddFinSum K n f).1.coeff i j =
      finSum K n (fun k => if hk : k < n then (f ⟨k, hk⟩).1.coeff i j else K.zero) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K.add ((oddFinSum K n (fun r => f ⟨r.1, by omega⟩)).1.coeff i j) ((f ⟨n, by omega⟩).1.coeff i j) =
      K.add (finSum K n (fun k => if hk : k < n + 1 then (f ⟨k, hk⟩).1.coeff i j else K.zero))
        (if hk : n < n + 1 then (f ⟨n, hk⟩).1.coeff i j else K.zero)
    rw [ih]
    have hcongr : finSum K n (fun k => if hk : k < n then (f ⟨k, by omega⟩).1.coeff i j else K.zero) =
        finSum K n (fun k => if hk : k < n + 1 then (f ⟨k, hk⟩).1.coeff i j else K.zero) := by
      apply finSum_congr; intro k hk
      have hk' : k < n + 1 := by omega
      simp [hk, hk']
    have hn : n < n + 1 := by omega
    rw [hcongr]; simp [hn]

private theorem evenFinSum_coeff (K : FieldData) (n : Nat) (f : Fin n → EvenPoly K) (i j : Nat) :
    (evenFinSum K n f).1.coeff i j =
      finSum K n (fun k => if hk : k < n then (f ⟨k, hk⟩).1.coeff i j else K.zero) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K.add ((evenFinSum K n (fun r => f ⟨r.1, by omega⟩)).1.coeff i j) ((f ⟨n, by omega⟩).1.coeff i j) =
      K.add (finSum K n (fun k => if hk : k < n + 1 then (f ⟨k, hk⟩).1.coeff i j else K.zero))
        (if hk : n < n + 1 then (f ⟨n, hk⟩).1.coeff i j else K.zero)
    rw [ih]
    have hcongr : finSum K n (fun k => if hk : k < n then (f ⟨k, by omega⟩).1.coeff i j else K.zero) =
        finSum K n (fun k => if hk : k < n + 1 then (f ⟨k, hk⟩).1.coeff i j else K.zero) := by
      apply finSum_congr; intro k hk
      have hk' : k < n + 1 := by omega
      simp [hk, hk']
    have hn : n < n + 1 := by omega
    rw [hcongr]; simp [hn]

private theorem sLinear_decomp (K : FieldData) {a b : Nat} (f : SLinearMap K a b)
    (v : Fin a → EvenPoly K) (j : Fin b) :
    f.toFun v j = evenFinSum K a (fun i => evenMul K (v i) (f.toFun (evenBasis K a i) j)) := by
  have hv : ∀ k : Fin a, v k = evenFinSum K a (fun i => evenMul K (v i) (evenBasis K a i k)) := by
    intro k
    apply evenPoly_ext; intro r c
    rw [evenFinSum_coeff]
    have hterm : ∀ m, m < a →
        (if hm : m < a then (evenMul K (v ⟨m, hm⟩) (evenBasis K a ⟨m, hm⟩ k)).1.coeff r c else K.zero) =
        if m = k.1 then (v k).1.coeff r c else K.zero := by
      intro m hm
      simp only [hm, ↓reduceDIte]
      by_cases hmk : m = k.1
      · have heq : (⟨m, hm⟩ : Fin a) = k := Fin.ext hmk
        subst heq
        simp only [evenBasis, ↓reduceIte, evenMul, evenOne, poly2Mul_one_right]
      · have hne : k ≠ ⟨m, hm⟩ := fun h => hmk (congrArg Fin.val h).symm
        simp only [evenBasis, hne, ↓reduceIte, evenMul, evenZero, poly2Mul_zero_right, hmk]
        rfl
    rw [finSum_congr K a _ _ hterm]
    have hpick : ∀ (n : Nat) (idx : Nat), idx < n →
        finSum K n (fun m => if m = idx then (v k).1.coeff r c else K.zero) = (v k).1.coeff r c := by
      intro n idx hidx
      induction n with
      | zero => omega
      | succ n ih =>
        change K.add (finSum K n (fun m => if m = idx then (v k).1.coeff r c else K.zero))
          (if n = idx then (v k).1.coeff r c else K.zero) = (v k).1.coeff r c
        by_cases hni : n = idx
        · subst hni
          rw [finSum_zero K n _ (fun m hm => if_neg (by omega)), K.zero_add]
          simp
        · simp [hni, add_zero, ih (by omega)]
    exact (hpick a k.1 k.2).symm
  -- Now prove `f.toFun (fun k => evenFinSum K n (fun i => w i k)) j = evenFinSum K n (fun i => f.toFun (w i) j)`
  have hlin : ∀ (n : Nat) (w : Fin n → Fin a → EvenPoly K),
      f.toFun (fun k => evenFinSum K n (fun i => w i k)) j =
        evenFinSum K n (fun i => f.toFun (w i) j) := by
    intro n
    induction n with
    | zero =>
      intro _; exact f.map_zero j
    | succ n ih =>
      intro w
      change f.toFun (fun k => evenAdd K (evenFinSum K n (fun i => w ⟨i.1, by omega⟩ k))
        (w ⟨n, by omega⟩ k)) j =
        evenAdd K (evenFinSum K n (fun i => f.toFun (w ⟨i.1, by omega⟩) j))
          (f.toFun (w ⟨n, by omega⟩) j)
      rw [f.map_add, ih]
  have hvfun : v = fun k => evenFinSum K a (fun i => evenMul K (v i) (evenBasis K a i k)) :=
    funext hv
  calc f.toFun v j
      = f.toFun (fun k => evenFinSum K a (fun i => evenMul K (v i) (evenBasis K a i k))) j := by
          rw [← hvfun]
    _ = evenFinSum K a (fun i => f.toFun (fun k => evenMul K (v i) (evenBasis K a i k)) j) :=
          hlin a (fun i k => evenMul K (v i) (evenBasis K a i k))
    _ = evenFinSum K a (fun i => evenMul K (v i) (f.toFun (evenBasis K a i) j)) := by
          congr 1; funext i; exact f.map_smul (v i) (evenBasis K a i) j

private theorem sEval_decomp (K : FieldData) {b : Nat} (aug : SEvalMap K b)
    (v : Fin b → EvenPoly K) :
    aug.toFun v = finSum K b (fun i =>
      if hi : i < b then K.mul (evenEval0 K (v ⟨i, hi⟩)) (aug.toFun (evenBasis K b ⟨i, hi⟩))
      else K.zero) := by
  have hv : v = fun k => evenFinSum K b (fun i => evenMul K (v i) (evenBasis K b i k)) := by
    funext k
    apply evenPoly_ext; intro r c
    rw [evenFinSum_coeff]
    have hterm : ∀ m, m < b →
        (if hm : m < b then (evenMul K (v ⟨m, hm⟩) (evenBasis K b ⟨m, hm⟩ k)).1.coeff r c else K.zero) =
        if m = k.1 then (v k).1.coeff r c else K.zero := by
      intro m hm
      simp only [hm, ↓reduceDIte]
      by_cases hmk : m = k.1
      · have heq : (⟨m, hm⟩ : Fin b) = k := Fin.ext hmk
        subst heq
        simp only [evenBasis, ↓reduceIte, evenMul, evenOne, poly2Mul_one_right]
      · have hne : k ≠ ⟨m, hm⟩ := fun h => hmk (congrArg Fin.val h).symm
        simp only [evenBasis, hne, ↓reduceIte, evenMul, evenZero, poly2Mul_zero_right, hmk]
        rfl
    rw [finSum_congr K b _ _ hterm]
    have hpick : ∀ (n : Nat) (idx : Nat), idx < n →
        finSum K n (fun m => if m = idx then (v k).1.coeff r c else K.zero) = (v k).1.coeff r c := by
      intro n idx hidx
      induction n with
      | zero => omega
      | succ n ih =>
        change K.add (finSum K n (fun m => if m = idx then (v k).1.coeff r c else K.zero))
          (if n = idx then (v k).1.coeff r c else K.zero) = (v k).1.coeff r c
        by_cases hni : n = idx
        · subst hni
          rw [finSum_zero K n _ (fun m hm => if_neg (by omega)), K.zero_add]
          simp
        · simp [hni, add_zero, ih (by omega)]
    exact (hpick b k.1 k.2).symm
  have hlin : ∀ (n : Nat) (w : Fin n → Fin b → EvenPoly K),
      aug.toFun (fun k => evenFinSum K n (fun i => w i k)) =
        finSum K n (fun i => if hi : i < n then aug.toFun (w ⟨i, hi⟩) else K.zero) := by
    intro n
    induction n with
    | zero => intro _; exact aug.map_zero
    | succ n ih =>
      intro w
      change aug.toFun (fun k => evenAdd K (evenFinSum K n (fun i => w ⟨i.1, by omega⟩ k))
        (w ⟨n, by omega⟩ k)) =
        K.add (finSum K n (fun i => if hi : i < n + 1 then aug.toFun (w ⟨i, hi⟩) else K.zero))
          (if hi : n < n + 1 then aug.toFun (w ⟨n, hi⟩) else K.zero)
      rw [aug.map_add, ih]
      have hcongr : finSum K n (fun i => if hi : i < n then aug.toFun (w ⟨i, by omega⟩) else K.zero) =
          finSum K n (fun i => if hi : i < n + 1 then aug.toFun (w ⟨i, hi⟩) else K.zero) := by
        apply finSum_congr; intro i hi
        have hi' : i < n + 1 := by omega
        simp [hi, hi']
      have hn : n < n + 1 := by omega
      rw [hcongr]; simp [hn]
  calc aug.toFun v
      = aug.toFun (fun k => evenFinSum K b (fun i => evenMul K (v i) (evenBasis K b i k))) := by
          rw [← hv]
    _ = finSum K b (fun i => if hi : i < b then aug.toFun (fun k => evenMul K (v ⟨i, hi⟩) (evenBasis K b ⟨i, hi⟩ k)) else K.zero) :=
          hlin b (fun i k => evenMul K (v i) (evenBasis K b i k))
    _ = finSum K b (fun i => if hi : i < b then K.mul (evenEval0 K (v ⟨i, hi⟩)) (aug.toFun (evenBasis K b ⟨i, hi⟩)) else K.zero) := by
          apply finSum_congr; intro i hi
          simp only [hi, ↓reduceDIte]
          exact aug.map_smul (v ⟨i, hi⟩) (evenBasis K b ⟨i, hi⟩)

/-- Action of an `S`-linear map `f : S^a → S^b` on `M^a → M^b`. -/
private def sLinearOnOdd (K : FieldData) {a b : Nat} (f : SLinearMap K a b)
    (v : Fin a → OddPoly K) : Fin b → OddPoly K :=
  fun j => oddFinSum K a (fun i => evenOddMul K (f.toFun (evenBasis K a i) j) (v i))

private theorem poly2Mul_mulX_comm (K : FieldData) (s f : Poly2 K) :
    poly2Mul K s (poly2MulX K f) = poly2MulX K (poly2Mul K s f) := by
  apply poly2_ext; intro i j
  cases i with
  | zero =>
    change K.add K.zero (finSum K (j + 1) (fun b => K.mul (s.coeff 0 b) K.zero)) = K.zero
    rw [K.zero_add]
    apply finSum_zero; intro b _; exact mul_zero K _
  | succ i' =>
    change K.add (finSum K (i' + 1) (fun a => finSum K (j + 1) (fun b =>
      K.mul (s.coeff a b) ((poly2MulX K f).coeff (i' + 1 - a) (j - b)))))
      (finSum K (j + 1) (fun b => K.mul (s.coeff (i' + 1) b) ((poly2MulX K f).coeff (i' + 1 - (i' + 1)) (j - b)))) =
      finSum K (i' + 1) (fun a => finSum K (j + 1) (fun b =>
        K.mul (s.coeff a b) (f.coeff (i' - a) (j - b))))
    have hlast : finSum K (j + 1) (fun b =>
        K.mul (s.coeff (i' + 1) b) ((poly2MulX K f).coeff (i' + 1 - (i' + 1)) (j - b))) = K.zero := by
      apply finSum_zero; intro b _
      rw [Nat.sub_self]; exact mul_zero K _
    rw [hlast, add_zero]
    apply finSum_congr; intro a ha
    apply finSum_congr; intro b _
    have hsub : i' + 1 - a = (i' - a) + 1 := by omega
    rw [hsub]; rfl

private theorem poly2Mul_mulY_comm (K : FieldData) (s f : Poly2 K) :
    poly2Mul K s (poly2MulY K f) = poly2MulY K (poly2Mul K s f) := by
  apply poly2_ext; intro i j
  cases j with
  | zero =>
    apply finSum_zero; intro a _
    change K.add K.zero (K.mul (s.coeff a 0) K.zero) = K.zero
    rw [K.zero_add, mul_zero]
  | succ j' =>
    apply finSum_congr; intro a _
    change K.add (finSum K (j' + 1) (fun b =>
      K.mul (s.coeff a b) ((poly2MulY K f).coeff (i - a) (j' + 1 - b))))
      (K.mul (s.coeff a (j' + 1)) ((poly2MulY K f).coeff (i - a) (j' + 1 - (j' + 1)))) =
      finSum K (j' + 1) (fun b => K.mul (s.coeff a b) (f.coeff (i - a) (j' - b)))
    rw [Nat.sub_self, show (poly2MulY K f).coeff (i - a) 0 = K.zero from rfl, mul_zero, add_zero]
    apply finSum_congr; intro b hb
    have hsub : j' + 1 - b = (j' - b) + 1 := by omega
    rw [hsub]; rfl

private theorem poly2Mul_neg_right (K : FieldData) (s f : Poly2 K) :
    poly2Mul K s (poly2Neg K f) = poly2Neg K (poly2Mul K s f) := by
  apply poly2_ext; intro i j
  have hsum : K.add ((poly2Mul K s f).coeff i j) ((poly2Mul K s (poly2Neg K f)).coeff i j) = K.zero := by
    change (poly2Add K (poly2Mul K s f) (poly2Mul K s (poly2Neg K f))).coeff i j = K.zero
    rw [← poly2Mul_add_right]
    have h0 : poly2Add K f (poly2Neg K f) = poly2Zero K := by
      apply poly2_ext; intro r c; exact K.add_neg _
    rw [h0, poly2Mul_zero_right]; rfl
  rw [K.add_comm] at hsum
  exact (add_eq_zero_iff K _ _).mp hsum

private theorem poly2Mul_comm (K : FieldData) (f g : Poly2 K) :
    poly2Mul K f g = poly2Mul K g f := by
  apply poly2_ext; intro i j
  have hrev : ∀ (n : Nat) (h : Nat → K.Carrier),
      finSum K (n + 1) (fun k => h (n - k)) = finSum K (n + 1) h := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      -- Pull off k = 0 from LHS and k = n+1 from RHS
      have hsplit0 : ∀ (m : Nat) (u : Nat → K.Carrier),
          finSum K (m + 1) u = K.add (u 0) (finSum K m (fun k => u (k + 1))) := by
        intro m
        induction m with
        | zero =>
          intro u
          change K.add K.zero (u 0) = K.add (u 0) K.zero
          rw [K.zero_add, add_zero]
        | succ m ihm =>
          intro u
          change K.add (finSum K (m + 1) u) (u (m + 1)) =
            K.add (u 0) (K.add (finSum K m (fun k => u (k + 1))) (u (m + 1)))
          rw [ihm u, K.add_assoc]
      rw [hsplit0 (n + 1) (fun k => h (n + 1 - k))]
      have hsub : ∀ k, n + 1 - (k + 1) = n - k := fun k => by omega
      rw [finSum_congr K (n + 1) (fun k => h (n + 1 - (k + 1))) (fun k => h (n - k)) (fun k _ => by rw [hsub]),
        ih h, K.add_comm]
      rfl
  change finSum K (i + 1) (fun a => finSum K (j + 1) (fun b =>
    K.mul (f.coeff a b) (g.coeff (i - a) (j - b)))) =
    finSum K (i + 1) (fun a => finSum K (j + 1) (fun b =>
      K.mul (g.coeff a b) (f.coeff (i - a) (j - b))))
  rw [← hrev i (fun a => finSum K (j + 1) (fun b => K.mul (g.coeff a b) (f.coeff (i - a) (j - b))))]
  apply finSum_congr; intro a ha
  rw [← hrev j (fun b => K.mul (g.coeff (i - a) b) (f.coeff (i - (i - a)) (j - b)))]
  apply finSum_congr; intro b hb
  have ha' : i - (i - a) = a := by omega
  have hb' : j - (j - b) = b := by omega
  rw [ha', hb', K.mul_comm]

private theorem sLinear_comm_iota (K : FieldData) {a b : Nat} (f : SLinearMap K a b)
    (v : Fin a → OddPoly K) (j : Fin b) :
    (f.toFun (fun i => (oddIota K (v i)).1) j, f.toFun (fun i => (oddIota K (v i)).2) j) =
      oddIota K (sLinearOnOdd K f v j) := by
  rw [sLinear_decomp K f (fun i => (oddIota K (v i)).1) j,
      sLinear_decomp K f (fun i => (oddIota K (v i)).2) j]
  apply Prod.ext
  · apply evenPoly_ext; intro r c
    rw [evenFinSum_coeff]
    change finSum K a (fun k => if hk : k < a then
      (poly2Mul K (poly2Neg K (poly2MulY K (v ⟨k, hk⟩).1)) (f.toFun (evenBasis K a ⟨k, hk⟩) j).1).coeff r c
      else K.zero) = (poly2Neg K (poly2MulY K (sLinearOnOdd K f v j).1)).coeff r c
    cases c with
    | zero =>
      rw [show (poly2Neg K (poly2MulY K (sLinearOnOdd K f v j).1)).coeff r 0 = K.zero from neg_zero K]
      apply finSum_zero; intro k hk
      simp only [hk, ↓reduceDIte]
      rw [poly2Mul_comm, poly2Mul_neg_right, poly2Mul_mulY_comm]
      exact neg_zero K
    | succ c' =>
      change _ = K.neg ((sLinearOnOdd K f v j).1.coeff r c')
      unfold sLinearOnOdd
      rw [oddFinSum_coeff]
      have hnegSum : ∀ (n : Nat) (h : Nat → K.Carrier),
          K.neg (finSum K n h) = finSum K n (fun k => K.neg (h k)) := by
        intro n h
        have hsum : K.add (finSum K n h) (finSum K n (fun k => K.neg (h k))) = K.zero := by
          rw [← finSum_add]
          apply finSum_zero; intro k _; exact K.add_neg _
        rw [K.add_comm] at hsum
        exact ((add_eq_zero_iff K _ _).mp hsum).symm
      rw [hnegSum]
      apply finSum_congr; intro k hk
      simp only [hk, ↓reduceDIte]
      rw [poly2Mul_comm, poly2Mul_neg_right, poly2Mul_mulY_comm]
      rfl
  · apply evenPoly_ext; intro r c
    rw [evenFinSum_coeff]
    cases r with
    | zero =>
      change finSum K a (fun k => if hk : k < a then
        (poly2Mul K (poly2MulX K (v ⟨k, hk⟩).1) (f.toFun (evenBasis K a ⟨k, hk⟩) j).1).coeff 0 c
        else K.zero) = K.zero
      apply finSum_zero; intro k hk
      simp only [hk, ↓reduceDIte]
      rw [poly2Mul_comm, poly2Mul_mulX_comm]; rfl
    | succ r' =>
      change _ = (sLinearOnOdd K f v j).1.coeff r' c
      unfold sLinearOnOdd
      rw [oddFinSum_coeff]
      apply finSum_congr; intro k hk
      simp only [hk, ↓reduceDIte]
      change (poly2Mul K (poly2MulX K (v ⟨k, hk⟩).1) (f.toFun (evenBasis K a ⟨k, hk⟩) j).1).coeff (r' + 1) c =
        (poly2Mul K (f.toFun (evenBasis K a ⟨k, hk⟩) j).1 (v ⟨k, hk⟩).1).coeff r' c
      rw [poly2Mul_comm, poly2Mul_mulX_comm]; rfl

private theorem sLinear_comm_pi (K : FieldData) {a b : Nat} (f : SLinearMap K a b)
    (w1 w2 : Fin a → EvenPoly K) (j : Fin b) :
    sLinearOnOdd K f (fun i => oddPi K (w1 i, w2 i)) j =
      oddPi K (f.toFun w1 j, f.toFun w2 j) := by
  apply oddPoly_ext; intro r c
  unfold sLinearOnOdd
  rw [oddFinSum_coeff]
  rw [sLinear_decomp K f w1 j, sLinear_decomp K f w2 j]
  change finSum K a (fun k => if hk : k < a then
    (poly2Mul K (f.toFun (evenBasis K a ⟨k, hk⟩) j).1
      (poly2Add K (poly2MulX K (w1 ⟨k, hk⟩).1) (poly2MulY K (w2 ⟨k, hk⟩).1))).coeff r c
    else K.zero) =
    K.add ((poly2MulX K (evenFinSum K a (fun i => evenMul K (w1 i) (f.toFun (evenBasis K a i) j))).1).coeff r c)
          ((poly2MulY K (evenFinSum K a (fun i => evenMul K (w2 i) (f.toFun (evenBasis K a i) j))).1).coeff r c)
  have h1 : (poly2MulX K (evenFinSum K a (fun i => evenMul K (w1 i) (f.toFun (evenBasis K a i) j))).1).coeff r c =
      finSum K a (fun k => if hk : k < a then
        (poly2Mul K (f.toFun (evenBasis K a ⟨k, hk⟩) j).1 (poly2MulX K (w1 ⟨k, hk⟩).1)).coeff r c
        else K.zero) := by
    cases r with
    | zero =>
      symm; apply finSum_zero; intro k hk
      simp only [hk, ↓reduceDIte]
      rw [poly2Mul_mulX_comm]; rfl
    | succ r' =>
      change (evenFinSum K a (fun i => evenMul K (w1 i) (f.toFun (evenBasis K a i) j))).1.coeff r' c = _
      rw [evenFinSum_coeff]
      apply finSum_congr; intro k hk
      simp only [hk, ↓reduceDIte]
      rw [poly2Mul_mulX_comm, poly2Mul_comm]; rfl
  have h2 : (poly2MulY K (evenFinSum K a (fun i => evenMul K (w2 i) (f.toFun (evenBasis K a i) j))).1).coeff r c =
      finSum K a (fun k => if hk : k < a then
        (poly2Mul K (f.toFun (evenBasis K a ⟨k, hk⟩) j).1 (poly2MulY K (w2 ⟨k, hk⟩).1)).coeff r c
        else K.zero) := by
    cases c with
    | zero =>
      symm; apply finSum_zero; intro k hk
      simp only [hk, ↓reduceDIte]
      rw [poly2Mul_mulY_comm]; rfl
    | succ c' =>
      change (evenFinSum K a (fun i => evenMul K (w2 i) (f.toFun (evenBasis K a i) j))).1.coeff r c' = _
      rw [evenFinSum_coeff]
      apply finSum_congr; intro k hk
      simp only [hk, ↓reduceDIte]
      rw [poly2Mul_mulY_comm, poly2Mul_comm]; rfl
  rw [h1, h2, ← finSum_add]
  apply finSum_congr; intro k hk
  simp only [hk, ↓reduceDIte]
  rw [poly2Mul_add_right]; rfl

private theorem sLinearOnOdd_comp_zero (K : FieldData) {a b c : Nat}
    (f : SLinearMap K b c) (g : SLinearMap K a b)
    (hfg : ∀ w, f.toFun (g.toFun w) = fun _ => evenZero K)
    (v : Fin a → OddPoly K) :
    sLinearOnOdd K f (sLinearOnOdd K g v) = fun _ => oddZero K := by
  funext k
  -- Use injectivity of oddIota!
  have hiota : oddIota K (sLinearOnOdd K f (sLinearOnOdd K g v) k) = oddIota K (oddZero K) := by
    rw [← sLinear_comm_iota K f (sLinearOnOdd K g v) k]
    have h1 : (fun j => (oddIota K (sLinearOnOdd K g v j)).1) = g.toFun (fun i => (oddIota K (v i)).1) := by
      funext j; exact (congrArg Prod.fst (sLinear_comm_iota K g v j)).symm
    have h2 : (fun j => (oddIota K (sLinearOnOdd K g v j)).2) = g.toFun (fun i => (oddIota K (v i)).2) := by
      funext j; exact (congrArg Prod.snd (sLinear_comm_iota K g v j)).symm
    rw [h1, h2, hfg, hfg]
    apply Prod.ext
    · apply evenPoly_ext; intro r s
      cases s with
      | zero => exact (neg_zero K).symm
      | succ s' => exact (neg_zero K).symm
    · apply evenPoly_ext; intro r s
      cases r with
      | zero => rfl
      | succ r' => rfl
  rcases part1a K with ⟨_, _, hinj, _, _, _⟩
  have hx : poly2MulX K (sLinearOnOdd K f (sLinearOnOdd K g v) k).1 = poly2MulX K (oddZero K).1 :=
    congrArg (fun p => p.2.1) hiota
  apply oddPoly_ext; intro r s
  exact congrArg (fun q : Poly2 K => q.coeff (r + 1) s) hx

private theorem part1b (K : FieldData) (m : Nat) (F : FiniteFreeResS K m) : False := by
  -- Extract ι, π properties
  have hiota_inj : ∀ c1 c2 : OddPoly K, oddIota K c1 = oddIota K c2 → c1 = c2 := by
    intro c1 c2 h
    have hx := congrArg (fun p => p.2.1) h
    apply oddPoly_ext; intro r s
    exact congrArg (fun q : Poly2 K => q.coeff (r + 1) s) hx
  have hpi_surj : ∀ c : OddPoly K, ∃ p : EvenPoly K × EvenPoly K, oddPi K p = c := by
    intro c
    let g : EvenPoly K := ⟨{
      coeff := fun i j => c.1.coeff (i + 1) j
      supp := by rcases c.1.supp with ⟨d, hd⟩; exact ⟨d, fun i j hij => hd (i + 1) j (by omega)⟩
    }, fun i j hij => c.2 (i + 1) j (by omega)⟩
    let h : EvenPoly K := ⟨{
      coeff := fun i j => match i with | 0 => c.1.coeff 0 (j + 1) | _ + 1 => K.zero
      supp := by
        rcases c.1.supp with ⟨d, hd⟩
        refine ⟨d, fun i j hij => ?_⟩
        cases i with | zero => exact hd 0 (j + 1) (by omega) | succ _ => rfl
    }, fun i j hij => by cases i with | zero => exact c.2 0 (j + 1) (by omega) | succ _ => rfl⟩
    refine ⟨(g, h), oddPoly_ext (fun i j => ?_)⟩
    cases i with
    | zero =>
      cases j with
      | zero => change K.add K.zero K.zero = c.1.coeff 0 0; rw [K.zero_add, c.2 0 0 rfl]
      | succ j' => exact K.zero_add _
    | succ i' =>
      cases j with
      | zero => exact add_zero K _
      | succ j' => exact add_zero K _
  have hexact_pi : ∀ p : EvenPoly K × EvenPoly K,
      oddPi K p = oddZero K → ∃ c : OddPoly K, oddIota K c = p := by
    intro p hp
    have h0 : koszulBeta K (p.1.1, p.2.1) = poly2Zero K := congrArg Subtype.val hp
    rcases (koszul_exact_mid K (p.1.1, p.2.1)).mp h0 with ⟨f, hf⟩
    have hfodd : IsOddPoly K f := by
      intro i j hij
      have hx : poly2MulX K f = p.2.1 := congrArg Prod.snd hf
      exact (congrArg (fun q : Poly2 K => q.coeff (i + 1) j) hx).trans (p.2.2 (i + 1) j (by omega))
    exact ⟨⟨f, hfodd⟩, Prod.ext (Subtype.ext (congrArg Prod.fst hf)) (Subtype.ext (congrArg Prod.snd hf))⟩
  have hpi_iota : ∀ c : OddPoly K, oddPi K (oddIota K c) = oddZero K := fun c =>
    Subtype.ext (koszulBeta_alpha K c.1)
  -- Step 1: Produce z0 ∈ M^{b_0} that is NOT in im(d_0 : M^{b_1} → M^{b_0}) (or z0 ≠ 0 if m = 0).
  rcases F.aug_surj K.one with ⟨v0, hv0⟩
  let z0 : Fin (F.rank ⟨0, by omega⟩) → OddPoly K := fun j =>
    ⟨poly2MulX K (v0 j).1, fun i r hir => by
      cases i with
      | zero => rfl
      | succ i' => exact (v0 j).2 i' r (by omega)⟩
  -- Define L(z) = ∑_j z_j.coeff 1 0 * aug(e_j)
  let L : (Fin (F.rank ⟨0, by omega⟩) → OddPoly K) → K.Carrier := fun z =>
    finSum K (F.rank ⟨0, by omega⟩) (fun j =>
      if hj : j < F.rank ⟨0, by omega⟩ then
        K.mul ((z ⟨j, hj⟩).1.coeff 1 0) (F.aug.toFun (evenBasis K (F.rank ⟨0, by omega⟩) ⟨j, hj⟩))
      else K.zero)
  have hLz0 : L z0 = K.one := by
    rw [← hv0, sEval_decomp K F.aug v0]
    apply finSum_congr; intro j hj
    simp only [hj, ↓reduceDIte]
    rfl
  -- If m = 0, immediate contradiction!
  cases m with
  | zero =>
    -- aug(ι(z0).2) = 0, so by exact_zero, ι(z0).2 = 0, hence z0 = 0, contradicting L z0 = 1!
    have haug0 : F.aug.toFun (fun j => (oddIota K (z0 j)).2) = K.zero := by
      rw [sEval_decomp K F.aug]
      apply finSum_zero; intro j hj
      simp only [hj, ↓reduceDIte]
      exact zero_mul K _
    rcases F.exact_zero (fun j => (oddIota K (z0 j)).2) haug0 with ⟨h0, _⟩ | ⟨_, hzero⟩
    · omega
    · have hz0_zero : z0 = fun _ => oddZero K := by
        funext j
        have h1 := congrFun hzero j
        apply oddPoly_ext; intro r s
        exact congrArg (fun q : EvenPoly K => q.1.coeff (r + 1) s) h1
      have hL0 : L z0 = K.zero := by
        rw [hz0_zero]
        apply finSum_zero; intro j hj
        simp only [hj, ↓reduceDIte]
        exact zero_mul K _
      exact K.one_ne_zero (hLz0.symm.trans hL0)
  | succ m' =>
    -- Show L(d_0(u)) = 0 for all u ∈ M^{b_1}
    have hLd0 : ∀ u : Fin (F.rank ⟨1, by omega⟩) → OddPoly K,
        L (sLinearOnOdd K (F.diff ⟨0, by omega⟩) u) = K.zero := by
      intro u
      dsimp only [L]
      have hterm : ∀ j, j < F.rank ⟨0, by omega⟩ →
          (if hj' : j < F.rank ⟨0, by omega⟩ then
            K.mul ((sLinearOnOdd K (F.diff ⟨0, by omega⟩) u ⟨j, hj'⟩).1.coeff 1 0)
              (F.aug.toFun (evenBasis K (F.rank ⟨0, by omega⟩) ⟨j, hj'⟩))
          else K.zero) =
          finSum K (F.rank ⟨1, by omega⟩) (fun i =>
            if hi : i < F.rank ⟨1, by omega⟩ then
              if hj' : j < F.rank ⟨0, by omega⟩ then
                K.mul ((u ⟨i, hi⟩).1.coeff 1 0)
                  (K.mul (evenEval0 K ((F.diff ⟨0, by omega⟩).toFun
                    (evenBasis K (F.rank ⟨1, by omega⟩) ⟨i, hi⟩) ⟨j, hj'⟩))
                    (F.aug.toFun (evenBasis K (F.rank ⟨0, by omega⟩) ⟨j, hj'⟩)))
              else K.zero
            else K.zero) := by
        intro j hj
        simp only [hj, ↓reduceDIte]
        unfold sLinearOnOdd
        rw [oddFinSum_coeff, ← finSum_mul_right]
        apply finSum_congr; intro i hi
        simp only [hi, ↓reduceDIte]
        change K.mul ((poly2Mul K ((F.diff ⟨0, by omega⟩).toFun
            (evenBasis K (F.rank ⟨1, by omega⟩) ⟨i, hi⟩) ⟨j, hj⟩).1 (u ⟨i, hi⟩).1).coeff 1 0) _ = _
        rw [poly2Mul_coeff_10, (u ⟨i, hi⟩).2 0 0 rfl, mul_zero, add_zero, K.mul_comm _ ((u ⟨i, hi⟩).1.coeff 1 0),
          K.mul_assoc]
        rfl
      rw [finSum_congr K _ _ _ hterm, finSum_swap]
      apply finSum_zero; intro i hi
      have hpull : finSum K (F.rank ⟨0, by omega⟩) (fun j =>
          if hi' : i < F.rank ⟨1, by omega⟩ then
            K.mul ((u ⟨i, hi'⟩).1.coeff 1 0)
              (if hj : j < F.rank ⟨0, by omega⟩ then
                K.mul (evenEval0 K ((F.diff ⟨0, by omega⟩).toFun
                  (evenBasis K (F.rank ⟨1, by omega⟩) ⟨i, hi'⟩) ⟨j, hj⟩))
                  (F.aug.toFun (evenBasis K (F.rank ⟨0, by omega⟩) ⟨j, hj⟩))
              else K.zero)
          else K.zero) = K.zero := by
        simp only [hi, ↓reduceDIte]
        rw [finSum_mul_left]
        have haug := sEval_decomp K F.aug ((F.diff ⟨0, by omega⟩).toFun (evenBasis K (F.rank ⟨1, by omega⟩) ⟨i, hi⟩))
        rw [F.diff_aug (by omega)] at haug
        rw [← haug, mul_zero]
      rw [← hpull]
      apply finSum_congr; intro j hj
      simp only [hi, hj, ↓reduceDIte]
    -- Not a 0-boundary!
    have hz0_nb : ¬ ∃ u : Fin (F.rank ⟨1, by omega⟩) → OddPoly K,
        sLinearOnOdd K (F.diff ⟨0, Nat.zero_lt_succ m'⟩) u = z0 := by
      rintro ⟨u, hu⟩
      have h0 := hLd0 u
      rw [hu, hLz0] at h0
      exact K.one_ne_zero h0
    -- Lift z0 to a 1-cycle z1 that is not a 1-boundary (if 1 < m'+1) or z1 ≠ 0 (if m' = 0)
    have haug1 : F.aug.toFun (fun j => (oddIota K (z0 j)).1) = K.zero := by
      rw [sEval_decomp K F.aug]; apply finSum_zero; intro j hj
      simp only [hj, ↓reduceDIte]
      change K.mul (K.neg K.zero) _ = K.zero; rw [neg_zero, zero_mul]
    have haug2 : F.aug.toFun (fun j => (oddIota K (z0 j)).2) = K.zero := by
      rw [sEval_decomp K F.aug]; apply finSum_zero; intro j hj
      simp only [hj, ↓reduceDIte]; exact zero_mul K _
    have hex1 : ∃ w1, (F.diff ⟨0, Nat.zero_lt_succ m'⟩).toFun w1 = fun j => (oddIota K (z0 j)).1 := by
      rcases F.exact_zero _ haug1 with ⟨_, w1, hw1⟩ | ⟨h0, _⟩
      · exact ⟨w1, hw1⟩
      · omega
    have hex2 : ∃ w2, (F.diff ⟨0, Nat.zero_lt_succ m'⟩).toFun w2 = fun j => (oddIota K (z0 j)).2 := by
      rcases F.exact_zero _ haug2 with ⟨_, w2, hw2⟩ | ⟨h0, _⟩
      · exact ⟨w2, hw2⟩
      · omega
    rcases hex1 with ⟨w1, hw1⟩
    rcases hex2 with ⟨w2, hw2⟩
    let z1 : Fin (F.rank ⟨1, by omega⟩) → OddPoly K := fun i => oddPi K (w1 i, w2 i)
    have hz1_cyc : sLinearOnOdd K (F.diff ⟨0, by omega⟩) z1 = fun _ => oddZero K := by
      funext j
      rw [sLinear_comm_pi, hw1, hw2]
      exact hpi_iota (z0 j)
    -- Helper: if z_q is a q-cycle (q ≥ 1) and z_q is NOT a q-boundary (or q = m'+1 and z_q ≠ 0)...
    -- Wait: let's prove by induction on q (1 ≤ q ≤ m' + 1) that:
    -- ∃ z_q, d_{q-1}(z_q) = 0 ∧ (∀ hq : q < m' + 1, ¬ ∃ u, d_q(u) = z_q) ∧ z_q ≠ 0
    have hz1_ne : z1 ≠ fun _ => oddZero K := by
      intro hzero
      have hhex : ∀ i, ∃ c, oddIota K c = (w1 i, w2 i) := fun i =>
        hexact_pi (w1 i, w2 i) (congrFun hzero i)
      let u : Fin (F.rank ⟨1, by omega⟩) → OddPoly K := fun i => Classical.choose (hhex i)
      have hu : ∀ i, oddIota K (u i) = (w1 i, w2 i) := fun i => Classical.choose_spec (hhex i)
      apply hz0_nb
      refine ⟨u, funext (fun j => ?_)⟩
      apply hiota_inj
      rw [← sLinear_comm_iota K (F.diff ⟨0, by omega⟩) u j]
      have h1 : (fun i => (oddIota K (u i)).1) = w1 := funext (fun i => congrArg Prod.fst (hu i))
      have h2 : (fun i => (oddIota K (u i)).2) = w2 := funext (fun i => congrArg Prod.snd (hu i))
      rw [h1, h2, hw1, hw2]
    have hz1_nb : ∀ (h1lt : 1 < m' + 1), ¬ ∃ u, sLinearOnOdd K (F.diff ⟨1, h1lt⟩) u = z1 := by
      intro h1lt ⟨u, hu⟩
      have hlift : ∀ k, ∃ p, oddPi K p = u k := fun k => hpi_surj (u k)
      let p1 : Fin (F.rank ⟨2, by omega⟩) → EvenPoly K := fun k => (Classical.choose (hlift k)).1
      let p2 : Fin (F.rank ⟨2, by omega⟩) → EvenPoly K := fun k => (Classical.choose (hlift k)).2
      have hp : ∀ k, oddPi K (p1 k, p2 k) = u k := fun k => Classical.choose_spec (hlift k)
      let d1p1 := (F.diff ⟨1, h1lt⟩).toFun p1
      let d1p2 := (F.diff ⟨1, h1lt⟩).toFun p2
      -- w1 - d1p1 and w2 - d1p2 have π = z1 - d1(u) = 0!
      have hsub_pi : ∀ i, oddPi K (evenAdd K (w1 i) (evenNeg K (d1p1 i)),
          evenAdd K (w2 i) (evenNeg K (d1p2 i))) = oddZero K := by
        intro i
        have hdu : oddPi K (d1p1 i, d1p2 i) = z1 i := by
          rw [← sLinear_comm_pi K (F.diff ⟨1, h1lt⟩) p1 p2 i]
          have : (fun k => oddPi K (p1 k, p2 k)) = u := funext hp
          rw [this, hu]
        apply oddPoly_ext; intro r s
        have h1 : (oddPi K (evenAdd K (w1 i) (evenNeg K (d1p1 i)),
            evenAdd K (w2 i) (evenNeg K (d1p2 i)))).1.coeff r s =
            K.add ((oddPi K (w1 i, w2 i)).1.coeff r s) (K.neg ((oddPi K (d1p1 i, d1p2 i)).1.coeff r s)) := by
          cases r with
          | zero =>
            cases s with
            | zero =>
              change K.add K.zero K.zero = K.add (K.add K.zero K.zero) (K.neg (K.add K.zero K.zero))
              rw [K.zero_add, neg_zero, K.zero_add]
            | succ s' =>
              change K.add K.zero (K.add ((w2 i).1.coeff 0 s') (K.neg ((d1p2 i).1.coeff 0 s'))) =
                K.add (K.add K.zero ((w2 i).1.coeff 0 s')) (K.neg (K.add K.zero ((d1p2 i).1.coeff 0 s')))
              rw [K.zero_add, K.zero_add, K.zero_add]
          | succ r' =>
            cases s with
            | zero =>
              change K.add (K.add ((w1 i).1.coeff r' 0) (K.neg ((d1p1 i).1.coeff r' 0))) K.zero =
                K.add (K.add ((w1 i).1.coeff r' 0) K.zero) (K.neg (K.add ((d1p1 i).1.coeff r' 0) K.zero))
              rw [add_zero, add_zero, add_zero]
            | succ s' =>
              change K.add (K.add ((w1 i).1.coeff r' (s' + 1)) (K.neg ((d1p1 i).1.coeff r' (s' + 1))))
                (K.add ((w2 i).1.coeff (r' + 1) s') (K.neg ((d1p2 i).1.coeff (r' + 1) s'))) =
                K.add (K.add ((w1 i).1.coeff r' (s' + 1)) ((w2 i).1.coeff (r' + 1) s'))
                  (K.neg (K.add ((d1p1 i).1.coeff r' (s' + 1)) ((d1p2 i).1.coeff (r' + 1) s')))
              have hneg_add : ∀ x y : K.Carrier, K.neg (K.add x y) = K.add (K.neg x) (K.neg y) := by
                intro x y
                have hs : K.add (K.add x y) (K.add (K.neg x) (K.neg y)) = K.zero := by
                  rw [K.add_assoc, ← K.add_assoc y, K.add_comm y (K.neg x), K.add_assoc (K.neg x),
                    K.add_neg, add_zero, K.add_neg]
                rw [K.add_comm] at hs
                exact ((add_eq_zero_iff K _ _).mp hs).symm
              rw [hneg_add, K.add_assoc, K.add_assoc, ← K.add_assoc (K.neg ((d1p1 i).1.coeff r' (s' + 1))),
                K.add_comm (K.neg ((d1p1 i).1.coeff r' (s' + 1))) ((w2 i).1.coeff (r' + 1) s'),
                K.add_assoc]
        rw [h1, hdu, K.add_neg]; rfl
      have hhex : ∀ i, ∃ c, oddIota K c = (evenAdd K (w1 i) (evenNeg K (d1p1 i)),
          evenAdd K (w2 i) (evenNeg K (d1p2 i))) := fun i => hexact_pi _ (hsub_pi i)
      let v : Fin (F.rank ⟨1, by omega⟩) → OddPoly K := fun i => Classical.choose (hhex i)
      have hv : ∀ i, oddIota K (v i) = _ := fun i => Classical.choose_spec (hhex i)
      apply hz0_nb
      refine ⟨v, funext (fun j => ?_)⟩
      apply hiota_inj
      rw [← sLinear_comm_iota K (F.diff ⟨0, by omega⟩) v j]
      have h1 : (F.diff ⟨0, by omega⟩).toFun (fun i => (oddIota K (v i)).1) j = (oddIota K (z0 j)).1 := by
        have hv1 : (fun i => (oddIota K (v i)).1) = fun i => evenAdd K (w1 i) (evenNeg K (d1p1 i)) :=
          funext (fun i => congrArg Prod.fst (hv i))
        rw [hv1, (F.diff ⟨0, by omega⟩).map_add, hw1]
        have hd0neg : (F.diff ⟨0, by omega⟩).toFun (fun i => evenNeg K (d1p1 i)) j = evenZero K := by
          have hadd := (F.diff ⟨0, by omega⟩).map_add d1p1 (fun i => evenNeg K (d1p1 i)) j
          have hsum0 : (fun i => evenAdd K (d1p1 i) (evenNeg K (d1p1 i))) = fun _ => evenZero K := by
            funext i; apply evenPoly_ext; intro r s; exact K.add_neg _
          rw [hsum0, (F.diff ⟨0, by omega⟩).map_zero j, congrFun (F.diff_sq ⟨0, by omega⟩ h1lt p1) j] at hadd
          apply evenPoly_ext; intro r s
          have h0 := congrArg (fun q : EvenPoly K => q.1.coeff r s) hadd.symm
          change K.add K.zero _ = K.zero at h0
          rw [K.zero_add] at h0; exact h0
        rw [hd0neg]; apply evenPoly_ext; intro r s; exact add_zero K _
      have h2 : (F.diff ⟨0, by omega⟩).toFun (fun i => (oddIota K (v i)).2) j = (oddIota K (z0 j)).2 := by
        have hv2 : (fun i => (oddIota K (v i)).2) = fun i => evenAdd K (w2 i) (evenNeg K (d1p2 i)) :=
          funext (fun i => congrArg Prod.snd (hv i))
        rw [hv2, (F.diff ⟨0, by omega⟩).map_add, hw2]
        have hd0neg : (F.diff ⟨0, by omega⟩).toFun (fun i => evenNeg K (d1p2 i)) j = evenZero K := by
          have hadd := (F.diff ⟨0, by omega⟩).map_add d1p2 (fun i => evenNeg K (d1p2 i)) j
          have hsum0 : (fun i => evenAdd K (d1p2 i) (evenNeg K (d1p2 i))) = fun _ => evenZero K := by
            funext i; apply evenPoly_ext; intro r s; exact K.add_neg _
          rw [hsum0, (F.diff ⟨0, by omega⟩).map_zero j, congrFun (F.diff_sq ⟨0, by omega⟩ h1lt p2) j] at hadd
          apply evenPoly_ext; intro r s
          have h0 := congrArg (fun q : EvenPoly K => q.1.coeff r s) hadd.symm
          change K.add K.zero _ = K.zero at h0
          rw [K.zero_add] at h0; exact h0
        rw [hd0neg]; apply evenPoly_ext; intro r s; exact add_zero K _
      exact Prod.ext h1 h2
    -- Now induct on k from 0 up to m' (representing degree k + 1)!
    have hstep : ∀ (k : Nat) (hk : k ≤ m'),
        ∃ z : Fin (F.rank ⟨k + 1, by omega⟩) → OddPoly K,
          sLinearOnOdd K (F.diff ⟨k, by omega⟩) z = (fun _ => oddZero K) ∧
          (∀ hklt : k + 1 < m' + 1, ¬ ∃ u, sLinearOnOdd K (F.diff ⟨k + 1, hklt⟩) u = z) ∧
          z ≠ fun _ => oddZero K := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨z1, hz1_cyc, hz1_nb, hz1_ne⟩
      | succ k' ih =>
        intro hk
        rcases ih (by omega) with ⟨zq, hzq_cyc, hzq_nb, _⟩
        have hqlt : k' + 1 < m' + 1 := by omega
        have hcyc1 : (F.diff ⟨k', by omega⟩).toFun (fun i => (oddIota K (zq i)).1) = fun _ => evenZero K := by
          funext j
          have h1 := congrArg Prod.fst (sLinear_comm_iota K (F.diff ⟨k', by omega⟩) zq j)
          dsimp only at h1
          rw [h1, congrFun hzq_cyc j]
          apply evenPoly_ext; intro r s
          cases s with | zero => exact neg_zero K | succ _ => exact neg_zero K
        have hcyc2 : (F.diff ⟨k', by omega⟩).toFun (fun i => (oddIota K (zq i)).2) = fun _ => evenZero K := by
          funext j
          have h2 := congrArg Prod.snd (sLinear_comm_iota K (F.diff ⟨k', by omega⟩) zq j)
          dsimp only at h2
          rw [h2, congrFun hzq_cyc j]
          apply evenPoly_ext; intro r s
          cases r with | zero => rfl | succ _ => rfl
        rcases F.exact_mid ⟨k', by omega⟩ hqlt _ hcyc1 with ⟨w1', hw1'⟩
        rcases F.exact_mid ⟨k', by omega⟩ hqlt _ hcyc2 with ⟨w2', hw2'⟩
        let zq1 : Fin (F.rank ⟨k' + 2, by omega⟩) → OddPoly K := fun i => oddPi K (w1' i, w2' i)
        have hzq1_cyc : sLinearOnOdd K (F.diff ⟨k' + 1, hqlt⟩) zq1 = fun _ => oddZero K := by
          funext j; rw [sLinear_comm_pi, hw1', hw2']; exact hpi_iota (zq j)
        have hzq1_ne : zq1 ≠ fun _ => oddZero K := by
          intro hzero
          have hhex : ∀ i, ∃ c, oddIota K c = (w1' i, w2' i) := fun i =>
            hexact_pi (w1' i, w2' i) (congrFun hzero i)
          let u : Fin (F.rank ⟨k' + 2, by omega⟩) → OddPoly K := fun i => Classical.choose (hhex i)
          have hu : ∀ i, oddIota K (u i) = (w1' i, w2' i) := fun i => Classical.choose_spec (hhex i)
          apply hzq_nb hqlt
          refine ⟨u, funext (fun j => ?_)⟩
          apply hiota_inj
          rw [← sLinear_comm_iota K (F.diff ⟨k' + 1, hqlt⟩) u j]
          have h1 : (fun i => (oddIota K (u i)).1) = w1' := funext (fun i => congrArg Prod.fst (hu i))
          have h2 : (fun i => (oddIota K (u i)).2) = w2' := funext (fun i => congrArg Prod.snd (hu i))
          rw [h1, h2, hw1', hw2']
        have hzq1_nb : ∀ hq1lt : k' + 2 < m' + 1,
            ¬ ∃ u, sLinearOnOdd K (F.diff ⟨k' + 2, hq1lt⟩) u = zq1 := by
          intro hq1lt ⟨u, hu⟩
          have hlift : ∀ r, ∃ p, oddPi K p = u r := fun r => hpi_surj (u r)
          let p1 : Fin (F.rank ⟨k' + 3, by omega⟩) → EvenPoly K := fun r => (Classical.choose (hlift r)).1
          let p2 : Fin (F.rank ⟨k' + 3, by omega⟩) → EvenPoly K := fun r => (Classical.choose (hlift r)).2
          have hp : ∀ r, oddPi K (p1 r, p2 r) = u r := fun r => Classical.choose_spec (hlift r)
          let d1p1 := (F.diff ⟨k' + 2, hq1lt⟩).toFun p1
          let d1p2 := (F.diff ⟨k' + 2, hq1lt⟩).toFun p2
          have hsub_pi : ∀ i, oddPi K (evenAdd K (w1' i) (evenNeg K (d1p1 i)),
              evenAdd K (w2' i) (evenNeg K (d1p2 i))) = oddZero K := by
            intro i
            have hdu : oddPi K (d1p1 i, d1p2 i) = zq1 i := by
              rw [← sLinear_comm_pi K (F.diff ⟨k' + 2, hq1lt⟩) p1 p2 i]
              have : (fun r => oddPi K (p1 r, p2 r)) = u := funext hp
              rw [this, hu]
            apply oddPoly_ext; intro r s
            have h1 : (oddPi K (evenAdd K (w1' i) (evenNeg K (d1p1 i)),
                evenAdd K (w2' i) (evenNeg K (d1p2 i)))).1.coeff r s =
                K.add ((oddPi K (w1' i, w2' i)).1.coeff r s) (K.neg ((oddPi K (d1p1 i, d1p2 i)).1.coeff r s)) := by
              cases r with
              | zero =>
                cases s with
                | zero =>
                  change K.add K.zero K.zero = K.add (K.add K.zero K.zero) (K.neg (K.add K.zero K.zero))
                  rw [K.zero_add, neg_zero, K.zero_add]
                | succ s' =>
                  change K.add K.zero (K.add ((w2' i).1.coeff 0 s') (K.neg ((d1p2 i).1.coeff 0 s'))) =
                    K.add (K.add K.zero ((w2' i).1.coeff 0 s')) (K.neg (K.add K.zero ((d1p2 i).1.coeff 0 s')))
                  rw [K.zero_add, K.zero_add, K.zero_add]
              | succ r' =>
                cases s with
                | zero =>
                  change K.add (K.add ((w1' i).1.coeff r' 0) (K.neg ((d1p1 i).1.coeff r' 0))) K.zero =
                    K.add (K.add ((w1' i).1.coeff r' 0) K.zero) (K.neg (K.add ((d1p1 i).1.coeff r' 0) K.zero))
                  rw [add_zero, add_zero, add_zero]
                | succ s' =>
                  change K.add (K.add ((w1' i).1.coeff r' (s' + 1)) (K.neg ((d1p1 i).1.coeff r' (s' + 1))))
                    (K.add ((w2' i).1.coeff (r' + 1) s') (K.neg ((d1p2 i).1.coeff (r' + 1) s'))) =
                    K.add (K.add ((w1' i).1.coeff r' (s' + 1)) ((w2' i).1.coeff (r' + 1) s'))
                      (K.neg (K.add ((d1p1 i).1.coeff r' (s' + 1)) ((d1p2 i).1.coeff (r' + 1) s')))
                  have hneg_add : ∀ x y : K.Carrier, K.neg (K.add x y) = K.add (K.neg x) (K.neg y) := by
                    intro x y
                    have hs : K.add (K.add x y) (K.add (K.neg x) (K.neg y)) = K.zero := by
                      rw [K.add_assoc, ← K.add_assoc y, K.add_comm y (K.neg x), K.add_assoc (K.neg x),
                        K.add_neg, add_zero, K.add_neg]
                    rw [K.add_comm] at hs
                    exact ((add_eq_zero_iff K _ _).mp hs).symm
                  rw [hneg_add, K.add_assoc, K.add_assoc, ← K.add_assoc (K.neg ((d1p1 i).1.coeff r' (s' + 1))),
                    K.add_comm (K.neg ((d1p1 i).1.coeff r' (s' + 1))) ((w2' i).1.coeff (r' + 1) s'),
                    K.add_assoc]
            rw [h1, hdu, K.add_neg]; rfl
          have hhex : ∀ i, ∃ c, oddIota K c = (evenAdd K (w1' i) (evenNeg K (d1p1 i)),
              evenAdd K (w2' i) (evenNeg K (d1p2 i))) := fun i => hexact_pi _ (hsub_pi i)
          let v : Fin (F.rank ⟨k' + 2, by omega⟩) → OddPoly K := fun i => Classical.choose (hhex i)
          have hv : ∀ i, oddIota K (v i) = _ := fun i => Classical.choose_spec (hhex i)
          apply hzq_nb hqlt
          refine ⟨v, funext (fun j => ?_)⟩
          apply hiota_inj
          rw [← sLinear_comm_iota K (F.diff ⟨k' + 1, hqlt⟩) v j]
          have h1 : (F.diff ⟨k' + 1, hqlt⟩).toFun (fun i => (oddIota K (v i)).1) j = (oddIota K (zq j)).1 := by
            have hv1 : (fun i => (oddIota K (v i)).1) = fun i => evenAdd K (w1' i) (evenNeg K (d1p1 i)) :=
              funext (fun i => congrArg Prod.fst (hv i))
            rw [hv1, (F.diff ⟨k' + 1, hqlt⟩).map_add, hw1']
            have hd0neg : (F.diff ⟨k' + 1, hqlt⟩).toFun (fun i => evenNeg K (d1p1 i)) j = evenZero K := by
              have hadd := (F.diff ⟨k' + 1, hqlt⟩).map_add d1p1 (fun i => evenNeg K (d1p1 i)) j
              have hsum0 : (fun i => evenAdd K (d1p1 i) (evenNeg K (d1p1 i))) = fun _ => evenZero K := by
                funext i; apply evenPoly_ext; intro r s; exact K.add_neg _
              rw [hsum0, (F.diff ⟨k' + 1, hqlt⟩).map_zero j,
                congrFun (F.diff_sq ⟨k' + 1, hqlt⟩ hq1lt p1) j] at hadd
              apply evenPoly_ext; intro r s
              have h0 := congrArg (fun q : EvenPoly K => q.1.coeff r s) hadd.symm
              change K.add K.zero _ = K.zero at h0
              rw [K.zero_add] at h0; exact h0
            rw [hd0neg]; apply evenPoly_ext; intro r s; exact add_zero K _
          have h2 : (F.diff ⟨k' + 1, hqlt⟩).toFun (fun i => (oddIota K (v i)).2) j = (oddIota K (zq j)).2 := by
            have hv2 : (fun i => (oddIota K (v i)).2) = fun i => evenAdd K (w2' i) (evenNeg K (d1p2 i)) :=
              funext (fun i => congrArg Prod.snd (hv i))
            rw [hv2, (F.diff ⟨k' + 1, hqlt⟩).map_add, hw2']
            have hd0neg : (F.diff ⟨k' + 1, hqlt⟩).toFun (fun i => evenNeg K (d1p2 i)) j = evenZero K := by
              have hadd := (F.diff ⟨k' + 1, hqlt⟩).map_add d1p2 (fun i => evenNeg K (d1p2 i)) j
              have hsum0 : (fun i => evenAdd K (d1p2 i) (evenNeg K (d1p2 i))) = fun _ => evenZero K := by
                funext i; apply evenPoly_ext; intro r s; exact K.add_neg _
              rw [hsum0, (F.diff ⟨k' + 1, hqlt⟩).map_zero j,
                congrFun (F.diff_sq ⟨k' + 1, hqlt⟩ hq1lt p2) j] at hadd
              apply evenPoly_ext; intro r s
              have h0 := congrArg (fun q : EvenPoly K => q.1.coeff r s) hadd.symm
              change K.add K.zero _ = K.zero at h0
              rw [K.zero_add] at h0; exact h0
            rw [hd0neg]; apply evenPoly_ext; intro r s; exact add_zero K _
          exact Prod.ext h1 h2
        exact ⟨zq1, hzq1_cyc, hzq1_nb, hzq1_ne⟩
    -- Evaluate at k = m': z_top is a non-zero cycle, contradicting injective_top!
    rcases hstep m' (Nat.le_refl _) with ⟨ztop, htop_cyc, _, htop_ne⟩
    have hcyc2 : (F.diff ⟨m', by omega⟩).toFun (fun i => (oddIota K (ztop i)).2) = fun _ => evenZero K := by
      funext j
      have h2 := congrArg Prod.snd (sLinear_comm_iota K (F.diff ⟨m', by omega⟩) ztop j)
      dsimp only at h2
      rw [h2, congrFun htop_cyc j]
      apply evenPoly_ext; intro r s
      cases r with | zero => rfl | succ _ => rfl
    have hzero2 := F.injective_top (by omega) _ hcyc2
    apply htop_ne
    funext i
    have h1 := congrFun hzero2 i
    apply oddPoly_ext; intro r s
    exact congrArg (fun q : EvenPoly K => q.1.coeff (r + 1) s) h1

/-! ## Section 5: Part 3 — `FiniteFreeStackRes K m → False` -/

private def evenPart (K : FieldData) (f : Poly2 K) : EvenPoly K :=
  ⟨{
    coeff := fun i j => if (i + j) % 2 = 0 then f.coeff i j else K.zero
    supp := by
      rcases f.supp with ⟨d, hd⟩
      refine ⟨d, fun i j hij => ?_⟩
      split
      · exact hd i j hij
      · rfl
  }, fun i j hij => by
    have : ¬ ((i + j) % 2 = 0) := by omega
    simp [this]⟩

private def oddPart (K : FieldData) (f : Poly2 K) : OddPoly K :=
  ⟨{
    coeff := fun i j => if (i + j) % 2 = 1 then f.coeff i j else K.zero
    supp := by
      rcases f.supp with ⟨d, hd⟩
      refine ⟨d, fun i j hij => ?_⟩
      split
      · exact hd i j hij
      · rfl
  }, fun i j hij => by
    have : ¬ ((i + j) % 2 = 1) := by omega
    simp [this]⟩

private theorem even_add_odd_part (K : FieldData) (f : Poly2 K) :
    poly2Add K (evenPart K f).1 (oddPart K f).1 = f := by
  apply poly2_ext; intro i j
  change K.add (if (i + j) % 2 = 0 then f.coeff i j else K.zero)
    (if (i + j) % 2 = 1 then f.coeff i j else K.zero) = f.coeff i j
  by_cases h : (i + j) % 2 = 0
  · simp [h, add_zero]
  · have h1 : (i + j) % 2 = 1 := by omega
    simp [h1, K.zero_add]

private theorem stackFreeMap_preserves_odd (K : FieldData) {a b : Nat} (f : StackFreeMap K a b)
    (v : Fin a → Poly2 K) (hv : ∀ i, IsOddPoly K (v i)) (j : Fin b) :
    IsOddPoly K (f.toFun v j) := by
  have hxeven : ∀ i, IsEvenPoly K (poly2Mul K (poly2X K) (v i)) := by
    intro i r s hrs
    rw [poly2Mul_mulX_left]
    cases r with
    | zero => rfl
    | succ r' => exact hv i r' s (by omega)
  have hfx := f.preserves_even (fun i => poly2Mul K (poly2X K) (v i)) hxeven j
  rw [f.map_smul (poly2X K) v j, poly2Mul_mulX_left] at hfx
  intro r s hrs
  exact hfx (r + 1) s (by omega)

private theorem part3 (K : FieldData) (m : Nat) (R : FiniteFreeStackRes K m) : False := by
  -- Restrict R to a FiniteFreeResS K m!
  let F : FiniteFreeResS K m := {
    rank := R.rank
    diff := fun q => {
      toFun := fun v j => ⟨(R.diff q).toFun (fun i => (v i).1) j,
        (R.diff q).preserves_even (fun i => (v i).1) (fun i => (v i).2) j⟩
      map_zero := fun j => Subtype.ext ((R.diff q).map_zero j)
      map_add := fun v w j => Subtype.ext ((R.diff q).map_add (fun i => (v i).1) (fun i => (w i).1) j)
      map_smul := fun s v j => Subtype.ext ((R.diff q).map_smul s.1 (fun i => (v i).1) j)
    }
    aug := {
      toFun := fun v => R.aug.toFun (fun i => (v i).1)
      map_zero := R.aug.map_zero
      map_add := fun v w => R.aug.map_add (fun i => (v i).1) (fun i => (w i).1)
      map_smul := fun s v => R.aug.map_smul s.1 (fun i => (v i).1)
    }
    aug_surj := fun c => by
      rcases R.aug_surj c with ⟨v, hv⟩
      refine ⟨fun i => evenPart K (v i), ?_⟩
      have hdecomp : v = fun i => poly2Add K (evenPart K (v i)).1 (oddPart K (v i)).1 :=
        funext (fun i => (even_add_odd_part K (v i)).symm)
      rw [hdecomp, R.aug.map_add, R.aug.vanishes_odd (fun i => (oddPart K (v i)).1) (fun i => (oddPart K (v i)).2),
        add_zero] at hv
      exact hv
    exact_zero := fun v hv => by
      rcases R.exact_zero (fun i => (v i).1) hv with ⟨h0, w, hw⟩ | ⟨hm0, hz⟩
      · left
        refine ⟨h0, fun i => evenPart K (w i), funext (fun j => Subtype.ext ?_)⟩
        have hdecomp : w = fun i => poly2Add K (evenPart K (w i)).1 (oddPart K (w i)).1 :=
          funext (fun i => (even_add_odd_part K (w i)).symm)
        have hj := congrFun hw j
        rw [hdecomp, (R.diff ⟨0, h0⟩).map_add] at hj
        have hodd := stackFreeMap_preserves_odd K (R.diff ⟨0, h0⟩)
          (fun i => (oddPart K (w i)).1) (fun i => (oddPart K (w i)).2) j
        have heven := (R.diff ⟨0, h0⟩).preserves_even
          (fun i => (evenPart K (w i)).1) (fun i => (evenPart K (w i)).2) j
        apply poly2_ext; intro r s
        by_cases hp : (r + s) % 2 = 0
        · have h1 := congrArg (fun q : Poly2 K => q.coeff r s) hj
          change K.add _ _ = _ at h1
          rw [hodd r s hp, add_zero] at h1
          exact h1
        · have hp1 : (r + s) % 2 = 1 := by omega
          rw [heven r s hp1, (v j).2 r s hp1]
      · right
        exact ⟨hm0, funext (fun j => Subtype.ext (congrFun hz j))⟩
    diff_aug := fun h0 w => R.diff_aug h0 (fun i => (w i).1)
    diff_sq := fun q hq w => funext (fun j => Subtype.ext (congrFun (R.diff_sq q hq (fun i => (w i).1)) j))
    exact_mid := fun q hq v hv => by
      rcases R.exact_mid q hq (fun i => (v i).1) (funext (fun j => congrArg Subtype.val (congrFun hv j))) with ⟨w, hw⟩
      refine ⟨fun i => evenPart K (w i), funext (fun j => Subtype.ext ?_)⟩
      have hdecomp : w = fun i => poly2Add K (evenPart K (w i)).1 (oddPart K (w i)).1 :=
        funext (fun i => (even_add_odd_part K (w i)).symm)
      have hj := congrFun hw j
      rw [hdecomp, (R.diff ⟨q.1 + 1, hq⟩).map_add] at hj
      have hodd := stackFreeMap_preserves_odd K (R.diff ⟨q.1 + 1, hq⟩)
        (fun i => (oddPart K (w i)).1) (fun i => (oddPart K (w i)).2) j
      have heven := (R.diff ⟨q.1 + 1, hq⟩).preserves_even
        (fun i => (evenPart K (w i)).1) (fun i => (evenPart K (w i)).2) j
      apply poly2_ext; intro r s
      by_cases hp : (r + s) % 2 = 0
      · have h1 := congrArg (fun q : Poly2 K => q.coeff r s) hj
        change K.add _ _ = _ at h1
        rw [hodd r s hp, add_zero] at h1
        exact h1
      · have hp1 : (r + s) % 2 = 1 := by omega
        rw [heven r s hp1, (v j).2 r s hp1]
    injective_top := fun h0 v hv => by
      have hz := R.injective_top h0 (fun i => (v i).1)
        (funext (fun j => congrArg Subtype.val (congrFun hv j)))
      exact funext (fun i => Subtype.ext (congrFun hz i))
  }
  exact part1b K m F

/-! ## Section 6: Part 2 — Equivariant Koszul Complex on `X_n = [A^2 / μ_n]` -/

private theorem part2 (K : FieldData) (n : Nat) (hn : 2 ≤ n) (χ : Fin n) :
    (∀ w f, IsEquivHomog K n χ w f →
      IsEquivHomog K n (shiftPlus n hn χ) w (koszulAlpha K f).1 ∧
      IsEquivHomog K n (shiftMinus n hn χ) w (koszulAlpha K f).2) ∧
    (∀ w g h, IsEquivHomog K n (shiftPlus n hn χ) w g →
      IsEquivHomog K n (shiftMinus n hn χ) w h →
      IsEquivHomog K n χ w (koszulBeta K (g, h))) ∧
    (∀ f1 f2, koszulAlpha K f1 = koszulAlpha K f2 → f1 = f2) ∧
    (∀ p, koszulBeta K p = poly2Zero K ↔ ∃ f, koszulAlpha K f = p) ∧
    (∀ f, koszulEps K f = K.zero ↔ ∃ p, koszulBeta K p = f) ∧
    (∀ c, ∃ f, IsEquivHomog K n χ χ f ∧ koszulEps K f = c) := by
  refine ⟨?_, ?_, koszulAlpha_inj K, koszul_exact_mid K, koszul_exact_zero K, ?_⟩
  · intro w f hf
    constructor
    · intro i j hij
      cases j with
      | zero => exact neg_zero K
      | succ j' =>
        change K.neg (f.coeff i j') = K.zero
        have hmod : (i + (n - 1) * j' + χ.1) % n = (i + (n - 1) * (j' + 1) + (χ.1 + 1) % n) % n := by
          have h1 : (i + (n - 1) * (j' + 1) + (χ.1 + 1) % n) % n =
              (i + (n - 1) * (j' + 1) + (χ.1 + 1)) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1]
          have h2 : i + (n - 1) * (j' + 1) + (χ.1 + 1) = (i + (n - 1) * j' + χ.1) + n := by
            rw [Nat.mul_succ]; omega
          rw [h2, Nat.add_mod_right]
        rw [hf i j' (by rw [hmod]; exact hij), neg_zero]
    · intro i j hij
      cases i with
      | zero => rfl
      | succ i' =>
        have hmod : (i' + (n - 1) * j + χ.1) % n = ((i' + 1) + (n - 1) * j + (χ.1 + (n - 1)) % n) % n := by
          have h1 : ((i' + 1) + (n - 1) * j + (χ.1 + (n - 1)) % n) % n =
              ((i' + 1) + (n - 1) * j + (χ.1 + (n - 1))) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1]
          have h2 : (i' + 1) + (n - 1) * j + (χ.1 + (n - 1)) = (i' + (n - 1) * j + χ.1) + n := by omega
          rw [h2, Nat.add_mod_right]
        exact hf i' j (by rw [hmod]; exact hij)
  · intro w g h hg hh i j hij
    change K.add ((poly2MulX K g).coeff i j) ((poly2MulY K h).coeff i j) = K.zero
    have h1 : (poly2MulX K g).coeff i j = K.zero := by
      cases i with
      | zero => rfl
      | succ i' =>
        have hmod : (i' + (n - 1) * j + (χ.1 + 1) % n) % n = ((i' + 1) + (n - 1) * j + χ.1) % n := by
          have ha : (i' + (n - 1) * j + (χ.1 + 1) % n) % n =
              (i' + (n - 1) * j + (χ.1 + 1)) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [ha]
          have hb : i' + (n - 1) * j + (χ.1 + 1) = (i' + 1) + (n - 1) * j + χ.1 := by omega
          rw [hb]
        exact hg i' j (by dsimp only [shiftPlus]; rw [hmod]; exact hij)
    have h2 : (poly2MulY K h).coeff i j = K.zero := by
      cases j with
      | zero => rfl
      | succ j' =>
        have hmod : (i + (n - 1) * j' + (χ.1 + (n - 1)) % n) % n = (i + (n - 1) * (j' + 1) + χ.1) % n := by
          have ha : (i + (n - 1) * j' + (χ.1 + (n - 1)) % n) % n =
              (i + (n - 1) * j' + (χ.1 + (n - 1))) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [ha]
          have hb : i + (n - 1) * j' + (χ.1 + (n - 1)) = i + (n - 1) * (j' + 1) + χ.1 := by
            rw [Nat.mul_succ]; omega
          rw [hb]
        exact hh i j' (by dsimp only [shiftMinus]; rw [hmod]; exact hij)
    rw [h1, h2, K.zero_add]
  · intro c
    refine ⟨{
      coeff := fun i j => if i = 0 ∧ j = 0 then c else K.zero
      supp := ⟨0, fun i j hij => by
        have hne : ¬ (i = 0 ∧ j = 0) := by omega
        simp [hne]⟩
    }, ?_, by simp [koszulEps]⟩
    intro i j hij
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp [Nat.mod_eq_of_lt χ.2] at hij
    · simp [h0]

/-! ## Section 7: Part 4 — Affine `A_{n-1}` Cartan Euler Pairing -/

private theorem intFinSum_sub (n : Nat) (f g : Fin n → Int) :
    intFinSum n (fun i => f i - g i) = intFinSum n f - intFinSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change intFinSum n (fun i => f ⟨i.1, by omega⟩ - g ⟨i.1, by omega⟩) +
      (f ⟨n, by omega⟩ - g ⟨n, by omega⟩) =
      (intFinSum n (fun i => f ⟨i.1, by omega⟩) + f ⟨n, by omega⟩) -
      (intFinSum n (fun i => g ⟨i.1, by omega⟩) + g ⟨n, by omega⟩)
    rw [ih]; omega

private theorem intFinSum_indicator (n : Nat) (p : Fin n → Prop) [DecidablePred p]
    (a : Fin n) (ha : ∀ i, p i ↔ i = a) (c : Int) :
    intFinSum n (fun i => if p i then c else 0) = c := by
  have hgen : ∀ (k : Nat) (hk : k ≤ n),
      intFinSum k (fun i => if p ⟨i.1, by omega⟩ then c else 0) = if a.1 < k then c else 0 := by
    intro k hk
    induction k with
    | zero => simp [intFinSum]
    | succ k ih =>
      change intFinSum k (fun i => if p ⟨i.1, by omega⟩ then c else 0) +
        (if p ⟨k, by omega⟩ then c else 0) = if a.1 < k + 1 then c else 0
      rw [ih (by omega)]
      by_cases hka : k = a.1
      · have hp : p ⟨k, by omega⟩ := (ha ⟨k, by omega⟩).mpr (Fin.ext hka)
        have hlt : ¬ (a.1 < k) := by omega
        have hlt1 : a.1 < k + 1 := by omega
        simp [hp, hlt, hlt1]
      · have hnp : ¬ p ⟨k, by omega⟩ := fun h => hka (congrArg Fin.val ((ha ⟨k, by omega⟩).mp h))
        have heq : (a.1 < k) ↔ (a.1 < k + 1) := by omega
        simp [hnp, heq]
  rw [hgen n (Nat.le_refl _)]
  simp [a.2]

private theorem part4 (n : Nat) (hn : 2 ≤ n) (ψ : Fin n) :
    (∀ χ : Fin n,
      (koszulExtDim n hn χ ψ 0 : Int) - (koszulExtDim n hn χ ψ 1 : Int) +
        (koszulExtDim n hn χ ψ 2 : Int) = affineCartanA n hn χ ψ) ∧
    intFinSum n (fun χ => affineCartanA n hn χ ψ) = 0 := by
  constructor
  · intro χ
    dsimp only [koszulExtDim, affineCartanA]
    by_cases h1 : χ = ψ
    · simp only [if_pos h1]
      by_cases h2 : shiftPlus n hn χ = ψ <;> by_cases h3 : shiftMinus n hn χ = ψ <;>
        simp [h2, h3]
    · simp only [if_neg h1]
      by_cases h2 : shiftPlus n hn χ = ψ <;> by_cases h3 : shiftMinus n hn χ = ψ <;>
        simp [h2, h3]
  · unfold affineCartanA
    rw [intFinSum_sub, intFinSum_sub]
    have h0 : intFinSum n (fun χ => if χ = ψ then (2 : Int) else 0) = 2 :=
      intFinSum_indicator n (fun χ => χ = ψ) ψ (fun _ => Iff.rfl) 2
    have h1 : intFinSum n (fun χ => if shiftPlus n hn χ = ψ then (1 : Int) else 0) = 1 := by
      apply intFinSum_indicator n (fun χ => shiftPlus n hn χ = ψ) (shiftMinus n hn ψ) _ 1
      intro χ
      constructor
      · intro h
        apply Fin.ext
        have hval := congrArg Fin.val h
        change (χ.1 + 1) % n = ψ.1 at hval
        change χ.1 = (ψ.1 + (n - 1)) % n
        rw [← hval, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : χ.1 + 1 + (n - 1) = χ.1 + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt χ.2]
      · intro h; subst h
        apply Fin.ext
        change ((ψ.1 + (n - 1)) % n + 1) % n = ψ.1
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : ψ.1 + (n - 1) + 1 = ψ.1 + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ψ.2]
    have h2 : intFinSum n (fun χ => if shiftMinus n hn χ = ψ then (1 : Int) else 0) = 1 := by
      apply intFinSum_indicator n (fun χ => shiftMinus n hn χ = ψ) (shiftPlus n hn ψ) _ 1
      intro χ
      constructor
      · intro h
        apply Fin.ext
        have hval := congrArg Fin.val h
        change (χ.1 + (n - 1)) % n = ψ.1 at hval
        change χ.1 = (ψ.1 + 1) % n
        rw [← hval, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : χ.1 + (n - 1) + 1 = χ.1 + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt χ.2]
      · intro h; subst h
        apply Fin.ext
        change ((ψ.1 + 1) % n + (n - 1)) % n = ψ.1
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : ψ.1 + 1 + (n - 1) = ψ.1 + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ψ.2]
    rw [h0, h1, h2]; rfl

/-! ## Section 8: Part 5 — Crepant Resolution Contraction -/

private theorem part5 (K : FieldData) (s t0 : K.Carrier) (hs : s ≠ K.zero) :
    let s2 := K.mul s s
    let t1 := K.mul s2 t0
    let u := t0
    let v := K.mul s t0
    let w := K.mul s2 t0
    K.mul u w = K.mul v v ∧
    K.mul (K.mul (K.inv s) (K.inv s)) t1 = u ∧
    K.mul (K.inv s) t1 = v := by
  dsimp only
  have hinv : K.mul (K.inv s) s = K.one := by rw [K.mul_comm, K.mul_inv s hs]
  refine ⟨?_, ?_, ?_⟩
  · rw [← K.mul_assoc, K.mul_comm t0 (K.mul s s), K.mul_assoc s s t0, ← K.mul_assoc (K.mul s t0),
      K.mul_comm (K.mul s t0) s]
  · rw [← K.mul_assoc, K.mul_assoc (K.inv s) (K.inv s) (K.mul s s),
      ← K.mul_assoc (K.inv s) s s, hinv, K.one_mul, hinv, K.one_mul]
  · rw [← K.mul_assoc, ← K.mul_assoc, hinv, K.one_mul]

/-! ## Section 9: Part 6 — 2-Chart Čech Cohomology on `C ≅ P^1` -/

private theorem laurent_ext {K : FieldData} {f g : Laurent K}
    (h : ∀ k : Int, f.coeff k = g.coeff k) : f = g := by
  cases f; cases g
  congr; funext k; exact h k

private theorem part6 (K : FieldData) :
    ((∃ sec0 : K.Carrier → U0Poly K × U1Poly K,
        (∀ c, cechDiff K 0 (sec0 c).1 (sec0 c).2 = ⟨fun _ => K.zero, ⟨0, fun _ _ => rfl⟩⟩) ∧
        (∀ c1 c2, sec0 c1 = sec0 c2 → c1 = c2) ∧
        (∀ f g, cechDiff K 0 f g = ⟨fun _ => K.zero, ⟨0, fun _ _ => rfl⟩⟩ →
          ∃ c, sec0 c = (f, g))) ∧
      (∀ h : Laurent K, ∃ (f : U0Poly K) (g : U1Poly K), cechDiff K 0 f g = h)) ∧
    ((∀ f1 g1 f2 g2, cechDiff K (-1) f1 g1 = cechDiff K (-1) f2 g2 → f1 = f2 ∧ g1 = g2) ∧
      (∀ h : Laurent K, ∃ (f : U0Poly K) (g : U1Poly K), cechDiff K (-1) f g = h)) ∧
    ((∀ f1 g1 f2 g2, cechDiff K (-2) f1 g1 = cechDiff K (-2) f2 g2 → f1 = f2 ∧ g1 = g2) ∧
      (∀ h : Laurent K, h.coeff (-1) = K.zero ↔
        ∃ (f : U0Poly K) (g : U1Poly K), cechDiff K (-2) f g = h) ∧
      (∀ c : K.Carrier, ∃ h : Laurent K, h.coeff (-1) = c)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · -- d = 0 kernel
    let constL : K.Carrier → Laurent K := fun c => {
      coeff := fun k => if k = 0 then c else K.zero
      supp := ⟨0, fun k hk => by
        have hne : k ≠ 0 := by omega
        simp [hne]⟩
    }
    let sec0 : K.Carrier → U0Poly K × U1Poly K := fun c =>
      (⟨constL c, fun k hk => by
        have hne : k ≠ 0 := by omega
        simp [constL, hne]⟩,
       ⟨constL c, fun k hk => by
        have hne : k ≠ 0 := by omega
        simp [constL, hne]⟩)
    refine ⟨sec0, ?_, ?_, ?_⟩
    · intro c
      apply laurent_ext; intro k
      change K.add ((constL c).coeff k) (K.neg ((constL c).coeff (k - 0))) = K.zero
      have : k - 0 = k := by omega
      rw [this, K.add_neg]
    · intro c1 c2 h
      have h1 := congrArg (fun p : U0Poly K × U1Poly K => p.1.1.coeff 0) h
      exact h1
    · intro f g hfg
      refine ⟨f.1.coeff 0, Prod.ext (Subtype.ext (laurent_ext (fun k => ?_)))
        (Subtype.ext (laurent_ext (fun k => ?_)))⟩
      · by_cases hk : k = 0
        · subst hk; simp [sec0, constL]
        · simp only [sec0, constL, hk, ↓reduceIte]
          by_cases hneg : k < 0
          · exact (f.2 k hneg).symm
          · have hpos : 0 < k := by omega
            have h0 := congrArg (fun l : Laurent K => l.coeff k) hfg
            change K.add (f.1.coeff k) (K.neg (g.1.coeff (k - 0))) = K.zero at h0
            have hk0 : k - 0 = k := by omega
            rw [hk0, g.2 k hpos, neg_zero, add_zero] at h0
            exact h0.symm
      · by_cases hk : k = 0
        · subst hk
          have h0 := congrArg (fun l : Laurent K => l.coeff 0) hfg
          change K.add (f.1.coeff 0) (K.neg (g.1.coeff (0 - 0))) = K.zero at h0
          simp only [sec0, constL, ↓reduceIte]
          exact (add_neg_eq_zero_iff K _ _).mp h0
        · simp only [sec0, constL, hk, ↓reduceIte]
          by_cases hpos : 0 < k
          · exact (g.2 k hpos).symm
          · have hneg : k < 0 := by omega
            have h0 := congrArg (fun l : Laurent K => l.coeff k) hfg
            change K.add (f.1.coeff k) (K.neg (g.1.coeff (k - 0))) = K.zero at h0
            have hk0 : k - 0 = k := by omega
            rw [hk0, f.2 k hneg, K.zero_add] at h0
            have h1 := congrArg K.neg h0
            rw [neg_neg, neg_zero] at h1
            exact h1.symm
  · -- d = 0 surjective
    intro h
    rcases h.supp with ⟨N, hN⟩
    let f : U0Poly K := ⟨{
      coeff := fun k => if 0 ≤ k then h.coeff k else K.zero
      supp := ⟨N, fun k hk => by split; exact hN k hk; rfl⟩
    }, fun k hk => by
      have hne : ¬ (0 ≤ k) := by omega
      simp [hne]⟩
    let g : U1Poly K := ⟨{
      coeff := fun k => if k < 0 then K.neg (h.coeff k) else K.zero
      supp := ⟨N, fun k hk => by split; rw [hN k hk, neg_zero]; rfl⟩
    }, fun k hk => by
      have hne : ¬ (k < 0) := by omega
      simp [hne]⟩
    refine ⟨f, g, laurent_ext (fun k => ?_)⟩
    change K.add (if 0 ≤ k then h.coeff k else K.zero)
      (K.neg (if k - 0 < 0 then K.neg (h.coeff (k - 0)) else K.zero)) = h.coeff k
    have hk0 : k - 0 = k := by omega
    rw [hk0]
    by_cases hge : 0 ≤ k
    · have hnl : ¬ (k < 0) := by omega
      simp [hge, hnl, neg_zero, add_zero]
    · have hlt : k < 0 := by omega
      simp [hge, hlt, K.zero_add, neg_neg]
  · -- d = -1 injective
    intro f1 g1 f2 g2 h
    constructor
    · apply Subtype.ext; apply laurent_ext; intro k
      by_cases hk : k < 0
      · rw [f1.2 k hk, f2.2 k hk]
      · have h0 := congrArg (fun l : Laurent K => l.coeff k) h
        change K.add (f1.1.coeff k) (K.neg (g1.1.coeff (k - -1))) =
          K.add (f2.1.coeff k) (K.neg (g2.1.coeff (k - -1))) at h0
        have hp : 0 < k - -1 := by omega
        rw [g1.2 _ hp, g2.2 _ hp, neg_zero, add_zero, add_zero] at h0
        exact h0
    · apply Subtype.ext; apply laurent_ext; intro k
      by_cases hk : 0 < k
      · rw [g1.2 k hk, g2.2 k hk]
      · have h0 := congrArg (fun l : Laurent K => l.coeff (k - 1)) h
        change K.add (f1.1.coeff (k - 1)) (K.neg (g1.1.coeff (k - 1 - -1))) =
          K.add (f2.1.coeff (k - 1)) (K.neg (g2.1.coeff (k - 1 - -1))) at h0
        have hn : k - 1 < 0 := by omega
        have hk' : k - 1 - -1 = k := by omega
        rw [f1.2 _ hn, f2.2 _ hn, K.zero_add, K.zero_add, hk'] at h0
        have h1 := congrArg K.neg h0
        rw [neg_neg, neg_neg] at h1
        exact h1
  · -- d = -1 surjective
    intro h
    rcases h.supp with ⟨N, hN⟩
    let f : U0Poly K := ⟨{
      coeff := fun k => if 0 ≤ k then h.coeff k else K.zero
      supp := ⟨N, fun k hk => by split; exact hN k hk; rfl⟩
    }, fun k hk => by
      have hne : ¬ (0 ≤ k) := by omega
      simp [hne]⟩
    let g : U1Poly K := ⟨{
      coeff := fun k => if k ≤ 0 then K.neg (h.coeff (k - 1)) else K.zero
      supp := ⟨N + 1, fun k hk => by split; rw [hN (k - 1) (by omega), neg_zero]; rfl⟩
    }, fun k hk => by
      have hne : ¬ (k ≤ 0) := by omega
      simp [hne]⟩
    refine ⟨f, g, laurent_ext (fun k => ?_)⟩
    change K.add (if 0 ≤ k then h.coeff k else K.zero)
      (K.neg (if k - -1 ≤ 0 then K.neg (h.coeff (k - -1 - 1)) else K.zero)) = h.coeff k
    by_cases hge : 0 ≤ k
    · have hnl : ¬ (k - -1 ≤ 0) := by omega
      rw [if_pos hge, if_neg hnl, neg_zero, add_zero]
    · have hle : k - -1 ≤ 0 := by omega
      have hk' : k - -1 - 1 = k := by omega
      rw [if_neg hge, if_pos hle, hk', K.zero_add, neg_neg]
  · -- d = -2 injective
    intro f1 g1 f2 g2 h
    constructor
    · apply Subtype.ext; apply laurent_ext; intro k
      by_cases hk : k < 0
      · rw [f1.2 k hk, f2.2 k hk]
      · have h0 := congrArg (fun l : Laurent K => l.coeff k) h
        change K.add (f1.1.coeff k) (K.neg (g1.1.coeff (k - -2))) =
          K.add (f2.1.coeff k) (K.neg (g2.1.coeff (k - -2))) at h0
        have hp : 0 < k - -2 := by omega
        rw [g1.2 _ hp, g2.2 _ hp, neg_zero, add_zero, add_zero] at h0
        exact h0
    · apply Subtype.ext; apply laurent_ext; intro k
      by_cases hk : 0 < k
      · rw [g1.2 k hk, g2.2 k hk]
      · have h0 := congrArg (fun l : Laurent K => l.coeff (k - 2)) h
        change K.add (f1.1.coeff (k - 2)) (K.neg (g1.1.coeff (k - 2 - -2))) =
          K.add (f2.1.coeff (k - 2)) (K.neg (g2.1.coeff (k - 2 - -2))) at h0
        have hn : k - 2 < 0 := by omega
        have hk' : k - 2 - -2 = k := by omega
        rw [f1.2 _ hn, f2.2 _ hn, K.zero_add, K.zero_add, hk'] at h0
        have h1 := congrArg K.neg h0
        rw [neg_neg, neg_neg] at h1
        exact h1
  · -- d = -2 image = ker(coeff (-1))
    intro h
    constructor
    · intro hneg1
      rcases h.supp with ⟨N, hN⟩
      let f : U0Poly K := ⟨{
        coeff := fun k => if 0 ≤ k then h.coeff k else K.zero
        supp := ⟨N, fun k hk => by split; exact hN k hk; rfl⟩
      }, fun k hk => by
        have hne : ¬ (0 ≤ k) := by omega
        simp [hne]⟩
      let g : U1Poly K := ⟨{
        coeff := fun k => if k ≤ 0 then K.neg (h.coeff (k - 2)) else K.zero
        supp := ⟨N + 2, fun k hk => by split; rw [hN (k - 2) (by omega), neg_zero]; rfl⟩
      }, fun k hk => by
        have hne : ¬ (k ≤ 0) := by omega
        simp [hne]⟩
      refine ⟨f, g, laurent_ext (fun k => ?_)⟩
      change K.add (if 0 ≤ k then h.coeff k else K.zero)
        (K.neg (if k - -2 ≤ 0 then K.neg (h.coeff (k - -2 - 2)) else K.zero)) = h.coeff k
      by_cases hge : 0 ≤ k
      · have hnl : ¬ (k - -2 ≤ 0) := by omega
        rw [if_pos hge, if_neg hnl, neg_zero, add_zero]
      · by_cases heq : k = -1
        · subst heq
          have hnl : ¬ ((-1 : Int) - -2 ≤ 0) := by omega
          rw [if_neg hge, if_neg hnl, neg_zero, add_zero, hneg1]
        · have hle : k - -2 ≤ 0 := by omega
          have hk' : k - -2 - 2 = k := by omega
          rw [if_neg hge, if_pos hle, hk', K.zero_add, neg_neg]
    · rintro ⟨f, g, rfl⟩
      change K.add (f.1.coeff (-1)) (K.neg (g.1.coeff (-1 - -2))) = K.zero
      rw [f.2 (-1) (by omega), g.2 (-1 - -2) (by omega), neg_zero, K.zero_add]
  · -- coeff (-1) surjective
    intro c
    exact ⟨{
      coeff := fun k => if k = -1 then c else K.zero
      supp := ⟨1, fun k hk => by
        have hne : k ≠ -1 := by omega
        simp [hne]⟩
    }, by simp⟩

end Mo294772Proof

theorem OMA.solution : type_of% @OMA.S_mo_294772.main :=
  ⟨fun K => ⟨Mo294772Proof.part1a K, Mo294772Proof.part1b K⟩,
   Mo294772Proof.part2,
   Mo294772Proof.part3,
   Mo294772Proof.part4,
   Mo294772Proof.part5,
   Mo294772Proof.part6,
   fieldF2.one_ne_zero⟩
