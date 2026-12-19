import OMAStatements.S_mo_242059

open OMA.S_mo_242059

universe u

/-! ### 1. Elementary Ring, `sumNat`, `natCastRing`, `ringPow`, and `Poly` Lemmas -/

private theorem ring_zero_mul {R : Type u} [CommRing R] (x : R) : (0 : R) * x = 0 := by
  have h1 : (0 : R) * x + (0 : R) * x = (0 : R) * x := by rw [← right_distrib, add_zero]
  have h2 := congrArg (-(0 * x) + ·) h1
  rw [← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2

private theorem ring_mul_zero {R : Type u} [CommRing R] (x : R) : x * (0 : R) = 0 := by
  rw [mul_comm]; exact ring_zero_mul x

private theorem ring_neg_zero {R : Type u} [CommRing R] : -(0 : R) = 0 := by
  have h1 := neg_add_cancel (0 : R)
  rw [add_zero] at h1
  exact h1

private theorem ring_neg_mul {R : Type u} [CommRing R] (a b : R) : (-a) * b = -(a * b) := by
  have h1 : (-a) * b + a * b = 0 := by rw [← right_distrib, neg_add_cancel, ring_zero_mul]
  have h2 := congrArg (· + -(a * b)) h1
  rw [add_assoc, add_comm (a * b) (-(a * b)), neg_add_cancel, add_zero, zero_add] at h2
  exact h2

private theorem ring_mul_neg {R : Type u} [CommRing R] (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, ring_neg_mul, mul_comm]

private theorem ring_neg_add {R : Type u} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  have h1 : (-a + -b) + (a + b) = 0 := by
    rw [add_assoc, ← add_assoc (-b) a b, add_comm (-b) a, add_assoc, ← add_assoc (-a) a,
        neg_add_cancel, zero_add, neg_add_cancel]
  have h2 := congrArg (· + -(a + b)) h1
  rw [add_assoc, add_comm (a + b) (-(a + b)), neg_add_cancel, add_zero, zero_add] at h2
  exact h2.symm

private theorem ring_neg_neg {R : Type u} [CommRing R] (a : R) : -(-a) = a := by
  have h1 := neg_add_cancel (-a)
  have h2 := congrArg (· + a) h1
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h2
  exact h2

private theorem ring_add_neg_cancel {R : Type u} [CommRing R] (a : R) : a + -a = 0 := by
  rw [add_comm, neg_add_cancel]

private theorem field_mul_eq_zero {k : Type u} [Field k] {a b : k} (h : a * b = 0) :
    a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := congrArg (a⁻¹ * ·) h
    rw [← mul_assoc, mul_comm a⁻¹ a, Field.mul_inv_cancel a ha, one_mul, ring_mul_zero] at h1
    exact h1

private theorem field_one_ne_zero {k : Type u} [Field k] : (1 : k) ≠ 0 := by
  intro h
  rcases exists_pair_ne k with ⟨x, y, hxy⟩
  apply hxy
  have hx : x = 0 := by rw [← mul_one x, h, ring_mul_zero]
  have hy : y = 0 := by rw [← mul_one y, h, ring_mul_zero]
  rw [hx, hy]

private theorem sumNat_congr {M : Type u} [AddCommGroup M] {n : Nat} {u v : Nat → M}
    (h : ∀ i < n, u i = v i) : sumNat n u = sumNat n v := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show sumNat k u + u k = sumNat k v + v k
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumNat_zero {M : Type u} [AddCommGroup M] (n : Nat) :
    sumNat n (fun _ => (0 : M)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => show sumNat k _ + 0 = 0; rw [ih, add_zero]

private theorem sumNat_add {M : Type u} [AddCommGroup M] (n : Nat) (u v : Nat → M) :
    sumNat n (fun i => u i + v i) = sumNat n u + sumNat n v := by
  induction n with
  | zero => exact (add_zero (0 : M)).symm
  | succ k ih =>
    show sumNat k (fun i => u i + v i) + (u k + v k) = (sumNat k u + u k) + (sumNat k v + v k)
    rw [ih, add_assoc, ← add_assoc (sumNat k v), add_comm (sumNat k v) (u k), add_assoc, ← add_assoc]

private theorem sumNat_neg {M : Type u} [AddCommGroup M] (n : Nat) (u : Nat → M) :
    sumNat n (fun i => -u i) = -sumNat n u := by
  induction n with
  | zero =>
    show (0 : M) = -(0 : M)
    have h1 := neg_add_cancel (0 : M)
    rw [add_zero] at h1
    exact h1.symm
  | succ k ih =>
    show sumNat k (fun i => -u i) + -u k = -(sumNat k u + u k)
    rw [ih]
    have h1 : (-sumNat k u + -u k) + (sumNat k u + u k) = 0 := by
      rw [add_assoc, ← add_assoc (-u k), add_comm (-u k), add_assoc, ← add_assoc (-sumNat k u),
          neg_add_cancel, zero_add, neg_add_cancel]
    have h2 := congrArg (· + -(sumNat k u + u k)) h1
    rw [add_assoc, add_comm (sumNat k u + u k), neg_add_cancel, add_zero, zero_add] at h2
    exact h2

private theorem sumNat_mul_left {R : Type u} [CommRing R] (c : R) (n : Nat) (u : Nat → R) :
    c * sumNat n u = sumNat n (fun i => c * u i) := by
  induction n with
  | zero => exact ring_mul_zero c
  | succ k ih => show c * (sumNat k u + u k) = sumNat k _ + c * u k; rw [left_distrib, ih]

private theorem sumNat_mul_right {R : Type u} [CommRing R] (c : R) (n : Nat) (u : Nat → R) :
    sumNat n u * c = sumNat n (fun i => u i * c) := by
  rw [mul_comm, sumNat_mul_left]
  exact sumNat_congr (fun i _ => mul_comm c (u i))

private theorem sumNat_ite {M : Type u} [AddCommGroup M] (n k : Nat) (u : Nat → M) (hk : k < n) :
    sumNat n (fun i => if i = k then u i else 0) = u k := by
  induction n with
  | zero => cases hk
  | succ m ih =>
    show sumNat m (fun i => if i = k then u i else 0) + (if m = k then u m else 0) = u k
    by_cases hmk : m = k
    · subst hmk
      have h0 : sumNat m (fun i => if i = m then u i else 0) = 0 := by
        rw [sumNat_congr (v := fun _ => (0 : M)) (fun i hi => by
          have hne : i ≠ m := Nat.ne_of_lt hi
          simp only [hne, ↓reduceIte]), sumNat_zero]
      rw [h0, zero_add]; simp only [↓reduceIte]
    · have hlt : k < m := by omega
      rw [ih hlt]; simp only [hmk, ↓reduceIte, add_zero]

private theorem sumNat_extend {M : Type u} [AddCommGroup M] {N M' : Nat} (hNM : N ≤ M')
    (u : Nat → M) (hzero : ∀ i, N ≤ i → u i = 0) :
    sumNat N u = sumNat M' u := by
  induction M' with
  | zero =>
    have hN : N = 0 := by omega
    subst hN; rfl
  | succ k ih =>
    by_cases hle : N ≤ k
    · show sumNat N u = sumNat k u + u k
      rw [ih hle, hzero k hle, add_zero]
    · have hEq : N = k + 1 := by omega
      subst hEq; rfl

private theorem sumNat_map_hom {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (n : Nat) (u : Nat → R) :
    ι.toFun (sumNat n u) = sumNat n (fun i => ι.toFun (u i)) := by
  induction n with
  | zero => exact ι.map_zero
  | succ k ih =>
    show ι.toFun (sumNat k u + u k) = sumNat k _ + ι.toFun (u k)
    rw [ι.map_add, ih]

private theorem natCastRing_add {R : Type u} [CommRing R] (m n : Nat) :
    natCastRing (R := R) (m + n) = natCastRing m + natCastRing n := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ k ih =>
    show natCastRing (m + k) + 1 = natCastRing m + (natCastRing k + 1)
    rw [ih, add_assoc]

private theorem natCastRing_mul {R : Type u} [CommRing R] (m n : Nat) :
    natCastRing (R := R) (m * n) = natCastRing m * natCastRing n := by
  induction n with
  | zero => exact (ring_mul_zero _).symm
  | succ k ih =>
    rw [Nat.mul_succ, natCastRing_add, ih]
    show natCastRing m * natCastRing k + natCastRing m = natCastRing m * (natCastRing k + 1)
    rw [left_distrib, mul_one]

private theorem natCastRing_hom {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (n : Nat) :
    ι.toFun (natCastRing n) = natCastRing n := by
  induction n with
  | zero => exact ι.map_zero
  | succ k ih =>
    show ι.toFun (natCastRing k + 1) = natCastRing k + 1
    rw [ι.map_add, ih, ι.map_one]

private theorem ringPow_add {R : Type u} [CommRing R] (a : R) (m n : Nat) :
    ringPow a (m + n) = ringPow a m * ringPow a n := by
  induction n with
  | zero => exact (mul_one _).symm
  | succ k ih =>
    show ringPow a (m + k) * a = ringPow a m * (ringPow a k * a)
    rw [ih, mul_assoc]

private theorem ringPow_mul {R : Type u} [CommRing R] (a : R) (m n : Nat) :
    ringPow a (m * n) = ringPow (ringPow a m) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, ringPow_add, ih]; rfl

private theorem ringPow_mul_distrib {R : Type u} [CommRing R] (a b : R) (n : Nat) :
    ringPow (a * b) n = ringPow a n * ringPow b n := by
  induction n with
  | zero => exact (mul_one (1 : R)).symm
  | succ k ih =>
    show ringPow (a * b) k * (a * b) = (ringPow a k * a) * (ringPow b k * b)
    rw [ih, mul_assoc, ← mul_assoc (ringPow b k) a b, mul_comm (ringPow b k) a, mul_assoc, ← mul_assoc]

private theorem ringPow_zero_succ {R : Type u} [CommRing R] (n : Nat) :
    ringPow (0 : R) (n + 1) = 0 :=
  ring_mul_zero _

private theorem ringPow_hom {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (a : R) (n : Nat) :
    ι.toFun (ringPow a n) = ringPow (ι.toFun a) n := by
  induction n with
  | zero => exact ι.map_one
  | succ k ih => show ι.toFun (ringPow a k * a) = ringPow (ι.toFun a) k * ι.toFun a; rw [ι.map_mul, ih]

private theorem field_ringPow_eq_zero {k : Type u} [Field k] {a : k} {n : Nat}
    (h : ringPow a n = 0) : a = 0 := by
  induction n with
  | zero => exact absurd h field_one_ne_zero
  | succ m ih =>
    rcases field_mul_eq_zero h with h1 | h2
    · exact ih h1
    · exact h2

private theorem poly_ext {R : Type u} [CommRing R] {f g : Poly R}
    (h : ∀ n, f.coeff n = g.coeff n) : f = g := by
  cases f; cases g; congr; funext n; exact h n

private theorem poly_coeff_one {R : Type u} [CommRing R] (n : Nat) :
    (1 : Poly R).coeff n = if n = 0 then 1 else 0 := by
  cases n <;> rfl

private theorem poly_coeff_add {R : Type u} [CommRing R] (f g : Poly R) (n : Nat) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl

private theorem poly_coeff_mul {R : Type u} [CommRing R] (f g : Poly R) (n : Nat) :
    (f * g).coeff n = sumNat (n + 1) (fun i => f.coeff i * g.coeff (n - i)) := rfl

private theorem polySub_eq {R : Type u} [CommRing R] (f g : Poly R) :
    polySub f g = f + -g := rfl

private theorem polyPow_eq_ringPow {R : Type u} [CommRing R] (f : Poly R) (n : Nat) :
    polyPow f n = ringPow f n := by
  induction n with
  | zero => rfl
  | succ k ih => show polyMul (polyPow f k) f = ringPow f k * f; rw [ih]; rfl

private theorem polyC_zero {R : Type u} [CommRing R] : polyC (0 : R) = 0 :=
  poly_ext (fun n => by cases n <;> rfl)

private theorem polyC_one {R : Type u} [CommRing R] : polyC (1 : R) = 1 := rfl

private theorem polyC_add {R : Type u} [CommRing R] (a b : R) :
    polyC (a + b) = polyC a + polyC b :=
  poly_ext (fun n => by cases n with | zero => rfl | succ _ => exact (add_zero (0 : R)).symm)

private theorem polyC_neg {R : Type u} [CommRing R] (a : R) :
    polyC (-a) = -polyC a :=
  poly_ext (fun n => by cases n with | zero => rfl | succ _ => exact ring_neg_zero.symm)

private theorem polyC_mul {R : Type u} [CommRing R] (a b : R) :
    polyC (a * b) = polyC a * polyC b := by
  apply poly_ext; intro n
  rw [poly_coeff_mul]
  cases n with
  | zero => show a * b = 0 + a * b; rw [zero_add]
  | succ m =>
    show (0 : R) = sumNat (m + 2) (fun i => (polyC a).coeff i * (polyC b).coeff (m + 1 - i))
    symm
    rw [sumNat_congr (v := fun _ => (0 : R)) (fun i _ => by
      cases i with
      | zero => show a * (polyC b).coeff (m + 1) = 0; exact ring_mul_zero a
      | succ k => show (0 : R) * _ = 0; exact ring_zero_mul _), sumNat_zero]

private theorem polyC_mul_coeff {R : Type u} [CommRing R] (a : R) (f : Poly R) (n : Nat) :
    (polyC a * f).coeff n = a * f.coeff n := by
  rw [poly_coeff_mul]
  rw [sumNat_congr (v := fun i => if i = 0 then a * f.coeff n else 0) (fun i _ => by
    cases i with
    | zero => show a * f.coeff (n - 0) = a * f.coeff n; rfl
    | succ k => show (0 : R) * f.coeff (n - (k + 1)) = 0; exact ring_zero_mul _)]
  exact sumNat_ite (n + 1) 0 (fun _ => a * f.coeff n) (Nat.zero_lt_succ n)

private theorem polyX_pow_coeff {R : Type u} [CommRing R] (k n : Nat) :
    (polyPow (polyX : Poly R) k).coeff n = if n = k then 1 else 0 := by
  induction k generalizing n with
  | zero => exact poly_coeff_one n
  | succ m ih =>
    show (polyPow (polyX : Poly R) m * polyX).coeff n = if n = m + 1 then 1 else 0
    rw [poly_coeff_mul]
    rw [sumNat_congr (v := fun i => if i = m ∧ n - i = 1 then (1 : R) else 0) (fun i _ => by
      rw [ih i]
      by_cases him : i = m
      · subst him
        by_cases h1 : n - i = 1
        · simp only [h1, and_self, ↓reduceIte]; show (1 : R) * (1 : R) = 1; exact mul_one 1
        · simp only [h1, and_false, ↓reduceIte]
          have h0 : (polyX : Poly R).coeff (n - i) = 0 := by
            cases hsub : n - i with
            | zero => rfl
            | succ r =>
              cases r with
              | zero => exact absurd hsub h1
              | succ _ => rfl
          rw [h0, ring_mul_zero]
      · simp only [him, false_and, ↓reduceIte]; exact ring_zero_mul _)]
    by_cases hnm : n = m + 1
    · subst hnm
      rw [sumNat_congr (v := fun i => if i = m then (1 : R) else 0) (fun i _ => by
        by_cases him : i = m
        · subst him; simp only [Nat.add_sub_cancel_left, and_self, ↓reduceIte]
        · simp only [him, false_and, ↓reduceIte])]
      rw [sumNat_ite (m + 2) m (fun _ => (1 : R)) (by omega)]
      simp only [↓reduceIte]
    · rw [sumNat_congr (v := fun _ => (0 : R)) (fun i hi => by
        have hne : ¬ (i = m ∧ n - i = 1) := by intro ⟨h1, h2⟩; subst h1; omega
        simp only [hne, ↓reduceIte]), sumNat_zero]
      simp only [hnm, ↓reduceIte]

private theorem poly_mul_X_pow_coeff {R : Type u} [CommRing R] (f : Poly R) (k n : Nat) :
    (f * polyPow (polyX : Poly R) k).coeff n = if k ≤ n then f.coeff (n - k) else 0 := by
  rw [poly_coeff_mul]
  rw [sumNat_congr (v := fun i => if n - i = k then f.coeff i else 0) (fun i _ => by
    rw [polyX_pow_coeff k (n - i)]
    by_cases h : n - i = k
    · simp only [h, ↓reduceIte, mul_one]
    · simp only [h, ↓reduceIte, ring_mul_zero])]
  by_cases hkn : k ≤ n
  · rw [sumNat_congr (v := fun i => if i = n - k then f.coeff i else 0) (fun i hi => by
      have hiff : n - i = k ↔ i = n - k := by omega
      by_cases h : i = n - k
      · have h' : n - i = k := hiff.mpr h
        rw [h', h]; simp only [↓reduceIte]
      · have h' : n - i ≠ k := fun hc => h (hiff.mp hc)
        simp only [h, h', ↓reduceIte])]
    rw [sumNat_ite (n + 1) (n - k) (fun i => f.coeff i) (by omega)]
    simp only [hkn, ↓reduceIte]
  · rw [sumNat_congr (v := fun _ => (0 : R)) (fun i _ => by
      have hne : n - i ≠ k := by omega
      simp only [hne, ↓reduceIte]), sumNat_zero]
    simp only [hkn, ↓reduceIte]

private theorem polyC_natCastRing {R : Type u} [CommRing R] (n : Nat) :
    polyC (natCastRing (R := R) n) = natCastRing n := by
  induction n with
  | zero => exact polyC_zero
  | succ k ih =>
    show polyC (natCastRing k + 1) = natCastRing k + 1
    rw [polyC_add, ih, polyC_one]

private theorem poly_natCastRing_eq_zero {R : Type u} [CommRing R] (n : Nat)
    (h : natCastRing (R := R) n = 0) : natCastRing (R := Poly R) n = 0 := by
  rw [← polyC_natCastRing, h, polyC_zero]

private theorem poly_exists_deg_of_ne_zero {R : Type u} [CommRing R] {f : Poly R} (hf : f ≠ 0) :
    ∃ d : Nat, HasDeg f d := by
  rcases f.eventually_zero with ⟨N, hN⟩
  have haux : ∀ m : Nat, (∀ n, m ≤ n → f.coeff n = 0) → ∃ d : Nat, HasDeg f d := by
    intro m
    induction m with
    | zero =>
      intro h0
      exact absurd (poly_ext (fun n => h0 n (Nat.zero_le n))) hf
    | succ k ih =>
      intro hk
      by_cases hck : f.coeff k = 0
      · exact ih (fun n hn => by
          by_cases hnk : n = k
          · subst hnk; exact hck
          · exact hk n (by omega))
      · exact ⟨k, hck, fun n hn => hk n (by omega)⟩
  exact haux N hN

private theorem poly_mul_hasDeg_monic {R : Type u} [CommRing R] {f g : Poly R} {df dg : Nat}
    (hf : HasDeg f df) (hg : IsMonicDeg g dg) :
    (f * g).coeff (df + dg) = f.coeff df ∧ ∀ n, df + dg < n → (f * g).coeff n = 0 := by
  constructor
  · rw [poly_coeff_mul]
    rw [sumNat_congr (v := fun i => if i = df then f.coeff df else 0) (fun i _ => by
      by_cases hi : i = df
      · subst hi
        simp only [↓reduceIte, Nat.add_sub_cancel_left, hg.1, mul_one]
      · simp only [hi, ↓reduceIte]
        by_cases hgt : df < i
        · rw [hf.2 i hgt, ring_zero_mul]
        · have hlt : dg < df + dg - i := by omega
          rw [hg.2 _ hlt, ring_mul_zero])]
    exact sumNat_ite (df + dg + 1) df (fun _ => f.coeff df) (by omega)
  · intro n hn
    rw [poly_coeff_mul]
    rw [sumNat_congr (v := fun _ => (0 : R)) (fun i _ => by
      by_cases hgt : df < i
      · rw [hf.2 i hgt, ring_zero_mul]
      · have hlt : dg < n - i := by omega
        rw [hg.2 _ hlt, ring_mul_zero]), sumNat_zero]

private theorem poly_mul_hasDeg_field {k : Type u} [Field k] {f g : Poly k} {df dg : Nat}
    (hf : HasDeg f df) (hg : HasDeg g dg) :
    HasDeg (f * g) (df + dg) := by
  constructor
  · rw [poly_coeff_mul]
    rw [sumNat_congr (v := fun i => if i = df then f.coeff df * g.coeff dg else 0) (fun i _ => by
      by_cases hi : i = df
      · subst hi; simp only [↓reduceIte, Nat.add_sub_cancel_left]
      · simp only [hi, ↓reduceIte]
        by_cases hgt : df < i
        · rw [hf.2 i hgt, ring_zero_mul]
        · have hlt : dg < df + dg - i := by omega
          rw [hg.2 _ hlt, ring_mul_zero])]
    rw [sumNat_ite (df + dg + 1) df (fun _ => f.coeff df * g.coeff dg) (by omega)]
    intro h0
    rcases field_mul_eq_zero h0 with h1 | h2
    · exact hf.1 h1
    · exact hg.1 h2
  · intro n hn
    rw [poly_coeff_mul]
    rw [sumNat_congr (v := fun _ => (0 : k)) (fun i _ => by
      by_cases hgt : df < i
      · rw [hf.2 i hgt, ring_zero_mul]
      · have hlt : dg < n - i := by omega
        rw [hg.2 _ hlt, ring_mul_zero]), sumNat_zero]

private theorem poly_mul_eq_zero_field {k : Type u} [Field k] {f g : Poly k}
    (h : f * g = 0) : f = 0 ∨ g = 0 := by
  by_cases hf : f = 0
  · exact Or.inl hf
  · by_cases hg : g = 0
    · exact Or.inr hg
    · rcases poly_exists_deg_of_ne_zero hf with ⟨df, hdf⟩
      rcases poly_exists_deg_of_ne_zero hg with ⟨dg, hdg⟩
      have hfg := poly_mul_hasDeg_field hdf hdg
      have h0 : (f * g).coeff (df + dg) = 0 := by rw [h]; rfl
      exact absurd h0 hfg.1

private theorem poly_hasDeg_unique {R : Type u} [CommRing R] {f : Poly R} {d₁ d₂ : Nat}
    (h₁ : HasDeg f d₁) (h₂ : HasDeg f d₂) : d₁ = d₂ := by
  by_cases hlt : d₁ < d₂
  · exact absurd (h₁.2 d₂ hlt) h₂.1
  · by_cases hgt : d₂ < d₁
    · exact absurd (h₂.2 d₁ hgt) h₁.1
    · omega

private theorem poly_hasDeg_zero_iff_polyC {R : Type u} [CommRing R] {f : Poly R} :
    (∀ n, 0 < n → f.coeff n = 0) → f = polyC (f.coeff 0) := by
  intro h
  apply poly_ext; intro n
  cases n with
  | zero => rfl
  | succ m => exact h (m + 1) (Nat.zero_lt_succ m)

private theorem polyEvalHom_eq_sumNat {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (f : Poly R) (a : S) (N : Nat) (hN : ∀ n, N ≤ n → f.coeff n = 0) :
    polyEvalHom ι f a = sumNat N (fun i => ι.toFun (f.coeff i) * ringPow a i) := by
  unfold polyEvalHom
  let M := Classical.choose f.eventually_zero
  have hM : ∀ n, M ≤ n → f.coeff n = 0 := Classical.choose_spec f.eventually_zero
  have h1 := sumNat_extend (Nat.le_max_left M N) (fun i => ι.toFun (f.coeff i) * ringPow a i)
    (fun i hi => by rw [hM i hi, ι.map_zero, ring_zero_mul])
  have h2 := sumNat_extend (Nat.le_max_right M N) (fun i => ι.toFun (f.coeff i) * ringPow a i)
    (fun i hi => by rw [hN i hi, ι.map_zero, ring_zero_mul])
  exact h1.trans h2.symm

private theorem polyEvalHom_zero {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (a : S) : polyEvalHom ι 0 a = 0 := by
  rw [polyEvalHom_eq_sumNat ι 0 a 0 (fun _ _ => rfl)]; rfl

private theorem polyEvalHom_C {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (c : R) (a : S) : polyEvalHom ι (polyC c) a = ι.toFun c := by
  rw [polyEvalHom_eq_sumNat ι (polyC c) a 1 (fun n hn => by cases n with | zero => omega | succ _ => rfl)]
  show 0 + ι.toFun c * 1 = ι.toFun c
  rw [zero_add, mul_one]

private theorem polyEvalHom_X {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (a : S) : polyEvalHom ι polyX a = a := by
  rw [polyEvalHom_eq_sumNat ι polyX a 2 (fun n hn => by
    cases n with | zero => omega | succ m => cases m with | zero => omega | succ _ => rfl)]
  show (0 + ι.toFun 0 * 1) + ι.toFun 1 * (1 * a) = a
  rw [ι.map_zero, ring_zero_mul, add_zero, zero_add, ι.map_one, one_mul, one_mul]

private theorem polyEvalHom_add {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (f g : Poly R) (a : S) :
    polyEvalHom ι (f + g) a = polyEvalHom ι f a + polyEvalHom ι g a := by
  rcases f.eventually_zero with ⟨N₁, h₁⟩
  rcases g.eventually_zero with ⟨N₂, h₂⟩
  let N := max N₁ N₂
  have h1 : ∀ n, N ≤ n → f.coeff n = 0 := fun n hn => h₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 : ∀ n, N ≤ n → g.coeff n = 0 := fun n hn => h₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  rw [polyEvalHom_eq_sumNat ι (f + g) a N (fun n hn => by show f.coeff n + g.coeff n = 0; rw [h1 n hn, h2 n hn, add_zero])]
  rw [polyEvalHom_eq_sumNat ι f a N h1, polyEvalHom_eq_sumNat ι g a N h2, ← sumNat_add]
  exact sumNat_congr (fun i _ => by show ι.toFun (f.coeff i + g.coeff i) * _ = _; rw [ι.map_add, right_distrib])

private theorem polyEvalHom_neg {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (f : Poly R) (a : S) :
    polyEvalHom ι (-f) a = -polyEvalHom ι f a := by
  have h1 : polyEvalHom ι (-f) a + polyEvalHom ι f a = 0 := by
    rw [← polyEvalHom_add, neg_add_cancel, polyEvalHom_zero]
  have h2 := congrArg (· + -polyEvalHom ι f a) h1
  rw [add_assoc, ring_add_neg_cancel, add_zero, zero_add] at h2
  exact h2

private theorem polyEvalHom_mul {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (f g : Poly R) (a : S) :
    polyEvalHom ι (f * g) a = polyEvalHom ι f a * polyEvalHom ι g a := by
  rcases f.eventually_zero with ⟨N₁, h₁⟩
  rcases g.eventually_zero with ⟨N₂, h₂⟩
  have hfg : ∀ n, N₁ + N₂ ≤ n → (f * g).coeff n = 0 := by
    intro n hn
    rw [poly_coeff_mul]
    rw [sumNat_congr (v := fun _ => (0 : R)) (fun i _ => by
      by_cases hi : N₁ ≤ i
      · rw [h₁ i hi, ring_zero_mul]
      · rw [h₂ (n - i) (by omega), ring_mul_zero]), sumNat_zero]
  rw [polyEvalHom_eq_sumNat ι (f * g) a (N₁ + N₂) hfg]
  rw [polyEvalHom_eq_sumNat ι f a N₁ h₁, polyEvalHom_eq_sumNat ι g a N₂ h₂]
  -- Expand RHS as double sum
  rw [sumNat_mul_right]
  rw [sumNat_congr (fun i _ => sumNat_mul_left (ι.toFun (f.coeff i) * ringPow a i) N₂ _)]
  -- Match each term `f_i g_j a^(i+j)`
  have hL : sumNat (N₁ + N₂) (fun n => ι.toFun ((f * g).coeff n) * ringPow a n) =
      sumNat (N₁ + N₂) (fun n => sumNat (n + 1) (fun i =>
        ι.toFun (f.coeff i) * ι.toFun (g.coeff (n - i)) * ringPow a n)) := by
    apply sumNat_congr; intro n _
    rw [poly_coeff_mul, sumNat_map_hom, sumNat_mul_right]
    exact sumNat_congr (fun i _ => by rw [ι.map_mul])
  rw [hL]
  -- Rewrite LHS by swapping `n` and `i` via `j = n - i`
  have hswap : ∀ (M : Nat) (F : Nat → Nat → S),
      sumNat M (fun n => sumNat (n + 1) (fun i => F i (n - i))) =
      sumNat M (fun i => sumNat (M - i) (fun j => F i j)) := by
    intro M; induction M with
    | zero => intro _; rfl
    | succ k ih =>
      intro F
      show sumNat k (fun n => sumNat (n + 1) (fun i => F i (n - i))) +
          sumNat (k + 1) (fun i => F i (k - i)) =
        sumNat k (fun i => sumNat (k + 1 - i) (fun j => F i j)) +
          sumNat (k + 1 - k) (fun j => F k j)
      rw [ih]
      have hlast : sumNat (k + 1) (fun i => F i (k - i)) =
          sumNat k (fun i => F i (k - i)) + F k 0 := by
        show sumNat k (fun i => F i (k - i)) + F k (k - k) = _
        rw [Nat.sub_self]
      rw [hlast, ← add_assoc, ← sumNat_add]
      have hA : sumNat k (fun i => sumNat (k - i) (fun j => F i j) + F i (k - i)) =
          sumNat k (fun i => sumNat (k + 1 - i) (fun j => F i j)) := by
        apply sumNat_congr; intro i hi
        have hsub : k + 1 - i = (k - i) + 1 := by omega
        rw [hsub]; rfl
      have hB : sumNat (k + 1 - k) (fun j => F k j) = F k 0 := by
        have h1 : k + 1 - k = 1 := by omega
        rw [h1]; show 0 + F k 0 = F k 0; exact zero_add _
      rw [hA, hB]
  rw [sumNat_congr (v := fun n => sumNat (n + 1) (fun i =>
      ι.toFun (f.coeff i) * ι.toFun (g.coeff (n - i)) * (ringPow a i * ringPow a (n - i)))) (fun n _ =>
    sumNat_congr (fun i hi => by
      have hpow : ringPow a n = ringPow a i * ringPow a (n - i) := by
        rw [← ringPow_add]; congr 1; omega
      rw [hpow]))]
  rw [hswap (N₁ + N₂) (fun i j => ι.toFun (f.coeff i) * ι.toFun (g.coeff j) * (ringPow a i * ringPow a j))]
  rw [← sumNat_extend (Nat.le_add_right N₁ N₂) _ (fun i hi => by
    rw [sumNat_congr (v := fun _ => (0 : S)) (fun j _ => by
      rw [h₁ i hi, ι.map_zero, ring_zero_mul, ring_zero_mul]), sumNat_zero])]
  apply sumNat_congr; intro i hi
  rw [← sumNat_extend (N := N₂) (M' := N₁ + N₂ - i) (by omega) _ (fun j hj => by
    rw [h₂ j hj, ι.map_zero, ring_mul_zero, ring_zero_mul])]
  apply sumNat_congr; intro j _
  calc ι.toFun (f.coeff i) * ι.toFun (g.coeff j) * (ringPow a i * ringPow a j)
      = ι.toFun (f.coeff i) * (ι.toFun (g.coeff j) * (ringPow a i * ringPow a j)) := mul_assoc _ _ _
    _ = ι.toFun (f.coeff i) * (ringPow a i * (ι.toFun (g.coeff j) * ringPow a j)) := by
          rw [← mul_assoc (ι.toFun (g.coeff j)), mul_comm (ι.toFun (g.coeff j)) (ringPow a i), mul_assoc]
    _ = (ι.toFun (f.coeff i) * ringPow a i) * (ι.toFun (g.coeff j) * ringPow a j) := (mul_assoc _ _ _).symm

private theorem polyEvalHom_pow {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (f : Poly R) (a : S) (n : Nat) :
    polyEvalHom ι (polyPow f n) a = ringPow (polyEvalHom ι f a) n := by
  induction n with
  | zero => exact (polyEvalHom_C ι 1 a).trans ι.map_one
  | succ k ih =>
    show polyEvalHom ι (polyPow f k * f) a = ringPow (polyEvalHom ι f a) k * polyEvalHom ι f a
    rw [polyEvalHom_mul, ih]

private theorem polyMap_add {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (f g : Poly R) : polyMap ι (f + g) = polyMap ι f + polyMap ι g :=
  poly_ext (fun n => ι.map_add (f.coeff n) (g.coeff n))

private theorem polyMap_neg {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (f : Poly R) : polyMap ι (-f) = -polyMap ι f := by
  have h : polyMap ι (-f) + polyMap ι f = 0 := by
    rw [← polyMap_add, neg_add_cancel]
    exact poly_ext (fun _ => ι.map_zero)
  have h2 := congrArg (· + -polyMap ι f) h
  rw [add_assoc, ring_add_neg_cancel, add_zero, zero_add] at h2
  exact h2

private theorem polyMap_mul {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (f g : Poly R) : polyMap ι (f * g) = polyMap ι f * polyMap ι g := by
  apply poly_ext; intro n
  show ι.toFun (sumNat (n + 1) (fun i => f.coeff i * g.coeff (n - i))) =
    sumNat (n + 1) (fun i => ι.toFun (f.coeff i) * ι.toFun (g.coeff (n - i)))
  rw [sumNat_map_hom]
  exact sumNat_congr (fun i _ => ι.map_mul _ _)

private theorem polyMap_C {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (c : R) : polyMap ι (polyC c) = polyC (ι.toFun c) :=
  poly_ext (fun n => by cases n with | zero => rfl | succ _ => exact ι.map_zero)

private theorem polyMap_X {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) : polyMap ι polyX = polyX :=
  poly_ext (fun n => by
    cases n with
    | zero => exact ι.map_zero
    | succ m => cases m with | zero => exact ι.map_one | succ _ => exact ι.map_zero)

private theorem polyMap_pow {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (f : Poly R) (n : Nat) :
    polyMap ι (polyPow f n) = polyPow (polyMap ι f) n := by
  induction n with
  | zero => exact (polyMap_C ι 1).trans (congrArg polyC ι.map_one)
  | succ k ih => show polyMap ι (polyPow f k * f) = polyPow (polyMap ι f) k * polyMap ι f; rw [polyMap_mul, ih]

private def polyMapHom {R S : Type u} [CommRing R] [CommRing S] (ι : RingHom' R S) :
    RingHom' (Poly R) (Poly S) where
  toFun := polyMap ι
  map_zero := poly_ext (fun _ => ι.map_zero)
  map_one := (polyMap_C ι 1).trans (congrArg polyC ι.map_one)
  map_add := polyMap_add ι
  map_mul := polyMap_mul ι

/-! ### 2. Formal Derivative `polyDeriv`, `partialX`, `partialY`, `mapPoly2`, `eval2` -/

private theorem polyDeriv_zero {R : Type u} [CommRing R] : polyDeriv (0 : Poly R) = 0 :=
  poly_ext (fun _ => ring_mul_zero _)

private theorem polyDeriv_C {R : Type u} [CommRing R] (c : R) : polyDeriv (polyC c) = 0 :=
  poly_ext (fun _ => ring_mul_zero _)

private theorem polyDeriv_X {R : Type u} [CommRing R] : polyDeriv (polyX : Poly R) = 1 := by
  apply poly_ext; intro n
  cases n with
  | zero => show (0 + (1 : R)) * 1 = 1; rw [zero_add, mul_one]
  | succ m => show natCastRing (m + 2) * (0 : R) = 0; exact ring_mul_zero _

private theorem polyDeriv_add {R : Type u} [CommRing R] (f g : Poly R) :
    polyDeriv (f + g) = polyDeriv f + polyDeriv g :=
  poly_ext (fun _ => left_distrib _ _ _)

private theorem polyDeriv_neg {R : Type u} [CommRing R] (f : Poly R) :
    polyDeriv (-f) = -polyDeriv f :=
  poly_ext (fun _ => ring_mul_neg _ _)

private theorem polyDeriv_mul {R : Type u} [CommRing R] (f g : Poly R) :
    polyDeriv (f * g) = polyDeriv f * g + f * polyDeriv g := by
  apply poly_ext; intro n
  show natCastRing (n + 1) * sumNat (n + 2) (fun i => f.coeff i * g.coeff (n + 1 - i)) =
    sumNat (n + 1) (fun i => (natCastRing (i + 1) * f.coeff (i + 1)) * g.coeff (n - i)) +
    sumNat (n + 1) (fun i => f.coeff i * (natCastRing (n - i + 1) * g.coeff (n - i + 1)))
  rw [sumNat_mul_left]
  -- Split `n + 1 = i + (n + 1 - i)` in every summand of LHS
  have hsplit : sumNat (n + 2) (fun i => natCastRing (n + 1) * (f.coeff i * g.coeff (n + 1 - i))) =
      sumNat (n + 2) (fun i => natCastRing i * (f.coeff i * g.coeff (n + 1 - i))) +
      sumNat (n + 2) (fun i => natCastRing (n + 1 - i) * (f.coeff i * g.coeff (n + 1 - i))) := by
    rw [← sumNat_add]
    apply sumNat_congr; intro i hi
    have h1 : natCastRing (R := R) (n + 1) = natCastRing i + natCastRing (n + 1 - i) := by
      rw [← natCastRing_add]; congr 1; omega
    rw [h1, right_distrib]
  rw [hsplit]
  -- First sum: `i = 0` term is `0`, shift `i ↦ i + 1`
  have hA : sumNat (n + 2) (fun i => natCastRing i * (f.coeff i * g.coeff (n + 1 - i))) =
      sumNat (n + 1) (fun i => (natCastRing (i + 1) * f.coeff (i + 1)) * g.coeff (n - i)) := by
    have hshift : ∀ (m : Nat) (u : Nat → R), u 0 = 0 →
        sumNat (m + 1) u = sumNat m (fun i => u (i + 1)) := by
      intro m u hu0
      induction m with
      | zero => show 0 + u 0 = 0; rw [hu0, add_zero]
      | succ k ih =>
        show sumNat (k + 1) u + u (k + 1) = sumNat k (fun i => u (i + 1)) + u (k + 1)
        rw [ih]
    rw [hshift (n + 1) _ (ring_zero_mul _)]
    apply sumNat_congr; intro i _
    have hsub : n + 1 - (i + 1) = n - i := by omega
    rw [hsub, mul_assoc]
  -- Second sum: `i = n + 1` term is `0`
  have hB : sumNat (n + 2) (fun i => natCastRing (n + 1 - i) * (f.coeff i * g.coeff (n + 1 - i))) =
      sumNat (n + 1) (fun i => f.coeff i * (natCastRing (n - i + 1) * g.coeff (n - i + 1))) := by
    show sumNat (n + 1) _ + natCastRing (n + 1 - (n + 1)) * _ = _
    rw [Nat.sub_self]
    change sumNat (n + 1) _ + (0 : R) * _ = _
    rw [ring_zero_mul, add_zero]
    apply sumNat_congr; intro i hi
    have hsub : n + 1 - i = n - i + 1 := by omega
    rw [hsub, ← mul_assoc, mul_comm (natCastRing (n - i + 1)) (f.coeff i), mul_assoc]
  rw [hA, hB]

private theorem polyDeriv_pow {R : Type u} [CommRing R] (f : Poly R) (n : Nat) :
    polyDeriv (polyPow f (n + 1)) = polyC (natCastRing (n + 1)) * polyPow f n * polyDeriv f := by
  induction n with
  | zero =>
    show polyDeriv (1 * f) = polyC (0 + 1) * 1 * polyDeriv f
    rw [one_mul, zero_add, polyC_one, one_mul, one_mul]
  | succ k ih =>
    show polyDeriv (polyPow f (k + 1) * f) = polyC (natCastRing (k + 2)) * (polyPow f k * f) * polyDeriv f
    rw [polyDeriv_mul, ih]
    show (polyC (natCastRing (k + 1)) * polyPow f k * polyDeriv f) * f + (polyPow f k * f) * polyDeriv f =
      polyC (natCastRing (k + 1) + 1) * (polyPow f k * f) * polyDeriv f
    rw [polyC_add, polyC_one, right_distrib, one_mul, right_distrib]
    congr 1
    rw [mul_assoc (polyC (natCastRing (k + 1)) * polyPow f k),
        mul_comm (polyDeriv f) f, ← mul_assoc (polyC (natCastRing (k + 1)) * polyPow f k),
        mul_assoc (polyC (natCastRing (k + 1)))]

private theorem polyDeriv_map {R S : Type u} [CommRing R] [CommRing S]
    (ι : RingHom' R S) (f : Poly R) :
    polyDeriv (polyMap ι f) = polyMap ι (polyDeriv f) := by
  apply poly_ext; intro n
  show natCastRing (n + 1) * ι.toFun (f.coeff (n + 1)) = ι.toFun (natCastRing (n + 1) * f.coeff (n + 1))
  rw [ι.map_mul, natCastRing_hom]

private theorem partialX_zero {k : Type u} [CommRing k] : partialX (0 : Poly2 k) = 0 :=
  poly_ext (fun _ => polyDeriv_zero)

private theorem partialX_add {k : Type u} [CommRing k] (f g : Poly2 k) :
    partialX (f + g) = partialX f + partialX g :=
  poly_ext (fun n => polyDeriv_add (f.coeff n) (g.coeff n))

private theorem partialX_neg {k : Type u} [CommRing k] (f : Poly2 k) :
    partialX (-f) = -partialX f :=
  poly_ext (fun n => polyDeriv_neg (f.coeff n))

private theorem partialX_mul {k : Type u} [CommRing k] (f g : Poly2 k) :
    partialX (f * g) = partialX f * g + f * partialX g := by
  apply poly_ext; intro n
  show polyDeriv (sumNat (n + 1) (fun i => f.coeff i * g.coeff (n - i))) =
    sumNat (n + 1) (fun i => polyDeriv (f.coeff i) * g.coeff (n - i)) +
    sumNat (n + 1) (fun i => f.coeff i * polyDeriv (g.coeff (n - i)))
  have hsum : ∀ (m : Nat) (u : Nat → Poly k),
      polyDeriv (sumNat m u) = sumNat m (fun i => polyDeriv (u i)) := by
    intro m u; induction m with
    | zero => exact polyDeriv_zero
    | succ j ih => show polyDeriv (sumNat j u + u j) = sumNat j (fun i => polyDeriv (u i)) + polyDeriv (u j); rw [polyDeriv_add, ih]
  rw [hsum, ← sumNat_add]
  exact sumNat_congr (fun i _ => polyDeriv_mul _ _)

private theorem partialX_ofPolyX {k : Type u} [CommRing k] (g : Poly k) :
    partialX (ofPolyX g) = ofPolyX (polyDeriv g) :=
  poly_ext (fun n => by cases n with | zero => rfl | succ _ => exact polyDeriv_zero)

private theorem partialX_poly2C {k : Type u} [CommRing k] (c : k) :
    partialX (poly2C c) = 0 :=
  (partialX_ofPolyX (polyC c)).trans (by rw [polyDeriv_C]; exact polyC_zero)

private theorem partialX_poly2Y {k : Type u} [CommRing k] :
    partialX (poly2Y : Poly2 k) = 0 := by
  apply poly_ext; intro n
  cases n with
  | zero => exact polyDeriv_zero
  | succ m => cases m with | zero => exact polyDeriv_C 1 | succ _ => exact polyDeriv_zero

private theorem partialX_pow {k : Type u} [CommRing k] (f : Poly2 k) (n : Nat) :
    partialX (polyPow f (n + 1)) = poly2C (natCastRing (n + 1)) * polyPow f n * partialX f := by
  induction n with
  | zero =>
    show partialX (1 * f) = poly2C (0 + 1) * 1 * partialX f
    rw [one_mul, zero_add]
    show partialX f = (1 : Poly2 k) * 1 * partialX f
    rw [one_mul, one_mul]
  | succ m ih =>
    show partialX (polyPow f (m + 1) * f) = poly2C (natCastRing (m + 2)) * (polyPow f m * f) * partialX f
    rw [partialX_mul, ih]
    show (poly2C (natCastRing (m + 1)) * polyPow f m * partialX f) * f + (polyPow f m * f) * partialX f =
      poly2C (natCastRing (m + 1) + 1) * (polyPow f m * f) * partialX f
    have hadd : poly2C (natCastRing (m + 1) + 1) = poly2C (natCastRing (m + 1)) + (1 : Poly2 k) := by
      unfold poly2C; rw [polyC_add, polyC_add, polyC_one, polyC_one]
    rw [hadd, right_distrib, one_mul, right_distrib]
    congr 1
    rw [mul_assoc (poly2C (natCastRing (m + 1)) * polyPow f m),
        mul_comm (partialX f) f, ← mul_assoc (poly2C (natCastRing (m + 1)) * polyPow f m),
        mul_assoc (poly2C (natCastRing (m + 1)))]

private theorem partialY_ofPolyX {k : Type u} [CommRing k] (g : Poly k) :
    partialY (ofPolyX g) = 0 := polyDeriv_C g

private theorem mapPoly2_eq_polyMap {k K : Type u} [CommRing k] [CommRing K]
    (ι : RingHom' k K) (f : Poly2 k) :
    mapPoly2 ι f = polyMap (polyMapHom ι) f :=
  poly_ext (fun _ => rfl)

private theorem mapPoly2_add {k K : Type u} [CommRing k] [CommRing K]
    (ι : RingHom' k K) (f g : Poly2 k) :
    mapPoly2 ι (f + g) = mapPoly2 ι f + mapPoly2 ι g := by
  rw [mapPoly2_eq_polyMap, mapPoly2_eq_polyMap, mapPoly2_eq_polyMap]; exact polyMap_add _ _ _

private theorem mapPoly2_neg {k K : Type u} [CommRing k] [CommRing K]
    (ι : RingHom' k K) (f : Poly2 k) :
    mapPoly2 ι (-f) = -mapPoly2 ι f := by
  rw [mapPoly2_eq_polyMap, mapPoly2_eq_polyMap]; exact polyMap_neg _ _

private theorem mapPoly2_pow {k K : Type u} [CommRing k] [CommRing K]
    (ι : RingHom' k K) (f : Poly2 k) (n : Nat) :
    mapPoly2 ι (polyPow f n) = polyPow (mapPoly2 ι f) n := by
  rw [mapPoly2_eq_polyMap, mapPoly2_eq_polyMap]; exact polyMap_pow _ _ _

private theorem mapPoly2_poly2C {k K : Type u} [CommRing k] [CommRing K]
    (ι : RingHom' k K) (c : k) : mapPoly2 ι (poly2C c) = poly2C (ι.toFun c) := by
  rw [mapPoly2_eq_polyMap]; unfold poly2C; rw [polyMap_C]; exact congrArg polyC (polyMap_C ι c)

private theorem mapPoly2_poly2X {k K : Type u} [CommRing k] [CommRing K]
    (ι : RingHom' k K) : mapPoly2 ι poly2X = poly2X := by
  rw [mapPoly2_eq_polyMap]; unfold poly2X; rw [polyMap_C]; exact congrArg polyC (polyMap_X ι)

private theorem mapPoly2_poly2Y {k K : Type u} [CommRing k] [CommRing K]
    (ι : RingHom' k K) : mapPoly2 ι poly2Y = poly2Y := by
  rw [mapPoly2_eq_polyMap]; exact polyMap_X _

private noncomputable def evalXHom {k : Type u} [CommRing k] (a : k) : RingHom' (Poly k) k where
  toFun g := polyEval g a
  map_zero := polyEvalHom_zero _ a
  map_one := polyEvalHom_C _ 1 a
  map_add f g := polyEvalHom_add _ f g a
  map_mul f g := polyEvalHom_mul _ f g a

private theorem eval2_zero {k : Type u} [CommRing k] (a b : k) : eval2 (0 : Poly2 k) a b = 0 :=
  polyEvalHom_zero (evalXHom a) b

private theorem eval2_C {k : Type u} [CommRing k] (c a b : k) : eval2 (poly2C c) a b = c :=
  (polyEvalHom_C (evalXHom a) (polyC c) b).trans (polyEvalHom_C (ringHomId k) c a)

private theorem eval2_ofPolyX {k : Type u} [CommRing k] (g : Poly k) (a b : k) :
    eval2 (ofPolyX g) a b = polyEval g a :=
  polyEvalHom_C (evalXHom a) g b

private theorem eval2_X {k : Type u} [CommRing k] (a b : k) : eval2 poly2X a b = a :=
  (eval2_ofPolyX polyX a b).trans (polyEvalHom_X (ringHomId k) a)

private theorem eval2_Y {k : Type u} [CommRing k] (a b : k) : eval2 poly2Y a b = b :=
  polyEvalHom_X (evalXHom a) b

private theorem eval2_add {k : Type u} [CommRing k] (f g : Poly2 k) (a b : k) :
    eval2 (f + g) a b = eval2 f a b + eval2 g a b :=
  polyEvalHom_add (evalXHom a) f g b

private theorem eval2_neg {k : Type u} [CommRing k] (f : Poly2 k) (a b : k) :
    eval2 (-f) a b = -eval2 f a b :=
  polyEvalHom_neg (evalXHom a) f b

private theorem eval2_mul {k : Type u} [CommRing k] (f g : Poly2 k) (a b : k) :
    eval2 (f * g) a b = eval2 f a b * eval2 g a b :=
  polyEvalHom_mul (evalXHom a) f g b

private theorem eval2_pow {k : Type u} [CommRing k] (f : Poly2 k) (n : Nat) (a b : k) :
    eval2 (polyPow f n) a b = ringPow (eval2 f a b) n :=
  polyEvalHom_pow (evalXHom a) f b n

/-! ### 3. Monic Euclidean Division in `Poly R` & Quotient Field `QuotPoly k g` -/

private theorem poly_div_monic {R : Type u} [CommRing R] (f g : Poly R) (d : Nat)
    (hg : IsMonicDeg g d) :
    ∃ q r : Poly R, f = q * g + r ∧ ∀ n, d ≤ n → r.coeff n = 0 := by
  rcases f.eventually_zero with ⟨N, hN⟩
  have haux : ∀ (m : Nat) (p : Poly R), (∀ n, m ≤ n → p.coeff n = 0) →
      ∃ q r : Poly R, p = q * g + r ∧ ∀ n, d ≤ n → r.coeff n = 0 := by
    intro m
    induction m with
    | zero =>
      intro p hp
      exact ⟨0, p, by rw [ring_zero_mul, zero_add], fun n _ => hp n (Nat.zero_le n)⟩
    | succ k ih =>
      intro p hp
      by_cases hkd : k < d
      · exact ⟨0, p, by rw [ring_zero_mul, zero_add], fun n hn => hp n (by omega)⟩
      · let term : Poly R := polyC (p.coeff k) * polyPow polyX (k - d)
        let p' : Poly R := p + -(term * g)
        have hp' : ∀ n, k ≤ n → p'.coeff n = 0 := by
          intro n hn
          show p.coeff n + -((polyC (p.coeff k) * polyPow polyX (k - d) * g).coeff n) = 0
          rw [mul_assoc, polyC_mul_coeff, mul_comm (polyPow polyX (k - d)) g, poly_mul_X_pow_coeff]
          by_cases hnk : n = k
          · subst hnk
            have hle : n - d ≤ n := by omega
            have hsub : n - (n - d) = d := by omega
            simp only [hle, ↓reduceIte, hsub, hg.1, mul_one, ring_add_neg_cancel]
          · have hlt : k + 1 ≤ n := by omega
            rw [hp n hlt, zero_add]
            by_cases hle : k - d ≤ n
            · have hgt : d < n - (k - d) := by omega
              simp only [hle, ↓reduceIte, hg.2 _ hgt, ring_mul_zero, ring_neg_zero]
            · simp only [hle, ↓reduceIte, ring_mul_zero, ring_neg_zero]
        rcases ih p' hp' with ⟨q', r, hqr, hr⟩
        refine ⟨q' + term, r, ?_, hr⟩
        have hp_eq : p = p' + term * g := by
          dsimp only [p']; rw [add_assoc, neg_add_cancel, add_zero]
        rw [hp_eq, hqr, right_distrib, add_assoc, add_comm r (term * g), ← add_assoc]
  exact haux N f hN

private theorem poly_div_monic_uniq {R : Type u} [CommRing R] {g : Poly R} {d : Nat}
    (hg : IsMonicDeg g d) {q₁ q₂ r₁ r₂ : Poly R}
    (heq : q₁ * g + r₁ = q₂ * g + r₂)
    (hr₁ : ∀ n, d ≤ n → r₁.coeff n = 0) (hr₂ : ∀ n, d ≤ n → r₂.coeff n = 0) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hdiff : (q₁ + -q₂) * g = r₂ + -r₁ := by
    rw [right_distrib, ring_neg_mul]
    have h1 := congrArg (· + -(q₂ * g) + -r₁) heq
    have hL : (q₁ * g + r₁) + -(q₂ * g) + -r₁ = q₁ * g + -(q₂ * g) := by
      rw [add_assoc (q₁ * g), add_comm r₁ (-(q₂ * g)), ← add_assoc (q₁ * g),
          add_assoc _ r₁, ring_add_neg_cancel, add_zero]
    have hR : (q₂ * g + r₂) + -(q₂ * g) + -r₁ = r₂ + -r₁ := by
      rw [add_comm (q₂ * g) r₂, add_assoc r₂, ring_add_neg_cancel, add_zero]
    rw [hL, hR] at h1
    exact h1
  have hq : q₁ + -q₂ = 0 := by
    apply Classical.byContradiction; intro hne
    rcases poly_exists_deg_of_ne_zero hne with ⟨dq, hdq⟩
    have hprod := poly_mul_hasDeg_monic hdq hg
    have h0 : ((q₁ + -q₂) * g).coeff (dq + d) = 0 := by
      rw [hdiff]; show r₂.coeff (dq + d) + -r₁.coeff (dq + d) = 0
      rw [hr₂ _ (by omega), hr₁ _ (by omega), ring_neg_zero, add_zero]
    rw [hprod.1] at h0
    exact hdq.1 h0
  have hqeq : q₁ = q₂ := by
    have h1 := congrArg (· + q₂) hq
    rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h1
    exact h1
  subst hqeq
  have hreq : r₁ = r₂ := by
    have h1 := congrArg (-(q₁ * g) + ·) heq
    rw [← add_assoc, neg_add_cancel, zero_add, ← add_assoc, neg_add_cancel, zero_add] at h1
    exact h1
  exact ⟨rfl, hreq⟩

private theorem poly_div_field {k : Type u} [Field k] (f g : Poly k) (d : Nat) (hg : HasDeg g d) :
    ∃ q r : Poly k, f = q * g + r ∧ ∀ n, d ≤ n → r.coeff n = 0 := by
  let c := (g.coeff d)⁻¹
  let g' := polyC c * g
  have hg' : IsMonicDeg g' d := by
    constructor
    · rw [polyC_mul_coeff, mul_comm]; exact Field.mul_inv_cancel _ hg.1
    · intro n hn; rw [polyC_mul_coeff, hg.2 n hn, ring_mul_zero]
  rcases poly_div_monic f g' d hg' with ⟨q', r, hqr, hr⟩
  refine ⟨q' * polyC c, r, ?_, hr⟩
  rw [hqr]; congr 1; exact (mul_assoc q' (polyC c) g).symm

private theorem poly_eval_eq_zero_iff_dvd {k : Type u} [CommRing k] (f : Poly k) (a : k) :
    polyEval f a = 0 ↔ ∃ q : Poly k, f = q * (polyX + -polyC a) := by
  have hmon : IsMonicDeg (polyX + -polyC a) 1 := by
    constructor
    · show (1 : k) + -(0 : k) = 1; rw [ring_neg_zero, add_zero]
    · intro n hn
      show (polyX : Poly k).coeff n + -(polyC a).coeff n = 0
      cases n with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ _ => show (0 : k) + -(0 : k) = 0; rw [ring_neg_zero, add_zero]
  constructor
  · intro hev
    rcases poly_div_monic f (polyX + -polyC a) 1 hmon with ⟨q, r, hqr, hr⟩
    have hrC : r = polyC (r.coeff 0) := poly_hasDeg_zero_iff_polyC (fun n hn => hr n hn)
    have h0 : r.coeff 0 = 0 := by
      have h1 := congrArg (fun p => polyEval p a) hqr
      unfold polyEval at h1 hev
      rw [hev, polyEvalHom_add, polyEvalHom_mul, polyEvalHom_add, polyEvalHom_X,
          polyEvalHom_neg, polyEvalHom_C] at h1
      dsimp only [ringHomId] at h1
      rw [ring_add_neg_cancel, ring_mul_zero, zero_add, hrC, polyEvalHom_C] at h1
      dsimp only [ringHomId] at h1
      exact h1.symm
    rw [hrC, h0, polyC_zero, add_zero] at hqr
    exact ⟨q, hqr⟩
  · rintro ⟨q, rfl⟩
    unfold polyEval
    rw [polyEvalHom_mul, polyEvalHom_add, polyEvalHom_X, polyEvalHom_neg, polyEvalHom_C]
    dsimp only [ringHomId]
    rw [ring_add_neg_cancel, ring_mul_zero]

private theorem poly_bezout_irred {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hg_mon : IsMonicDeg g d) (hg_irred : IsIrredPoly g) {r : Poly k}
    (hr_ne : r ≠ 0) (hr_lt : ∀ n, d ≤ n → r.coeff n = 0) :
    ∃ a b : Poly k, a * r + b * g = 1 := by
  -- Well-ordering on the degree of nonzero elements of the ideal `(r, g)`
  let InIdeal (p : Poly k) : Prop := ∃ a b : Poly k, a * r + b * g = p
  have hP : ∃ m : Nat, ∃ p : Poly k, InIdeal p ∧ HasDeg p m := by
    rcases poly_exists_deg_of_ne_zero hr_ne with ⟨dr, hdr⟩
    exact ⟨dr, r, ⟨1, 0, by rw [one_mul, ring_zero_mul, add_zero]⟩, hdr⟩
  have hmin : ∃ m : Nat, (∃ p : Poly k, InIdeal p ∧ HasDeg p m) ∧
      ∀ m' < m, ¬ ∃ p : Poly k, InIdeal p ∧ HasDeg p m' := by
    rcases hP with ⟨m0, hm0⟩
    have hwo : ∀ n : Nat, (∃ p : Poly k, InIdeal p ∧ HasDeg p n) →
        ∃ m : Nat, (∃ p : Poly k, InIdeal p ∧ HasDeg p m) ∧
          ∀ m' < m, ¬ ∃ p : Poly k, InIdeal p ∧ HasDeg p m' := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn
        by_cases hlt : ∃ m' < n, ∃ p : Poly k, InIdeal p ∧ HasDeg p m'
        · rcases hlt with ⟨m', hm'lt, hm'⟩
          exact ih m' hm'lt hm'
        · refine ⟨n, hn, fun m' hm'lt hmp => hlt ⟨m', hm'lt, hmp⟩⟩
    exact hwo m0 hm0
  rcases hmin with ⟨m, ⟨p, ⟨ap, bp, hp_eq⟩, hp_deg⟩, hminimal⟩
  -- `p` divides both `g` and `r`
  have hdvd : ∀ f : Poly k, InIdeal f → ∃ q : Poly k, f = q * p := by
    intro f ⟨af, bf, hf_eq⟩
    rcases poly_div_field f p m hp_deg with ⟨q, rem, hrem_eq, hrem_lt⟩
    have hrem_in : InIdeal rem := by
      refine ⟨af + -(q * ap), bf + -(q * bp), ?_⟩
      rw [right_distrib, right_distrib, ring_neg_mul, ring_neg_mul]
      have h1 : (af * r + -(q * ap * r)) + (bf * g + -(q * bp * g)) =
          (af * r + bf * g) + -(q * (ap * r + bp * g)) := by
        rw [left_distrib, ring_neg_add, ← mul_assoc, ← mul_assoc]
        rw [add_assoc (af * r), ← add_assoc (-(q * ap * r)), add_comm (-(q * ap * r)) (bf * g),
            add_assoc (bf * g), ← add_assoc (af * r)]
      rw [h1, hf_eq, hp_eq]
      have h2 := congrArg (· + -(q * p)) hrem_eq
      rw [add_comm (q * p) rem, add_assoc rem, ring_add_neg_cancel, add_zero] at h2
      exact h2
    by_cases hrem0 : rem = 0
    · rw [hrem0, add_zero] at hrem_eq; exact ⟨q, hrem_eq⟩
    · rcases poly_exists_deg_of_ne_zero hrem0 with ⟨dr, hdr⟩
      have hdr_lt : dr < m := by
        apply Classical.byContradiction; intro hge
        have hle : m ≤ dr := by omega
        exact hdr.1 (hrem_lt dr hle)
      exact absurd ⟨rem, hrem_in, hdr⟩ (hminimal dr hdr_lt)
  rcases hdvd g ⟨0, 1, by rw [ring_zero_mul, one_mul, zero_add]⟩ with ⟨qg, hqg⟩
  rcases hdvd r ⟨1, 0, by rw [one_mul, ring_zero_mul, add_zero]⟩ with ⟨qr, hqr⟩
  -- Since `g` is irreducible and `g = qg * p`, either `p` or `qg` is constant
  rcases hg_irred.2 qg p hqg with ⟨c, hqc⟩ | ⟨c, hpc⟩
  · -- If `qg = polyC c`, then `deg p = deg g = d`, contradicting `p ∣ r` with `deg r < d`
    have hc_ne : c ≠ 0 := by
      intro hc0; rw [hqc, hc0, polyC_zero, ring_zero_mul] at hqg
      have h1 : g.coeff d = 0 := by rw [hqg]; rfl
      rw [hg_mon.1] at h1; exact field_one_ne_zero h1
    have hdeg_g : HasDeg g d := ⟨by rw [hg_mon.1]; exact field_one_ne_zero, hg_mon.2⟩
    have hdeg_qg : HasDeg qg 0 := by
      rw [hqc]; exact ⟨hc_ne, fun n hn => by cases n with | zero => omega | succ _ => rfl⟩
    have hmd : m = d := by
      have hprod := poly_mul_hasDeg_field hdeg_qg hp_deg
      rw [← hqg, Nat.zero_add] at hprod
      exact poly_hasDeg_unique hprod hdeg_g
    rcases poly_exists_deg_of_ne_zero hr_ne with ⟨dr, hdr⟩
    have hqr_ne : qr ≠ 0 := by
      intro h0; rw [h0, ring_zero_mul] at hqr; exact hr_ne hqr
    rcases poly_exists_deg_of_ne_zero hqr_ne with ⟨dqr, hdqr⟩
    have hprod := poly_mul_hasDeg_field hdqr hp_deg
    rw [← hqr] at hprod
    have hEq := poly_hasDeg_unique hprod hdr
    have hdr_lt : dr < d := by
      apply Classical.byContradiction; intro hge; exact hdr.1 (hr_lt dr (by omega))
    omega
  · -- `p = polyC c` with `c ≠ 0`
    have hc_ne : c ≠ 0 := by
      intro hc0; rw [hc0, polyC_zero] at hpc
      have h0 : p.coeff m = 0 := by rw [hpc]; rfl
      exact hp_deg.1 h0
    refine ⟨polyC c⁻¹ * ap, polyC c⁻¹ * bp, ?_⟩
    rw [mul_assoc, mul_assoc, ← left_distrib, hp_eq, hpc, ← polyC_mul,
        mul_comm, Field.mul_inv_cancel c hc_ne, polyC_one]

/-- Quotient field `k[X]/(g)` for monic irreducible `g : Poly k` of degree `d ≥ 1`. -/
private structure QuotPoly {k : Type u} [Field k] (g : Poly k) (d : Nat) where
  val : Poly k
  deg_lt : ∀ n, d ≤ n → val.coeff n = 0

private theorem quotPoly_ext {k : Type u} [Field k] {g : Poly k} {d : Nat}
    {x y : QuotPoly g d} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private noncomputable def quotRem {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hg : IsMonicDeg g d) (f : Poly k) : QuotPoly g d :=
  ⟨Classical.choose (Classical.choose_spec (poly_div_monic f g d hg)),
   (Classical.choose_spec (Classical.choose_spec (poly_div_monic f g d hg))).2⟩

private theorem quotRem_spec {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hg : IsMonicDeg g d) (f : Poly k) :
    ∃ q : Poly k, f = q * g + (quotRem hg f).val :=
  ⟨Classical.choose (poly_div_monic f g d hg),
   (Classical.choose_spec (Classical.choose_spec (poly_div_monic f g d hg))).1⟩

private theorem quotRem_eq_iff {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hg : IsMonicDeg g d) (f : Poly k) (r : QuotPoly g d) :
    quotRem hg f = r ↔ ∃ q : Poly k, f = q * g + r.val := by
  constructor
  · intro h; subst h; exact quotRem_spec hg f
  · rintro ⟨q, hq⟩
    rcases quotRem_spec hg f with ⟨q', hq'⟩
    have huniq := poly_div_monic_uniq hg (hq'.symm.trans hq) (quotRem hg f).deg_lt r.deg_lt
    exact quotPoly_ext huniq.2

private theorem quotRem_self_val {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hg : IsMonicDeg g d) (r : QuotPoly g d) : quotRem hg r.val = r :=
  (quotRem_eq_iff hg r.val r).mpr ⟨0, by rw [ring_zero_mul, zero_add]⟩

private theorem quotRem_zero_iff_dvd {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hg : IsMonicDeg g d) (f : Poly k) :
    (quotRem hg f).val = 0 ↔ ∃ q : Poly k, f = q * g := by
  constructor
  · intro h
    rcases quotRem_spec hg f with ⟨q, hq⟩
    rw [h, add_zero] at hq; exact ⟨q, hq⟩
  · rintro ⟨q, hq⟩
    let h0 : QuotPoly g d := ⟨0, fun _ _ => rfl⟩
    have heq := (quotRem_eq_iff hg f h0).mpr ⟨q, by show f = q * g + 0; rw [hq, add_zero]⟩
    exact congrArg QuotPoly.val heq

private theorem quotRem_add {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hg : IsMonicDeg g d) (f₁ f₂ : Poly k) :
    (quotRem hg (f₁ + f₂)).val = (quotRem hg f₁).val + (quotRem hg f₂).val := by
  rcases quotRem_spec hg f₁ with ⟨q₁, hq₁⟩
  rcases quotRem_spec hg f₂ with ⟨q₂, hq₂⟩
  let hsum : QuotPoly g d := ⟨(quotRem hg f₁).val + (quotRem hg f₂).val, fun n hn => by
    show (quotRem hg f₁).val.coeff n + (quotRem hg f₂).val.coeff n = 0
    rw [(quotRem hg f₁).deg_lt n hn, (quotRem hg f₂).deg_lt n hn, add_zero]⟩
  have heq := (quotRem_eq_iff hg (f₁ + f₂) hsum).mpr ⟨q₁ + q₂, by
    show f₁ + f₂ = (q₁ + q₂) * g + ((quotRem hg f₁).val + (quotRem hg f₂).val)
    calc f₁ + f₂ = (q₁ * g + (quotRem hg f₁).val) + (q₂ * g + (quotRem hg f₂).val) := by rw [← hq₁, ← hq₂]
      _ = q₁ * g + ((quotRem hg f₁).val + (q₂ * g + (quotRem hg f₂).val)) := add_assoc _ _ _
      _ = q₁ * g + (((quotRem hg f₁).val + q₂ * g) + (quotRem hg f₂).val) := by rw [← add_assoc (quotRem hg f₁).val]
      _ = q₁ * g + ((q₂ * g + (quotRem hg f₁).val) + (quotRem hg f₂).val) := by rw [add_comm (quotRem hg f₁).val (q₂ * g)]
      _ = q₁ * g + (q₂ * g + ((quotRem hg f₁).val + (quotRem hg f₂).val)) := by rw [add_assoc (q₂ * g)]
      _ = (q₁ * g + q₂ * g) + ((quotRem hg f₁).val + (quotRem hg f₂).val) := (add_assoc _ _ _).symm
      _ = (q₁ + q₂) * g + ((quotRem hg f₁).val + (quotRem hg f₂).val) := by rw [← right_distrib]⟩
  exact congrArg QuotPoly.val heq

private theorem quotRem_mul {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hg : IsMonicDeg g d) (f₁ f₂ : Poly k) :
    quotRem hg (f₁ * f₂) = quotRem hg ((quotRem hg f₁).val * (quotRem hg f₂).val) := by
  rcases quotRem_spec hg f₁ with ⟨q₁, hq₁⟩
  rcases quotRem_spec hg f₂ with ⟨q₂, hq₂⟩
  rcases quotRem_spec hg ((quotRem hg f₁).val * (quotRem hg f₂).val) with ⟨q₃, hq₃⟩
  apply (quotRem_eq_iff hg (f₁ * f₂) _).mpr
  refine ⟨q₁ * f₂ + (quotRem hg f₁).val * q₂ + q₃, ?_⟩
  rw [right_distrib, right_distrib, mul_assoc q₁ f₂ g, mul_comm f₂ g, ← mul_assoc q₁ g f₂]
  rw [mul_assoc (quotRem hg f₁).val q₂ g, add_assoc (q₁ * g * f₂), add_assoc (q₁ * g * f₂), add_assoc ((quotRem hg f₁).val * (q₂ * g)), ← hq₃]
  have hstep : f₁ * f₂ = q₁ * g * f₂ + (quotRem hg f₁).val * (q₂ * g + (quotRem hg f₂).val) := by
    calc f₁ * f₂ = (q₁ * g + (quotRem hg f₁).val) * f₂ := congrArg (· * f₂) hq₁
      _ = q₁ * g * f₂ + (quotRem hg f₁).val * f₂ := right_distrib _ _ _
      _ = q₁ * g * f₂ + (quotRem hg f₁).val * (q₂ * g + (quotRem hg f₂).val) := by rw [← hq₂]
  rw [hstep, left_distrib]

private structure QuotFieldBox {k : Type u} [Field k] (g : Poly k) (d : Nat) where
  field : Field (QuotPoly g d)

private noncomputable def mkQuotField {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hd : 1 ≤ d) (hg_mon : IsMonicDeg g d) (hg_irred : IsIrredPoly g) :
    QuotFieldBox g d := by
  let qZero : QuotPoly g d := ⟨0, fun _ _ => rfl⟩
  let qOne : QuotPoly g d := ⟨1, fun n hn => by
    cases n with
    | zero => omega
    | succ _ => rfl⟩
  let qAdd (x y : QuotPoly g d) : QuotPoly g d := ⟨x.val + y.val, fun n hn => by
    show x.val.coeff n + y.val.coeff n = 0; rw [x.deg_lt n hn, y.deg_lt n hn, add_zero]⟩
  let qNeg (x : QuotPoly g d) : QuotPoly g d := ⟨-x.val, fun n hn => by
    show -x.val.coeff n = 0; rw [x.deg_lt n hn, ring_neg_zero]⟩
  let qMul (x y : QuotPoly g d) : QuotPoly g d := quotRem hg_mon (x.val * y.val)
  let qInv (x : QuotPoly g d) : QuotPoly g d :=
    @dite _ (x.val = 0) (Classical.propDecidable _) (fun _ => qZero)
      (fun hx => quotRem hg_mon (Classical.choose (poly_bezout_irred hg_mon hg_irred hx x.deg_lt)))
  have hmul_assoc : ∀ x y z : QuotPoly g d, qMul (qMul x y) z = qMul x (qMul y z) := by
    intro x y z
    dsimp only [qMul]
    have hL : quotRem hg_mon ((quotRem hg_mon (x.val * y.val)).val * z.val) =
        quotRem hg_mon ((x.val * y.val) * z.val) := by
      have h1 := quotRem_mul hg_mon (x.val * y.val) z.val
      rw [quotRem_self_val hg_mon z] at h1
      exact h1.symm
    have hR : quotRem hg_mon (x.val * (quotRem hg_mon (y.val * z.val)).val) =
        quotRem hg_mon (x.val * (y.val * z.val)) := by
      have h1 := quotRem_mul hg_mon x.val (y.val * z.val)
      rw [quotRem_self_val hg_mon x] at h1
      exact h1.symm
    rw [hL, hR, mul_assoc]
  have hmul_comm : ∀ x y : QuotPoly g d, qMul x y = qMul y x := fun x y => by
    dsimp only [qMul]; rw [mul_comm]
  have hone_mul : ∀ x : QuotPoly g d, qMul qOne x = x := fun x => by
    dsimp only [qMul, qOne]; rw [one_mul]; exact quotRem_self_val hg_mon x
  have hmul_one : ∀ x : QuotPoly g d, qMul x qOne = x := fun x => by
    rw [hmul_comm]; exact hone_mul x
  have hleft_distrib : ∀ x y z : QuotPoly g d, qMul x (qAdd y z) = qAdd (qMul x y) (qMul x z) := by
    intro x y z; apply quotPoly_ext
    show (quotRem hg_mon (x.val * (y.val + z.val))).val =
      (quotRem hg_mon (x.val * y.val)).val + (quotRem hg_mon (x.val * z.val)).val
    rw [left_distrib, quotRem_add]
  have hright_distrib : ∀ x y z : QuotPoly g d, qMul (qAdd x y) z = qAdd (qMul x z) (qMul y z) := by
    intro x y z; rw [hmul_comm, hleft_distrib, hmul_comm z x, hmul_comm z y]
  have hzero_mul : ∀ x : QuotPoly g d, qMul qZero x = qZero := fun x => by
    dsimp only [qMul, qZero]; rw [ring_zero_mul]; exact quotRem_self_val hg_mon qZero
  have hmul_zero : ∀ x : QuotPoly g d, qMul x qZero = qZero := fun x => by
    rw [hmul_comm]; exact hzero_mul x
  have hmul_inv : ∀ x : QuotPoly g d, x ≠ qZero → qMul x (qInv x) = qOne := by
    intro x hx
    have hxv : x.val ≠ 0 := fun h => hx (quotPoly_ext h)
    dsimp only [qInv]
    rw [dif_neg hxv]
    let a := Classical.choose (poly_bezout_irred hg_mon hg_irred hxv x.deg_lt)
    have ha : ∃ b : Poly k, a * x.val + b * g = 1 :=
      Classical.choose_spec (poly_bezout_irred hg_mon hg_irred hxv x.deg_lt)
    rcases ha with ⟨b, hab⟩
    dsimp only [qMul]
    have hstep : quotRem hg_mon (x.val * (quotRem hg_mon a).val) = quotRem hg_mon (x.val * a) := by
      have h1 := quotRem_mul hg_mon x.val a
      rw [quotRem_self_val hg_mon x] at h1
      exact h1.symm
    rw [hstep, mul_comm]
    apply (quotRem_eq_iff hg_mon (a * x.val) qOne).mpr
    refine ⟨-b, ?_⟩
    have h1 := congrArg (· + -(b * g)) hab
    rw [add_assoc, ring_add_neg_cancel, add_zero, ← ring_neg_mul, add_comm] at h1
    exact h1
  have hinv_zero : qInv qZero = qZero := by dsimp only [qInv, qZero]; rw [dif_pos rfl]
  have hpair : ∃ x y : QuotPoly g d, x ≠ y := ⟨qZero, qOne, fun h => by
    have h0 := congrArg (fun u : QuotPoly g d => u.val.coeff 0) h
    exact field_one_ne_zero h0.symm⟩
  exact ⟨
    { add := qAdd
      zero := qZero
      neg := qNeg
      mul := qMul
      one := qOne
      inv := qInv
      nsmul := @nsmulRec _ ⟨qZero⟩ ⟨qAdd⟩
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := @zsmulRec _ ⟨qZero⟩ ⟨qAdd⟩ ⟨qNeg⟩ (@nsmulRec _ ⟨qZero⟩ ⟨qAdd⟩)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      npow := @npowRec _ ⟨qOne⟩ ⟨qMul⟩
      npow_zero := fun _ => rfl
      npow_succ := fun _ _ => rfl
      add_assoc := fun a b c => quotPoly_ext (add_assoc a.val b.val c.val)
      zero_add := fun a => quotPoly_ext (zero_add a.val)
      add_zero := fun a => quotPoly_ext (add_zero a.val)
      add_comm := fun a b => quotPoly_ext (add_comm a.val b.val)
      neg_add_cancel := fun a => quotPoly_ext (neg_add_cancel a.val)
      mul_assoc := hmul_assoc
      mul_comm := hmul_comm
      one_mul := hone_mul
      mul_one := hmul_one
      left_distrib := hleft_distrib
      right_distrib := hright_distrib
      zero_mul := hzero_mul
      mul_zero := hmul_zero
      mul_inv_cancel := hmul_inv
      inv_zero := hinv_zero
      exists_pair_ne := hpair
      nnqsmul := _
      qsmul := _ }⟩

private noncomputable def quotRemHom {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hd : 1 ≤ d) (hg_mon : IsMonicDeg g d) (hg_irred : IsIrredPoly g) :
    @RingHom' (Poly k) (QuotPoly g d) _ ((mkQuotField hd hg_mon hg_irred).field).toCommRing :=
  let : Field (QuotPoly g d) := (mkQuotField hd hg_mon hg_irred).field
  { toFun := quotRem hg_mon
    map_zero := quotPoly_ext (congrArg QuotPoly.val (quotRem_self_val hg_mon ⟨0, fun _ _ => rfl⟩))
    map_one := quotPoly_ext (congrArg QuotPoly.val (quotRem_self_val hg_mon ⟨1, fun n hn => by
      cases n with | zero => omega | succ _ => rfl⟩))
    map_add := fun f₁ f₂ => quotPoly_ext (quotRem_add hg_mon f₁ f₂)
    map_mul := fun f₁ f₂ => quotRem_mul hg_mon f₁ f₂ }

private noncomputable def quotEmb {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hd : 1 ≤ d) (hg_mon : IsMonicDeg g d) (hg_irred : IsIrredPoly g) :
    @RingHom' k (QuotPoly g d) _ ((mkQuotField hd hg_mon hg_irred).field).toCommRing :=
  let : Field (QuotPoly g d) := (mkQuotField hd hg_mon hg_irred).field
  { toFun := fun c => ⟨polyC c, fun n hn => by cases n with | zero => omega | succ _ => rfl⟩
    map_zero := quotPoly_ext polyC_zero
    map_one := quotPoly_ext polyC_one
    map_add := fun a b => quotPoly_ext (polyC_add a b)
    map_mul := fun a b => by
      have h1 : (⟨polyC (a * b), fun n hn => by cases n with | zero => omega | succ _ => rfl⟩ : QuotPoly g d) =
          quotRem hg_mon (polyC a * polyC b) := by
        rw [← polyC_mul]
        exact (quotRem_self_val hg_mon ⟨polyC (a * b), fun n hn => by
          cases n with | zero => omega | succ _ => rfl⟩).symm
      exact h1 }

private theorem quotEmb_inj {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hd : 1 ≤ d) (hg_mon : IsMonicDeg g d) (hg_irred : IsIrredPoly g) {a b : k}
    (h : @RingHom'.toFun k (QuotPoly g d) _ ((mkQuotField hd hg_mon hg_irred).field).toCommRing
          (quotEmb hd hg_mon hg_irred) a =
         @RingHom'.toFun k (QuotPoly g d) _ ((mkQuotField hd hg_mon hg_irred).field).toCommRing
          (quotEmb hd hg_mon hg_irred) b) :
    a = b :=
  congrArg (fun u : QuotPoly g d => u.val.coeff 0) h

private theorem quotRem_polyC {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hd : 1 ≤ d) (hg_mon : IsMonicDeg g d) (hg_irred : IsIrredPoly g) (c : k) :
    quotRem hg_mon (polyC c) =
      @RingHom'.toFun k (QuotPoly g d) _ ((mkQuotField hd hg_mon hg_irred).field).toCommRing
        (quotEmb hd hg_mon hg_irred) c :=
  quotRem_self_val hg_mon ⟨polyC c, fun n hn => by cases n with | zero => omega | succ _ => rfl⟩

/-! ### 4. Characteristic `p` Arithmetic, Freshman's Dream, and Irreducibility of `X^p - t` -/

private theorem nat_prime_coprime_natCast_ne_zero {k : Type u} [Field k] {p : Nat}
    (hp : IsPrimeNat p) (hchar : natCastRing (R := k) p = 0) {n : Nat} (hn : ¬ p ∣ n) :
    natCastRing (R := k) n ≠ 0 := by
  -- Use Euclidean algorithm on `Nat.gcd n p = 1`
  have hgcd : Nat.gcd n p = 1 := by
    have hdvd : Nat.gcd n p ∣ p := Nat.gcd_dvd_right n p
    rcases hp.2 _ hdvd with h1 | hp'
    · exact h1
    · exfalso; apply hn; rw [← hp']; exact Nat.gcd_dvd_left n p
  -- Strong induction: if `natCastRing a = 0` and `natCastRing b = 0`, then `natCastRing (Nat.gcd a b) = 0`
  have hgcd0 : ∀ b a : Nat, natCastRing (R := k) a = 0 → natCastRing (R := k) b = 0 →
      natCastRing (R := k) (Nat.gcd a b) = 0 := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro a ha hb
      by_cases hb0 : b = 0
      · subst hb0; simpa using ha
      · have hmod : natCastRing (R := k) (a % b) = 0 := by
          have hdiv := Nat.div_add_mod a b
          have h1 := congrArg (natCastRing (R := k)) hdiv
          rw [natCastRing_add, natCastRing_mul, hb, ring_zero_mul, zero_add] at h1
          exact h1.trans ha
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
        exact ih (a % b) (Nat.mod_lt a (Nat.pos_of_ne_zero hb0)) b hb hmod
  intro hn0
  have h1 := hgcd0 p n hn0 hchar
  rw [hgcd] at h1
  change (0 : k) + 1 = 0 at h1
  rw [zero_add] at h1
  exact field_one_ne_zero h1

private def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

private theorem natChoose_zero_right (n : Nat) : natChoose n 0 = 1 := by
  cases n <;> rfl

private theorem natChoose_succ_succ (n k : Nat) :
    natChoose (n + 1) (k + 1) = natChoose n k + natChoose n (k + 1) := rfl

private theorem natChoose_self (n : Nat) : natChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hgt : ∀ a b : Nat, a < b → natChoose a b = 0 := by
      intro a; induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ r ihr =>
        intro b hb; cases b with
        | zero => omega
        | succ s => show natChoose r s + natChoose r (s + 1) = 0; rw [ihr s (by omega), ihr (s + 1) (by omega)]
    show natChoose m m + natChoose m (m + 1) = 1
    rw [ih, hgt m (m + 1) (Nat.lt_succ_self m)]

private theorem natChoose_one (n : Nat) : natChoose n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    show natChoose m 0 + natChoose m 1 = m + 1
    rw [natChoose_zero_right, ih, Nat.add_comm]

private theorem nat_choose_mul_eq (n k : Nat) :
    (k + 1) * natChoose (n + 1) (k + 1) = (n + 1) * natChoose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ m => rfl
  | succ m ih =>
    cases k with
    | zero =>
      rw [Nat.one_mul, natChoose_one, natChoose_zero_right, Nat.mul_one]
    | succ j =>
      rw [natChoose_succ_succ (m + 1) (j + 1), Nat.mul_add]
      have h1 := ih (j + 1)
      have h2 := ih j
      have h3 : (j + 2) * natChoose (m + 1) (j + 1) =
          (j + 1) * natChoose (m + 1) (j + 1) + natChoose (m + 1) (j + 1) := by
        rw [Nat.add_mul (j + 1) 1, Nat.one_mul]
      rw [h3, h2, h1, natChoose_succ_succ m j]
      have : ∀ a b : Nat, (m + 1) * a + (a + b) + (m + 1) * b = (m + 2) * (a + b) := by
        intro a b
        rw [Nat.mul_add, Nat.add_mul (m + 1) 1 a, Nat.add_mul (m + 1) 1 b, Nat.one_mul, Nat.one_mul]
        omega
      exact this _ _

private theorem nat_prime_dvd_choose {p i : Nat} (hp : IsPrimeNat p) (hi1 : 0 < i) (hi2 : i < p) :
    p ∣ natChoose p i := by
  have hp1 : p = (p - 1) + 1 := by omega
  have hi_eq : i = (i - 1) + 1 := by omega
  have hmul : i * natChoose p i = p * natChoose (p - 1) (i - 1) := by
    have h0 := nat_choose_mul_eq (p - 1) (i - 1)
    rw [← hi_eq, ← hp1] at h0
    exact h0
  have hdvd_prod : p ∣ i * natChoose p i := ⟨natChoose (p - 1) (i - 1), hmul⟩
  -- Since `gcd(i, p) = 1`, `p ∣ i * c → p ∣ c`
  have hcop : Nat.gcd i p = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_right i p) with h1 | hp'
    · exact h1
    · exfalso
      have hle : p ≤ i := Nat.le_of_dvd hi1 (by rw [← hp']; exact Nat.gcd_dvd_left i p)
      omega
  have hbez : ∀ a b : Nat, Nat.gcd a b = 1 → ∀ c : Nat, b ∣ a * c → b ∣ c := by
    intro a b hgb c hbc
    have h1 : b ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd hbc (Nat.dvd_mul_right b c)
    rw [Nat.gcd_mul_right, hgb, Nat.one_mul] at h1
    exact h1
  exact hbez i p hcop (natChoose p i) hdvd_prod

private theorem binomial_ringPow {R : Type u} [CommRing R] (a b : R) (n : Nat) :
    ringPow (a + b) n =
    sumNat (n + 1) (fun i => natCastRing (natChoose n i) * (ringPow a i * ringPow b (n - i))) := by
  induction n with
  | zero =>
    show (1 : R) = 0 + (0 + 1) * (1 * 1)
    rw [zero_add, zero_add, mul_one, mul_one]
  | succ m ih =>
    show ringPow (a + b) m * (a + b) = _
    rw [ih, left_distrib, sumNat_mul_right, sumNat_mul_right]
    -- First sum: `∑_{i=0}^m C(m,i) a^(i+1) b^(m-i)`; Second sum: `∑_{i=0}^m C(m,i) a^i b^(m+1-i)`
    have hA : sumNat (m + 1) (fun i => natCastRing (natChoose m i) * (ringPow a i * ringPow b (m - i)) * a) =
        sumNat (m + 2) (fun j => if j = 0 then (0 : R) else
          natCastRing (natChoose m (j - 1)) * (ringPow a j * ringPow b (m + 1 - j))) := by
      have hshift : ∀ (k : Nat) (u : Nat → R), u 0 = 0 →
          sumNat (k + 1) u = sumNat k (fun i => u (i + 1)) := by
        intro k u hu0; induction k with
        | zero => show 0 + u 0 = 0; rw [hu0, add_zero]
        | succ r ihr => show sumNat (r + 1) u + u (r + 1) = sumNat r (fun i => u (i + 1)) + u (r + 1); rw [ihr]
      symm
      rw [hshift (m + 1) _ rfl]
      apply sumNat_congr; intro i _
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hsub : m + 1 - (i + 1) = m - i := by omega
      rw [hsub]
      show natCastRing (natChoose m i) * ((ringPow a i * a) * ringPow b (m - i)) =
        natCastRing (natChoose m i) * (ringPow a i * ringPow b (m - i)) * a
      rw [mul_assoc, mul_assoc, mul_comm a (ringPow b (m - i)), ← mul_assoc (ringPow a i)]
    have hB : sumNat (m + 1) (fun i => natCastRing (natChoose m i) * (ringPow a i * ringPow b (m - i)) * b) =
        sumNat (m + 2) (fun j => if j = m + 1 then (0 : R) else
          natCastRing (natChoose m j) * (ringPow a j * ringPow b (m + 1 - j))) := by
      show _ = sumNat (m + 1) _ + (if m + 1 = m + 1 then (0 : R) else _)
      simp only [↓reduceIte, add_zero]
      apply sumNat_congr; intro i hi
      have hne : i ≠ m + 1 := by omega
      simp only [hne, ↓reduceIte]
      have hsub : m + 1 - i = (m - i) + 1 := by omega
      rw [hsub]
      show natCastRing (natChoose m i) * (ringPow a i * ringPow b (m - i)) * b =
        natCastRing (natChoose m i) * (ringPow a i * (ringPow b (m - i) * b))
      rw [mul_assoc, mul_assoc]
    rw [hA, hB, ← sumNat_add]
    apply sumNat_congr; intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, Nat.zero_ne_add_one, zero_add, natChoose_zero_right]
    · by_cases hjm : j = m + 1
      · subst hjm
        simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, Nat.add_sub_cancel, natChoose_self]
      · simp only [hj0, hjm, ↓reduceIte]
        have hj1 : j = (j - 1) + 1 := by omega
        rw [← right_distrib, ← natCastRing_add]
        congr 2
        have h0 := natChoose_succ_succ m (j - 1)
        rw [← hj1] at h0
        exact h0.symm

private theorem ringPow_add_prime {R : Type u} [CommRing R] {p : Nat}
    (hp : IsPrimeNat p) (hchar : natCastRing (R := R) p = 0) (a b : R) :
    ringPow (a + b) p = ringPow a p + ringPow b p := by
  rw [binomial_ringPow a b p]
  have hmid : ∀ i : Nat, i < p + 1 →
      natCastRing (R := R) (natChoose p i) * (ringPow a i * ringPow b (p - i)) =
      (if i = 0 then ringPow b p else 0) + (if i = p then ringPow a p else 0) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have h0p : (0 : Nat) ≠ p := by have := hp.1; omega
      simp only [↓reduceIte, h0p, add_zero, natChoose_zero_right, Nat.sub_zero]
      show (0 + 1) * (1 * ringPow b p) = ringPow b p
      rw [zero_add, one_mul, one_mul]
    · by_cases hip : i = p
      · subst hip
        simp only [hi0, ↓reduceIte, zero_add, natChoose_self, Nat.sub_self]
        show (0 + 1) * (ringPow a i * 1) = ringPow a i
        rw [zero_add, one_mul, mul_one]
      · simp only [hi0, hip, ↓reduceIte, add_zero]
        have h0lt : 0 < i := by omega
        have hilt : i < p := by omega
        have hdvd := nat_prime_dvd_choose hp h0lt hilt
        rcases hdvd with ⟨q, hq⟩
        rw [hq, natCastRing_mul, hchar, ring_zero_mul, ring_zero_mul]
  rw [sumNat_congr hmid, sumNat_add]
  have h0lt : 0 < p + 1 := Nat.zero_lt_succ p
  have hplt : p < p + 1 := Nat.lt_succ_self p
  rw [sumNat_ite (p + 1) 0 (fun _ => ringPow b p) h0lt,
      sumNat_ite (p + 1) p (fun _ => ringPow a p) hplt, add_comm]

private theorem ringPow_sub_prime {R : Type u} [CommRing R] {p : Nat}
    (hp : IsPrimeNat p) (hchar : natCastRing (R := R) p = 0) (a b : R) :
    ringPow (a + -b) p = ringPow a p + -ringPow b p := by
  have h1 : ringPow (a + -b) p + ringPow b p = ringPow a p := by
    rw [← ringPow_add_prime hp hchar, add_assoc, neg_add_cancel, add_zero]
  have h2 := congrArg (· + -ringPow b p) h1
  rw [add_assoc, ring_add_neg_cancel, add_zero] at h2
  exact h2

private theorem ringPow_sumNat_prime {R : Type u} [CommRing R] {p : Nat}
    (hp : IsPrimeNat p) (hchar : natCastRing (R := R) p = 0) (n : Nat) (u : Nat → R) :
    ringPow (sumNat n u) p = sumNat n (fun i => ringPow (u i) p) := by
  induction n with
  | zero =>
    have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
    rw [hp1]; exact ringPow_zero_succ (p - 1)
  | succ k ih =>
    show ringPow (sumNat k u + u k) p = sumNat k (fun i => ringPow (u i) p) + ringPow (u k) p
    rw [ringPow_add_prime hp hchar, ih]

private theorem poly_X_pow_sub_C_irred {k : Type u} [Field k] {p : Nat}
    (hp : IsPrimeNat p) (hchar : natCastRing (R := k) p = 0) {t : k}
    (ht : ∀ b : k, ringPow b p ≠ t) :
    IsIrredPoly (polyPow (polyX : Poly k) p + -polyC t) := by
  let f : Poly k := polyPow polyX p + -polyC t
  have hf_mon : IsMonicDeg f p := by
    constructor
    · show (polyPow (polyX : Poly k) p).coeff p + -(polyC t).coeff p = 1
      rw [polyX_pow_coeff]; simp only [↓reduceIte]
      have hp0 : p ≠ 0 := by have := hp.1; omega
      have hct : (polyC t).coeff p = 0 := by cases p with | zero => exact absurd rfl hp0 | succ _ => rfl
      rw [hct, ring_neg_zero, add_zero]
    · intro n hn
      show (polyPow (polyX : Poly k) p).coeff n + -(polyC t).coeff n = 0
      rw [polyX_pow_coeff]
      have hnp : n ≠ p := by omega
      have hn0 : n ≠ 0 := by have := hp.1; omega
      have hct : (polyC t).coeff n = 0 := by cases n with | zero => exact absurd rfl hn0 | succ _ => rfl
      simp only [hnp, ↓reduceIte, hct, ring_neg_zero, add_zero]
  have hf_deg : HasDeg f p := ⟨by rw [hf_mon.1]; exact field_one_ne_zero, hf_mon.2⟩
  refine ⟨⟨p, by have := hp.1; omega, hf_deg⟩, ?_⟩
  intro a b hab
  change f = a * b at hab
  apply Classical.byContradiction; intro hneither
  have ha_ne : a ≠ 0 := by intro h0; rw [h0, ring_zero_mul] at hab; exact hf_deg.1 (by rw [hab]; rfl)
  have hb_ne : b ≠ 0 := by intro h0; rw [h0, ring_mul_zero] at hab; exact hf_deg.1 (by rw [hab]; rfl)
  rcases poly_exists_deg_of_ne_zero ha_ne with ⟨da, hda⟩
  rcases poly_exists_deg_of_ne_zero hb_ne with ⟨db, hdb⟩
  have hda_pos : 1 ≤ da := by
    apply Classical.byContradiction; intro h0
    have hda0 : da = 0 := by omega
    subst hda0
    exact hneither (Or.inl ⟨a.coeff 0, poly_hasDeg_zero_iff_polyC hda.2⟩)
  have hdb_pos : 1 ≤ db := by
    apply Classical.byContradiction; intro h0
    have hdb0 : db = 0 := by omega
    subst hdb0
    exact hneither (Or.inr ⟨b.coeff 0, poly_hasDeg_zero_iff_polyC hdb.2⟩)
  have hsum_deg : da + db = p := by
    have hprod := poly_mul_hasDeg_field hda hdb
    rw [← hab] at hprod
    exact poly_hasDeg_unique hprod hf_deg
  -- Take a minimal-degree monic factor `q` of `f` with `1 ≤ dq < p`
  have hex_fac : ∃ m : Nat, 1 ≤ m ∧ m < p ∧ ∃ q : Poly k, IsMonicDeg q m ∧ ∃ r : Poly k, f = q * r := by
    let c := (a.coeff da)⁻¹
    refine ⟨da, hda_pos, by omega, polyC c * a, ⟨by rw [polyC_mul_coeff, mul_comm]; exact Field.mul_inv_cancel _ hda.1,
      fun n hn => by rw [polyC_mul_coeff, hda.2 n hn, ring_mul_zero]⟩, polyC (a.coeff da) * b, ?_⟩
    rw [← mul_assoc, mul_assoc (polyC c) a, mul_comm a (polyC (a.coeff da)),
        ← mul_assoc (polyC c) (polyC (a.coeff da)) a, ← polyC_mul, mul_comm c, Field.mul_inv_cancel _ hda.1,
        polyC_one, one_mul, hab]
  have hmin_fac : ∃ m : Nat, (1 ≤ m ∧ m < p ∧ ∃ q : Poly k, IsMonicDeg q m ∧ ∃ r : Poly k, f = q * r) ∧
      ∀ m' < m, ¬ (1 ≤ m' ∧ m' < p ∧ ∃ q : Poly k, IsMonicDeg q m' ∧ ∃ r : Poly k, f = q * r) := by
    rcases hex_fac with ⟨m0, hm0⟩
    have hwo : ∀ n : Nat, (1 ≤ n ∧ n < p ∧ ∃ q : Poly k, IsMonicDeg q n ∧ ∃ r : Poly k, f = q * r) →
        ∃ m : Nat, (1 ≤ m ∧ m < p ∧ ∃ q : Poly k, IsMonicDeg q m ∧ ∃ r : Poly k, f = q * r) ∧
          ∀ m' < m, ¬ (1 ≤ m' ∧ m' < p ∧ ∃ q : Poly k, IsMonicDeg q m' ∧ ∃ r : Poly k, f = q * r) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn
        by_cases hlt : ∃ m' < n, 1 ≤ m' ∧ m' < p ∧ ∃ q : Poly k, IsMonicDeg q m' ∧ ∃ r : Poly k, f = q * r
        · rcases hlt with ⟨m', hm'lt, hm'⟩; exact ih m' hm'lt hm'
        · exact ⟨n, hn, fun m' hm'lt hmp => hlt ⟨m', hm'lt, hmp⟩⟩
    exact hwo m0 hm0
  rcases hmin_fac with ⟨m, ⟨hm1, hmp, q, hq_mon, r, hfr⟩, hminimal⟩
  have hq_deg : HasDeg q m := ⟨by rw [hq_mon.1]; exact field_one_ne_zero, hq_mon.2⟩
  have hq_irred : IsIrredPoly q := by
    refine ⟨⟨m, hm1, hq_deg⟩, ?_⟩
    intro u v huv
    change q = u * v at huv
    apply Classical.byContradiction; intro hne
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, ring_zero_mul] at huv; exact hq_deg.1 (by rw [huv]; rfl)
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, ring_mul_zero] at huv; exact hq_deg.1 (by rw [huv]; rfl)
    rcases poly_exists_deg_of_ne_zero hu_ne with ⟨du, hdu⟩
    rcases poly_exists_deg_of_ne_zero hv_ne with ⟨dv, hdv⟩
    have hdu1 : 1 ≤ du := by
      apply Classical.byContradiction; intro h0; have : du = 0 := by omega
      subst this; exact hne (Or.inl ⟨u.coeff 0, poly_hasDeg_zero_iff_polyC hdu.2⟩)
    have hdv1 : 1 ≤ dv := by
      apply Classical.byContradiction; intro h0; have : dv = 0 := by omega
      subst this; exact hne (Or.inr ⟨v.coeff 0, poly_hasDeg_zero_iff_polyC hdv.2⟩)
    have hduv : du + dv = m := by
      have hprod := poly_mul_hasDeg_field hdu hdv
      rw [← huv] at hprod; exact poly_hasDeg_unique hprod hq_deg
    let cu := (u.coeff du)⁻¹
    apply hminimal du (by omega)
    refine ⟨hdu1, by omega, polyC cu * u, ⟨by rw [polyC_mul_coeff, mul_comm]; exact Field.mul_inv_cancel _ hdu.1,
      fun n hn => by rw [polyC_mul_coeff, hdu.2 n hn, ring_mul_zero]⟩, polyC (u.coeff du) * (v * r), ?_⟩
    rw [← mul_assoc, mul_assoc (polyC cu) u, mul_comm u (polyC (u.coeff du)),
        ← mul_assoc (polyC cu) (polyC (u.coeff du)) u, ← polyC_mul, mul_comm cu, Field.mul_inv_cancel _ hdu.1,
        polyC_one, one_mul, ← mul_assoc u v r, ← huv, hfr]
  -- Form `L = QuotPoly q m`, let `α = rem X ∈ L`, so `α^p = ι(t)`
  let : Field (QuotPoly q m) := (mkQuotField hm1 hq_mon hq_irred).field
  let ι : RingHom' k (QuotPoly q m) := quotEmb hm1 hq_mon hq_irred
  let α : QuotPoly q m := quotRem hq_mon polyX
  have hcharL : natCastRing (R := QuotPoly q m) p = 0 := by
    rw [← natCastRing_hom ι p, hchar, ι.map_zero]
  have hα_pow : ringPow α p = ι.toFun t := by
    let hhom := quotRemHom hm1 hq_mon hq_irred
    have hf0 : hhom.toFun f = 0 := by
      show quotRem hq_mon f = ⟨0, fun _ _ => rfl⟩
      apply quotPoly_ext
      exact (quotRem_zero_iff_dvd hq_mon f).mpr ⟨r, by rw [hfr, mul_comm]⟩
    have hf_eval : hhom.toFun f = ringPow α p + -(ι.toFun t) := by
      dsimp only [f]
      have hneg : hhom.toFun (-polyC t) = -hhom.toFun (polyC t) := by
        have h1 : hhom.toFun (-polyC t) + hhom.toFun (polyC t) = 0 := by
          rw [← hhom.map_add, neg_add_cancel, hhom.map_zero]
        have h2 := congrArg (· + -hhom.toFun (polyC t)) h1
        rw [add_assoc, ring_add_neg_cancel, add_zero, zero_add] at h2
        exact h2
      rw [hhom.map_add, hneg, polyPow_eq_ringPow, ringPow_hom hhom]
      congr 1
      exact congrArg (- ·) (quotRem_polyC hm1 hq_mon hq_irred t)
    rw [hf_eval] at hf0
    have h2 := congrArg (· + ι.toFun t) hf0
    rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h2
    exact h2
  -- In `L[X]`, `polyMap ι f = (X - α)^p` and `polyMap ι q ∣ (X - α)^p`
  let qL : Poly (QuotPoly q m) := polyMap ι q
  let rL : Poly (QuotPoly q m) := polyMap ι r
  let lin : Poly (QuotPoly q m) := polyX + -polyC α
  have hfL : polyMap ι f = polyPow lin p := by
    dsimp only [f, lin]
    rw [polyMap_add, polyMap_neg, polyMap_pow, polyMap_X, polyMap_C, ← hα_pow]
    rw [polyPow_eq_ringPow, polyPow_eq_ringPow]
    rw [ringPow_sub_prime hp (poly_natCastRing_eq_zero p hcharL)]
    congr 2
    have hpowC : ∀ n : Nat, ringPow (polyC α) n = polyC (ringPow α n) := by
      intro n; induction n with
      | zero => exact polyC_one.symm
      | succ j ih => show ringPow (polyC α) j * polyC α = polyC (ringPow α j * α); rw [ih, polyC_mul]
    exact (hpowC p).symm
  have hqL_dvd : qL * rL = polyPow lin p := by
    rw [← hfL]; exact (polyMap_mul ι q r).symm.trans (congrArg (polyMap ι) hfr.symm)
  have hqL_mon : IsMonicDeg qL m :=
    ⟨by show ι.toFun (q.coeff m) = 1; rw [hq_mon.1, ι.map_one],
     fun n hn => by show ι.toFun (q.coeff n) = 0; rw [hq_mon.2 n hn, ι.map_zero]⟩
  -- Any monic divisor of `(X - α)^n` in `L[X]` of degree `k` equals `(X - α)^k`
  have hdvd_lin_pow : ∀ (n k : Nat) (u v : Poly (QuotPoly q m)),
      IsMonicDeg u k → u * v = polyPow lin n → u = polyPow lin k := by
    intro n
    induction n with
    | zero =>
      intro k u v hu huv
      have hu_deg : HasDeg u k := ⟨by rw [hu.1]; exact field_one_ne_zero, hu.2⟩
      have hv_ne : v ≠ 0 := by
        intro h0; rw [h0, ring_mul_zero] at huv
        have h1 : (polyPow lin 0).coeff 0 = 0 := by rw [← huv]; rfl
        exact field_one_ne_zero h1
      rcases poly_exists_deg_of_ne_zero hv_ne with ⟨dv, hdv⟩
      have hprod := poly_mul_hasDeg_field hu_deg hdv
      rw [huv] at hprod
      have h1deg : HasDeg (1 : Poly (QuotPoly q m)) 0 :=
        ⟨field_one_ne_zero, fun j hj => by cases j with | zero => omega | succ _ => rfl⟩
      have hk0 : k + dv = 0 := poly_hasDeg_unique hprod h1deg
      have hk : k = 0 := by omega
      subst hk
      have huC := poly_hasDeg_zero_iff_polyC hu.2
      rw [hu.1] at huC; exact huC
    | succ n ih =>
      intro k u v hu huv
      cases k with
      | zero =>
        have huC := poly_hasDeg_zero_iff_polyC hu.2
        rw [hu.1] at huC; exact huC
      | succ k' =>
        have hlin_eval : polyEval lin α = 0 := by
          dsimp only [lin]; unfold polyEval
          rw [polyEvalHom_add, polyEvalHom_X, polyEvalHom_neg, polyEvalHom_C]
          dsimp only [ringHomId]; exact ring_add_neg_cancel α
        have huv_eval : polyEval u α * polyEval v α = 0 := by
          unfold polyEval at hlin_eval ⊢
          rw [← polyEvalHom_mul, huv, polyEvalHom_pow, hlin_eval, ringPow_zero_succ]
        -- Actually `u` cannot be coprime to `X - α`: if `polyEval u α ≠ 0`, then `u ∣ (X - α)^(n+1)` is impossible since `deg u ≥ 1`
        -- Even simpler: prove `polyEval u α = 0` by induction on `n`? No, if `polyEval u α ≠ 0`, then `lin ∣ v` and we apply `ih` to `u * v' = lin^n`!
        by_cases huα : polyEval u α = 0
        · rcases (poly_eval_eq_zero_iff_dvd u α).mp huα with ⟨u', hu'⟩
          have hlin_mon : IsMonicDeg lin 1 := by
            constructor
            · show (1 : QuotPoly q m) + -(0 : QuotPoly q m) = 1; rw [ring_neg_zero, add_zero]
            · intro j hj; show (polyX : Poly (QuotPoly q m)).coeff j + -(polyC α).coeff j = 0
              cases j with
              | zero => omega
              | succ r => cases r with | zero => omega | succ _ => show (0 : QuotPoly q m) + -0 = 0; rw [ring_neg_zero, add_zero]
          have hu'_ne : u' ≠ 0 := by
            intro h0; rw [h0, ring_zero_mul] at hu'
            exact field_one_ne_zero (by rw [← hu.1, hu']; rfl)
          rcases poly_exists_deg_of_ne_zero hu'_ne with ⟨du', hdu'⟩
          have hprod := poly_mul_hasDeg_monic hdu' hlin_mon
          rw [← hu'] at hprod
          have hdu'_eq : du' = k' := by
            have hu_deg : HasDeg u (k' + 1) := ⟨by rw [hu.1]; exact field_one_ne_zero, hu.2⟩
            have h1 := poly_hasDeg_unique ⟨by rw [hprod.1]; exact hdu'.1, hprod.2⟩ hu_deg
            omega
          subst hdu'_eq
          have hu'_mon : IsMonicDeg u' du' := ⟨by rw [← hprod.1, hu.1], hdu'.2⟩
          have hcancel : u' * v = polyPow lin n := by
            have h1 : (u' * v + -polyPow lin n) * lin = 0 := by
              rw [right_distrib, ring_neg_mul, mul_assoc, mul_comm v lin, ← mul_assoc, ← hu', huv]
              exact ring_add_neg_cancel _
            rcases poly_mul_eq_zero_field h1 with h2 | hlin0
            · have h3 := congrArg (· + polyPow lin n) h2
              rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h3; exact h3
            · exact absurd (by rw [← hlin_mon.1, hlin0]; rfl) field_one_ne_zero
          rw [hu', ih du' u' v hu'_mon hcancel]; rfl
        · have hvα : polyEval v α = 0 := by
            rcases field_mul_eq_zero huv_eval with h1 | h2
            · exact absurd h1 huα
            · exact h2
          rcases (poly_eval_eq_zero_iff_dvd v α).mp hvα with ⟨v', hv'⟩
          have hcancel : u * v' = polyPow lin n := by
            have h1 : (u * v' + -polyPow lin n) * lin = 0 := by
              rw [right_distrib, ring_neg_mul, mul_assoc, ← hv', huv]
              exact ring_add_neg_cancel _
            rcases poly_mul_eq_zero_field h1 with h2 | hlin0
            · have h3 := congrArg (· + polyPow lin n) h2
              rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h3; exact h3
            · have h10 : lin.coeff 1 = 1 := by show (1 : QuotPoly q m) + -0 = 1; rw [ring_neg_zero, add_zero]
              exact absurd (by rw [← h10, hlin0]; rfl) field_one_ne_zero
          exact ih (k' + 1) u v' hu hcancel
  have hqL_eq : qL = polyPow lin m := hdvd_lin_pow p m qL rL hqL_mon hqL_dvd
  -- Compare the `X^(m - 1)` coefficient of `qL = (X - α)^m`: it equals `-natCastRing m * α`
  have hcoeff_lin_pow : ∀ n : Nat, (polyPow lin (n + 1)).coeff n = -(natCastRing (n + 1) * α) := by
    intro n; induction n with
    | zero =>
      show (1 * lin).coeff 0 = -((0 + 1) * α)
      rw [one_mul, zero_add, one_mul]
      show (0 : QuotPoly q m) + -α = -α
      exact zero_add _
    | succ j ih =>
      show (polyPow lin (j + 1) * lin).coeff (j + 1) = -(natCastRing (j + 2) * α)
      have hlin_deg : IsMonicDeg lin 1 := by
        constructor
        · show (1 : QuotPoly q m) + -0 = 1; rw [ring_neg_zero, add_zero]
        · intro r hr; show (polyX : Poly (QuotPoly q m)).coeff r + -(polyC α).coeff r = 0
          cases r with
          | zero => omega
          | succ s => cases s with | zero => omega | succ _ => show (0 : QuotPoly q m) + -0 = 0; rw [ring_neg_zero, add_zero]
      have hpow_mon : ∀ r : Nat, IsMonicDeg (polyPow lin r) r := by
        intro r; induction r with
        | zero => exact ⟨rfl, fun s hs => by cases s with | zero => omega | succ _ => rfl⟩
        | succ s ihs =>
          have h1 := poly_mul_hasDeg_monic ⟨by rw [ihs.1]; exact field_one_ne_zero, ihs.2⟩ hlin_deg
          exact ⟨by show (polyPow lin s * lin).coeff (s + 1) = 1; rw [h1.1, ihs.1], h1.2⟩
      -- `(u * (X - α)).coeff (j+1) = u.coeff j - α * u.coeff (j+1)`
      rw [poly_coeff_mul]
      rw [sumNat_congr (v := fun i =>
        (if i = j then (polyPow lin (j + 1)).coeff j else 0) +
        (if i = j + 1 then (polyPow lin (j + 1)).coeff (j + 1) * (-α) else 0)) (fun i hi => by
          by_cases hij : i = j
          · subst hij
            have hne : i ≠ i + 1 := by omega
            simp only [↓reduceIte, hne, add_zero, Nat.add_sub_cancel_left]
            rw [hlin_deg.1, mul_one]
          · by_cases hij1 : i = j + 1
            · subst hij1
              simp only [hij, ↓reduceIte, zero_add, Nat.sub_self]
              congr 1; show (0 : QuotPoly q m) + -α = -α; exact zero_add _
            · simp only [hij, hij1, ↓reduceIte, add_zero]
              have hgt : 1 < j + 1 - i := by omega
              rw [hlin_deg.2 _ hgt, ring_mul_zero])]
      rw [sumNat_add, sumNat_ite (j + 2) j _ (by omega), sumNat_ite (j + 2) (j + 1) _ (by omega)]
      rw [ih, (hpow_mon (j + 1)).1, one_mul]
      show -(natCastRing (j + 1) * α) + -α = -((natCastRing (j + 1) + 1) * α)
      rw [right_distrib, one_mul, ring_neg_add]
  have hm_eq : m = (m - 1) + 1 := by omega
  have hcoeff := congrArg (fun u : Poly (QuotPoly q m) => u.coeff (m - 1)) hqL_eq
  have hcoeff' : ι.toFun (q.coeff (m - 1)) = -(natCastRing m * α) := by
    have hpow : (polyPow lin m).coeff (m - 1) = -(natCastRing m * α) := by
      have h1 := hcoeff_lin_pow (m - 1)
      rw [← hm_eq] at h1
      exact h1
    exact hcoeff.trans hpow
  -- Since `1 ≤ m < p`, `natCastRing m ≠ 0` in `k`, so `α ∈ ι(k)`!
  have hm_ndvd : ¬ p ∣ m := fun hd => by
    have hle := Nat.le_of_dvd (by omega) hd; omega
  have hm_ne : natCastRing (R := k) m ≠ 0 := nat_prime_coprime_natCast_ne_zero hp hchar hm_ndvd
  let b0 : k := -(q.coeff (m - 1) * (natCastRing (R := k) m)⁻¹)
  have hb0_eq : ι.toFun b0 = α := by
    have h1 : ι.toFun (natCastRing (R := k) m) * ι.toFun b0 = ι.toFun (natCastRing (R := k) m) * α := by
      rw [← ι.map_mul]
      dsimp only [b0]
      rw [ring_mul_neg, ← mul_assoc, mul_comm (natCastRing (R := k) m) (q.coeff (m - 1)),
          mul_assoc, Field.mul_inv_cancel _ hm_ne, mul_one]
      have hneg_hom : ι.toFun (-(q.coeff (m - 1))) = -ι.toFun (q.coeff (m - 1)) := by
        have h0 : ι.toFun (-(q.coeff (m - 1))) + ι.toFun (q.coeff (m - 1)) = 0 := by
          rw [← ι.map_add, neg_add_cancel, ι.map_zero]
        have h2 := congrArg (· + -ι.toFun (q.coeff (m - 1))) h0
        rw [add_assoc, ring_add_neg_cancel, add_zero, zero_add] at h2
        exact h2
      rw [hneg_hom, hcoeff', ring_neg_neg, natCastRing_hom]
    have hmL_ne : ι.toFun (natCastRing (R := k) m) ≠ 0 := fun h0 =>
      hm_ne (quotEmb_inj hm1 hq_mon hq_irred (h0.trans ι.map_zero.symm))
    have h2 := congrArg ((ι.toFun (natCastRing (R := k) m))⁻¹ * ·) h1
    rw [← mul_assoc, ← mul_assoc, mul_comm (ι.toFun _)⁻¹, Field.mul_inv_cancel _ hmL_ne,
        one_mul, one_mul] at h2
    exact h2
  have hb0_pow : ringPow b0 p = t := by
    apply quotEmb_inj hm1 hq_mon hq_irred
    rw [ringPow_hom ι, hb0_eq, hα_pow]
  exact ht b0 hb0_pow

/-! ### 5. Part 1: Perfect Fields (`IsRegularAt f m ↔ IsSmoothAt f m`) -/

private theorem ideal2_neg_mem {k : Type u} [CommRing k] {m : Ideal2 k} {f : Poly2 k}
    (hf : m.mem f) : m.mem (-f) := by
  have h : -f = (-1 : Poly2 k) * f := by rw [ring_neg_mul, one_mul]
  rw [h]
  exact m.mul_mem (-1) hf

private theorem ideal2_sub_mem {k : Type u} [CommRing k] {m : Ideal2 k} {f g : Poly2 k}
    (hf : m.mem f) (hg : m.mem g) : m.mem (f + -g) :=
  m.add_mem hf (ideal2_neg_mem hg)

private theorem isMaximalIdeal2_prime {k : Type u} [CommRing k] {m : Ideal2 k}
    (hm : IsMaximalIdeal2 m) {a b : Poly2 k} (hab : m.mem (a * b)) :
    m.mem a ∨ m.mem b := by
  by_cases ha : m.mem a
  · exact Or.inl ha
  · right
    rcases hm.2 a ha with ⟨u, g, hg, hu⟩
    have h1 : b = u * (a * b) + g * b := by
      calc b = 1 * b := (one_mul b).symm
        _ = (u * a + g) * b := by rw [hu]
        _ = u * (a * b) + g * b := by rw [right_distrib, mul_assoc]
    rw [h1]
    exact m.add_mem (m.mul_mem u hab) (by rw [mul_comm]; exact m.mul_mem b hg)

private theorem idealSq_partials_mem {k : Type u} [CommRing k] {m : Ideal2 k} {f : Poly2 k}
    (hf : IdealSq m f) : m.mem (partialX f) ∧ m.mem (partialY f) := by
  induction hf with
  | zero =>
    rw [partialX_zero]
    exact ⟨m.zero_mem, by show m.mem (polyDeriv 0); rw [polyDeriv_zero]; exact m.zero_mem⟩
  | add _ _ ih₁ ih₂ =>
    exact ⟨by rw [partialX_add]; exact m.add_mem ih₁.1 ih₂.1,
           by show m.mem (polyDeriv (_ + _)); rw [polyDeriv_add]; exact m.add_mem ih₁.2 ih₂.2⟩
  | mul ha hb =>
    refine ⟨?_, ?_⟩
    · rw [partialX_mul]
      exact m.add_mem (m.mul_mem _ hb) (by rw [mul_comm]; exact m.mul_mem _ ha)
    · show m.mem (polyDeriv (_ * _))
      rw [polyDeriv_mul]
      exact m.add_mem (m.mul_mem _ hb) (by rw [mul_comm]; exact m.mul_mem _ ha)

private def linComb {k : Type u} [CommRing k] (d : Nat) (c : Nat → k)
    (v : Nat → Nat → k) (j : Nat) : k :=
  sumNat d (fun i => c i * v i j)

private theorem sumNat_swap_two {M : Type u} [AddCommGroup M] (n a b : Nat)
    (ha : a < n) (hb : b < n) (f : Nat → M) :
    sumNat n (fun i => f (if i = a then b else if i = b then a else i)) = sumNat n f := by
  by_cases hab : a = b
  · subst hab
    apply sumNat_congr; intro i _
    by_cases hia : i = a <;> simp [hia]
  · let sw (i : Nat) : Nat := if i = a then b else if i = b then a else i
    have hdiff : sumNat n (fun i => f (sw i) + -f i) = 0 := by
      have hterm : ∀ i < n, f (sw i) + -f i =
          (if i = a then f b + -f a else 0) + (if i = b then f a + -f b else 0) := by
        intro i _
        by_cases hia : i = a
        · subst hia; simp only [sw, ↓reduceIte, hab, add_zero]
        · by_cases hib : i = b
          · subst hib; simp only [sw, hia, ↓reduceIte, zero_add]
          · simp only [sw, hia, hib, ↓reduceIte, add_zero]
            rw [add_comm (f i) (-f i), neg_add_cancel]
      rw [sumNat_congr hterm, sumNat_add,
          sumNat_ite n a (fun _ => f b + -f a) ha,
          sumNat_ite n b (fun _ => f a + -f b) hb]
      rw [add_assoc (f b), ← add_assoc (-f a), neg_add_cancel, zero_add, add_comm (f b) (-f b), neg_add_cancel]
    rw [sumNat_add, sumNat_neg] at hdiff
    have h1 := congrArg (· + sumNat n f) hdiff
    rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h1
    exact h1

private theorem linIndep_span {k : Type u} [Field k] (d : Nat) :
    ∀ (v : Nat → Nat → k),
      (∀ c : Nat → k, (∀ j < d, linComb d c v j = 0) → ∀ i < d, c i = 0) →
      ∀ w : Nat → k, ∃ c : Nat → k, ∀ j < d, linComb d c v j = w j := by
  induction d with
  | zero =>
    intro _ _ _
    exact ⟨fun _ => 0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    intro v hv w
    -- Step 1: find `i₀ < n + 1` with `v i₀ n ≠ 0`
    have hex : ∃ i₀ < n + 1, v i₀ n ≠ 0 := by
      apply Classical.byContradiction; intro hall
      have hzero_col : ∀ i < n + 1, v i n = 0 := fun i hi => by
        apply Classical.byContradiction; intro hne; exact hall ⟨i, hi, hne⟩
      by_cases hind : ∀ c : Nat → k, (∀ j < n, linComb n c v j = 0) → ∀ i < n, c i = 0
      · rcases ih v hind (fun j => v n j) with ⟨c₀, hc₀⟩
        let c (i : Nat) : k := if i < n then c₀ i else -1
        have hc_zero : ∀ j < n + 1, linComb (n + 1) c v j = 0 := by
          intro j hj
          show sumNat n (fun i => c i * v i j) + c n * v n j = 0
          have hcn : c n = -1 := by dsimp only [c]; simp only [Nat.lt_irrefl, ↓reduceIte]
          have hsum : sumNat n (fun i => c i * v i j) = linComb n c₀ v j :=
            sumNat_congr (fun i hi => by dsimp only [c]; simp only [hi, ↓reduceIte])
          rw [hsum, hcn, ring_neg_mul, one_mul]
          by_cases hjn : j < n
          · rw [hc₀ j hjn, ring_add_neg_cancel]
          · have hjeq : j = n := by omega
            rw [hjeq]
            have h0 : linComb n c₀ v n = 0 := by
              unfold linComb
              rw [sumNat_congr (v := fun _ => (0 : k)) (fun i hi => by
                rw [hzero_col i (by omega), ring_mul_zero]), sumNat_zero]
            rw [h0, hzero_col n (Nat.lt_succ_self n), ring_neg_zero, add_zero]
        have h1 : c n = 0 := hv c hc_zero n (Nat.lt_succ_self n)
        have hcn : c n = -1 := by dsimp only [c]; simp only [Nat.lt_irrefl, ↓reduceIte]
        rw [hcn] at h1
        have h2 := congrArg (- ·) h1
        rw [ring_neg_neg, ring_neg_zero] at h2
        exact field_one_ne_zero h2
      · -- There is a nontrivial linear dependence among the first `n` rows on columns `< n`
        have hdep : ∃ c₀ : Nat → k, (∀ j < n, linComb n c₀ v j = 0) ∧ ∃ i₀ < n, c₀ i₀ ≠ 0 := by
          apply Classical.byContradiction; intro hno
          apply hind
          intro c₀ hc₀ i hi
          apply Classical.byContradiction; intro hne
          exact hno ⟨c₀, hc₀, i, hi, hne⟩
        rcases hdep with ⟨c₀, hc₀, i₀, hi₀, hci₀⟩
        let c (i : Nat) : k := if i < n then c₀ i else 0
        have hc_zero : ∀ j < n + 1, linComb (n + 1) c v j = 0 := by
          intro j hj
          show sumNat n (fun i => c i * v i j) + c n * v n j = 0
          have hcn : c n = 0 := by dsimp only [c]; simp only [Nat.lt_irrefl, ↓reduceIte]
          rw [hcn, ring_zero_mul, add_zero]
          have hsum : sumNat n (fun i => c i * v i j) = linComb n c₀ v j :=
            sumNat_congr (fun i hi => by dsimp only [c]; simp only [hi, ↓reduceIte])
          rw [hsum]
          by_cases hjn : j < n
          · exact hc₀ j hjn
          · have hjeq : j = n := by omega
            rw [hjeq]
            unfold linComb
            rw [sumNat_congr (v := fun _ => (0 : k)) (fun i hi => by
              rw [hzero_col i (by omega), ring_mul_zero]), sumNat_zero]
        have h1 : c i₀ = 0 := hv c hc_zero i₀ (by omega)
        dsimp only [c] at h1
        simp only [hi₀, ↓reduceIte] at h1
        exact hci₀ h1
    rcases hex with ⟨i₀, hi₀, hvi₀⟩
    -- Step 2: swap row `i₀` with row `n`
    let sw (i : Nat) : Nat := if i = i₀ then n else if i = n then i₀ else i
    have hsw_inv : ∀ i, sw (sw i) = i := fun i => by
      dsimp only [sw]
      by_cases h1 : i = i₀
      · subst h1
        by_cases h2 : i = n
        · subst h2; simp only [↓reduceIte]
        · have h3 : n ≠ i := fun h => h2 h.symm
          simp only [↓reduceIte, h3]
      · by_cases h2 : i = n
        · subst h2; simp only [h1, ↓reduceIte]
        · simp only [h1, h2, ↓reduceIte]
    have hsw_lt : ∀ i < n + 1, sw i < n + 1 := fun i hi => by
      dsimp only [sw]; split <;> [exact Nat.lt_succ_self n; split <;> omega]
    let v' (i j : Nat) : k := v (sw i) j
    have hv'nn : v' n n ≠ 0 := by
      dsimp only [v', sw]
      by_cases h : n = i₀
      · subst h; simp only [↓reduceIte]; exact hvi₀
      · simp only [h, ↓reduceIte]; exact hvi₀
    have hv'_ind : ∀ c : Nat → k, (∀ j < n + 1, linComb (n + 1) c v' j = 0) → ∀ i < n + 1, c i = 0 := by
      intro c hc i hi
      let c₀ (r : Nat) : k := c (sw r)
      have hc₀ : ∀ j < n + 1, linComb (n + 1) c₀ v j = 0 := by
        intro j hj
        have h1 := sumNat_swap_two (n + 1) i₀ n hi₀ (Nat.lt_succ_self n) (fun r => c₀ r * v r j)
        have h2 : sumNat (n + 1) (fun r => c₀ (sw r) * v (sw r) j) = linComb (n + 1) c v' j :=
          sumNat_congr (fun r _ => by dsimp only [c₀, v']; rw [hsw_inv r])
        unfold linComb; rw [← h1, h2]
        exact hc j hj
      have h0 := hv c₀ hc₀ (sw i) (hsw_lt i hi)
      dsimp only [c₀] at h0
      rw [hsw_inv i] at h0
      exact h0
    -- Step 3: Gaussian elimination of column `n`
    let invP : k := (v' n n)⁻¹
    let u (i j : Nat) : k := v' i j + -(v' i n * invP * v' n j)
    have hu_ind : ∀ c : Nat → k, (∀ j < n, linComb n c u j = 0) → ∀ i < n, c i = 0 := by
      intro c hc i hi
      let s : k := sumNat n (fun r => c r * v' r n)
      let c' (r : Nat) : k := if r < n then c r else -(s * invP)
      have hc'_zero : ∀ j < n + 1, linComb (n + 1) c' v' j = 0 := by
        intro j hj
        show sumNat n (fun r => c' r * v' r j) + c' n * v' n j = 0
        have hcn : c' n = -(s * invP) := by dsimp only [c']; simp only [Nat.lt_irrefl, ↓reduceIte]
        have hsum : sumNat n (fun r => c' r * v' r j) = sumNat n (fun r => c r * v' r j) :=
          sumNat_congr (fun r hr => by dsimp only [c']; simp only [hr, ↓reduceIte])
        rw [hsum, hcn]
        by_cases hjn : j < n
        · have hsub : sumNat n (fun r => c r * v' r j) + -(s * invP) * v' n j = linComb n c u j := by
            unfold linComb
            have h1 : -(s * invP) * v' n j = sumNat n (fun r => -(c r * (v' r n * invP * v' n j))) := by
              dsimp only [s]
              rw [ring_neg_mul, sumNat_mul_right, sumNat_mul_right, ← sumNat_neg]
              exact sumNat_congr (fun r _ => by rw [mul_assoc, mul_assoc, mul_assoc])
            rw [h1, ← sumNat_add]
            exact sumNat_congr (fun r _ => by dsimp only [u]; rw [left_distrib, ring_mul_neg])
          rw [hsub, hc j hjn]
        · have hjeq : j = n := by omega
          rw [hjeq]
          change s + -(s * invP) * v' n n = 0
          rw [ring_neg_mul, mul_assoc, mul_comm invP (v' n n)]
          dsimp only [invP]
          rw [Field.mul_inv_cancel _ hv'nn, mul_one, ring_add_neg_cancel]
      have h0 := hv'_ind c' hc'_zero i (by omega)
      dsimp only [c'] at h0
      simp only [hi, ↓reduceIte] at h0
      exact h0
    -- Step 4: apply `ih` to `u` and lift back to `v'` then `v`
    let α : k := w n * invP
    let w' (j : Nat) : k := w j + -(α * v' n j)
    rcases ih u hu_ind w' with ⟨c, hc⟩
    let s : k := sumNat n (fun r => c r * v' r n)
    let c' (r : Nat) : k := if r < n then c r else α + -(s * invP)
    have hc'_sol : ∀ j < n + 1, linComb (n + 1) c' v' j = w j := by
      intro j hj
      show sumNat n (fun r => c' r * v' r j) + c' n * v' n j = w j
      have hcn : c' n = α + -(s * invP) := by dsimp only [c']; simp only [Nat.lt_irrefl, ↓reduceIte]
      have hsum : sumNat n (fun r => c' r * v' r j) = sumNat n (fun r => c r * v' r j) :=
        sumNat_congr (fun r hr => by dsimp only [c']; simp only [hr, ↓reduceIte])
      rw [hsum, hcn, right_distrib]
      by_cases hjn : j < n
      · have hre : sumNat n (fun r => c r * v' r j) + (α * v' n j + -(s * invP) * v' n j) =
            linComb n c u j + α * v' n j := by
          rw [add_comm (α * v' n j), ← add_assoc]
          congr 1
          unfold linComb
          have h1 : -(s * invP) * v' n j = sumNat n (fun r => -(c r * (v' r n * invP * v' n j))) := by
            dsimp only [s]
            rw [ring_neg_mul, sumNat_mul_right, sumNat_mul_right, ← sumNat_neg]
            exact sumNat_congr (fun r _ => by rw [mul_assoc, mul_assoc, mul_assoc])
          rw [h1, ← sumNat_add]
          exact sumNat_congr (fun r _ => by dsimp only [u]; rw [left_distrib, ring_mul_neg])
        rw [hre, hc j hjn]
        dsimp only [w']
        rw [add_assoc, neg_add_cancel, add_zero]
      · have hjeq : j = n := by omega
        rw [hjeq]
        change s + (α * v' n n + -(s * invP) * v' n n) = w n
        have hα : α * v' n n = w n := by
          dsimp only [α, invP]
          rw [mul_assoc, mul_comm (v' n n)⁻¹, Field.mul_inv_cancel _ hv'nn, mul_one]
        have hs : -(s * invP) * v' n n = -s := by
          dsimp only [invP]
          rw [ring_neg_mul, mul_assoc, mul_comm (v' n n)⁻¹, Field.mul_inv_cancel _ hv'nn, mul_one]
        rw [hα, hs, add_comm (w n) (-s), ← add_assoc, ring_add_neg_cancel, zero_add]
    refine ⟨fun r => c' (sw r), fun j hj => ?_⟩
    have h1 := sumNat_swap_two (n + 1) i₀ n hi₀ (Nat.lt_succ_self n) (fun r => c' (sw r) * v r j)
    have h2 : sumNat (n + 1) (fun r => c' (sw (sw r)) * v (sw r) j) = linComb (n + 1) c' v' j :=
      sumNat_congr (fun r _ => by dsimp only [v']; rw [hsw_inv r])
    unfold linComb; rw [← h1, h2]
    exact hc'_sol j hj

private theorem poly_eq_sumNat_basis {R : Type u} [CommRing R] (f : Poly R) (d : Nat)
    (hf : ∀ n, d ≤ n → f.coeff n = 0) :
    f = sumNat d (fun i => polyC (f.coeff i) * polyPow polyX i) := by
  apply poly_ext; intro n
  have hsum_coeff : ∀ (m : Nat) (u : Nat → Poly R),
      (sumNat m u).coeff n = sumNat m (fun i => (u i).coeff n) := by
    intro m u; induction m with
    | zero => rfl
    | succ r ihr => show (sumNat r u + u r).coeff n = sumNat r _ + (u r).coeff n; rw [poly_coeff_add, ihr]
  rw [hsum_coeff]
  have hterm : ∀ i < d, (polyC (f.coeff i) * polyPow (polyX : Poly R) i).coeff n =
      if i = n then f.coeff n else 0 := by
    intro i _
    rw [polyC_mul_coeff, polyX_pow_coeff]
    by_cases hin : i = n
    · subst hin; simp only [↓reduceIte, mul_one]
    · have hni : n ≠ i := fun h => hin h.symm
      simp only [hin, hni, ↓reduceIte, ring_mul_zero]
  rw [sumNat_congr hterm]
  by_cases hnd : n < d
  · exact (sumNat_ite d n (fun _ => f.coeff n) hnd).symm
  · have hle : d ≤ n := by omega
    rw [hf n hle]
    symm
    rw [sumNat_congr (v := fun _ => (0 : R)) (fun i hi => by
      have hne : i ≠ n := by omega
      simp only [hne, ↓reduceIte]), sumNat_zero]

private theorem isPerfectField_quotPoly {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hk : IsPerfectField k) (hd : 1 ≤ d) (hg_mon : IsMonicDeg g d) (hg_irred : IsIrredPoly g) :
    @IsPerfectField (QuotPoly g d) ((mkQuotField hd hg_mon hg_irred).field) := by
  let : Field (QuotPoly g d) := (mkQuotField hd hg_mon hg_irred).field
  let ι : RingHom' k (QuotPoly g d) := quotEmb hd hg_mon hg_irred
  rcases hk with hchar0 | ⟨p, hp, hchar, hroot⟩
  · left
    intro n hn h0
    rw [← natCastRing_hom ι n] at h0
    exact hchar0 n hn (quotEmb_inj hd hg_mon hg_irred (h0.trans ι.map_zero.symm))
  · right
    have hcharL : natCastRing (R := QuotPoly g d) p = 0 := by
      rw [← natCastRing_hom ι p, hchar, ι.map_zero]
    refine ⟨p, hp, hcharL, ?_⟩
    let e (i : Nat) : QuotPoly g d := quotRem hg_mon (polyPow polyX i)
    let v (i j : Nat) : k := (ringPow (e i) p).val.coeff j
    -- Helper: for any `c : Nat → k`, `(sumNat d (fun i => ι (c i) * ringPow (e i) p)).val.coeff j = linComb d c v j`
    have hcoeff_comb : ∀ (c : Nat → k) (j : Nat),
        (sumNat d (fun i => ι.toFun (c i) * ringPow (e i) p)).val.coeff j = linComb d c v j := by
      intro c j
      have hadd_val : ∀ (m : Nat) (u : Nat → QuotPoly g d),
          (sumNat m u).val.coeff j = sumNat m (fun i => (u i).val.coeff j) := by
        intro m u; induction m with
        | zero => rfl
        | succ r ihr =>
          show ((sumNat r u).val + (u r).val).coeff j = sumNat r _ + (u r).val.coeff j
          rw [poly_coeff_add, ihr]
      rw [hadd_val]
      apply sumNat_congr; intro i _
      have hmul : (ι.toFun (c i) * ringPow (e i) p).val = polyC (c i) * (ringPow (e i) p).val := by
        have hlt : ∀ n, d ≤ n → (polyC (c i) * (ringPow (e i) p).val).coeff n = 0 := fun n hn => by
          rw [polyC_mul_coeff, (ringPow (e i) p).deg_lt n hn, ring_mul_zero]
        have h1 : ι.toFun (c i) * ringPow (e i) p = ⟨polyC (c i) * (ringPow (e i) p).val, hlt⟩ :=
          quotRem_self_val hg_mon ⟨polyC (c i) * (ringPow (e i) p).val, hlt⟩
        exact congrArg QuotPoly.val h1
      rw [hmul, polyC_mul_coeff]
    -- Helper: given `b : Nat → k`, let `z = sumNat d (fun i => ι (b i) * e i)`. Then `z.val.coeff i = b i` for `i < d`
    -- and `ringPow z p = sumNat d (fun i => ι (ringPow (b i) p) * ringPow (e i) p)`.
    have hpow_z : ∀ (b : Nat → k),
        let z : QuotPoly g d := sumNat d (fun i => ι.toFun (b i) * e i)
        (∀ i < d, z.val.coeff i = b i) ∧
        ringPow z p = sumNat d (fun i => ι.toFun (ringPow (b i) p) * ringPow (e i) p) := by
      intro b
      let hhom := quotRemHom hd hg_mon hg_irred
      let zPoly : Poly k := sumNat d (fun i => polyC (b i) * polyPow polyX i)
      have hz_lt : ∀ n, d ≤ n → zPoly.coeff n = 0 := by
        intro n hn
        have hsc : ∀ (m : Nat) (u : Nat → Poly k),
            (sumNat m u).coeff n = sumNat m (fun i => (u i).coeff n) := by
          intro m u; induction m with
          | zero => rfl
          | succ r ihr => show (sumNat r u + u r).coeff n = sumNat r (fun i => (u i).coeff n) + (u r).coeff n; rw [poly_coeff_add, ihr]
        dsimp only [zPoly]; rw [hsc]
        rw [sumNat_congr (v := fun _ => (0 : k)) (fun i hi => by
          rw [polyC_mul_coeff, polyX_pow_coeff]
          have hne : n ≠ i := by omega
          simp only [hne, ↓reduceIte, ring_mul_zero]), sumNat_zero]
      have hz_eq : sumNat d (fun i => ι.toFun (b i) * e i) = ⟨zPoly, hz_lt⟩ := by
        have hmap : hhom.toFun zPoly = sumNat d (fun i => ι.toFun (b i) * e i) := by
          dsimp only [zPoly]
          rw [sumNat_map_hom hhom]
          apply sumNat_congr; intro i _
          rw [hhom.map_mul]
          congr 1
          exact quotRem_polyC hd hg_mon hg_irred (b i)
        rw [← hmap]
        exact quotRem_self_val hg_mon ⟨zPoly, hz_lt⟩
      constructor
      · intro i hi
        rw [hz_eq]
        show zPoly.coeff i = b i
        have hsc : ∀ (m : Nat) (u : Nat → Poly k),
            (sumNat m u).coeff i = sumNat m (fun r => (u r).coeff i) := by
          intro m u; induction m with
          | zero => rfl
          | succ r ihr => show (sumNat r u + u r).coeff i = sumNat r (fun j => (u j).coeff i) + (u r).coeff i; rw [poly_coeff_add, ihr]
        dsimp only [zPoly]; rw [hsc]
        rw [sumNat_congr (v := fun r => if r = i then b i else 0) (fun r _ => by
          rw [polyC_mul_coeff, polyX_pow_coeff]
          by_cases hri : r = i
          · subst hri; simp only [↓reduceIte, mul_one]
          · have hir : i ≠ r := fun h => hri h.symm
            simp only [hri, hir, ↓reduceIte, ring_mul_zero])]
        exact sumNat_ite d i (fun _ => b i) hi
      · rw [ringPow_sumNat_prime hp hcharL]
        apply sumNat_congr; intro i _
        rw [ringPow_mul_distrib, ringPow_hom ι]
    -- Show `v` is linearly independent over `k`
    have hv_ind : ∀ c : Nat → k, (∀ j < d, linComb d c v j = 0) → ∀ i < d, c i = 0 := by
      intro c hc i hi
      let b (r : Nat) : k := Classical.choose (hroot (c r))
      have hb : ∀ r, ringPow (b r) p = c r := fun r => Classical.choose_spec (hroot (c r))
      let z : QuotPoly g d := sumNat d (fun r => ι.toFun (b r) * e r)
      have hz_pow : ringPow z p = 0 := by
        apply quotPoly_ext
        apply poly_ext; intro j
        by_cases hjd : j < d
        · rw [(hpow_z b).2]
          have h1 : sumNat d (fun r => ι.toFun (ringPow (b r) p) * ringPow (e r) p) =
              sumNat d (fun r => ι.toFun (c r) * ringPow (e r) p) :=
            sumNat_congr (fun r _ => by rw [hb r])
          rw [h1, hcoeff_comb c j, hc j hjd]
          rfl
        · exact (ringPow z p).deg_lt j (by omega)
      have hz0 : z = 0 := field_ringPow_eq_zero hz_pow
      have hbi0 : b i = 0 := by
        rw [← (hpow_z b).1 i hi]; change z.val.coeff i = 0; rw [hz0]; rfl
      rw [← hb i, hbi0]
      have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
      rw [hp1]; exact ringPow_zero_succ (p - 1)
    -- Given any `w : QuotPoly g d`, solve for `c` and take `p`-th roots `b`
    intro w
    rcases linIndep_span d v hv_ind (fun j => w.val.coeff j) with ⟨c, hc⟩
    let b (r : Nat) : k := Classical.choose (hroot (c r))
    have hb : ∀ r, ringPow (b r) p = c r := fun r => Classical.choose_spec (hroot (c r))
    refine ⟨sumNat d (fun r => ι.toFun (b r) * e r), ?_⟩
    apply quotPoly_ext; apply poly_ext; intro j
    rw [(hpow_z b).2]
    have h1 : sumNat d (fun r => ι.toFun (ringPow (b r) p) * ringPow (e r) p) =
        sumNat d (fun r => ι.toFun (c r) * ringPow (e r) p) :=
      sumNat_congr (fun r _ => by rw [hb r])
    rw [h1]
    by_cases hjd : j < d
    · rw [hcoeff_comb c j, hc j hjd]
    · rw [(sumNat d (fun r => ι.toFun (c r) * ringPow (e r) p)).deg_lt j (by omega),
          w.deg_lt j (by omega)]

private theorem isPerfectField_deriv_ne_zero {L : Type u} [Field L] (hL : IsPerfectField L)
    {h : Poly L} {d : Nat} (hd : 1 ≤ d) (hh_deg : HasDeg h d) (hh_irred : IsIrredPoly h) :
    polyDeriv h ≠ 0 := by
  intro hderiv0
  rcases hL with hchar0 | ⟨p, hp, hchar, hroot⟩
  · have h1 : (polyDeriv h).coeff (d - 1) = 0 := by rw [hderiv0]; rfl
    have hd1 : (d - 1) + 1 = d := by omega
    change natCastRing ((d - 1) + 1) * h.coeff ((d - 1) + 1) = 0 at h1
    rw [hd1] at h1
    rcases field_mul_eq_zero h1 with hnat0 | hcd0
    · exact hchar0 d (by omega) hnat0
    · exact hh_deg.1 hcd0
  · -- Every coefficient `h.coeff m` with `¬ p ∣ m` vanishes
    have hcoeff0 : ∀ m : Nat, ¬ p ∣ m → h.coeff m = 0 := by
      intro m hm
      have hm_pos : 1 ≤ m := by
        apply Classical.byContradiction; intro h0
        have hm0 : m = 0 := by omega
        subst hm0; exact hm (Nat.dvd_zero p)
      have h1 : (polyDeriv h).coeff (m - 1) = 0 := by rw [hderiv0]; rfl
      have hm1 : (m - 1) + 1 = m := by omega
      change natCastRing ((m - 1) + 1) * h.coeff ((m - 1) + 1) = 0 at h1
      rw [hm1] at h1
      rcases field_mul_eq_zero h1 with hnat0 | hcm0
      · exact absurd hnat0 (nat_prime_coprime_natCast_ne_zero hp hchar hm)
      · exact hcm0
    have hpd : p ∣ d := by
      apply Classical.byContradiction; intro hnd; exact hh_deg.1 (hcoeff0 d hnd)
    rcases hpd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      have := hp.1
      apply Classical.byContradiction; intro h0; have : q = 0 := by omega
      subst this; rw [Nat.mul_zero] at hq; omega
    let b (j : Nat) : L := Classical.choose (hroot (h.coeff (p * j)))
    have hb : ∀ j, ringPow (b j) p = h.coeff (p * j) := fun j =>
      Classical.choose_spec (hroot (h.coeff (p * j)))
    let u : Poly L := sumNat (q + 1) (fun j => polyC (b j) * polyPow polyX j)
    have hu_coeff : ∀ n : Nat, u.coeff n = if n ≤ q then b n else 0 := by
      intro n
      have hsc : ∀ (m : Nat) (f : Nat → Poly L),
          (sumNat m f).coeff n = sumNat m (fun i => (f i).coeff n) := by
        intro m f; induction m with
        | zero => rfl
        | succ r ihr => show (sumNat r f + f r).coeff n = sumNat r (fun i => (f i).coeff n) + (f r).coeff n; rw [poly_coeff_add, ihr]
      dsimp only [u]; rw [hsc]
      rw [sumNat_congr (v := fun j => if j = n then b n else 0) (fun j _ => by
        rw [polyC_mul_coeff, polyX_pow_coeff]
        by_cases hjn : j = n
        · subst hjn; simp only [↓reduceIte, mul_one]
        · have hnj : n ≠ j := fun h => hjn h.symm
          simp only [hjn, hnj, ↓reduceIte, ring_mul_zero])]
      by_cases hnq : n ≤ q
      · simp only [hnq, ↓reduceIte]
        exact sumNat_ite (q + 1) n (fun _ => b n) (by omega)
      · simp only [hnq, ↓reduceIte]
        rw [sumNat_congr (v := fun _ => (0 : L)) (fun j hj => by
          have hne : j ≠ n := by omega
          simp only [hne, ↓reduceIte]), sumNat_zero]
    have hu_deg : HasDeg u q := by
      constructor
      · rw [hu_coeff q]; simp only [Nat.le_refl, ↓reduceIte]
        intro hbq0
        have h1 := hb q
        rw [hbq0, ← hq] at h1
        have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
        rw [hp1, ringPow_zero_succ] at h1
        exact hh_deg.1 h1.symm
      · intro n hn; rw [hu_coeff n, if_neg (by omega)]
    have hpow_eq : polyPow u p = h := by
      rw [polyPow_eq_ringPow]
      dsimp only [u]
      rw [ringPow_sumNat_prime hp (poly_natCastRing_eq_zero p hchar)]
      apply poly_ext; intro n
      have hsc : ∀ (m : Nat) (f : Nat → Poly L),
          (sumNat m f).coeff n = sumNat m (fun i => (f i).coeff n) := by
        intro m f; induction m with
        | zero => rfl
        | succ r ihr => show (sumNat r f + f r).coeff n = sumNat r (fun i => (f i).coeff n) + (f r).coeff n; rw [poly_coeff_add, ihr]
      rw [hsc]
      have hterm : ∀ j < q + 1, (ringPow (polyC (b j) * polyPow (polyX : Poly L) j) p).coeff n =
          if p * j = n then h.coeff n else 0 := by
        intro j _
        rw [ringPow_mul_distrib]
        have hC : ringPow (polyC (b j)) p = polyC (ringPow (b j) p) := by
          have haux : ∀ r, ringPow (polyC (b j)) r = polyC (ringPow (b j) r) := by
            intro r; induction r with
            | zero => exact polyC_one.symm
            | succ s ihs => show ringPow (polyC (b j)) s * polyC (b j) = polyC (ringPow (b j) s * b j); rw [ihs, ← polyC_mul]
          exact haux p
        have hX : ringPow (polyPow (polyX : Poly L) j) p = polyPow (polyX : Poly L) (p * j) := by
          rw [polyPow_eq_ringPow, polyPow_eq_ringPow, ← ringPow_mul, Nat.mul_comm]
        rw [hC, hX, polyC_mul_coeff, polyX_pow_coeff, hb j]
        by_cases hjn : p * j = n
        · subst hjn; simp only [↓reduceIte, mul_one]
        · have hnj : n ≠ p * j := fun h => hjn h.symm
          simp only [hjn, hnj, ↓reduceIte, ring_mul_zero]
      rw [sumNat_congr hterm]
      by_cases hpn : p ∣ n
      · rcases hpn with ⟨j, rfl⟩
        by_cases hjq : j ≤ q
        · have h1 : sumNat (q + 1) (fun r => if p * r = p * j then h.coeff (p * j) else 0) =
              sumNat (q + 1) (fun r => if r = j then h.coeff (p * j) else 0) :=
            sumNat_congr (fun r _ => by
              have hp0 : 0 < p := by have := hp.1; omega
              by_cases hrj : r = j
              · subst hrj; simp only [↓reduceIte]
              · have hne : p * r ≠ p * j := fun heq => hrj (Nat.eq_of_mul_eq_mul_left hp0 heq)
                simp only [hrj, hne, ↓reduceIte])
          rw [h1]
          exact sumNat_ite (q + 1) j (fun _ => h.coeff (p * j)) (by omega)
        · have hgt : d < p * j := by rw [hq]; have := hp.1; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          rw [hh_deg.2 (p * j) hgt]
          rw [sumNat_congr (v := fun _ => (0 : L)) (fun r hr => by
            have hne : p * r ≠ p * j := by
              intro heq; have hp0 : 0 < p := by have := hp.1; omega
              have := Nat.eq_of_mul_eq_mul_left hp0 heq; omega
            simp only [hne, ↓reduceIte]), sumNat_zero]
      · rw [hcoeff0 n hpn]
        rw [sumNat_congr (v := fun _ => (0 : L)) (fun r _ => by
          have hne : p * r ≠ n := fun heq => hpn ⟨r, heq.symm⟩
          simp only [hne, ↓reduceIte]), sumNat_zero]
    -- `h = polyPow u (p - 1) * u` contradicts irreducibility of `h`
    have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
    have hfac : h = polyPow u (p - 1) * u := by
      rw [← hpow_eq]
      exact congrArg (polyPow u) hp1
    have hpow_deg : ∀ r : Nat, HasDeg (polyPow u r) (r * q) := by
      intro r; induction r with
      | zero =>
        rw [Nat.zero_mul]
        exact ⟨field_one_ne_zero, fun n hn => by cases n with | zero => omega | succ _ => rfl⟩
      | succ s ihs =>
        show HasDeg (polyPow u s * u) ((s + 1) * q)
        have h1 := poly_mul_hasDeg_field ihs hu_deg
        have heq : s * q + q = (s + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
        rw [heq] at h1; exact h1
    rcases hh_irred.2 (polyPow u (p - 1)) u hfac with ⟨c, hc⟩ | ⟨c, hc⟩
    · have h1 := hpow_deg (p - 1)
      have hgt : 0 < (p - 1) * q := by have := hp.1; exact Nat.mul_pos (by omega) hq_pos
      have h0 : (polyPow u (p - 1)).coeff ((p - 1) * q) = 0 := by
        rw [hc]; cases h2 : (p - 1) * q with | zero => omega | succ _ => rfl
      exact h1.1 h0
    · have h0 : u.coeff q = 0 := by
        rw [hc]; cases h2 : q with | zero => omega | succ _ => rfl
      exact hu_deg.1 h0

private theorem part1_perfect_regular_iff_smooth {k : Type u} [Field k]
    (hk : IsPerfectField k) (f : Poly2 k) (m : Ideal2 k)
    (hm_max : IsMaximalIdeal2 m) (hm_fin : IsFiniteResPoint m) :
    IsRegularAt f m ↔ IsSmoothAt f m := by
  constructor
  · intro ⟨hf_mem, hf_nsq⟩
    refine ⟨hf_mem, ?_⟩
    apply Classical.byContradiction; intro hnot
    have hpx : m.mem (partialX f) := by
      apply Classical.byContradiction; intro h; exact hnot (Or.inl h)
    have hpy : m.mem (partialY f) := by
      apply Classical.byContradiction; intro h; exact hnot (Or.inr h)
    apply hf_nsq
    -- Step A: minimal-degree monic `g : Poly k` with `m.mem (ofPolyX g)`
    have hmin_g : ∃ d₁ : Nat, (1 ≤ d₁ ∧ ∃ g : Poly k, IsMonicDeg g d₁ ∧ m.mem (ofPolyX g)) ∧
        ∀ d' < d₁, ¬ (1 ≤ d' ∧ ∃ g : Poly k, IsMonicDeg g d' ∧ m.mem (ofPolyX g)) := by
      rcases hm_fin.1 with ⟨d0, g0, hd0, hg0_mon, hg0_mem⟩
      have hwo : ∀ n : Nat, (1 ≤ n ∧ ∃ g : Poly k, IsMonicDeg g n ∧ m.mem (ofPolyX g)) →
          ∃ d₁ : Nat, (1 ≤ d₁ ∧ ∃ g : Poly k, IsMonicDeg g d₁ ∧ m.mem (ofPolyX g)) ∧
            ∀ d' < d₁, ¬ (1 ≤ d' ∧ ∃ g : Poly k, IsMonicDeg g d' ∧ m.mem (ofPolyX g)) := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro hn
          by_cases hlt : ∃ d' < n, 1 ≤ d' ∧ ∃ g : Poly k, IsMonicDeg g d' ∧ m.mem (ofPolyX g)
          · rcases hlt with ⟨d', hd'lt, hd'⟩; exact ih d' hd'lt hd'
          · exact ⟨n, hn, fun d' hd'lt hdp => hlt ⟨d', hd'lt, hdp⟩⟩
      exact hwo d0 ⟨hd0, g0, hg0_mon, hg0_mem⟩
    rcases hmin_g with ⟨d₁, ⟨hd₁, g, hg_mon, hg_mem⟩, hg_min⟩
    have hg_deg : HasDeg g d₁ := ⟨by rw [hg_mon.1]; exact field_one_ne_zero, hg_mon.2⟩
    have hofPolyX_mul : ∀ a b : Poly k, ofPolyX (a * b) = ofPolyX a * ofPolyX b := fun a b =>
      polyC_mul a b
    have hofPolyX_add : ∀ a b : Poly k, ofPolyX (a + b) = ofPolyX a + ofPolyX b := fun a b =>
      polyC_add a b
    have hofPolyX_neg : ∀ a : Poly k, ofPolyX (-a) = -ofPolyX a := fun a => polyC_neg a
    have hofPolyX_ne_zero_mem : ∀ r : Poly k, m.mem (ofPolyX r) → (∀ n, d₁ ≤ n → r.coeff n = 0) → r = 0 := by
      intro r hr_mem hr_lt
      apply Classical.byContradiction; intro hr_ne
      rcases poly_exists_deg_of_ne_zero hr_ne with ⟨dr, hdr⟩
      have hdr_lt : dr < d₁ := by
        apply Classical.byContradiction; intro hge; exact hdr.1 (hr_lt dr (by omega))
      by_cases hdr0 : dr = 0
      · subst hdr0
        have hrC := poly_hasDeg_zero_iff_polyC hdr.2
        have h1mem : m.mem 1 := by
          have hrC' : ofPolyX r = poly2C (r.coeff 0) := congrArg ofPolyX hrC
          have h1 : (1 : Poly2 k) = poly2C (r.coeff 0)⁻¹ * ofPolyX r := by
            rw [hrC']; unfold poly2C
            rw [← polyC_mul, ← polyC_mul, mul_comm, Field.mul_inv_cancel _ hdr.1, polyC_one, polyC_one]
          rw [h1]; exact m.mul_mem _ hr_mem
        exact hm_max.1 h1mem
      · let c := (r.coeff dr)⁻¹
        have hmon : IsMonicDeg (polyC c * r) dr :=
          ⟨by rw [polyC_mul_coeff, mul_comm]; exact Field.mul_inv_cancel _ hdr.1,
           fun n hn => by rw [polyC_mul_coeff, hdr.2 n hn, ring_mul_zero]⟩
        have hmem : m.mem (ofPolyX (polyC c * r)) := by
          rw [hofPolyX_mul]; exact m.mul_mem _ hr_mem
        exact hg_min dr hdr_lt ⟨by omega, polyC c * r, hmon, hmem⟩
    have hg_irred : IsIrredPoly g := by
      refine ⟨⟨d₁, hd₁, hg_deg⟩, ?_⟩
      intro a b hab
      change g = a * b at hab
      apply Classical.byContradiction; intro hne
      have ha_ne : a ≠ 0 := by intro h0; rw [h0, ring_zero_mul] at hab; exact hg_deg.1 (by rw [hab]; rfl)
      have hb_ne : b ≠ 0 := by intro h0; rw [h0, ring_mul_zero] at hab; exact hg_deg.1 (by rw [hab]; rfl)
      rcases poly_exists_deg_of_ne_zero ha_ne with ⟨da, hda⟩
      rcases poly_exists_deg_of_ne_zero hb_ne with ⟨db, hdb⟩
      have hda1 : 1 ≤ da := by
        apply Classical.byContradiction; intro h0; have : da = 0 := by omega
        subst this; exact hne (Or.inl ⟨a.coeff 0, poly_hasDeg_zero_iff_polyC hda.2⟩)
      have hdb1 : 1 ≤ db := by
        apply Classical.byContradiction; intro h0; have : db = 0 := by omega
        subst this; exact hne (Or.inr ⟨b.coeff 0, poly_hasDeg_zero_iff_polyC hdb.2⟩)
      have hsum : da + db = d₁ := by
        have hprod := poly_mul_hasDeg_field hda hdb
        rw [← hab] at hprod; exact poly_hasDeg_unique hprod hg_deg
      have hmul_mem : m.mem (ofPolyX a * ofPolyX b) := by
        rw [← hofPolyX_mul, ← hab]; exact hg_mem
      rcases isMaximalIdeal2_prime hm_max hmul_mem with ha_mem | hb_mem
      · exact ha_ne (hofPolyX_ne_zero_mem a ha_mem (fun n hn => hda.2 n (by omega)))
      · exact hb_ne (hofPolyX_ne_zero_mem b hb_mem (fun n hn => hdb.2 n (by omega)))
    -- Form perfect field `L₁ = QuotPoly g d₁` and note `ofPolyX (polyDeriv g) ∉ m`
    let : Field (QuotPoly g d₁) := (mkQuotField hd₁ hg_mon hg_irred).field
    have hL₁_perf : IsPerfectField (QuotPoly g d₁) := isPerfectField_quotPoly hk hd₁ hg_mon hg_irred
    have hderiv_g_nmem : ¬ m.mem (ofPolyX (polyDeriv g)) := by
      intro hmem
      have hlt : ∀ n, d₁ ≤ n → (polyDeriv g).coeff n = 0 := fun n hn => by
        show natCastRing (n + 1) * g.coeff (n + 1) = 0
        rw [hg_mon.2 (n + 1) (by omega), ring_mul_zero]
      exact isPerfectField_deriv_ne_zero hk hd₁ hg_deg hg_irred (hofPolyX_ne_zero_mem _ hmem hlt)
    -- Step B: reduction homomorphism `red : Poly2 k → Poly L₁`
    let qHom := quotRemHom hd₁ hg_mon hg_irred
    let redHom : RingHom' (Poly2 k) (Poly (QuotPoly g d₁)) := polyMapHom qHom
    have hred_zero_iff : ∀ p : Poly2 k, redHom.toFun p = 0 ↔ ∃ q : Poly2 k, p = q * ofPolyX g := by
      intro p
      constructor
      · intro hp0
        have hcoeff_dvd : ∀ j, ∃ qj : Poly k, p.coeff j = qj * g := fun j => by
          have h1 : (quotRem hg_mon (p.coeff j)).val = 0 := by
            have h2 := congrArg (fun u : Poly (QuotPoly g d₁) => (u.coeff j).val) hp0
            exact h2
          exact (quotRem_zero_iff_dvd hg_mon (p.coeff j)).mp h1
        let q : Poly2 k :=
          { coeff := fun j => @ite _ (p.coeff j = 0) (Classical.propDecidable _) 0 (Classical.choose (hcoeff_dvd j))
            eventually_zero := by
              rcases p.eventually_zero with ⟨N, hN⟩
              exact ⟨N, fun j hj => by show @ite _ (p.coeff j = 0) (Classical.propDecidable _) 0 _ = 0; rw [if_pos (hN j hj)]⟩ }
        refine ⟨q, poly_ext (fun j => ?_)⟩
        rw [mul_comm, show ofPolyX g = polyC g from rfl, polyC_mul_coeff, mul_comm]
        dsimp only [q]
        by_cases h0 : p.coeff j = 0
        · rw [if_pos h0, h0, ring_zero_mul]
        · rw [if_neg h0]
          exact Classical.choose_spec (hcoeff_dvd j)
      · rintro ⟨q, rfl⟩
        apply poly_ext; intro j
        apply quotPoly_ext
        show (quotRem hg_mon ((q * polyC g).coeff j)).val = 0
        rw [mul_comm, polyC_mul_coeff, mul_comm]
        exact (quotRem_zero_iff_dvd hg_mon _).mpr ⟨q.coeff j, rfl⟩
    have hred_eq_imp_mem : ∀ {p₁ p₂ : Poly2 k}, redHom.toFun p₁ = redHom.toFun p₂ →
        m.mem p₁ → m.mem p₂ := by
      intro p₁ p₂ heq hp₁
      have hdiff0 : redHom.toFun (p₂ + -p₁) = 0 := by
        rw [redHom.map_add]
        have hneg : redHom.toFun (-p₁) = -redHom.toFun p₁ := by
          have h1 : redHom.toFun (-p₁) + redHom.toFun p₁ = 0 := by
            rw [← redHom.map_add, neg_add_cancel, redHom.map_zero]
          have h2 := congrArg (· + -redHom.toFun p₁) h1
          rw [add_assoc, ring_add_neg_cancel, add_zero, zero_add] at h2; exact h2
        rw [hneg, ← heq, ring_add_neg_cancel]
      rcases (hred_zero_iff (p₂ + -p₁)).mp hdiff0 with ⟨q, hq⟩
      have hp₂ : p₂ = q * ofPolyX g + p₁ := by
        have h1 := congrArg (· + p₁) hq
        rw [add_assoc, neg_add_cancel, add_zero] at h1; exact h1
      rw [hp₂]
      exact m.add_mem (m.mul_mem q hg_mem) hp₁
    -- Lift any `u : Poly L₁` back to `Poly2 k`
    let lift (u : Poly (QuotPoly g d₁)) : Poly2 k :=
      { coeff := fun j => (u.coeff j).val
        eventually_zero := by
          rcases u.eventually_zero with ⟨N, hN⟩
          exact ⟨N, fun j hj => by rw [hN j hj]; rfl⟩ }
    have hred_lift : ∀ u : Poly (QuotPoly g d₁), redHom.toFun (lift u) = u := fun u =>
      poly_ext (fun j => quotRem_self_val hg_mon (u.coeff j))
    -- Existence of a monic polynomial in `Y` inside `m`
    have hex_h : ∃ d₂ : Nat, 1 ≤ d₂ ∧ ∃ h : Poly2 k, IsMonicDeg (redHom.toFun h) d₂ ∧ m.mem h := by
      rcases hm_fin.2 with ⟨dh, hh, hdh, hhm, hh_mem⟩
      let hY : Poly2 k := sumNat (dh + 1) (fun j => poly2C (hh.coeff j) * polyPow poly2Y j)
      refine ⟨dh, hdh, hY, ?_, hh_mem⟩
      have hcoeff_hY : ∀ n : Nat, (redHom.toFun hY).coeff n =
          if n ≤ dh then (quotEmb hd₁ hg_mon hg_irred).toFun (hh.coeff n) else 0 := by
        intro n
        have hmap : redHom.toFun hY = sumNat (dh + 1) (fun j =>
            polyC ((quotEmb hd₁ hg_mon hg_irred).toFun (hh.coeff j)) * polyPow polyX j) := by
          dsimp only [hY]
          rw [sumNat_map_hom redHom]
          apply sumNat_congr; intro j _
          rw [redHom.map_mul, show redHom.toFun (poly2C (hh.coeff j)) =
              polyC ((quotEmb hd₁ hg_mon hg_irred).toFun (hh.coeff j)) from
                (polyMap_C qHom (polyC (hh.coeff j))).trans (congrArg polyC (quotRem_polyC hd₁ hg_mon hg_irred (hh.coeff j))),
              show redHom.toFun (polyPow poly2Y j) = polyPow polyX j from
                (polyMap_pow qHom polyX j).trans (by rw [polyMap_X])]
        rw [hmap]
        have hsc : ∀ (r : Nat) (u : Nat → Poly (QuotPoly g d₁)),
            (sumNat r u).coeff n = sumNat r (fun j => (u j).coeff n) := by
          intro r u; induction r with
          | zero => rfl
          | succ s ihs => show (sumNat s u + u s).coeff n = sumNat s (fun j => (u j).coeff n) + (u s).coeff n; rw [poly_coeff_add, ihs]
        rw [hsc]
        rw [sumNat_congr (v := fun j => if j = n then (quotEmb hd₁ hg_mon hg_irred).toFun (hh.coeff n) else 0) (fun j _ => by
          rw [polyC_mul_coeff, polyX_pow_coeff]
          by_cases hjn : j = n
          · subst hjn; simp only [↓reduceIte, mul_one]
          · have hnj : n ≠ j := fun h => hjn h.symm
            simp only [hjn, hnj, ↓reduceIte, ring_mul_zero])]
        by_cases hnd : n ≤ dh
        · simp only [hnd, ↓reduceIte]
          exact sumNat_ite (dh + 1) n _ (by omega)
        · simp only [hnd, ↓reduceIte]
          rw [sumNat_congr (v := fun _ => (0 : QuotPoly g d₁)) (fun j hj => by
            have hne : j ≠ n := by omega
            simp only [hne, ↓reduceIte]), sumNat_zero]
      constructor
      · rw [hcoeff_hY dh]; simp only [Nat.le_refl, ↓reduceIte, hhm.1]
        exact (quotEmb hd₁ hg_mon hg_irred).map_one
      · intro n hn; rw [hcoeff_hY n, if_neg (by omega)]
    -- Minimal `d₂ ≥ 1` with `h ∈ m` and `IsMonicDeg (redHom h) d₂`
    have hmin_h : ∃ d₂ : Nat, (1 ≤ d₂ ∧ ∃ h : Poly2 k, IsMonicDeg (redHom.toFun h) d₂ ∧ m.mem h) ∧
        ∀ d' < d₂, ¬ (1 ≤ d' ∧ ∃ h : Poly2 k, IsMonicDeg (redHom.toFun h) d' ∧ m.mem h) := by
      rcases hex_h with ⟨d0, hd0⟩
      have hwo : ∀ n : Nat, (1 ≤ n ∧ ∃ h : Poly2 k, IsMonicDeg (redHom.toFun h) n ∧ m.mem h) →
          ∃ d₂ : Nat, (1 ≤ d₂ ∧ ∃ h : Poly2 k, IsMonicDeg (redHom.toFun h) d₂ ∧ m.mem h) ∧
            ∀ d' < d₂, ¬ (1 ≤ d' ∧ ∃ h : Poly2 k, IsMonicDeg (redHom.toFun h) d' ∧ m.mem h) := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro hn
          by_cases hlt : ∃ d' < n, 1 ≤ d' ∧ ∃ h : Poly2 k, IsMonicDeg (redHom.toFun h) d' ∧ m.mem h
          · rcases hlt with ⟨d', hd'lt, hd'⟩; exact ih d' hd'lt hd'
          · exact ⟨n, hn, fun d' hd'lt hdp => hlt ⟨d', hd'lt, hdp⟩⟩
      exact hwo d0 hd0
    rcases hmin_h with ⟨d₂, ⟨hd₂, h0, hh0_mon, hh0_mem⟩, hh_min⟩
    -- Replace `h0` by `h := lift (redHom h0)` which is strictly monic of degree `d₂` in `Poly (Poly k)`!
    let hbar : Poly (QuotPoly g d₁) := redHom.toFun h0
    let h : Poly2 k := lift hbar
    have hred_h : redHom.toFun h = hbar := hred_lift hbar
    have hh_mem : m.mem h := hred_eq_imp_mem hred_h.symm hh0_mem
    have hh_mon : IsMonicDeg h d₂ := by
      constructor
      · show (hbar.coeff d₂).val = 1; rw [hh0_mon.1]; rfl
      · intro n hn; show (hbar.coeff n).val = 0; rw [hh0_mon.2 n hn]; rfl
    -- Any `p ∈ m` with `∀ n ≥ d₂, (redHom p).coeff n = 0` must have `redHom p = 0`
    have hred_zero_of_lt : ∀ p : Poly2 k, m.mem p →
        (∀ n, d₂ ≤ n → (redHom.toFun p).coeff n = 0) → redHom.toFun p = 0 := by
      intro p hp_mem hp_lt
      apply Classical.byContradiction; intro hne
      rcases poly_exists_deg_of_ne_zero hne with ⟨dp, hdp⟩
      have hdp_lt : dp < d₂ := by
        apply Classical.byContradiction; intro hge; exact hdp.1 (hp_lt dp (by omega))
      let c : QuotPoly g d₁ := ((redHom.toFun p).coeff dp)⁻¹
      let p' : Poly2 k := ofPolyX c.val * p
      have hred_p' : redHom.toFun p' = polyC c * redHom.toFun p := by
        dsimp only [p']; rw [redHom.map_mul]; congr 1
        exact (polyMap_C qHom c.val).trans (congrArg polyC (quotRem_self_val hg_mon c))
      have hp'_mem : m.mem p' := m.mul_mem _ hp_mem
      have hp'_mon : IsMonicDeg (redHom.toFun p') dp := by
        rw [hred_p']
        exact ⟨by rw [polyC_mul_coeff, mul_comm]; exact Field.mul_inv_cancel _ hdp.1,
               fun n hn => by rw [polyC_mul_coeff, hdp.2 n hn, ring_mul_zero]⟩
      by_cases hdp0 : dp = 0
      · subst hdp0
        have h1eq : redHom.toFun p' = 1 := by
          have hC := poly_hasDeg_zero_iff_polyC hp'_mon.2
          rw [hp'_mon.1] at hC; exact hC
        exact hm_max.1 (hred_eq_imp_mem (h1eq.trans redHom.map_one.symm) hp'_mem)
      · exact hh_min dp hdp_lt ⟨by omega, p', hp'_mon, hp'_mem⟩
    -- `hbar` is irreducible in `Poly L₁`
    have hbar_deg : HasDeg hbar d₂ := ⟨by rw [hh0_mon.1]; exact field_one_ne_zero, hh0_mon.2⟩
    have hbar_irred : IsIrredPoly hbar := by
      refine ⟨⟨d₂, hd₂, hbar_deg⟩, ?_⟩
      intro a b hab
      change hbar = a * b at hab
      apply Classical.byContradiction; intro hne
      have ha_ne : a ≠ 0 := by intro h0; rw [h0, ring_zero_mul] at hab; exact hbar_deg.1 (by rw [hab]; rfl)
      have hb_ne : b ≠ 0 := by intro h0; rw [h0, ring_mul_zero] at hab; exact hbar_deg.1 (by rw [hab]; rfl)
      rcases poly_exists_deg_of_ne_zero ha_ne with ⟨da, hda⟩
      rcases poly_exists_deg_of_ne_zero hb_ne with ⟨db, hdb⟩
      have hda1 : 1 ≤ da := by
        apply Classical.byContradiction; intro h0; have : da = 0 := by omega
        subst this; exact hne (Or.inl ⟨a.coeff 0, poly_hasDeg_zero_iff_polyC hda.2⟩)
      have hdb1 : 1 ≤ db := by
        apply Classical.byContradiction; intro h0; have : db = 0 := by omega
        subst this; exact hne (Or.inr ⟨b.coeff 0, poly_hasDeg_zero_iff_polyC hdb.2⟩)
      have hsum : da + db = d₂ := by
        have hprod := poly_mul_hasDeg_field hda hdb
        rw [← hab] at hprod; exact poly_hasDeg_unique hprod hbar_deg
      have hmul_mem : m.mem (lift a * lift b) := by
        apply hred_eq_imp_mem _ hh_mem
        rw [hred_h, redHom.map_mul, hred_lift, hred_lift, hab]
      rcases isMaximalIdeal2_prime hm_max hmul_mem with ha_mem | hb_mem
      · have h0 := hred_zero_of_lt (lift a) ha_mem (fun n hn => by rw [hred_lift]; exact hda.2 n (by omega))
        rw [hred_lift] at h0; exact ha_ne h0
      · have h0 := hred_zero_of_lt (lift b) hb_mem (fun n hn => by rw [hred_lift]; exact hdb.2 n (by omega))
        rw [hred_lift] at h0; exact hb_ne h0
    -- `partialY h ∉ m` because `redHom (partialY h) = polyDeriv hbar ≠ 0` has degree `< d₂`
    have hpy_h_nmem : ¬ m.mem (partialY h) := by
      intro hmem
      have hred_py : redHom.toFun (partialY h) = polyDeriv hbar := by
        rw [← hred_h]; exact (polyDeriv_map qHom h).symm
      have hlt : ∀ n, d₂ ≤ n → (redHom.toFun (partialY h)).coeff n = 0 := fun n hn => by
        rw [hred_py]
        show natCastRing (n + 1) * hbar.coeff (n + 1) = 0
        rw [hh0_mon.2 (n + 1) (by omega), ring_mul_zero]
      have h0 := hred_zero_of_lt (partialY h) hmem hlt
      rw [hred_py] at h0
      exact isPerfectField_deriv_ne_zero hL₁_perf hd₂ hbar_deg hbar_irred h0
    -- Step C: write `f = u * ofPolyX g + v * h`
    rcases poly_div_monic f h d₂ hh_mon with ⟨v, r, hf_eq, hr_lt⟩
    have hr_mem : m.mem r := by
      have hr_eq : r = f + -(v * h) := by
        have h1 := congrArg (· + -(v * h)) hf_eq
        rw [add_comm (v * h) r, add_assoc r, ring_add_neg_cancel, add_zero] at h1
        exact h1.symm
      rw [hr_eq]
      exact ideal2_sub_mem hf_mem (m.mul_mem v hh_mem)
    have hr_red0 : redHom.toFun r = 0 := hred_zero_of_lt r hr_mem (fun n hn => by
      show qHom.toFun (r.coeff n) = 0
      rw [hr_lt n hn, qHom.map_zero])
    rcases (hred_zero_iff r).mp hr_red0 with ⟨u, hu⟩
    have hf_decomp : f = u * ofPolyX g + v * h := by
      rw [hf_eq, hu, add_comm]
    -- Step D: use `partialY f ∈ m` to get `v ∈ m`, then `partialX f ∈ m` to get `u ∈ m`
    have hv_mem : m.mem v := by
      have h1 : partialY f = partialY u * ofPolyX g + partialY v * h + v * partialY h := by
        rw [hf_decomp]
        show polyDeriv (u * ofPolyX g + v * h) = _
        rw [polyDeriv_add, polyDeriv_mul, polyDeriv_mul,
            show polyDeriv (ofPolyX g) = 0 from partialY_ofPolyX g, ring_mul_zero, add_zero, ← add_assoc]
        rfl
      have hvp : m.mem (v * partialY h) := by
        have h2 : v * partialY h = partialY f + -(partialY u * ofPolyX g + partialY v * h) := by
          have h3 := congrArg (· + -(partialY u * ofPolyX g + partialY v * h)) h1
          rw [add_comm (partialY u * ofPolyX g + partialY v * h), add_assoc, ring_add_neg_cancel, add_zero] at h3
          exact h3.symm
        rw [h2]
        exact ideal2_sub_mem hpy (m.add_mem (m.mul_mem _ hg_mem) (m.mul_mem _ hh_mem))
      rcases isMaximalIdeal2_prime hm_max hvp with hv | hpyh
      · exact hv
      · exact absurd hpyh hpy_h_nmem
    have hu_mem : m.mem u := by
      have h1 : partialX f = (partialX u * ofPolyX g + partialX v * h + v * partialX h) +
          u * ofPolyX (polyDeriv g) := by
        rw [hf_decomp, partialX_add, partialX_mul, partialX_mul, partialX_ofPolyX]
        calc (partialX u * ofPolyX g + u * ofPolyX (polyDeriv g)) + (partialX v * h + v * partialX h)
            = partialX u * ofPolyX g + (u * ofPolyX (polyDeriv g) + (partialX v * h + v * partialX h)) := add_assoc _ _ _
          _ = partialX u * ofPolyX g + ((partialX v * h + v * partialX h) + u * ofPolyX (polyDeriv g)) := by rw [add_comm (u * ofPolyX (polyDeriv g))]
          _ = (partialX u * ofPolyX g + (partialX v * h + v * partialX h)) + u * ofPolyX (polyDeriv g) := (add_assoc _ _ _).symm
          _ = (partialX u * ofPolyX g + partialX v * h + v * partialX h) + u * ofPolyX (polyDeriv g) := by rw [← add_assoc (partialX u * ofPolyX g)]
      have hup : m.mem (u * ofPolyX (polyDeriv g)) := by
        have h2 : u * ofPolyX (polyDeriv g) =
            partialX f + -(partialX u * ofPolyX g + partialX v * h + v * partialX h) := by
          let S := partialX u * ofPolyX g + partialX v * h + v * partialX h
          have h3 : partialX f + -S = u * ofPolyX (polyDeriv g) := by
            rw [h1]
            change (S + u * ofPolyX (polyDeriv g)) + -S = u * ofPolyX (polyDeriv g)
            rw [add_comm S, add_assoc, ring_add_neg_cancel, add_zero]
          exact h3.symm
        rw [h2]
        exact ideal2_sub_mem hpx
          (m.add_mem (m.add_mem (m.mul_mem _ hg_mem) (m.mul_mem _ hh_mem))
            (by rw [mul_comm]; exact m.mul_mem _ hv_mem))
      rcases isMaximalIdeal2_prime hm_max hup with hu' | hdg
      · exact hu'
      · exact absurd hdg hderiv_g_nmem
    rw [hf_decomp]
    exact IdealSq.add (IdealSq.mul hu_mem hg_mem) (IdealSq.mul hv_mem hh_mem)
  · intro ⟨hf_mem, hsm⟩
    refine ⟨hf_mem, fun hsq => ?_⟩
    have hboth := idealSq_partials_mem hsq
    rcases hsm with hx | hy
    · exact hx hboth.1
    · exact hy hboth.2

/-! ### 6. Shared Maximal Ideal `mkIrredIdeal` & Part 2: Imperfect Field Counterexamples -/

/-- The maximal ideal `(g(X), Y) = ker(f ↦ rem_g(f.coeff 0))` for monic irreducible `g : Poly k`. -/
private noncomputable def mkIrredIdeal {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hg_mon : IsMonicDeg g d) : Ideal2 k where
  mem f := (quotRem hg_mon (f.coeff 0)).val = 0
  zero_mem := by
    show (quotRem hg_mon (0 : Poly k)).val = 0
    exact (quotRem_zero_iff_dvd hg_mon 0).mpr ⟨0, (ring_zero_mul g).symm⟩
  add_mem {f₁ f₂} h₁ h₂ := by
    show (quotRem hg_mon (f₁.coeff 0 + f₂.coeff 0)).val = 0
    rw [quotRem_add, h₁, h₂, add_zero]
  mul_mem a {f} hf := by
    show (quotRem hg_mon ((a * f).coeff 0)).val = 0
    have h0 : (a * f).coeff 0 = a.coeff 0 * f.coeff 0 := by
      show (0 : Poly k) + a.coeff 0 * f.coeff 0 = a.coeff 0 * f.coeff 0
      exact zero_add _
    rw [h0]
    rcases (quotRem_zero_iff_dvd hg_mon (f.coeff 0)).mp hf with ⟨q, hq⟩
    exact (quotRem_zero_iff_dvd hg_mon _).mpr ⟨a.coeff 0 * q, by rw [hq, mul_assoc]⟩

private theorem mkIrredIdeal_isMaximal {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hd : 1 ≤ d) (hg_mon : IsMonicDeg g d) (hg_irred : IsIrredPoly g) :
    IsMaximalIdeal2 (mkIrredIdeal hg_mon) := by
  let : Field (QuotPoly g d) := (mkQuotField hd hg_mon hg_irred).field
  constructor
  · intro h1
    have h1eq : (quotRem hg_mon (1 : Poly k)).val = 1 :=
      congrArg QuotPoly.val (quotRem_self_val hg_mon ⟨1, fun n hn => by
        cases n with | zero => omega | succ _ => rfl⟩)
    change (quotRem hg_mon (1 : Poly k)).val = 0 at h1
    have h0 : (1 : Poly k).coeff 0 = 0 := by rw [← h1eq, h1]; rfl
    exact field_one_ne_zero h0
  · intro f hf
    let x : QuotPoly g d := quotRem hg_mon (f.coeff 0)
    have hx_ne : x ≠ 0 := fun h0 => hf (congrArg QuotPoly.val h0)
    let a : Poly2 k := ofPolyX x⁻¹.val
    refine ⟨a, 1 + -(a * f), ?_, by rw [add_comm (a * f), add_assoc (1 : Poly2 k), neg_add_cancel, add_zero]⟩
    show (quotRem hg_mon ((1 + -(a * f)).coeff 0)).val = 0
    have hcoeff0 : (1 + -(a * f)).coeff 0 = (1 : Poly k) + -(x⁻¹.val * f.coeff 0) := by
      show (1 : Poly k) + -((0 : Poly k) + x⁻¹.val * f.coeff 0) = _
      rw [zero_add]
    rw [hcoeff0]
    have hmul1 : quotRem hg_mon (x⁻¹.val * f.coeff 0) = (1 : QuotPoly g d) := by
      have h1 := quotRem_mul hg_mon x⁻¹.val (f.coeff 0)
      rw [quotRem_self_val hg_mon x⁻¹] at h1
      rw [h1]
      change x⁻¹ * x = 1
      rw [mul_comm]
      exact Field.mul_inv_cancel x hx_ne
    rcases quotRem_spec hg_mon (x⁻¹.val * f.coeff 0) with ⟨q, hq⟩
    rw [hmul1] at hq
    exact (quotRem_zero_iff_dvd hg_mon _).mpr ⟨-q, by
      have h1 := congrArg (1 + - ·) hq
      change (1 : Poly k) + -(x⁻¹.val * f.coeff 0) = 1 + -(q * g + 1) at h1
      rw [ring_neg_add, add_comm (-(q * g)), ← add_assoc, ring_add_neg_cancel, zero_add] at h1
      exact h1.trans (ring_neg_mul q g).symm⟩

private theorem mkIrredIdeal_isFiniteRes {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hd : 1 ≤ d) (hg_mon : IsMonicDeg g d) :
    IsFiniteResPoint (mkIrredIdeal hg_mon) := by
  refine ⟨⟨d, g, hd, hg_mon, ?_⟩, ⟨1, polyX, Nat.le_refl 1, ?_, ?_⟩⟩
  · show (quotRem hg_mon g).val = 0
    exact (quotRem_zero_iff_dvd hg_mon g).mpr ⟨1, (one_mul g).symm⟩
  · exact ⟨rfl, fun n hn => by
      cases n with
      | zero => omega
      | succ m => cases m with | zero => omega | succ _ => rfl⟩
  · have hsum : sumNat (1 + 1) (fun j => poly2C ((polyX (R := k)).coeff j) * polyPow poly2Y j) = poly2Y := by
      show (0 + poly2C (0 : k) * 1) + poly2C (1 : k) * (1 * poly2Y) = poly2Y
      have h0 : poly2C (0 : k) = 0 := by unfold poly2C; rw [polyC_zero, polyC_zero]
      have h1 : poly2C (1 : k) = 1 := by unfold poly2C; rw [polyC_one, polyC_one]
      rw [h0, h1, ring_zero_mul, add_zero, zero_add, one_mul, one_mul]
    rw [hsum]
    show (quotRem hg_mon (0 : Poly k)).val = 0
    exact (quotRem_zero_iff_dvd hg_mon 0).mpr ⟨0, (ring_zero_mul g).symm⟩

private theorem mkIrredIdeal_idealSq_dvd {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hg_mon : IsMonicDeg g d) {f : Poly2 k} (hf : IdealSq (mkIrredIdeal hg_mon) f) :
    ∃ q : Poly k, f.coeff 0 = q * (g * g) := by
  induction hf with
  | zero => exact ⟨0, (ring_zero_mul _).symm⟩
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨q₁, hq₁⟩; rcases ih₂ with ⟨q₂, hq₂⟩
    refine ⟨q₁ + q₂, ?_⟩
    show _ + _ = _; rw [hq₁, hq₂, right_distrib]
  | @mul a b ha hb =>
    rcases (quotRem_zero_iff_dvd hg_mon (a.coeff 0)).mp ha with ⟨qa, hqa⟩
    rcases (quotRem_zero_iff_dvd hg_mon (b.coeff 0)).mp hb with ⟨qb, hqb⟩
    refine ⟨qa * qb, ?_⟩
    have h0 : (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
      show (0 : Poly k) + a.coeff 0 * b.coeff 0 = a.coeff 0 * b.coeff 0; exact zero_add _
    rw [h0, hqa, hqb]
    calc (qa * g) * (qb * g) = qa * (g * (qb * g)) := mul_assoc _ _ _
      _ = qa * (qb * (g * g)) := by rw [← mul_assoc g qb g, mul_comm g qb, mul_assoc]
      _ = (qa * qb) * (g * g) := (mul_assoc _ _ _).symm

private theorem mkIrredIdeal_not_idealSq_of_coeff0 {k : Type u} [Field k] {g : Poly k} {d : Nat}
    (hd : 1 ≤ d) (hg_mon : IsMonicDeg g d) {f : Poly2 k}
    (hf0 : f.coeff 0 = g ∨ f.coeff 0 = -g) :
    ¬ IdealSq (mkIrredIdeal hg_mon) f := by
  intro hsq
  rcases mkIrredIdeal_idealSq_dvd hg_mon hsq with ⟨q, hq⟩
  have hg_deg : HasDeg g d := ⟨by rw [hg_mon.1]; exact field_one_ne_zero, hg_mon.2⟩
  have hgg_deg : HasDeg (g * g) (d + d) := poly_mul_hasDeg_field hg_deg hg_deg
  have hf0_deg : HasDeg (f.coeff 0) d := by
    rcases hf0 with h | h
    · rw [h]; exact hg_deg
    · rw [h]
      exact ⟨fun h0 => hg_deg.1 (by change -g.coeff d = 0 at h0; have h1 := congrArg (- ·) h0; rw [ring_neg_neg, ring_neg_zero] at h1; exact h1),
             fun n hn => by show -g.coeff n = 0; rw [hg_deg.2 n hn, ring_neg_zero]⟩
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, ring_zero_mul] at hq
    exact hf0_deg.1 (by rw [hq]; rfl)
  rcases poly_exists_deg_of_ne_zero hq_ne with ⟨dq, hdq⟩
  have hprod := poly_mul_hasDeg_field hdq hgg_deg
  rw [← hq] at hprod
  have heq := poly_hasDeg_unique hprod hf0_deg
  omega

private theorem poly2X_pow_eq {k : Type u} [CommRing k] (n : Nat) :
    polyPow (poly2X : Poly2 k) n = ofPolyX (polyPow polyX n) := by
  induction n with
  | zero => exact polyC_one.symm
  | succ m ih =>
    show polyPow poly2X m * poly2X = ofPolyX (polyPow polyX m * polyX)
    rw [ih]; exact (polyC_mul _ _).symm

private theorem poly2Y_pow_coeff0 {k : Type u} [CommRing k] {n : Nat} (hn : 1 ≤ n) :
    (polyPow (poly2Y : Poly2 k) n).coeff 0 = 0 := by
  unfold poly2Y; rw [polyX_pow_coeff]
  have h0n : (0 : Nat) ≠ n := by omega
  simp only [h0n, ↓reduceIte]

private theorem poly2_mul_hasDeg_of_ne_zero_lead {K : Type u} [Field K]
    {a b : Poly2 K} {da db : Nat} (ha : HasDeg a da) (hb : HasDeg b db) :
    HasDeg (a * b) (da + db) := by
  constructor
  · show sumNat (da + db + 1) (fun i => a.coeff i * b.coeff (da + db - i)) ≠ 0
    have hterm : ∀ i < da + db + 1, a.coeff i * b.coeff (da + db - i) =
        if i = da then a.coeff da * b.coeff db else 0 := by
      intro i hi
      by_cases hid : i = da
      · subst hid; simp only [↓reduceIte, Nat.add_sub_cancel_left]
      · simp only [hid, ↓reduceIte]
        by_cases hgt : da < i
        · rw [ha.2 i hgt, ring_zero_mul]
        · have hgt2 : db < da + db - i := by omega
          rw [hb.2 _ hgt2, ring_mul_zero]
    rw [sumNat_congr hterm, sumNat_ite (da + db + 1) da (fun _ => a.coeff da * b.coeff db) (by omega)]
    intro h0
    rcases poly_mul_eq_zero_field h0 with h1 | h2
    · exact ha.1 h1
    · exact hb.1 h2
  · intro n hn
    show sumNat (n + 1) (fun i => a.coeff i * b.coeff (n - i)) = 0
    rw [sumNat_congr (v := fun _ => (0 : Poly K)) (fun i _ => by
      by_cases hgt : da < i
      · rw [ha.2 i hgt, ring_zero_mul]
      · have hgt2 : db < n - i := by omega
        rw [hb.2 _ hgt2, ring_mul_zero]), sumNat_zero]

private theorem poly2_eval_maxIdeal {K : Type u} [Field K] (u v : K) :
    let mK : Ideal2 K :=
      { mem := fun g => eval2 g u v = 0
        zero_mem := eval2_zero u v
        add_mem := fun {f g} hf hg => by rw [eval2_add, hf, hg, add_zero]
        mul_mem := fun a {f} hf => by rw [eval2_mul, hf, ring_mul_zero] }
    IsMaximalIdeal2 mK := by
  intro mK
  constructor
  · intro h1
    change eval2 (poly2C (1 : K)) u v = 0 at h1
    rw [eval2_C] at h1
    exact field_one_ne_zero h1
  · intro f hf
    let c := eval2 f u v
    have hc_ne : c ≠ 0 := hf
    refine ⟨poly2C c⁻¹, 1 + -(poly2C c⁻¹ * f), ?_, by
      rw [add_comm (poly2C c⁻¹ * f), add_assoc (1 : Poly2 K), neg_add_cancel, add_zero]⟩
    show eval2 (1 + -(poly2C c⁻¹ * f)) u v = 0
    rw [eval2_add, eval2_neg, eval2_mul, show (1 : Poly2 K) = poly2C 1 from rfl, eval2_C, eval2_C]
    change 1 + -(c⁻¹ * c) = 0
    rw [mul_comm c⁻¹ c, Field.mul_inv_cancel c hc_ne, ring_add_neg_cancel]

private theorem part2_imperfect_pathologies {k : Type u} [Field k] {p : Nat}
    (hp : IsPrimeNat p) (hchar : natCastRing (R := k) p = 0)
    (t : k) (ht : ∀ b : k, ringPow b p ≠ t) :
    ∃ (K : Type u) (_ : Field K) (ι : RingHom' k K) (u : K),
      ringPow u p = ι.toFun t ∧
      (let f₁ : Poly2 k := polySub (polySub (polyPow poly2X p) (polyPow poly2Y p)) (poly2C t)
       (∃ m₁ : Ideal2 k, IsMaximalIdeal2 m₁ ∧ IsFiniteResPoint m₁ ∧ IsRegularAt f₁ m₁) ∧
       partialX f₁ = 0 ∧ partialY f₁ = 0 ∧
       (∃ ε : Poly2 K, ¬ Divides2 (mapPoly2 ι f₁) ε ∧
         Divides2 (mapPoly2 ι f₁) (polyPow ε p))) ∧
      (let f₂ : Poly2 k := polyAdd (polySub (polyPow poly2Y (p + 1)) (polyPow poly2X p)) (poly2C t)
       (∃ m₂ : Ideal2 k, IsMaximalIdeal2 m₂ ∧ IsFiniteResPoint m₂ ∧
         IsRegularAt f₂ m₂ ∧ ¬ IsSmoothAt f₂ m₂) ∧
       IsIntegralCurve (mapPoly2 ι f₂) ∧
       (∃ mK : Ideal2 K, IsMaximalIdeal2 mK ∧
         (∀ g : Poly2 K, mK.mem g ↔ eval2 g u 0 = 0) ∧
         (mapPoly2 ι f₂ |> mK.mem) ∧ ¬ IsRegularAt (mapPoly2 ι f₂) mK)) := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hp_sub : p = (p - 1) + 1 := by have := hp.1; omega
  let g : Poly k := polyPow polyX p + -polyC t
  have hg_mon : IsMonicDeg g p := by
    constructor
    · show (polyPow (polyX : Poly k) p).coeff p + -(polyC t).coeff p = 1
      rw [polyX_pow_coeff]; simp only [↓reduceIte]
      have hp0 : p ≠ 0 := by have := hp.1; omega
      have hct : (polyC t).coeff p = 0 := by cases p with | zero => exact absurd rfl hp0 | succ _ => rfl
      rw [hct, ring_neg_zero, add_zero]
    · intro n hn
      show (polyPow (polyX : Poly k) p).coeff n + -(polyC t).coeff n = 0
      rw [polyX_pow_coeff]
      have hnp : n ≠ p := by omega
      have hn0 : n ≠ 0 := by have := hp.1; omega
      have hct : (polyC t).coeff n = 0 := by cases n with | zero => exact absurd rfl hn0 | succ _ => rfl
      simp only [hnp, ↓reduceIte, hct, ring_neg_zero, add_zero]
  have hg_irred : IsIrredPoly g := poly_X_pow_sub_C_irred hp hchar ht
  let : Field (QuotPoly g p) := (mkQuotField hp1 hg_mon hg_irred).field
  let ι : RingHom' k (QuotPoly g p) := quotEmb hp1 hg_mon hg_irred
  let u : QuotPoly g p := quotRem hg_mon polyX
  have hcharK : natCastRing (R := QuotPoly g p) p = 0 := by
    rw [← natCastRing_hom ι p, hchar, ι.map_zero]
  have hu_pow : ringPow u p = ι.toFun t := by
    let hhom := quotRemHom hp1 hg_mon hg_irred
    have hg0 : hhom.toFun g = 0 := by
      apply quotPoly_ext
      exact (quotRem_zero_iff_dvd hg_mon g).mpr ⟨1, (one_mul g).symm⟩
    have hg_eval : hhom.toFun g = ringPow u p + -(ι.toFun t) := by
      dsimp only [g]
      have hneg : hhom.toFun (-polyC t) = -hhom.toFun (polyC t) := by
        have h1 : hhom.toFun (-polyC t) + hhom.toFun (polyC t) = 0 := by
          rw [← hhom.map_add, neg_add_cancel, hhom.map_zero]
        have h2 := congrArg (· + -hhom.toFun (polyC t)) h1
        rw [add_assoc, ring_add_neg_cancel, add_zero, zero_add] at h2; exact h2
      have hpow_hom : hhom.toFun (polyPow polyX p) = ringPow u p :=
        (congrArg hhom.toFun (polyPow_eq_ringPow polyX p)).trans (ringPow_hom hhom polyX p)
      rw [hhom.map_add, hneg, hpow_hom]
      congr 1
      exact congrArg (- ·) (quotRem_polyC hp1 hg_mon hg_irred t)
    rw [hg_eval] at hg0
    have h2 := congrArg (· + ι.toFun t) hg0
    rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h2; exact h2
  -- Shared maximal ideal `m₀ = (g(X), Y)`
  let m₀ : Ideal2 k := mkIrredIdeal hg_mon
  have hm₀_max : IsMaximalIdeal2 m₀ := mkIrredIdeal_isMaximal hp1 hg_mon hg_irred
  have hm₀_fin : IsFiniteResPoint m₀ := mkIrredIdeal_isFiniteRes hp1 hg_mon
  have hchar_poly2 : natCastRing (R := Poly2 k) p = 0 :=
    poly_natCastRing_eq_zero p (poly_natCastRing_eq_zero p hchar)
  have hchar_poly2K : natCastRing (R := Poly2 (QuotPoly g p)) p = 0 :=
    poly_natCastRing_eq_zero p (poly_natCastRing_eq_zero p hcharK)
  have hpx_Xp : partialX (polyPow (poly2X : Poly2 k) p) = 0 := by
    rw [hp_sub, partialX_pow, ← hp_sub]
    have h0 : poly2C (natCastRing (R := k) p) = 0 := by
      rw [hchar]; unfold poly2C; rw [polyC_zero, polyC_zero]
    rw [h0, ring_zero_mul, ring_zero_mul]
  have hpy_Yp : partialY (polyPow (poly2Y : Poly2 k) p) = 0 := by
    show polyDeriv (polyPow (poly2Y : Poly2 k) p) = 0
    rw [hp_sub, polyDeriv_pow, ← hp_sub]
    have h0 : polyC (natCastRing (R := Poly k) p) = 0 := by
      rw [poly_natCastRing_eq_zero p hchar, polyC_zero]
    rw [h0, ring_zero_mul, ring_zero_mul]
  refine ⟨QuotPoly g p, (mkQuotField hp1 hg_mon hg_irred).field, ι, u, hu_pow, ?_, ?_⟩
  · -- Part (2a): `f₁ = X^p - Y^p - t`
    let f₁ : Poly2 k := polySub (polySub (polyPow poly2X p) (polyPow poly2Y p)) (poly2C t)
    have hf₁_coeff0 : f₁.coeff 0 = g := by
      dsimp only [f₁]; rw [polySub_eq, polySub_eq]
      show ((polyPow (poly2X : Poly2 k) p).coeff 0 + -(polyPow poly2Y p).coeff 0) + -(poly2C t).coeff 0 = g
      rw [poly2X_pow_eq, poly2Y_pow_coeff0 hp1, ring_neg_zero, add_zero]
      rfl
    have hf₁_reg : IsRegularAt f₁ m₀ := by
      refine ⟨?_, mkIrredIdeal_not_idealSq_of_coeff0 hp1 hg_mon (Or.inl hf₁_coeff0)⟩
      show (quotRem hg_mon (f₁.coeff 0)).val = 0
      rw [hf₁_coeff0]
      exact (quotRem_zero_iff_dvd hg_mon g).mpr ⟨1, (one_mul g).symm⟩
    have hf₁_px : partialX f₁ = 0 := by
      dsimp only [f₁]; rw [polySub_eq, polySub_eq, partialX_add, partialX_add, partialX_neg, partialX_neg,
          hpx_Xp, partialX_poly2C, ring_neg_zero, add_zero]
      have hpy0 : partialX (polyPow (poly2Y : Poly2 k) p) = 0 := by
        rw [hp_sub, partialX_pow, partialX_poly2Y, ring_mul_zero]
      rw [hpy0, ring_neg_zero, add_zero]
    have hf₁_py : partialY f₁ = 0 := by
      dsimp only [f₁]; rw [polySub_eq, polySub_eq]
      show polyDeriv ((polyPow poly2X p + -polyPow poly2Y p) + -poly2C t) = 0
      rw [polyDeriv_add, polyDeriv_add, polyDeriv_neg, polyDeriv_neg,
          poly2X_pow_eq, show polyDeriv (ofPolyX (polyPow polyX p)) = 0 from polyDeriv_C _,
          show polyDeriv (polyPow (poly2Y : Poly2 k) p) = 0 from hpy_Yp,
          show polyDeriv (poly2C t) = 0 from polyDeriv_C _,
          ring_neg_zero, add_zero, add_zero]
    -- Over `K`, `ε = X - Y - u` has `ε^p = mapPoly2 ι f₁` and `¬ Divides2 (mapPoly2 ι f₁) ε`
    let ε : Poly2 (QuotPoly g p) := polySub (polySub poly2X poly2Y) (poly2C u)
    have hε_pow : polyPow ε p = mapPoly2 ι f₁ := by
      dsimp only [ε, f₁]
      rw [polySub_eq, polySub_eq, polySub_eq, polySub_eq,
          mapPoly2_add, mapPoly2_add, mapPoly2_neg, mapPoly2_neg,
          mapPoly2_pow, mapPoly2_pow, mapPoly2_poly2X, mapPoly2_poly2Y, mapPoly2_poly2C]
      rw [polyPow_eq_ringPow, polyPow_eq_ringPow, polyPow_eq_ringPow]
      rw [ringPow_sub_prime hp hchar_poly2K, ringPow_sub_prime hp hchar_poly2K]
      congr 2
      have hCpow : ∀ n : Nat, ringPow (poly2C u) n = poly2C (ringPow u n) := by
        intro n; induction n with
        | zero => rfl
        | succ m ihm =>
          show ringPow (poly2C u) m * poly2C u = poly2C (ringPow u m * u)
          rw [ihm]; unfold poly2C; rw [← polyC_mul, ← polyC_mul]
      rw [hCpow p, hu_pow]
    have hε_ndvd : ¬ Divides2 (mapPoly2 ι f₁) ε := by
      rintro ⟨q, hq⟩
      -- `mapPoly2 ι f₁` has `Y`-degree `p`, while `ε` has `Y`-degree `1 < p`
      have hf₁K_eq : mapPoly2 ι f₁ = (polyPow poly2X p + -polyPow poly2Y p) + -poly2C (ι.toFun t) := by
        dsimp only [f₁]
        rw [polySub_eq, polySub_eq, mapPoly2_add, mapPoly2_add, mapPoly2_neg, mapPoly2_neg,
            mapPoly2_pow, mapPoly2_pow, mapPoly2_poly2X, mapPoly2_poly2Y, mapPoly2_poly2C]
      have hf₁K_deg : HasDeg (mapPoly2 ι f₁) p := by
        rw [hf₁K_eq, poly2X_pow_eq]
        constructor
        · show ((ofPolyX (polyPow polyX p)).coeff p + -(polyPow (polyX : Poly (Poly (QuotPoly g p))) p).coeff p) +
              -(poly2C (ι.toFun t)).coeff p ≠ 0
          rw [polyX_pow_coeff]; simp only [↓reduceIte]
          have hp0 : p ≠ 0 := by have := hp.1; omega
          have hc1 : (ofPolyX (polyPow (polyX : Poly (QuotPoly g p)) p)).coeff p = 0 := by
            cases p with | zero => exact absurd rfl hp0 | succ _ => rfl
          have hc2 : (poly2C (ι.toFun t)).coeff p = 0 := by
            cases p with | zero => exact absurd rfl hp0 | succ _ => rfl
          rw [hc1, hc2, zero_add, ring_neg_zero, add_zero]
          intro h0
          have h1 := congrArg (fun a : Poly (QuotPoly g p) => -(a.coeff 0)) h0
          change -(-(1 : QuotPoly g p)) = -(0 : QuotPoly g p) at h1
          rw [ring_neg_neg, ring_neg_zero] at h1
          exact field_one_ne_zero h1
        · intro n hn
          show ((ofPolyX (polyPow polyX p)).coeff n + -(polyPow (polyX : Poly (Poly (QuotPoly g p))) p).coeff n) +
              -(poly2C (ι.toFun t)).coeff n = 0
          rw [polyX_pow_coeff]
          have hnp : n ≠ p := by omega
          have hn0 : n ≠ 0 := by have := hp.1; omega
          have hc1 : (ofPolyX (polyPow (polyX : Poly (QuotPoly g p)) p)).coeff n = 0 := by
            cases n with | zero => exact absurd rfl hn0 | succ _ => rfl
          have hc2 : (poly2C (ι.toFun t)).coeff n = 0 := by
            cases n with | zero => exact absurd rfl hn0 | succ _ => rfl
          simp only [hnp, ↓reduceIte, hc1, hc2, ring_neg_zero, add_zero]
      have hε_deg : HasDeg ε 1 := by
        dsimp only [ε]; rw [polySub_eq, polySub_eq]
        constructor
        · show ((0 : Poly (QuotPoly g p)) + -(1 : Poly (QuotPoly g p))) + -(0 : Poly (QuotPoly g p)) ≠ 0
          rw [zero_add, ring_neg_zero, add_zero]
          intro h0
          have h1 := congrArg (fun a : Poly (QuotPoly g p) => -(a.coeff 0)) h0
          change -(-(1 : QuotPoly g p)) = -(0 : QuotPoly g p) at h1
          rw [ring_neg_neg, ring_neg_zero] at h1
          exact field_one_ne_zero h1
        · intro n hn
          cases n with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ _ =>
              show ((0 : Poly (QuotPoly g p)) + -(0 : Poly (QuotPoly g p))) + -(0 : Poly (QuotPoly g p)) = 0
              rw [ring_neg_zero, add_zero, add_zero]
      have hq_ne : q ≠ 0 := by
        intro h0; rw [h0, ring_zero_mul] at hq; exact hε_deg.1 (by rw [hq]; rfl)
      rcases poly_exists_deg_of_ne_zero hq_ne with ⟨dq, hdq⟩
      have hprod := poly2_mul_hasDeg_of_ne_zero_lead hdq hf₁K_deg
      rw [← hq] at hprod
      have heq := poly_hasDeg_unique hprod hε_deg
      have := hp.1; omega
    exact ⟨⟨m₀, hm₀_max, hm₀_fin, hf₁_reg⟩, hf₁_px, hf₁_py,
      ⟨ε, hε_ndvd, ⟨1, by rw [one_mul, hε_pow]⟩⟩⟩
  · -- Part (2b): `f₂ = Y^(p+1) - X^p + t`
    let f₂ : Poly2 k := polyAdd (polySub (polyPow poly2Y (p + 1)) (polyPow poly2X p)) (poly2C t)
    have hf₂_coeff0 : f₂.coeff 0 = -g := by
      dsimp only [f₂]; rw [polySub_eq]
      show ((polyPow (poly2Y : Poly2 k) (p + 1)).coeff 0 + -(polyPow poly2X p).coeff 0) + (poly2C t).coeff 0 =
        -(polyPow polyX p + -polyC t)
      rw [poly2Y_pow_coeff0 (by omega), poly2X_pow_eq, zero_add, ring_neg_add, ring_neg_neg]
      rfl
    have hf₂_reg : IsRegularAt f₂ m₀ := by
      refine ⟨?_, mkIrredIdeal_not_idealSq_of_coeff0 hp1 hg_mon (Or.inr hf₂_coeff0)⟩
      show (quotRem hg_mon (f₂.coeff 0)).val = 0
      rw [hf₂_coeff0]
      exact (quotRem_zero_iff_dvd hg_mon (-g)).mpr ⟨-1, by rw [ring_neg_mul, one_mul]⟩
    have hf₂_nsm : ¬ IsSmoothAt f₂ m₀ := by
      intro ⟨_, hsm⟩
      have hpx0 : partialX f₂ = 0 := by
        dsimp only [f₂]
        show partialX ((polyPow poly2Y (p + 1) + -polyPow poly2X p) + poly2C t) = 0
        rw [partialX_add, partialX_add, partialX_neg,
            hpx_Xp, partialX_poly2C, ring_neg_zero, add_zero, add_zero]
        rw [partialX_pow, partialX_poly2Y, ring_mul_zero]
      have hpy_mem : m₀.mem (partialY f₂) := by
        have hpy_eq : partialY f₂ = polyPow poly2Y p := by
          dsimp only [f₂]; rw [polySub_eq]
          show polyDeriv ((polyPow poly2Y (p + 1) + -polyPow poly2X p) + poly2C t) = polyPow poly2Y p
          rw [polyDeriv_add, polyDeriv_add, polyDeriv_neg, polyDeriv_pow, poly2X_pow_eq,
              show polyDeriv (ofPolyX (polyPow polyX p)) = 0 from polyDeriv_C _,
              show polyDeriv (poly2C t) = 0 from polyDeriv_C _,
              ring_neg_zero, add_zero, add_zero, show polyDeriv (poly2Y : Poly2 k) = 1 from polyDeriv_X, mul_one]
          have h1 : polyC (natCastRing (R := Poly k) (p + 1)) = 1 := by
            show polyC (natCastRing (R := Poly k) p + 1) = 1
            rw [poly_natCastRing_eq_zero p hchar, zero_add, polyC_one]
          rw [h1, one_mul]
        rw [hpy_eq]
        show (quotRem hg_mon ((polyPow (poly2Y : Poly2 k) p).coeff 0)).val = 0
        rw [poly2Y_pow_coeff0 hp1]
        exact (quotRem_zero_iff_dvd hg_mon 0).mpr ⟨0, (ring_zero_mul g).symm⟩
      rcases hsm with hnx | hny
      · rw [hpx0] at hnx; exact hnx m₀.zero_mem
      · exact hny hpy_mem
    -- Base change `f₂K = mapPoly2 ι f₂ = Y^(p+1) - (X - u)^p`
    let f₂K : Poly2 (QuotPoly g p) := mapPoly2 ι f₂
    have hf₂K_eq : f₂K = (polyPow poly2Y (p + 1) + -polyPow poly2X p) + poly2C (ι.toFun t) := by
      dsimp only [f₂K, f₂]
      show mapPoly2 ι ((polyPow poly2Y (p + 1) + -polyPow poly2X p) + poly2C t) = _
      rw [mapPoly2_add, mapPoly2_add, mapPoly2_neg,
          mapPoly2_pow, mapPoly2_pow, mapPoly2_poly2Y, mapPoly2_poly2X, mapPoly2_poly2C]
    have hf₂K_mon : IsMonicDeg f₂K (p + 1) := by
      rw [hf₂K_eq, poly2X_pow_eq]
      constructor
      · show ((polyPow (polyX : Poly (Poly (QuotPoly g p))) (p + 1)).coeff (p + 1) +
            -(ofPolyX (polyPow polyX p)).coeff (p + 1)) + (poly2C (ι.toFun t)).coeff (p + 1) = 1
        rw [polyX_pow_coeff]; simp only [↓reduceIte]
        show (1 : Poly (QuotPoly g p)) + -(0 : Poly (QuotPoly g p)) + (0 : Poly (QuotPoly g p)) = 1
        rw [ring_neg_zero, add_zero, add_zero]
      · intro n hn
        show ((polyPow (polyX : Poly (Poly (QuotPoly g p))) (p + 1)).coeff n +
            -(ofPolyX (polyPow polyX p)).coeff n) + (poly2C (ι.toFun t)).coeff n = 0
        rw [polyX_pow_coeff]
        have hne : n ≠ p + 1 := by omega
        have hn0 : n ≠ 0 := by omega
        have hc1 : (ofPolyX (polyPow (polyX : Poly (QuotPoly g p)) p)).coeff n = 0 := by
          cases n with | zero => exact absurd rfl hn0 | succ _ => rfl
        have hc2 : (poly2C (ι.toFun t)).coeff n = 0 := by
          cases n with | zero => exact absurd rfl hn0 | succ _ => rfl
        simp only [hne, ↓reduceIte, hc1, hc2, ring_neg_zero, add_zero]
    -- Integrality of `f₂K` via parametrization `ψ : Poly2 K → Poly K`, `X ↦ u + T^(p+1)`, `Y ↦ T^p`
    have hf₂K_int : IsIntegralCurve f₂K := by
      constructor
      · rintro ⟨q, hq⟩
        have hq_ne : q ≠ 0 := by
          intro h0; rw [h0, ring_zero_mul] at hq
          have h1 : (1 : Poly2 (QuotPoly g p)).coeff 0 = 0 := by rw [hq]; rfl
          have h2 : (1 : Poly (QuotPoly g p)).coeff 0 = 0 := congrArg (fun a : Poly (QuotPoly g p) => a.coeff 0) h1
          exact field_one_ne_zero h2
        rcases poly_exists_deg_of_ne_zero hq_ne with ⟨dq, hdq⟩
        have hprod := poly_mul_hasDeg_monic hdq hf₂K_mon
        have h0 : (q * f₂K).coeff (dq + (p + 1)) = 0 := by
          rw [← hq]; cases h : dq + (p + 1) with | zero => omega | succ _ => rfl
        rw [hprod.1] at h0; exact hdq.1 h0
      · -- Construct ring hom `ψ : Poly2 K → Poly K`
        let cHom : RingHom' (QuotPoly g p) (Poly (QuotPoly g p)) :=
          { toFun := polyC
            map_zero := polyC_zero
            map_one := polyC_one
            map_add := polyC_add
            map_mul := fun a b => polyC_mul a b }
        let xImg : Poly (QuotPoly g p) := polyC u + polyPow polyX (p + 1)
        let yImg : Poly (QuotPoly g p) := polyPow polyX p
        let ψX : RingHom' (Poly (QuotPoly g p)) (Poly (QuotPoly g p)) :=
          { toFun := fun a => polyEvalHom cHom a xImg
            map_zero := polyEvalHom_zero cHom xImg
            map_one := polyEvalHom_C cHom 1 xImg
            map_add := fun a b => polyEvalHom_add cHom a b xImg
            map_mul := fun a b => polyEvalHom_mul cHom a b xImg }
        let ψ (h : Poly2 (QuotPoly g p)) : Poly (QuotPoly g p) := polyEvalHom ψX h yImg
        have hψ_add : ∀ a b, ψ (a + b) = ψ a + ψ b := fun a b => polyEvalHom_add ψX a b yImg
        have hψ_neg : ∀ a, ψ (-a) = -ψ a := fun a => polyEvalHom_neg ψX a yImg
        have hψ_mul : ∀ a b, ψ (a * b) = ψ a * ψ b := fun a b => polyEvalHom_mul ψX a b yImg
        have hψ_pow : ∀ a n, ψ (polyPow a n) = ringPow (ψ a) n := fun a n => polyEvalHom_pow ψX a yImg n
        have hψ_f₂K : ψ f₂K = 0 := by
          rw [hf₂K_eq, hψ_add, hψ_add, hψ_neg, hψ_pow, hψ_pow]
          have hψY : ψ poly2Y = yImg := polyEvalHom_X ψX yImg
          have hψX : ψ poly2X = xImg := (polyEvalHom_C ψX polyX yImg).trans (polyEvalHom_X cHom xImg)
          have hψC : ψ (poly2C (ι.toFun t)) = polyC (ι.toFun t) :=
            (polyEvalHom_C ψX (polyC (ι.toFun t)) yImg).trans (polyEvalHom_C cHom (ι.toFun t) xImg)
          rw [hψY, hψX, hψC]
          dsimp only [yImg, xImg]
          rw [polyPow_eq_ringPow, polyPow_eq_ringPow, ← ringPow_mul,
              ringPow_add_prime hp (poly_natCastRing_eq_zero p hcharK), ← ringPow_mul, Nat.mul_comm (p + 1) p]
          have hCu : ringPow (polyC u) p = polyC (ι.toFun t) := by
            have haux : ∀ n, ringPow (polyC u) n = polyC (ringPow u n) := by
              intro n; induction n with
              | zero => exact polyC_one.symm
              | succ m ihm => show ringPow (polyC u) m * polyC u = polyC (ringPow u m * u); rw [ihm, ← polyC_mul]
            rw [haux p, hu_pow]
          rw [hCu, ring_neg_add, add_comm (-(polyC (ι.toFun t))), ← add_assoc, ring_add_neg_cancel, zero_add, neg_add_cancel]
        -- Degree of `ψX c` for `HasDeg c dc` is `(p + 1) * dc`
        have hxImg_deg : HasDeg xImg (p + 1) := by
          dsimp only [xImg]
          constructor
          · show (polyC u).coeff (p + 1) + (polyPow (polyX : Poly (QuotPoly g p)) (p + 1)).coeff (p + 1) ≠ 0
            rw [polyX_pow_coeff]; simp only [↓reduceIte]
            show (0 : QuotPoly g p) + 1 ≠ 0; rw [zero_add]; exact field_one_ne_zero
          · intro n hn
            show (polyC u).coeff n + (polyPow (polyX : Poly (QuotPoly g p)) (p + 1)).coeff n = 0
            rw [polyX_pow_coeff]
            have hne : n ≠ p + 1 := by omega
            have hn0 : n ≠ 0 := by omega
            have hc : (polyC u).coeff n = 0 := by cases n with | zero => exact absurd rfl hn0 | succ _ => rfl
            simp only [hne, ↓reduceIte, hc, add_zero]
        have hxImg_pow_deg : ∀ i : Nat, HasDeg (ringPow xImg i) ((p + 1) * i) := by
          intro i; induction i with
          | zero =>
            rw [Nat.mul_zero]
            exact ⟨field_one_ne_zero, fun n hn => by cases n with | zero => omega | succ _ => rfl⟩
          | succ m ihm =>
            show HasDeg (ringPow xImg m * xImg) ((p + 1) * (m + 1))
            have h1 := poly_mul_hasDeg_field ihm hxImg_deg
            have heq : (p + 1) * m + (p + 1) = (p + 1) * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]
            rw [heq] at h1; exact h1
        have hψX_deg : ∀ (c : Poly (QuotPoly g p)) (dc : Nat), HasDeg c dc →
            HasDeg (ψX.toFun c) ((p + 1) * dc) := by
          intro c dc hdc
          have heq : ψX.toFun c = sumNat (dc + 1) (fun i => polyC (c.coeff i) * ringPow xImg i) :=
            polyEvalHom_eq_sumNat cHom c xImg (dc + 1) (fun n hn => hdc.2 n (by omega))
          rw [heq]
          have hsc : ∀ (m : Nat) (w : Nat → Poly (QuotPoly g p)) (n : Nat),
              (sumNat m w).coeff n = sumNat m (fun i => (w i).coeff n) := by
            intro m w n; induction m with
            | zero => rfl
            | succ r ihr =>
              show (sumNat r w + w r).coeff n = sumNat r (fun i => (w i).coeff n) + (w r).coeff n
              rw [poly_coeff_add, ihr]
          constructor
          · rw [hsc]
            show sumNat dc (fun i => (polyC (c.coeff i) * ringPow xImg i).coeff ((p + 1) * dc)) +
                (polyC (c.coeff dc) * ringPow xImg dc).coeff ((p + 1) * dc) ≠ 0
            have hlow : sumNat dc (fun i => (polyC (c.coeff i) * ringPow xImg i).coeff ((p + 1) * dc)) = 0 := by
              rw [sumNat_congr (v := fun _ => (0 : QuotPoly g p)) (fun i hi => by
                rw [polyC_mul_coeff, (hxImg_pow_deg i).2 _ (Nat.mul_lt_mul_of_pos_left hi (by omega)), ring_mul_zero]),
                sumNat_zero]
            rw [hlow, zero_add, polyC_mul_coeff]
            intro h0
            rcases field_mul_eq_zero h0 with h1 | h2
            · exact hdc.1 h1
            · exact (hxImg_pow_deg dc).1 h2
          · intro n hn
            rw [hsc]
            rw [sumNat_congr (v := fun _ => (0 : QuotPoly g p)) (fun i hi => by
              have hlt : (p + 1) * i < n := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (p + 1) (by omega)) hn
              rw [polyC_mul_coeff, (hxImg_pow_deg i).2 n hlt, ring_mul_zero]), sumNat_zero]
        -- Kernel of `ψ` is `(f₂K)`
        have hker : ∀ h : Poly2 (QuotPoly g p), ψ h = 0 → Divides2 f₂K h := by
          intro h hψ0
          rcases poly_div_monic h f₂K (p + 1) hf₂K_mon with ⟨q, r, hqr, hr⟩
          have hψr : ψ r = 0 := by
            have h1 := congrArg ψ hqr
            rw [hψ0, hψ_add, hψ_mul, hψ_f₂K, ring_mul_zero, zero_add] at h1
            exact h1.symm
          have hr0 : r = 0 := by
            apply Classical.byContradiction; intro hr_ne
            -- Find the maximum degree `M` among nonzero terms `ψX (r.coeff j) * T^(p * j)` for `j < p + 1`
            have hterm_deg : ∀ j, r.coeff j ≠ 0 → ∃ dj, HasDeg (ψX.toFun (r.coeff j) * ringPow yImg j) ((p + 1) * dj + p * j) := by
              intro j hj
              rcases poly_exists_deg_of_ne_zero hj with ⟨dj, hdj⟩
              have h1 := hψX_deg (r.coeff j) dj hdj
              have h2 : HasDeg (ringPow yImg j) (p * j) := by
                have hy : ringPow yImg j = polyPow polyX (p * j) := by
                  dsimp only [yImg]; rw [polyPow_eq_ringPow, polyPow_eq_ringPow, ← ringPow_mul]
                rw [hy]
                exact ⟨by rw [polyX_pow_coeff]; simp only [↓reduceIte]; exact field_one_ne_zero,
                       fun n hn => by rw [polyX_pow_coeff, if_neg (by omega)]⟩
              exact ⟨dj, poly_mul_hasDeg_field h1 h2⟩
            -- Existence of a nonzero `r.coeff j` with `j < p + 1`
            have hex_nz : ∃ j < p + 1, r.coeff j ≠ 0 := by
              apply Classical.byContradiction; intro hno
              apply hr_ne; apply poly_ext; intro j
              by_cases hjp : j < p + 1
              · apply Classical.byContradiction; intro hne; exact hno ⟨j, hjp, hne⟩
              · exact hr j (by omega)
            -- Distinctness of degrees `(p + 1) * d₁ + p * j₁ ≠ (p + 1) * d₂ + p * j₂` for `j₁ ≠ j₂ < p + 1`
            have hdeg_inj : ∀ j₁ j₂ d₁ d₂ : Nat, j₁ < p + 1 → j₂ < p + 1 →
                (p + 1) * d₁ + p * j₁ = (p + 1) * d₂ + p * j₂ → j₁ = j₂ := by
              intro j₁ j₂ d₁ d₂ hj₁ hj₂ heq
              -- Both sides mod `(p + 1)`: `(p * j) % (p + 1)` is injective on `j < p + 1`
              -- Equivalently, `((p + 1) * d₁ + p * j₁ + j₁) = (p + 1) * (d₁ + j₁)`!
              have hadd1 : (p + 1) * d₁ + p * j₁ + j₁ = (p + 1) * (d₁ + j₁) := by
                rw [Nat.mul_add, Nat.add_mul p 1 j₁, Nat.one_mul, Nat.add_assoc]
              have hadd2 : (p + 1) * d₂ + p * j₂ + j₂ = (p + 1) * (d₂ + j₂) := by
                rw [Nat.mul_add, Nat.add_mul p 1 j₂, Nat.one_mul, Nat.add_assoc]
              -- So `(p + 1) ∣ (j₁ - j₂)` (or `j₂ - j₁`), hence `j₁ = j₂`!
              by_cases hle : j₁ ≤ j₂
              · have hdiff : (p + 1) * (d₂ + j₂) = (p + 1) * (d₁ + j₁) + (j₂ - j₁) := by omega
                have hle2 : d₁ + j₁ ≤ d₂ + j₂ := by
                  apply Classical.byContradiction; intro hlt
                  have : (p + 1) * (d₂ + j₂) + (p + 1) ≤ (p + 1) * (d₁ + j₁) := by
                    have h1 : d₂ + j₂ + 1 ≤ d₁ + j₁ := by omega
                    have h2 := Nat.mul_le_mul_left (p + 1) h1
                    rw [Nat.mul_add, Nat.mul_one] at h2; exact h2
                  omega
                have hmul_sub : (p + 1) * ((d₂ + j₂) - (d₁ + j₁)) = j₂ - j₁ := by
                  rw [Nat.mul_sub_left_distrib]; omega
                cases hq : (d₂ + j₂) - (d₁ + j₁) with
                | zero => rw [hq, Nat.mul_zero] at hmul_sub; omega
                | succ s =>
                  rw [hq, Nat.mul_add, Nat.mul_one] at hmul_sub; omega
              · have hdiff : (p + 1) * (d₁ + j₁) = (p + 1) * (d₂ + j₂) + (j₁ - j₂) := by omega
                have hle2 : d₂ + j₂ ≤ d₁ + j₁ := by
                  apply Classical.byContradiction; intro hlt
                  have : (p + 1) * (d₁ + j₁) + (p + 1) ≤ (p + 1) * (d₂ + j₂) := by
                    have h1 : d₁ + j₁ + 1 ≤ d₂ + j₂ := by omega
                    have h2 := Nat.mul_le_mul_left (p + 1) h1
                    rw [Nat.mul_add, Nat.mul_one] at h2; exact h2
                  omega
                have hmul_sub : (p + 1) * ((d₁ + j₁) - (d₂ + j₂)) = j₁ - j₂ := by
                  rw [Nat.mul_sub_left_distrib]; omega
                cases hq : (d₁ + j₁) - (d₂ + j₂) with
                | zero => rw [hq, Nat.mul_zero] at hmul_sub; omega
                | succ s =>
                  rw [hq, Nat.mul_add, Nat.mul_one] at hmul_sub; omega
            -- Pick `j₀ < p + 1` maximizing the degree `degOf j` among `j < p + 1` with `r.coeff j ≠ 0`
            let degOf (j : Nat) : Nat :=
              @dite _ (r.coeff j = 0) (Classical.propDecidable _) (fun _ => 0)
                (fun hj => (p + 1) * Classical.choose (hterm_deg j hj) + p * j)
            have hterm_hasDeg : ∀ j, (hj : r.coeff j ≠ 0) →
                HasDeg (ψX.toFun (r.coeff j) * ringPow yImg j) (degOf j) := fun j hj => by
              dsimp only [degOf]; rw [dif_neg hj]; exact Classical.choose_spec (hterm_deg j hj)
            have hmax : ∀ m : Nat, (∃ j < m, r.coeff j ≠ 0) →
                ∃ j₀ < m, r.coeff j₀ ≠ 0 ∧ ∀ j < m, r.coeff j ≠ 0 → degOf j ≤ degOf j₀ := by
              intro m; induction m with
              | zero => rintro ⟨j, hj, _⟩; cases hj
              | succ s ihs =>
                rintro ⟨j, hj, hne⟩
                by_cases hprev : ∃ j' < s, r.coeff j' ≠ 0
                · rcases ihs hprev with ⟨j₁, hj₁, hne₁, hle₁⟩
                  by_cases hs : r.coeff s = 0
                  · refine ⟨j₁, by omega, hne₁, fun r' hr' hne' => ?_⟩
                    have hlt : r' < s := by
                      by_cases heq : r' = s
                      · subst heq; exact absurd hs hne'
                      · omega
                    exact hle₁ r' hlt hne'
                  · by_cases hcmp : degOf s ≤ degOf j₁
                    · refine ⟨j₁, by omega, hne₁, fun r' hr' hne' => ?_⟩
                      by_cases heq : r' = s
                      · subst heq; exact hcmp
                      · exact hle₁ r' (by omega) hne'
                    · refine ⟨s, Nat.lt_succ_self s, hs, fun r' hr' hne' => ?_⟩
                      by_cases heq : r' = s
                      · subst heq; exact Nat.le_refl _
                      · exact Nat.le_trans (hle₁ r' (by omega) hne') (by omega)
                · have hjs : j = s := by
                    apply Classical.byContradiction; intro hne'
                    exact hprev ⟨j, by omega, hne⟩
                  subst hjs
                  refine ⟨j, Nat.lt_succ_self j, hne, fun r' hr' hne' => ?_⟩
                  have heq : r' = j := by
                    apply Classical.byContradiction; intro hne2
                    exact hprev ⟨r', by omega, hne'⟩
                  subst heq; exact Nat.le_refl _
            rcases hmax (p + 1) hex_nz with ⟨j₀, hj₀, hne₀, hle₀⟩
            let M := degOf j₀
            have hψr_sum : ψ r = sumNat (p + 1) (fun j => ψX.toFun (r.coeff j) * ringPow yImg j) :=
              polyEvalHom_eq_sumNat ψX r yImg (p + 1) hr
            have hcoeffM : (ψ r).coeff M = (ψX.toFun (r.coeff j₀) * ringPow yImg j₀).coeff M := by
              rw [hψr_sum]
              have hsc : ∀ (m : Nat) (w : Nat → Poly (QuotPoly g p)),
                  (sumNat m w).coeff M = sumNat m (fun j => (w j).coeff M) := by
                intro m w; induction m with
                | zero => rfl
                | succ s ihs =>
                  show (sumNat s w + w s).coeff M = sumNat s (fun j => (w j).coeff M) + (w s).coeff M
                  rw [poly_coeff_add, ihs]
              rw [hsc]
              rw [sumNat_congr (v := fun j => if j = j₀ then (ψX.toFun (r.coeff j₀) * ringPow yImg j₀).coeff M else 0) (fun j hj => by
                by_cases hjj₀ : j = j₀
                · subst hjj₀; simp only [↓reduceIte]
                · simp only [hjj₀, ↓reduceIte]
                  by_cases hrj : r.coeff j = 0
                  · rw [hrj, ψX.map_zero, ring_zero_mul]; rfl
                  · have hlt : degOf j < M := by
                      have hle := hle₀ j hj hrj
                      apply Classical.byContradiction; intro hge
                      have heq : degOf j = M := by omega
                      dsimp only [M, degOf] at heq
                      rw [dif_neg hrj, dif_neg hne₀] at heq
                      exact hjj₀ (hdeg_inj j j₀ _ _ hj hj₀ heq)
                    exact (hterm_hasDeg j hrj).2 M hlt)]
              exact sumNat_ite (p + 1) j₀ _ hj₀
            rw [hψr] at hcoeffM
            exact (hterm_hasDeg j₀ hne₀).1 hcoeffM.symm
          rw [hr0, add_zero] at hqr
          exact ⟨q, hqr⟩
        intro a b ⟨q, hq⟩
        have hψab : ψ a * ψ b = 0 := by
          rw [← hψ_mul, hq, hψ_mul, hψ_f₂K, ring_mul_zero]
        rcases poly_mul_eq_zero_field hψab with ha | hb
        · exact Or.inl (hker a ha)
        · exact Or.inr (hker b hb)
    -- `K`-rational maximal ideal `mK = ker(eval2 · u 0)` where `f₂K ∈ mK²`
    let mK : Ideal2 (QuotPoly g p) :=
      { mem := fun h => eval2 h u 0 = 0
        zero_mem := eval2_zero u 0
        add_mem := fun {a b} ha hb => by rw [eval2_add, ha, hb, add_zero]
        mul_mem := fun a {b} hb => by rw [eval2_mul, hb, ring_mul_zero] }
    have hmK_max : IsMaximalIdeal2 mK := poly2_eval_maxIdeal u 0
    have hf₂K_sq : IdealSq mK f₂K := by
      -- Write `f₂K = Y^(p+1) + -(X - u)^p`
      let linX : Poly2 (QuotPoly g p) := poly2X + -poly2C u
      have hlinX_pow : polyPow linX p = polyPow poly2X p + -poly2C (ι.toFun t) := by
        dsimp only [linX]
        rw [polyPow_eq_ringPow, polyPow_eq_ringPow, ringPow_sub_prime hp hchar_poly2K]
        congr 2
        have haux : ∀ n, ringPow (poly2C u) n = poly2C (ringPow u n) := by
          intro n; induction n with
          | zero => rfl
          | succ m ihm => show ringPow (poly2C u) m * poly2C u = poly2C (ringPow u m * u); rw [ihm]; unfold poly2C; rw [← polyC_mul, ← polyC_mul]
        rw [haux p, hu_pow]
      have hf₂K_rewrite : f₂K = polyPow poly2Y (p + 1) + -polyPow linX p := by
        rw [hf₂K_eq, hlinX_pow, ring_neg_add, ring_neg_neg, add_assoc]
      rw [hf₂K_rewrite]
      have hY_mem : mK.mem poly2Y := eval2_Y u 0
      have hlinX_mem : mK.mem linX := by
        show eval2 (poly2X + -poly2C u) u 0 = 0
        rw [eval2_add, eval2_neg, eval2_X, eval2_C, ring_add_neg_cancel]
      have hY_sq : IdealSq mK (polyPow poly2Y (p + 1)) := by
        show IdealSq mK (polyPow poly2Y p * poly2Y)
        apply IdealSq.mul _ hY_mem
        have hYeq : polyPow (poly2Y : Poly2 (QuotPoly g p)) p = polyPow poly2Y (p - 1) * poly2Y :=
          congrArg (polyPow poly2Y) hp_sub
        rw [hYeq]
        exact mK.mul_mem _ hY_mem
      have hX_sq : IdealSq mK (-polyPow linX p) := by
        have hXeq : polyPow linX p = polyPow linX (p - 1) * linX := congrArg (polyPow linX) hp_sub
        rw [hXeq, ← ring_neg_mul]
        apply IdealSq.mul _ hlinX_mem
        apply ideal2_neg_mem
        have hp2 : p - 1 = (p - 2) + 1 := by have := hp.1; omega
        have hXeq2 : polyPow linX (p - 1) = polyPow linX (p - 2) * linX := congrArg (polyPow linX) hp2
        rw [hXeq2]
        exact mK.mul_mem _ hlinX_mem
      exact IdealSq.add hY_sq hX_sq
    have hf₂K_mem : mK.mem f₂K := by
      have h1 : ∀ h, IdealSq mK h → mK.mem h := by
        intro h hh; induction hh with
        | zero => exact mK.zero_mem
        | add _ _ ih₁ ih₂ => exact mK.add_mem ih₁ ih₂
        | mul ha hb => exact mK.mul_mem _ hb
      exact h1 f₂K hf₂K_sq
    exact ⟨⟨m₀, hm₀_max, hm₀_fin, hf₂_reg, hf₂_nsm⟩, hf₂K_int,
      ⟨mK, hmK_max, fun _ => Iff.rfl, hf₂K_mem, fun ⟨_, hnsq⟩ => hnsq hf₂K_sq⟩⟩

/-! ### 7. Part 3: Algebraically Closed vs. Non-Algebraically Closed Fields -/

private theorem part3a_algClosed_rational {k : Type u} [Field k]
    (hk : IsAlgClosedField k) (m : Ideal2 k)
    (hm_max : IsMaximalIdeal2 m) (hm_fin : IsFiniteResPoint m) :
    ∃ pt : k × k, (∀ f : Poly2 k, m.mem f ↔ eval2 f pt.1 pt.2 = 0) ∧
      ∀ pt' : k × k, (∀ f : Poly2 k, m.mem f ↔ eval2 f pt'.1 pt'.2 = 0) → pt' = pt := by
  -- Step 1: find `a : k` with `poly2X + -poly2C a ∈ m`
  have hex_a : ∃ a : k, m.mem (poly2X + -poly2C a) := by
    have hsplit : ∀ (d : Nat) (g : Poly k), 1 ≤ d → HasDeg g d → m.mem (ofPolyX g) →
        ∃ a : k, m.mem (poly2X + -poly2C a) := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro g hd hg_deg hg_mem
        rcases hk g d hd hg_deg with ⟨a, ha⟩
        rcases (poly_eval_eq_zero_iff_dvd g a).mp ha with ⟨q, hq⟩
        have hlin_mon : IsMonicDeg (polyX + -polyC a) 1 :=
          ⟨by show (1 : k) + -(0 : k) = 1; rw [ring_neg_zero, add_zero],
           fun n hn => by
             cases n with
             | zero => omega
             | succ r => cases r with | zero => omega | succ _ => show (0 : k) + -(0 : k) = 0; rw [ring_neg_zero, add_zero]⟩
        have hmul_mem : m.mem (ofPolyX q * (poly2X + -poly2C a)) := by
          have heq : ofPolyX g = ofPolyX q * (poly2X + -poly2C a) := by
            rw [hq]; unfold ofPolyX poly2X poly2C
            rw [polyC_mul, polyC_add, polyC_neg]
          rw [← heq]; exact hg_mem
        rcases isMaximalIdeal2_prime hm_max hmul_mem with hq_mem | hlin_mem
        · have hq_ne : q ≠ 0 := by
            intro h0; rw [h0, ring_zero_mul] at hq; exact hg_deg.1 (by rw [hq]; rfl)
          rcases poly_exists_deg_of_ne_zero hq_ne with ⟨dq, hdq⟩
          have hprod := poly_mul_hasDeg_monic hdq hlin_mon
          rw [← hq] at hprod
          have hdeg_eq : dq + 1 = d := poly_hasDeg_unique ⟨by rw [hprod.1]; exact hdq.1, hprod.2⟩ hg_deg
          by_cases hdq0 : dq = 0
          · subst hdq0
            have hqC := poly_hasDeg_zero_iff_polyC hdq.2
            have hqC' : ofPolyX q = poly2C (q.coeff 0) := congrArg ofPolyX hqC
            have h1 : (1 : Poly2 k) = poly2C (q.coeff 0)⁻¹ * ofPolyX q := by
              rw [hqC']; unfold poly2C
              rw [← polyC_mul, ← polyC_mul, mul_comm, Field.mul_inv_cancel _ hdq.1, polyC_one, polyC_one]
            exact absurd (by rw [h1]; exact m.mul_mem _ hq_mem) hm_max.1
          · exact ih dq (by omega) q (by omega) hdq hq_mem
        · exact ⟨a, hlin_mem⟩
    rcases hm_fin.1 with ⟨d, g, hd, hg_mon, hg_mem⟩
    exact hsplit d g hd ⟨by rw [hg_mon.1]; exact field_one_ne_zero, hg_mon.2⟩ hg_mem
  -- Step 2: find `b : k` with `poly2Y + -poly2C b ∈ m`
  let ofPolyY (h : Poly k) : Poly2 k := polyMap
    { toFun := polyC
      map_zero := polyC_zero
      map_one := polyC_one
      map_add := polyC_add
      map_mul := fun x y => polyC_mul x y } h
  have hofPolyY_mul : ∀ p q : Poly k, ofPolyY (p * q) = ofPolyY p * ofPolyY q := fun p q =>
    polyMap_mul _ p q
  have hofPolyY_lin : ∀ b : k, ofPolyY (polyX + -polyC b) = poly2Y + -poly2C b := fun b => by
    dsimp only [ofPolyY]; rw [polyMap_add, polyMap_neg, polyMap_X, polyMap_C]; rfl
  have hex_b : ∃ b : k, m.mem (poly2Y + -poly2C b) := by
    have hsplit : ∀ (d : Nat) (h : Poly k), 1 ≤ d → HasDeg h d → m.mem (ofPolyY h) →
        ∃ b : k, m.mem (poly2Y + -poly2C b) := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro h hd hh_deg hh_mem
        rcases hk h d hd hh_deg with ⟨b, hb⟩
        rcases (poly_eval_eq_zero_iff_dvd h b).mp hb with ⟨q, hq⟩
        have hlin_mon : IsMonicDeg (polyX + -polyC b) 1 :=
          ⟨by show (1 : k) + -(0 : k) = 1; rw [ring_neg_zero, add_zero],
           fun n hn => by
             cases n with
             | zero => omega
             | succ r => cases r with | zero => omega | succ _ => show (0 : k) + -(0 : k) = 0; rw [ring_neg_zero, add_zero]⟩
        have hmul_mem : m.mem (ofPolyY q * (poly2Y + -poly2C b)) := by
          rw [← hofPolyY_lin b, ← hofPolyY_mul, ← hq]; exact hh_mem
        rcases isMaximalIdeal2_prime hm_max hmul_mem with hq_mem | hlin_mem
        · have hq_ne : q ≠ 0 := by
            intro h0; rw [h0, ring_zero_mul] at hq; exact hh_deg.1 (by rw [hq]; rfl)
          rcases poly_exists_deg_of_ne_zero hq_ne with ⟨dq, hdq⟩
          have hprod := poly_mul_hasDeg_monic hdq hlin_mon
          rw [← hq] at hprod
          have hdeg_eq : dq + 1 = d := poly_hasDeg_unique ⟨by rw [hprod.1]; exact hdq.1, hprod.2⟩ hh_deg
          by_cases hdq0 : dq = 0
          · subst hdq0
            have hqC := poly_hasDeg_zero_iff_polyC hdq.2
            have hqC' : ofPolyY q = poly2C (q.coeff 0) := by
              rw [hqC]; dsimp only [ofPolyY]; exact polyMap_C _ (q.coeff 0)
            have h1 : (1 : Poly2 k) = poly2C (q.coeff 0)⁻¹ * ofPolyY q := by
              rw [hqC']; unfold poly2C
              rw [← polyC_mul, ← polyC_mul, mul_comm, Field.mul_inv_cancel _ hdq.1, polyC_one, polyC_one]
            exact absurd (by rw [h1]; exact m.mul_mem _ hq_mem) hm_max.1
          · exact ih dq (by omega) q (by omega) hdq hq_mem
        · exact ⟨b, hlin_mem⟩
    rcases hm_fin.2 with ⟨d, h, hd, hh_mon, hh_mem⟩
    have hsum_eq : sumNat (d + 1) (fun j => poly2C (h.coeff j) * polyPow poly2Y j) = ofPolyY h := by
      have heq := poly_eq_sumNat_basis h (d + 1) (fun n hn => hh_mon.2 n (by omega))
      let cHom : RingHom' k (Poly k) :=
        { toFun := polyC
          map_zero := polyC_zero
          map_one := polyC_one
          map_add := polyC_add
          map_mul := fun x y => polyC_mul x y }
      let hhom : RingHom' (Poly k) (Poly2 k) := polyMapHom cHom
      have h1 := congrArg hhom.toFun heq
      rw [sumNat_map_hom hhom] at h1
      change sumNat (d + 1) _ = hhom.toFun h
      rw [h1]
      apply sumNat_congr; intro j _
      rw [hhom.map_mul]
      congr 1
      · exact (polyMap_C cHom (h.coeff j)).symm
      · exact ((polyMap_pow cHom (polyX : Poly k) j).trans (by rw [polyMap_X]; rfl)).symm
    rw [hsum_eq] at hh_mem
    exact hsplit d h hd ⟨by rw [hh_mon.1]; exact field_one_ne_zero, hh_mon.2⟩ hh_mem
  rcases hex_a with ⟨a, ha_mem⟩
  rcases hex_b with ⟨b, hb_mem⟩
  -- Step 3: `∀ f, m.mem f ↔ eval2 f a b = 0`
  have hiff : ∀ f : Poly2 k, m.mem f ↔ eval2 f a b = 0 := by
    intro f
    have hlinY_mon : IsMonicDeg (poly2Y + -poly2C b) 1 :=
      ⟨by show (1 : Poly k) + -(0 : Poly k) = 1; rw [ring_neg_zero, add_zero],
       fun n hn => by
         cases n with
         | zero => omega
         | succ r => cases r with | zero => omega | succ _ => show (0 : Poly k) + -(0 : Poly k) = 0; rw [ring_neg_zero, add_zero]⟩
    rcases poly_div_monic f (poly2Y + -poly2C b) 1 hlinY_mon with ⟨q₁, r₁, hf₁, hr₁⟩
    have hr₁C : r₁ = ofPolyX (r₁.coeff 0) := poly_hasDeg_zero_iff_polyC (fun n hn => hr₁ n hn)
    have hlinX_mon : IsMonicDeg (polyX + -polyC a) 1 :=
      ⟨by show (1 : k) + -(0 : k) = 1; rw [ring_neg_zero, add_zero],
       fun n hn => by
         cases n with
         | zero => omega
         | succ r => cases r with | zero => omega | succ _ => show (0 : k) + -(0 : k) = 0; rw [ring_neg_zero, add_zero]⟩
    rcases poly_div_monic (r₁.coeff 0) (polyX + -polyC a) 1 hlinX_mon with ⟨q₂, r₂, hr₂eq, hr₂⟩
    have hr₂C : r₂ = polyC (r₂.coeff 0) := poly_hasDeg_zero_iff_polyC (fun n hn => hr₂ n hn)
    have hf_decomp : f = q₁ * (poly2Y + -poly2C b) + ofPolyX q₂ * (poly2X + -poly2C a) + poly2C (r₂.coeff 0) := by
      rw [hf₁, hr₁C, hr₂eq, hr₂C]
      unfold ofPolyX poly2X poly2C
      rw [polyC_add, polyC_mul, polyC_add, polyC_neg, add_assoc]; rfl
    have hc_eq : r₂.coeff 0 = eval2 f a b := by
      have h1 := congrArg (fun p => eval2 p a b) hf_decomp
      rw [eval2_add, eval2_add, eval2_mul, eval2_mul, eval2_add, eval2_neg, eval2_Y, eval2_C,
          ring_add_neg_cancel, ring_mul_zero, eval2_add, eval2_neg, eval2_X, eval2_C,
          ring_add_neg_cancel, ring_mul_zero, add_zero, zero_add, eval2_C] at h1
      exact h1.symm
    rw [hc_eq] at hf_decomp
    have hrem_mem : m.mem (q₁ * (poly2Y + -poly2C b) + ofPolyX q₂ * (poly2X + -poly2C a)) :=
      m.add_mem (m.mul_mem q₁ hb_mem) (m.mul_mem _ ha_mem)
    constructor
    · intro hf_mem
      apply Classical.byContradiction; intro hev_ne
      have hC_mem : m.mem (poly2C (eval2 f a b)) := by
        have h1 : poly2C (eval2 f a b) = f + -(q₁ * (poly2Y + -poly2C b) + ofPolyX q₂ * (poly2X + -poly2C a)) := by
          have h2 := congrArg (· + -(q₁ * (poly2Y + -poly2C b) + ofPolyX q₂ * (poly2X + -poly2C a))) hf_decomp
          rw [add_comm _ (poly2C (eval2 f a b)), add_assoc, ring_add_neg_cancel, add_zero] at h2
          exact h2.symm
        rw [h1]; exact ideal2_sub_mem hf_mem hrem_mem
      have h1 : (1 : Poly2 k) = poly2C (eval2 f a b)⁻¹ * poly2C (eval2 f a b) := by
        unfold poly2C; rw [← polyC_mul, ← polyC_mul, mul_comm, Field.mul_inv_cancel _ hev_ne, polyC_one, polyC_one]
      exact hm_max.1 (by rw [h1]; exact m.mul_mem _ hC_mem)
    · intro hev0
      rw [hf_decomp, hev0]
      have h0 : poly2C (0 : k) = 0 := by unfold poly2C; rw [polyC_zero, polyC_zero]
      rw [h0, add_zero]; exact hrem_mem
  -- Step 4: uniqueness of `(a, b)`
  refine ⟨(a, b), hiff, ?_⟩
  rintro ⟨a', b'⟩ hiff'
  have ha' : a' = a := by
    have h0 := (hiff' (poly2X + -poly2C a)).mp ha_mem
    rw [eval2_add, eval2_neg, eval2_X, eval2_C] at h0
    have h1 := congrArg (· + a) h0
    rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h1; exact h1
  have hb' : b' = b := by
    have h0 := (hiff' (poly2Y + -poly2C b)).mp hb_mem
    rw [eval2_add, eval2_neg, eval2_Y, eval2_C] at h0
    have h1 := congrArg (· + b) h0
    rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h1; exact h1
  subst ha'; subst hb'; rfl

private theorem part3b_nonAlgClosed_singular_nonrational {k : Type u} [Field k]
    (d : Nat) (g : Poly k) (hd2 : 2 ≤ d) (hg_mon : IsMonicDeg g d) (hg_irred : IsIrredPoly g) :
    ∃ (f₃ : Poly2 k) (m : Ideal2 k),
      IsMaximalIdeal2 m ∧ IsFiniteResPoint m ∧
      (¬ ∃ pt : k × k, ∀ f : Poly2 k, m.mem f ↔ eval2 f pt.1 pt.2 = 0) ∧
      m.mem f₃ ∧ IdealSq m f₃ ∧
      (∀ a b : k, eval2 f₃ a b = 0 →
        eval2 (partialX f₃) a b ≠ 0 ∨ eval2 (partialY f₃) a b ≠ 0) := by
  have hd1 : 1 ≤ d := by omega
  have hg_deg : HasDeg g d := ⟨by rw [hg_mon.1]; exact field_one_ne_zero, hg_mon.2⟩
  -- `g` has no root in `k` (since `g` is irreducible of degree `≥ 2`)
  have hg_no_root : ∀ a : k, polyEval g a ≠ 0 := by
    intro a ha
    rcases (poly_eval_eq_zero_iff_dvd g a).mp ha with ⟨q, hq⟩
    have hlin_mon : IsMonicDeg (polyX + -polyC a) 1 :=
      ⟨by show (1 : k) + -(0 : k) = 1; rw [ring_neg_zero, add_zero],
       fun n hn => by
         cases n with
         | zero => omega
         | succ r => cases r with | zero => omega | succ _ => show (0 : k) + -(0 : k) = 0; rw [ring_neg_zero, add_zero]⟩
    have hlin_deg : HasDeg (polyX + -polyC a) 1 := ⟨by rw [hlin_mon.1]; exact field_one_ne_zero, hlin_mon.2⟩
    rcases hg_irred.2 q (polyX + -polyC a) hq with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hc_ne : c ≠ 0 := by
        intro hc0; rw [hc, hc0, polyC_zero, ring_zero_mul] at hq
        exact hg_deg.1 (by rw [hq]; rfl)
      have hq_deg : HasDeg q 0 := by
        rw [hc]; exact ⟨hc_ne, fun n hn => by cases n with | zero => omega | succ _ => rfl⟩
      have hprod := poly_mul_hasDeg_field hq_deg hlin_deg
      rw [← hq, Nat.zero_add] at hprod
      have heq := poly_hasDeg_unique hprod hg_deg
      omega
    · have h0 : (polyX + -polyC a).coeff 1 = 0 := by rw [hc]; rfl
      exact hlin_deg.1 h0
  let m : Ideal2 k := mkIrredIdeal hg_mon
  have hm_max : IsMaximalIdeal2 m := mkIrredIdeal_isMaximal hd1 hg_mon hg_irred
  have hm_fin : IsFiniteResPoint m := mkIrredIdeal_isFiniteRes hd1 hg_mon
  have hm_nonrat : ¬ ∃ pt : k × k, ∀ f : Poly2 k, m.mem f ↔ eval2 f pt.1 pt.2 = 0 := by
    rintro ⟨⟨a, b⟩, hiff⟩
    have hg_mem : m.mem (ofPolyX g) := by
      show (quotRem hg_mon g).val = 0
      exact (quotRem_zero_iff_dvd hg_mon g).mpr ⟨1, (one_mul g).symm⟩
    have hev := (hiff (ofPolyX g)).mp hg_mem
    rw [eval2_ofPolyX] at hev
    exact hg_no_root a hev
  have hg_mem : m.mem (ofPolyX g) := by
    show (quotRem hg_mon g).val = 0
    exact (quotRem_zero_iff_dvd hg_mon g).mpr ⟨1, (one_mul g).symm⟩
  have hY_mem : m.mem poly2Y := by
    show (quotRem hg_mon (0 : Poly k)).val = 0
    exact (quotRem_zero_iff_dvd hg_mon 0).mpr ⟨0, (ring_zero_mul g).symm⟩
  by_cases h2 : (1 + 1 : k) ≠ 0
  · -- `char(k) ≠ 2`: `f₃ = Y^2 - g(X)^3`
    let f₃ : Poly2 k := polySub (polyPow poly2Y 2) (polyPow (ofPolyX g) 3)
    have hf₃_sq : IdealSq m f₃ := by
      dsimp only [f₃]; rw [polySub_eq]
      have hY2 : IdealSq m (polyPow poly2Y 2) := by
        show IdealSq m ((1 * poly2Y) * poly2Y)
        rw [one_mul]; exact IdealSq.mul hY_mem hY_mem
      have hg3 : IdealSq m (-polyPow (ofPolyX g) 3) := by
        show IdealSq m (-(polyPow (ofPolyX g) 2 * ofPolyX g))
        rw [← ring_neg_mul]
        exact IdealSq.mul (ideal2_neg_mem (by show m.mem ((1 * ofPolyX g) * ofPolyX g); rw [one_mul]; exact m.mul_mem _ hg_mem)) hg_mem
      exact IdealSq.add hY2 hg3
    have hf₃_mem : m.mem f₃ := by
      have h1 : ∀ h, IdealSq m h → m.mem h := by
        intro h hh; induction hh with
        | zero => exact m.zero_mem
        | add _ _ ih₁ ih₂ => exact m.add_mem ih₁ ih₂
        | mul _ hb => exact m.mul_mem _ hb
      exact h1 f₃ hf₃_sq
    refine ⟨f₃, m, hm_max, hm_fin, hm_nonrat, hf₃_mem, hf₃_sq, ?_⟩
    intro a b hev
    right
    have hb_ne : b ≠ 0 := by
      intro hb0
      dsimp only [f₃] at hev
      rw [polySub_eq, eval2_add, eval2_neg, eval2_pow, eval2_pow, eval2_Y, eval2_ofPolyX,
          hb0, ringPow_zero_succ, zero_add] at hev
      have h0 := congrArg (- ·) hev
      rw [ring_neg_neg, ring_neg_zero] at h0
      exact hg_no_root a (field_ringPow_eq_zero h0)
    have hpy : partialY f₃ = poly2C (1 + 1 : k) * poly2Y := by
      dsimp only [f₃]; rw [polySub_eq]
      show polyDeriv (polyPow poly2Y 2 + -polyPow (ofPolyX g) 3) = _
      rw [polyDeriv_add, polyDeriv_neg, polyDeriv_pow, polyDeriv_pow,
          show polyDeriv (ofPolyX g) = 0 from polyDeriv_C _,
          ring_mul_zero, ring_neg_zero, add_zero, show polyDeriv (poly2Y : Poly2 k) = 1 from polyDeriv_X, mul_one]
      show polyC (0 + 1 + 1 : Poly k) * (1 * poly2Y) = poly2C (1 + 1 : k) * poly2Y
      rw [zero_add, one_mul]
      congr 1; unfold poly2C; rw [polyC_add (1 : k) 1, polyC_one, polyC_add (1 : Poly k) 1, polyC_one]
    rw [hpy, eval2_mul, eval2_C, eval2_Y]
    intro h0
    rcases field_mul_eq_zero h0 with h1 | h2'
    · exact h2 h1
    · exact hb_ne h2'
  · -- `char(k) = 2`: `f₃ = Y^3 - g(X)^2`
    have h2eq : (1 + 1 : k) = 0 := by
      apply Classical.byContradiction; exact h2
    let f₃ : Poly2 k := polySub (polyPow poly2Y 3) (polyPow (ofPolyX g) 2)
    have hf₃_sq : IdealSq m f₃ := by
      dsimp only [f₃]; rw [polySub_eq]
      have hY3 : IdealSq m (polyPow poly2Y 3) := by
        show IdealSq m (polyPow poly2Y 2 * poly2Y)
        exact IdealSq.mul (by show m.mem ((1 * poly2Y) * poly2Y); rw [one_mul]; exact m.mul_mem _ hY_mem) hY_mem
      have hg2 : IdealSq m (-polyPow (ofPolyX g) 2) := by
        show IdealSq m (-((1 * ofPolyX g) * ofPolyX g))
        rw [one_mul, ← ring_neg_mul]
        exact IdealSq.mul (ideal2_neg_mem hg_mem) hg_mem
      exact IdealSq.add hY3 hg2
    have hf₃_mem : m.mem f₃ := by
      have h1 : ∀ h, IdealSq m h → m.mem h := by
        intro h hh; induction hh with
        | zero => exact m.zero_mem
        | add _ _ ih₁ ih₂ => exact m.add_mem ih₁ ih₂
        | mul _ hb => exact m.mul_mem _ hb
      exact h1 f₃ hf₃_sq
    refine ⟨f₃, m, hm_max, hm_fin, hm_nonrat, hf₃_mem, hf₃_sq, ?_⟩
    intro a b hev
    right
    have hb_ne : b ≠ 0 := by
      intro hb0
      dsimp only [f₃] at hev
      rw [polySub_eq, eval2_add, eval2_neg, eval2_pow, eval2_pow, eval2_Y, eval2_ofPolyX,
          hb0, ringPow_zero_succ, zero_add] at hev
      have h0 := congrArg (- ·) hev
      rw [ring_neg_neg, ring_neg_zero] at h0
      exact hg_no_root a (field_ringPow_eq_zero h0)
    have hpy : partialY f₃ = polyPow poly2Y 2 := by
      dsimp only [f₃]; rw [polySub_eq]
      show polyDeriv (polyPow poly2Y 3 + -polyPow (ofPolyX g) 2) = _
      rw [polyDeriv_add, polyDeriv_neg, polyDeriv_pow, polyDeriv_pow,
          show polyDeriv (ofPolyX g) = 0 from polyDeriv_C _,
          ring_mul_zero, ring_neg_zero, add_zero, show polyDeriv (poly2Y : Poly2 k) = 1 from polyDeriv_X, mul_one]
      have h3 : polyC (natCastRing (R := Poly k) 3) = 1 := by
        have h3k : natCastRing (R := k) 3 = 1 := by
          show ((0 + 1 : k) + 1) + 1 = 1
          rw [zero_add, h2eq, zero_add]
        rw [← polyC_natCastRing 3, h3k, polyC_one, polyC_one]
      rw [h3, one_mul]
    rw [hpy, eval2_pow, eval2_Y]
    intro h0
    exact hb_ne (field_ringPow_eq_zero h0)

/-! ### 8. Main Solution Theorem (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_242059.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ hk f m hm_max hm_fin
    exact part1_perfect_regular_iff_smooth hk f m hm_max hm_fin
  · intro k _ p hp hchar t ht
    exact part2_imperfect_pathologies hp hchar t ht
  · intro k _ hk m hm_max hm_fin
    exact part3a_algClosed_rational hk m hm_max hm_fin
  · intro k _ d g hd2 hg_mon hg_irred
    exact part3b_nonAlgClosed_singular_nonrational d g hd2 hg_mon hg_irred
