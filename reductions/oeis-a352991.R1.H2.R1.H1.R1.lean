import OMAReductions.R_oeis_a352991_R1_H2_R1

/-!
# OEIS A352991, step H1 of R1.H2.R1 (cubes): a filter modulo Q = 7 * 13 * 19 * 37 * 52579 * 333667

Q = 1122334455667789 divides 10^18 - 1, and 3 divides q - 1 for each of its six prime factors q.
N is the rotation by r of 123...m (r < m), C n = 123...n, L n = its number of digits and d = the
number of digits of n. Since 10^18 = 1 modulo Q, a block of numbers with d digits multiplies the
running value by 10^d, which depends only on d mod 18. Inside a block, C n is a fixed quadratic
function of n (tables T by d mod 18) plus a term G * 10^(L n). Since L n = d (n + 1) - (10^d - 1)/9
and the repunit (10^d - 1)/9 is odd and equal to d modulo 9, L n mod 18 = (d (n + 9) + 9) mod 18.
From block to block the factor G moves by a step that repeats with period 18 in d (table D and the
constant 1098412907586932). Proved here, for every n: C n mod Q is the closed form F n below (fitted by
computer, checked here for every n by induction). With A = the concatenation of r+1, ..., m:
N = C r + 10^(L r) A and C m = A + 10^(L m - L r) C r, so N = F r + w r F m - w m F r mod Q, where
w n = 10^(L n mod 18). A cube is a cube modulo each prime factor of Q, and only 1/3 of the units
modulo each of them are cubes. The step adds this condition (both hypotheses keep every condition
of the parent step), split into no rotation and proper rotations.
By computer (the tail condition tested on the last 40 digits): with no rotation, for m up to one
million, 256015 values of m pass the parent conditions and 196 pass the new one (first 352, 5381,
8521, 9179); for proper rotations with m up to 3000, 1155487 cases pass the parent conditions and
2724 pass the new one (about 0.24 percent).
-/

namespace OMA.R_oeis_a352991_R1_H2_R1_H1_R1

open OMA.S_oeis_a352991

/-- Cubes, no rotation. -/
def H1 : Prop :=
  let d := fun n : ℕ => (Nat.digits 10 n).length
  let T : List ℕ := [561167227833895, 0, 0, 0, 124703828407532, 1011486608194427, 0, 11336711673412, 714327347664082, 364000364000364, 986001319668320, 209555431777988, 0, 1077997811004445, 815004115007416, 0, 239306545702943, 464372917827183, 561333894667228, 1122001122334456, 1122223344445567, 0, 609937546964574, 311805928313517, 0, 1099661133331067, 714670781330749, 841751091750842, 841750591750842, 420875295875421, 0, 22673322336723, 714670781330749, 0, 512396908703216, 311805928313517, 561333894667228, 1122334455334456, 1122223344445567, 0, 883027909964847, 464372917827183, 0, 44336644663345, 815004115007416, 364000364000364, 530666863666531, 209555431777988, 0, 1110997743994378, 714327347664082, 0, 997630627260258, 1011486608194427]
  let D : List ℕ := [1122334332210999, 110847847473362, 361628628813272, 1058440172769221, 537331244120108, 185790046930784, 36165248365769, 15455862183376, 890683823937434, 400444342831117, 558828819886572, 701883613679887, 637582713952504, 1103116327526625, 730442871099174, 793220738988423, 235678439762616, 86927254392505]
  let w := fun n : ℕ => 10 ^ ((d n * (n + 9) + 9) % 18)
  let F := fun n : ℕ => T.getD (3 * (d n % 18)) 0 * (n * (n + 1)) + T.getD (3 * (d n % 18) + 1) 0 * n +
    T.getD (3 * (d n % 18) + 2) 0 + (D.getD (d n % 18) 0 + 1098412907586932 * (d n / 18)) * w n
  ∀ m r x b : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ 3 % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    r = 0 → (∃ c : ℕ, c ^ 3 % 1122334455667789 = F m % 1122334455667789) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ 3

/-- Cubes, proper rotations. -/
def H2 : Prop :=
  let d := fun n : ℕ => (Nat.digits 10 n).length
  let T : List ℕ := [561167227833895, 0, 0, 0, 124703828407532, 1011486608194427, 0, 11336711673412, 714327347664082, 364000364000364, 986001319668320, 209555431777988, 0, 1077997811004445, 815004115007416, 0, 239306545702943, 464372917827183, 561333894667228, 1122001122334456, 1122223344445567, 0, 609937546964574, 311805928313517, 0, 1099661133331067, 714670781330749, 841751091750842, 841750591750842, 420875295875421, 0, 22673322336723, 714670781330749, 0, 512396908703216, 311805928313517, 561333894667228, 1122334455334456, 1122223344445567, 0, 883027909964847, 464372917827183, 0, 44336644663345, 815004115007416, 364000364000364, 530666863666531, 209555431777988, 0, 1110997743994378, 714327347664082, 0, 997630627260258, 1011486608194427]
  let D : List ℕ := [1122334332210999, 110847847473362, 361628628813272, 1058440172769221, 537331244120108, 185790046930784, 36165248365769, 15455862183376, 890683823937434, 400444342831117, 558828819886572, 701883613679887, 637582713952504, 1103116327526625, 730442871099174, 793220738988423, 235678439762616, 86927254392505]
  let w := fun n : ℕ => 10 ^ ((d n * (n + 9) + 9) % 18)
  let F := fun n : ℕ => T.getD (3 * (d n % 18)) 0 * (n * (n + 1)) + T.getD (3 * (d n % 18) + 1) 0 * n +
    T.getD (3 * (d n % 18) + 2) 0 + (D.getD (d n % 18) 0 + 1098412907586932 * (d n / 18)) * w n
  ∀ m r x b : ℕ, 2 ≤ m → r < m → x = (if r = 0 then m else r) →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ 3 % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    1 ≤ r → (∃ c : ℕ, c ^ 3 % 1122334455667789 = (F r + w r * F m + 1122334455667788 * w m * F r) % 1122334455667789) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ 3

lemma C_succ (n : ℕ) : concat (List.range' 1 (n + 1)) =
    (n + 1) + 10 ^ (Nat.digits 10 (n + 1)).length * concat (List.range' 1 n) := by
  rw [OMA.R_oeis_a352991_R1.range'_snoc, OMA.R_oeis_a352991_R1.concat_snoc]

lemma L_succ (n : ℕ) : ((List.range' 1 (n + 1)).reverse.flatMap (Nat.digits 10)).length =
    ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length + (Nat.digits 10 (n + 1)).length := by
  rw [OMA.R_oeis_a352991_R1.range'_snoc]
  simp [List.reverse_append]
  omega

lemma len_step (n : ℕ) (hn : 1 ≤ n) :
    (Nat.digits 10 (n + 1)).length = (Nat.digits 10 n).length ∨
      (n + 1 = 10 ^ (Nat.digits 10 n).length ∧
        (Nat.digits 10 (n + 1)).length = (Nat.digits 10 n).length + 1) := by
  have h1 : n < 10 ^ (Nat.digits 10 n).length := Nat.lt_base_pow_length_digits (by norm_num)
  have hmono : (Nat.digits 10 n).length ≤ (Nat.digits 10 (n + 1)).length :=
    Nat.le_length_digits_le 10 n (n + 1) (by omega)
  rcases Nat.lt_or_ge (n + 1) (10 ^ (Nat.digits 10 n).length) with h | h
  · left
    have := (Nat.digits_length_le_iff (by norm_num) (n + 1)).2 h
    omega
  · right
    have he : n + 1 = 10 ^ (Nat.digits 10 n).length := by omega
    refine ⟨he, ?_⟩
    have a := (Nat.digits_length_le_iff (by norm_num) (n + 1)).2
      (show n + 1 < 10 ^ ((Nat.digits 10 n).length + 1) by rw [pow_succ]; omega)
    have b := (Nat.lt_digits_length_iff (by norm_num) (n + 1)).2
      (show 10 ^ (Nat.digits 10 n).length ≤ n + 1 by omega)
    omega

/-- A positive power of 10 is 10 modulo 18. -/
lemma pow18 (e : ℕ) : 10 ^ (e + 1) % 18 = 10 := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]

/-- At the end of a block, n + 1 is a power of 10 with a positive exponent. -/
lemma end18 (n : ℕ) (hn : 1 ≤ n) (e1 : n + 1 = 10 ^ (Nat.digits 10 n).length) :
    (n + 1) % 18 = 10 := by
  have h1 : n < 10 ^ (Nat.digits 10 n).length := Nat.lt_base_pow_length_digits (by norm_num)
  rw [e1]
  rcases hd : (Nat.digits 10 n).length with _ | e
  · rw [hd] at h1
    simp at h1
    omega
  · exact pow18 e

/-- 10^k modulo Q has period 18. -/
lemma pow_mod18 (L : ℕ) : 10 ^ L ≡ 10 ^ (L % 18) [MOD 1122334455667789] := by
  conv_lhs => rw [← Nat.div_add_mod L 18, pow_add, pow_mul]
  have h : (10 ^ 18) ^ (L / 18) ≡ 1 [MOD 1122334455667789] := by
    have := (show 10 ^ 18 ≡ 1 [MOD 1122334455667789] by decide).pow (L / 18)
    simpa using this
  simpa using h.mul_right (10 ^ (L % 18))

lemma pR (k : ℕ) : 10 ^ k % 1122334455667789 = 10 ^ (k % 18) % 1122334455667789 := pow_mod18 k

lemma z18 (a : ℕ) : (10 : ZMod 1122334455667789) ^ a = 10 ^ (a % 18) := by
  have h : (10 : ZMod 1122334455667789) ^ 18 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' (10 ^ 18) 1 1122334455667789).2 (by norm_num)
    push_cast at this
    exact this
  conv_lhs => rw [← Nat.div_add_mod a 18, pow_add, pow_mul, h, one_pow, one_mul]

lemma castR {a b : ℕ} (h : a % 1122334455667789 = b % 1122334455667789) : (a : ZMod 1122334455667789) = b :=
  (ZMod.natCast_eq_natCast_iff' a b 1122334455667789).2 h

lemma uncastR {a b : ℕ} (h : (a : ZMod 1122334455667789) = b) : a % 1122334455667789 = b % 1122334455667789 :=
  (ZMod.natCast_eq_natCast_iff' a b 1122334455667789).1 h

/-- One step inside a block of numbers with d digits. -/
lemma sameR (n C d G X X' k a b c : ℕ) (hk : 10 ^ d % 1122334455667789 = k % 1122334455667789)
    (hX : X' % 18 = (X + d) % 18)
    (h1 : k * a % 1122334455667789 = a % 1122334455667789)
    (h2 : (k * b + 1) % 1122334455667789 = (2 * a + b) % 1122334455667789)
    (h3 : (k * c + 1) % 1122334455667789 = (2 * a + b + c) % 1122334455667789)
    (ih : C % 1122334455667789 = (a * (n * (n + 1)) + b * n + c + G * 10 ^ (X % 18)) % 1122334455667789) :
    (n + 1 + 10 ^ d * C) % 1122334455667789 =
      (a * ((n + 1) * (n + 1 + 1)) + b * (n + 1) + c + G * 10 ^ (X' % 18)) % 1122334455667789 := by
  apply uncastR
  have hk' := castR hk
  have h1' := castR h1
  have h2' := castR h2
  have h3' := castR h3
  have ih' := castR ih
  push_cast at hk' h1' h2' h3' ih' ⊢
  have eV : (10 : ZMod 1122334455667789) ^ (X' % 18) = 10 ^ (X % 18) * 10 ^ d := by
    rw [hX, ← z18, pow_add, z18 X]
  rw [eV, ih']
  linear_combination ((a : ZMod 1122334455667789) * (n * (n + 1)) + b * n + c) * hk' +
    ((n : ZMod 1122334455667789) * (n + 1)) * h1' + (n : ZMod 1122334455667789) * h2' + h3'

/-- The step from the last number with d digits to the first with d + 1 digits. -/
lemma growR (n C d j κ Dd Dd' G G' X X' x kn a b c a' b' c' : ℕ)
    (hn : n + 1 = 10 ^ d) (hkn : n % 1122334455667789 = kn % 1122334455667789) (hx : X % 18 = x)
    (hX : X' % 18 = (X + d + 1) % 18) (hG : G = Dd + κ * j) (hG' : G' = Dd' + κ * j)
    (g : (kn + 1 + 10 * (kn + 1) * (a * (kn * (kn + 1)) + b * kn + c + Dd * 10 ^ x)) % 1122334455667789 =
      (a' * ((kn + 1) * (kn + 1 + 1)) + b' * (kn + 1) + c' + Dd' * (10 ^ x * ((kn + 1) * 10))) %
        1122334455667789)
    (ih : C % 1122334455667789 = (a * (n * (n + 1)) + b * n + c + G * 10 ^ (X % 18)) % 1122334455667789) :
    (n + 1 + 10 ^ (d + 1) * C) % 1122334455667789 =
      (a' * ((n + 1) * (n + 1 + 1)) + b' * (n + 1) + c' + G' * 10 ^ (X' % 18)) % 1122334455667789 := by
  apply uncastR
  subst hG hG'
  have hn' := congrArg (Nat.cast : ℕ → ZMod 1122334455667789) hn
  have hkn' := castR hkn
  have g' := castR g
  have ih' := castR ih
  push_cast at hn' hkn' g' ih' ⊢
  rw [hx] at ih'
  have eV : (10 : ZMod 1122334455667789) ^ (X' % 18) = 10 ^ x * ((n : ZMod 1122334455667789) + 1) * 10 := by
    rw [hX, ← z18, pow_succ, pow_add, z18 X, hx, ← hn']
  rw [eV, pow_succ, ← hn', ih', hkn']
  linear_combination g'

/-- The table facts for a step inside a block. -/
lemma tabS (T : List ℕ) (hT : T = [561167227833895, 0, 0, 0, 124703828407532, 1011486608194427, 0, 11336711673412, 714327347664082, 364000364000364, 986001319668320, 209555431777988, 0, 1077997811004445, 815004115007416, 0, 239306545702943, 464372917827183, 561333894667228, 1122001122334456, 1122223344445567, 0, 609937546964574, 311805928313517, 0, 1099661133331067, 714670781330749, 841751091750842, 841750591750842, 420875295875421, 0, 22673322336723, 714670781330749, 0, 512396908703216, 311805928313517, 561333894667228, 1122334455334456, 1122223344445567, 0, 883027909964847, 464372917827183, 0, 44336644663345, 815004115007416, 364000364000364, 530666863666531, 209555431777988, 0, 1110997743994378, 714327347664082, 0, 997630627260258, 1011486608194427]) :
    ∀ R < 18, 10 ^ R * T.getD (3 * R) 0 % 1122334455667789 = T.getD (3 * R) 0 % 1122334455667789 ∧
      (10 ^ R * T.getD (3 * R + 1) 0 + 1) % 1122334455667789 =
        (2 * T.getD (3 * R) 0 + T.getD (3 * R + 1) 0) % 1122334455667789 ∧
      (10 ^ R * T.getD (3 * R + 2) 0 + 1) % 1122334455667789 =
        (2 * T.getD (3 * R) 0 + T.getD (3 * R + 1) 0 + T.getD (3 * R + 2) 0) % 1122334455667789 := by
  subst hT
  decide

/-- The table facts for the step to a new block. -/
lemma tabG (T D : List ℕ) (hT : T = [561167227833895, 0, 0, 0, 124703828407532, 1011486608194427, 0, 11336711673412, 714327347664082, 364000364000364, 986001319668320, 209555431777988, 0, 1077997811004445, 815004115007416, 0, 239306545702943, 464372917827183, 561333894667228, 1122001122334456, 1122223344445567, 0, 609937546964574, 311805928313517, 0, 1099661133331067, 714670781330749, 841751091750842, 841750591750842, 420875295875421, 0, 22673322336723, 714670781330749, 0, 512396908703216, 311805928313517, 561333894667228, 1122334455334456, 1122223344445567, 0, 883027909964847, 464372917827183, 0, 44336644663345, 815004115007416, 364000364000364, 530666863666531, 209555431777988, 0, 1110997743994378, 714327347664082, 0, 997630627260258, 1011486608194427]) (hD : D = [1122334332210999, 110847847473362, 361628628813272, 1058440172769221, 537331244120108, 185790046930784, 36165248365769, 15455862183376, 890683823937434, 400444342831117, 558828819886572, 701883613679887, 637582713952504, 1103116327526625, 730442871099174, 793220738988423, 235678439762616, 86927254392505]) :
    ∀ R < 18,
      ((10 ^ R + 1122334455667788) % 1122334455667789 + 1 + 10 * ((10 ^ R + 1122334455667788) % 1122334455667789 + 1) *
        (T.getD (3 * R) 0 * ((10 ^ R + 1122334455667788) % 1122334455667789 *
          ((10 ^ R + 1122334455667788) % 1122334455667789 + 1)) +
          T.getD (3 * R + 1) 0 * ((10 ^ R + 1122334455667788) % 1122334455667789) + T.getD (3 * R + 2) 0 +
          D.getD R 0 * 10 ^ 9)) % 1122334455667789 =
      (T.getD (3 * ((R + 1) % 18)) 0 * (((10 ^ R + 1122334455667788) % 1122334455667789 + 1) *
          ((10 ^ R + 1122334455667788) % 1122334455667789 + 1 + 1)) +
        T.getD (3 * ((R + 1) % 18) + 1) 0 * ((10 ^ R + 1122334455667788) % 1122334455667789 + 1) +
        T.getD (3 * ((R + 1) % 18) + 2) 0 +
        (D.getD ((R + 1) % 18) 0 + 1098412907586932 * ((R + 1) / 18)) *
          (10 ^ 9 * (((10 ^ R + 1122334455667788) % 1122334455667789 + 1) * 10))) % 1122334455667789 := by
  subst hT hD
  decide

/-- The exponent moves by d + 1 at the step to a new block. -/
lemma expoStep (n d : ℕ) (h0 : (n + 1) % 18 = 10) :
    ((d + 1) * (n + 1 + 9) + 9) % 18 = (d * (n + 9) + 9 + d + 1) % 18 := by
  rw [show (d + 1) * (n + 1 + 9) = d * (n + 9) + d + (n + 1) + 9 by ring]
  generalize d * (n + 9) = M
  omega

lemma l18 (n : ℕ) (hn : 1 ≤ n) :
    ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length % 18 =
      ((Nat.digits 10 n).length * (n + 9) + 9) % 18 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [L_succ]
    generalize ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length = L at ih ⊢
    rcases len_step n hn with e | ⟨e1, e2⟩
    · rw [e]
      generalize (Nat.digits 10 n).length = d at ih ⊢
      rw [show d * (n + 1 + 9) = d * (n + 9) + d by ring]
      generalize d * (n + 9) = M at ih ⊢
      omega
    · rw [e2]
      have h0 := end18 n hn e1
      generalize (Nat.digits 10 n).length = d at ih e1 e2 h0 ⊢
      rw [expoStep n d h0]
      generalize d * (n + 9) = M at ih ⊢
      omega

lemma c18 (T D : List ℕ) (hT : T = [561167227833895, 0, 0, 0, 124703828407532, 1011486608194427, 0, 11336711673412, 714327347664082, 364000364000364, 986001319668320, 209555431777988, 0, 1077997811004445, 815004115007416, 0, 239306545702943, 464372917827183, 561333894667228, 1122001122334456, 1122223344445567, 0, 609937546964574, 311805928313517, 0, 1099661133331067, 714670781330749, 841751091750842, 841750591750842, 420875295875421, 0, 22673322336723, 714670781330749, 0, 512396908703216, 311805928313517, 561333894667228, 1122334455334456, 1122223344445567, 0, 883027909964847, 464372917827183, 0, 44336644663345, 815004115007416, 364000364000364, 530666863666531, 209555431777988, 0, 1110997743994378, 714327347664082, 0, 997630627260258, 1011486608194427]) (hD : D = [1122334332210999, 110847847473362, 361628628813272, 1058440172769221, 537331244120108, 185790046930784, 36165248365769, 15455862183376, 890683823937434, 400444342831117, 558828819886572, 701883613679887, 637582713952504, 1103116327526625, 730442871099174, 793220738988423, 235678439762616, 86927254392505]) (n : ℕ) (hn : 1 ≤ n) :
    concat (List.range' 1 n) % 1122334455667789 =
      (T.getD (3 * ((Nat.digits 10 n).length % 18)) 0 * (n * (n + 1)) +
        T.getD (3 * ((Nat.digits 10 n).length % 18) + 1) 0 * n +
        T.getD (3 * ((Nat.digits 10 n).length % 18) + 2) 0 +
        (D.getD ((Nat.digits 10 n).length % 18) 0 + 1098412907586932 * ((Nat.digits 10 n).length / 18)) *
          10 ^ (((Nat.digits 10 n).length * (n + 9) + 9) % 18)) % 1122334455667789 := by
  induction n, hn using Nat.le_induction with
  | base => subst hT hD; simp [concat]
  | succ n hn ih =>
    rw [C_succ]
    generalize concat (List.range' 1 n) = C at ih ⊢
    rcases len_step n hn with e | ⟨e1, e2⟩
    · rw [e]
      generalize (Nat.digits 10 n).length = d at ih ⊢
      obtain ⟨t1, t2, t3⟩ := tabS T hT (d % 18) (Nat.mod_lt _ (by norm_num))
      exact sameR n C d _ _ _ (10 ^ (d % 18)) _ _ _ (pR d)
        (by rw [show d * (n + 1 + 9) = d * (n + 9) + d by ring]; omega) t1 t2 t3 ih
    · rw [e2]
      have h0 := end18 n hn e1
      have hp := pR (Nat.digits 10 n).length
      rw [← e1] at hp
      generalize hd : (Nat.digits 10 n).length = d at ih e1 e2 h0 hp ⊢
      obtain g := tabG T D hT hD (d % 18) (Nat.mod_lt _ (by norm_num))
      rw [show (d + 1) % 18 = (d % 18 + 1) % 18 by omega]
      have hkn : n % 1122334455667789 = (10 ^ (d % 18) + 1122334455667788) % 1122334455667789 % 1122334455667789 := by
        have hpos : 1 ≤ 10 ^ (d % 18) := Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.mod_mod]
        generalize 10 ^ (d % 18) = t at hp hpos ⊢
        omega
      have hx : (d * (n + 9) + 9) % 18 = 9 := by
        have hM : d * (n + 9) % 18 = d % 18 * ((n + 9) % 18) % 18 := Nat.mul_mod _ _ _
        rw [show (n + 9) % 18 = 0 by omega] at hM
        generalize d * (n + 9) = M at hM ⊢
        omega
      exact growR n C d (d / 18) 1098412907586932 _ _ _ _ _ _ _ _ _ _ _ _ _ _ e1 hkn hx
        (expoStep n d h0) rfl (by omega) g ih

/-- The closed form of 123...n modulo Q, and its length modulo 18. -/
lemma closed18 (T D : List ℕ) (hT : T = [561167227833895, 0, 0, 0, 124703828407532, 1011486608194427, 0, 11336711673412, 714327347664082, 364000364000364, 986001319668320, 209555431777988, 0, 1077997811004445, 815004115007416, 0, 239306545702943, 464372917827183, 561333894667228, 1122001122334456, 1122223344445567, 0, 609937546964574, 311805928313517, 0, 1099661133331067, 714670781330749, 841751091750842, 841750591750842, 420875295875421, 0, 22673322336723, 714670781330749, 0, 512396908703216, 311805928313517, 561333894667228, 1122334455334456, 1122223344445567, 0, 883027909964847, 464372917827183, 0, 44336644663345, 815004115007416, 364000364000364, 530666863666531, 209555431777988, 0, 1110997743994378, 714327347664082, 0, 997630627260258, 1011486608194427]) (hD : D = [1122334332210999, 110847847473362, 361628628813272, 1058440172769221, 537331244120108, 185790046930784, 36165248365769, 15455862183376, 890683823937434, 400444342831117, 558828819886572, 701883613679887, 637582713952504, 1103116327526625, 730442871099174, 793220738988423, 235678439762616, 86927254392505]) (n : ℕ) (hn : 1 ≤ n) :
    concat (List.range' 1 n) % 1122334455667789 =
      (T.getD (3 * ((Nat.digits 10 n).length % 18)) 0 * (n * (n + 1)) +
        T.getD (3 * ((Nat.digits 10 n).length % 18) + 1) 0 * n +
        T.getD (3 * ((Nat.digits 10 n).length % 18) + 2) 0 +
        (D.getD ((Nat.digits 10 n).length % 18) 0 + 1098412907586932 * ((Nat.digits 10 n).length / 18)) *
          10 ^ (((Nat.digits 10 n).length * (n + 9) + 9) % 18)) % 1122334455667789 ∧
    ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length % 18 =
      ((Nat.digits 10 n).length * (n + 9) + 9) % 18 :=
  ⟨c18 T D hT hD n hn, l18 n hn⟩

lemma concat_append (l L : List ℕ) :
    concat (l ++ L) = concat L + 10 ^ (L.reverse.flatMap (Nat.digits 10)).length * concat l := by
  simp [concat, List.reverse_append, Nat.ofDigits_append]

lemma len_append (l L : List ℕ) :
    ((l ++ L).reverse.flatMap (Nat.digits 10)).length =
      (l.reverse.flatMap (Nat.digits 10)).length + (L.reverse.flatMap (Nat.digits 10)).length := by
  simp [List.reverse_append]
  omega

lemma rot_split (m r : ℕ) (hr : r ≤ m) :
    (List.range' 1 m).rotate r = List.range' (1 + r) (m - r) ++ List.range' 1 r ∧
      List.range' 1 m = List.range' 1 r ++ List.range' (1 + r) (m - r) := by
  have e : List.range' 1 m = List.range' 1 r ++ List.range' (1 + r) (m - r) := by
    have h := List.range'_append (s := 1) (m := r) (n := m - r) (step := 1)
    rw [one_mul, show r + (m - r) = m by omega] at h
    exact h.symm
  refine ⟨?_, e⟩
  have h := List.rotate_append_length_eq (List.range' 1 r) (List.range' (1 + r) (m - r))
  rw [List.length_range'] at h
  rw [e, h]

/-- A rotation modulo Q: N + 10^(L m) C r = C r + 10^(L r) C m. -/
lemma rot18 (m r : ℕ) (hr : r ≤ m) :
    concat ((List.range' 1 m).rotate r) +
        10 ^ (((List.range' 1 m).reverse.flatMap (Nat.digits 10)).length % 18) *
          concat (List.range' 1 r) ≡
      concat (List.range' 1 r) +
        10 ^ (((List.range' 1 r).reverse.flatMap (Nat.digits 10)).length % 18) *
          concat (List.range' 1 m) [MOD 1122334455667789] := by
  obtain ⟨e1, e2⟩ := rot_split m r hr
  rw [e1, e2, concat_append, concat_append, len_append]
  generalize concat (List.range' 1 r) = Cr
  generalize concat (List.range' (1 + r) (m - r)) = A
  generalize ((List.range' 1 r).reverse.flatMap (Nat.digits 10)).length = Lr
  generalize ((List.range' (1 + r) (m - r)).reverse.flatMap (Nat.digits 10)).length = LA
  have h1 := (pow_mod18 (Lr + LA)).symm.mul_right Cr
  have h2 := (pow_mod18 Lr).symm.mul_right (A + 10 ^ LA * Cr)
  have h3 : Cr + 10 ^ Lr * A + 10 ^ (Lr + LA) * Cr = Cr + 10 ^ Lr * (A + 10 ^ LA * Cr) := by ring
  calc Cr + 10 ^ Lr * A + 10 ^ ((Lr + LA) % 18) * Cr
      ≡ Cr + 10 ^ Lr * A + 10 ^ (Lr + LA) * Cr [MOD 1122334455667789] := h1.add_left _
    _ = Cr + 10 ^ Lr * (A + 10 ^ LA * Cr) := h3
    _ ≡ Cr + 10 ^ (Lr % 18) * (A + 10 ^ LA * Cr) [MOD 1122334455667789] := (h2.symm).add_left _

/-- Any rotation modulo Q, from the closed form F of 123...n:
N = F r + w r F m - w m F r, for 1 ≤ r < m, where w n = 10^(L n mod 18). -/
lemma N18 (F : ℕ → ℕ)
    (hF : ∀ n, 1 ≤ n → concat (List.range' 1 n) % 1122334455667789 = F n % 1122334455667789 ∧
      ((List.range' 1 n).reverse.flatMap (Nat.digits 10)).length % 18 =
        ((Nat.digits 10 n).length * (n + 9) + 9) % 18)
    (m r : ℕ) (hr : r < m) (h0 : 1 ≤ r) :
    concat ((List.range' 1 m).rotate r) % 1122334455667789 =
      (F r + 10 ^ (((Nat.digits 10 r).length * (r + 9) + 9) % 18) * F m +
        1122334455667788 * 10 ^ (((Nat.digits 10 m).length * (m + 9) + 9) % 18) * F r) % 1122334455667789 := by
  have hrot := rot18 m r hr.le
  obtain ⟨a1, a2⟩ := hF m (by omega)
  obtain ⟨b1, b2⟩ := hF r h0
  rw [← a2, ← b2]
  generalize 10 ^ (((List.range' 1 m).reverse.flatMap (Nat.digits 10)).length % 18) = wm at hrot ⊢
  generalize 10 ^ (((List.range' 1 r).reverse.flatMap (Nat.digits 10)).length % 18) = wr at hrot ⊢
  generalize concat ((List.range' 1 m).rotate r) = N at hrot ⊢
  generalize concat (List.range' 1 m) = Cm at hrot a1
  generalize concat (List.range' 1 r) = Cr at hrot b1
  have hm : Cm ≡ F m [MOD 1122334455667789] := a1
  have hr' : Cr ≡ F r [MOD 1122334455667789] := b1
  have k1 : N + wm * Cr + 1122334455667788 * wm * Cr ≡ Cr + wr * Cm + 1122334455667788 * wm * Cr
      [MOD 1122334455667789] := hrot.add_right _
  have k2 : N + wm * Cr + 1122334455667788 * wm * Cr = N + 1122334455667789 * (wm * Cr) := by ring
  rw [k2] at k1
  have k3 : N ≡ Cr + wr * Cm + 1122334455667788 * wm * Cr [MOD 1122334455667789] := by
    have : N + 1122334455667789 * (wm * Cr) ≡ N [MOD 1122334455667789] := by
      simp [Nat.ModEq, Nat.add_mul_mod_self_left]
    exact this.symm.trans k1
  have k4 : Cr + wr * Cm + 1122334455667788 * wm * Cr ≡
      F r + wr * F m + 1122334455667788 * wm * F r [MOD 1122334455667789] :=
    (hr'.add (hm.mul_left wr)).add (hr'.mul_left (1122334455667788 * wm))
  exact k3.trans k4

theorem main : H1 → H2 → OMA.R_oeis_a352991_R1_H2_R1.H1 := by
  intro h1 h2 m r x b hm hr hx h9 hA hB hC hT hN
  by_cases h0 : r = 0
  · refine h1 m r x b hm hr hx h9 hA hB hC hT h0 ⟨b, ?_⟩ hN
    subst h0
    rw [← hN, List.rotate_zero]
    exact (closed18 _ _ rfl rfl m (by omega)).1
  · refine h2 m r x b hm hr hx h9 hA hB hC hT (by omega) ⟨b, ?_⟩ hN
    rw [← hN]
    exact N18 _ (fun n hn => closed18 _ _ rfl rfl n hn) m r hr (by omega)

end OMA.R_oeis_a352991_R1_H2_R1_H1_R1
