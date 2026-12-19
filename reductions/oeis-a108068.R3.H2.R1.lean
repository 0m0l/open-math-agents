import OMAReductions.R_oeis_a108068_R3

/-!
# Four factorial representations in a prime gap

Credit: @ryouiki.

Four sorted representations of one product have nested index intervals.
The rise in the small index exceeds the fall in the large index at each
crossing. Comparing the outer and inner factorial quotients gives the
necessary bound `(q-p-4)^2 ≥ 12*(p+4)*log(p+1)`. A sparse prime ladder
excludes such gaps for p ≤ 10^6 inside the kernel.

H1 is the remaining finite upper bound from the maximal prime gaps listed by
Oliveira e Silva, Herzog and Pardi (https://sweet.ua.pt/tos/gaps.html).
H2 is the square case of the Erdős–Selfridge theorem. H3 asks only about
three disjoint-interval product identities in a large prime gap satisfying
the proved necessary bound, with nonsquare outer product.

Kane proved an eventual bound for all factorial products in Integers 5 (2005),
A02, sections 8–9. His theorem gives no explicit cutoff for the uniform claim.
-/

namespace OMA.R_oeis_a108068_R3_H2_R1

namespace FactorialBounds

open Finset
open scoped Classical

/-- More than six participating indices give four different unordered pairs,
whose smaller indices increase as their larger indices decrease. -/
theorem extract_four {n p q : ℕ} (hp : 2 ≤ p)
    (hcard : 6 < ((Ico p q).filter fun i => ∃ j ∈ Ico p q,
      i.factorial * j.factorial = n).card) :
    ∃ a b : Fin 4 → ℕ, StrictMono a ∧ StrictAnti b ∧ ∀ k,
      a k ∈ Ico p q ∧ b k ∈ Ico p q ∧ a k ≤ b k ∧ (a k).factorial * (b k).factorial = n := by
  classical
  let I := Ico p q
  let S := I.filter fun i => ∃ j ∈ I, i.factorial * j.factorial = n
  let R := (I ×ˢ I).filter fun z => z.1 ≤ z.2 ∧ z.1.factorial * z.2.factorial = n
  let A := R.image Prod.fst
  have repr {a b : ℕ} : (a,b) ∈ R ↔ (a ∈ I ∧ b ∈ I) ∧ a ≤ b ∧ a.factorial * b.factorial = n := by
    simp [R]
  have cover : S ⊆ A ∪ R.image Prod.snd := by
    intro i hi
    obtain ⟨hi, j, hj, heq⟩ := mem_filter.mp hi
    by_cases h : i ≤ j
    · exact mem_union_left _ (mem_image.mpr ⟨(i,j), repr.mpr ⟨⟨hi,hj⟩,h,heq⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(j,i), repr.mpr ⟨⟨hj,hi⟩, by omega,
        by rwa [Nat.mul_comm]⟩,rfl⟩)
  have hinj : Set.InjOn Prod.fst (R : Set (ℕ × ℕ)) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
    change a = c at h
    subst c
    obtain ⟨⟨_,hb⟩,_,heq⟩ := repr.mp hab
    obtain ⟨_,_,heq'⟩ := repr.mp hcd
    have hfac := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a) (heq.trans heq'.symm)
    exact Prod.ext rfl ((Nat.factorial_inj (hp.trans (mem_Ico.mp hb).1)).mp hfac)
  have hA : 4 ≤ A.card := by
    have hu := (card_le_card cover).trans (card_union_le A (R.image Prod.snd))
    have him : (R.image Prod.snd).card ≤ R.card := card_image_le
    have heq : A.card = R.card := card_image_of_injOn hinj
    change 6 < S.card at hcard
    omega
  let index (k : Fin 4) : Fin A.card := ⟨k.val, k.isLt.trans_le hA⟩
  let a (k : Fin 4) : ℕ := (A.orderIsoOfFin rfl (index k)).val
  have ha : StrictMono a := by
    intro i j hij
    exact (A.orderIsoOfFin rfl).strictMono (show index i < index j from hij)
  have haR (k : Fin 4) : ∃ b, (a k,b) ∈ R := by
    have hk : a k ∈ A := (A.orderIsoOfFin rfl (index k)).property
    obtain ⟨⟨v,w⟩,hvw,h⟩ := mem_image.mp hk
    change v = a k at h
    exact ⟨w, h ▸ hvw⟩
  choose b hb using haR
  have prop (k : Fin 4) := repr.mp (hb k)
  refine ⟨a,b,ha,?_,fun k => ⟨(prop k).1.1,(prop k).1.2,(prop k).2⟩⟩
  intro i j hij
  by_contra! hbe
  have hpai := hp.trans (mem_Ico.mp (prop i).1.1).1
  have al := Nat.factorial_lt_of_lt (by omega : 0 < a i) (ha hij)
  have bl := Nat.factorial_le hbe
  have hlt : (a i).factorial * (b i).factorial < (a j).factorial * (b j).factorial :=
    calc
      _ < (a j).factorial * (b i).factorial := Nat.mul_lt_mul_of_pos_right al (Nat.factorial_pos _)
      _ ≤ _ := Nat.mul_le_mul_left _ bl
  rw [(prop i).2.2,(prop j).2.2] at hlt
  exact hlt.false

end FactorialBounds

namespace FactorialCross

/-- Raising the smaller argument in a fixed factorial product strictly lowers the other. -/
theorem right_lt {a b c d : ℕ} (ha : 0 < a) (hac : a < c)
    (eqv : a.factorial * b.factorial = c.factorial * d.factorial) : d < b := by
  by_contra! hbd
  have hl := Nat.factorial_lt_of_lt ha hac
  have hr := Nat.factorial_le hbd
  exact (Nat.ne_of_lt (calc
    a.factorial * b.factorial < c.factorial * b.factorial :=
      Nat.mul_lt_mul_of_pos_right hl (Nat.factorial_pos _)
    _ ≤ c.factorial * d.factorial := Nat.mul_le_mul_left _ hr)) eqv

/-- Multiplying by equally many consecutive factors gives the larger increase on the right. -/
private theorem equal_length {a d : ℕ} (had : a < d) (k : ℕ) :
    (a + (k + 1)).factorial * d.factorial < a.factorial * (d + (k + 1)).factorial := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, Nat.factorial_succ]
    have hp := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ had)
      (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos d))
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hp
  | succ k ih =>
    have hl : a + (k + 1) + 1 < d + (k + 1) + 1 := by omega
    have hp := Nat.mul_lt_mul_of_pos_right hl
      (Nat.mul_pos (Nat.factorial_pos (a + (k + 1))) (Nat.factorial_pos d))
    have hq := Nat.mul_le_mul_left (d + (k + 1) + 1) ih.le
    simpa only [Nat.add_succ, Nat.factorial_succ, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm] using hp.trans_le hq

/-- In consecutive ordered representations the left endpoint moves strictly further. -/
theorem adjacent {a b c d : ℕ} (ha : 0 < a) (hac : a < c) (hcd : c ≤ d)
    (eqv : a.factorial * b.factorial = c.factorial * d.factorial) : b - d + 1 ≤ c - a := by
  have hdb := right_lt ha hac eqv
  by_contra! hle
  obtain ⟨k, hk⟩ : ∃ k, c = a + (k + 1) := ⟨c - a - 1, by omega⟩
  have hsum : d + (k + 1) ≤ b := by omega
  have hlt := equal_length (a := a) (d := d) (hac.trans_le hcd) k
  rw [← hk] at hlt
  have hfinal := hlt.trans_le (Nat.mul_le_mul_left a.factorial (Nat.factorial_le hsum))
  omega

/-- Three successive crossings give a total excess of at least three on the left. -/
theorem four {a1 a2 a3 a4 b1 b2 b3 b4 : ℕ} (ha : 0 < a1)
    (ha12 : a1 < a2) (ha23 : a2 < a3) (ha34 : a3 < a4) (ha4b4 : a4 ≤ b4)
    (h12 : a1.factorial * b1.factorial = a2.factorial * b2.factorial)
    (h23 : a2.factorial * b2.factorial = a3.factorial * b3.factorial)
    (h34 : a3.factorial * b3.factorial = a4.factorial * b4.factorial) :
    b1 - b4 + 3 ≤ a4 - a1 := by
  have hb34 := right_lt (ha.trans (ha12.trans ha23)) ha34 h34
  have hb23 := right_lt (ha.trans ha12) ha23 h23
  have hb12 := right_lt ha ha12 h12
  have hgap34 := adjacent (ha.trans (ha12.trans ha23)) ha34 ha4b4 h34
  have hgap23 := adjacent (ha.trans ha12) ha23 (by omega) h23
  have hgap12 := adjacent ha ha12 (by omega) h12
  omega

end FactorialCross

namespace FactorialRatio

/-- Translating every factor of a rising factorial by the same amount increases it
by at most the ratio obtained at its smallest allowed base, after cross multiplication. -/
theorem shifted_product (base first shift length : ℕ) (hbase : base ≤ first) :
    base ^ length * (first + shift).ascFactorial length ≤
      (base + shift) ^ length * first.ascFactorial length := by
  induction length with
  | zero => simp
  | succ k ih =>
    have hstep : base * (first + shift + k) ≤ (base + shift) * (first + k) := by
      have hle := Nat.mul_le_mul_left shift (show base ≤ first + k by omega)
      nlinarith only [hle]
    simp only [pow_succ, Nat.ascFactorial_succ]
    calc
      _ = (base ^ k * (first + shift).ascFactorial k) * (base * (first + shift + k)) := by ring
      _ ≤ ((base + shift) ^ k * first.ascFactorial k) * ((base + shift) * (first + k)) :=
        Nat.mul_le_mul ih hstep
      _ = _ := by ring

private theorem split_equal_products {a b c d e v : ℕ} (hc : a + e + v = c)
    (hb : d + v = b) (heq : a.factorial * b.factorial = c.factorial * d.factorial) :
    (a + 1).ascFactorial e * (a + e + 1).ascFactorial v = (d + 1).ascFactorial v := by
  have hc' : a.factorial * (a + 1).ascFactorial e * (a + e + 1).ascFactorial v =
      c.factorial := by rw [Nat.factorial_mul_ascFactorial, Nat.factorial_mul_ascFactorial, hc]
  have hb' : d.factorial * (d + 1).ascFactorial v = b.factorial := by
    rw [Nat.factorial_mul_ascFactorial, hb]
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos d))
  calc
    _ = (a.factorial * (a + 1).ascFactorial e * (a + e + 1).ascFactorial v) *
        d.factorial := by ring
    _ = c.factorial * d.factorial := by rw [hc']
    _ = a.factorial * b.factorial := heq.symm
    _ = _ := by rw [← hb', Nat.mul_assoc]

/-- Retain any `h` of the excess factors and pair the last `b-d` factors of the
longer product with the shorter product. Paired factors differ by exactly `b-c`. -/
theorem gap_ratio {p a b c d h : ℕ} (hpa : p ≤ a) (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b)
    (heq : a.factorial * b.factorial = c.factorial * d.factorial)
    (hgap : b - d + h ≤ c - a) :
    (p + 1) ^ h * (p + h + 1) ^ (b - d) ≤ (p + h + 1 + (b - c)) ^ (b - d) := by
  let v := b - d
  let e := c - a - v
  have he : h ≤ e := by dsimp [e, v]; omega
  have hc : a + e + v = c := by dsimp [e, v]; omega
  have hb : d + v = b := by dsimp [v]; omega
  have hfirst : p + h + 1 ≤ a + e + 1 := by omega
  have hshift : a + e + 1 + (b - c) = d + 1 := by omega
  have hprefix : (p + 1) ^ h ≤ (a + 1).ascFactorial e := calc
    _ ≤ (a + 1) ^ h := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + 1) ^ e := Nat.pow_le_pow_right (by omega) he
    _ ≤ _ := Nat.pow_succ_le_ascFactorial _ _
  have compared := shifted_product (p + h + 1) (a + e + 1) (b - c) v hfirst
  rw [hshift, ← split_equal_products hc hb heq] at compared
  apply Nat.le_of_mul_le_mul_right ?_ (Nat.ascFactorial_pos (a + e) v)
  calc
    _ = (p + h + 1) ^ v * ((p + 1) ^ h * (a + e + 1).ascFactorial v) := by
      dsimp [v]; ring
    _ ≤ (p + h + 1) ^ v * ((a + 1).ascFactorial e * (a + e + 1).ascFactorial v) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hprefix)
    _ ≤ _ := compared

/-- The full excess between the two gaps gives the strongest paired-product test. -/
theorem exact_ratio {p a b c d : ℕ} (hpa : p ≤ a) (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b)
    (heq : a.factorial * b.factorial = c.factorial * d.factorial)
    (hgap : b - d ≤ c - a) :
    let V := b - d
    let E := c - a - V
    (p + 1) ^ E * (p + E + 1) ^ V ≤ (p + E + 1 + (b - c)) ^ V := by
  apply gap_ratio hpa hac hcd hdb heq
  omega

/-- Three excess factors give a test whose bases do not depend on the excess. -/
theorem three_ratio {p a b c d : ℕ} (hpa : p ≤ a) (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b)
    (heq : a.factorial * b.factorial = c.factorial * d.factorial)
    (hgap : b - d + 3 ≤ c - a) :
    (p + 1) ^ 3 * (p + 4) ^ (b - d) ≤ (p + 4 + (b - c)) ^ (b - d) :=
  gap_ratio hpa hac hcd hdb heq hgap

end FactorialRatio

namespace FactorialBounds

/-- The product comparison bounds the weighted logarithm by the rectangle
with side lengths V and W. Its area is at most a quarter of (V + W)². -/
theorem sharp_gap_log_bound {p q E V W : ℕ}
    (hE : 3 ≤ E) (hwidth : E + V + W ≤ q - p - 1)
    (hpow : (p + 1) ^ E * (p + E + 1) ^ V ≤ (p + E + 1 + W) ^ V) :
    12 * ((p : ℝ) + 4) * Real.log ((p : ℝ) + 1) ≤ ((q : ℝ) - p - 4) ^ 2 := by
  let a := (p : ℝ) + E + 1
  let c := (p : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have haW : 0 < a + (W : ℝ) := by positivity
  have powers : c ^ E * a ^ V ≤ (a + (W : ℝ)) ^ V := by
    dsimp [a, c]
    exact_mod_cast hpow
  have hlogs := Real.log_le_log (mul_pos (pow_pos hc E) (pow_pos ha V)) powers
  rw [Real.log_mul (pow_pos hc E).ne' (pow_pos ha V).ne', Real.log_pow, Real.log_pow,
    Real.log_pow] at hlogs
  have hratio : (E : ℝ) * Real.log c ≤ (V : ℝ) * Real.log ((a + W) / a) := by
    rw [Real.log_div haW.ne' ha.ne']
    linarith
  have hlinear : Real.log ((a + W) / a) ≤ (W : ℝ) / a := calc
    _ ≤ (a + W) / a - 1 := Real.log_le_sub_one_of_pos (div_pos haW ha)
    _ = _ := by field_simp; ring
  have harea : (E : ℝ) * Real.log c * a ≤ (V : ℝ) * W := calc
    _ ≤ ((V : ℝ) * ((W : ℝ) / a)) * a := mul_le_mul_of_nonneg_right
      (hratio.trans (mul_le_mul_of_nonneg_left hlinear (Nat.cast_nonneg V))) ha.le
    _ = _ := by field_simp
  have hE' : (3 : ℝ) ≤ E := by exact_mod_cast hE
  have hfactor : 3 * ((p : ℝ) + 4) ≤ (E : ℝ) * a :=
    mul_le_mul hE' (by dsimp [a]; linarith) (by positivity) (by positivity)
  have hc₁ : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) p]
  have hwidth' : (V : ℝ) + W ≤ (q : ℝ) - p - 4 := by
    have hn : p + V + W + 4 ≤ q := by omega
    have hr : (p : ℝ) + V + W + 4 ≤ q := by exact_mod_cast hn
    linarith
  change 12 * ((p : ℝ) + 4) * Real.log c ≤ _
  calc
    _ ≤ 4 * ((E : ℝ) * Real.log c * a) := by
      linarith only [mul_le_mul_of_nonneg_right hfactor (Real.log_nonneg hc₁)]
    _ ≤ 4 * (V : ℝ) * W := by linarith only [harea]
    _ ≤ ((V : ℝ) + W) ^ 2 := by nlinarith [sq_nonneg ((V : ℝ) - W)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hwidth' 2

end FactorialBounds

namespace FactorialBounds

open Finset
open scoped Classical

/-- Four nested ordered pairs producing the same factorial product force a wide interval. -/
theorem sharp_of_four {n p q : ℕ} (hp : 2 ≤ p) (a b : Fin 4 → ℕ)
    (ha : StrictMono a) (hb : StrictAnti b) (pairs : ∀ k,
      a k ∈ Ico p q ∧ b k ∈ Ico p q ∧ a k ≤ b k ∧ (a k).factorial * (b k).factorial = n) :
    12 * ((p : ℝ) + 4) * Real.log ((p : ℝ) + 1) ≤ ((q : ℝ) - p - 4) ^ 2 := by
  have hpa := (mem_Ico.mp (pairs 0).1).1
  have hbq := (mem_Ico.mp (pairs 0).2.1).2
  have h01 := ha (by decide : (0 : Fin 4) < 1)
  have h12 := ha (by decide : (1 : Fin 4) < 2)
  have h23 := ha (by decide : (2 : Fin 4) < 3)
  have hab := (pairs 3).2.2.1
  have hback := hb (by decide : (0 : Fin 4) < 3)
  have same (i j : Fin 4) : (a i).factorial * (b i).factorial =
      (a j).factorial * (b j).factorial := (pairs i).2.2.2.trans (pairs j).2.2.2.symm
  have hgap := FactorialCross.four (show 0 < a 0 by omega) h01 h12 h23 hab
    (same 0 1) (same 1 2) (same 2 3)
  have hpow := FactorialRatio.three_ratio hpa (h01.trans (h12.trans h23)).le
    hab hback.le (same 0 3) hgap
  apply sharp_gap_log_bound (E := 3) (V := b 0 - b 3) (W := b 0 - a 3) (by decide)
  · omega
  · exact hpow

/-- Seven participating indices force the logarithmic gap condition, with arbitrary
natural endpoints and arbitrary factorial product. -/
theorem wide_of_seven {n p q : ℕ} (hp : 2 ≤ p)
    (hcard : 6 < ((Ico p q).filter fun i => ∃ j ∈ Ico p q,
      i.factorial * j.factorial = n).card) :
    12 * ((p : ℝ) + 4) * Real.log ((p : ℝ) + 1) ≤ ((q : ℝ) - p - 4) ^ 2 := by
  obtain ⟨a, b, ha, hb, pairs⟩ := extract_four hp hcard
  exact sharp_of_four hp a b ha hb pairs

end FactorialBounds

namespace FactorialBounds

private theorem prime_of_factorial_gcd {m c : ℕ} (hm : 1 < m)
    (hu : m < (c+1)^2) (h : m.gcd c.factorial = 1) : m.Prime := by
  by_contra hn
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hn
  have hb : m.minFac ≤ c := by
    by_contra! hlarge
    nlinarith [Nat.mul_self_le_mul_self (show c+1 ≤ m.minFac by omega)]
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd m) (hp.dvd_factorial.mpr hb)
  rw [h, Nat.dvd_one] at hd
  exact hp.ne_one hd

private theorem gap_of_ladder {p q : ℕ} (test : ℕ → Bool)
    (sound : ∀ b, test b = true → b.Prime)
    (gap : ∀ r : ℕ, p < r → r < q → ¬r.Prime) (nodes : List ℕ) (a : ℕ) (ha : a ≤ p)
    (htop : p < nodes.getLastD a)
    (steps : List.IsChain (fun u v : ℕ => test v = true ∧ (v-u)^2 ≤ 4*u) (a::nodes)) :
    (q-p)^2 ≤ 4*p := by
  induction nodes generalizing a with
  | nil => simp at htop; omega
  | cons b rest ih =>
    obtain ⟨⟨hb,hstep⟩,hrest⟩ := List.isChain_cons_cons.mp steps
    by_cases hbp : b ≤ p
    · exact ih b hbp (by simpa only [List.getLastD_cons] using htop) hrest
    · have hqb : q ≤ b := by
        by_contra! hlt
        exact gap b (by omega) hlt (sound b hb)
      have hd : q-p ≤ b-a := by omega
      exact (Nat.pow_le_pow_left hd 2).trans (hstep.trans (Nat.mul_le_mul_left _ ha))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
/-- A sparse, kernel-checked prime ladder also covers the final gap whose
upper endpoint can lie above one million. -/
theorem finite_prime_gap_strong {p q : ℕ} (hp : p.Prime) (hcut : p ≤ 1000000)
    (gap : ∀ r : ℕ, p < r → r < q → ¬r.Prime) : (q-p)^2 ≤ 4*p := by
  let mask : ℕ := 402789647337170867317246136356926989705094239074925347176343710340368450911027649612636252695456374205280468598807393254690298539867803367460225153499614535588421928591160833678742451354915921252299285456946271396995850437959540645019696372741142787347450281325324373824456300226871609431497826989489109522725791691167945698509282421538632966523376679891823696900982075223188279465194065489111498586522997573307838057934994706212934291477882221464914058745808179795130018969175605739824237247684512790169648013778158661520384916357285547219660337504067910087936301580874662367543921288988208261944834178369169805682489420504038334529389177845089679546075023305854006141256288633820079940395329251563788399404652902154519302928365169452383531030755684578503851488154092323576150311569325891190105926118761607100286827930472944913272420825078912158741589850136017030887975452922434889688775883386977825215904423682478943313806072144097432418695807412571292308739802481089407002523955080148184062810447564594783139830113821372260474145316521647368313934670783858482781506915288378941348078689691815657785305896912277993200639858696294199549107738635599538328374931258525869323348477334798827676297868823693023377418942304272267800509765805435653787530370118261219994752588866451072715583785495394684524593296728611334955079882857173250037068541860372512693170819259309411027837176612444692649174536429745421086287708588130082168792750697158901737130221751430550976429258055277255676893874108456870904122902259417224707137723406125811549952159629766771063079472679280213882978523785424760309678138268708239764925768714349554665438389311198715040908077757086900159389712443987670244241787904585093011546861502058550090914877900852701619648229332192401075747543562989953271508977501771085759521631427816116191761031257454497039673414248149210836002497114107565960458576525212556159634975715552638678172137468172843066451093984443636560722213668172225585711566558134467392654185460222589723312097599987253417831473939565071006344352518096564427781204200068323913056897090916602712260306869786107237077572445866572945760977721639408338430009976028970539150822336553856613962747814621747092348996915755983464741082000337526945990059365493439921937093368896754791416759604324895514660325913157843796039917819613717350380997781225472000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have hmask : mask = Nat.factorial 1001 := by decide +kernel
  let test (m : ℕ) := if m ≤ 32 then decide m.Prime else if m ≤ 1023 then
    decide (m.gcd (Nat.factorial 32) = 1) else decide (m < 1004004 ∧ m.gcd mask = 1)
  have sound (m : ℕ) (h : test m = true) : m.Prime := by
    by_cases hs : m ≤ 32
    · simpa [test,hs] using h
    by_cases hm : m ≤ 1023
    · simp only [test, if_neg hs, if_pos hm, decide_eq_true_eq] at h
      exact prime_of_factorial_gcd (by omega) (by norm_num; omega) h
    · simp only [test, if_neg hs, if_neg hm, decide_eq_true_eq] at h
      apply prime_of_factorial_gcd (c := 1001) (by omega)
      · norm_num
        exact h.1
      · rw [← hmask]
        exact h.2
  let nodes : List ℕ := [
    3, 5, 7, 11, 17, 23, 31, 41, 53, 67, 83, 101,
    113, 131, 151, 173, 199, 227, 257, 283, 313, 347, 383, 421,
    461, 503, 547, 593, 641, 691, 743, 797, 853, 911, 971, 1033,
    1097, 1163, 1231, 1301, 1373, 1447, 1523, 1601, 1669, 1747, 1823, 1907,
    1993, 2081, 2161, 2251, 2341, 2437, 2531, 2621, 2719, 2819, 2917, 3023,
    3121, 3229, 3331, 3433, 3547, 3659, 3779, 3889, 4013, 4139, 4261, 4391,
    4523, 4657, 4793, 4931, 5059, 5197, 5333, 5479, 5623, 5749, 5897, 6047,
    6199, 6353, 6491, 6637, 6793, 6949, 7109, 7253, 7417, 7589, 7759, 7933,
    8111, 8291, 8467, 8647, 8831, 9013, 9199, 9377, 9551, 9743, 9931, 10111,
    10303, 10501, 10691, 10891, 11093, 11299, 11503, 11717, 11933, 12149, 12347, 12569,
    12791, 13009, 13229, 13457, 13687, 13913, 14143, 14369, 14593, 14831, 15073, 15313,
    15559, 15803, 16033, 16273, 16519, 16763, 17021, 17257, 17519, 17783, 18049, 18313,
    18583, 18839, 19087, 19333, 19609, 19889, 20161, 20443, 20719, 21001, 21283, 21569,
    21859, 22153, 22447, 22741, 23041, 23339, 23633, 23929, 24229, 24533, 24841, 25153,
    25469, 25771, 26083, 26399, 26723, 27043, 27367, 27697, 28027, 28351, 28687, 29023,
    29363, 29683, 30013, 30347, 30689, 31039, 31391, 31741, 32089, 32443, 32803, 33161,
    33521, 33871, 34231, 34591, 34961, 35327, 35677, 36037, 36389, 36767, 37139, 37517,
    37897, 38281, 38671, 39047, 39439, 39829, 40213, 40609, 41011, 41413, 41813, 42221,
    42611, 43019, 43427, 43801, 44207, 44623, 45013, 45433, 45853, 46279, 46703, 47129,
    47563, 47981, 48413, 48847, 49279, 49711, 50153, 50599, 51047, 51487, 51929, 52379,
    52817, 53269, 53719, 54181, 54631, 55079, 55547, 56009, 56479, 56951, 57427, 57901,
    58379, 58831, 59281, 59753, 60223, 60703, 61169, 61657, 62143, 62639, 63131, 63629,
    64123, 64627, 65129, 65633, 66137, 66643, 67157, 67651, 68171, 68687, 69203, 69709,
    70237, 70753, 71263, 71789, 72313, 72823, 73361, 73897, 74419, 74959, 75503, 76039,
    76579, 77101, 77647, 78203, 78737, 79283, 79843, 80407, 80963, 81527, 82073, 82633,
    83207, 83777, 84349, 84919, 85487, 86069, 86629, 87211, 87797, 88379, 88969, 89563,
    90149, 90749, 91331, 91921, 92507, 93113, 93719, 94331, 94933, 95549, 96167, 96787,
    97397, 98017, 98641, 99259, 99881, 100511, 101141, 101771, 102409, 103049, 103687, 104327,
    104971, 105613, 106261, 106907, 107509, 108161, 108803, 109453, 110083, 110731, 111373, 112031,
    112691, 113359, 114031, 114691, 115363, 116041, 116719, 117389, 118061, 118747, 119429, 120103,
    120779, 121469, 122149, 122839, 123527, 124213, 124909, 125597, 126271, 126967, 127679, 128393,
    129097, 129803, 130523, 131231, 131947, 132667, 133391, 134093, 134807, 135533, 136261, 136999,
    137737, 138469, 139201, 139943, 140689, 141439, 142189, 142939, 143687, 144439, 145193, 145949,
    146701, 147457, 148207, 148961, 149731, 150503, 151273, 152041, 152819, 153589, 154369, 155153,
    155921, 156707, 157489, 158269, 159059, 159853, 160651, 161411, 162209, 163003, 163789, 164587,
    165397, 166207, 167021, 167809, 168617, 169427, 170249, 171053, 171877, 172687, 173501, 174331,
    175141, 175963, 176797, 177623, 178447, 179287, 180097, 180907, 181757, 182603, 183451, 184291,
    185149, 186007, 186869, 187721, 188579, 189439, 190301, 191173, 192047, 192923, 193799, 194671,
    195541, 196387, 197273, 198139, 199021, 199909, 200797, 201683, 202577, 203461, 204361, 205253,
    206153, 207061, 207971, 208877, 209789, 210671, 211583, 212501, 213407, 214309, 215197, 216119,
    217033, 217937, 218857, 219787, 220721, 221659, 222587, 223529, 224473, 225383, 226313, 227257,
    228203, 229157, 230107, 231053, 232013, 232963, 233923, 234869, 235813, 236783, 237749, 238723,
    239699, 240677, 241651, 242633, 243613, 244597, 245563, 246539, 247531, 248509, 249503, 250501,
    251501, 252481, 253481, 254461, 255469, 256471, 257473, 258487, 259499, 260489, 261509, 262519,
    263537, 264559, 265579, 266603, 267629, 268661, 269683, 270719, 271753, 272777, 273821, 274867,
    275911, 276961, 277999, 279047, 280103, 281159, 282167, 283211, 284269, 285317, 286381, 287449,
    288499, 289573, 290627, 291701, 292777, 293831, 294911, 295993, 297079, 298169, 299261, 300347,
    301429, 302513, 303613, 304709, 305803, 306899, 308003, 309109, 310187, 311299, 312413, 313517,
    314627, 315743, 316861, 317983, 319097, 320219, 321341, 322463, 323597, 324733, 325861, 327001,
    328129, 329269, 330413, 331553, 332699, 333821, 334973, 336121, 337279, 338431, 339589, 340723,
    341879, 343037, 344207, 345379, 346553, 347729, 348889, 350039, 351217, 352399, 353567, 354751,
    355939, 357131, 358313, 359509, 360653, 361843, 363043, 364241, 365441, 366631, 367841, 369029,
    370241, 371453, 372667, 373861, 375083, 376307, 377527, 378739, 379963, 381181, 382391, 383627,
    384851, 386083, 387313, 388541, 389783, 391031, 392281, 393521, 394759, 396001, 397259, 398509,
    399769, 401029, 402277, 403537, 404783, 406037, 407311, 408563, 409841, 411119, 412397, 413681,
    414959, 416243, 417523, 418813, 420103, 421397, 422689, 423989, 425291, 426583, 427883, 429181,
    430487, 431797, 433099, 434411, 435709, 437011, 438329, 439639, 440959, 442283, 443609, 444937,
    446263, 447571, 448907, 450239, 451579, 452873, 454213, 455557, 456901, 458239, 459523, 460871,
    462221, 463579, 464939, 466283, 467641, 468983, 470347, 471703, 473027, 474391, 475763, 477131,
    478493, 479861, 481231, 482597, 483971, 485351, 486721, 488069, 489457, 490849, 492227, 493627,
    495017, 496399, 497801, 499211, 500603, 502013, 503423, 504821, 506213, 507631, 509053, 510463,
    511891, 513319, 514751, 516179, 517613, 519037, 520451, 521887, 523307, 524743, 526189, 527633,
    529051, 530501, 531919, 533371, 534827, 536287, 537749, 539207, 540629, 542093, 543553, 545023,
    546479, 547957, 549431, 550909, 552379, 553849, 555337, 556823, 558307, 559799, 561277, 562763,
    564257, 565727, 567209, 568709, 570217, 571721, 573197, 574711, 576227, 577739, 579259, 580763,
    582251, 583777, 585289, 586819, 588347, 589877, 591407, 592939, 594469, 596009, 597551, 599087,
    600631, 602179, 603731, 605261, 606811, 608359, 609913, 611467, 613013, 614569, 616129, 617693,
    619261, 620831, 622399, 623963, 625529, 627101, 628681, 630263, 631847, 633427, 635003, 636569,
    638161, 639757, 641327, 642907, 644507, 646103, 647693, 649291, 650873, 652453, 654067, 655657,
    657269, 658883, 660503, 662111, 663737, 665359, 666989, 668617, 670249, 671851, 673487, 675113,
    676751, 678383, 680027, 681673, 683323, 684973, 686611, 688253, 689903, 691553, 693179, 694831,
    696497, 698111, 699767, 701419, 703081, 704747, 706417, 708091, 709769, 711437, 713117, 714797,
    716483, 718171, 719839, 721529, 723227, 724903, 726601, 728303, 730003, 731711, 733409, 735113,
    736823, 738539, 740237, 741941, 743657, 745379, 747073, 748801, 750521, 752251, 753983, 755719,
    757457, 759193, 760933, 762667, 764399, 766127, 767869, 769619, 771359, 773093, 774833, 776569,
    778319, 780061, 781819, 783571, 785341, 787099, 788873, 790649, 792413, 794191, 795947, 797729,
    799507, 801293, 803059, 804847, 806639, 808421, 810209, 811997, 813797, 815599, 817403, 819187,
    820997, 822803, 824609, 826411, 828221, 830041, 831863, 833669, 835489, 837313, 839131, 840943,
    842771, 844603, 846437, 848273, 850093, 851899, 853739, 855581, 857419, 859267, 861109, 862957,
    864811, 866653, 868493, 870341, 872203, 874063, 875929, 877783, 879653, 881527, 883397, 885263,
    887143, 889001, 890881, 892763, 894643, 896531, 898423, 900307, 902201, 904097, 905963, 907849,
    909743, 911633, 913513, 915391, 917291, 919189, 921091, 922993, 924907, 926819, 928703, 930619,
    932537, 934463, 936391, 938323, 940259, 942187, 944123, 946037, 947963, 949903, 951851, 953791,
    955729, 957659, 959603, 961549, 963499, 965453, 967397, 969359, 971309, 973279, 975217, 977191,
    979163, 981139, 983119, 985097, 987079, 989059, 991043, 993011, 994997, 996979, 998969, 1000931]
  have htop : 1000000 < nodes.getLastD 2 := by decide +kernel
  apply gap_of_ladder test sound gap nodes 2 hp.two_le (hcut.trans_lt htop)
  decide +kernel

theorem finite_prime_gap {p q : ℕ} (hp : p.Prime) (hcut : p ≤ 1000000)
    (gap : ∀ r : ℕ, p < r → r < q → ¬r.Prime) : (q-p-4)^2 ≤ 4*p :=
  (Nat.pow_le_pow_left (Nat.sub_le (q-p) 4) 2).trans (finite_prime_gap_strong hp hcut gap)

end FactorialBounds

namespace FactorialSquare

/-- The interval form used in the verified Erdős–Selfridge proof implies the rising-factorial form. -/
theorem consecutive_from_perfect_power
    (noPower : ∀ k : ℕ, 2 ≤ k → ∀ n x l : ℕ, 2 ≤ l →
      (∏ j ∈ Finset.Ioc n (n + k), j) ≠ x ^ l) :
    ∀ m k : ℕ, 2 ≤ k → ¬ IsSquare ((m + 1).ascFactorial k) := by
  intro m k hk hs
  obtain ⟨x, hx⟩ := hs
  have prod_eq (i : ℕ) : (∏ j ∈ Finset.Ioc m (m + i), j) = (m + 1).ascFactorial i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.add_succ, Finset.prod_Ioc_succ_top (by omega) (fun j : ℕ => j), ih,
        Nat.ascFactorial_succ]
      rw [Nat.add_right_comm, Nat.mul_comm]
  exact noPower k hk m x 2 (by decide) ((prod_eq k).trans (by simpa only [pow_two] using hx))

/-- Cancelling a nonzero square preserves squarehood in the natural numbers. -/
theorem cancel_square {f z : ℕ} (hf : 0 < f) (hs : IsSquare (f ^ 2 * z)) :
    IsSquare z := by
  obtain ⟨w, hw⟩ := hs
  have hd : f ^ 2 ∣ w ^ 2 := ⟨z, by simpa only [pow_two] using hw.symm⟩
  obtain ⟨t, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  refine ⟨t, Nat.eq_of_mul_eq_mul_left (pow_pos hf 2) ?_⟩
  rw [hw]
  ring

/-- The square part contributed by the smaller factorial can be discarded. -/
theorem not_square_of_gap
    (consecutive : ∀ m k : ℕ, 2 ≤ k → ¬ IsSquare ((m + 1).ascFactorial k))
    {a b : ℕ} (gap : a + 2 ≤ b) : ¬ IsSquare (a.factorial * b.factorial) := by
  intro hs
  have hfactor := Nat.factorial_mul_ascFactorial a (b-a)
  rw [show a + (b-a) = b by omega] at hfactor
  apply consecutive a (b-a) (by omega)
  apply cancel_square (Nat.factorial_pos a)
  simpa only [pow_two, Nat.mul_assoc, hfactor] using hs

end FactorialSquare

namespace FactorialProduct

/-- Moving between two equal factorial products equates the products over the two gaps. -/
theorem equal_gap_products {a b c d : ℕ} (hac : a ≤ c) (hdb : d ≤ b)
    (hfac : a.factorial * b.factorial = c.factorial * d.factorial) :
    (a + 1).ascFactorial (c - a) = (d + 1).ascFactorial (b - d) := by
  have hc : a.factorial * (a + 1).ascFactorial (c - a) = c.factorial := by
    rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hac]
  have hb : d.factorial * (d + 1).ascFactorial (b - d) = b.factorial := by
    rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hdb]
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos d))
  calc
    a.factorial * d.factorial * (a + 1).ascFactorial (c - a) =
        (a.factorial * (a + 1).ascFactorial (c - a)) * d.factorial := by ring
    _ = c.factorial * d.factorial := by rw [hc]
    _ = a.factorial * b.factorial := hfac.symm
    _ = a.factorial * d.factorial * (d + 1).ascFactorial (b - d) := by rw [← hb, Nat.mul_assoc]

end FactorialProduct

open Finset
open scoped Classical

/-- The coarse finite consequence of Oliveira e Silva, Herzog and Pardi's
exhaustive prime-gap computation. The lower part is checked independently below. -/
def H1 : Prop := ∀ p q : ℕ, 1000000 < p → q ≤ 4000000000000000000 →
    p.Prime → q.Prime → p < q → (∀ r : ℕ, p < r → r < q → ¬r.Prime) → q-p ≤ 1476

/-- The square case of the Erdős–Selfridge theorem for consecutive positive integers. -/
def H2 : Prop := ∀ m k : ℕ, 2 ≤ k → ¬ IsSquare ((m+1).ascFactorial k)

/-- A common nonsquare at four nested pairs forces three consecutive pairs of
disjoint intervals to have identical products. It suffices to exclude these
three simultaneous identities on the indicated remaining large prime gaps. -/
def H3 : Prop := ∀ p q : ℕ, 4000000000000000000 < q → p.Prime → q.Prime →
    p+6 < q → q ≤ 2*p → (∀ r : ℕ, p < r → r < q → ¬r.Prime) →
    12 * ((p:ℝ)+4) * Real.log ((p:ℝ)+1) ≤ ((q:ℝ)-p-4)^2 →
    ∀ a b : Fin 4 → ℕ, StrictMono a → StrictAnti b → p ≤ a 0 → b 0 < q →
      a 3 ≤ b 3 → ¬ IsSquare ((a 0).factorial * (b 0).factorial) →
      ∃ k : Fin 3,
        (a k.castSucc + 1).ascFactorial (a k.succ - a k.castSucc) ≠
          (b k.succ + 1).ascFactorial (b k.castSucc - b k.succ)

theorem large_after_tabulation (table : H1) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p+6 < q)
    (hcon : ∀ r : ℕ, p < r → r < q → ¬r.Prime)
    (hw : 12*((p:ℝ)+4)*Real.log ((p:ℝ)+1) ≤ ((q:ℝ)-p-4)^2) :
    4000000000000000000 < q := by
  have hp2 := hp.two_le
  have h12 : (1/2:ℝ) ≤ Real.log ((p:ℝ)+1) := by
    have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    have h2 : (1/2:ℝ) ≤ Real.log 2 := by norm_num at hlog ⊢; linarith
    exact h2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ p+1 by omega)))
  have hlow := (mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 12*((p:ℝ)+4))).trans hw
  have hcast : ((q-p-4 : ℕ) : ℝ) = (q:ℝ)-p-4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ q-p), Nat.cast_sub (by omega : p ≤ q)]
    norm_num
  by_contra! hsmallq
  by_cases hsmallp : p ≤ 1000000
  · have gap := FactorialBounds.finite_prime_gap hp hsmallp hcon
    have gap' : ((q:ℝ)-p-4)^2 ≤ 4*(p:ℝ) := by
      rw [← hcast]
      exact_mod_cast gap
    nlinarith
  · have gap := table p q (by omega) hsmallq hp hq (by omega) hcon
    have gp : 0 ≤ (q:ℝ)-p-4 := hcast ▸ Nat.cast_nonneg _
    have gq : (q:ℝ)-p-4 ≤ 1476 := by rw [← hcast]; exact_mod_cast (show q-p-4 ≤ 1476 by omega)
    have g2 := mul_self_le_mul_self gp gq
    have pp : (1000000:ℝ) < p := by exact_mod_cast (show 1000000 < p by omega)
    nlinarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a108068_R3.H2 := by
  intro htable hsquare hlarge n p q hp hq _ _ hcon hpq hber _ _
  by_contra! hmany
  obtain ⟨a, b, ha, hb, hs⟩ := FactorialBounds.extract_four hp.two_le hmany
  have hw := FactorialBounds.sharp_of_four hp.two_le a b ha hb hs
  have hbig := large_after_tabulation htable hp hq hpq hcon hw
  have ha03 : a 0 < a 3 := ha (by decide : (0:Fin 4) < 3)
  have hb30 : b 3 < b 0 := hb (by decide : (0:Fin 4) < 3)
  have hab := (hs 3).2.2.1
  have hns : ¬ IsSquare ((a 0).factorial * (b 0).factorial) :=
    FactorialSquare.not_square_of_gap hsquare (show a 0 + 2 ≤ b 0 by omega)
  obtain ⟨k,hk⟩ := hlarge p q hbig hp hq hpq hber hcon hw a b ha hb
    (mem_Ico.mp (hs 0).1).1 (mem_Ico.mp (hs 0).2.1).2 hab hns
  have hklt : k.castSucc < k.succ := by simp
  exact hk (FactorialProduct.equal_gap_products (ha hklt).le (hb hklt).le
    ((hs k.castSucc).2.2.2.trans (hs k.succ).2.2.2.symm))

end OMA.R_oeis_a108068_R3_H2_R1
