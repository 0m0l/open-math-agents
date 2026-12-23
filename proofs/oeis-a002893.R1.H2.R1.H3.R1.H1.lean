import OMAReductions.R_oeis_a002893_R1_H2_R1_H3_R1

-- Credit: @damred
/-!
# Sun's Barrucand polynomial: non-prime-power degrees 1001 to 4000

Write P_n for the monic reciprocal of g_n. For n = a p + b with p prime and
2b < p, Lucas gives P_n ≡ P_a^p P_b modulo p. A certificate U satisfying
P_a ∣ U P_n - p modulo p² forces every integral monic divisor A of P_n of
degree < p to divide P_b modulo p, hence to have degree ≤ b. This requires
neither irreducibility nor squarefreeness of P_a modulo p.

Intersect these bounds, then use a binary lower bound or, for a few remaining
cases, exclude linear and quadratic factors over a finite field. All the
numerical certificates are checked in the kernel.

Source: https://oeis.org/A002893. For related work in lower degrees, see
@vincentkoc's PR #258656. The argument here uses entire clusters for general
a, not just the single root -2. The Babbage congruence and the binary bound
below reuse results of @teamwong111 (reductions/oeis-a002893.R3.lean).
-/

open Polynomial Finset
namespace SunCluster

/-! A lifting obstruction for a whole cluster of modular factors at once.

If a monic polynomial P reduces to F^p G and F divides UP - p modulo p²,
no irreducible factor of F modulo p can divide both factors in P = A B.
An A of degree less than p must then be supported entirely on G. -/

noncomputable def red (p : ℕ) (A : ℤ[X]) := A.map (Int.castRingHom (ZMod p))

@[simp] lemma red_mul (p : ℕ) (A B : ℤ[X]) :
    red p (A * B) = red p A * red p B := Polynomial.map_mul _
@[simp] lemma red_add (p : ℕ) (A B : ℤ[X]) :
    red p (A + B) = red p A + red p B := Polynomial.map_add _
@[simp] lemma red_sub (p : ℕ) (A B : ℤ[X]) :
    red p (A - B) = red p A - red p B := Polynomial.map_sub _
@[simp] lemma red_one (p : ℕ) : red p 1 = 1 := Polynomial.map_one _
@[simp] lemma red_p (p : ℕ) : red p (C (p : ℤ)) = 0 := by
  simp [red]

lemma red_surj (p : ℕ) : Function.Surjective (red p) := by
  exact Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective

lemma red_zero {p : ℕ} {P : ℤ[X]} (h : red p P = 0) : C (p : ℤ) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have he := congrArg (fun A => Polynomial.coeff A i) h
  simp only [red, coeff_map, Int.coe_castRingHom, coeff_zero] at he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he

lemma red_factor {p : ℕ} {F P : ℤ[X]} (h : red p F ∣ red p P) :
    ∃ U V : ℤ[X], P = F * U + C (p : ℤ) * V := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨U, rfl⟩ := red_surj p u
  obtain ⟨V, hV⟩ := red_zero (p:=p) (P:=P - F*U) (by simp [hu])
  exact ⟨U, V, by rw [← hV]; ring⟩

lemma red_prod {p : ℕ} {R A B : ℤ[X]} (hA : red p R ∣ red p A)
    (hB : red p R ∣ red p B) :
    ∃ S T W : ℤ[X], A*B = R^2*S + C (p : ℤ)*R*T + C (p : ℤ)^2*W := by
  obtain ⟨a, a', rfl⟩ := red_factor hA
  obtain ⟨b, b', rfl⟩ := red_factor hB
  exact ⟨a*b, a*b'+a'*b, a'*b', by ring⟩

lemma lifted {p : ℕ} (hp : p.Prime) {A B F U : ℤ[X]}
    (hF : red p F ≠ 0) (hd : red p F ^ 2 ∣ red p (A*B))
    (h : red (p^2) F ∣ red (p^2) (U * (A*B) - C (p : ℤ))) :
    ∀ R : ℤ[X], red p R ≠ 0 → red p R ∣ red p F → red p R ∣ red p A →
    red p R ∣ red p B → IsUnit (red p R) := by
  let : Fact p.Prime := ⟨hp⟩
  let c : ℤ[X] := C (p : ℤ)
  have hc : c ≠ 0 := by simp [c, hp.ne_zero]
  have hc0 : red p c = 0 := red_p p
  obtain ⟨Q, W, hQ⟩ := red_factor h
  rw [Nat.cast_pow, map_pow] at hQ
  change U * (A*B) - c = F*Q + c^2*W at hQ
  have hfq : red p F ∣ red p Q := by
    have e := congrArg (red p) hQ
    rw [red_sub, hc0, sub_zero, red_mul, red_add, red_mul p F Q, red_mul p (c^2) W,
      pow_two c, red_mul p c c, hc0, mul_zero, zero_mul, add_zero] at e
    have d := dvd_mul_of_dvd_right hd (red p U)
    rw [e, pow_two] at d
    exact (mul_dvd_mul_iff_left hF).mp d
  intro R hr hrf hra hrb
  obtain ⟨a,b,c',he⟩ := red_prod hra hrb
  obtain ⟨a',b',d',he'⟩ := red_prod hrf (hrf.trans hfq)
  change A*B = R^2*a + c*R*b + c^2*c' at he
  change F*Q = R^2*a' + c*R*b' + c^2*d' at he'
  have e : c = R^2*(U*a-a') + c*R*(U*b-b') + c^2*(U*c'-d'-W) := by
    rw [he, he'] at hQ
    linear_combination -hQ
  have ez := congrArg (red p) e
  rw [red_add, red_add, red_mul, red_mul, red_mul, red_mul, pow_two R, pow_two c,
      red_mul, red_mul, hc0, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero] at ez
  obtain ⟨D,hD⟩ := red_zero (p:=p) (P:=U*a-a') ((mul_eq_zero.mp ez.symm).resolve_left (mul_ne_zero hr hr))
  change U*a-a' = c*D at hD
  have one : (1:ℤ[X]) = R*(R*D + (U*b-b')) + c*(U*c'-d'-W) := by
    apply mul_left_cancel₀ hc
    rw [mul_one]
    rw [hD] at e
    linear_combination e
  apply isUnit_of_dvd_one
  refine ⟨red p (R*D+(U*b-b')), ?_⟩
  have eo := congrArg (red p) one
  rw [red_one, red_add, red_mul, red_mul, hc0, zero_mul, add_zero] at eo
  exact eo

theorem cluster_support {p : ℕ} (hp : p.Prime) {A P F U G : ℤ[X]}
    (ha : A.Monic) (hf : F.Monic)
    (hdiv : A ∣ P) (hsmall : A.natDegree < p)
    (hfac : red p P = red p F ^ p * red p G)
    (hcert : red (p^2) F ∣ red (p^2) (U * P - C (p : ℤ))) :
    red p A ∣ red p G := by
  let : Fact p.Prime := ⟨hp⟩
  have ha0 : red p A ≠ 0 := (ha.map _).ne_zero
  have hf0 : red p F ≠ 0 := (hf.map _).ne_zero
  obtain ⟨B,rfl⟩ := hdiv
  have hd : red p F ^ 2 ∣ red p (A*B) := by
    rw [hfac]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hp.two_le) _
  have cop : IsCoprime (red p A) (red p F) := by
    apply isCoprime_of_prime_dvd (fun h => ha0 h.1)
    intro r hr hrA hrF
    obtain ⟨R, rfl⟩ := red_surj p r
    have hrB : red p R ∣ red p B := by
      by_contra hb
      have hpow : red p R ^ p ∣ red p A * red p B := by
        rw [← red_mul, hfac]
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hrF _) _
      have ht := natDegree_le_of_dvd (hr.pow_dvd_of_dvd_mul_right p hb hpow) ha0
      have hrp := Irreducible.natDegree_pos hr.irreducible
      rw [natDegree_pow] at ht
      have ha' : (red p A).natDegree = A.natDegree := ha.natDegree_map _
      rw [ha'] at ht
      nlinarith
    exact hr.not_isUnit (lifted hp hf0 hd hcert R hr.ne_zero hrF hrA hrB)
  have hdiv' : red p A ∣ red p F ^ p * red p G := by
    rw [← hfac, red_mul]
    exact dvd_mul_right _ _
  exact (cop.pow_right (n:=p)).dvd_of_dvd_mul_left hdiv'

def wt (n k : ℕ) := n.choose k ^ 2 * k.centralBinom

noncomputable def P (n : ℕ) : ℤ[X] :=
  ∑ j ∈ range (n+1), C (wt n (n-j) : ℤ) * X^j

theorem Pdesc (n : ℕ) :
    P n = ∑ k ∈ range (n+1), C (wt n k : ℤ) * X^(n-k) := by
  rw [P, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  simp only [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self (by omega : k ≤ n)]

theorem Pmd (n : ℕ) : (P n).Monic ∧ (P n).natDegree = n := by
  have hc (i : ℕ) : (P n).coeff i = if i ≤ n then (wt n (n-i) : ℤ) else 0 := by
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  have hd : (P n).natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [hc,hi.not_ge]) (by simp [hc,wt])
  exact ⟨by rw [Monic, ← coeff_natDegree, hd, hc]; simp [wt], hd⟩

lemma wt_lucas {a b i j p : ℕ} [Fact p.Prime] (hb : b*2 < p) (hj : j ≤ b) :
    (wt (a*p+b) (i*p+j) : ZMod p) = (wt a i : ZMod p) * wt b j := by
  have bin (u v r s : ℕ) (hr : r < p) (hs : s < p) :
      (((u*p+r).choose (v*p+s) : ℕ) : ZMod p) =
      (u.choose v : ZMod p) * (r.choose s : ZMod p) := by
    have hx := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (p:=p) (n:=u*p+r) (k:=v*p+s)
    have hpp := (Fact.out : p.Prime).pos
    rw [Nat.add_comm (u*p), Nat.add_comm (v*p), Nat.add_mul_mod_self_right,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs,
      Nat.add_mul_div_right _ _ hpp, Nat.add_mul_div_right _ _ hpp,
      Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs, zero_add, zero_add, Nat.add_comm r, Nat.add_comm s, Nat.mul_comm (r.choose s)] at hx
    simpa [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
  simp only [wt, Nat.centralBinom_eq_two_mul_choose, Nat.cast_mul, Nat.cast_pow]
  rw [show 2*(i*p+j) = 2*i*p+2*j by ring, bin _ _ _ _ (by omega) (by omega),
    bin _ _ _ _ (by omega) (by omega)]
  ring

lemma blocks {M : Type*} [AddCommMonoid M] (a p : ℕ) (f : ℕ → M) :
    ∑ k ∈ range (a*p), f k = ∑ i ∈ range a, ∑ j ∈ range p, f (i*p+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma lucas_product {a b p : ℕ} [Fact p.Prime] (hb : b*2 < p) :
    red p (P (a*p+b)) = red p (P a)^p * red p (P b) := by
  let f (n k : ℕ) := C (wt n k : ZMod p) * (X : (ZMod p)[X])^(n-k)
  have hred (n : ℕ) : red p (P n) = ∑ k ∈ range (n+1), f n k := by
    simp [red, Pdesc, f, Polynomial.map_sum]
  have hp := (Fact.out : p.Prime).pos
  have hsum : ∑ k ∈ range (a*p+b+1), f (a*p+b) k =
      ∑ k ∈ range ((a+1)*p), f (a*p+b) k := by
    apply sum_subset (range_mono (by rw [Nat.succ_mul]; omega))
    intro k _ h
    simp only [mem_range] at h
    simp [f, wt, Nat.choose_eq_zero_of_lt (by omega : a*p+b<k)]
  rw [hred, hred, hred, hsum, blocks, ← frobenius_def, map_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range (b+1), f (a*p+b) (i*p+j) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro j hj hj'
      simp only [mem_range] at hj hj'
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
          (p:=p) (n:=a*p+b) (k:=i*p+j)
      rw [Nat.add_comm (a*p), Nat.add_comm (i*p), Nat.add_mul_mod_self_right,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : b < p), Nat.mod_eq_of_lt hj,
        Nat.choose_eq_zero_of_lt (by omega : b < j), zero_mul] at h
      rw [Nat.add_comm b, Nat.add_comm j] at h
      have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
      rw [Nat.cast_zero] at hz
      simp only [f, wt, Nat.cast_mul, Nat.cast_pow, hz, zero_pow (by decide : 2 ≠ 0), zero_mul, map_zero]
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have he : a*p+b-(i*p+j) = (a-i)*p + (b-j) := by
        rw [Nat.sub_mul]
        have := Nat.mul_le_mul_right p (show i ≤ a by omega)
        omega
      rw [frobenius_def]
      simp only [f, wt_lucas hb (by omega : j ≤ b), he, pow_add, mul_pow, ← map_pow,
        ZMod.pow_card, ← pow_mul, map_mul]
      ring
end SunCluster

namespace SunCluster

/-! The descending coefficient vector can be built with one exact division per
entry. This avoids unfolding the two-dimensional Pascal recursion in the kernel. -/

def coeffList (n : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, x => [x]
  | l+1, k, x => x :: coeffList n l (k+1) (x * ((n-k)^2 * (4*k+2)) / (k+1)^3)

def row (n : ℕ) := coeffList n n 0 1

lemma coeffList_len (n l k x : ℕ) : (coeffList n l k x).length = l+1 := by
  induction l generalizing k x with
  | zero => rfl
  | succ l ih => simp only [coeffList, List.length_cons, ih]

lemma row_len (n : ℕ) : (row n).length = n+1 := coeffList_len _ _ _ _

lemma wt_rec (n k : ℕ) : wt n k * ((n-k)^2 * (4*k+2)) / (k+1)^3 = wt n (k+1) := by
  have he : wt n k * ((n-k)^2 * (4*k+2)) = wt n (k+1) * (k+1)^3 := by
    unfold wt
    calc
      _ = (n.choose k * (n-k))^2 * (2*(2*k+1)*k.centralBinom) := by ring
      _ = _ := by
        rw [← Nat.choose_succ_right_eq, ← Nat.succ_mul_centralBinom_succ]
        ring
  rw [he, Nat.mul_div_cancel _ (by positivity)]

noncomputable def word (m : ℕ) : List ℕ → (ZMod m)[X]
  | [] => 0
  | x :: xs => C (x : ZMod m) * X^xs.length + word m xs

lemma coeffList_sound (n m l k : ℕ) (hk : k+l=n) :
    word m (coeffList n l k (wt n k)) =
    ∑ i ∈ range (l+1), C (wt n (n-i) : ZMod m) * X^i := by
  induction l generalizing k with
  | zero =>
    have : k = n := by omega
    subst k
    simp [word, coeffList]
  | succ l ih =>
    rw [coeffList, wt_rec, word, coeffList_len, ih _ (by omega), sum_range_succ _ (l+1),
      show n-(l+1)=k by omega, add_comm]

lemma row_sound (n m : ℕ) : word m (row n) = red m (P n) := by
  have ht := coeffList_sound n m n 0 (zero_add _)
  have hz : wt n 0 = 1 := by simp [wt]
  rw [hz] at ht
  simpa only [row, red, P, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    map_C, map_X, Int.coe_castRingHom, Int.cast_natCast] using ht

def negRow (m n : ℕ) := (row n).tail.map (fun x => (m - x%m)%m)

lemma negRow_len (m n : ℕ) : (negRow m n).length = n := by simp [negRow, row_len]

lemma negRow_sound {m n : ℕ} (hm : 0 < m) :
    red m (P n) = X^n - word m (negRow m n) := by
  have hneg (xs : List ℕ) :
      word m (xs.map (fun x => (m-x%m)%m)) = - word m xs := by
    induction xs with
    | nil => simp [word]
    | cons x xs ih =>
      have hx := (Nat.mod_lt x hm).le
      simp only [word, List.map_cons, List.length_map, ZMod.natCast_mod, Nat.cast_sub hx,
        ZMod.natCast_self, zero_sub, map_neg, ih]
      ring
  have hr : row n = 1 :: (row n).tail := by
    cases n with
    | zero => rfl
    | succ k => rfl
  rw [← row_sound, negRow, hneg]
  conv_lhs => rw [hr, word]
  simp [row_len]

/-! Packed arithmetic. Values are carried in base B, with one digit per coefficient.
Before each shift only the highest digit is reduced modulo m; all other operations
are done by integer multiplication and addition on entire coefficient vectors.
The budget invariant below rules out all cross-digit carries. -/

def digits : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::xs, j => if j = xs.length then x else digits xs j

def pack (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => x * b^xs.length + pack b xs

def num (b a : ℕ) (r : ℕ → ℕ) := ∑ i ∈ range a, r i * b^i
noncomputable def vec (m a : ℕ) (r : ℕ → ℕ) :=
  ∑ i ∈ range a, C (r i : ZMod m) * X^i

lemma pack_digits (b : ℕ) (xs : List ℕ) : pack b xs = num b xs.length (digits xs) := by
  induction xs with
  | nil => simp [pack, num]
  | cons x xs ih =>
    rw [pack, ih, List.length_cons, num, num, sum_range_succ, digits, if_pos rfl, add_comm]
    congr 1
    exact sum_congr rfl fun i hi => by rw [digits, if_neg (mem_range.mp hi).ne]

lemma word_digits (m : ℕ) (xs : List ℕ) : word m xs = vec m xs.length (digits xs) := by
  induction xs with
  | nil => simp [word, vec]
  | cons x xs ih =>
    rw [word, ih, List.length_cons, vec, vec, sum_range_succ, digits, if_pos rfl, add_comm]
    congr 1
    exact sum_congr rfl fun i hi => by rw [digits, if_neg (mem_range.mp hi).ne]

lemma negRow_small {m a : ℕ} (hm : 0 < m) (i : ℕ) : digits (negRow m a) i ≤ m := by
  unfold negRow
  generalize (row a).tail = xs
  induction xs with
  | nil => simp [digits]
  | cons x xs ih =>
    rw [List.map_cons, digits]
    split
    · exact (Nat.mod_lt _ hm).le
    · exact ih

end SunCluster

namespace SunCluster

lemma num_succ (b k : ℕ) (r : ℕ → ℕ) :
    num b (k+1) r = num b k r + r k * b^k := sum_range_succ _ _

lemma vec_succ (m k : ℕ) (r : ℕ → ℕ) :
    vec m (k+1) r = vec m k r + C (r k : ZMod m) * X^k := sum_range_succ _ _

lemma num_lt {b k : ℕ} {r : ℕ → ℕ} (hr : ∀ i < k, r i < b) :
    num b k r < b^k := by
  induction k with
  | zero => simp [num]
  | succ k ih =>
    rw [num_succ, pow_succ']
    calc
      _ < b^k + r k*b^k := Nat.add_lt_add_right (ih (fun i hi => hr i (by omega))) _
      _ = (r k+1)*b^k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (hr k (by omega))

def shift (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => r i

lemma shift_num (b k : ℕ) (r : ℕ → ℕ) :
    num b (k+1) (shift r) = num b k r * b := by
  rw [num, num, sum_range_succ', sum_mul]
  simp [shift, pow_succ, mul_assoc]

lemma shift_vec (m k : ℕ) (r : ℕ → ℕ) :
    vec m (k+1) (shift r) = vec m k r * X := by
  rw [vec, vec, sum_range_succ', sum_mul]
  simp [shift, pow_succ, mul_assoc]

def nextVec (m k : ℕ) (f z r : ℕ → ℕ) (x i : ℕ) :=
  shift r i + x%m * z i + (r k % m) * f i

def step (m b u f z r x : ℕ) := r%u * b + (x%m)*z + (r/u%m)*f

lemma next_num {m b k : ℕ} {f z r : ℕ → ℕ} (x : ℕ) (hr : ∀ i < k+1, r i < b) :
    step m b (b^k) (num b (k+1) f) (num b (k+1) z) (num b (k+1) r) x =
    num b (k+1) (nextVec m k f z r x) := by
  have hn := num_lt (k:=k) (r:=r) (b:=b) (fun i hi => hr i (by omega))
  have hb : 0 < b^k := by omega
  have e : num b (k+1) r % b^k = num b k r := by
    rw [num_succ, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]
  have d : num b (k+1) r / b^k = r k := by
    rw [num_succ, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hn, zero_add]
  rw [step, e, d, ← shift_num]
  simp only [num, nextVec, add_mul, sum_add_distrib, mul_sum, mul_assoc]

lemma next_vec (m k : ℕ) (f z r : ℕ → ℕ) (x : ℕ) :
    vec m (k+1) (nextVec m k f z r x) =
    vec m (k+1) r * X + C (x : ZMod m) * vec m (k+1) z -
      C (r k : ZMod m) * (X^(k+1)-vec m (k+1) f) := by
  have he : vec m (k+1) (nextVec m k f z r x) =
      vec m (k+1) (shift r) + C (x : ZMod m) * vec m (k+1) z +
        C (r k : ZMod m) * vec m (k+1) f := by
    simp only [vec, nextVec, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, map_add,
      map_mul, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  rw [he, shift_vec, vec_succ m k r, pow_succ]
  ring

def run (m b u f z : ℕ) (cs : List ℕ) : ℕ :=
  cs.foldl (step m b u f z) 0

lemma fold_sound {m b k d : ℕ} {f z : ℕ → ℕ}
    (hm : 0 < m) (hf : ∀ i < k+1, f i ≤ m) (hz : ∀ i < k+1, z i ≤ d) (cs : List ℕ)
    (r : ℕ → ℕ) (w : ℕ) (hr : ∀ i < k+1, r i ≤ w)
    (hb : w + cs.length*(m*d+m*m) < b) :
    ∃ t : ℕ → ℕ, (∀ i < k+1, t i ≤ w + cs.length*(m*d+m*m)) ∧
      cs.foldl (step m b (b^k) (num b (k+1) f) (num b (k+1) z)) (num b (k+1) r) =
        num b (k+1) t ∧
      X^(k+1)-vec m (k+1) f ∣ vec m (k+1) r * X^cs.length +
        word m cs * vec m (k+1) z - vec m (k+1) t := by
  induction cs generalizing r w with
  | nil => exact ⟨r, by simpa using hr, rfl, by simp [word]⟩
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul, add_comm (xs.length * _), ← add_assoc] at hb ⊢
    have hr' : ∀ i < k+1, nextVec m k f z r x i ≤ w + (m*d+m*m) := by
      intro i hi
      have hs : shift r i ≤ w := by
        cases i with
        | zero => exact Nat.zero_le _
        | succ i => exact hr i (by omega)
      have hd : x%m ≤ m := (Nat.mod_lt _ hm).le
      have he : r k%m ≤ m := (Nat.mod_lt _ hm).le
      unfold nextVec
      rw [add_assoc]
      exact Nat.add_le_add hs (Nat.add_le_add (Nat.mul_le_mul hd (hz _ hi)) (Nat.mul_le_mul he (hf _ hi)))
    obtain ⟨t, ht, hnum, Q, hQ⟩ := ih _ _ hr' hb
    refine ⟨t, ht, ?_, Q + C (r k : ZMod m) * X^xs.length, ?_⟩
    · rw [List.foldl_cons, next_num x (fun i hi => lt_of_le_of_lt (hr i hi) (by omega))]
      exact hnum
    · rw [next_vec] at hQ
      rw [word, pow_succ]
      linear_combination hQ

end SunCluster

namespace SunCluster

def reduceRow (m b a z : ℕ) (cs : List ℕ) :=
  run m b (b^(a-1)) (pack b (negRow m a)) z cs

lemma reduceRow_sound {m b a d : ℕ} (hm : 0 < m) (ha : 0 < a)
    {z : ℕ → ℕ} (hz : ∀ i < a, z i ≤ d) (cs : List ℕ)
    (hb : cs.length*(m*d+m*m) < b) :
    ∃ t : ℕ → ℕ, (∀ i < a, t i ≤ cs.length*(m*d+m*m)) ∧
      reduceRow m b a (num b a z) cs = num b a t ∧
      red m (P a) ∣ word m cs * vec m a z - vec m a t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hf : ∀ i < k+1, digits (negRow m (k+1)) i ≤ m := fun i _ => negRow_small hm i
  have H := fold_sound (b:=b) hm hf hz cs (fun _ => 0) 0 (fun _ _ => le_rfl) (by omega)
  rw [reduceRow, run, pack_digits, negRow_len, negRow_sound hm, word_digits, negRow_len]
  simpa [num, vec] using H

def clean (m b p e : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => (e % b^(i+1) / b^i % m == if i = 0 then p else 0) && clean m b p e i

lemma clean_at {m b p e a : ℕ} (h : clean m b p e a = true) :
    ∀ i < a, e % b^(i+1) / b^i % m = if i = 0 then p else 0 := by
  induction a with
  | zero => intro i hi; omega
  | succ a ih =>
    rw [clean, Bool.and_eq_true, beq_iff_eq] at h
    intro i hi
    rcases eq_or_ne i a with rfl | hn
    · exact h.1
    · exact ih h.2 i (by omega)

lemma num_prefix {b a i : ℕ} {r : ℕ → ℕ} (hi : i ≤ a) (hr : ∀ j < i, r j < b) :
    num b a r % b^i = num b i r := by
  induction a, hi using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (num_lt hr)
  | succ a ha ih =>
    rw [num_succ, Nat.add_mod, Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_right (pow_dvd_pow _ ha) (r a)), add_zero, Nat.mod_mod, ih]

lemma clean_sound {m b p a : ℕ} (ha : 0 < a) {r : ℕ → ℕ}
    (hr : ∀ i < a, r i < b) (h : clean m b p (num b a r) a = true) :
    vec m a r = C (p : ZMod m) := by
  have he (i : ℕ) (hi : i < a) : r i % m = if i=0 then p else 0 := by
    have H := clean_at h _ hi
    have hlt := num_lt (k:=i) (r:=r) (b:=b) (fun j hj => hr j (by omega))
    rw [num_prefix (show i+1 ≤ a by omega) (fun j hj => hr j (by omega)),
      num_succ, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add] at H
    exact H
  rw [vec, sum_eq_single_of_mem 0 (mem_range.mpr ha)]
  · have H := he 0 ha
    rw [if_pos rfl] at H
    rw [← ZMod.natCast_mod (r 0), H, pow_zero, mul_one]
  · intro j hj hj0
    have H := he j (mem_range.mp hj)
    rw [if_neg hj0] at H
    rw [← ZMod.natCast_mod (r j), H, Nat.cast_zero, map_zero, zero_mul]

end SunCluster

namespace SunCluster

/-! When a=1 we only need the value at -2, where the middle coefficients
vanish modulo p². A division-free recurrence evaluates the two tails after
multiplication by explicit denominators. -/

def bin (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => bin n k * (n-k) / (k+1)

lemma bin_eq (n k : ℕ) : bin n k = n.choose k := by
  induction k with
  | zero => simp [bin]
  | succ k ih => rw [bin, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

def den (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | l+1 => (k+1)^3 * den (k+1) l

def numer (n x k : ℕ) : ℕ → ℕ
  | 0 => 1
  | l+1 => den k (l+1) * x^(l+1) + (n-k)^2 * (4*k+2) * numer n x (k+1) l

lemma den_eval (n x k l : ℕ) :
    den k l * ∑ j ∈ range (l+1), wt n (k+j) * x^(l-j) = wt n k * numer n x k l := by
  induction l generalizing k with
  | zero => simp [den, numer]
  | succ l ih =>
    have he : wt n k * ((n-k)^2 * (4*k+2)) = wt n (k+1) * (k+1)^3 := by
      unfold wt
      calc
        _ = (n.choose k * (n-k))^2 * (2*(2*k+1)*k.centralBinom) := by ring
        _ = _ := by
          rw [← Nat.choose_succ_right_eq, ← Nat.succ_mul_centralBinom_succ]
          ring
    rw [sum_range_succ', numer, den]
    simp only [Nat.add_zero, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [show (∑ j ∈ range (l+1), wt n (k+(j+1)) * x^(l-j)) =
        ∑ j ∈ range (l+1), wt n (k+1+j) * x^(l-j) by
        exact sum_congr rfl fun j _ => by rw [show k+(j+1)=k+1+j by omega]]
    linear_combination (norm := ring) (k+1)^3 * ih (k+1) - numer n x (k+1) l * he

def tailVal (p b x : ℕ) :=
  den p b * numer (p+b) x 0 b * x^p +
  den 0 b * (bin (p+b) b)^2 * 2 * numer (p+b) x p b

lemma tailVal_sound {p b : ℕ} (hp : p.Prime) (hb : b < p) (x : ℕ) :
    (tailVal p b x : ZMod (p^2)) = (den 0 b : ZMod (p^2)) * den p b *
      (red (p^2) (P (p+b))).eval (x : ZMod (p^2)) := by
  let : Fact p.Prime := ⟨hp⟩
  let n := p+b
  let f (k : ℕ) := wt n k * x^(n-k)
  have he : (red (p^2) (P n)).eval (x : ZMod (p^2)) =
      ∑ k ∈ range (n+1), (f k : ZMod (p^2)) := by
    simp [red, Pdesc, f, Polynomial.map_sum, eval_finsetSum]
  have low : (∑ k ∈ range p, (f k : ZMod (p^2))) =
      (∑ k ∈ range (b+1), (wt n k * x^(b-k) : ℕ) : ℕ) * (x : ZMod (p^2))^p := by
    rw [Nat.cast_sum, sum_mul]
    trans ∑ k ∈ range (b+1), (f k : ZMod (p^2))
    · symm
      apply sum_subset (range_mono (by omega))
      intro k hk hk'
      simp only [mem_range] at hk hk'
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      apply pow_dvd_pow_of_dvd
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=n) (k:=k)
      rw [show n%p=b by simp [n, Nat.mod_eq_of_lt hb],
          Nat.mod_eq_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : b<k), zero_mul] at h
      exact Nat.modEq_zero_iff_dvd.mp h
    · refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      simp only [f, show n-k=b-k+p by unfold n;omega, pow_add, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  have high : (∑ k ∈ range (b+1), (f (p+k) : ZMod (p^2))) =
      ((∑ k ∈ range (b+1), wt n (p+k) * x^(b-k) : ℕ) : ZMod (p^2)) := by
    simp [f,n,Nat.add_sub_add_left]
  have low' := congrArg (Nat.cast (R:=ZMod (p^2))) (den_eval n x 0 b)
  have high' := congrArg (Nat.cast (R:=ZMod (p^2))) (den_eval n x p b)
  have hw : (wt n p : ZMod (p^2)) = (bin (p+b) b : ZMod (p^2))^2 * 2 := by
    have hc := OMA.R_oeis_a002893_R1.PrimePower.centralChoose_cast hp 1
    rw [pow_one] at hc
    rw [wt, Nat.centralBinom_eq_two_mul_choose, Nat.cast_mul, Nat.cast_pow,
      hc, bin_eq, ← Nat.choose_symm (show b ≤ p+b by omega), Nat.add_sub_cancel]
  rw [show wt n 0 = 1 by simp [wt], Nat.cast_mul, Nat.cast_mul, Nat.cast_one, one_mul] at low'
  rw [Nat.cast_mul, Nat.cast_mul, hw] at high'
  simp only [zero_add] at low'
  rw [he, show n+1=p+(b+1) by unfold n;omega, sum_range_add, low, high]
  unfold tailVal
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

  linear_combination -(den p b : ZMod (p^2)) * (x : ZMod (p^2))^p * low' -
    (den 0 b : ZMod (p^2)) * high'

end SunCluster

namespace SunCluster

def primary (p b u : ℕ) :=
  u * tailVal p b (p^2-2) % p^2 == p

lemma primary_sound {p b u : ℕ} (hp : p.Prime) (hb : b < p) (h : primary p b u = true) :
    ∃ U : ℤ[X], red (p^2) (P 1) ∣ red (p^2) (U * P (p+b) - C (p : ℤ)) := by
  -- x is the natural representative of -2 modulo p².
  let x := p^2-2
  have hp2 := hp.two_le
  have hx : (x : ZMod (p^2)) = -2 := by
    rw [show x=p^2-2 by rfl, Nat.cast_sub (by nlinarith : 2 ≤ p^2), ZMod.natCast_self,
      Nat.cast_ofNat, zero_sub]
  have hw : wt 1 1 = 2 := by decide
  have hf : red (p^2) (P 1) = X - C (x : ZMod (p^2)) := by
    rw [hx, P, sum_range_succ, sum_range_one, Nat.sub_zero, hw, Nat.sub_self,
      show wt 1 0=1 by simp [wt]]
    norm_num [red]
    rw [show (2 : ZMod (p^2)) = 1+1 by norm_num, map_add, map_one]
    rw [one_add_one_eq_two]
    ring
  have hc : ((u : ZMod (p^2)) * (den 0 b : ZMod (p^2)) * den p b) *
      (red (p^2) (P (p+b))).eval (x : ZMod (p^2)) = (p : ZMod (p^2)) := by
    rw [primary, beq_iff_eq] at h
    have hh := congrArg (Nat.cast (R:=ZMod (p^2))) h
    rw [ZMod.natCast_mod, Nat.cast_mul, tailVal_sound hp hb] at hh
    simpa only [x, mul_assoc] using hh
  refine ⟨C ((u * den 0 b * den p b : ℕ) : ℤ), ?_⟩
  rw [hf, dvd_iff_isRoot, IsRoot, red_sub, red_mul, eval_sub, eval_mul]
  simp only [red, map_C, Int.coe_castRingHom, Int.cast_natCast, Nat.cast_mul, Int.cast_mul, eval_C]
  exact sub_eq_zero.mpr hc

end SunCluster

/- One-step Babbage congruence: from the family block of
reductions/oeis-a002893.R1.H2.R1.H2.R1.lean (see also
reductions/oeis-a002893.R3.lean, @teamwong111), namespace changed. -/

namespace SunCluster
lemma one_add_X_pow_prime_decomp {p : ℕ} (hp : p.Prime) :
    ∃ g : (ZMod (p ^ 2))[X],
      (1 + X : (ZMod (p ^ 2))[X]) ^ p = 1 + X ^ p + C (p : ZMod (p ^ 2)) * g ∧
      ∀ i, p ∣ i → g.coeff i = 0 := by
  let g : (ZMod (p ^ 2))[X] :=
    ∑ k ∈ Finset.Ico 1 p, C (((p.choose k / p : ℕ) : ZMod (p ^ 2))) * X ^ k
  refine ⟨g, ?_, ?_⟩
  · rw [add_comm (1 : (ZMod (p ^ 2))[X]) X, add_pow]
    have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have hp2 := hp.two_le; omega
    rw [hsplit, Finset.sum_insert (by simp [show (0 : ℕ) ≠ p by have := hp.two_le; omega]),
      Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    rw [Finset.mul_sum]
    have hsum_eq : ∑ k ∈ Finset.Ico 1 p, X ^ k * (p.choose k : (ZMod (p ^ 2))[X]) =
        ∑ k ∈ Finset.Ico 1 p, C (p : ZMod (p ^ 2)) * (C (((p.choose k / p : ℕ) : ZMod (p ^ 2))) * X ^ k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Ico.mp hk
      have hd : p ∣ p.choose k := hp.dvd_choose_self (by omega) hk'.2
      have hmul : p * (p.choose k / p) = p.choose k := Nat.mul_div_cancel' hd
      conv_lhs => rw [← hmul]
      rw [← Polynomial.C_eq_natCast, Nat.cast_mul, map_mul]; ring
    rw [hsum_eq]; ring
  · intro i hi
    dsimp [g]; rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    have hne : i ≠ k := fun h => by
      subst h; exact absurd (Nat.le_of_dvd (by omega) hi) (by omega)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]

lemma add_pow_of_sq_zero {R : Type*} [CommRing R] {U δ : R} (hδ : δ ^ 2 = 0) :
    ∀ m : ℕ, (U + δ) ^ m = U ^ m + (m : R) * U ^ (m - 1) * δ
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := add_pow_of_sq_zero (U := U) hδ (m + 1)
    calc (U + δ) ^ (m + 2)
        = (U + δ) ^ (m + 1) * (U + δ) := pow_succ _ _
      _ = (U ^ (m + 1) + ((m + 1 : ℕ) : R) * U ^ m * δ) * (U + δ) := by rw [ih]; rfl
      _ = U ^ (m + 1) * U + U ^ (m + 1) * δ + ((m + 1 : ℕ) : R) * (U ^ m * U) * δ +
            ((m + 1 : ℕ) : R) * U ^ m * δ ^ 2 := by ring
      _ = U ^ (m + 2) + ((m + 2 : ℕ) : R) * U ^ (m + 1) * δ := by
          rw [hδ, mul_zero, add_zero, ← pow_succ U (m + 1), ← pow_succ U m]
          push_cast; ring

lemma coeff_one_add_X_pow_pow_eq_zero {R : Type*} [CommRing R] {p m i : ℕ}
    (hi : ¬ p ∣ i) : ((1 + X ^ p : R[X]) ^ m).coeff i = 0 := by
  rw [add_comm (1 : R[X]) (X ^ p), add_pow, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (p * j)), ← Polynomial.C_eq_natCast,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hne : i ≠ p * j := fun h => hi ⟨j, h⟩
  rw [if_neg hne, mul_zero]

lemma coeff_mul_eq_zero_of_dvd {R : Type*} [CommRing R] {p : ℕ} {f g : R[X]}
    (hf : ∀ i, ¬ p ∣ i → f.coeff i = 0) (hg : ∀ j, p ∣ j → g.coeff j = 0)
    {k : ℕ} (hk : p ∣ k) : (f * g).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = k := by simpa using hx
  by_cases hx1 : p ∣ x.1
  · have hx2 : p ∣ x.2 := (Nat.dvd_add_right hx1).mp (hsum ▸ hk)
    rw [hg x.2 hx2, mul_zero]
  · rw [hf x.1 hx1, zero_mul]

/-- One-step Babbage congruence: `(a * p).choose (b * p) ≡ a.choose b [MOD p ^ 2]` for every prime `p`. -/
theorem choose_mul_prime_modEq_sq {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    (a * p).choose (b * p) ≡ a.choose b [MOD p ^ 2] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  obtain ⟨g, hg_eq, hg_zero⟩ := one_add_X_pow_prime_decomp hp
  have hp2 : (C (p : ZMod (p ^ 2)) * g : (ZMod (p ^ 2))[X]) ^ 2 = 0 := by
    have h0 : (C (p : ZMod (p ^ 2)) : (ZMod (p ^ 2))[X]) ^ 2 = 0 := by
      rw [← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]
    rw [mul_pow, h0, zero_mul]
  have hpow : (1 + X : (ZMod (p ^ 2))[X]) ^ (a * p) =
      (1 + X ^ p) ^ a +
      (a : (ZMod (p ^ 2))[X]) * (1 + X ^ p) ^ (a - 1) * (C (p : ZMod (p ^ 2)) * g) := by
    rw [mul_comm a p, pow_mul, hg_eq]
    exact add_pow_of_sq_zero hp2 a
  have hc := congrArg (fun f => f.coeff (b * p)) hpow
  have hlhs : ((1 + X : (ZMod (p ^ 2))[X]) ^ (a * p)).coeff (b * p) =
      ((a * p).choose (b * p) : ZMod (p ^ 2)) := by
    rw [add_comm (1 : (ZMod (p ^ 2))[X]) X, add_pow, Polynomial.finsetSum_coeff]
    by_cases hba : b * p ≤ a * p
    · rw [Finset.sum_eq_single (b * p)]
      · simp
      · intro j _ hjb
        rw [one_pow, mul_one, mul_comm (X ^ j), ← Polynomial.C_eq_natCast,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hjb), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hba)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ a * p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, mul_one, mul_comm (X ^ j), ← Polynomial.C_eq_natCast,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  have hrhs1 : ((1 + X ^ p : (ZMod (p ^ 2))[X]) ^ a).coeff (b * p) =
      (a.choose b : ZMod (p ^ 2)) := by
    rw [add_comm (1 : (ZMod (p ^ 2))[X]) (X ^ p), add_pow, Polynomial.finsetSum_coeff]
    by_cases hba : b ≤ a
    · rw [Finset.sum_eq_single b]
      · simp [← pow_mul, mul_comm p b]
      · intro j _ hjb
        rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (p * j)),
          ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : b * p ≠ p * j := fun h => hjb (Nat.mul_right_cancel hp.pos (by linarith))
        rw [if_neg hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hba)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (p * j)),
        ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : b * p ≠ p * j := fun h => by
        have := Nat.mul_right_cancel hp.pos (by linarith : j * p = b * p); omega
      rw [if_neg hne, mul_zero]
  have hrhs2 : ((a : (ZMod (p ^ 2))[X]) * (1 + X ^ p) ^ (a - 1) *
      (C (p : ZMod (p ^ 2)) * g)).coeff (b * p) = 0 := by
    have hrearr : (a : (ZMod (p ^ 2))[X]) * (1 + X ^ p) ^ (a - 1) *
        (C (p : ZMod (p ^ 2)) * g) =
        (C ((a * p : ℕ) : ZMod (p ^ 2)) * (1 + X ^ p) ^ (a - 1)) * g := by
      rw [Nat.cast_mul, map_mul, Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]; ring
    rw [hrearr]
    apply coeff_mul_eq_zero_of_dvd (p := p)
    · intro i hi; rw [Polynomial.coeff_C_mul, coeff_one_add_X_pow_pow_eq_zero hi, mul_zero]
    · exact hg_zero
    · exact ⟨b, mul_comm b p⟩
  rw [hlhs, Polynomial.coeff_add, hrhs1, hrhs2, add_zero] at hc
  exact hc
end SunCluster

namespace SunCluster

lemma sparse {p : ℕ} (hp : p.Prime) (a : ℕ) :
    red (p^2) (P (a*p)) = (red (p^2) (P a)).comp (X^p) := by
  let : Fact p.Prime := ⟨hp⟩
  let f (n k : ℕ) := C (wt n k : ZMod (p^2)) * (X : (ZMod (p^2))[X])^(n-k)
  have he (n : ℕ) : red (p^2) (P n) = ∑ k ∈ range (n+1), f n k := by
    simp [f, red, Pdesc, Polynomial.map_sum]
  have hsum : ∑ k ∈ range (a*p+1), f (a*p) k =
      ∑ k ∈ range ((a+1)*p), f (a*p) k := by
    apply sum_subset (range_mono (by rw [Nat.succ_mul]; have := hp.pos; omega))
    intro k _ h
    simp only [mem_range] at h
    simp [f, wt, Nat.choose_eq_zero_of_lt (by omega : a*p<k)]
  rw [he, he, hsum, blocks, Polynomial.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
  · have hc : (wt (a*p) (i*p) : ZMod (p^2)) = (wt a i : ZMod (p^2)) := by
      have e := (choose_mul_prime_modEq_sq hp a i).pow 2
      have u := choose_mul_prime_modEq_sq hp (2*i) i
      rw [mul_assoc] at u
      rw [wt, wt, Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (e.mul u)
    simp only [f, Nat.add_zero, hc, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul,
      Nat.mul_comm p (a-i), Nat.sub_mul]
  · intro j hj hj0
    rw [mem_range] at hj
    have hc : p ∣ (a*p).choose (i*p+j) := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=a*p) (k:=i*p+j)
      rw [Nat.mul_mod_left, Nat.add_comm (i*p), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hj, Nat.choose_eq_zero_of_lt (by omega : 0<j), zero_mul,
        Nat.add_comm j] at h
      exact Nat.modEq_zero_iff_dvd.mp h
    have hw : (wt (a*p) (i*p+j) : ZMod (p^2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc 2) _)
    simp only [f,hw,map_zero,zero_mul]

/-! Sparsely evaluate P_a(X^p) by inserting runs of p-1 zeros. -/

def inflate (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => List.replicate (p-1) 0 ++ x :: inflate p xs

lemma inflate_len {p : ℕ} (hp : 0 < p) (xs : List ℕ) :
    (inflate p xs).length = p * xs.length := by
  induction xs with
  | nil => simp [inflate]
  | cons x xs ih =>
    simp only [inflate, List.length_append, List.length_replicate, List.length_cons, ih,
      Nat.mul_succ]
    omega

lemma word_inflate {p : ℕ} (hp : 0 < p) (m : ℕ) (xs : List ℕ) :
    word m (inflate p xs) = (word m xs).comp (X^p) := by
  have hw (l : ℕ) (cs : List ℕ) : word m (List.replicate l 0 ++ cs) = word m cs := by
    induction l with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, word, ih]
  induction xs with
  | nil => simp [inflate, word]
  | cons x xs ih => rw [inflate, hw, word, word, inflate_len hp, ih, add_comp,
      mul_comp, C_comp, pow_comp, X_comp, pow_mul]

def rep (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k+1, r => rep f k (f r)

lemma rep_eq (f : ℕ → ℕ) (n : ℕ) : rep f n = f^[n] := by
  induction n with
  | zero => rfl
  | succ k ih => funext r; rw [rep, ih]; rfl

def skip (f : ℕ → ℕ) (l r : ℕ) :=
  let f2 := fun x => f (f x)
  let f4 := fun x => f2 (f2 x)
  let f8 := fun x => f4 (f4 x)
  let f16 := fun x => f8 (f8 x)
  let f32 := fun x => f16 (f16 x)
  rep f (l%32) (rep f32 (l/32) r)

lemma skip_eq (f : ℕ → ℕ) (l r : ℕ) : skip f l r = f^[l] r := by
  change rep f (l%32) (rep (f^[32]) (l/32) r) = _
  rw [rep_eq, rep_eq, ← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mod_add_div]

def sparseRun (p m b u f z : ℕ) (cs : List ℕ) : ℕ :=
  cs.foldl (fun r x => step m b u f z (skip (fun s => s%u*b+(s/u%m)*f) (p-1) r) x) 0

lemma sparseRun_eq (p m b u f z : ℕ) (cs : List ℕ) :
    sparseRun p m b u f z cs = run m b u f z (inflate p cs) := by
  let t (r : ℕ) := r%u * b + (r/u%m)*f
  have hzero (l r : ℕ) :
      (List.replicate l 0).foldl (step m b u f z) r = t^[l] r := by
    induction l generalizing r with
    | zero => rfl
    | succ i ih =>
      rw [List.replicate_succ, List.foldl_cons, ih]
      rw [show step m b u f z r 0 = t r by simp [step,t]]
      rfl
  unfold sparseRun run
  generalize (0:ℕ) = r
  induction cs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, inflate, List.foldl_append, hzero, List.foldl_cons, skip_eq, ih]

end SunCluster

namespace SunCluster

def cert (m a d len : ℕ) (u : List ℕ) (remainder : ℕ → ℕ) : Bool :=
  let w := len*(m*1+m*m)
  let b := w + u.length*(m*w+m*m) + 1
  clean m b d (reduceRow m b a (remainder b) u) a

lemma cert_sound {m a d : ℕ} (hm : 0 < m) (ha : 0 < a) {u cs : List ℕ}
    (h : cert m a d cs.length u (fun b => reduceRow m b a 1 cs) = true) :
    red m (P a) ∣ word m u * word m cs - C (d : ZMod m) := by
  let w := cs.length*(m*1+m*m)
  let b := w + u.length*(m*w+m*m) + 1
  have hw : w < b := by unfold b; omega
  let one : ℕ → ℕ := fun i => if i=0 then 1 else 0
  have hone : ∀ i < a, one i ≤ 1 := by intro i _; unfold one; split <;> omega
  have en : num b a one = 1 := by
    simp [num, one, ha]
  have ev : vec m a one = 1 := by
    simp [vec, one, ha]
  have h1 := reduceRow_sound hm ha hone cs (b:=b) hw
  rw [en, ev, mul_one (word m cs)] at h1
  obtain ⟨r, hr, er, dr⟩ := h1
  have h2 := reduceRow_sound (z:=r) (d:=w) hm ha hr u (b:=b) (by unfold b; omega)
  obtain ⟨s, hs, es, ds⟩ := h2
  change clean m b d (reduceRow m b a (reduceRow m b a 1 cs) u) a = true at h
  rw [er, es] at h
  have vs := clean_sound ha (r:=s) (fun i hi => lt_of_le_of_lt (hs i hi) (by unfold b; omega)) h
  rw [vs] at ds
  convert dvd_add (dvd_mul_of_dvd_right dr (word m u)) ds using 1
  ring

def verify (n p : ℕ) (u : List ℕ) : Bool :=
  let m := p^2
  let a := n/p
  if a=1 then primary p (n%p) (u.headD 0)
  else if n%p=0 then
    cert m a p (p*(a+1)) u (fun b =>
      sparseRun p m b (b^(a-1)) (pack b (negRow m a)) 1 (row a))
  else
    cert m a p (n+1) u (fun b => reduceRow m b a 1 (row n))

lemma verify_sound {n p : ℕ} {u : List ℕ} (hp : p.Prime) (ha : 0 < n/p)
    (h : verify n p u = true) :
    ∃ U : ℤ[X], red (p^2) (P (n/p)) ∣ red (p^2) (U * P n - C (p : ℤ)) := by
  have hn := Nat.div_add_mod n p
  simp only [verify] at h
  split at h
  · rename_i h1
    have H := primary_sound hp (Nat.mod_lt n hp.pos) h
    rw [h1, mul_one] at hn
    rw [h1]
    rw [hn] at H
    exact H
  have hm := pow_pos hp.pos 2
  obtain ⟨U, hU⟩ := red_surj (p^2) (word (p^2) u)
  refine ⟨U, ?_⟩
  rw [red_sub, red_mul, hU, show red (p^2) (C (p : ℤ)) = C (p : ZMod (p^2)) by simp [red]]
  split at h
  · rename_i hb
    have hlen : (inflate p (row (n/p))).length = p*(n/p+1) := by
      rw [inflate_len hp.pos, row_len]
    have hr (b : ℕ) : sparseRun p (p^2) b (b^(n/p-1)) (pack b (negRow (p^2) (n/p))) 1 (row (n/p)) =
        reduceRow (p^2) b (n/p) 1 (inflate p (row (n/p))) := sparseRun_eq _ _ _ _ _ _ _
    simp only [hr, ← hlen] at h
    have H := cert_sound hm ha h
    rw [word_inflate hp.pos, row_sound, ← sparse hp] at H
    rw [hb, add_zero, Nat.mul_comm p] at hn
    rw [hn] at H
    exact H
  · rw [← row_len] at h
    have H := cert_sound hm ha h
    rw [row_sound] at H
    exact H

end SunCluster

/- Binary lower bound and reciprocal transfer: from
reductions/oeis-a002893.R3.lean (@teamwong111), namespace changed.
This source also credits the mathematics.distributed.systems project,
OeisA002893.lean, Copyright (c) 2026, released under the Apache 2.0 license:
https://mathematics.distributed.systems/proofs/open-arithmetic-galois-domb/OeisA002893.lean -/

namespace SunCluster.Binary

lemma val_central_succ (n : ℕ) :
    padicValNat 2 (n+1) + padicValNat 2 (n+1).centralBinom =
      1 + padicValNat 2 n.centralBinom := by
  have hr := congrArg (padicValNat 2) (Nat.succ_mul_centralBinom_succ n)
  have ho : padicValNat 2 (2*n+1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  simpa only [padicValNat.mul (Nat.succ_ne_zero _) (Nat.centralBinom_ne_zero _),
    padicValNat.mul (show 2 * (2*n+1) ≠ 0 by positivity) (Nat.centralBinom_ne_zero _),
    padicValNat.mul (by decide : 2 ≠ 0) (show 2*n+1 ≠ 0 by omega), padicValNat_self,
    ho, add_zero] using hr

lemma val_central_bound {k n : ℕ} (h : k ≤ n) :
    padicValNat 2 n.centralBinom + k ≤ padicValNat 2 k.centralBinom + n := by
  induction n, h using Nat.le_induction with
  | base => omega
  | succ m h ih =>
    have := val_central_succ m
    omega

end SunCluster.Binary
open Polynomial Finset

namespace SunCluster.Binary

lemma central_digit_sum (n : ℕ) :
    padicValNat 2 n.centralBinom = (Nat.digits 2 n).sum := by
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (k := n) (n := n)
  have hd : (Nat.digits 2 (2*n)).sum = (Nat.digits 2 n).sum := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Nat.digits_base_mul (by decide : 1 < 2) (by omega : 0 < n)]
      simp
  rw [Nat.centralBinom_eq_two_mul_choose]
  rw [← two_mul n, hd] at h
  simpa using h

lemma val_central_twice (n : ℕ) : padicValNat 2 (2*n).centralBinom = padicValNat 2 n.centralBinom := by
  rw [central_digit_sum, central_digit_sum]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.digits_base_mul (by decide : 1 < 2) (by omega : 0 < n)]
    simp

lemma val_central_twice_add_one (n : ℕ) :
    padicValNat 2 (2*n+1).centralBinom = 1 + padicValNat 2 n.centralBinom := by
  have h := val_central_succ (2*n)
  rw [padicValNat.eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*n+1), zero_add, val_central_twice] at h
  exact h

lemma val_central_weight (r : ℕ) {n k : ℕ} (hk : k < n) (hd : 2^r ∣ n) :
    2^r * padicValNat 2 n.centralBinom + k ≤
      2^r * padicValNat 2 k.centralBinom + n := by
  induction r generalizing n k with
  | zero =>
    simpa using val_central_bound hk.le
  | succ r ih =>
    obtain ⟨t, ht⟩ := hd
    let m := 2^r * t
    have hn : n = 2*m := by rw [ht, pow_succ' 2 r, mul_assoc]
    have hm : 2^r ∣ m := ⟨t, rfl⟩
    rw [hn] at hk ⊢
    let l := k/2
    have hl : l < m := by dsimp [l]; omega
    have hi := ih hl hm
    have hcases : k = 2*l ∨ k = 2*l+1 := by dsimp [l]; omega
    rw [pow_succ' 2 r, val_central_twice]
    have hp : 0 < 2^r := by positivity
    rcases hcases with he | ho
    · rw [he, val_central_twice]
      nlinarith only [hi]
    · rw [ho, val_central_twice_add_one]
      nlinarith only [hi, hp]

lemma val_central_gap {n k d r : ℕ} (hk : k < n) (hd : 2^r ∣ n) (hlt : d < 2^r) :
    d * padicValNat 2 n.centralBinom < d * padicValNat 2 k.centralBinom + (n-k) := by
  have h := val_central_weight r hk hd
  by_cases hc : padicValNat 2 n.centralBinom ≤ padicValNat 2 k.centralBinom
  · have := Nat.mul_le_mul_left d hc
    omega
  · let e := padicValNat 2 n.centralBinom - padicValNat 2 k.centralBinom
    have he : e + padicValNat 2 k.centralBinom = padicValNat 2 n.centralBinom := by dsimp [e]; omega
    have he0 : 0 < e := by dsimp [e]; omega
    rw [← he, mul_add] at h ⊢
    have := Nat.mul_lt_mul_of_pos_right hlt he0
    omega

/-- Expand the power of a sum. The strict valuation gain from each chosen
term adds up to a full extra factor of two in every product. -/
lemma sum_power_dvd {R : Type*} [CommRing R] {a : R} {d s : ℕ} (hd : 0 < d)
    (ha : (2 : R) ∣ a^d) (t : Finset ℕ) (c : ℕ → R) (v : ℕ → ℕ)
    (hc : ∀ j ∈ t, (2 : R)^(v j) ∣ c j)
    (hv : ∀ j ∈ t, d*s < d*v j + j) :
    (2 : R)^(d*s+1) ∣ (∑ j ∈ t, c j * a^j)^d := by
  classical
  rw [Finset.sum_pow']
  apply Finset.dvd_sum
  intro p hp
  have hp' (i : Fin d) := Fintype.mem_piFinset.mp hp i
  let V := ∑ i : Fin d, v (p i)
  let J := ∑ i : Fin d, p i
  have hE : d*(d*s+1) ≤ d*V + J := by
    have he := Finset.sum_le_sum (s := (univ : Finset (Fin d)))
      (fun i _ => Nat.succ_le_iff.mpr (hv (p i) (hp' i)))
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
      ← Finset.mul_sum, V, J] using he
  have hbound : d*s+1 ≤ V+J/d := by
    by_cases hh : d*s+1 ≤ V
    · exact hh.trans (Nat.le_add_right _ _)
    · let e := d*s+1-V
      have hsum : e+V=d*s+1 := by dsimp [e]; omega
      rw [← hsum, mul_add] at hE
      have hdiv : e ≤ J/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
      omega
  have hC : (2 : R)^V ∣ ∏ i : Fin d, c (p i) := by
    simpa only [V, prod_pow_eq_pow_sum] using
      (Finset.prod_dvd_prod_of_dvd (s := (univ : Finset (Fin d)))
        (fun i => (2 : R)^(v (p i))) (fun i => c (p i)) (fun i _ => hc _ (hp' i)))
  have hA : (2 : R)^(J/d) ∣ a^J := by
    have h1 := pow_dvd_pow_of_dvd ha (J/d)
    rw [← pow_mul] at h1
    exact h1.trans (pow_dvd_pow a (Nat.mul_div_le J d))
  apply (pow_dvd_pow (2 : R) hbound).trans
  rw [pow_add, prod_mul_distrib, prod_pow_eq_pow_sum]
  exact mul_dvd_mul hC hA

lemma root_power {q : ℤ[X]} {d : ℕ}
    (hmod : q.map (Int.castRingHom (ZMod 2)) = X^d) :
    (2 : AdjoinRoot q) ∣ (AdjoinRoot.root q)^d := by
  have h : C (2 : ℤ) ∣ X^d-q := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    have hz : (X^d-q).map (Int.castRingHom (ZMod 2)) = 0 := by simp [hmod]
    simpa using congrArg (fun f : (ZMod 2)[X] => f.coeff i) hz
  simpa [map_ofNat] using map_dvd (AdjoinRoot.mk q) h

lemma scalar_dvd {q : ℤ[X]} (hm : q.Monic) (hd : 0 < q.natDegree) {a b : ℤ}
    (h : (a : AdjoinRoot q) ∣ (b : AdjoinRoot q)) : a ∣ b := by
  obtain ⟨w, hw⟩ := h
  refine ⟨((AdjoinRoot.modByMonicHom hm) w).coeff 0, ?_⟩
  have hr : (AdjoinRoot.mk q) (C b) = a • w := by simpa [zsmul_eq_mul] using hw
  have hr' := congrArg (fun z => ((AdjoinRoot.modByMonicHom hm) z).coeff 0) hr
  have hb : (C b : ℤ[X]) %ₘ q = C b := (modByMonic_eq_self_iff hm).mpr
    (lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp hd))
  simp only [AdjoinRoot.modByMonicHom_mk, hb, coeff_C_zero, map_smul, coeff_smul] at hr'
  simpa [zsmul_eq_mul] using hr'

/-- A monic factor reducing to X^d cannot have positive degree below the
largest power of two dividing the degree of the original polynomial. -/
lemma small_degree_not_dvd {n r d : ℕ} (hd : 2^r ∣ n) (hdpos : 0 < d) (hlt : d < 2^r)
    {q : ℤ[X]} (hm : q.Monic) (hdeg : q.natDegree = d)
    (hmod : q.map (Int.castRingHom (ZMod 2)) = X^d) :
    ¬ q ∣ ∑ j ∈ range (n+1), C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j := by
  intro h
  let s := padicValNat 2 n.centralBinom
  let a := AdjoinRoot.root q
  let c (j : ℕ) : AdjoinRoot q := ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : AdjoinRoot q)
  let v (j : ℕ) := padicValNat 2 (n-j).centralBinom
  let terms := (range (n+1)).erase 0
  have hw (j : ℕ) (hj : j ∈ terms) : d*s < d*v j+j := by
    have hjn : j ≤ n := by simpa using (mem_of_mem_erase hj : j ∈ range (n+1))
    have hjpos : j ≠ 0 := ne_of_mem_erase hj
    have hv := val_central_gap (k := n-j) (n := n) (by omega) hd hlt
    simpa only [s, v, Nat.sub_sub_self hjn] using hv
  have hc (j : ℕ) (_ : j ∈ terms) : (2 : AdjoinRoot q)^(v j) ∣ c j := by
    have hB : (2 : AdjoinRoot q) ^ padicValNat 2 (n-j).centralBinom ∣
        ((n-j).centralBinom : AdjoinRoot q) := by
      exact_mod_cast (map_dvd (Nat.castRingHom (AdjoinRoot q)) (pow_padicValNat_dvd (p:=2) (n:=(n-j).centralBinom)))
    simpa [c, v] using dvd_mul_of_dvd_right hB ((n.choose (n-j):AdjoinRoot q)^2)
  have hrest := sum_power_dvd hdpos (root_power hmod) terms c v hc hw
  have hsum : ∑ j ∈ range (n+1), c j * a^j = 0 := by
    simpa [c, a] using (AdjoinRoot.mk_eq_zero (f := q)).mpr h
  have hadd := sum_erase_add (range (n+1)) (fun j => c j * a^j) (by simp : 0 ∈ range (n+1))
  rw [hsum] at hadd
  have hrest' : ∑ j ∈ terms, c j * a^j = -(n.centralBinom : AdjoinRoot q) := by
    simpa only [terms, c, Nat.sub_zero, Nat.choose_self, one_pow, one_mul, pow_zero, mul_one]
      using eq_neg_of_add_eq_zero_left hadd
  change (2 : AdjoinRoot q)^(d*s+1) ∣ (∑ j ∈ terms, c j * a^j)^d at hrest
  rw [hrest', neg_pow, IsUnit.dvd_mul_left (IsUnit.pow d isUnit_neg_one)] at hrest
  have hi : ((2^(d*s+1) : ℕ) : ℤ) ∣ (n.centralBinom^d : ℕ) := by
    apply scalar_dvd hm (by omega)
    simpa using hrest
  have hn : 2^(padicValNat 2 (n.centralBinom^d)+1) ∣ n.centralBinom^d := by
    rw [padicValNat.pow]
    exact_mod_cast hi
  exact pow_succ_padicValNat_not_dvd (p := 2) (pow_ne_zero d (Nat.centralBinom_ne_zero n)) hn

end SunCluster.Binary

open Polynomial Finset
namespace SunCluster.Binary

lemma lift_reverse_factor {F : ℤ[X]} {G q : ℚ[X]} {n : ℕ}
    (hF : F.Monic) (hfr : F.map (algebraMap ℤ ℚ) = G.reverse)
    (h2 : F.map (Int.castRingHom (ZMod 2)) = X ^ n)
    (hG : G.coeff 0 ≠ 0) (hdvd : q ∣ G) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = q.natDegree ∧
      P.map (Int.castRingHom (ZMod 2)) = X ^ q.natDegree ∧ P ∣ F := by
  obtain ⟨s, hs⟩ := hdvd
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [hs, mul_coeff_zero] at hG
    exact left_ne_zero_of_mul hG
  have hrev : q.reverse ∣ F.map (algebraMap ℤ ℚ) :=
    ⟨s.reverse, by rw [hfr, hs, reverse_mul_of_domain]⟩
  have hqn : q.reverse ≠ 0 := ne_zero_of_dvd_ne_zero (hF.map _).ne_zero hrev
  let u := q.reverse * C q.reverse.leadingCoeff⁻¹
  have um : u.Monic := monic_mul_leadingCoeff_inv hqn
  have ua : Associated u q.reverse :=
    (associated_mul_isUnit_left_iff (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hqn)).isUnit)).mpr (Associated.refl _)
  have ud : u ∣ F.map (algebraMap ℤ ℚ) := ua.dvd_iff_dvd_left.mpr hrev
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hF ud
  rw [um.leadingCoeff, C_1, mul_one] at hP
  have pm : P.Monic := monic_of_injective (IsFractionRing.injective ℤ ℚ) (hP ▸ um)
  have pd : P ∣ F := hF.dvd_of_fraction_map_dvd_fraction_map pm (hP ▸ ud)
  have hd : P.natDegree = q.natDegree := by
    rw [← pm.natDegree_map (algebraMap ℤ ℚ), hP]
    dsimp only [u]
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hqn)), reverse_natDegree,
      natTrailingDegree_eq_zero.mpr (.inr hq0), Nat.sub_zero]
  refine ⟨P, pm, hd, ?_, pd⟩
  have div := map_dvd (Int.castRingHom (ZMod 2)) pd
  rw [h2] at div
  obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow (prime_X (R := ZMod 2)) n).mp div
  have eq := eq_of_monic_of_associated (pm.map _) (monic_X_pow k) hassoc
  have hk := congrArg natDegree eq
  rw [pm.natDegree_map, natDegree_X_pow, hd] at hk
  rwa [hk]

lemma reverse_factor (n : ℕ) {q : ℚ[X]}
    (hq : q ∣ ∑ k ∈ range (n+1), C ((n.choose k ^ 2 * (2*k).choose k : ℕ) : ℚ) * X^k) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = q.natDegree ∧
      P.map (Int.castRingHom (ZMod 2)) = X ^ q.natDegree ∧
      P ∣ ∑ j ∈ range (n+1), C ((n.choose (n-j)^2 * (n-j).centralBinom : ℕ) : ℤ) * X^j := by
  let A (k : ℕ) := n.choose k ^ 2 * k.centralBinom
  let F : ℤ[X] := ∑ j ∈ range (n+1), C (A (n-j) : ℤ) * X^j
  let G : ℚ[X] := ∑ k ∈ range (n+1), C (A k : ℚ) * X^k
  have hcf (k : ℕ) : F.coeff k = if k ≤ n then (A (n-k) : ℤ) else 0 := by
    dsimp only [F]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  have hcg (k : ℕ) : G.coeff k = if k ≤ n then (A k : ℚ) else 0 := by
    dsimp only [G]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  have hz : A 0 = 1 := by simp [A]
  have hdF : F.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [hcf,hi.not_ge]) (by simp [hcf,hz])
  have hdG : G.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [hcg,hi.not_ge])
    (by simpa [hcg,A] using (Nat.centralBinom_pos n).ne')
  have hm : F.Monic := by rw [Monic, ← coeff_natDegree, hdF, hcf]; simp [hz]
  have hr : F.map (algebraMap ℤ ℚ) = G.reverse := by
    ext k
    rw [coeff_map, hcf, coeff_reverse, hdG]
    by_cases hk : k ≤ n
    · rw [if_pos hk, revAt_le hk, hcg, if_pos (Nat.sub_le _ _)]
      simp
    · rw [if_neg hk, revAt_eq_self_of_lt (by omega), hcg, if_neg hk, map_zero]
  have hmod : F.map (Int.castRingHom (ZMod 2)) = X ^ n := by
    ext k
    rw [coeff_map, hcf, coeff_X_pow]
    by_cases hk : k = n
    · subst k; simp [hz]
    by_cases hkn : k ≤ n
    · have hd : 2 ∣ A (n-k) :=
        dvd_mul_of_dvd_right (Nat.two_dvd_centralBinom_of_one_le (by omega)) _
      simpa [hk, hkn] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
    · simp [hk, hkn]
  exact lift_reverse_factor hm hr hmod (by simp [hcg,hz]) hq

end SunCluster.Binary
open Polynomial Finset OMA.S_oeis_a002893

namespace SunCluster

lemma g_natDegree (n : ℕ) : (g n).natDegree = n := by
  have hc (i : ℕ) : (g n).coeff i =
      if i ≤ n then (((n.choose i)^2 * (2*i).choose i : ℕ) : ℚ) else 0 := by
    simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by simp [hc, hi.not_ge])
  · simpa [hc] using (Nat.choose_pos (show n ≤ 2*n by omega)).ne'

end SunCluster

namespace SunCluster

/- Trial division up to 100 suffices for the primes used here. -/
def primeCheck (p : ℕ) :=
  decide (2 ≤ p ∧ p < 101^2) &&
    (List.range 101).all (fun i => decide (i < 2 ∨ p < i^2 ∨ ¬ i ∣ p))

lemma primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  rw [primeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo,hhi⟩,ht⟩ := h
  by_contra hn
  have hm := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have he := Nat.minFac_prime (by omega : p ≠ 1)
  have hl := he.two_le
  have hd := Nat.minFac_dvd p
  have hu : p.minFac < 101 := by nlinarith
  have hv := List.all_eq_true.mp ht p.minFac (List.mem_range.mpr hu)
  rw [decide_eq_true_eq] at hv
  exact hv.elim (not_lt.mpr hl) (fun u => u.elim (not_lt.mpr hm) (fun v => v hd))

end SunCluster

namespace SunCluster

/-! A final linear factor can be excluded cheaply by evaluating the two
small Lucas factors, instead of evaluating the original large polynomial. -/

def value (m x : ℕ) : List ℕ → ℕ
  | [] => 0
  | c::cs => (c*x^cs.length + value m x cs) % m

lemma value_sound (m x : ℕ) (cs : List ℕ) :
    (value m x cs : ZMod m) = (word m cs).eval (x : ZMod m) := by
  induction cs with
  | nil => simp [value, word]
  | cons c cs ih => simp [value, word, ZMod.natCast_mod, ih]

def rootFree (n p : ℕ) :=
  (List.range p).all fun i =>
    (value p i (row (n/p)) * value p i (row (n%p))) % p != 0

lemma lucas (n p : ℕ) [Fact p.Prime] (hb : n%p*2 < p) :
    red p (P n) = red p (P (n/p))^p * red p (P (n%p)) := by
  have he := lucas_product (a:=n/p) hb
  rw [Nat.mul_comm (n/p) p, Nat.div_add_mod] at he
  exact he

lemma rootFree_sound {n p : ℕ} (hp : p.Prime) (hb : n%p*2 < p)
    (h : rootFree n p = true) (x : ZMod p) : ¬(red p (P n)).IsRoot x := by
  let : Fact p.Prime := ⟨hp⟩
  have hv := List.all_eq_true.mp h x.val (List.mem_range.mpr (ZMod.val_lt x))
  rw [bne_iff_ne] at hv
  intro hx
  apply hv
  apply Nat.mod_eq_zero_of_dvd
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, value_sound, value_sound,
    row_sound, row_sound, ZMod.natCast_zmod_val]
  rw [IsRoot, lucas n p hb, eval_mul, eval_pow, ZMod.pow_card] at hx
  exact hx

/-! For the two residual quadratic tests use an explicit inverse of
X^(p²) - X modulo P_b over the finite field. -/

def quadWord (p : ℕ) := 1 :: (List.replicate (p^2-2) 0 ++ [p-1, 0])

lemma quadWord_sound {p : ℕ} (hp : p.Prime) :
    word p (quadWord p) = (X : (ZMod p)[X])^(p^2)-X := by
  have hw (l : ℕ) (cs : List ℕ) : word p (List.replicate l 0 ++ cs) = word p cs := by
    induction l with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, word, ih]
  have h2 := hp.two_le
  have hlen : (List.replicate (p^2-2) 0 ++ [p-1,0] : List ℕ).length = p^2 := by
    rw [List.length_append, List.length_replicate]
    exact Nat.sub_add_cancel (by nlinarith : 2 ≤ p^2)
  rw [quadWord, word, hlen, hw, word, word, word]
  simp [Nat.cast_sub hp.one_lt.le]
  ring

def quadFree (p b : ℕ) (v : List ℕ) :=
  cert p b 1 (quadWord p).length v (fun z => reduceRow p z b 1 (quadWord p))

lemma quadFree_sound {p b : ℕ} {v : List ℕ} (hp : p.Prime) (hb : 0 < b)
    (h : quadFree p b v = true) {A : ℤ[X]} (hm : A.Monic)
    (hpos : 0 < A.natDegree) (hdeg : A.natDegree ≤ 2)
    (hd : red p A ∣ red p (P b)) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have H := cert_sound (cs:=quadWord p) (u:=v) hp.pos hb h
  rw [quadWord_sound hp, Nat.cast_one, map_one] at H
  have he : (red p A).natDegree = A.natDegree := hm.natDegree_map _
  obtain ⟨R, hr, hR⟩ := exists_irreducible_of_natDegree_ne_zero
    (show (red p A).natDegree ≠ 0 by omega)
  have hlo := Irreducible.natDegree_pos hr
  have hhi := natDegree_le_of_dvd hR (show red p A ≠ 0 from (hm.map _).ne_zero)
  have hdiv : R.natDegree ∣ 2 := by
    rcases (show R.natDegree=1 ∨ R.natDegree=2 by omega) with he'|he' <;> simp [he']
  have hf := hr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hdiv
  rw [Nat.card_zmod] at hf
  have h1 := dvd_mul_of_dvd_right hf (word p v)
  have h2 := hR.trans (hd.trans H)
  exact hr.not_isUnit (isUnit_of_dvd_one ((dvd_sub_right h1).mp h2))

inductive EndTest where
  | binary (r : ℕ)
  | one (p : ℕ)
  | two (p : ℕ) (u v : List ℕ)

abbrev Chain := List (ℕ × List ℕ)

def accepts (n : ℕ) (e : EndTest) : ℕ → Chain → Bool
  | d, [] => match e with
    | .binary r => decide (2^r ∣ n ∧ d < 2^r)
    | .one p => decide (d ≤ 1 ∧ primeCheck p = true ∧ n%p*2 < p) && rootFree n p
    | .two p u v =>
      decide (d ≤ 2 ∧ primeCheck p = true ∧ 0 < n/p ∧ d < p ∧ 0 < n%p ∧ n%p*2 < p) &&
        verify n p u && quadFree p (n%p) v
  | d, (p,u)::tail =>
      decide (primeCheck p = true ∧ 0 < n/p ∧ d < p ∧ n%p*2 < p) &&
        verify n p u && accepts n e (n%p) tail

lemma support {n p : ℕ} {A : ℤ[X]} {u : List ℕ} (hp : p.Prime) (ha : 0 < n/p)
    (hb : n%p*2 < p) (hv : verify n p u = true) (hm : A.Monic) (hdiv : A ∣ P n)
    (hs : A.natDegree < p) : red p A ∣ red p (P (n%p)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨U,hU⟩ := verify_sound hp ha hv
  exact cluster_support hp hm (Pmd (n/p)).1 hdiv hs (lucas n p hb) hU

lemma excludes {n d : ℕ} {e : EndTest} {chain : Chain} {A : ℤ[X]} (hm : A.Monic)
    (hdiv : A ∣ P n) (hmod : red 2 A = X^A.natDegree) (hpos : 0 < A.natDegree)
    (hdeg : A.natDegree ≤ d) (h : accepts n e d chain = true) : False := by
  induction chain generalizing d with
  | nil =>
    cases e with
    | binary r =>
      simp only [accepts, decide_eq_true_eq] at h
      exact Binary.small_degree_not_dvd h.1 hpos (hdeg.trans_lt h.2) hm rfl hmod hdiv
    | one p =>
      simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hs,hp,hb⟩,he⟩ := h
      have hp := primeCheck_sound hp
      let : Fact p.Prime := ⟨hp⟩
      have ha := hm.map (Int.castRingHom (ZMod p))
      have hd : (red p A).natDegree = 1 :=
        (hm.natDegree_map _).trans (by omega)
      obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq ha.ne_zero).mpr hd)
      exact rootFree_sound hp hb he x (hx.dvd (Polynomial.map_dvd _ hdiv))
    | two p u v =>
      simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hs,hp,ha,hlt,hb0,hb⟩,hv⟩,hx⟩ := h
      have hp := primeCheck_sound hp
      exact quadFree_sound hp hb0 hx hm hpos (hdeg.trans hs)
        (support hp ha hb hv hm hdiv (hdeg.trans_lt hlt))
  | cons edge tail ih =>
    obtain ⟨p,u⟩ := edge
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp,ha,hd,hb⟩,hv⟩,ht⟩ := h
    have hp := primeCheck_sound hp
    let : Fact p.Prime := ⟨hp⟩
    have H := support hp ha hb hv hm hdiv (hdeg.trans_lt hd)
    have hG := (Pmd (n%p)).1
    have hi := natDegree_le_of_dvd H (show red p (P (n%p)) ≠ 0 from (hG.map _).ne_zero)
    rw [red, hm.natDegree_map, red, hG.natDegree_map, (Pmd _).2] at hi
    exact ih hi ht

lemma checked {n : ℕ} (e : EndTest) (chain : Chain)
    (h : (decide (0 < n) && accepts n e (n/2) chain) = true) : Irreducible (g n) := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hdeg := g_natDegree n
  have hp : 0 < (g n).natDegree := by omega
  apply (irreducible_iff_lt_natDegree_lt (ne_zero_of_natDegree_gt hp)
    (not_isUnit_of_natDegree_pos _ hp)).mpr
  intro f _hf hfdeg hfdiv
  rw [mem_Ioc, hdeg] at hfdeg
  obtain ⟨A, hm, ha, hmod, hdiv⟩ := Binary.reverse_factor n hfdiv
  rw [← ha] at hfdeg hmod
  exact excludes hm (n:=n) hdiv hmod hfdeg.1 hfdeg.2 h.2

end SunCluster

namespace SunCluster

/-! A ticket gives either an excluded prime power or a complete degree
certificate. Each list covers consecutive integers starting at the indicated
lower endpoint. -/

inductive Ticket where
  | power (p r : ℕ)
  | solve (e : EndTest) (chain : Chain)

def Ticket.valid (n : ℕ) : Ticket → Bool
  | .power p r => decide (primeCheck p = true ∧ n = p^(r+1))
  | .solve e chain => decide (0 < n) && accepts n e (n/2) chain

def allValid : ℕ → List Ticket → Bool
  | _, [] => true
  | l, t::ts => t.valid l && allValid (l+1) ts

abbrev Scope (l u : ℕ) : Prop :=
  ∀ n : ℕ, l ≤ n → n < u → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) → Irreducible (g n)

lemma certify (l : ℕ) (ts : List Ticket) (h : allValid l ts = true) : Scope l (l+ts.length) := by
  intro n hl hu hn
  induction ts generalizing l with
  | nil => simp at hu; omega
  | cons t ts ih =>
    rw [allValid, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hl with rfl | hlt
    · obtain ⟨ht,_⟩ := h
      cases t with
      | power p r =>
        rw [Ticket.valid, decide_eq_true_eq] at ht
        exact (hn p r (primeCheck_sound ht.1) ht.2).elim
      | solve e chain => exact checked e chain ht
    · rw [List.length_cons] at hu
      exact ih (l+1) h.2 hlt (by omega)

lemma append {l m u : ℕ} (a : Scope l m) (b : Scope m u) : Scope l u := by
  intro n hl hu hn
  rcases lt_or_ge n m with hm | hm
  · exact a n hl hm hn
  · exact b n hm hu hn

end SunCluster

namespace SunCluster

/- A solve ticket lists its final test and the pairs (p, U) in order.
The digits of U are given from highest degree to lowest; when a=1 the
singleton gives a scalar before including the tail denominators. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block1001 : Scope 1001 1251 := by
  have b1001 : Scope 1001 1011 :=
    certify 1001 [
      .solve (.binary 0) [(997,[59]),(13,[9,10,5,10,5,4,0,0,0,0,0,3,0,8,6,3,6,3,5,0,0,0,0,0,3,0,5,7,10,7,10,8,0,0,0,0,0,12,0,8,6,3,6,3,5,0,0,0,0,0,5,0,7,2,1,2,1,6,0,0,0,0,0,2,0,6,11,12,11,12,7,0,0,0,0,0,4])],
      .solve (.binary 1) [(997,[791]),(167,[20,7,119,104,160,99])],
      .solve (.binary 0) [(997,[738]),(59,[10,4,13,36,36,2,0,31,27,32,28,4,5,43,17,12,25])],
      .solve (.binary 2) [(997,[452]),(251,[245,220,53,165])],
      .solve (.binary 0) [(997,[520]),(67,[11,7,24,63,10,48,33,35,36,13,44,59,19,17,64])],
      .solve (.binary 1) [(997,[188]),(503,[240,145])],
      .solve (.binary 0) [(997,[608]),(53,[26,6,4,24,12,16,17,39,44,26,41,30,35,22,31,23,31,10,19])],
      .solve (.binary 4) [(997,[880])],
      .power 1009 0,
      .solve (.binary 1) [(1009,[84])]] (by decide +kernel)
  have b1011 : Scope 1011 1021 :=
    certify 1011 [
      .solve (.binary 0) [(1009,[526]),(337,[195,240,157])],
      .solve (.binary 2) [(1009,[878])],
      .power 1013 0,
      .solve (.binary 1) [(1013,[422])],
      .solve (.binary 0) [(1013,[459]),(29,[2,6,3,8,1,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,12,6,16,2,0])],
      .solve (.binary 3) [(1013,[890])],
      .solve (.binary 0) [(1013,[187]),(113,[56,40,25,11,79,51,77,46,95])],
      .solve (.binary 1) [(1013,[677]),(509,[394,474])],
      .power 1019 0,
      .solve (.binary 2) [(1019,[934])]] (by decide +kernel)
  have b1021 : Scope 1021 1031 :=
    certify 1021 [
      .power 1021 0,
      .solve (.binary 1) [(1021,[85])],
      .solve (.binary 0) [(1021,[402]),(31,[28,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,16])],
      .power 2 9,
      .solve (.binary 0) [(1021,[95]),(41,[18,14,8,5,7,3,25,38,25,38,26,35,36,9,16,36,35,31,25,31,0,0,0,0,19])],
      .solve (.binary 1) [(1021,[368]),(41,[16,15,2,10,33,13,33,32,4,3,12,13,29,29,33,13,29,1,7,31,7,27,28,26,30])],
      .solve (.binary 0) [(1021,[283]),(79,[75,17,52,51,54,64,77,0,11,20,75,62,10])],
      .solve (.binary 2) [(1021,[553]),(257,[179,176,108,201])],
      .solve (.binary 0) [(1021,[57]),(257,[162,217,36,44]),(7,[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6])],
      .solve (.binary 1) [(1021,[206]),(103,[90,12,5,63,97,65,83,52,74,89])]] (by decide +kernel)
  have b1031 : Scope 1031 1041 :=
    certify 1031 [
      .power 1031 0,
      .solve (.binary 3) [(1031,[945])],
      .power 1033 0,
      .solve (.binary 1) [(1033,[86])],
      .solve (.binary 0) [(1033,[997]),(23,[3,12,22,7,9,7,16,4,13,19,3,0,0,0,0,0,0,0,0,0,0,0,0,6,1,21,14,18,14,9,8,3,15,6,0,0,0,0,0,0,0,0,0,0,19])],
      .solve (.binary 2) [(1033,[152])],
      .solve (.binary 0) [(1033,[914]),(61,[9,52,22,56,37,15,14,11,56,3,18,19,22,58,9,33,42])],
      .solve (.binary 1) [(1033,[559]),(173,[41,38,135,104,139,123])],
      .power 1039 0,
      .solve (.binary 4) [(1039,[606])]] (by decide +kernel)
  have b1041 : Scope 1041 1051 :=
    certify 1041 [
      .solve (.binary 0) [(1039,[108]),(347,[56,144,53])],
      .solve (.binary 1) [(1039,[524]),(521,[23,63])],
      .solve (.binary 0) [(1039,[72]),(149,[105,136,118,131,29,13,133])],
      .solve (.binary 2) [(1039,[173]),(29,[8,2,27,10,8,28,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,4,25,20,16,27,17])],
      .solve (.binary 0) [(1039,[150]),(19,[2,3,7,12,12,13,11,3,2,0,0,0,0,0,0,0,9,0,0,16,5,18,1,1,9,12,5,16,0,0,0,0,0,0,0,17,0,0,12,18,4,15,15,2,9,18,12,0,0,0,0,0,0,0,15])],
      .solve (.binary 1) [(1039,[228]),(523,[421,21])],
      .solve (.binary 0) [(1039,[326]),(349,[260,194,18])],
      .solve (.binary 3) [(1039,[748]),(131,[76,111,116,95,69,40,129,47])],
      .power 1049 0,
      .solve (.binary 1) [(1049,[437])]] (by decide +kernel)
  have b1051 : Scope 1051 1061 :=
    certify 1051 [
      .power 1051 0,
      .solve (.binary 2) [(1051,[613])],
      .solve (.binary 0) [(1051,[417]),(13,[5,2,3,0,0,0,0,0,0,0,0,0,0,9,1,7,0,0,0,0,0,0,0,0,0,0,3,9,6,0,0,0,0,0,0,0,0,0,0,12,10,3,0,0,0,0,0,0,0,0,0,0,9,1,2,0,0,0,0,0,0,0,0,0,0,3,9,9,0,0,0,0,0,0,0,0,0,0,5,2,12])],
      .solve (.binary 1) [(1051,[768]),(31,[29,4,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,8,3])],
      .solve (.binary 0) [(1051,[50]),(211,[108,39,103,56,169])],
      .solve (.binary 5) [(1051,[683])],
      .solve (.binary 0) [(1051,[1038]),(151,[32,55,4,85,145,18,129])],
      .solve (.binary 1) [(1051,[613]),(23,[19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16])],
      .solve (.binary 0) [(1051,[633]),(353,[13,63,157])],
      .solve (.binary 2) [(1051,[937]),(53,[45,22,43,37,12,28,6,12,26,29,9,50,1,4,37,18,25,1,30,27])]] (by decide +kernel)
  have b1061 : Scope 1061 1071 :=
    certify 1061 [
      .power 1061 0,
      .solve (.binary 1) [(1061,[442])],
      .power 1063 0,
      .solve (.binary 3) [(1063,[620])],
      .solve (.binary 0) [(1063,[404]),(71,[6,47,60,57,51,51,52,31,23,35,61,37,57,55,42])],
      .solve (.binary 1) [(1063,[989]),(41,[5,6,26,30,13,16,24,11,16,27,14,2,5,7,1,22,14,34,31,37,0,0,0,0,0,37])],
      .solve (.binary 0) [(1063,[934]),(97,[79,6,43,69,66,78,77,87,42,63,21])],
      .solve (.binary 2) [(1063,[975]),(89,[64,0,39,54,10,30,43,5,82,67,28,82])],
      .power 1069 0,
      .solve (.binary 1) [(1069,[89])]] (by decide +kernel)
  have b1071 : Scope 1071 1081 :=
    certify 1071 [
      .solve (.one 127) [(1069,[95]),(107,[25,88,53,71,70,14,4,33,102,101])],
      .solve (.binary 4) [(1069,[1007])],
      .solve (.binary 0) [(1069,[944]),(37,[33,27,4,31,27,35,3,22,30,19,24,1,9,11,22,5,15,3,0,0,0,0,0,0,0,0,0,0,24])],
      .solve (.binary 1) [(1069,[329]),(179,[85,171,38,47,177,13])],
      .solve (.binary 0) [(1069,[514]),(43,[19,12,4,15,1,32,12,3,27,36,18,18,25,34,22,0,13,25,3,16,32,0,0,0,32])],
      .solve (.binary 2) [(1069,[390]),(269,[58,110,157,208])],
      .solve (.binary 0) [(1069,[105]),(359,[36,130,218])],
      .solve (.binary 1) [(1069,[871]),(359,[205,264,106])],
      .solve (.binary 0) [(1069,[989]),(83,[63,33,0,16,41,79,30,5,24,27,40,66,4])],
      .solve (.binary 3) [(1069,[488]),(83,[39,74,20,58,60,33,46,2,60,43,1,53,67])]] (by decide +kernel)
  have b1081 : Scope 1081 1091 :=
    certify 1081 [
      .solve (.binary 0) [(1069,[105]),(47,[11,13,21,29,27,8,3,10,22,24,33,45,19,4,11,0,23,46,20,13,35,12,32])],
      .solve (.binary 1) [(1069,[1028]),(541,[435,40])],
      .solve (.binary 0) [(1069,[141]),(19,[17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8])],
      .solve (.binary 2) [(1069,[886]),(271,[99,118,44,106])],
      .solve (.binary 0) [(1069,[687]),(31,[16,16,7,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,14,12])],
      .solve (.binary 1) [(1069,[993]),(181,[177,118,2,89,152,125])],
      .power 1087 0,
      .solve (.binary 6) [(1087,[634])],
      .solve (.binary 0) [(1087,[1053]),(11,[5,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5])],
      .solve (.binary 1) [(1087,[835]),(109,[35,99,107,21,50,5,30,95,67,71])]] (by decide +kernel)
  have b1091 : Scope 1091 1101 :=
    certify 1091 [
      .power 1091 0,
      .solve (.binary 2) [(1091,[1000])],
      .power 1093 0,
      .solve (.binary 1) [(1093,[91])],
      .solve (.binary 0) [(1093,[226]),(73,[46,64,58,17,47,53,48,61,48,23,26,22,41,60,2])],
      .solve (.binary 3) [(1093,[198])],
      .power 1097 0,
      .solve (.binary 1) [(1097,[457])],
      .solve (.binary 0) [(1097,[5]),(157,[131,56,67,138,41,144,11])],
      .solve (.binary 2) [(1097,[36])]] (by decide +kernel)
  have b1101 : Scope 1101 1111 :=
    certify 1101 [
      .solve (.binary 0) [(1097,[187]),(367,[334,200,172])],
      .solve (.binary 1) [(1097,[967]),(29,[1,27,17,26,19,15,5,15,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,25,5,23,9,1,10,1,12])],
      .power 1103 0,
      .solve (.binary 4) [(1103,[1011])],
      .solve (.binary 0) [(1103,[1041]),(17,[11,14,4,8,0,2,11,15,0,0,0,0,0,7,0,0,0,11,14,4,8,0,2,11,15,0,0,0,0,0,4,0,0,0,16,8,12,7,0,6,16,11,0,0,0,0,0,13,0,0,0,16,8,12,7,0,6,16,11,0,0,0,0,0,1])],
      .solve (.binary 1) [(1103,[1036]),(79,[70,14,4,46,54,64,8,30,74,64,57,16,35,42])],
      .solve (.binary 0) [(1103,[788]),(41,[30,24,3,15,36,18,18,17,25,26,33,37,10,40,3,20,24,29,30,37,0,0,0,0,0,0,16])],
      .solve (.binary 2) [(1103,[306]),(277,[213,83,26,261])],
      .power 1109 0,
      .solve (.binary 1) [(1109,[462])]] (by decide +kernel)
  have b1111 : Scope 1111 1121 :=
    certify 1111 [
      .solve (.binary 0) [(1109,[578]),(101,[44,8,19,89,66,95,99,34,32,59,85])],
      .solve (.binary 3) [(1109,[329])],
      .solve (.binary 0) [(1109,[129]),(53,[8,26,8,26,28,11,20,21,34,24,15,36,32,11,20,17,29,33,45,42,33])],
      .solve (.binary 1) [(1109,[717]),(557,[210,70])],
      .solve (.binary 0) [(1109,[467]),(223,[69,163,121,222,100])],
      .solve (.binary 2) [(1109,[1013]),(31,[5,4,28,27,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,8,25,23,8])],
      .power 1117 0,
      .solve (.binary 1) [(1117,[93])],
      .solve (.binary 0) [(1117,[960]),(373,[196,169,173])],
      .solve (.binary 5) [(1117,[892])]] (by decide +kernel)
  have b1121 : Scope 1121 1131 :=
    certify 1121 [
      .solve (.binary 0) [(1117,[622]),(59,[33,44,31,3,25,3,23,19,51,53,42,36,44,5,29,45,22,8,0])],
      .solve (.binary 1) [(1117,[1056]),(17,[16,12,3,0,7,11,11,0,0,0,0,0,0,0,8,0,0,16,12,3,0,7,11,11,0,0,0,0,0,0,0,2,0,0,14,2,9,0,4,16,16,0,0,0,0,0,0,0,14,0,0,14,2,9,0,4,16,16,0,0,0,0,0,0,0,7])],
      .power 1123 0,
      .solve (.binary 2) [(1123,[655])],
      .solve (.binary 0) [(1123,[689]),(5,[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])],
      .solve (.binary 1) [(1123,[325]),(563,[457,413])],
      .solve (.binary 0) [(1123,[382]),(23,[13,21,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,7,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,11,7])],
      .solve (.binary 3) [(1123,[318])],
      .power 1129 0,
      .solve (.binary 1) [(1129,[94])]] (by decide +kernel)
  have b1131 : Scope 1131 1141 :=
    certify 1131 [
      .solve (.one 59) [(1129,[175]),(113,[49,10,4,107,108,36,71,50,111,48])],
      .solve (.binary 2) [(1129,[1120])],
      .solve (.binary 0) [(1129,[490]),(103,[38,24,47,56,95,51,87,56,84,3,97])],
      .solve (.binary 1) [(1129,[680]),(103,[11,9,80,52,52,47,71,99,60,67,48])],
      .solve (.binary 0) [(1129,[398]),(227,[121,129,202,101,161])],
      .solve (.binary 4) [(1129,[172])],
      .solve (.binary 0) [(1129,[379]),(379,[311,221,109])],
      .solve (.binary 1) [(1129,[792]),(569,[234,351])],
      .solve (.binary 0) [(1129,[198]),(67,[17,28,30,20,1,52,28,45,52,39,52,55,38,3,39,3,36])],
      .solve (.binary 2) [(1129,[386]),(19,[1,13,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,18,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,13,3])]] (by decide +kernel)
  have b1141 : Scope 1141 1151 :=
    certify 1141 [
      .solve (.binary 0) [(1129,[1123]),(163,[153,47,9,144,160,88,153])],
      .solve (.binary 1) [(1129,[88]),(571,[532,279])],
      .solve (.binary 0) [(1129,[601]),(127,[104,14,38,3,39,5,111,11,28])],
      .solve (.binary 3) [(1129,[1072]),(127,[46,122,67,40,37,53,61,82,39])],
      .solve (.binary 0) [(1129,[867]),(229,[11,134,18,149,217])],
      .solve (.binary 1) [(1129,[722]),(191,[174,6,107,123,86,40])],
      .solve (.binary 0) [(1129,[232]),(37,[33,23,21,3,5,2,27,32,16,7,34,1,33,36,7,8,32,30,0,0,0,0,0,0,0,0,0,0,0,0,3])],
      .solve (.binary 2) [(1129,[763]),(41,[11,13,19,31,4,19,26,7,3,38,8,29,3,0,3,4,18,29,23,23,0,0,0,0,0,0,0,16])],
      .solve (.binary 0) [(1129,[39]),(383,[85,14,351])],
      .solve (.binary 1) [(1129,[49]),(23,[11,22,18,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,15,6,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,17,16,4])]] (by decide +kernel)
  have b1151 : Scope 1151 1161 :=
    certify 1151 [
      .power 1151 0,
      .solve (.binary 7) [(1151,[1055])],
      .power 1153 0,
      .solve (.binary 1) [(1153,[96])],
      .solve (.one 157) [(1153,[1140]),(577,[31,363])],
      .solve (.binary 2) [(1153,[672])],
      .solve (.binary 0) [(1153,[860]),(89,[4,6,87,26,62,88,42,49,69,87,19,61,58])],
      .solve (.binary 1) [(1153,[550]),(193,[58,142,117,170,137,120])],
      .solve (.binary 0) [(1153,[226]),(61,[28,53,38,48,26,53,27,29,43,2,23,9,36,3,19,59,14,13,4])],
      .solve (.binary 3) [(1153,[424])]] (by decide +kernel)
  have b1161 : Scope 1161 1171 :=
    certify 1161 [
      .solve (.binary 0) [(1153,[791]),(43,[42,39,11,41,7,17,42,35,4,19,8,16,29,23,21,16,38,25,11,6,31,0,0,0,0,0,10])],
      .solve (.binary 1) [(1153,[791]),(83,[80,47,10,41,50,60,74,47,64,9,41,67,23,72])],
      .power 1163 0,
      .solve (.binary 2) [(1163,[1066])],
      .solve (.binary 0) [(1163,[247]),(233,[113,210,183,73,190])],
      .solve (.binary 1) [(1163,[164]),(53,[52,25,41,37,10,17,18,48,21,38,24,49,35,25,19,6,52,30,51,27,18,45])],
      .solve (.binary 0) [(1163,[858]),(389,[214,231,72])],
      .solve (.binary 4) [(1163,[1025])],
      .solve (.binary 0) [(1163,[967]),(167,[64,126,15,22,49,104,50])],
      .solve (.binary 1) [(1163,[488]),(167,[115,158,128,57,83,70,115])]] (by decide +kernel)
  have b1171 : Scope 1171 1181 :=
    certify 1171 [
      .power 1171 0,
      .solve (.binary 2) [(1171,[683])],
      .solve (.binary 0) [(1171,[56]),(23,[6,5,4,21,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,17,9,7,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,7,1,11,6])],
      .solve (.binary 1) [(1171,[653]),(587,[532,383])],
      .solve (.binary 0) [(1171,[723]),(47,[42,38,40,44,33,3,20,20,24,32,2,28,22,45,1,17,9,36,13,27,28,2,20,0,19])],
      .solve (.binary 3) [(1171,[931])],
      .solve (.binary 0) [(1171,[890]),(107,[14,78,74,38,92,14,7,87,23,87,0])],
      .solve (.binary 1) [(1171,[733]),(31,[4,2,13,29,11,25,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,4,26,27,22,19,20])],
      .solve (.binary 0) [(1171,[968]),(131,[87,96,89,43,57,61,45,78,19])],
      .solve (.binary 2) [(1171,[303]),(59,[34,34,33,32,51,8,48,46,53,23,23,46,36,41,29,30,39,43,17,9])]] (by decide +kernel)
  have b1181 : Scope 1181 1191 :=
    certify 1181 [
      .power 1181 0,
      .solve (.binary 1) [(1181,[492])],
      .solve (.binary 0) [(1181,[4]),(13,[10,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,10])],
      .solve (.binary 5) [(1181,[361])],
      .solve (.binary 0) [(1181,[580]),(79,[27,11,59,9,39,20,15,42,20,60,72,27,70,21,38])],
      .solve (.binary 1) [(1181,[475]),(593,[266,183])],
      .power 1187 0,
      .solve (.binary 2) [(1187,[1088])],
      .solve (.binary 0) [(1187,[298]),(41,[13,14,27,17,0,0,21,21,22,16,2,22,4,12,29,10,23,40,11,14,0,0,0,0,0,0,0,0,35])],
      .solve (.binary 1) [(1187,[852]),(17,[2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,16])]] (by decide +kernel)
  have b1191 : Scope 1191 1201 :=
    certify 1191 [
      .solve (.binary 0) [(1187,[653]),(397,[365,310,67])],
      .solve (.binary 3) [(1187,[184])],
      .power 1193 0,
      .solve (.binary 1) [(1193,[497])],
      .solve (.binary 0) [(1193,[940]),(239,[215,118,146,94,19])],
      .solve (.binary 2) [(1193,[941])],
      .solve (.binary 0) [(1193,[429]),(19,[12,0,5,2,16,4,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,14,17,3,18,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,4,13,9,14,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,5,2,16,14])],
      .solve (.binary 1) [(1193,[1044]),(599,[291,242])],
      .solve (.binary 0) [(1193,[588]),(109,[73,40,77,94,5,94,48,71,12,91,71])],
      .solve (.binary 4) [(1193,[851])]] (by decide +kernel)
  have b1201 : Scope 1201 1211 :=
    certify 1201 [
      .power 1201 0,
      .solve (.binary 1) [(1201,[100])],
      .solve (.binary 0) [(1201,[746]),(401,[35,157,324])],
      .solve (.binary 2) [(1201,[21])],
      .solve (.binary 0) [(1201,[723]),(241,[77,15,32,57,38])],
      .solve (.binary 1) [(1201,[79]),(67,[41,19,63,64,12,19,7,39,34,44,45,2,65,27,33,21,64,44])],
      .solve (.binary 0) [(1201,[1077]),(71,[59,24,26,50,42,0,39,7,5,1,68,36,38,30,31,46,30])],
      .solve (.binary 3) [(1201,[513])],
      .solve (.binary 0) [(1201,[920]),(31,[3,29,27,24,21,14,25,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,27,23,17,11,28,19,12])],
      .solve (.binary 1) [(1201,[859]),(11,[7,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10])]] (by decide +kernel)
  have b1211 : Scope 1211 1221 :=
    certify 1211 [
      .solve (.binary 0) [(1201,[169]),(173,[37,170,24,30,85,42,74])],
      .solve (.binary 2) [(1201,[170]),(101,[89,47,2,33,57,1,0,94,74,91,89,42])],
      .power 1213 0,
      .solve (.binary 1) [(1213,[101])],
      .solve (.one 163) [(1213,[212]),(607,[364,371])],
      .solve (.binary 6) [(1213,[108])],
      .power 1217 0,
      .solve (.binary 1) [(1217,[507])],
      .solve (.binary 0) [(1217,[674]),(53,[8,40,45,44,0,26,32,0,30,14,45,36,39,9,21,28,36,50,21,37,27,47,45])],
      .solve (.binary 2) [(1217,[516])]] (by decide +kernel)
  have b1221 : Scope 1221 1231 :=
    certify 1221 [
      .solve (.binary 0) [(1217,[986]),(37,[4,13,15,8,23,23,36,31,9,7,0,16,14,7,27,1,16,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8])],
      .solve (.binary 1) [(1217,[1127]),(47,[26,5,10,6,24,32,33,21,41,33,23,28,29,44,3,31,10,16,19,40,25,0,24,0,0,3])],
      .power 1223 0,
      .solve (.binary 3) [(1223,[1121])],
      .solve (.one 193) [(1223,[396]),(17,[4,4,12,16,11,12,10,14,6,5,7,3,11,12,10,14,6,14,16,13,13,3,11,12,10,14,6,5,7,3,11,12,10,14,3,2,15,8,8,1,15,4,9,16,2,13,8,1,15,4,9,4,7,11,11,3,11,12,10,14,6,5,7,3,11,12,10,14,14,13,14,1])],
      .solve (.binary 1) [(1223,[439]),(613,[392,495])],
      .solve (.binary 0) [(1223,[20]),(409,[369,207,210])],
      .solve (.binary 2) [(1223,[367]),(307,[289,249,26,303])],
      .power 1229 0,
      .solve (.binary 1) [(1229,[512])]] (by decide +kernel)
  have b1231 : Scope 1231 1241 :=
    certify 1231 [
      .power 1231 0,
      .solve (.binary 4) [(1231,[718])],
      .solve (.binary 0) [(1231,[677]),(137,[130,2,103,68,66,60,91,33,101])],
      .solve (.binary 1) [(1231,[438]),(617,[593,433])],
      .solve (.binary 0) [(1231,[756]),(19,[5,10,3,6,3,9,14,6,0,0,0,0,0,0,0,0,0,0,0,14,9,16,13,16,10,5,6,0,0,0,0,0,0,0,0,0,0,0,4,8,10,1,10,11,15,14,0,0,0,0,0,0,0,0,0,0,0,5,10,3,6,3,9,14,18])],
      .solve (.binary 2) [(1231,[108]),(103,[75,30,73,32,88,96,61,20,73,76,85,23])],
      .power 1237 0,
      .solve (.binary 1) [(1237,[103])],
      .solve (.binary 0) [(1237,[846]),(59,[53,57,32,22,19,34,8,0,49,26,13,58,48,11,43,54,14,50,34,36,1])],
      .solve (.binary 3) [(1237,[453])]] (by decide +kernel)
  have b1241 : Scope 1241 1251 :=
    certify 1241 [
      .solve (.binary 0) [(1237,[415]),(73,[43,59,44,72,37,44,54,37,68,25,67,23,49,67,36,36,15])],
      .solve (.binary 1) [(1237,[415]),(23,[18,7,4,12,22,4,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,10,9,4,15,9,1,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,19,1,3,17,1,18,7])],
      .solve (.binary 0) [(1237,[372]),(113,[90,100,109,112,78,32,75,16,108,69,40])],
      .solve (.binary 2) [(1237,[861]),(311,[54,284,58,202])],
      .solve (.binary 0) [(1237,[1097]),(83,[62,42,79,78,32,30,40,9,40,63,12,67,82,63,72])],
      .solve (.binary 1) [(1237,[240]),(89,[26,27,81,30,15,14,16,11,14,50,66,83,63,38])],
      .solve (.binary 0) [(1237,[1174]),(43,[30,38,16,8,21,26,41,31,32,6,29,28,18,27,12,34,41,32,26,15,37,0,0,0,0,0,0,0,30])],
      .solve (.binary 5) [(1237,[591])],
      .power 1249 0,
      .solve (.binary 1) [(1249,[104])]] (by decide +kernel)
  exact (append (append (append (append b1001 (append b1011 b1021)) (append b1031 (append b1041 b1051))) (append (append b1061 (append b1071 b1081)) (append b1091 (append b1101 b1111)))) (append (append (append b1121 (append b1131 b1141)) (append b1151 (append b1161 b1171))) (append (append b1181 (append b1191 b1201)) (append (append b1211 b1221) (append b1231 b1241)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block1251 : Scope 1251 1501 := by
  have b1251 : Scope 1251 1261 :=
    certify 1251 [
      .solve (.binary 0) [(1249,[760]),(139,[97,95,24,29,115,90,47,57,23])],
      .solve (.binary 2) [(1249,[808])],
      .solve (.binary 0) [(1249,[826]),(179,[46,5,144,109,58,135])],
      .solve (.binary 1) [(1249,[294]),(19,[12,13,0,18,15,8,3,8,8,0,0,0,0,0,0,0,0,0,0,7,6,0,1,4,11,16,11,3,0,0,0,0,0,0,0,0,0,0,2,18,0,3,12,14,10,14,2,0,0,0,0,0,0,0,0,0,0,12,13,0,18,15,8,3,8,3])],
      .solve (.binary 0) [(1249,[184]),(251,[235,139,17,38,214])],
      .solve (.binary 3) [(1249,[942])],
      .solve (.binary 0) [(1249,[640]),(419,[274,149,14])],
      .solve (.binary 1) [(1249,[641]),(37,[4,13,24,0,25,19,27,10,9,19,25,18,22,19,19,35,22,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7])],
      .power 1259 0,
      .solve (.binary 2) [(1259,[1154])]] (by decide +kernel)
  have b1261 : Scope 1261 1271 :=
    certify 1261 [
      .solve (.binary 0) [(1259,[310]),(97,[61,3,45,13,66,96,37,2,89,5,45,9,14])],
      .solve (.binary 1) [(1259,[424]),(631,[607,102])],
      .solve (.binary 0) [(1259,[285]),(421,[383,419,112])],
      .solve (.binary 4) [(1259,[7])],
      .solve (.binary 0) [(1259,[1252]),(79,[76,33,68,4,25,76,50,30,75,22,44,34,12,48,52,38]),(5,[4,2,0,0,0,0,1,0,0,0,0,0,0,0,0,0,4,0,0,0,0,3,0,0,0,0,0,0,0,0,0,3,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,4,0,0,0,0,0,0,0,0,0,4,0,0,0,0,3,0,0,0,0,0,0,0,0,0,3,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,0,2,0,0,0,0,0,3,0,0,0,0,4,0,0,0,0,0,0,0,0,0,4,0,0,0,0,3,0,0,0,0,0,0,0,0,0,3,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,0,0,0,4,0,0,0,0,0,0,0,0,0,4,0,0,0,0,3,0,0,0,0,0,0,0,0,0,3,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,4,4])],
      .solve (.binary 1) [(1259,[1002]),(211,[123,42,85,124,20,11])],
      .solve (.binary 0) [(1259,[1148]),(181,[166,67,75,140,140,104,95])],
      .solve (.binary 2) [(1259,[486]),(317,[246,8,127,305])],
      .solve (.binary 0) [(1259,[668]),(47,[25,5,12,27,3,36,39,2,23,40,25,31,3,13,29,14,14,40,41,0,13,44,40,0,0,0,42])],
      .solve (.binary 1) [(1259,[665]),(127,[54,53,123,92,1,12,76,72,116,18])]] (by decide +kernel)
  have b1271 : Scope 1271 1281 :=
    certify 1271 [
      .solve (.binary 0) [(1259,[914]),(41,[20,1,13,1,24,39,19,11,37,2,36,10,8,39,40,11,37,12,22,11,0,0,0,0,0,0,0,0,0,0,32])],
      .solve (.binary 3) [(1259,[1051]),(53,[25,47,26,23,30,50,24,17,6,44,3,51,37,30,48,39,40,5,40,49,31,45,16,17])],
      .solve (.binary 0) [(1259,[556]),(67,[21,1,7,56,52,8,38,58,40,24,36,28,39,8,44,25,45,10,3])],
      .solve (.binary 1) [(1259,[1005]),(67,[23,64,4,49,60,49,10,14,6,5,16,16,53,66,27,62,66,22,33])],
      .solve (.binary 0) [(1259,[547]),(17,[7,4,11,2,12,6,4,0,0,0,0,0,0,0,0,0,0,3,9,12,13,10,5,13,0,0,0,0,0,0,0,0,0,0,16,14,13,7,8,4,5,0,0,0,0,0,0,0,0,0,0,13,5,1,11,15,16,11,0,0,0,0,0,0,0,0,0,0,14,8,5,4,7,12,4])],
      .solve (.binary 2) [(1259,[1205]),(29,[8,18,20,16,20,17,10,7,20,18,23,13,0,14,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,7,11,3,11,5,20,14,11,7,17,26,0,28,23])],
      .power 1277 0,
      .solve (.binary 1) [(1277,[532])],
      .power 1279 0,
      .solve (.binary 8) [(1279,[746])]] (by decide +kernel)
  have b1281 : Scope 1281 1291 :=
    certify 1281 [
      .solve (.binary 0) [(1279,[203]),(61,[9,57,30,5,47,37,8,9,30,26,40,50,49,47,58,10,32,47,6,50,40])],
      .solve (.binary 1) [(1279,[97]),(641,[294,440])],
      .power 1283 0,
      .solve (.binary 2) [(1283,[1176])],
      .solve (.binary 0) [(1283,[473]),(257,[3,149,71,223,60])],
      .solve (.binary 1) [(1283,[882]),(643,[152,57])],
      .solve (.one 113) [(1283,[48]),(643,[124,441])],
      .solve (.binary 3) [(1283,[108])],
      .power 1289 0,
      .solve (.binary 1) [(1289,[537])]] (by decide +kernel)
  have b1291 : Scope 1291 1301 :=
    certify 1291 [
      .power 1291 0,
      .solve (.binary 2) [(1291,[753])],
      .solve (.binary 0) [(1291,[543]),(431,[188,378,246])],
      .solve (.binary 1) [(1291,[880]),(647,[49,207])],
      .solve (.binary 0) [(1291,[848]),(37,[25,20,34,17,20,33,29,14,27,11,1,36,4,2,6,24,22,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31])],
      .solve (.binary 4) [(1291,[1082])],
      .power 1297 0,
      .solve (.binary 1) [(1297,[108])],
      .solve (.binary 0) [(1297,[101]),(433,[120,348,316])],
      .solve (.binary 2) [(1297,[418])]] (by decide +kernel)
  have b1301 : Scope 1301 1311 :=
    certify 1301 [
      .power 1301 0,
      .solve (.binary 1) [(1301,[542])],
      .power 1303 0,
      .solve (.binary 3) [(1303,[760])],
      .solve (.binary 0) [(1303,[985]),(29,[11,27,5,12,26,17,28,0,18,28,18,4,17,16,0,22,0,0,0,0,0,0,0,0,0,0,0,0,0,22,25,10,24,23,5,27,0,7,27,7,8,5,3,0,5])],
      .solve (.binary 1) [(1303,[316]),(653,[336,577])],
      .power 1307 0,
      .solve (.binary 2) [(1307,[1198])],
      .solve (.binary 0) [(1307,[609]),(17,[3,9,15,16,8,5,0,5,8,0,0,0,0,0,0,0,0,11,16,4,2,1,7,0,7,4,0,0,0,0,0,0,0,0,2,6,10,5,11,9,0,9,15,0,0,0,0,0,0,0,0,8,7,6,3,10,2,0,2,11,0,0,0,0,0,0,0,0,6,1,13,15,16,10,0,10,13])],
      .solve (.binary 1) [(1307,[631]),(131,[119,21,95,85,30,115,33,101,54,106])]] (by decide +kernel)
  have b1311 : Scope 1311 1321 :=
    certify 1311 [
      .solve (.binary 0) [(1307,[366]),(23,[11,0,8,6,6,20,8,4,22,20,12,0,0,0,0,0,0,0,0,0,0,0,0,19,0,18,2,2,22,18,9,15,22,22,0,0,0,0,0,0,0,0,0,0,0,0,20,0,2,13,13,5,2,1,17,5,13])],
      .solve (.binary 5) [(1307,[1161])],
      .solve (.binary 0) [(1307,[564]),(101,[76,92,52,97,14,71,44,78,34,24,49,24,15])],
      .solve (.binary 1) [(1307,[474]),(73,[23,13,44,26,32,66,4,19,10,47,23,58,33,69,34,43,57])],
      .solve (.binary 0) [(1307,[288]),(263,[205,196,25,173,213])],
      .solve (.binary 2) [(1307,[1191]),(47,[16,13,16,28,41,31,43,45,18,21,30,9,17,46,12,24,31,18,43,20,37,12,42,0,0,0,0,3])],
      .solve (.binary 0) [(1307,[430]),(439,[149,300,40])],
      .solve (.binary 1) [(1307,[888]),(659,[358,433])],
      .power 1319 0,
      .solve (.binary 3) [(1319,[1209])]] (by decide +kernel)
  have b1321 : Scope 1321 1331 :=
    certify 1321 [
      .power 1321 0,
      .solve (.binary 1) [(1321,[110])],
      .solve (.one 263) [(1321,[1258]),(661,[548,375])],
      .solve (.binary 2) [(1321,[1206])],
      .solve (.binary 0) [(1321,[650]),(53,[39,51,14,7,2,44,49,0,17,40,6,35,31,29,16,23,49,7,43,36,14,18,36,6,29])],
      .solve (.binary 1) [(1321,[1297]),(17,[13,16,9,1,0,16,3,6,0,16,0,0,0,0,0,0,0,8,2,16,15,0,2,11,5,0,4,0,0,0,0,0,0,0,3,5,6,12,0,5,2,4,0,2,0,0,0,0,0,0,0,12,3,7,14,0,3,8,16,0,14,0,0,0,0,0,0,0,9,15,1,2,0,15,6,12,0,7])],
      .power 1327 0,
      .solve (.binary 4) [(1327,[774])],
      .solve (.binary 0) [(1327,[700]),(443,[345,34,81])],
      .solve (.binary 1) [(1327,[95]),(19,[4,3,1,3,5,17,8,1,0,0,0,0,16,0,0,0,0,0,0,15,16,18,16,14,2,11,18,0,0,0,0,3,0,0,0,0,0,0,7,10,16,10,4,6,14,16,0,0,0,0,17,0,0,0,0,0,0,4,3,1,3,5,17,8,1,0,0,0,0,3])]] (by decide +kernel)
  have b1331 : Scope 1331 1341 :=
    certify 1331 [
      .power 11 2,
      .solve (.binary 2) [(1327,[453]),(37,[12,11,32,6,4,32,35,10,29,19,1,8,1,9,30,34,23,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36])],
      .solve (.binary 0) [(1327,[1066]),(43,[20,7,26,25,18,10,7,29,41,14,13,40,23,13,14,18,34,27,35,10,16,0,0,0,0,0,0,0,0,0,39])],
      .solve (.binary 1) [(1327,[1051]),(29,[13,21,11,10,16,16,19,3,9,24,25,9,11,17,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,26,13,22,20,3,3,9,6,18,19,21,18,22,5,0,0,7])],
      .solve (.binary 0) [(1327,[558]),(89,[65,19,18,65,39,32,28,81,79,57,62,82,47,77,81])],
      .solve (.binary 3) [(1327,[837]),(167,[146,72,73,5,30,87,86,99])],
      .solve (.binary 0) [(1327,[555]),(191,[25,60,17,90,45,137,89])],
      .solve (.binary 1) [(1327,[617]),(223,[81,190,101,83,2,183])],
      .solve (.binary 0) [(1327,[160]),(103,[1,74,51,95,69,49,101,0,45,66,76,16,46])],
      .solve (.binary 2) [(1327,[107]),(67,[20,55,64,29,54,31,1,4,27,38,28,54,35,59,58,34,54,50,18,58])]] (by decide +kernel)
  have b1341 : Scope 1341 1351 :=
    certify 1341 [
      .solve (.binary 0) [(1327,[715]),(149,[81,44,16,9,76,144,96,128,65])],
      .solve (.binary 1) [(1327,[186]),(61,[51,60,30,38,48,24,45,23,19,53,17,57,25,12,59,27,37,17,9,12,13,6])],
      .solve (.binary 0) [(1327,[497]),(79,[42,35,37,29,29,31,36,26,18,72,76,69,10,44,20,18,52])],
      .solve (.binary 6) [(1327,[984])],
      .solve (.binary 0) [(1327,[217]),(269,[45,144,121,21,3])],
      .solve (.binary 1) [(1327,[606]),(673,[475,45])],
      .solve (.binary 0) [(1327,[960]),(449,[224,317,10])],
      .solve (.binary 2) [(1327,[971]),(337,[72,50,259,279])],
      .solve (.binary 0) [(1327,[853]),(71,[16,65,45,9,55,30,49,34,19,59,27,43,23,70,20,53,37,67,43])],
      .solve (.binary 1) [(1327,[543]),(71,[39,9,52,21,50,17,36,20,44,26,58,65,24,55,38,38,38,42,63])]] (by decide +kernel)
  have b1351 : Scope 1351 1361 :=
    certify 1351 [
      .solve (.binary 0) [(1327,[610]),(193,[105,44,76,122,168,79,40])],
      .solve (.binary 3) [(1327,[16]),(193,[15,56,14,21,129,17,112])],
      .solve (.binary 0) [(1327,[523]),(41,[28,28,32,22,40,10,22,6,24,1,2,1,11,13,37,1,10,9,25,24,0,0,0,0,0,0,0,0,0,0,0,0,16])],
      .solve (.binary 1) [(1327,[805]),(677,[591,131])],
      .solve (.binary 0) [(1327,[837]),(271,[223,48,56,150,261])],
      .solve (.binary 2) [(1327,[592]),(113,[19,62,33,10,64,42,49,4,109,22,68,37])],
      .solve (.binary 0) [(1327,[1271]),(59,[26,1,8,57,39,43,13,55,14,48,13,37,42,16,18,52,16,27,52,9,48,10,45])],
      .solve (.binary 1) [(1327,[1190]),(97,[52,8,70,47,27,6,73,85,13,39,50,18,28,27])],
      .solve (.binary 0) [(1327,[1266]),(151,[18,122,92,140,72,125,32,103,0])],
      .solve (.binary 4) [(1327,[513]),(151,[22,99,150,111,80,54,133,142,104])]] (by decide +kernel)
  have b1361 : Scope 1361 1371 :=
    certify 1361 [
      .power 1361 0,
      .solve (.binary 1) [(1361,[567])],
      .solve (.binary 0) [(1361,[253]),(47,[28,42,25,37,41,30,7,23,38,11,7,24,21,6,6,14,39,45,15,34,29,46,5,0,0,0,0,0,2])],
      .solve (.binary 2) [(1361,[1153])],
      .solve (.binary 0) [(1361,[579]),(13,[9,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,10])],
      .solve (.binary 1) [(1361,[1301]),(683,[659,399])],
      .power 1367 0,
      .solve (.binary 3) [(1367,[1253])],
      .power 37 1,
      .solve (.binary 1) [(1367,[56]),(137,[24,96,119,23,105,37,113,34,47,30])]] (by decide +kernel)
  have b1371 : Scope 1371 1381 :=
    certify 1371 [
      .solve (.binary 0) [(1367,[756]),(457,[364,427,164])],
      .solve (.binary 2) [(1367,[66]),(7,[5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5])],
      .power 1373 0,
      .solve (.binary 1) [(1373,[572])],
      .solve (.binary 0) [(1373,[1140]),(11,[9,6,3,4,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,7,1,6,1])],
      .solve (.binary 5) [(1373,[1348])],
      .solve (.binary 0) [(1373,[334]),(17,[16,0,14,7,12,8,12,5,0,0,0,0,6,0,0,0,0,2,0,6,3,10,1,10,7,0,0,0,0,10,0,0,0,0,5,0,15,16,8,11,8,9,0,0,0,0,10,0,0,0,0,3,0,9,13,15,10,15,2,0,0,0,0,4,0,0,0,0,15,0,11,14,7,16,7,10,0,0,0,0,13])],
      .solve (.binary 1) [(1373,[1176]),(53,[49,21,46,38,36,27,29,51,6,52,39,1,48,16,16,10,49,8,18,2,2,26,29,25,4,26])],
      .solve (.binary 0) [(1373,[200]),(197,[59,166,24,29,24,100,75])],
      .solve (.binary 2) [(1373,[1224]),(23,[15,13,15,4,3,17,4,17,0,19,15,0,0,20,0,0,0,0,0,0,0,0,0,5,12,5,9,1,21,9,21,0,14,5,0,0,19,0,0,0,0,0,0,0,0,0,21,9,21,1,18,10,1,10,0,22,21,0,0,21])]] (by decide +kernel)
  have b1381 : Scope 1381 1391 :=
    certify 1381 [
      .power 1381 0,
      .solve (.binary 1) [(1381,[115])],
      .solve (.binary 0) [(1381,[1376]),(461,[289,50,373])],
      .solve (.binary 3) [(1381,[1256])],
      .solve (.binary 0) [(1381,[514]),(277,[16,76,2,166,26])],
      .solve (.binary 1) [(1381,[1204]),(11,[5,1,0,10,5,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,10,2,0,9,6])],
      .solve (.binary 0) [(1381,[1135]),(73,[66,36,55,32,11,4,72,50,7,69,13,12,72,41,52,72,65,57,12])],
      .solve (.binary 2) [(1381,[1365]),(347,[276,227,86,166])],
      .solve (.binary 0) [(1381,[889]),(463,[342,344,326])],
      .solve (.binary 1) [(1381,[1266]),(139,[70,23,20,116,109,85,95,63,121,92])]] (by decide +kernel)
  have b1391 : Scope 1391 1401 :=
    certify 1391 [
      .solve (.binary 0) [(1381,[1242]),(107,[41,75,71,59,66,5,31,69,44,6,29,101,71])],
      .solve (.binary 4) [(1381,[764])],
      .solve (.binary 0) [(1381,[367]),(199,[57,154,70,156,49,44,74])],
      .solve (.binary 1) [(1381,[980]),(41,[25,39,38,2,26,17,16,18,12,25,19,13,18,0,21,2,20,4,27,28,0,0,0,0,0,0,0,0,0,0,0,0,0,1])],
      .solve (.binary 0) [(1381,[1318]),(41,[39,28,7,35,4,26,3,14,18,37,10,30,34,22,28,21,36,39,29,6,18,5,31,20,1,39,4,33,16,9,23,36,10,21]),(5,[1,4,0,3,0,0,0,0,2,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,2,3,0,1,0,0,0,0,4,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,0,4,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,4,0,3,0,0,0,0,2,0,0,0,0,4,0,0,0,0,0,0,0,0,0,2,0,0,0,0,1,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,3,0,0,0,0,4,0,0,0,0,4,0,0,0,0,3,0,0,0,0,0,0,0,0,0,2,0,0,0,0,1,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,3,0,1,4,0,2,0,0,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,2,0,2,3,0,2])],
      .solve (.binary 2) [(1381,[640]),(349,[13,325,204,53])],
      .solve (.binary 0) [(1381,[100]),(127,[14,46,46,28,25,74,101,70,67,89,37])],
      .solve (.binary 1) [(1381,[784]),(233,[227,148,158,156,194,106])],
      .power 1399 0,
      .solve (.binary 3) [(1399,[816])]] (by decide +kernel)
  have b1401 : Scope 1401 1411 :=
    certify 1401 [
      .solve (.binary 0) [(1399,[9]),(467,[254,139,282])],
      .solve (.binary 1) [(1399,[413]),(701,[530,545])],
      .solve (.binary 0) [(1399,[198]),(61,[36,52,5,46,40,0,57,14,1,2,32,58,48,41,9,7,58,32,51,12,56,22,42])],
      .solve (.binary 2) [(1399,[455]),(13,[5,3,8,8,0,0,0,0,0,0,0,0,0,3,7,10,11,0,0,0,0,0,0,0,0,0,3,7,10,8,0,0,0,0,0,0,0,0,0,1,11,12,2,0,0,0,0,0,0,0,0,0,1,11,12,4,0,0,0,0,0,0,0,0,0,10,6,3,4,0,0,0,0,0,0,0,0,0,7,12,6,5,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,4])],
      .solve (.binary 0) [(1399,[255]),(281,[162,137,33,243,156])],
      .solve (.binary 1) [(1399,[30]),(37,[19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])],
      .solve (.binary 0) [(1399,[790]),(67,[6,16,6,35,49,3,30,58,43,16,47,30,25,26,66,11,13,30,53,53,33])],
      .solve (.binary 7) [(1399,[481])],
      .power 1409 0,
      .solve (.binary 1) [(1409,[587])]] (by decide +kernel)
  have b1411 : Scope 1411 1421 :=
    certify 1411 [
      .solve (.binary 0) [(1409,[639]),(83,[24,30,7,72,78,9,32,31,51,73,0,33,67,32,1,60,50])],
      .solve (.binary 2) [(1409,[1305])],
      .solve (.binary 0) [(1409,[1277]),(157,[4,2,5,32,119,101,23,84,100])],
      .solve (.binary 1) [(1409,[384]),(101,[20,0,36,52,77,27,23,38,35,33,4,21,0,100])],
      .solve (.binary 0) [(1409,[1383]),(283,[119,261,27,151,58])],
      .solve (.binary 3) [(1409,[705])],
      .solve (.binary 0) [(1409,[1340]),(109,[15,31,4,79,61,68,23,22,90,28,104,30,60])],
      .solve (.binary 1) [(1409,[76]),(709,[442,408])],
      .solve (.binary 0) [(1409,[176]),(43,[33,8,29,7,17,3,23,16,26,13,3,6,12,41,3,21,39,17,35,31,40,0,0,0,0,0,0,0,0,0,0,0,32])],
      .solve (.binary 2) [(1409,[788]),(71,[45,40,14,19,26,34,10,1,40,46,5,51,56,8,24,67,37,1,54,53])]] (by decide +kernel)
  have b1421 : Scope 1421 1431 :=
    certify 1421 [
      .solve (.binary 0) [(1409,[502]),(29,[25,15,26,9,17,18,25,24,27,1,11,13,27,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,21,1,23,18,5,7,21,19,25,2,22,26,25,0,0,0,0,0,17])],
      .solve (.binary 1) [(1409,[126]),(79,[23,24,60,5,39,6,2,48,55,58,55,24,15,13,56,10,48,29])],
      .power 1423 0,
      .solve (.binary 4) [(1423,[830])],
      .solve (.binary 0) [(1423,[756]),(19,[2,8,11,17,2,7,2,4,2,0,0,0,0,0,0,0,0,16,0,17,11,8,2,17,12,17,15,17,0,0,0,0,0,0,0,0,18,0,13,14,5,6,13,17,13,7,13,0,0,0,0,0,0,0,0,5,0,2,8,11,17,2,7,2,4,2,0,0,0,0,0,0,0,0,8])],
      .solve (.binary 1) [(1423,[1115]),(23,[17,2,0,13,16,4,17,7,14,9,9,0,0,0,0,20,0,0,0,0,0,0,0,21,16,0,12,13,9,21,10,20,3,3,0,0,0,0,4,0,0,0,0,0,0,0,10,12,0,9,4,1,10,19,15,8,8,0,0,0,0,9])],
      .power 1427 0,
      .solve (.binary 2) [(1427,[1308])],
      .power 1429 0,
      .solve (.binary 1) [(1429,[119])]] (by decide +kernel)
  have b1431 : Scope 1431 1441 :=
    certify 1431 [
      .solve (.binary 0) [(1429,[1098]),(53,[47,2,3,13,2,30,27,48,51,3,13,7,35,41,23,45,28,27,22,48,35,8,17,37,19,13,40])],
      .solve (.binary 3) [(1429,[469])],
      .power 1433 0,
      .solve (.binary 1) [(1433,[597])],
      .solve (.binary 0) [(1433,[593]),(41,[32,6,0,38,38,7,10,31,29,30,10,24,15,3,1,23,27,38,21,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16])],
      .solve (.binary 2) [(1433,[102])],
      .solve (.binary 0) [(1433,[506]),(479,[87,289,152])],
      .solve (.binary 1) [(1433,[1289]),(719,[523,101])],
      .power 1439 0,
      .solve (.binary 5) [(1439,[1319])]] (by decide +kernel)
  have b1441 : Scope 1441 1451 :=
    certify 1441 [
      .solve (.binary 0) [(1439,[1058]),(131,[51,50,8,77,42,75,43,95,123,95,113])],
      .solve (.binary 1) [(1439,[622]),(103,[50,67,90,101,90,102,17,66,2,28,14,34,25,1])],
      .solve (.binary 0) [(1439,[641]),(37,[30,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,7])],
      .solve (.binary 2) [(1439,[601]),(19,[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14])],
      .solve (.binary 0) [(1439,[833]),(17,[16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9])],
      .solve (.binary 1) [(1439,[1082]),(241,[219,17,78,59,72,228])],
      .power 1447 0,
      .solve (.binary 3) [(1447,[844])],
      .solve (.binary 0) [(1447,[715]),(23,[11,22,18,20,9,5,5,15,8,7,18,0,0,0,0,0,22,0,0,0,0,0,0,19,15,6,22,3,17,17,5,18,10,6,0,0,0,0,0,15,0,0,0,0,0,0,20,17,16,5,8,7,7,21,2,19,16,0,0,0,0,0,18])],
      .solve (.binary 1) [(1447,[607]),(5,[1,0,0,0,0,1,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,3,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,2,0,0,0,0,4])]] (by decide +kernel)
  have b1451 : Scope 1451 1461 :=
    certify 1451 [
      .power 1451 0,
      .solve (.binary 2) [(1451,[1330])],
      .power 1453 0,
      .solve (.binary 1) [(1453,[121])],
      .solve (.binary 0) [(1453,[996]),(97,[50,78,83,79,0,48,84,5,51,3,74,22,3,43,95])],
      .solve (.binary 4) [(1453,[499])],
      .solve (.binary 0) [(1453,[545]),(47,[42,3,45,23,35,44,14,1,29,16,7,44,7,30,30,20,15,43,3,32,10,34,38,0,0,0,0,0,0,0,12])],
      .solve (.binary 1) [(1453,[563]),(47,[32,38,25,5,21,10,40,4,44,38,16,16,4,45,12,41,10,12,9,7,33,21,34,33,28,38,18,11,25,44,6])],
      .power 1459 0,
      .solve (.binary 2) [(1459,[851])]] (by decide +kernel)
  have b1461 : Scope 1461 1471 :=
    certify 1461 [
      .solve (.binary 0) [(1459,[1148]),(487,[303,403,26])],
      .solve (.binary 1) [(1459,[217]),(43,[38,19,36,35,0,15,33,15,34,19,2,31,7,42,30,25,6,30,35,37,38,0,0,0,0,0,0,0,0,0,0,0,0,37])],
      .solve (.binary 0) [(1459,[429]),(19,[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16])],
      .solve (.binary 3) [(1459,[953])],
      .solve (.binary 0) [(1459,[725]),(293,[120,153,105,180,202])],
      .solve (.binary 1) [(1459,[1266]),(733,[623,169])],
      .solve (.binary 0) [(1459,[315]),(163,[29,23,42,21,61,99,105,146,157])],
      .solve (.binary 2) [(1459,[1387]),(367,[204,68,207,294])],
      .solve (.binary 0) [(1459,[1052]),(113,[93,27,41,42,96,28,81,96,15,66,48,30,14])],
      .solve (.binary 1) [(1459,[1238]),(113,[49,33,5,69,17,88,63,88,50,36,105,85,34])]] (by decide +kernel)
  have b1471 : Scope 1471 1481 :=
    certify 1471 [
      .power 1471 0,
      .solve (.binary 6) [(1471,[858])],
      .solve (.binary 0) [(1471,[635]),(491,[475,30,317])],
      .solve (.binary 1) [(1471,[465]),(67,[11,61,61,35,39,10,3,43,64,30,20,12,22,62,32,11,58,37,32,21,21,3])],
      .solve (.binary 0) [(1471,[1281]),(59,[8,33,13,8,36,33,0,52,8,18,6,10,7,4,15,31,38,42,36,40,40,21,56,25,26])],
      .solve (.binary 2) [(1471,[1457]),(41,[28,27,16,16,24,33,7,14,5,38,21,6,9,2,6,5,0,22,28,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26])],
      .solve (.binary 0) [(1471,[1057]),(211,[114,168,195,2,183,63,43])],
      .solve (.binary 1) [(1471,[543]),(739,[366,444])],
      .solve (.binary 0) [(1471,[1078]),(29,[18,25,2,9,6,25,7,26,6,20,2,3,5,27,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,7,21,4,18,12,21,14,23,12,11,4,6,10,25,0,0,0,0,0,0,0,28])],
      .solve (.binary 3) [(1471,[64]),(37,[25,17,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,34,12])]] (by decide +kernel)
  have b1481 : Scope 1481 1491 :=
    certify 1481 [
      .power 1481 0,
      .solve (.binary 1) [(1481,[617])],
      .power 1483 0,
      .solve (.binary 2) [(1483,[865])],
      .solve (.binary 0) [(1483,[1350]),(11,[8,7,3,0,0,0,0,0,0,0,0,5,3,1,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,5,3,4,0,0,0,0,0,0,0,0,10,6,9])],
      .solve (.binary 1) [(1483,[1304]),(743,[337,373])],
      .power 1487 0,
      .solve (.binary 4) [(1487,[1363])],
      .power 1489 0,
      .solve (.binary 1) [(1489,[124])]] (by decide +kernel)
  have b1491 : Scope 1491 1501 :=
    certify 1491 [
      .solve (.binary 0) [(1489,[311]),(71,[70,46,20,52,31,29,69,25,61,40,20,41,7,53,4,51,54,63,30,16,19])],
      .solve (.binary 2) [(1489,[1180])],
      .power 1493 0,
      .solve (.binary 1) [(1493,[622])],
      .solve (.one 283) [(1493,[1142]),(83,[60,73,7,39,80,28,65,64,56,1,15,75,35,1,20,25,44,63])],
      .solve (.binary 3) [(1493,[905])],
      .solve (.binary 0) [(1493,[93]),(499,[115,385,254])],
      .solve (.binary 1) [(1493,[1072]),(499,[302,87,393])],
      .power 1499 0,
      .solve (.binary 2) [(1499,[1374])]] (by decide +kernel)
  exact (append (append (append (append b1251 (append b1261 b1271)) (append b1281 (append b1291 b1301))) (append (append b1311 (append b1321 b1331)) (append b1341 (append b1351 b1361)))) (append (append (append b1371 (append b1381 b1391)) (append b1401 (append b1411 b1421))) (append (append b1431 (append b1441 b1451)) (append (append b1461 b1471) (append b1481 b1491)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block1501 : Scope 1501 1751 := by
  have b1501 : Scope 1501 1511 :=
    certify 1501 [
      .solve (.binary 0) [(1499,[1461]),(79,[57,74,71,10,15,61,59,4,63,40,60,61,7,76,59,56,35,71,66])],
      .solve (.binary 1) [(1499,[19]),(751,[539,280])],
      .solve (.binary 0) [(1499,[185]),(167,[129,91,108,13,96,96,64,131,81])],
      .solve (.binary 5) [(1499,[1168])],
      .solve (.binary 0) [(1499,[184]),(43,[32,7,39,19,26,20,38,25,42,4,2,38,32,6,25,25,30,8,3,20,11,0,0,0,0,0,0,0,0,0,0,0,0,0,34])],
      .solve (.binary 1) [(1499,[538]),(251,[65,232,181,109,232,224])],
      .solve (.binary 0) [(1499,[403]),(137,[72,39,46,21,133,22,87,102,102,28,114])],
      .solve (.binary 2) [(1499,[601]),(29,[7,14,19,9,12,17,20,4,14,18,2,25,13,25,0,0,0,0,0,0,0,0,23,0,0,0,0,0,0,14,28,9,18,24,5,11,8,28,7,4,21,26,21,0,0,0,0,0,0,0,0,2])],
      .solve (.binary 0) [(1499,[547]),(503,[204,266,476])],
      .solve (.binary 1) [(1499,[737]),(151,[117,16,4,3,66,98,99,26,51,138])]] (by decide +kernel)
  have b1511 : Scope 1511 1521 :=
    certify 1511 [
      .power 1511 0,
      .solve (.binary 3) [(1511,[1385])],
      .solve (.binary 0) [(1511,[298]),(89,[21,64,76,60,52,48,4,14,22,60,27,74,67,6,38,72,42])],
      .solve (.binary 1) [(1511,[664]),(757,[724,210])],
      .solve (.binary 0) [(1511,[68]),(101,[52,79,96,11,11,0,67,84,56,94,65,18,65,74,91])],
      .solve (.binary 2) [(1511,[61]),(379,[360,93,6,286])],
      .solve (.binary 0) [(1511,[29]),(41,[39,25,18,19,37,15,39,33,21,15,5,29,7,40,18,8,1,29,3,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24])],
      .solve (.binary 1) [(1511,[1347]),(23,[4,15,21,5,22,12,18,6,3,6,19,0,0,0,0,0,0,0,0,21,0,0,0,9,5,7,17,15,4,6,2,1,2,14,0,0,0,0,0,0,0,0,5,0,0,0,1,21,11,7,17,3,16,13,18,13,22,0,0,0,0,0,0,0,0,22])],
      .solve (.binary 0) [(1511,[459]),(31,[10,27,0,24,11,21,24,10,16,14,0,26,7,1,20,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,20,23,0,17,22,11,17,20,1,28,0,21,14,2,9,0,0,26])],
      .solve (.binary 4) [(1511,[588])]] (by decide +kernel)
  have b1521 : Scope 1521 1531 :=
    certify 1521 [
      .solve (.binary 0) [(1511,[750]),(13,[5,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3])],
      .solve (.binary 1) [(1511,[201]),(761,[600,418])],
      .power 1523 0,
      .solve (.binary 2) [(1523,[1396])],
      .solve (.one 283) [(1523,[163]),(127,[60,37,29,90,12,65,63,95,11,32,56,33])],
      .solve (.binary 1) [(1523,[187]),(109,[44,74,14,14,73,31,90,16,11,52,100,108,19,98])],
      .solve (.binary 0) [(1523,[1265]),(509,[453,216,215])],
      .solve (.binary 3) [(1523,[1411])],
      .solve (.binary 0) [(1523,[509]),(139,[84,138,75,69,41,44,105,122,39,6,8])],
      .solve (.binary 1) [(1523,[375]),(17,[2,8,10,13,6,0,0,0,0,0,0,0,0,0,0,0,0,15,9,7,4,0,0,0,0,0,0,0,0,0,0,0,0,0,10,6,16,14,5,0,0,0,0,0,0,0,0,0,0,0,0,5,3,8,7,11,0,0,0,0,0,0,0,0,0,0,0,0,15,9,7,4,14,0,0,0,0,0,0,0,0,0,0,0,0,11,10,4,12,0])]] (by decide +kernel)
  have b1531 : Scope 1531 1541 :=
    certify 1531 [
      .power 1531 0,
      .solve (.binary 2) [(1531,[893])],
      .solve (.binary 0) [(1531,[223]),(73,[13,61,18,29,3,2,25,65,43,0,30,16,29,36,50,54,18,67,29,8,44])],
      .solve (.binary 1) [(1531,[1355]),(59,[20,5,58,6,47,21,11,11,58,26,50,49,14,14,17,50,17,39,8,35,5,25,28,20,15,22])],
      .solve (.binary 0) [(1531,[890]),(307,[1,267,194,136,235])],
      .solve (.binary 9) [(1531,[920])],
      .solve (.binary 0) [(1531,[937]),(53,[37,0,36,34,42,23,3,11,31,38,33,11,52,41,2,11,19,36,45,31,23,43,8,4,7,51,0,0,8])],
      .solve (.binary 1) [(1531,[851]),(769,[209,603])],
      .solve (.binary 0) [(1531,[1120]),(19,[15,8,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,9,0,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,18,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,14,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,9,0,11])],
      .solve (.binary 2) [(1531,[809]),(11,[1,8,2,1,6,0,0,4,0,0,0,2,5,4,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,5,4,2,1,0,0,9,0,0,0,4,10,8,4,2,0,0,3])]] (by decide +kernel)
  have b1541 : Scope 1541 1551 :=
    certify 1541 [
      .solve (.binary 0) [(1531,[920]),(67,[10,9,26,35,27,6,6,7,8,66,45,58,39,49,32,59,37,8,36,0,7,8,56])],
      .solve (.binary 1) [(1531,[1379]),(257,[36,0,18,41,45,14])],
      .power 1543 0,
      .solve (.binary 3) [(1543,[900])],
      .solve (.binary 0) [(1543,[697]),(103,[30,66,95,100,40,20,37,98,4,88,26,96,8,9,64])],
      .solve (.binary 1) [(1543,[1313]),(773,[583,190])],
      .solve (.binary 0) [(1543,[25]),(13,[4,1,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,8,8,0,0,0,0,0,0,0,0,0,0,0,7,4,0,0,0,0,0,0,0,0,0,0,0,8,1,0,0,0,0,0,0,0,0,0,0,0,8,4,0,0,0,0,0,0,0,0,0,0,0,1,3,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,7])],
      .solve (.binary 2) [(1543,[777]),(43,[24,5,0,16,34,14,34,2,38,32,22,3,4,38,41,32,6,27,19,13,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28])],
      .power 1549 0,
      .solve (.binary 1) [(1549,[129])]] (by decide +kernel)
  have b1551 : Scope 1551 1561 :=
    certify 1551 [
      .solve (.binary 0) [(1549,[1210]),(47,[44,39,13,29,42,17,22,18,17,33,18,39,17,18,11,11,44,17,30,38,41,43,0,0,0,0,0,0,0,0,0,0,11])],
      .solve (.binary 4) [(1549,[354])],
      .power 1553 0,
      .solve (.binary 1) [(1553,[647])],
      .solve (.binary 0) [(1553,[1023]),(311,[76,268,213,263,44])],
      .solve (.binary 2) [(1553,[637])],
      .solve (.binary 0) [(1553,[1141]),(173,[92,16,139,72,96,139,162,159,34])],
      .solve (.binary 1) [(1553,[1119]),(41,[21,28,24,2,25,20,22,34,16,9,11,3,15,36,24,5,8,4,36,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11])],
      .power 1559 0,
      .solve (.binary 3) [(1559,[1429])]] (by decide +kernel)
  have b1561 : Scope 1561 1571 :=
    certify 1561 [
      .solve (.binary 0) [(1559,[987]),(223,[164,111,8,23,70,174,25])],
      .solve (.binary 1) [(1559,[1359]),(71,[23,69,0,35,25,33,20,9,54,45,67,63,36,43,52,17,11,56,23,21,31,51])],
      .solve (.binary 0) [(1559,[902]),(521,[291,441,327])],
      .solve (.binary 2) [(1559,[493]),(23,[17,22,2,9,5,9,14,15,20,8,17,0,0,0,0,0,0,0,0,0,0,17,0,21,15,16,3,17,3,20,5,22,18,21,0,0,0,0,0,0,0,0,0,0,4,0,10,17,12,8,7,8,15,21,5,2,10,0,0,0,0,0,0,0,0,0,0,13])],
      .solve (.binary 0) [(1559,[754]),(313,[309,82,255,26,95])],
      .solve (.binary 1) [(1559,[220]),(29,[24,5,6,10,7,11,13,0,21,15,13,0,3,17,0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,19,10,12,20,14,22,26,0,13,1,26,0,6,5,0,0,0,0,0,0,0,0,0,0,25])],
      .power 1567 0,
      .solve (.binary 5) [(1567,[914])],
      .solve (.binary 0) [(1567,[1297]),(523,[171,123,158])],
      .solve (.binary 1) [(1567,[1386]),(157,[5,148,69,117,140,54,16,46,18,55])]] (by decide +kernel)
  have b1571 : Scope 1571 1581 :=
    certify 1571 [
      .power 1571 0,
      .solve (.binary 2) [(1571,[1440])],
      .solve (.binary 0) [(1571,[1089]),(13,[8,7,5,12,0,0,0,0,0,0,0,0,0,9,3,4,12,0,0,0,0,0,0,0,0,0,3,1,10,7,0,0,0,0,0,0,0,0,0,1,9,12,6,0,0,0,0,0,0,0,0,0,3,1,10,7,0,0,0,0,0,0,0,0,0,3,1,10,0,0,0,0,0,0,0,0,0,0,2,5,11,12,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,11])],
      .solve (.binary 1) [(1571,[880]),(787,[262,504])],
      .solve (.one 103) [(1571,[289]),(787,[640,245])],
      .solve (.binary 3) [(1571,[1226])],
      .solve (.binary 0) [(1571,[344]),(83,[75,74,62,71,30,40,2,51,25,25,13,51,22,81,39,24,58,46,15])],
      .solve (.binary 1) [(1571,[420]),(263,[119,17,160,193,106,12])],
      .power 1579 0,
      .solve (.binary 2) [(1579,[921])]] (by decide +kernel)
  have b1581 : Scope 1581 1591 :=
    certify 1581 [
      .solve (.binary 0) [(1579,[1016]),(31,[19,18,4,16,22,22,3,20,13,16,12,18,2,18,8,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,7,5,8,1,13,13,6,9,26,1,24,5,4,5,16,0,0,0,0,14])],
      .solve (.binary 1) [(1579,[546]),(113,[58,79,9,7,24,35,66,45,57,103,9,27,37,30])],
      .power 1583 0,
      .solve (.binary 4) [(1583,[1451])],
      .solve (.binary 0) [(1583,[1111]),(317,[164,69,307,21,201])],
      .solve (.binary 1) [(1583,[1165]),(61,[59,7,13,13,55,59,41,53,50,34,12,38,46,37,54,58,29,13,33,55,13,20,5,11,34,13])],
      .solve (.binary 0) [(1583,[313]),(23,[11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17])],
      .solve (.binary 2) [(1583,[869]),(397,[130,236,303,158])],
      .solve (.binary 0) [(1583,[1276]),(227,[62,28,88,109,159,129,155])],
      .solve (.binary 1) [(1583,[226]),(53,[39,45,23,47,8,9,33,35,34,13,38,32,44,51,18,19,24,20,41,25,40,29,5,16,51,0,0,0,0,20])]] (by decide +kernel)
  have b1591 : Scope 1591 1601 :=
    certify 1591 [
      .solve (.binary 0) [(1583,[1120]),(37,[25,15,22,28,28,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,30,7,19,19,10])],
      .solve (.binary 3) [(1583,[86]),(199,[11,95,112,139,166,99,65,115])],
      .solve (.binary 0) [(1583,[571]),(59,[6,41,7,6,31,26,3,1,14,8,24,9,6,14,31,45,20,53,6,55,43,56,56,58,17,0,12])],
      .solve (.binary 1) [(1583,[284]),(797,[346,244])],
      .solve (.binary 0) [(1583,[1175]),(29,[5,25,28,18,4,15,16,22,10,13,1,19,17,4,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,10,21,27,7,8,1,3,15,20,26,2,9,5,8,0,0,0,0,0,0,0,0,0,0,0,24])],
      .solve (.binary 2) [(1583,[1329]),(19,[10,5,17,1,7,16,8,7,0,0,0,0,0,0,0,0,0,0,0,16,8,12,13,15,18,9,12,0,0,0,0,0,0,0,0,0,0,0,13,16,5,7,11,17,18,12,0,0,0,0,0,0,0,0,0,0,0,8,4,6,16,17,9,14,10,0,0,0,0,0,0,0,0,0,0,0,16,8,12,13,15,18,9,13])],
      .power 1597 0,
      .solve (.binary 1) [(1597,[133])],
      .solve (.binary 0) [(1597,[1143]),(41,[13,23,37,36,32,19,26,38,21,15,2,39,25,26,19,10,20,35,32,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,35])],
      .solve (.binary 6) [(1597,[1259])]] (by decide +kernel)
  have b1601 : Scope 1601 1611 :=
    certify 1601 [
      .power 1601 0,
      .solve (.binary 1) [(1601,[667])],
      .solve (.binary 0) [(1601,[187]),(229,[5,171,145,46,195,194,213])],
      .solve (.binary 2) [(1601,[146])],
      .solve (.binary 0) [(1601,[353]),(107,[2,7,75,15,66,97,6,5,20,58,42,91,87,66,102])],
      .solve (.binary 1) [(1601,[221]),(73,[21,33,67,32,67,19,64,34,33,36,12,53,60,62,57,8,54,20,35,37,25,54])],
      .power 1607 0,
      .solve (.binary 3) [(1607,[1473])],
      .power 1609 0,
      .solve (.binary 1) [(1609,[134])]] (by decide +kernel)
  have b1611 : Scope 1611 1621 :=
    certify 1611 [
      .solve (.binary 0) [(1609,[1572]),(179,[158,150,172,4,67,171,71,33,14])],
      .solve (.binary 2) [(1609,[1138])],
      .power 1613 0,
      .solve (.binary 1) [(1613,[672])],
      .solve (.binary 0) [(1613,[1561]),(17,[14,16,12,5,1,0,0,2,0,11,0,0,0,0,0,0,0,3,1,5,12,16,0,0,15,0,1,0,0,0,0,0,0,0,2,12,9,8,5,0,0,10,0,13,0,0,0,0,0,0,0,1,6,13,4,11,0,0,5,0,1,0,0,0,0,0,0,0,3,1,5,12,16,0,0,15,0,5,0,0,0,0,0,0,0,9,3,15,2,14,0,0,11,0,7])],
      .solve (.binary 4) [(1613,[974])],
      .solve (.binary 0) [(1613,[211]),(11,[10,4,3,8,0,0,0,0,0,0,0,3,10,2,10,0,0,0,0,0,0,0,5,2,7,5,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,9,8,6,8,0,0,0,0,0,0,0,6,9,4,10,0,0,0,0,0,0,0,10,4,3,5])],
      .solve (.binary 1) [(1613,[40]),(809,[515,330])],
      .power 1619 0,
      .solve (.binary 2) [(1619,[1484])]] (by decide +kernel)
  have b1621 : Scope 1621 1631 :=
    certify 1621 [
      .power 1621 0,
      .solve (.binary 1) [(1621,[135])],
      .solve (.binary 0) [(1621,[1065]),(541,[536,227,212])],
      .solve (.binary 3) [(1621,[1518])],
      .solve (.two 67 [65,63,28,0,62,42,47,25,12,30,57,48,28,40,51,1,57,37,30,38,27,55,11,35] [18,27,45,61,7,6,50,13,31,56,46,18,27,39,36,3,59]) [(1621,[1362]),(541,[388,347,118])],
      .solve (.binary 1) [(1621,[1040]),(271,[63,258,172,197,240,117])],
      .power 1627 0,
      .solve (.binary 2) [(1627,[949])],
      .solve (.binary 0) [(1627,[680]),(181,[48,89,167,79,160,163,68,151,131])],
      .solve (.binary 1) [(1627,[1037]),(163,[3,156,121,28,95,45,3,77,94,124])]] (by decide +kernel)
  have b1631 : Scope 1631 1641 :=
    certify 1631 [
      .solve (.binary 0) [(1627,[668]),(233,[226,36,224,102,110,162,101])],
      .solve (.binary 5) [(1627,[1105])],
      .solve (.binary 0) [(1627,[473]),(71,[5,33,62,36,44,60,60,64,47,23,27,17,13,41,29,27,57,68,68,60,34,33,52])],
      .solve (.binary 1) [(1627,[568]),(43,[28,25,12,36,32,6,38,29,18,3,31,11,10,4,6,8,40,41,28,9,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15])],
      .solve (.binary 0) [(1627,[1289]),(109,[73,73,54,37,99,92,9,79,69,56,92,84,44,45,14])],
      .solve (.binary 2) [(1627,[635]),(409,[72,227,395,316])],
      .power 1637 0,
      .solve (.binary 1) [(1637,[682])],
      .solve (.binary 0) [(1637,[1237]),(149,[96,84,111,148,44,56,11,130,84,118,136])],
      .solve (.binary 3) [(1637,[542])]] (by decide +kernel)
  have b1641 : Scope 1641 1651 :=
    certify 1641 [
      .solve (.binary 0) [(1637,[1217]),(547,[120,24,489])],
      .solve (.binary 1) [(1637,[42]),(821,[54,338])],
      .solve (.binary 0) [(1637,[268]),(53,[38,5,2,8,51,52,8,8,17,6,19,31,2,51,50,48,18,12,3,27,0,21,14,38,15,42,0,0,0,0,52])],
      .solve (.binary 2) [(1637,[363]),(137,[121,38,125,132,111,63,120,126,135,14,54,38])],
      .solve (.binary 0) [(1637,[1413]),(47,[41,40,4,31,26,42,31,18,4,46,17,2,5,35,9,26,2,25,13,29,40,38,45,0,0,0,0,0,0,0,0,0,0,0,28])],
      .solve (.binary 1) [(1637,[1511]),(823,[253,281])],
      .solve (.binary 0) [(1637,[403]),(61,[42,47,14,39,15,1,42,28,27,12,17,57,20,55,44,32,53,2,23,12,44,15,35,47,6,57,40])],
      .solve (.binary 4) [(1637,[351])],
      .solve (.binary 0) [(1637,[1179]),(97,[22,4,82,47,22,18,67,36,22,4,52,66,9,70,52,12,85])],
      .solve (.binary 1) [(1637,[834]),(97,[9,75,70,22,96,52,24,78,7,56,91,39,39,34,77,8,34])]] (by decide +kernel)
  have b1651 : Scope 1651 1661 :=
    certify 1651 [
      .solve (.binary 0) [(1637,[1046]),(127,[85,57,38,63,15,106,63,114,97,85,63,57,126])],
      .solve (.binary 2) [(1637,[467]),(59,[19,53,19,15,6,55,8,48,21,43,25,24,51,49,27,52,53,49,40,0,51,51,33,57,50,23,21,47])],
      .solve (.binary 0) [(1637,[905]),(29,[20,22,10,18,24,6,1,19,27,14,22,18,22,9,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,11,15,20,7,19,12,2,9,25,28,15,7,15,18,0,0,0,0,0,0,0,0,0,0,0,0,0,24])],
      .solve (.binary 1) [(1637,[937]),(827,[209,474])],
      .solve (.binary 0) [(1637,[327]),(331,[210,120,189,184,225])],
      .solve (.binary 3) [(1637,[19]),(23,[12,11,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,14,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,19,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,13,12])],
      .power 1657 0,
      .solve (.binary 1) [(1657,[138])],
      .solve (.binary 0) [(1657,[1505]),(79,[74,2,57,43,29,70,78,68,0,68,10,40,21,7,4,62,54,16,49,8,22])],
      .solve (.binary 2) [(1657,[975])]] (by decide +kernel)
  have b1661 : Scope 1661 1671 :=
    certify 1661 [
      .solve (.binary 0) [(1657,[133]),(151,[79,38,87,16,92,10,69,8,22,145,73])],
      .solve (.binary 1) [(1657,[659]),(277,[149,217,207,60,42,221])],
      .power 1663 0,
      .solve (.binary 7) [(1663,[970])],
      .solve (.binary 0) [(1663,[1212]),(37,[34,10,15,22,7,33,26,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,20,30,7,14,29,15,23])],
      .solve (.binary 1) [(1663,[1552]),(17,[13,10,14,0,11,14,11,4,0,0,0,0,4,0,0,0,0,4,7,3,0,6,3,6,13,0,0,0,0,1,0,0,0,0,14,16,2,0,4,2,4,3,0,0,0,0,4,0,0,0,0,7,8,1,0,2,1,2,10,0,0,0,0,8,0,0,0,0,4,7,3,0,6,3,6,13,0,0,0,0,6,0,0,0,0,12,4,9,0,1,9,1,5,0,0,0,0,13])],
      .power 1667 0,
      .solve (.binary 2) [(1667,[1528])],
      .power 1669 0,
      .solve (.binary 1) [(1669,[139])]] (by decide +kernel)
  have b1671 : Scope 1671 1681 :=
    certify 1671 [
      .solve (.binary 0) [(1669,[296]),(557,[138,224,457])],
      .solve (.binary 3) [(1669,[1365])],
      .solve (.binary 0) [(1669,[175]),(239,[151,160,237,94,79,208,129])],
      .solve (.binary 1) [(1669,[377]),(31,[5,18,6,2,17,13,21,13,29,12,24,24,5,26,9,0,0,0,0,0,0,0,17,0,0,0,0,0,0,0,0,10,5,12,4,3,26,11,26,27,24,17,17,10,21,18,0,0,0,0,0,0,0,7])],
      .solve (.binary 0) [(1669,[18]),(67,[38,35,60,16,19,24,21,21,29,53,3,8,50,30,51,52,5,42,58,18,9,39,56,55,64])],
      .solve (.binary 2) [(1669,[1179]),(419,[94,330,123,101])],
      .solve (.binary 0) [(1669,[737]),(43,[24,32,28,7,8,4,29,18,39,40,26,28,7,17,8,34,38,22,17,0,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])],
      .solve (.binary 1) [(1669,[1290]),(839,[485,738])],
      .solve (.binary 0) [(1669,[302]),(73,[45,13,68,63,42,0,36,69,50,34,19,34,70,54,70,22,69,20,62,20,25,12,48])],
      .solve (.binary 4) [(1669,[866])]] (by decide +kernel)
  have b1681 : Scope 1681 1691 :=
    certify 1681 [
      .power 41 1,
      .solve (.binary 1) [(1669,[65]),(29,[11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15])],
      .solve (.binary 0) [(1669,[536]),(17,[8,3,4,4,15,10,7,8,0,0,0,0,0,0,0,0,0,9,14,13,13,2,7,10,9,0,0,0,0,0,12,0,0,0,6,15,3,3,7,16,1,6,0,0,0,0,0,11,0,0,0,3,16,10,10,12,8,9,3,0,0,0,0,0,10,0,0,0,9,14,13,13,2,7,10,9,0,0,0,0,0,2,0,0,0,10,8,5,5,6,4,13,10,0,0,0,0,0,4])],
      .solve (.binary 2) [(1669,[1178]),(421,[314,23,364,297])],
      .solve (.binary 0) [(1669,[915]),(337,[294,91,317,148,236])],
      .solve (.binary 1) [(1669,[391]),(281,[60,57,154,251,170,93])],
      .solve (.binary 0) [(1669,[607]),(241,[184,131,82,76,220,87,163])],
      .solve (.binary 3) [(1669,[1161]),(211,[123,158,106,201,133,0,131,53])],
      .solve (.binary 0) [(1669,[334]),(563,[122,520,294])],
      .solve (.binary 1) [(1669,[500]),(563,[500,232,425])]] (by decide +kernel)
  have b1691 : Scope 1691 1701 :=
    certify 1691 [
      .solve (.binary 0) [(1669,[430]),(89,[39,55,16,52,5,42,82,72,13,51,76,54,63,65,64,86,52,2,81])],
      .solve (.binary 2) [(1669,[464]),(47,[12,29,20,26,25,0,25,42,26,35,14,45,37,36,41,1,28,31,45,21,29,22,31,0,0,0,0,0,0,0,0,0,0,0,0,21])],
      .power 1693 0,
      .solve (.binary 1) [(1693,[141])],
      .solve (.binary 0) [(1693,[874]),(113,[33,108,79,89,62,85,102,107,12,36,62,5,98,17,4])],
      .solve (.binary 5) [(1693,[1163])],
      .power 1697 0,
      .solve (.binary 1) [(1697,[707])],
      .power 1699 0,
      .solve (.binary 2) [(1699,[991])]] (by decide +kernel)
  have b1701 : Scope 1701 1711 :=
    certify 1701 [
      .solve (.one 241) [(1699,[271]),(17,[11,4,16,2,3,8,9,6,2,13,8,1,15,4,9,2,13,14,14,16,2,6,8,10,7,6,5,7,3,11,12,10,7,3,15,15,5,7,4,11,1,16,4,9,16,2,13,8,1,12,10,16,16,11,12,2,14,9,8,2,13,8,1,15,4,9,2,13,14,14,16,2,6,8,10,7,6,5,7,3,11,12,10,7,3,12,0,13,8,14,15,14,2,5,7,3,11,12,10,14])],
      .solve (.binary 1) [(1699,[656]),(37,[32,31,2,33,32,34,24,34,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,25,4,29,27,31,11,31,15])],
      .solve (.binary 0) [(1699,[773]),(131,[45,61,12,59,69,36,38,2,64,5,110,52,18])],
      .solve (.binary 3) [(1699,[905])],
      .solve (.binary 0) [(1699,[770]),(31,[17,12,17,22,19,9,3,7,21,11,21,4,29,26,28,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,3,24,3,13,7,18,6,14,11,22,11,8,27,21,25,0,0,0,0,0,0,0,0,13])],
      .solve (.binary 1) [(1699,[1256]),(853,[661,463])],
      .solve (.binary 0) [(1699,[1333]),(569,[147,214,51])],
      .solve (.binary 2) [(1699,[375]),(61,[3,18,46,53,47,28,22,20,2,7,23,22,36,33,35,17,33,60,55,53,19,23,49,7,54,27,60,10])],
      .power 1709 0,
      .solve (.binary 1) [(1709,[712])]] (by decide +kernel)
  have b1711 : Scope 1711 1721 :=
    certify 1711 [
      .solve (.binary 0) [(1709,[606]),(59,[16,11,26,47,37,21,54,1,3,28,48,30,50,58,24,52,30,12,26,43,17,8,19,34,1,8,27,43,38])],
      .solve (.binary 4) [(1709,[848])],
      .solve (.binary 0) [(1709,[1074]),(571,[279,11,292])],
      .solve (.binary 1) [(1709,[458]),(857,[31,93])],
      .solve (.one 241) [(1709,[177]),(857,[2,5])],
      .solve (.binary 2) [(1709,[44]),(13,[5,3,0,0,0,0,0,0,0,0,0,0,0,12,7,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,3,6,0,0,0,0,0,0,0,0,0,0,0,9,4,0,0,0,0,0,0,0,0,0,0,0,1,6,0,0,0,0,0,0,0,0,0,0,0,7,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,8])],
      .solve (.binary 0) [(1709,[377]),(101,[67,59,88,63,2,24,59,80,6,44,48,41,53,95,62,2,52])],
      .solve (.binary 1) [(1709,[858]),(859,[205,333])],
      .solve (.binary 0) [(1709,[403]),(191,[27,82,145,67,115,71,128,28,15])],
      .solve (.binary 3) [(1709,[78]),(43,[26,0,33,12,13,9,28,5,1,31,17,4,28,5,27,4,27,24,26,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13])]] (by decide +kernel)
  have b1721 : Scope 1721 1731 :=
    certify 1721 [
      .power 1721 0,
      .solve (.binary 1) [(1721,[717])],
      .power 1723 0,
      .solve (.binary 2) [(1723,[1005])],
      .solve (.binary 0) [(1723,[1323]),(23,[12,2,5,5,8,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,13,21,21,6,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,16,17,17,18,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,17,8,8,22,16])],
      .solve (.binary 1) [(1723,[955]),(863,[558,313])],
      .solve (.binary 0) [(1723,[1010]),(157,[43,94,51,155,120,25,137,34,94,16,74])],
      .solve (.binary 6) [(1723,[1125])],
      .solve (.binary 0) [(1723,[449]),(13,[3,5,0,0,0,0,0,0,0,0,0,0,0,2,12,11,0,0,0,0,0,0,0,0,0,0,11,1,6,0,0,0,0,0,0,0,0,0,0,7,3,2,0,0,0,0,0,0,0,0,0,0,8,9,12,0,0,0,0,0,0,0,0,0,0,11,1,6,0,0,0,0,0,0,0,0,0,0,12,7,2,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,5])],
      .solve (.binary 1) [(1723,[706]),(173,[73,136,155,20,85,54,20,146,130,127])]] (by decide +kernel)
  have b1731 : Scope 1731 1741 :=
    certify 1731 [
      .solve (.binary 0) [(1723,[103]),(577,[270,389,427])],
      .solve (.binary 2) [(1723,[988]),(433,[336,280,128,149])],
      .power 1733 0,
      .solve (.binary 1) [(1733,[722])],
      .solve (.binary 0) [(1733,[1150]),(347,[335,242,338,327,286])],
      .solve (.binary 3) [(1733,[952])],
      .solve (.binary 0) [(1733,[44]),(193,[148,13,44,84,45,29,106,87,168])],
      .solve (.binary 1) [(1733,[646]),(79,[43,53,41,17,70,15,63,33,41,75,52,22,62,12,73,72,26,66,18,0,20,22])],
      .solve (.binary 0) [(1733,[810]),(47,[27,46,29,46,43,17,37,29,0,3,3,16,5,38,41,25,17,5,21,6,27,42,22,0,0,0,0,0,0,0,0,0,0,0,0,0,5])],
      .solve (.binary 2) [(1733,[671]),(29,[5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,16])]] (by decide +kernel)
  have b1741 : Scope 1741 1751 :=
    certify 1741 [
      .power 1741 0,
      .solve (.binary 1) [(1741,[145])],
      .solve (.binary 0) [(1741,[635]),(83,[14,81,74,24,46,1,68,13,51,73,30,25,71,63,81,4,33,81,25,68,63])],
      .solve (.binary 4) [(1741,[407])],
      .solve (.binary 0) [(1741,[1402]),(349,[145,274,30,181,153])],
      .solve (.binary 1) [(1741,[349]),(97,[8,86,66,0,91,34,61,28,44,57,82,79,21,36,64,15,94,22])],
      .power 1747 0,
      .solve (.binary 2) [(1747,[1019])],
      .solve (.binary 0) [(1747,[1518]),(53,[11,38,42,20,18,37,8,30,41,51,10,40,1,14,43,30,21,10,36,46,18,46,7,42,39,21,0,0,0,0,0,0,19])],
      .solve (.binary 1) [(1747,[451]),(53,[24,34,43,15,49,37,12,50,34,22,14,10,5,8,44,35,52,43,25,43,23,43,28,8,52,24,37,32,42,22,9,35,36])]] (by decide +kernel)
  exact (append (append (append (append b1501 (append b1511 b1521)) (append b1531 (append b1541 b1551))) (append (append b1561 (append b1571 b1581)) (append b1591 (append b1601 b1611)))) (append (append (append b1621 (append b1631 b1641)) (append b1651 (append b1661 b1671))) (append (append b1681 (append b1691 b1701)) (append (append b1711 b1721) (append b1731 b1741)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block1751 : Scope 1751 2001 := by
  have b1751 : Scope 1751 1761 :=
    certify 1751 [
      .solve (.binary 0) [(1747,[1001]),(103,[79,76,8,57,102,84,50,46,69,64,88,40,35,1,102,33,73])],
      .solve (.binary 3) [(1747,[1513])],
      .power 1753 0,
      .solve (.binary 1) [(1753,[146])],
      .solve (.binary 0) [(1753,[1746]),(13,[1,3,11,0,12,0,0,0,0,0,0,0,0,5,2,3,0,1,0,0,0,0,0,0,0,0,8,11,10,0,3,0,0,0,0,0,0,0,0,11,7,4,0,9,0,0,0,0,0,0,0,0,7,8,12,0,10,0,0,0,0,0,0,0,0,8,11,10,0,12,0,0,0,0,0,0,0,0,4,12,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,7])],
      .solve (.binary 2) [(1753,[364])],
      .solve (.binary 0) [(1753,[528]),(251,[111,27,117,160,50,23,244])],
      .solve (.binary 1) [(1753,[1615]),(293,[211,230,185,64,237,147])],
      .power 1759 0,
      .solve (.binary 5) [(1759,[1026])]] (by decide +kernel)
  have b1761 : Scope 1761 1771 :=
    certify 1761 [
      .solve (.binary 0) [(1759,[1398]),(587,[44,471,472])],
      .solve (.binary 1) [(1759,[1369]),(881,[316,856])],
      .solve (.binary 0) [(1759,[204]),(43,[32,40,34,39,19,37,30,17,15,36,32,8,32,42,12,27,32,7,17,28,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37])],
      .solve (.binary 2) [(1759,[502]),(43,[37,24,37,30,30,29,37,13,13,19,0,42,17,29,4,35,23,34,30,12,4,31,24,38,10,23,40,6,31,24,38,10,23,40,6,31,24,38,10,23,40])],
      .solve (.binary 0) [(1759,[34]),(353,[150,320,81,59,51])],
      .solve (.binary 1) [(1759,[1355]),(883,[551,832])],
      .solve (.binary 0) [(1759,[1377]),(31,[30,3,5,14,25,0,8,1,15,5,25,12,6,15,20,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,29,6,10,28,19,0,16,2,30,10,19,24,12,30,9,0,0,0,0,0,0,0,0,0,0,19])],
      .solve (.binary 3) [(1759,[400]),(17,[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,15])],
      .solve (.binary 0) [(1759,[29]),(61,[37,36,6,2,51,58,16,16,56,37,57,29,9,60,22,45,49,20,24,60,15,37,24,5,55,28,38,24,57])],
      .solve (.binary 1) [(1759,[1415]),(59,[32,46,7,30,2,11,4,48,26,19,43,5,35,12,16,50,35,0,48,32,58,11,1,22,37,29,30,16,19,44])]] (by decide +kernel)
  have b1771 : Scope 1771 1781 :=
    certify 1771 [
      .solve (.binary 0) [(1759,[1164]),(23,[18,22,16,12,17,8,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,5,12,9,7,6,19,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,15,13,4,21,18,11,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,3,21,10,18,22,16,6])],
      .solve (.binary 2) [(1759,[1078]),(443,[322,399,283,347])],
      .solve (.binary 0) [(1759,[10]),(197,[140,100,66,132,193,74,163,42,39])],
      .solve (.binary 1) [(1759,[1112]),(887,[318,119])],
      .solve (.binary 0) [(1759,[1042]),(71,[41,31,70,36,5,48,39,23,3,65,35,23,9,47,65,40,63,7,55,24,50,23,11,14,21])],
      .solve (.binary 4) [(1759,[192]),(37,[15,16,22,20,0,31,11,24,31,4,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,32,7,3,0,25,22,11,25,8,34])],
      .power 1777 0,
      .solve (.binary 1) [(1777,[148])],
      .solve (.binary 0) [(1777,[1755]),(593,[575,529,417])],
      .solve (.binary 2) [(1777,[1504])]] (by decide +kernel)
  have b1781 : Scope 1781 1791 :=
    certify 1781 [
      .solve (.binary 0) [(1777,[761]),(137,[120,124,127,9,49,14,120,63,106,31,95,59,122])],
      .solve (.binary 1) [(1777,[1362]),(11,[4,4,0,6,0,0,0,9,0,0,0,6,6,0,9,0,0,0,9,0,0,0,7,7,0,5,0,0,0,3,0,0,0,3,3,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,2,0,0,0,8,8,0,1,0,0,0,9,0,0,0,1,1,0,7,0,0,0,7,0,0,0,3,3,0,10,0,0,0,4,0,0,0,6,6,0,9,0,0,0,5])],
      .power 1783 0,
      .solve (.binary 3) [(1783,[1040])],
      .solve (.binary 0) [(1783,[166]),(17,[4,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,15])],
      .solve (.binary 1) [(1783,[813]),(47,[21,0,35,10,40,32,5,2,20,1,16,18,18,26,21,45,7,2,5,30,38,23,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42])],
      .power 1787 0,
      .solve (.binary 2) [(1787,[1638])],
      .power 1789 0,
      .solve (.binary 1) [(1789,[149])]] (by decide +kernel)
  have b1791 : Scope 1791 1801 :=
    certify 1791 [
      .solve (.binary 0) [(1789,[135]),(199,[16,106,182,113,150,147,176,160,89])],
      .solve (.binary 8) [(1789,[1497])],
      .solve (.binary 0) [(1789,[177]),(163,[150,81,124,145,75,24,118,130,62,79,44])],
      .solve (.binary 1) [(1789,[514]),(23,[9,19,14,7,16,3,12,9,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,20,22,11,12,8,9,1,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,14,20,10,13,1,4,3,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,12,4,2,21,14,10,19,7])],
      .solve (.binary 0) [(1789,[1168]),(359,[142,25,351,158,111])],
      .solve (.binary 2) [(1789,[1465]),(449,[425,63,124,191])],
      .solve (.binary 0) [(1789,[279]),(599,[51,247,286])],
      .solve (.binary 1) [(1789,[945]),(29,[27,22,26,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,2,5,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,16,11,13])],
      .solve (.binary 0) [(1789,[190]),(257,[24,51,95,155,7,238,252])],
      .solve (.binary 3) [(1789,[1620]),(257,[228,74,165,65,121,30,243])]] (by decide +kernel)
  have b1801 : Scope 1801 1811 :=
    certify 1801 [
      .power 1801 0,
      .solve (.binary 1) [(1801,[150])],
      .solve (.binary 0) [(1801,[596]),(601,[96,5,347])],
      .solve (.binary 2) [(1801,[656])],
      .solve (.binary 0) [(1801,[1568]),(19,[11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16])],
      .solve (.binary 1) [(1801,[778]),(43,[14,13,38,10,16,37,31,28,34,28,39,2,19,30,19,24,29,23,27,27,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42])],
      .solve (.binary 0) [(1801,[590]),(139,[3,1,13,0,131,107,23,131,18,22,38,133,83])],
      .solve (.binary 4) [(1801,[785])],
      .solve (.binary 0) [(1801,[1193]),(67,[25,56,25,30,39,66,4,64,49,16,8,18,13,31,20,56,3,63,57,48,66,52,9,24,58,25,0])],
      .solve (.binary 1) [(1801,[1491]),(181,[83,133,56,52,123,36,156,166,151,29])]] (by decide +kernel)
  have b1811 : Scope 1811 1821 :=
    certify 1811 [
      .power 1811 0,
      .solve (.binary 2) [(1811,[1660])],
      .solve (.binary 0) [(1811,[277]),(37,[9,34,29,35,22,13,36,10,33,32,19,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,31,21,33,7,26,35,20,29,27,1,32])],
      .solve (.binary 1) [(1811,[785]),(907,[782,794])],
      .solve (.binary 0) [(1811,[787]),(11,[7,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,8])],
      .solve (.binary 3) [(1811,[1507])],
      .solve (.binary 0) [(1811,[1765]),(79,[64,19,69,52,38,40,24,5,20,43,28,59,33,56,68,77,33,47,53,20,50,44,65])],
      .solve (.binary 1) [(1811,[1132]),(101,[72,80,7,9,37,92,85,2,92,22,38,91,97,16,62,59,38,5])],
      .solve (.binary 0) [(1811,[738]),(107,[20,33,90,58,67,42,73,30,17,64,43,63,30,44,13,8,25])],
      .solve (.binary 2) [(1811,[1229]),(107,[72,58,104,3,1,14,52,24,98,37,73,11,9,45,78,15,35])]] (by decide +kernel)
  have b1821 : Scope 1821 1831 :=
    certify 1821 [
      .solve (.binary 0) [(1811,[1442]),(607,[388,136,130])],
      .solve (.binary 1) [(1811,[917]),(911,[45,551])],
      .power 1823 0,
      .solve (.binary 5) [(1823,[1671])],
      .solve (.binary 0) [(1823,[777]),(73,[7,55,26,64,37,38,53,19,72,28,25,53,42,69,66,43,52,13,18,65,34,27,25,59,29])],
      .solve (.binary 1) [(1823,[1084]),(73,[59,31,4,1,17,13,1,67,28,17,57,31,61,34,13,22,30,52,33,33,0,14,14,44,15])],
      .solve (.binary 0) [(1823,[1713]),(29,[20,13,3,14,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,17,24,25,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,20,18,26,13])],
      .solve (.binary 2) [(1823,[478]),(457,[383,75,387,168])],
      .solve (.binary 0) [(1823,[784]),(59,[14,58,37,4,40,9,34,15,55,49,36,23,3,51,40,41,12,13,43,32,6,12,9,51,20,27,17,9,8,0,46])],
      .solve (.binary 1) [(1823,[1317]),(61,[14,21,0,28,0,29,31,55,25,35,5,35,42,33,46,53,54,20,21,18,15,57,48,34,13,3,25,6,19])]] (by decide +kernel)
  have b1831 : Scope 1831 1841 :=
    certify 1831 [
      .power 1831 0,
      .solve (.binary 3) [(1831,[1068])],
      .solve (.binary 0) [(1831,[482]),(47,[35,26,15,14,0,42,10,24,1,19,27,45,37,1,8,15,39,3,4,18,30,37,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])],
      .solve (.binary 1) [(1831,[1770]),(131,[117,65,84,2,105,54,88,63,57,126,94,87,107,120])],
      .solve (.binary 0) [(1831,[531]),(367,[28,70,190,234,25])],
      .solve (.binary 2) [(1831,[74]),(17,[9,8,0,16,0,8,0,0,0,0,0,0,0,0,0,0,0,2,15,0,13,0,7,0,0,0,0,0,0,0,0,0,0,0,12,5,0,10,0,3,0,0,0,0,0,0,0,0,0,0,0,5,12,0,7,0,14,0,0,0,0,0,0,0,0,0,0,0,4,13,0,9,0,2,0,0,0,0,0,0,0,0,0,0,0,14,3,0,6,0,2,0,0,0,0,0,0,0,0,0,0,0,3,14,0,11,0,10])],
      .solve (.binary 0) [(1831,[1699]),(167,[127,33,122,107,22,82,140,122,165,109,137])],
      .solve (.binary 1) [(1831,[890]),(919,[54,37])],
      .solve (.binary 0) [(1831,[1588]),(613,[9,363,327])],
      .solve (.binary 4) [(1831,[1025])]] (by decide +kernel)
  have b1841 : Scope 1841 1851 :=
    certify 1841 [
      .solve (.binary 0) [(1831,[1687]),(263,[44,220,127,68,159,170,221])],
      .solve (.binary 1) [(1831,[10]),(307,[220,265,89,221,211,5])],
      .solve (.binary 0) [(1831,[19]),(97,[67,70,16,8,27,80,77,9,8,25,27,44,30,37,51,46,34,48,90])],
      .solve (.binary 2) [(1831,[824]),(461,[409,246,355,84])],
      .solve (.binary 0) [(1831,[10]),(41,[15,5,25,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,10,9,10])],
      .solve (.binary 1) [(1831,[1137]),(71,[1,24,17,36,60,36,49,3,61,9,2,66,13,0,69,22,68,69,1,70,31,57,62,8,69,6])],
      .power 1847 0,
      .solve (.binary 3) [(1847,[1693])],
      .power 43 1,
      .solve (.binary 1) [(1847,[568]),(37,[26,31,25,27,0,3,8,11,13,35,33,11,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,25,13,17,0,6,16,22,26,33,29,22,22])]] (by decide +kernel)
  have b1851 : Scope 1851 1861 :=
    certify 1851 [
      .solve (.binary 0) [(1847,[386]),(617,[559,117,73])],
      .solve (.binary 2) [(1847,[356]),(463,[185,236,161,181])],
      .solve (.binary 0) [(1847,[215]),(109,[106,91,43,9,51,103,17,42,4,83,96,0,13,32,13,38,73])],
      .solve (.binary 1) [(1847,[6]),(103,[51,9,15,30,17,60,20,97,14,16,23,56,34,71,68,35,56,98])],
      .solve (.binary 0) [(1847,[1380]),(53,[33,37,10,15,45,41,29,2,41,29,49,33,14,43,50,48,18,15,11,17,39,10,42,50,20,26,0,0,0,0,0,0,0,0,36])],
      .solve (.binary 6) [(1847,[1657])],
      .solve (.binary 0) [(1847,[1307]),(619,[447,369,160])],
      .solve (.binary 1) [(1847,[349]),(929,[376,271])],
      .solve (.binary 0) [(1847,[927]),(13,[4,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7])],
      .solve (.binary 2) [(1847,[1771]),(31,[21,27,29,11,26,28,22,27,29,24,12,6,24,17,12,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,11,23,27,22,21,25,13,23,27,17,24,12,17,3,24,0,0,0,0,0,0,0,0,0,0,0,0,0,30])]] (by decide +kernel)
  have b1861 : Scope 1861 1871 :=
    certify 1861 [
      .power 1861 0,
      .solve (.binary 1) [(1861,[155])],
      .solve (.binary 0) [(1861,[1431]),(23,[1,22,0,22,18,2,8,22,15,17,20,5,0,0,0,0,0,0,0,0,0,0,0,18,5,0,5,2,13,6,5,17,7,15,22,0,0,0,0,0,0,0,0,0,0,0,8,15,0,15,6,16,18,15,5,21,22,17,0,0,0,0,0,0,0,0,0,0,0,20,3,0,3,15,17,22,3,1,18,9,20])],
      .solve (.binary 3) [(1861,[142])],
      .solve (.binary 0) [(1861,[1029]),(373,[105,116,267,299,345])],
      .solve (.binary 1) [(1861,[1703]),(311,[290,22,106,152,190,266])],
      .power 1867 0,
      .solve (.binary 2) [(1867,[1089])],
      .solve (.binary 0) [(1867,[677]),(89,[18,33,18,46,9,3,70,2,88,77,5,46,67,63,56,17,69,68,87,15,52])],
      .solve (.binary 1) [(1867,[1455]),(17,[9,8,4,12,11,3,3,15,0,0,0,0,0,0,0,0,0,2,15,16,14,10,12,12,10,0,0,0,0,0,0,0,0,0,12,5,11,16,9,4,4,13,0,0,0,0,0,0,0,0,0,5,12,6,1,8,13,13,14,0,0,0,0,0,0,0,0,0,4,13,15,11,3,7,7,13,0,0,0,0,0,0,0,0,0,14,3,10,13,2,16,16,1,0,0,0,0,0,0,0,0,0,3,14,7,4,15,1,1,8])]] (by decide +kernel)
  have b1871 : Scope 1871 1881 :=
    certify 1871 [
      .power 1871 0,
      .solve (.binary 4) [(1871,[1715])],
      .power 1873 0,
      .solve (.binary 1) [(1873,[156])],
      .solve (.binary 0) [(1873,[1137]),(5,[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])],
      .solve (.binary 2) [(1873,[874])],
      .power 1877 0,
      .solve (.binary 1) [(1877,[782])],
      .power 1879 0,
      .solve (.binary 3) [(1879,[1096])]] (by decide +kernel)
  have b1881 : Scope 1881 1891 :=
    certify 1881 [
      .solve (.binary 0) [(1879,[1786]),(19,[6,17,9,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,14,13,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,16,4,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,9,7,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,15,18,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,9,7,3])],
      .solve (.binary 1) [(1879,[623]),(941,[162,309])],
      .solve (.binary 0) [(1879,[810]),(269,[182,225,208,3,9,91,133])],
      .solve (.binary 2) [(1879,[487]),(157,[138,110,29,63,126,132,108,122,120,39,32,140])],
      .solve (.binary 0) [(1879,[69]),(29,[16,17,23,6,27,25,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,20,10,19,13,26,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,15,22,7,17,5,26])],
      .solve (.binary 1) [(1879,[223]),(41,[17,6,5,1,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,12,10,2,16])],
      .solve (.binary 0) [(1879,[266]),(37,[25,27,18,5,29,15,1,3,1,20,13,31,4,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,17,36,10,21,30,2,6,2,3,26,25,8,20])],
      .solve (.binary 5) [(1879,[937])],
      .power 1889 0,
      .solve (.binary 1) [(1889,[787])]] (by decide +kernel)
  have b1891 : Scope 1891 1901 :=
    certify 1891 [
      .solve (.binary 0) [(1889,[874]),(61,[54,38,10,42,53,26,43,24,27,8,57,25,53,33,39,10,36,18,21,31,22,20,2,9,30,47,25,55,10,54,46])],
      .solve (.binary 2) [(1889,[599])],
      .solve (.binary 0) [(1889,[1392]),(631,[234,400,510])],
      .solve (.binary 1) [(1889,[306]),(947,[336,941])],
      .solve (.binary 0) [(1889,[598]),(379,[245,342,223,337,14])],
      .solve (.binary 3) [(1889,[98])],
      .solve (.binary 0) [(1889,[172]),(271,[53,268,101,250,187,85,138])],
      .solve (.binary 1) [(1889,[1362]),(73,[18,71,24,53,46,42,59,45,53,7,68,10,28,2,40,50,16,35,7,60,47,54,47,52,55,44])],
      .solve (.binary 0) [(1889,[130]),(211,[45,200,191,134,97,17,209,20,107])],
      .solve (.binary 2) [(1889,[41]),(19,[15,7,4,7,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,8,10,8,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,1,6,1,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,16,1,16,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,14,8,14,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,16,1,16,15])]] (by decide +kernel)
  have b1901 : Scope 1901 1911 :=
    certify 1901 [
      .power 1901 0,
      .solve (.binary 1) [(1901,[792])],
      .solve (.binary 0) [(1901,[1253]),(173,[82,78,153,82,78,54,102,129,79,62,94])],
      .solve (.binary 4) [(1901,[748])],
      .solve (.binary 0) [(1901,[11]),(127,[64,116,50,9,65,87,35,109,115,19,38,121,30,14,126])],
      .solve (.binary 1) [(1901,[861]),(953,[442,196])],
      .power 1907 0,
      .solve (.binary 2) [(1907,[1748])],
      .solve (.binary 0) [(1907,[714]),(83,[64,45,29,74,12,23,33,3,17,49,3,2,5,31,37,0,53,40,30,27,27,35,50])],
      .solve (.binary 1) [(1907,[816]),(191,[138,123,163,98,38,16,47,93,122,90])]] (by decide +kernel)
  have b1911 : Scope 1911 1921 :=
    certify 1911 [
      .solve (.binary 0) [(1907,[1904]),(13,[6,6,6,11,0,0,0,0,0,0,0,0,0,9,9,9,3,0,0,0,0,0,0,0,0,0,12,12,12,2,0,0,0,0,0,0,0,0,0,9,9,9,4,0,0,0,0,0,0,0,0,0,9,9,9,4,0,0,0,0,0,0,0,0,0,1,1,1,8,0,0,0,0,0,0,0,0,0,8,8,8,10,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,4])],
      .solve (.binary 3) [(1907,[1816])],
      .power 1913 0,
      .solve (.binary 1) [(1913,[797])],
      .solve (.binary 0) [(1913,[1206]),(383,[147,1,310,120,371])],
      .solve (.binary 2) [(1913,[1618])],
      .solve (.binary 0) [(1913,[784]),(71,[35,46,42,33,55,64,67,25,0,28,11,70,38,36,11,52,57,1,57,40,27,50,3,29,14,48,67])],
      .solve (.binary 1) [(1913,[140]),(137,[66,12,108,28,45,109,54,20,126,66,108,88,72,1])],
      .solve (.binary 0) [(1913,[733]),(101,[43,1,66,40,10,41,23,24,74,13,50,33,41,67,84,91,16,91,95])],
      .solve (.binary 7) [(1913,[1466])]] (by decide +kernel)
  have b1921 : Scope 1921 1931 :=
    certify 1921 [
      .solve (.binary 0) [(1913,[144]),(113,[10,86,93,79,88,40,42,59,18,13,34,6,74,8,28,95,105])],
      .solve (.binary 1) [(1913,[732]),(31,[10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27])],
      .solve (.binary 0) [(1913,[447]),(641,[539,335,402])],
      .solve (.binary 2) [(1913,[1630]),(37,[19,15,15,2,12,32,6,12,24,27,26,14,8,31,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,30,30,4,24,27,12,24,11,17,15,28,16,25,35])],
      .solve (.binary 0) [(1913,[787]),(13,[6,12,3,10,9,1,11,4,5,3,7,12,2,5,0,8,8,8,5,3,7,12,2,9,8,10,5,12,4,11,10,3,7,12,2,9,8,10,6,10,3,2,7,10,8,10,6,1,11,4,5,3,3,4,0,11,2,11,4,5,3,7,12,2,9,9,12,0,7,6,0,0,0,0,0,0,0,0,8,3,4,9,12,12,2,9,8,10,6,1,11,4,5,3,7,12,1,11,4,5,3,7,12,2,9,8,10,6,1,1,11,4,5,3,7,12,2,9,8,10,6,1,1,11,4,5,3,7,12,2,9,8,10,6,1,2,9,8,10,6,1,11,4,5,3,7,12,2]),(11,[6,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,9])],
      .solve (.binary 1) [(1913,[505]),(107,[17,10,83,54,26,70,105,65,0,56,83,46,65,95,37,50,106,26])],
      .solve (.binary 0) [(1913,[389]),(47,[8,19,33,5,11,40,31,29,23,36,2,40,2,24,28,25,10,16,26,34,35,22,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])],
      .solve (.binary 3) [(1913,[1879]),(241,[61,17,238,13,128,211,31,107])],
      .solve (.binary 0) [(1913,[75]),(643,[244,146,388])],
      .solve (.binary 1) [(1913,[362]),(193,[184,35,77,45,111,111,127,18,74,54])]] (by decide +kernel)
  have b1931 : Scope 1931 1941 :=
    certify 1931 [
      .power 1931 0,
      .solve (.binary 2) [(1931,[1770])],
      .power 1933 0,
      .solve (.binary 1) [(1933,[161])],
      .solve (.binary 0) [(1933,[659]),(43,[21,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,9])],
      .solve (.binary 4) [(1933,[298])],
      .solve (.binary 0) [(1933,[1932]),(149,[105,99,34,72,75,15,84,140,75,95,138,29,101])],
      .solve (.binary 1) [(1933,[135]),(19,[15,16,12,16,16,14,2,0,0,0,0,0,0,0,0,0,0,0,0,9,2,11,2,2,16,15,0,0,0,0,0,0,0,0,0,0,0,0,13,5,18,5,5,2,17,0,0,0,0,0,0,0,0,0,0,0,0,18,4,3,4,4,13,7,0,0,0,0,0,0,0,0,0,0,0,0,11,13,5,13,13,9,16,0,0,0,0,0,0,0,0,0,0,0,0,18,4,3,4,4,13,2])],
      .solve (.binary 0) [(1933,[1871]),(277,[156,215,155,176,227,181,58])],
      .solve (.binary 2) [(1933,[183]),(97,[87,45,47,80,60,65,59,37,81,66,83,80,5,91,90,22,71,52,29,12])]] (by decide +kernel)
  have b1941 : Scope 1941 1951 :=
    certify 1941 [
      .solve (.binary 0) [(1933,[787]),(647,[508,594,266])],
      .solve (.binary 1) [(1933,[725]),(971,[508,238])],
      .solve (.binary 0) [(1933,[1026]),(67,[26,26,16,54,65,17,63,42,46,14,65,36,29,20,66,19,26,44,46,12,5,52,14,54,17,30,53,58,36])],
      .solve (.binary 3) [(1933,[1295]),(67,[55,32,65,49,27,33,28,32,34,56,3,52,54,49,22,24,64,18,20,22,53,62,33,22,55,14,60,35])],
      .solve (.binary 0) [(1933,[809]),(389,[210,67,156,333,155])],
      .solve (.binary 1) [(1933,[909]),(139,[35,26,20,87,105,71,51,104,44,125,33,22,128,69])],
      .solve (.binary 0) [(1933,[1237]),(59,[50,28,18,25,46,4,57,51,31,52,26,22,10,39,55,7,42,24,7,40,49,55,7,5,25,6,9,50,5,0,0,0,34])],
      .solve (.binary 2) [(1933,[311]),(487,[102,390,286,281])],
      .power 1949 0,
      .solve (.binary 1) [(1949,[812])]] (by decide +kernel)
  have b1951 : Scope 1951 1961 :=
    certify 1951 [
      .power 1951 0,
      .solve (.binary 5) [(1951,[1138])],
      .solve (.binary 0) [(1951,[1471]),(31,[11])],
      .solve (.binary 1) [(1951,[1933]),(977,[609,587])],
      .solve (.binary 0) [(1951,[1555]),(23,[17,20,20,6,2,19,21,18,19,2,4,0,0,0,0,9,0,0,0,0,0,0,0,7,15,15,16,13,20,10,2,20,13,3,0,0,0,0,15,0,0,0,0,0,0,0,21,22,22,2,16,14,7,6,14,16,9,0,0,0,0,17,0,0,0,0,0,0,0,18,9,9,5,17,12,6,15,12,17,11,0,0,0,0,20])],
      .solve (.binary 2) [(1951,[707]),(163,[114,75,51,18,96,47,114,129,15,158,66,115])],
      .solve (.binary 0) [(1951,[5]),(103,[12,57,37,50,85,7,39,93,89,33,3,93,0,32,52,31,66,83,82])],
      .solve (.binary 1) [(1951,[44]),(89,[80,84,70,9,22,76,70,28,5,9,37,6,22,34,10,52,64,83,51,51,88,35])],
      .solve (.binary 0) [(1951,[734]),(653,[327,374,318])],
      .solve (.binary 3) [(1951,[867]),(653,[185,103,461])]] (by decide +kernel)
  have b1961 : Scope 1961 1971 :=
    certify 1961 [
      .solve (.binary 0) [(1951,[1869]),(53,[36,48,51,13,0,21,39,7,26,28,22,19,34,41,34,40,6,35,42,52,2,47,46,44,26,45,0,0,0,0,0,0,0,0,0,0,28])],
      .solve (.binary 1) [(1951,[1002]),(109,[6,80,84,99,42,104,45,108,62,7,10,53,27,105,16,33,104,104])],
      .solve (.binary 0) [(1951,[975]),(151,[128,21,59,46,114,148,118,82,83,77,149,39,134])],
      .solve (.binary 2) [(1951,[177]),(491,[135,369,416,440])],
      .solve (.binary 0) [(1951,[180]),(131,[6,49,36,29,45,70,109,50,29,25,10,0,41,2,36])],
      .solve (.binary 1) [(1951,[1840]),(983,[809,257])],
      .solve (.binary 0) [(1951,[1675]),(281,[272,217,101,248,202,139,29])],
      .solve (.binary 4) [(1951,[1181]),(41,[38,32,28,29,16,23,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,35,23,15,17,32,5,10])],
      .solve (.binary 0) [(1951,[88]),(179,[44,154,14,22,125,100,69,34,96,73,106])],
      .solve (.binary 1) [(1951,[1074]),(197,[112,178,53,121,61,106,186,13,135,126])]] (by decide +kernel)
  have b1971 : Scope 1971 1981 :=
    certify 1971 [
      .solve (.binary 0) [(1951,[123]),(73,[68,14,17,22,46,48,45,15,27,7,4,56,47,68,69,28,9,46,47,19,34,7,35,18,36,48,12])],
      .solve (.binary 2) [(1951,[1542]),(29,[17,2,21,22,21,15,16,5,23,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,16,23,2,23,4,12,11,10,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,12,10,16,10,3,9,1,22,25])],
      .power 1973 0,
      .solve (.binary 1) [(1973,[822])],
      .solve (.binary 0) [(1973,[1316]),(79,[44,39,8,58,5,37,2,53,63,28,53,34,70,44,30,36,4,25,37,37,43,78,68,13,72])],
      .solve (.binary 3) [(1973,[148])],
      .solve (.binary 0) [(1973,[560]),(659,[611,287,66])],
      .solve (.binary 1) [(1973,[1229]),(43,[42,7,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41,14,17])],
      .power 1979 0,
      .solve (.binary 2) [(1979,[1814])]] (by decide +kernel)
  have b1981 : Scope 1981 1991 :=
    certify 1981 [
      .solve (.binary 0) [(1979,[64]),(283,[146,129,140,18,157,271,265])],
      .solve (.binary 1) [(1979,[1086]),(991,[403,143])],
      .solve (.binary 0) [(1979,[1286]),(661,[377,7,325])],
      .solve (.binary 6) [(1979,[1398])],
      .solve (.binary 0) [(1979,[1008]),(397,[74,131,121,178,361])],
      .solve (.binary 1) [(1979,[1581]),(331,[225,22,307,294,186,97])],
      .power 1987 0,
      .solve (.binary 2) [(1987,[1159])],
      .solve (.one 131) [(1987,[1856]),(71,[5,48,27,41,10,6,23,27,13,60,17,2,19,58,33,70,16,54,16,5,9,10,39,57,5,18,18,23])],
      .solve (.binary 1) [(1987,[521]),(199,[170,58,63,116,53,144,128,92,110,114])]] (by decide +kernel)
  have b1991 : Scope 1991 2001 :=
    certify 1991 [
      .solve (.binary 0) [(1987,[308]),(181,[132,100,153,23,4,54,36,66,94,177,174])],
      .solve (.binary 3) [(1987,[507])],
      .power 1993 0,
      .solve (.binary 1) [(1993,[166])],
      .solve (.binary 0) [(1993,[759]),(19,[8,11,1,1,0,9,17,14,14,1,0,0,0,0,0,0,0,0,0,1,18,12,12,0,13,14,16,16,4,0,0,0,0,0,0,0,0,0,12,7,11,11,0,4,16,2,2,6,0,0,0,0,0,0,0,0,0,2,17,5,5,0,7,9,13,13,6,0,0,0,0,0,0,0,0,0,16,3,2,2,0,18,15,9,9,5,0,0,0,0,0,0,0,0,0,2,17,5,5,0,7,9,13,13,12])],
      .solve (.binary 2) [(1993,[748])],
      .power 1997 0,
      .solve (.binary 1) [(1997,[832])],
      .power 1999 0,
      .solve (.binary 4) [(1999,[1166])]] (by decide +kernel)
  exact (append (append (append (append b1751 (append b1761 b1771)) (append b1781 (append b1791 b1801))) (append (append b1811 (append b1821 b1831)) (append b1841 (append b1851 b1861)))) (append (append (append b1871 (append b1881 b1891)) (append b1901 (append b1911 b1921))) (append (append b1931 (append b1941 b1951)) (append (append b1961 b1971) (append b1981 b1991)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block2001 : Scope 2001 2251 := by
  have b2001 : Scope 2001 2011 :=
    certify 2001 [
      .solve (.binary 0) [(1999,[473]),(29,[21,9,16,27,9,12,1,25,23,24,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,14,12,13,14,9,8,26,10,18,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,25,9,17,25,14,6,5,22,28,11])],
      .solve (.binary 1) [(1999,[1164]),(29,[6,16,11,18,6,11,8,27,7,18,10,25,8,13,3,23,12,5,19,20,18,22,14,1,27,4,21,16,26,25,0,25,9,28,12,13,28,26,1,18,24,10,9,11,7,15,28,2,25,8,13,3,23,12,5,19,20,18,0,23,9,19,11,0,6,14,19,9,26])],
      .power 2003 0,
      .solve (.binary 2) [(2003,[1836])],
      .solve (.binary 0) [(2003,[937]),(401,[49,179,367,304,133])],
      .solve (.binary 1) [(2003,[549]),(59,[55,17,5,45,13,3,22,4,44,12,58,34,49,2,45,56,31,32,57,12,44,40,3,22,25,50,41,9,2,0,0,0,0,28])],
      .solve (.binary 0) [(2003,[1480]),(223,[118,111,193,149,66,68,74,190,44])],
      .solve (.binary 3) [(2003,[1931])],
      .solve (.binary 0) [(2003,[747]),(41,[14,11,24,10,32,36,38,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,22,7,20,23,31,35,36])],
      .solve (.binary 1) [(2003,[303]),(67,[12,8,48,12,25,3,51,61,42,9,10,16,48,0,47,4,15,18,48,62,25,4,43,2,58,55,2,23,30,1])]] (by decide +kernel)
  have b2011 : Scope 2011 2021 :=
    certify 2011 [
      .power 2011 0,
      .solve (.binary 2) [(2011,[1173])],
      .solve (.binary 0) [(2011,[757]),(61,[57,41,6,5,18,23,37,28,22,12,29,41,35,52,9,49,28,16,37,37,33,25,49,53,5,9,15,17,60,23,0,0,54])],
      .solve (.binary 1) [(2011,[1201]),(53,[34,3,31,22,8,2,35,48,49,19,30,20,47,18,49,29,45,22,12,9,6,36,31,7,3,37,0,0,0,0,0,0,0,0,0,0,0,29])],
      .solve (.binary 0) [(2011,[208]),(31,[10,11,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,26,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,4,15])],
      .solve (.binary 5) [(2011,[1521])],
      .power 2017 0,
      .solve (.binary 1) [(2017,[168])],
      .solve (.binary 0) [(2017,[604]),(673,[332,132,279])],
      .solve (.binary 2) [(2017,[1215])]] (by decide +kernel)
  have b2021 : Scope 2021 2031 :=
    certify 2021 [
      .solve (.binary 0) [(2017,[1272]),(47,[1,26,43,9,28,23,17,15,18,3,30,6,2,17,31,39,6,35,31,24,46,27,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])],
      .solve (.binary 1) [(2017,[501]),(337,[165,199,202,31,203,78])],
      .solve (.binary 0) [(2017,[352]),(17,[5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11])],
      .solve (.binary 3) [(2017,[737])],
      .solve (.binary 0) [(2017,[1489]),(23,[6,4,14,18,20,18,21,5,18,9,9,20,6,11,1,21,4,15,16,6,11,1,21,20,18,15,16,10,12,13,15,14,0,3,11,1,21,4,15,16,14,18,18,10,3,17,14,8,22,2,7,13,16,22,19,0,9,10,3,17,12,22,2,19,8,13,20,6,11,6,9,8,7,2,6,1,18,18,13,8,8,7,9,5,13,20,6,11]),(5,[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])],
      .solve (.binary 1) [(2017,[318]),(1013,[338,965])],
      .power 2027 0,
      .solve (.binary 2) [(2027,[1858])],
      .power 2029 0,
      .solve (.binary 1) [(2029,[169])]] (by decide +kernel)
  have b2031 : Scope 2031 2041 :=
    certify 2031 [
      .solve (.binary 0) [(2029,[1524]),(677,[544,42,597])],
      .solve (.binary 4) [(2029,[1332])],
      .solve (.binary 0) [(2029,[725]),(107,[33,67,22,15,90,88,74,43,26,0,0,10,31,49,46,79,75,45,92])],
      .solve (.binary 1) [(2029,[1116]),(113,[43,44,77,47,90,49,12,23,59,34,84,69,4,59,43,87,89,70])],
      .solve (.binary 0) [(2029,[899]),(37,[30,21,26,5,5,22,27,33,32,0,25,4,30,14,35,10,1,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,5,15,10,10,7,17,29,27,0,13,8,23,28,33,20,2,26])],
      .solve (.binary 2) [(2029,[724]),(509,[142,453,211,470])],
      .solve (.binary 0) [(2029,[1863]),(97,[12,56,25,64,66,90,88,75,20,96,59,50,42,14,48,55,62,0,54,25,49])],
      .solve (.binary 1) [(2029,[1837]),(1019,[437,771])],
      .power 2039 0,
      .solve (.binary 3) [(2039,[1869])]] (by decide +kernel)
  have b2041 : Scope 2041 2051 :=
    certify 2041 [
      .solve (.binary 0) [(2039,[1754]),(157,[14,48,3,5,98,131,50,141,88,133,18,3,99])],
      .solve (.binary 1) [(2039,[1805]),(1021,[330,59])],
      .solve (.binary 0) [(2039,[1893]),(227,[179,5,91,121,19,122,66,31,225])],
      .solve (.binary 2) [(2039,[1838]),(73,[47,16,72,29,48,38,4,43,48,29,66,35,57,6,39,21,8,4,54,25,10,43,57,0,45,39,6,29])],
      .solve (.binary 0) [(2039,[807]),(409,[20,214,23,259,53])],
      .solve (.binary 1) [(2039,[129]),(31,[22,24,6,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,6,17,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,20,5,6])],
      .solve (.binary 0) [(2039,[1100]),(89,[39,25,82,68,8,82,29,49,48,1,5,11,55,10,51,5,41,86,76,5,76,68,62])],
      .power 2 10,
      .solve (.binary 0) [(2039,[755]),(683,[309,9,194])],
      .solve (.binary 1) [(2039,[1911]),(41,[27,9,7,10,2,29,0,10,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,18,14,20,4,17,0,20,6])]] (by decide +kernel)
  have b2051 : Scope 2051 2061 :=
    certify 2051 [
      .solve (.binary 0) [(2039,[379]),(293,[89,171,156,52,36,201,137])],
      .solve (.binary 2) [(2039,[369]),(19,[7,5,14,9,6,5,4,6,10,0,0,0,7,0,0,0,0,0,0,8,3,16,13,15,3,10,15,6,0,0,0,11,0,0,0,0,0,0,1,17,2,4,9,17,6,9,15,0,0,0,6,0,0,0,0,0,0,16,6,13,7,11,6,1,11,12,0,0,0,7,0,0,0,0,0,0,14,10,9,18,12,10,8,12,1,0,0,0,6,0,0,0,0,0,0,16,6,13,7,11,6,1,11,12,0,0,0,18])],
      .power 2053 0,
      .solve (.binary 1) [(2053,[171])],
      .solve (.binary 0) [(2053,[539]),(137,[48,84,46,8,67,75,82,85,89,67,43,23,68,31,66])],
      .solve (.binary 3) [(2053,[446])],
      .solve (.binary 0) [(2053,[1260]),(17,[4,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,1])],
      .solve (.binary 1) [(2053,[252]),(7,[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6])],
      .solve (.binary 0) [(2053,[8]),(71,[59,58,32,51,35,42,66,5,18,20,27,65,60,41,48,12,17,56,65,64,19,62,67,39,5,23,35,11,0])],
      .solve (.binary 2) [(2053,[103]),(103,[16,53,96,18,19,39,19,56,17,4,60,89,48,18,45,15,91,7,82,85])]] (by decide +kernel)
  have b2061 : Scope 2061 2071 :=
    certify 2061 [
      .solve (.binary 0) [(2053,[1135]),(229,[57,150,7,73,83,189,29,223,95])],
      .solve (.binary 1) [(2053,[154]),(1031,[916,450])],
      .power 2063 0,
      .solve (.binary 4) [(2063,[1891])],
      .solve (.binary 0) [(2063,[1264]),(59,[47,49,36,58,52,57,12,57,27,33,50,3,15,29,24,0,42,6,38,30,22,54,45,49,54,22,31,37,49,0,0,0,0,0,49])],
      .solve (.binary 1) [(2063,[1013]),(1033,[432,7])],
      .solve (.binary 0) [(2063,[1423]),(13,[11,6,3,0,0,0,0,0,0,0,0,0,0,9,12,10,0,0,0,0,0,0,0,0,0,0,1,10,3,0,0,0,0,0,0,0,0,0,0,12,3,10,0,0,0,0,0,0,0,0,0,0,3,4,11,0,0,0,0,0,0,0,0,0,0,3,4,4,0,0,0,0,0,0,0,0,0,0,11,6,4,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,11])],
      .solve (.binary 2) [(2063,[879]),(47,[5,44,31,16,0,40,32,9,26,23,37,0,11,7,20,16,6,25,28,23,2,24,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17])],
      .power 2069 0,
      .solve (.binary 1) [(2069,[862])]] (by decide +kernel)
  have b2071 : Scope 2071 2081 :=
    certify 2071 [
      .solve (.binary 0) [(2069,[640]),(109,[61,66,64,55,73,49,93,15,59,79,93,77,64,96,90,15,14,76,32])],
      .solve (.binary 3) [(2069,[491])],
      .solve (.binary 0) [(2069,[1810]),(691,[323,178,309])],
      .solve (.binary 1) [(2069,[1517]),(61,[27,38,14,5,46,54,21,2,25,34,35,56,41,25,51,37,46,51,34,8,48,3,52,55,56,50,13,0,26,42,0,0,0,31])],
      .solve (.binary 0) [(2069,[1502]),(83,[60,27,73,55,47,23,65,11,63,10,2,69,77,48,5,0,82,37,55,46,8,55,15,81,58])],
      .solve (.binary 2) [(2069,[1614]),(173,[162,124,123,30,42,94,141,128,164,91,47,79])],
      .solve (.binary 0) [(2069,[1374]),(67,[56,24,45,65,39,47,53,52,50,36,35,22,50,15,56,23,43,12,63,3,61,31,48,41,43,11,39,42,43,55])],
      .solve (.binary 1) [(2069,[862]),(1039,[680,368])],
      .solve (.binary 0) [(2069,[258]),(11,[2,1,0,0,0,0,0,0,0,0,0,1,6,0,0,0,0,0,0,0,0,0,5,9,0,0,0,0,0,0,0,0,0,6,9,0,0,0,0,0,0,0,0,0,7,4,0,0,0,0,0,0,0,0,0,5,6,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,4,8,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,10,1,0,0,0,0,0,0,0,0,0,1,6,0,0,0,0,0,0,0,0,0,3,8,0,0,0,0,0,0,0,0,0,10,7,0,0,0,0,0,0,0,0,0,0,10])],
      .solve (.binary 5) [(2069,[317])]] (by decide +kernel)
  have b2081 : Scope 2081 2091 :=
    certify 2081 [
      .power 2081 0,
      .solve (.binary 1) [(2081,[867])],
      .power 2083 0,
      .solve (.binary 2) [(2083,[1215])],
      .solve (.binary 0) [(2083,[1297]),(139,[7,85,132,64,34,137,100,53,103,57,105,24,121,22,49])],
      .solve (.binary 1) [(2083,[320]),(149,[84,52,94,125,93,40,15,120,4,10,80,40,48,97])],
      .power 2087 0,
      .solve (.binary 3) [(2087,[1913])],
      .power 2089 0,
      .solve (.binary 1) [(2089,[174])]] (by decide +kernel)
  have b2091 : Scope 2091 2101 :=
    certify 2091 [
      .solve (.binary 0) [(2089,[1333]),(41,[19,31,29,12,4,34,9,13,20,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38,21,17,24,8,27,18,26,40,23])],
      .solve (.binary 2) [(2089,[605])],
      .solve (.binary 0) [(2089,[1253]),(23,[4,16,14,17,12,17,6,13,2,10,4,0,0,0,0,0,0,0,0,0,0,3,0,3,12,22,7,9,7,16,4,13,19,3,0,0,0,0,0,0,0,0,0,0,9,0,9,13,20,21,4,21,2,12,16,11,9,0,0,0,0,0,0,0,0,0,0,3,0,11,21,4,18,10,18,5,7,17,16,11,0,0,0,0,0,0,0,0,0,0,11])],
      .solve (.binary 1) [(2089,[137]),(349,[214,140,193,16,316,26])],
      .solve (.binary 0) [(2089,[140]),(419,[335,17,15,242,390])],
      .solve (.binary 4) [(2089,[372])],
      .solve (.binary 0) [(2089,[24]),(233,[153,153,86,21,188,135,145,60,119])],
      .solve (.binary 1) [(2089,[270]),(1049,[1015,267])],
      .power 2099 0,
      .solve (.binary 2) [(2099,[1924])]] (by decide +kernel)
  have b2101 : Scope 2101 2111 :=
    certify 2101 [
      .solve (.binary 0) [(2099,[1016]),(191,[82,38,167,73,52,163,50,132,18,110,43])],
      .solve (.binary 1) [(2099,[75]),(1051,[509,898])],
      .solve (.binary 0) [(2099,[1954]),(701,[111,313,555])],
      .solve (.binary 3) [(2099,[1581])],
      .solve (.binary 0) [(2099,[1923]),(421,[8,284,160,101,147])],
      .solve (.binary 1) [(2099,[293]),(13,[1,4,1,0,8,5,0,0,0,0,0,0,0,2,8,2,0,3,0,0,0,0,0,0,0,0,6,11,6,0,9,7,0,0,0,0,0,0,0,7,2,7,0,4,4,0,0,0,0,0,0,0,5,7,5,0,1,8,0,0,0,0,0,0,0,5,7,5,0,1,4,0,0,0,0,0,0,0,1,4,1,0,8,6,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,12])],
      .solve (.binary 0) [(2099,[2072]),(43,[12,7,9,4,28,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,14,18,8,13,26])],
      .solve (.binary 2) [(2099,[1819]),(31,[11,9,21,4,19,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,10,13,1,28,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,23,2,24,21,23])],
      .solve (.binary 0) [(2099,[88]),(37,[31,1,17,14,15,19,0,3,28,31,29,4,21,16,6,33,13,9,0,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,2,34,28,30,1,0,6,19,25,21,8,5,32,12,29,26,18,0,11])],
      .solve (.binary 1) [(2099,[1066]),(211,[56,164,173,196,10,191,80,93,59,198])]] (by decide +kernel)
  have b2111 : Scope 2111 2121 :=
    certify 2111 [
      .power 2111 0,
      .solve (.binary 6) [(2111,[1935])],
      .power 2113 0,
      .solve (.binary 1) [(2113,[176])],
      .solve (.binary 0) [(2113,[1969]),(47,[19,43,40,25,42,34,40,11,22,11,39,32,31,35,32,37,21,19,27,5,26,31,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41])],
      .solve (.binary 2) [(2113,[2016])],
      .solve (.binary 0) [(2113,[1815]),(73,[38,70,41,17,37,12,44,4,34,19,53,11,60,34,49,63,14,52,55,2,24,46,66,46,13,60,63,21,56])],
      .solve (.binary 1) [(2113,[317]),(353,[225,85,121,160,32,335])],
      .solve (.binary 0) [(2113,[1925]),(163,[127,56,56,72,160,38,95,108,74,45,43,69,108])],
      .solve (.binary 3) [(2113,[1770])]] (by decide +kernel)
  have b2121 : Scope 2121 2131 :=
    certify 2121 [
      .solve (.binary 0) [(2113,[1789]),(101,[70,11,47,53,0,17,35,31,0,95,85,84,35,1,9,24,8,11,38,15,16])],
      .solve (.binary 1) [(2113,[90]),(1061,[273,39])],
      .solve (.binary 0) [(2113,[1268]),(193,[130,132,10,67,45,31,190,98,189,192,26])],
      .solve (.binary 2) [(2113,[1535]),(59,[18,4,49,3,14,34,16,9,7,4,32,42,7,46,48,53,6,11,47,14,8,10,18,15,7,47,53,35,38,0,0,0,0,0,0,44])],
      .solve (.binary 0) [(2113,[664]),(17,[15,12,15,2,10,9,0,0,0,0,0,0,0,0,0,0,0,8,3,8,9,11,5,0,0,0,0,0,0,0,0,0,0,0,12,13,12,5,8,16,0,0,0,0,0,0,0,0,0,0,0,11,2,11,6,13,12,0,0,0,0,0,0,0,0,0,0,0,13,7,13,4,3,2,0,0,0,0,0,0,0,0,0,0,0,11,2,11,6,13,5,0,0,0,0,0,0,0,0,0,0,0,7,9,7,10,16,6,0,0,0,0,0,0,0,0,0,0,0,4,10,4,13,14,16])],
      .solve (.binary 1) [(2113,[858]),(1063,[560,732])],
      .solve (.binary 0) [(2113,[991]),(709,[628,595,482])],
      .solve (.binary 4) [(2113,[1316])],
      .power 2129 0,
      .solve (.binary 1) [(2129,[887])]] (by decide +kernel)
  have b2131 : Scope 2131 2141 :=
    certify 2131 [
      .power 2131 0,
      .solve (.binary 2) [(2131,[1243])],
      .solve (.binary 0) [(2131,[1579]),(79,[57,3,72,17,4,33,38,22,57,55,56,73,71,66,29,51,54,15,36,9,5,17,16,68,25,5,44])],
      .solve (.binary 1) [(2131,[318]),(97,[72,64,76,18,63,16,76,26,19,22,14,25,32,83,62,55,27,81,43,50,90,30])],
      .solve (.binary 0) [(2131,[1211]),(61,[25,48,1,51,40,21,33,53,9,23,10,2,33,52,31,13,55,21,59,52,32,25,32,57,41,29,33,20,7,60,0,0,0,0,3])],
      .solve (.binary 3) [(2131,[1542])],
      .power 2137 0,
      .solve (.binary 1) [(2137,[178])],
      .solve (.binary 0) [(2137,[556]),(23,[21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17])],
      .solve (.binary 2) [(2137,[761])]] (by decide +kernel)
  have b2141 : Scope 2141 2151 :=
    certify 2141 [
      .power 2141 0,
      .solve (.binary 1) [(2141,[892])],
      .power 2143 0,
      .solve (.binary 5) [(2143,[1250])],
      .solve (.one 73) [(2143,[808]),(67,[36,63,41,41,37,18,38,19,49,44,58,12,5,16,46,55,29,58,57,12,51,3,24,0,43,64,51,60,62,45,40,11])],
      .solve (.binary 1) [(2143,[324]),(37,[10,10,33,2,10,15,17,35,11,34,9,29,14,28,15,15,27,1,0,0,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,20,29,4,20,30,34,33,22,31,18,21,28,19,30,30,17,2,0,0,15])],
      .solve (.binary 0) [(2143,[971]),(113,[82,52,62,41,64,112,82,26,76,87,110,74,97,9,12,95,48,3,95])],
      .solve (.binary 2) [(2143,[1032]),(179,[9,177,1,151,162,82,21,86,68,54,78,57])],
      .solve (.binary 0) [(2143,[2]),(307,[139,129,130,223,200,295,306])],
      .solve (.binary 1) [(2143,[978]),(43,[4,8,37,11,2,9,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,16,31,22,4,18,17])]] (by decide +kernel)
  have b2151 : Scope 2151 2161 :=
    certify 2151 [
      .solve (.binary 0) [(2143,[1611]),(239,[7,138,203,53,38,99,12,30,35])],
      .solve (.binary 3) [(2143,[433]),(269,[255,89,226,215,263,114,91,115])],
      .power 2153 0,
      .solve (.binary 1) [(2153,[897])],
      .solve (.binary 0) [(2153,[2059]),(431,[267,331,326,67,336])],
      .solve (.binary 2) [(2153,[617])],
      .solve (.binary 0) [(2153,[212]),(719,[480,141,678])],
      .solve (.binary 1) [(2153,[13]),(83,[34,46,75,44,70,79,63,43,54,36,25,48,10,23,19,28,23,1,64,40,50,30,29,68,76,27])],
      .solve (.binary 0) [(2153,[222]),(127,[60,27,43,31,77,39,98,81,35,42,17,50,117,108,37,31,43])],
      .solve (.binary 4) [(2153,[41])]] (by decide +kernel)
  have b2161 : Scope 2161 2171 :=
    certify 2161 [
      .power 2161 0,
      .solve (.binary 1) [(2161,[180])],
      .solve (.binary 0) [(2161,[1085]),(103,[53,31,81,40,57,17,10,14,97,15,72,88,50,29,35,99,26,90,81,75,62])],
      .solve (.binary 2) [(2161,[930])],
      .solve (.binary 0) [(2161,[948]),(433,[314,231,170,156,9])],
      .solve (.binary 1) [(2161,[923]),(19,[18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18])],
      .solve (.binary 0) [(2161,[1059]),(197,[46,173,139,143,166,96,150,174,59,136,147])],
      .solve (.binary 3) [(2161,[423])],
      .solve (.binary 0) [(2161,[1388]),(241,[119,98,207,184,174,37,194,157,34])],
      .solve (.binary 1) [(2161,[921]),(31,[7,19,15,0,6,1,12,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,28,27,0,17,8,3,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,21,28,0,5,6,10,9])]] (by decide +kernel)
  have b2171 : Scope 2171 2181 :=
    certify 2171 [
      .solve (.binary 0) [(2161,[2101]),(167,[120,4,37,104,48,54,47,125,154,52,133,135,39])],
      .solve (.binary 2) [(2161,[174]),(181,[97,179,15,159,153,129,128,45,126,64,43,108])],
      .solve (.binary 0) [(2161,[2043]),(53,[2,13,10,6,30,46,42,9,2,4,33,16,8,26,33,8,46,45,41,26,5,33,20,11,48,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7])],
      .solve (.binary 1) [(2161,[1829]),(1087,[620,272])],
      .solve (.binary 0) [(2161,[1766]),(29,[27,24,16,16,7,8,24,14,0,9,25,28,17,17,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,13,18,12,12,27,6,18,25,0,14,26,21,20,20,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,17,28,9,9,13,19,28,26,0,25,5,23,15,15,0,0,13])],
      .solve (.binary 7) [(2161,[44])],
      .solve (.binary 0) [(2161,[175]),(311,[255,20,275,123,298,251,122])],
      .solve (.binary 1) [(2161,[1065]),(311,[146,299,82,249,266,27,31])],
      .power 2179 0,
      .solve (.binary 2) [(2179,[1271])]] (by decide +kernel)
  have b2181 : Scope 2181 2191 :=
    certify 2181 [
      .solve (.binary 0) [(2179,[2031]),(727,[177,76,660])],
      .solve (.binary 1) [(2179,[1171]),(1091,[763,942])],
      .solve (.binary 0) [(2179,[1223]),(59,[10,25,13,18,24,16,21,15,12,5,32,52,22,34,21,56,22,3,42,45,10,46,45,26,0,34,21,9,27,0,0,0,0,0,0,0,16])],
      .solve (.binary 3) [(2179,[631])],
      .solve (.binary 0) [(2179,[1428]),(23,[10,10,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,21,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,21,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,10,9])],
      .solve (.binary 1) [(2179,[35]),(1093,[446,1052])],
      .power 3 6,
      .solve (.binary 2) [(2179,[871]),(547,[134,299,180,264])],
      .solve (.binary 0) [(2179,[371]),(199,[194,30,61,52,68,10,196,193,63,32,77])],
      .solve (.binary 1) [(2179,[1892]),(73,[25,36,14,5,13,4,11,18,62,9,60,53,42,19,10,49,23,16,16,2,46,66,13,59,37,7,31,59,7,17])]] (by decide +kernel)
  have b2191 : Scope 2191 2201 :=
    certify 2191 [
      .solve (.binary 0) [(2179,[191]),(313,[136,261,277,201,179,217,239])],
      .solve (.binary 4) [(2179,[1256])],
      .solve (.binary 0) [(2179,[764]),(43,[41,4,22,16,10,39,35,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,39,8,1,32,20,35,27,20])],
      .solve (.binary 1) [(2179,[1990]),(1097,[204,82])],
      .solve (.binary 0) [(2179,[703]),(439,[152,74,279,200,378])],
      .solve (.binary 2) [(2179,[210]),(61,[5,55,24,37,15,58,5,12,43,53,29,29,1,47,28,56,18,54,34,35,40,38,10,23,39,12,36,2,22,0,0,0,0,0,42])],
      .power 13 2,
      .solve (.binary 1) [(2179,[908]),(157,[64,55,27,139,34,95,80,137,67,2,43,102,44,57])],
      .solve (.binary 0) [(2179,[2103]),(733,[718,319,442])],
      .solve (.binary 3) [(2179,[1112]),(733,[467,77,228])]] (by decide +kernel)
  have b2201 : Scope 2201 2211 :=
    certify 2201 [
      .solve (.binary 0) [(2179,[371]),(71,[29,25,22,43,56,43,13,64,63,52,25,6,17,70,11,21,8,6,65,3,53,45,58,41,45,19,61,1,57,5,64])],
      .solve (.binary 1) [(2179,[1692]),(367,[125,151,140,357,252,144])],
      .power 2203 0,
      .solve (.binary 2) [(2203,[1285])],
      .solve (.one 127) [(2203,[1225]),(29,[21,19,27,5,13,6,28,25,8,1,16,26,8,25,28,2,25,8,24,10,9,11,7,15,28,2,25,8,13,26,1,25,16,7,10,10,19,20,9,10,9,27,13,18,22,14,1,27,4,21,16,26,6,17,24,10,9,11,17,13,16,3,16,15,7,8,13,18,14,1,10,23,16,26,6,17])],
      .solve (.binary 1) [(2203,[620]),(1103,[303,635])],
      .power 2207 0,
      .solve (.binary 5) [(2207,[2023])],
      .power 47 1,
      .solve (.binary 1) [(2207,[1017]),(17,[13,0,0,0,5,8,8,11,0,0,8,0,0,0,0,0,0,16,0,0,0,14,2,2,7,0,0,3,0,0,0,0,0,0,7,0,0,0,4,3,3,2,0,0,9,0,0,0,0,0,0,5,0,0,0,15,7,7,16,0,0,11,0,0,0,0,0,0,9,0,0,0,10,16,16,5,0,0,6,0,0,0,0,0,0,5,0,0,0,15,7,7,16,0,0,0,0,0,0,0,0,0,14,0,0,0,8,6,6,4,0,0,12,0,0,0,0,0,0,8,0,0,0,7,1,1,12,0,0,4])]] (by decide +kernel)
  have b2211 : Scope 2211 2221 :=
    certify 2211 [
      .solve (.binary 0) [(2207,[1326]),(67,[35,10,4,8,26,63,44,36,62,28,36,56,44,49,38,43,35,58,7,13,49,45,59,6,16,56,26,20,66,51,45,21,38])],
      .solve (.binary 2) [(2207,[765]),(79,[5,77,56,9,48,14,64,2,16,3,58,2,26,35,19,40,6,17,21,50,29,2,65,41,66,52,21,76])],
      .power 2213 0,
      .solve (.binary 1) [(2213,[922])],
      .solve (.binary 0) [(2213,[1111]),(443,[215,178,404,312,259])],
      .solve (.binary 3) [(2213,[2103])],
      .solve (.binary 0) [(2213,[684]),(739,[134,56,619])],
      .solve (.binary 1) [(2213,[1654]),(1109,[425,835])],
      .solve (.binary 0) [(2213,[879]),(317,[88,19,237,50,156,19,60])],
      .solve (.binary 2) [(2213,[1522]),(317,[83,276,60,314,60,93,40])]] (by decide +kernel)
  have b2221 : Scope 2221 2231 :=
    certify 2221 [
      .power 2221 0,
      .solve (.binary 1) [(2221,[185])],
      .solve (.binary 0) [(2221,[1432]),(19,[13,10,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,17,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,10,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,10,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,9,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,14,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,6,15])],
      .solve (.binary 4) [(2221,[713])],
      .solve (.binary 0) [(2221,[1582]),(89,[24,75,37,73,35,42,43,45,3,40,76,30,9,33,9,6,34,31,22,71,88,33,59,1,50])],
      .solve (.binary 1) [(2221,[556]),(53,[6,15,24,21,48,4,13,51,51,5,13,7,36,6,14,7,11,22,18,31,34,48,36,25,28,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42])],
      .solve (.binary 0) [(2221,[1719]),(131,[81,35,58,66,112,70,122,84,122,43,105,125,39,17,61,5,17])],
      .solve (.binary 2) [(2221,[893]),(557,[502,106,511,335])],
      .solve (.binary 0) [(2221,[1394]),(743,[646,636,576])],
      .solve (.binary 1) [(2221,[2005]),(223,[168,123,81,182,209,28,148,190,171,94])]] (by decide +kernel)
  have b2231 : Scope 2231 2241 :=
    certify 2231 [
      .solve (.binary 0) [(2221,[728]),(97,[24,61,23,69,12,70,73,8,79,30,83,55,58,23,63,96,4,76,54,13,78,33,17])],
      .solve (.binary 3) [(2221,[1665]),(97,[8,51,84,41,13,4,7,55,57,87,67,92,54,68,16,27,8,50,0,54,42,74,48])],
      .solve (.binary 0) [(2221,[1052]),(29,[6,8,7,6,12,12,2,1,24,13,18,20,27,19,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,19,6,27,19,9,9,16,8,18,17,28,15,13,7,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,7,19,13,7,14,14,12,6,28,20,21,4,17,27,0,0,0,0,15])],
      .solve (.binary 1) [(2221,[794]),(1117,[367,166])],
      .solve (.binary 0) [(2221,[578]),(149,[29,142,43,101,117,12,57,116,112,143,95,42,48,85,63])],
      .solve (.binary 2) [(2221,[931]),(43,[37,10,6,42,31,38,28,42,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,20,12,41,19,33,13,41,2])],
      .power 2237 0,
      .solve (.binary 1) [(2237,[932])],
      .power 2239 0,
      .solve (.binary 6) [(2239,[1306])]] (by decide +kernel)
  have b2241 : Scope 2241 2251 :=
    certify 2241 [
      .solve (.binary 0) [(2239,[1445]),(83,[16,40,41,35,62,26,62,42,53,28,57,39,41,29,23,20,25,3,21,42,15,54,52,78,42,46,68])],
      .solve (.binary 1) [(2239,[1313]),(59,[10,39,48,15,51,57,51,57,54,54,56,18,50,47,17,6,12,12,51,0,47,17,18,43,45,54,56,43,25,0,0,0,0,0,0,0,0,19])],
      .power 2243 0,
      .solve (.binary 2) [(2243,[2056])],
      .solve (.binary 0) [(2243,[1171]),(449,[207,423,303,25,350])],
      .solve (.binary 1) [(2243,[1836]),(1123,[600,1055])],
      .solve (.binary 0) [(2243,[177]),(107,[76,94,94,21,12,58,11,34,34,12,100,20,33,53,80,6,31,61,73,46,9])],
      .solve (.binary 3) [(2243,[982])],
      .solve (.binary 0) [(2243,[276]),(173,[105,78,37,155,152,157,106,82,104,154,23,57,16])],
      .solve (.binary 1) [(2243,[29]),(173,[56,37,73,93,17,139,54,97,93,17,48,77,52])]] (by decide +kernel)
  exact (append (append (append (append b2001 (append b2011 b2021)) (append b2031 (append b2041 b2051))) (append (append b2061 (append b2071 b2081)) (append b2091 (append b2101 b2111)))) (append (append (append b2121 (append b2131 b2141)) (append b2151 (append b2161 b2171))) (append (append b2181 (append b2191 b2201)) (append (append b2211 b2221) (append b2231 b2241)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block2251 : Scope 2251 2501 := by
  have b2251 : Scope 2251 2261 :=
    certify 2251 [
      .power 2251 0,
      .solve (.binary 2) [(2251,[1313])],
      .solve (.binary 0) [(2251,[1576]),(751,[298,591,534])],
      .solve (.binary 1) [(2251,[1114]),(23,[1,3,22,2,12,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,4,14,18,16,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,4,14,18,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,17,2,19,22,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,3,22,2,12,2])],
      .solve (.binary 0) [(2251,[1769]),(41,[21,28,38,34,23,28,29,25,6,16,29,28,22,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,15,35,27,5,15,17,9,12,32,17,15,3,39])],
      .solve (.binary 4) [(2251,[622])],
      .solve (.binary 0) [(2251,[1070]),(61,[52,46,52,35,50,47,11,42,7,13,19,31,19,14,57,35,38,6,29,59,17,1,7,12,7,3,23,48,37,21,0,0,0,0,0,0,19])],
      .solve (.binary 1) [(2251,[1087]),(1129,[833,520])],
      .solve (.binary 0) [(2251,[263]),(251,[23,32,177,159,132,250,47,250,87])],
      .solve (.binary 2) [(2251,[1183]),(113,[79,98,63,110,99,103,3,15,110,73,76,2,106,75,5,74,81,27,2,18])]] (by decide +kernel)
  have b2261 : Scope 2261 2271 :=
    certify 2261 [
      .solve (.binary 0) [(2251,[449]),(19,[2,11,16,8,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,13,12,6,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,11,16,8,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,11,16,8,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,8,3,11,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,4,11,15,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,18,2,1,17])],
      .solve (.binary 1) [(2251,[323]),(29,[12,15,17,1,26,25,9,18,2,1,0,23,0,7,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,9,4,20,8,5,26,14,28,16,8,0,10,0,27,0,0,0,0,0,21,0,0,0,0,0,0,0,0,0,14,3,15,6,11,5,25,21,12,6,0,22,0,13,0,0,0,0,0,15])],
      .solve (.binary 0) [(2251,[792]),(73,[70,52,60,52,49,54,31,4,68,45,65,10,17,56,14,61,23,5,50,4,12,66,13,16,68,43,70,13,29,34,5])],
      .solve (.binary 3) [(2251,[579]),(283,[57,16,112,80,195,63,128,112])],
      .solve (.binary 0) [(2251,[402]),(151,[67,140,51,66,111,83,111,9,111,141,32,24,96,8,107])],
      .solve (.binary 1) [(2251,[1610]),(103,[5,97,58,24,41,41,78,27,40,35,46,52,71,20,29,76,88,69,87,35,25,29])],
      .power 2267 0,
      .solve (.binary 2) [(2267,[2078])],
      .power 2269 0,
      .solve (.binary 1) [(2269,[189])]] (by decide +kernel)
  have b2271 : Scope 2271 2281 :=
    certify 2271 [
      .solve (.binary 0) [(2269,[748]),(757,[465,197,72])],
      .solve (.binary 5) [(2269,[252])],
      .power 2273 0,
      .solve (.binary 1) [(2273,[947])],
      .solve (.binary 0) [(2273,[1481]),(13,[11,4,2,11,1,10,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,9,8,4,9,2,10])],
      .solve (.binary 2) [(2273,[2245])],
      .solve (.binary 0) [(2273,[1119]),(23,[13,15,0,13,19,9,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,20,0,2,10,12,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,20,0,2,10,12,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,16,0,20,8,5,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,15,0,13,19,9,9])],
      .solve (.binary 1) [(2273,[1145]),(67,[42,34,33,43,31,56,27,49,44,63,63,60,21,65,45,32,29,66,1,19,31,50,6,31,65,1,15,20,10,26,62,53,58,50])],
      .solve (.binary 0) [(2273,[1692]),(53,[16,19,15,48,2,35,1,1,33,42,16,50,32,4,8,10,0,47,34,36,20,29,8,0,34,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10])],
      .solve (.binary 3) [(2273,[875])]] (by decide +kernel)
  have b2281 : Scope 2281 2291 :=
    certify 2281 [
      .power 2281 0,
      .solve (.binary 1) [(2281,[190])],
      .solve (.binary 0) [(2281,[1484]),(761,[323,126,328])],
      .solve (.binary 2) [(2281,[39])],
      .solve (.binary 0) [(2281,[821]),(457,[454,64,105,139,441])],
      .solve (.binary 1) [(2281,[1845]),(127,[86,13,59,70,19,38,3,74,125,7,80,94,67,49,106,12,10,94])],
      .power 2287 0,
      .solve (.binary 4) [(2287,[1334])],
      .solve (.binary 0) [(2287,[1226]),(109,[81,23,44,1,20,44,14,47,34,62,24,76,29,53,104,12,1,78,54,58,6])],
      .solve (.binary 1) [(2287,[132]),(229,[202,168,3,196,17,220,206,92,57,76])]] (by decide +kernel)
  have b2291 : Scope 2291 2301 :=
    certify 2291 [
      .solve (.binary 0) [(2287,[902]),(79,[42,32,67,16,63,1,42,38,36,20,72,62,58,71,24,18,30,64,65,47,42,31,66,56,0,52,25,44,67])],
      .solve (.binary 2) [(2287,[222]),(191,[41,113,7,37,132,45,190,115,11,23,183,70])],
      .power 2293 0,
      .solve (.binary 1) [(2293,[191])],
      .solve (.binary 0) [(2293,[579]),(17,[16,13,2,12,11,7,6,1,0,0,0,0,0,0,0,11,0,4,16,9,3,7,6,10,13,0,0,0,0,0,0,0,6,0,6,7,5,13,2,9,15,11,0,0,0,0,0,0,0,0,0,14,5,6,2,16,4,1,3,0,0,0,0,0,0,0,8,0,15,9,4,7,5,14,12,2,0,0,0,0,0,0,0,13,0,14,5,6,2,16,4,1,3,0,0,0,0,0,0,0,10,0,12,14,10,9,4,1,13,5,0,0,0,0,0,0,0,7,0,2,8,13,10,12,3,5,15,0,0,0,0,0,0,0,4])],
      .solve (.binary 3) [(2293,[588])],
      .power 2297 0,
      .solve (.binary 1) [(2297,[957])],
      .solve (.binary 0) [(2297,[399]),(19,[8,15,1,10,11,17,16,0,0,0,0,0,0,0,0,0,0,0,0,6,16,15,17,13,8,4,0,0,0,0,0,0,0,0,0,0,0,0,8,15,1,10,11,17,9,0,0,0,0,0,0,0,0,0,0,0,0,8,15,1,10,11,17,8,0,0,0,0,0,0,0,0,0,0,0,0,11,4,18,9,8,2,7,0,0,0,0,0,0,0,0,0,0,0,0,15,2,9,14,4,1,17,0,0,0,0,0,0,0,0,0,0,0,0,1,9,12,6,18,14,5])],
      .solve (.binary 2) [(2297,[1241])]] (by decide +kernel)
  have b2301 : Scope 2301 2311 :=
    certify 2301 [
      .solve (.binary 0) [(2297,[177]),(59,[27,2,53,37,29,24,48,58,19,12,57,33,30,39,17,55,37,11,28,13,35,14,36,37,29,22,49,43,5,0,0,0,0,0,0,0,0,0,55])],
      .solve (.binary 1) [(2297,[1317]),(1151,[1031,274])],
      .solve (.binary 0) [(2297,[334]),(47,[3,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2])],
      .solve (.binary 8) [(2297,[704])],
      .solve (.binary 0) [(2297,[1240]),(461,[81,119,386,124,398])],
      .solve (.binary 1) [(2297,[691]),(1153,[544,480])],
      .solve (.binary 0) [(2297,[1395]),(769,[38,486,236])],
      .solve (.binary 2) [(2297,[1835]),(577,[22,181,373,386])],
      .power 2309 0,
      .solve (.binary 1) [(2309,[962])]] (by decide +kernel)
  have b2311 : Scope 2311 2321 :=
    certify 2311 [
      .power 2311 0,
      .solve (.binary 3) [(2311,[1348])],
      .solve (.binary 0) [(2311,[1664]),(257,[60,195,157,141,238,240,51,203,158])],
      .solve (.binary 1) [(2311,[2099]),(89,[27,65,65,87,2,69,80,53,49,48,32,74,60,73,66,85,11,76,11,13,40,66,12,88,64,46])],
      .solve (.binary 0) [(2311,[342]),(463,[264,352,368,201,172])],
      .solve (.binary 2) [(2311,[549]),(193,[187,140,57,101,25,23,83,174,184,19,136,119])],
      .solve (.binary 0) [(2311,[147]),(331,[309,36,1,71,330,330,64])],
      .solve (.binary 1) [(2311,[439]),(61,[6,43,12,59,38,50,0,27,3,9,16,18,23,34,8,28,19,15,6,46,8,28,59,14,48,36,11,58,31,37,0,0,0,0,0,0,0,4])],
      .solve (.binary 0) [(2311,[1014]),(773,[175,648,630])],
      .solve (.binary 4) [(2311,[1094])]] (by decide +kernel)
  have b2321 : Scope 2321 2331 :=
    certify 2321 [
      .solve (.binary 0) [(2311,[1110]),(211,[118,38,100,191,27,46,118,193,134,56,175])],
      .solve (.binary 1) [(2311,[2251]),(43,[5,5,3,22,27,27,34,24,1,13,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,10,6,1,11,11,25,5,2,26,26])],
      .solve (.binary 0) [(2311,[306]),(101,[39,34,24,73,87,38,83,11,96,35,6,28,14,18,97,6,87,62,44,8,81,18,71])],
      .solve (.binary 2) [(2311,[1228]),(83,[50,81,43,33,6,23,22,11,47,78,65,70,15,19,67,47,37,57,24,7,7,38,34,1,49,15,60,65])],
      .solve (.binary 0) [(2311,[1435]),(31,[19,10,10,9,8,7,5,22,26,20,10,18,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,18,18,10,2,25,9,21,22,5,18,20,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,29,29,23,17,11,30,8,1,27,29,15,7])],
      .solve (.binary 1) [(2311,[820]),(1163,[1114,936])],
      .solve (.binary 0) [(2311,[507]),(179,[18,150,112,22,63,133,82,22,122,36,120,120,67])],
      .solve (.binary 3) [(2311,[1337]),(97,[43,63,46,63,62,58,2,53,62,4,90,95,62,65,64,34,15,54,5,50,86,7,75,85])],
      .solve (.binary 0) [(2311,[1467]),(137,[58,102,25,38,10,130,66,68,35,54,70,129,126,32,126,21,21])],
      .solve (.binary 1) [(2311,[670]),(233,[192,74,72,34,143,113,126,167,82,229])]] (by decide +kernel)
  have b2331 : Scope 2331 2341 :=
    certify 2331 [
      .solve (.binary 0) [(2311,[1422]),(37,[7,3,1,26,6,1,32,21,22,18,35,13,18,23,7,36,3,30,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,14,6,2,15,12,2,27,5,7,36,33,26,36,9,14,35,6,23,0,0,0,0,0,0,0,3])],
      .solve (.binary 2) [(2311,[1051]),(53,[16,42,37,19,36,40,15,18,6,18,10,41,45,37,1,43,45,2,26,47,35,28,0,34,42,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47])],
      .power 2333 0,
      .solve (.binary 1) [(2333,[972])],
      .solve (.binary 0) [(2333,[140]),(467,[379,329,392,163,349])],
      .solve (.binary 5) [(2333,[1794])],
      .solve (.binary 0) [(2333,[543]),(41,[35,19,35,8,30,6,26,5,38,29,35,27,14,7,28,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,38,29,16,19,12,11,10,35,17,29,13,28,14,15,3])],
      .solve (.binary 1) [(2333,[994]),(167,[71,110,73,30,35,117,159,55,17,135,82,58,84,94])],
      .power 2339 0,
      .solve (.binary 2) [(2339,[2144])]] (by decide +kernel)
  have b2341 : Scope 2341 2351 :=
    certify 2341 [
      .power 2341 0,
      .solve (.binary 1) [(2341,[195])],
      .solve (.binary 0) [(2341,[618]),(71,[44,15,5,44,18,70,29,59,39,41,27,49,44,48,68,10,25,11,36,15,20,31,5,25,5,56,1,60,16,12,48,5,48])],
      .solve (.binary 3) [(2341,[152])],
      .solve (.binary 0) [(2341,[213]),(67,[14,54,23,38,44,63,58,54,45,3,2,0,9,47,21,66,65,6,38,22,28,59,10,58,56,13,10,24,37,1,50,51,49,0,2])],
      .solve (.binary 1) [(2341,[2142]),(23,[5,10,7,11,7,15,17,12,20,8,0,0,0,0,0,0,0,0,0,0,0,0,0,22,21,17,7,17,20,15,16,19,5,0,0,0,0,0,0,0,0,0,0,0,0,0,22,21,17,7,17,20,15,16,19,5,0,0,0,0,0,0,0,0,0,0,0,0,0,13,3,9,1,9,16,12,22,6,6,0,0,0,0,0,0,0,0,0,0,0,0,0,5,10,7,11,7,15,17,12,20,5])],
      .power 2347 0,
      .solve (.binary 2) [(2347,[1369])],
      .solve (.binary 0) [(2347,[1409]),(29,[16,28,15,4,28,19,28,10,27,11,27,13,23,0,0,0,0,0,0,0,0,28,0,0,0,0,0,0,0,12,21,4,3,21,7,21,22,13,1,13,17,10,0,0,0,0,0,0,0,0,25,0,0,0,0,0,0,0,9,23,3,24,23,27,23,2,17,8,17,20,22,0,0,0,0,0,0,0,0,12])],
      .solve (.binary 1) [(2347,[1224]),(47,[8,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,38,46])]] (by decide +kernel)
  have b2351 : Scope 2351 2361 :=
    certify 2351 [
      .power 2351 0,
      .solve (.binary 4) [(2351,[2155])],
      .solve (.binary 0) [(2351,[2113]),(181,[66,3,29,75,50,57,53,46,58,19,45,3,61])],
      .solve (.binary 1) [(2351,[1028]),(107,[52,99,89,23,61,94,31,14,21,26,20,98,105,27,2,9,105,78,63,25,20,85])],
      .solve (.binary 0) [(2351,[957]),(157,[94,57,29,111,9,120,38,12,52,83,144,62,84,128,85])],
      .solve (.binary 2) [(2351,[1730]),(31,[14,2,16,4,11,13,28,7,18,4,14,23,15,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,16,4,1,26,11,7,25,20,1,19,29,27,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,12,3,24,4,16,13,11,15,24,22,14,28,8])],
      .power 2357 0,
      .solve (.binary 1) [(2357,[982])],
      .solve (.binary 0) [(2357,[245]),(337,[332,64,189,51,265,284,197])],
      .solve (.binary 3) [(2357,[848])]] (by decide +kernel)
  have b2361 : Scope 2361 2371 :=
    certify 2361 [
      .solve (.binary 0) [(2357,[296]),(787,[620,307,98])],
      .solve (.binary 1) [(2357,[913]),(1181,[330,142])],
      .solve (.binary 0) [(2357,[1640]),(139,[111,76,5,77,42,80,114,106,16,129,25,45,46,93,9,116,15])],
      .solve (.binary 2) [(2357,[1450]),(197,[59,188,106,28,47,80,131,110,147,177,187,75])],
      .solve (.binary 0) [(2357,[528]),(43,[22,4,30,23,8,9,29,41,28,30,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,8,17,3,16,18,15,39,13,17,36,19])],
      .solve (.binary 1) [(2357,[1023]),(13,[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5])],
      .solve (.binary 0) [(2357,[957]),(263,[37,169,163,88,26,82,76,87,229])],
      .solve (.binary 6) [(2357,[761])],
      .solve (.binary 0) [(2357,[721]),(103,[96,37,81,53,41,17,55,61,18,57,76,86,81,18,84,35,45,63,32,35,39,59,100])],
      .solve (.binary 1) [(2357,[637]),(79,[74,35,36,24,55,58,69,77,28,16,36,5,0,53,31,54,58,33,27,37,12,64,10,48,28,75,16,14,25,30])]] (by decide +kernel)
  have b2371 : Scope 2371 2381 :=
    certify 2371 [
      .power 2371 0,
      .solve (.binary 2) [(2371,[1383])],
      .solve (.binary 0) [(2371,[2204]),(113,[99,92,35,23,39,97,64,89,55,46,103,107,68,7,78,34,8,85,65,56,63])],
      .solve (.binary 1) [(2371,[429]),(1187,[361,19])],
      .solve (.binary 0) [(2371,[1999]),(19,[17,12,5,8,3,9,2,9,6,0,6,0,0,0,0,0,0,0,0,8,9,18,6,7,2,11,2,14,0,16,0,0,0,0,0,0,0,0,17,12,5,8,3,9,2,9,6,0,11,0,0,0,0,0,0,0,0,17,12,5,8,3,9,2,9,6,0,15,0,0,0,0,0,0,0,0,2,7,14,11,16,10,17,10,13,0,10,0,0,0,0,0,0,0,0,1,13,7,15,8,5,18,5,16,0,4,0,0,0,0,0,0,0,0,14,11,3,1,17,13,5,13,15,0,12])],
      .solve (.binary 3) [(2371,[1341])],
      .power 2377 0,
      .solve (.binary 1) [(2377,[198])],
      .solve (.binary 0) [(2377,[2343]),(61,[5,27,12,49,23,21,0,49,4,17,59,11,0,39,52,25,18,47,60,35,19,58,43,54,1,20,54,41,6,6,0,0,0,0,0,0,0,0,43])],
      .solve (.binary 2) [(2377,[567])]] (by decide +kernel)
  have b2381 : Scope 2381 2391 :=
    certify 2381 [
      .power 2381 0,
      .solve (.binary 1) [(2381,[992])],
      .power 2383 0,
      .solve (.binary 4) [(2383,[1390])],
      .solve (.binary 0) [(2383,[1204]),(53,[28,37,3,28,43,6,5,2,8,34,52,27,34,48,41,23,31,17,8,38,11,43,29,36,18,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36])],
      .solve (.binary 1) [(2383,[1184]),(1193,[175,429])],
      .solve (.one 193) [(2383,[448]),(1193,[18,620])],
      .solve (.binary 2) [(2383,[652]),(199,[19,138,155,58,82,143,74,66,80,109,34,24])],
      .power 2389 0,
      .solve (.binary 1) [(2389,[199])]] (by decide +kernel)
  have b2391 : Scope 2391 2401 :=
    certify 2391 [
      .solve (.binary 0) [(2389,[12]),(797,[783,477,14])],
      .solve (.binary 3) [(2389,[1101])],
      .power 2393 0,
      .solve (.binary 1) [(2393,[997])],
      .solve (.binary 0) [(2393,[1127]),(479,[187,85,372,70,47])],
      .solve (.binary 2) [(2393,[1653])],
      .solve (.binary 0) [(2393,[269]),(47,[8,15,36,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,30,25,20])],
      .solve (.binary 1) [(2393,[737]),(109,[39,16,104,27,98,58,101,80,60,67,71,55,34,88,66,32,15,62,42,4,100,68])],
      .power 2399 0,
      .solve (.binary 5) [(2399,[2199])]] (by decide +kernel)
  have b2401 : Scope 2401 2411 :=
    certify 2401 [
      .power 7 3,
      .solve (.binary 1) [(2399,[94]),(1201,[1003,478])],
      .solve (.binary 0) [(2399,[1457]),(89,[62,58,76,3,35,31,69,4,81,46,83,32,69,77,40,38,18,43,0,83,68,61,63,44,67,78,74])],
      .solve (.binary 2) [(2399,[2072]),(601,[148,159,549,315])],
      .solve (.binary 0) [(2399,[1865]),(37,[12,30,24,33,6,26,5,8,1,13,29,10,15,1,12,35,26,4,0,0,0,0,0,0,0,0,0,35,0,0,0,0,0,0,0,0,0,24,23,11,29,12,15,10,16,2,26,21,20,30,2,24,33,15,8,0,0,0,0,0,0,0,0,0,17])],
      .solve (.binary 1) [(2399,[1308]),(401,[179,306,345,302,76,39])],
      .solve (.binary 0) [(2399,[62]),(83,[61,56,41,30,61,57,74,64,5,54,36,66,52,36,66,46,24,31,74,23,50,50,27,58,24,44,60,14,26])],
      .solve (.binary 3) [(2399,[566]),(43,[36,18,21,31,41,40,14,35,37,35,29,9,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,36,42,19,39,37,28,27,31,27,15,18,20])],
      .solve (.binary 0) [(2399,[591]),(73,[63,48,53,33,8,12,7,72,71,42,59,44,52,5,61,21,53,47,2,41,67,33,5,43,62,34,31,8,0,22,13,24,29])],
      .solve (.binary 1) [(2399,[1491]),(241,[106,32,41,93,103,135,104,238,123,107])]] (by decide +kernel)
  have b2411 : Scope 2411 2421 :=
    certify 2411 [
      .power 2411 0,
      .solve (.binary 2) [(2411,[2210])],
      .solve (.binary 0) [(2411,[954]),(127,[48,7,46,28,94,20,123,37,106,112,85,125,59,99,122,45,106,86,83])],
      .solve (.binary 1) [(2411,[904]),(71,[14,46,4,28,7,15,17,60,2,8,59,49,6,24,70,6,34,40,63,12,8,51,12,41,50,31,29,63,35,20,36,9,62,15])],
      .solve (.binary 0) [(2411,[1127]),(23,[14,2,1,21,17,7,11,14,16,18,8,0,14,0,0,0,0,0,0,0,0,0,0,11,18,9,5,15,17,7,11,6,1,3,0,19,0,0,0,0,0,0,0,0,0,0,11,18,9,5,15,17,7,11,6,1,3,0,4,0,0,0,0,0,0,0,0,0,0,18,19,21,4,12,9,1,18,14,10,7,0,19,0,0,0,0,0,0,0,0,0,0,14,2,1,21,17,7,11,14,16,18,8,0,17])],
      .solve (.binary 4) [(2411,[1811])],
      .power 2417 0,
      .solve (.binary 1) [(2417,[1007])],
      .solve (.binary 0) [(2417,[1386]),(59,[10,52,18,7,30,24,22,1,52,25,1,41,43,1,4,13,56,9,30,43,10,3,40,17,8,22,33,5,12,0,0,0,0,0,0,0,0,0,0,0,7])],
      .solve (.binary 2) [(2417,[1693])]] (by decide +kernel)
  have b2421 : Scope 2421 2431 :=
    certify 2421 [
      .solve (.binary 0) [(2417,[1587]),(269,[80,125,23,241,45,3,24,72,11])],
      .solve (.binary 1) [(2417,[1126]),(173,[14,135,74,154,125,0,151,67,118,46,31,157,161,93])],
      .power 2423 0,
      .solve (.binary 3) [(2423,[2221])],
      .solve (.binary 0) [(2423,[961]),(97,[90,6,54,66,18,45,12,64,61,0,94,38,94,51,32,34,84,1,2,50,4,7,42,58,47])],
      .solve (.binary 1) [(2423,[1647]),(1213,[656,501])],
      .solve (.binary 0) [(2423,[1446]),(809,[538,385,407])],
      .solve (.binary 2) [(2423,[738]),(607,[285,1,122,408])],
      .solve (.binary 0) [(2423,[1557]),(347,[85,155,187,107,228,23,101])],
      .solve (.binary 1) [(2423,[1660]),(347,[300,114,249,8,105,23,209])]] (by decide +kernel)
  have b2431 : Scope 2431 2441 :=
    certify 2431 [
      .solve (.binary 0) [(2423,[136]),(17,[2,15,6,2,0,3,2,0,0,0,0,0,0,0,0,0,0,1,16,3,1,0,10,9,0,0,0,0,0,0,0,0,0,0,7,10,4,7,0,2,15,0,0,0,0,0,0,0,0,0,0,14,3,8,14,0,4,12,0,0,0,0,0,0,0,0,0,0,16,1,14,16,0,7,15,0,0,0,0,0,0,0,0,0,0,3,14,9,3,0,13,13,0,0,0,0,0,0,0,0,0,0,7,10,4,7,0,2,3,0,0,0,0,0,0,0,0,0,0,16,1,14,16,0,7,12,0,0,0,0,0,0,0,0,0,0,2,15,6,2,0,3,16])],
      .solve (.binary 7) [(2423,[1074])],
      .solve (.binary 0) [(2423,[701]),(811,[399,137,261])],
      .solve (.binary 1) [(2423,[100]),(1217,[310,243])],
      .solve (.binary 0) [(2423,[1645]),(487,[320,435,179,223,0])],
      .solve (.binary 2) [(2423,[868]),(29,[17,14,16,9,10,1,10,0,3,10,5,28,22,5,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,20,25,12,14,22,8,22,0,24,22,11,21,2,11,0,0,0,0,0,0,0,0,0,0,0,27,0,0,0,15,26,9,25,2,6,2,0,18,2,1,23,16,1,0,0,0,0,0,0,0,0,0,0,0,28])],
      .power 2437 0,
      .solve (.binary 1) [(2437,[203])],
      .solve (.binary 0) [(2437,[760]),(271,[157,179,55,210,172,232,155,196,270])],
      .solve (.binary 3) [(2437,[1553])]] (by decide +kernel)
  have b2441 : Scope 2441 2451 :=
    certify 2441 [
      .power 2441 0,
      .solve (.binary 1) [(2441,[1017])],
      .solve (.binary 0) [(2441,[538]),(349,[134,28,317,229,120,317,181])],
      .solve (.binary 2) [(2441,[838])],
      .solve (.binary 0) [(2441,[369]),(163,[81,47,109,110,114,80,33,97,160,50,43,85,102,108,52])],
      .solve (.binary 1) [(2441,[417]),(1223,[974,827])],
      .power 2447 0,
      .solve (.binary 4) [(2447,[2243])],
      .solve (.binary 0) [(2447,[82]),(79,[8,14,19,11,78,69,57,43,21,28,54,74,76,67,78,40,28,7,11,73,21,76,14,70,13,73,78,64,68,19,24])],
      .solve (.binary 1) [(2447,[1093]),(79,[29,5,51,34,11,46,65,65,28,39,53,77,50,65,22,25,1,52,47,67,4,76,67,47,21,77,62,28,13,32,50])]] (by decide +kernel)
  have b2451 : Scope 2451 2461 :=
    certify 2451 [
      .solve (.binary 0) [(2447,[451]),(43,[22,28,31,19,2,15,3,10,30,21,24,14,21,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,13,19,38,4,30,6,20,17,42,5,28,42,0])],
      .solve (.binary 2) [(2447,[31]),(613,[91,179,200,391])],
      .solve (.binary 0) [(2447,[576]),(223,[130,139,59,215,115,115,74,139,111,221,115])],
      .solve (.binary 1) [(2447,[808]),(409,[47,185,223,12,229,46])],
      .solve (.binary 0) [(2447,[1119]),(491,[275,21,137,55,102])],
      .solve (.binary 3) [(2447,[172]),(307,[291,69,278,304,93,81,126,3])],
      .solve (.binary 0) [(2447,[1730]),(13,[6,6,2,6,12,12,3,0,0,0,0,0,0,12,12,4,12,11,11,8,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,12,12,4,12,11,11,10,0,0,0,0,0,0,11,11,8,11,9,9,3])],
      .solve (.binary 1) [(2447,[2072]),(1229,[424,305])],
      .power 2459 0,
      .solve (.binary 2) [(2459,[2254])]] (by decide +kernel)
  have b2461 : Scope 2461 2471 :=
    certify 2461 [
      .solve (.binary 0) [(2459,[321]),(107,[60,40,97,25,35,38,57,55,13,2,36,30,85,103,21,69,103,69,91,42,102,24,36])],
      .solve (.binary 1) [(2459,[360]),(1231,[877,782])],
      .solve (.binary 0) [(2459,[1501]),(821,[203,551,690])],
      .solve (.binary 5) [(2459,[130])],
      .solve (.binary 0) [(2459,[2028]),(29,[18,12,13,1,14,24,12,5,15,20,22,21,15,18,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,28,9,17,8,25,18,9,11,4,15,2,23,4,28,0,0,0,0,0,0,0,0,0,0,0,0,18,0,0,21,14,20,6,26,28,14,1,3,4,16,10,3,21,0,0,0,0,0,0,0,0,0,0,0,0,23])],
      .solve (.binary 1) [(2459,[1810]),(137,[120,68,117,13,17,37,132,66,107,71,67,19,4,7,16,18,4,54])],
      .power 2467 0,
      .solve (.binary 2) [(2467,[1439])],
      .solve (.binary 0) [(2467,[1826]),(823,[601,696,318])],
      .solve (.binary 1) [(2467,[2329]),(19,[1,8,2,13,1,2,10,6,7,0,0,0,0,0,0,11,0,0,0,15,6,11,5,15,11,17,14,10,0,0,0,0,0,0,7,0,0,0,1,8,2,13,1,2,10,6,7,0,0,0,0,0,0,1,0,0,0,1,8,2,13,1,2,10,6,7,0,0,0,0,0,0,5,0,0,0,18,11,17,6,18,17,9,13,12,0,0,0,0,0,0,1,0,0,0,9,15,18,3,9,18,14,16,6,0,0,0,0,0,0,15,0,0,0,12,1,5,4,12,5,6,15,8,0,0,0,0,0,0,2])]] (by decide +kernel)
  have b2471 : Scope 2471 2481 :=
    certify 2471 [
      .solve (.binary 0) [(2467,[2284]),(353,[349,49,261,47,314,220,348])],
      .solve (.binary 3) [(2467,[624])],
      .power 2473 0,
      .solve (.binary 1) [(2473,[206])],
      .solve (.one 269) [(2473,[229]),(1237,[1057,737])],
      .solve (.binary 2) [(2473,[2018])],
      .power 2477 0,
      .solve (.binary 1) [(2477,[1032])],
      .solve (.binary 0) [(2477,[379]),(67,[6,15,32,38,44,14,45,63,21,46,12,41,17,60,2,2,4,43,59,51,31,54,59,53,32,3,21,65,43,35,26,36,0,0,0,0,11])],
      .solve (.binary 4) [(2477,[86])]] (by decide +kernel)
  have b2481 : Scope 2481 2491 :=
    certify 2481 [
      .solve (.binary 0) [(2477,[2239]),(827,[571,489,114])],
      .solve (.binary 1) [(2477,[2340]),(73,[65,69,49,61,68,25,72,56,20,54,71,21,31,49,38,24,65,66,61,53,18,35,23,41,52,4,72,18,27,47,44,4,43,44])],
      .solve (.binary 0) [(2477,[2136]),(191,[20,90,112,150,153,23,35,46,24,93,2,72,155])],
      .solve (.binary 2) [(2477,[1770]),(191,[35,51,61,167,116,108,137,25,45,94,127,178,78])],
      .solve (.binary 0) [(2477,[1093]),(71,[51,31,4,16,5,29,51,37,67,45,70,52,0,6,9,36,36,51,20,45,8,65,13,43,52,47,48,1,22,41,7,40,31,16,23])],
      .solve (.binary 1) [(2477,[407]),(113,[41,51,8,64,17,2,50,12,32,29,91,65,23,59,66,84,15,19,43,64,26,11])],
      .solve (.binary 0) [(2477,[2243]),(829,[430,763,603])],
      .solve (.binary 3) [(2477,[1728]),(311,[185,167,81,240,307,190,244,58])],
      .solve (.binary 0) [(2477,[2228]),(131,[43,63,72,113,14,70,30,19,66,107,42,79,36,110,115,97,37,64,40])],
      .solve (.binary 1) [(2477,[1088]),(83,[35,3,39,52,71,39,68,29,27,45,29,43,28,65,39,1,49,23,73,66,4,55,77,34,31,78,5,20,32,59])]] (by decide +kernel)
  have b2491 : Scope 2491 2501 :=
    certify 2491 [
      .solve (.binary 0) [(2477,[2433]),(53,[14,34,9,13,46,30,33,11,17,0,35,11,30,9,5,14,45,17,38,50,47,23,4,0,36,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37])],
      .solve (.binary 2) [(2477,[1347]),(89,[37,30,30,36,56,12,70,40,27,45,48,71,83,28,70,46,74,54,73,69,28,4,32,41,41,64,51,39])],
      .solve (.binary 0) [(2477,[774]),(277,[239,141,228,225,199,101,54,150,92])],
      .solve (.binary 1) [(2477,[1645]),(29,[14,27,7,1,11,10,21,22,16,4,27,1,27,15,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0,25,13,27,8,1,22,23,2,12,3,13,8,13,4,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,26,17,13,6,8,2,10,16,9,24,17,6,17,3,0,0,0,0,0,0,0,0,0,0,0,0,0,28])],
      .solve (.binary 0) [(2477,[2107]),(499,[11,98,272,184,80])],
      .solve (.binary 6) [(2477,[1507])],
      .solve (.binary 0) [(2477,[2455]),(227,[33,89,78,197,207,11,110,126,94,7,221])],
      .solve (.binary 1) [(2477,[999]),(1249,[391,170])],
      .solve (.binary 0) [(2477,[873]),(1249,[223,65]),(7,[3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])],
      .solve (.binary 2) [(2477,[565]),(1249,[1111,991])]] (by decide +kernel)
  exact (append (append (append (append b2251 (append b2261 b2271)) (append b2281 (append b2291 b2301))) (append (append b2311 (append b2321 b2331)) (append b2341 (append b2351 b2361)))) (append (append (append b2371 (append b2381 b2391)) (append b2401 (append b2411 b2421))) (append (append b2431 (append b2441 b2451)) (append (append b2461 b2471) (append b2481 b2491)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block2501 : Scope 2501 2751 := by
  have b2501 : Scope 2501 2511 :=
    certify 2501 [
      .solve (.binary 0) [(2477,[1551]),(61,[40,45,47,0,4,49,26,51,14,43,6,18,7,42,44,47,33,8,12,55,41,32,32,30,30,5,19,50,10,22,0,0,0,0,0,0,0,0,0,0,10])],
      .solve (.binary 1) [(2477,[2153]),(139,[67,98,113,134,111,32,42,129,113,102,77,80,0,94,75,114,19,41])],
      .power 2503 0,
      .solve (.binary 3) [(2503,[1460])],
      .solve (.binary 0) [(2503,[2146]),(167,[47,125,116,63,51,61,148,65,41,93,111,136,126,142,86])],
      .solve (.binary 1) [(2503,[2496]),(179,[22,48,166,172,23,112,79,161,156,111,88,100,134,64])],
      .solve (.binary 0) [(2503,[376]),(109,[103,41,78,13,45,41,4,92,84,10,10,17,2,70,38,70,42,68,79,55,50,50,86])],
      .solve (.binary 2) [(2503,[2445]),(109,[74,88,95,97,59,90,44,62,46,80,107,14,107,2,99,104,62,104,6,31,83,42,106])],
      .solve (.binary 0) [(2503,[144]),(193,[112,143,128,22,10,189,16,78,55,81,44,146,93])],
      .solve (.binary 1) [(2503,[811]),(251,[206,0,14,121,60,161,64,112,125,54])]] (by decide +kernel)
  have b2511 : Scope 2511 2521 :=
    certify 2511 [
      .solve (.binary 0) [(2503,[164]),(31,[1,3,15,30,2,28,8,1,24,8,27,2,3,17,1,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,8,24,27,23,16,7,2,8,6,2,30,16,24,12,8,0,0,0,23,0,0,0,0,0,0,0,0,0,0,0,0,6,18,28,25,12,13,17,6,20,17,7,12,18,9,6,0,0,0,1])],
      .solve (.binary 4) [(2503,[1847])],
      .solve (.binary 0) [(2503,[2191]),(359,[183,78,1,73,268,296,347])],
      .solve (.binary 1) [(2503,[1944]),(419,[337,408,2,242,194,152])],
      .solve (.binary 0) [(2503,[711]),(503,[115,208,317,272,409])],
      .solve (.binary 2) [(2503,[121]),(503,[278,386,377,432,445])],
      .solve (.binary 0) [(2503,[1295]),(839,[502,616,590])],
      .solve (.binary 1) [(2503,[628]),(1259,[1099,1081])],
      .solve (.binary 0) [(2503,[1215]),(229,[179,127,55,198,200,161,64,172,42,46,30])],
      .solve (.binary 3) [(2503,[1784]),(229,[170,117,101,197,189,9,111,84,58,111,223])]] (by decide +kernel)
  have b2521 : Scope 2521 2531 :=
    certify 2521 [
      .power 2521 0,
      .solve (.binary 1) [(2521,[210])],
      .solve (.binary 0) [(2521,[1761]),(29,[17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9])],
      .solve (.binary 2) [(2521,[2307])],
      .solve (.binary 0) [(2521,[2302]),(101,[33,83,0,57,76,33,29,83,60,32,87,72,34,6,70,20,69,69,51,79,16,73,18,62,52])],
      .solve (.binary 1) [(2521,[1213]),(421,[312,358,16,193,389,60])],
      .solve (.binary 0) [(2521,[1912]),(19,[6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7])],
      .solve (.binary 5) [(2521,[1225])],
      .solve (.binary 0) [(2521,[1780]),(281,[137,11,142,129,69,53,41,271,147])],
      .solve (.binary 1) [(2521,[473]),(23,[4,21,4,7,16,13,16,12,9,21,16,0,0,0,0,0,0,5,0,0,0,0,0,13,5,13,17,6,2,6,16,12,5,6,0,0,0,0,0,0,1,0,0,0,0,0,13,5,13,17,6,2,6,16,12,5,6,0,0,0,0,0,0,9,0,0,0,0,0,15,4,15,9,14,20,14,22,5,4,14,0,0,0,0,0,0,11,0,0,0,0,0,4,21,4,7,16,13,16,12,9,21,16,0,0,0,0,0,0,22])]] (by decide +kernel)
  have b2531 : Scope 2531 2541 :=
    certify 2531 [
      .power 2531 0,
      .solve (.binary 2) [(2531,[2320])],
      .solve (.binary 0) [(2531,[418]),(149,[102,105,10,57,38,142,79,119,127,17,51,123,21,37,57,97,46])],
      .solve (.binary 1) [(2531,[1126]),(181,[168,165,67,3,1,8,119,125,57,111,86,126,141,17])],
      .solve (.binary 0) [(2531,[1697]),(13,[12,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,6])],
      .solve (.binary 3) [(2531,[174])],
      .solve (.binary 0) [(2531,[178]),(59,[30,24,19,19,13,15,56,51,4,8,21,6,39,14,1,37,49,12,47,47,22,6,37,3,29,50,39,46,12,0,0,0,0,0,0,0,0,0,0,0,0,0,14])],
      .solve (.binary 1) [(2531,[1963]),(47,[38,39,9,41,3,23,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,31,18,35,6,46,27])],
      .power 2539 0,
      .solve (.binary 2) [(2539,[1481])]] (by decide +kernel)
  have b2541 : Scope 2541 2551 :=
    certify 2541 [
      .solve (.binary 0) [(2539,[1840]),(11,[7,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9])],
      .solve (.binary 1) [(2539,[909]),(41,[33,13,30,33,5,19,4,13,1,1,3,25,0,21,20,2,22,8,4,33,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,26,19,25,10,38,8,26,2,2,6,9,0,1,40,4,3,16,8,25,12])],
      .power 2543 0,
      .solve (.binary 4) [(2543,[2331])],
      .solve (.binary 0) [(2543,[2247]),(509,[88,63,235,1,4])],
      .solve (.binary 1) [(2543,[101]),(67,[60,38,65,66,33,21,47,8,45,7,65,48,8,60,4,17,31,61,12,7,52,41,17,8,46,47,16,24,16,43,1,57,54,0,0,0,0,1])],
      .solve (.binary 0) [(2543,[1530]),(283,[171,276,271,192,37,3,274,190,188])],
      .solve (.binary 2) [(2543,[219]),(7,[3,0,0,0,0,0,0,3,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,6,0,0,0,0,0,0,5])],
      .power 2549 0,
      .solve (.binary 1) [(2549,[1062])]] (by decide +kernel)
  have b2551 : Scope 2551 2561 :=
    certify 2551 [
      .power 2551 0,
      .solve (.binary 3) [(2551,[1488])],
      .solve (.binary 0) [(2551,[113]),(37,[23,3,26,28,31,24,5,32,6,0,7,5,24,22,16,22,26,21,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,9,6,15,19,25,11,10,27,12,0,14,10,11,7,32,7,15,5,0,0,0,0,0,0,0,0,0,0,0,0,0,6])],
      .solve (.binary 1) [(2551,[2233]),(1277,[1178,406])],
      .solve (.binary 0) [(2551,[2022]),(73,[65,10,13,41,49,11,41,15,5,41,41,63,56,24,38,3,40,58,45,20,17,23,48,36,50,15,37,28,60,56,20,30,39,33,6])],
      .solve (.binary 2) [(2551,[2239]),(71,[1,21,42,1,39,53,30,24,47,55,44,25,56,35,4,0,62,67,65,31,61,17,7,24,41,8,60,28,66,22,67,57,13,52,52,53])],
      .power 2557 0,
      .solve (.binary 1) [(2557,[213])],
      .solve (.binary 0) [(2557,[360]),(853,[525,501,448])],
      .solve (.binary 9) [(2557,[1189])]] (by decide +kernel)
  have b2561 : Scope 2561 2571 :=
    certify 2561 [
      .solve (.binary 0) [(2557,[1634]),(197,[171,105,100,113,176,61,57,159,75,47,11,194,78])],
      .solve (.binary 1) [(2557,[846]),(61,[56,29,43,52,36,54,23,11,5,39,5,56,14,20,49,9,39,1,39,35,14,39,49,39,38,28,26,31,60,2,0,0,0,0,0,0,0,0,0,0,0,4])],
      .solve (.binary 0) [(2557,[1236]),(233,[154,57,139,4,63,55,179,44,60,30,56])],
      .solve (.binary 2) [(2557,[949]),(641,[40,521,428,45])],
      .solve (.binary 0) [(2557,[666]),(19,[13,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,15])],
      .solve (.binary 1) [(2557,[353]),(1283,[331,1025])],
      .solve (.binary 0) [(2557,[1215]),(151,[42,137,67,101,122,104,10,9,25,67,13,54,147,110,52,87,133])],
      .solve (.binary 3) [(2557,[50]),(107,[101,59,79,11,105,99,17,29,24,39,53,24,72,1,39,23,62,29,36,37,83,48,26,50])],
      .solve (.binary 0) [(2557,[55]),(367,[233,209,270,92,165,50,92])],
      .solve (.binary 1) [(2557,[2136]),(257,[136,50,242,172,88,216,185,233,222,150])]] (by decide +kernel)
  have b2571 : Scope 2571 2581 :=
    certify 2571 [
      .solve (.binary 0) [(2557,[61]),(857,[779,1,544])],
      .solve (.binary 2) [(2557,[2335]),(643,[87,558,87,582])],
      .solve (.binary 0) [(2557,[1418]),(83,[25,59,2,40,57,13,22,80,48,16,19,48,30,69,30,41,14,42,9,44,27,31,55,8,22,66,3,49,14,76,4])],
      .solve (.binary 1) [(2557,[159]),(83,[58,7,62,9,21,32,17,68,25,28,58,54,1,28,53,7,20,40,32,74,35,27,53,28,72,9,52,51,31,23,36])],
      .solve (.binary 0) [(2557,[727]),(103,[48,58,20,44,67,11,56,78,53,71,4,9,26,91,50,79,33,81,71,59,66,11,92,79,24])],
      .solve (.binary 4) [(2557,[1056]),(23,[16,12,13,12,10,16,9,1,5,21,0,0,0,0,0,0,0,0,0,2,0,0,0,6,16,2,16,21,6,12,9,22,5,0,0,0,0,0,0,0,0,0,1,0,0,0,6,16,2,16,21,6,12,9,22,5,0,0,0,0,0,0,0,0,0,2,0,0,0,14,22,20,22,3,14,5,21,13,4,0,0,0,0,0,0,0,0,0,16,0,0,0,16,12,13,12,10,16,9,1,5,21,0,0,0,0,0,0,0,0,0,12])],
      .solve (.binary 0) [(2557,[1898]),(859,[89,397,762])],
      .solve (.binary 1) [(2557,[528]),(1289,[982,168])],
      .power 2579 0,
      .solve (.binary 2) [(2579,[2364])]] (by decide +kernel)
  have b2581 : Scope 2581 2591 :=
    certify 2581 [
      .solve (.binary 0) [(2579,[2273]),(89,[4,18,58,40,64,17,75,1,36,76,44,41,46,5,64,51,10,76,34,47,80,75,36,7,70,23,48,27,19])],
      .solve (.binary 1) [(2579,[1932]),(1291,[203,42])],
      .solve (.binary 0) [(2579,[1751]),(41,[19,25,16,13,23,24,10,9,8,6,27,16,18,28,24,40,30,15,36,18,0,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38,9,32,26,5,7,20,18,16,12,13,32,36,15,7,39,19,30,31,36,0,25])],
      .solve (.binary 3) [(2579,[1210])],
      .solve (.binary 0) [(2579,[2526]),(47,[3,7,28,4,30,9,18,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,14,9,8,13,18,36,16])],
      .solve (.binary 1) [(2579,[1942]),(431,[214,424,237,294,97,77])],
      .solve (.binary 0) [(2579,[1642]),(199,[151,91,95,94,150,84,47,48,102,73,142,111,189])],
      .solve (.binary 2) [(2579,[2315]),(647,[562,403,475,172])],
      .solve (.binary 0) [(2579,[768]),(863,[148,703,332])],
      .solve (.binary 1) [(2579,[956]),(37,[1,27,34,9,31,4,14,35,21,9,8,26,34,30,4,36,5,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,0,0,0,0,2,17,31,18,25,8,28,33,5,18,16,15,31,23,8,35,10,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26])]] (by decide +kernel)
  have b2591 : Scope 2591 2601 :=
    certify 2591 [
      .power 2591 0,
      .solve (.binary 5) [(2591,[2375])],
      .power 2593 0,
      .solve (.binary 1) [(2593,[216])],
      .solve (.binary 0) [(2593,[260]),(173,[129,50,33,15,36,17,117,77,5,127,168,61,172,8,86])],
      .solve (.binary 2) [(2593,[855])],
      .solve (.binary 0) [(2593,[530]),(53,[4,45,29,9,26,13,3,20,46,28,42,37,30,35,52,23,29,19,2,44,16,1,44,12,21,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19])],
      .solve (.binary 1) [(2593,[543]),(433,[219,281,1,235,102,95])],
      .solve (.binary 0) [(2593,[2588]),(113,[46,107,94,44,77,38,0,100,69,93,93,15,53,34,18,101,56,3,52,68,8,52,1])],
      .solve (.binary 3) [(2593,[2293])]] (by decide +kernel)
  have b2601 : Scope 2601 2611 :=
    certify 2601 [
      .solve (.binary 0) [(2593,[2069]),(17,[7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13])],
      .solve (.binary 1) [(2593,[561]),(1301,[719,341])],
      .solve (.binary 0) [(2593,[2287]),(137,[44,80,110,117,71,131,10,99,77,113,118,54,7,104,111,11,133,72,51])],
      .solve (.binary 2) [(2593,[1225]),(31,[1,12,12,13,1,2,0,2,20,26,19,20,19,12,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,3,3,11,8,16,0,16,5,22,28,5,28,3,28,0,0,0,0,0,0,25,0,0,0,0,0,0,0,0,0,6,10,10,16,6,12,0,12,27,1,21,27,21,10,21,0,0,0,0,0,0,23])],
      .solve (.binary 0) [(2593,[2312]),(521,[227,459,471,397,412])],
      .solve (.binary 1) [(2593,[2288]),(1303,[396,1171])],
      .solve (.binary 0) [(2593,[2585]),(79,[16,47,61,30,59,42,2,62,46,0,50,77,54,27,13,47,25,75,47,7,29,46,49,70,56,33,16,24,42,13,16,12])],
      .solve (.binary 4) [(2593,[1608])],
      .power 2609 0,
      .solve (.binary 1) [(2609,[1087])]] (by decide +kernel)
  have b2611 : Scope 2611 2621 :=
    certify 2611 [
      .solve (.binary 0) [(2609,[1068]),(373,[241,292,66,11,214,199,29])],
      .solve (.binary 2) [(2609,[2239])],
      .solve (.binary 0) [(2609,[2115]),(67,[34,4,48,35,44,50,17,21,49,8,42,63,31,45,17,21,7,64,30,55,30,21,19,27,5,26,44,60,60,39,36,43,53,0,0,0,0,0,12])],
      .solve (.binary 1) [(2609,[2318]),(1307,[1125,872])],
      .solve (.binary 0) [(2609,[2085]),(523,[10,316,491,308,16])],
      .solve (.binary 3) [(2609,[421])],
      .power 2617 0,
      .solve (.binary 1) [(2617,[218])],
      .solve (.binary 0) [(2617,[983]),(97,[93,8,83,4,1,65,16,16,58,32,12,1,23,80,18,91,65,11,82,57,43,87,9,33,35,82,85])],
      .solve (.binary 2) [(2617,[2603])]] (by decide +kernel)
  have b2621 : Scope 2621 2631 :=
    certify 2621 [
      .power 2621 0,
      .solve (.binary 1) [(2621,[1092])],
      .solve (.binary 0) [(2621,[2394]),(61,[53,57,33,56,26,50,30,54,13,46,14,33,55,11,21,8,8,16,8,33,43,11,21,41,59,9,48,12,28,10,0,0,0,0,0,0,0,0,0,0,0,0,29])],
      .solve (.binary 6) [(2621,[923])],
      .solve (.binary 0) [(2621,[2066]),(5,[3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2])],
      .solve (.binary 1) [(2621,[1595]),(101,[53,38,100,90,24,52,53,27,65,80,41,90,14,44,50,70,24,46,68,68,30,23,26,57,98,30])],
      .solve (.binary 0) [(2621,[1622]),(71,[54,11,49,15,16,20,35,48,24,60,1,26,34,41,1,11,8,50,47,55,53,61,39,67,46,42,34,57,67,70,34,0,61,60,56,0,11])],
      .solve (.binary 2) [(2621,[1347]),(73,[8,32,64,27,61,1,57,29,32,46,46,67,8,12,16,45,53,59,63,8,4,58,28,58,71,64,23,5,13,24,17,64,52,9,51,20])],
      .solve (.binary 0) [(2621,[310]),(239,[100,92,203,137,196,138,67,210,137,199,50])],
      .solve (.binary 1) [(2621,[1995]),(263,[108,9,170,13,110,244,113,47,188,112])]] (by decide +kernel)
  have b2631 : Scope 2631 2641 :=
    certify 2631 [
      .solve (.binary 0) [(2621,[2304]),(877,[223,193,515])],
      .solve (.binary 3) [(2621,[1008]),(47,[15,25,17,32,7,35,28,7,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,3,34,17,14,23,9,14,44])],
      .power 2633 0,
      .solve (.binary 1) [(2633,[1097])],
      .solve (.binary 0) [(2633,[16]),(31,[12,18,17,15,15,23,4,20,12,1,0,16,10,10,9,0,0,0,0,0,0,0,21,0,0,0,0,0,0,0,0,3,20,12,27,27,29,1,5,3,8,0,4,18,18,10,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,10,15,9,28,28,14,24,27,10,6,0,3,29,29,23,0,0,0,0,0,0,0,20])],
      .solve (.binary 2) [(2633,[1163])],
      .solve (.binary 0) [(2633,[1353]),(293,[146,269,21,47,8,256,205,88,168])],
      .solve (.binary 1) [(2633,[1097]),(1319,[1008,618])],
      .solve (.binary 0) [(2633,[1296]),(29,[3,12,21,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,13,1,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,10,3,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,8,14,15])],
      .solve (.binary 4) [(2633,[2063])]] (by decide +kernel)
  have b2641 : Scope 2641 2651 :=
    certify 2641 [
      .solve (.binary 0) [(2633,[1971]),(139,[123,46,36,21,7,95,89,105,90,122,33,33,59,75,9,34,21,93,135])],
      .solve (.binary 1) [(2633,[1765]),(1321,[384,679])],
      .solve (.binary 0) [(2633,[1414]),(881,[670,498,820])],
      .solve (.binary 2) [(2633,[536]),(661,[99,108,486,505])],
      .solve (.binary 0) [(2633,[794]),(23,[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5])],
      .solve (.binary 1) [(2633,[1517]),(23,[7,9,5,13,20,6,11,1,21,4,15,16,14,18,10,3,17,12,22,2,19,8,7,16,14,18,10,3,17,12,22,2,19,8,7,9,5,13,20,6,11,1,21,4,15,16,22,2,19,8,7,9,5,13,20,6,11,1,21,4,15,16,14,18,10,3,17,12,22,13,20,6,11,1,21,4,15,16,14,18,10,3,17,12,22,2,19,8,7,9,5,13,22,2,19,8,7,9,5,13,20,6,11,1,21,4,15,16,14,18,10,3,17,12,22])],
      .power 2647 0,
      .solve (.binary 3) [(2647,[1544])],
      .solve (.binary 0) [(2647,[893]),(883,[532,658,168])],
      .solve (.binary 1) [(2647,[2208]),(53,[8,24,21,10,39,48,4,18,4,8,30,4,40,17,25,50,44,44,33,4,31,11,24,23,50,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23])]] (by decide +kernel)
  have b2651 : Scope 2651 2661 :=
    certify 2651 [
      .solve (.binary 0) [(2647,[701]),(241,[54,128,155,12,95,183,18,41,127,46,218])],
      .solve (.binary 2) [(2647,[618]),(17,[2,7,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,12,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,15,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,6,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,8,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,8,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,12,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,6,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10])],
      .solve (.binary 0) [(2647,[1929]),(379,[85,215,334,196,298,214,32])],
      .solve (.binary 1) [(2647,[744]),(1327,[21,654])],
      .solve (.binary 0) [(2647,[284]),(59,[41,38,14,30,31,2,44,8,23,13,34,4,42,30,45,25,34,6,11,25,45,41,48,35,1,58,33,43,49,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23])],
      .solve (.binary 5) [(2647,[1532])],
      .power 2657 0,
      .solve (.binary 1) [(2657,[1107])],
      .power 2659 0,
      .solve (.binary 2) [(2659,[1551])]] (by decide +kernel)
  have b2661 : Scope 2661 2671 :=
    certify 2661 [
      .solve (.binary 0) [(2659,[2292]),(887,[843,864,68])],
      .solve (.binary 1) [(2659,[1287]),(11,[4])],
      .power 2663 0,
      .solve (.binary 3) [(2663,[2441])],
      .solve (.binary 0) [(2663,[2157]),(13,[11,4,9,3,12,3,0,0,0,7,0,0,0,10,6,7,11,5,11,0,0,0,6,0,0,0,1,11,2,5,7,5,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,9,8,5,6,11,6,0,0,0,5,0,0,0,7,12,1,9,10,9,0,0,0,4,0,0,0,2,9,4,10,1,10,0,0,0,6])],
      .solve (.two 139 [109,126,42,99,107,1,69,106,123,44,98,74,11,124,124,28,27,138,78] [98,112,112,64,112,92,98,117,80,96,93,47,20,12,31,131,21,116,39,18,49,118,107,105,135]) [(2663,[2607]),(37,[5,22,36,21,8,1,2,14,4,12,10,12,12,17,11,3,33,27,21,21,2,6,14,0,27,6,12,16,22,24,9,6,9,3,33,14,9,2,17,3,16,9,29,15,0,18,1,33,21,7,3,2,19,8,33,3,36,27,12,1,31,5,33,2,8,35,5,9,9,22,29,6])],
      .solve (.binary 0) [(2663,[494]),(127,[35,83,93,76,123,86,108,66,28,25,20,105,6,52,117,114,1,27,113,23,6])],
      .solve (.binary 2) [(2663,[595]),(29,[21,14,19,10,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,20,23,6,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,11,18,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,19,3,26,1])],
      .solve (.binary 0) [(2663,[2617]),(157,[11,23,137,12,150,63,128,35,60,57,51,146,12,138,21,152,46])],
      .solve (.binary 1) [(2663,[1632]),(89,[34,63,52,28,21,46,31,12,12,71,34,25,3,51,56,59,59,67,59,8,4,77,52,38,34,47,44,6,53,53])]] (by decide +kernel)
  have b2671 : Scope 2671 2681 :=
    certify 2671 [
      .power 2671 0,
      .solve (.binary 4) [(2671,[1558])],
      .solve (.binary 0) [(2671,[1258]),(11,[4,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,6])],
      .solve (.binary 1) [(2671,[473]),(191,[101,157,164,14,146,167,150,83,43,184,160,62,70,4])],
      .solve (.binary 0) [(2671,[2033]),(107,[65,82,33,50,7,3,46,94,56,36,57,35,41,13,70,77,57,96,99,27,79,79,12,81,75])],
      .solve (.binary 2) [(2671,[2418]),(223,[92,132,102,51,156,81,209,186,25,180,66,114])],
      .power 2677 0,
      .solve (.binary 1) [(2677,[223])],
      .solve (.binary 0) [(2677,[2463]),(47,[30,12,5,45,38,8,39,44,1,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,24,10,43,29,16,31,41,2,36])],
      .solve (.binary 3) [(2677,[738])]] (by decide +kernel)
  have b2681 : Scope 2681 2691 :=
    certify 2681 [
      .solve (.binary 0) [(2677,[1371]),(383,[198,90,227,90,131,105,281])],
      .solve (.binary 1) [(2677,[1838]),(149,[86,47,127,78,54,72,9,4,47,18,91,4,107,110,115,4,84,74])],
      .power 2683 0,
      .solve (.binary 2) [(2683,[1565])],
      .solve (.binary 0) [(2683,[510]),(179,[86,48,140,45,11,174,146,54,96,42,65,174,122,56,168])],
      .solve (.binary 1) [(2683,[1543]),(79,[24,9,7,61,50,34,3,32,21,53,74,2,69,13,51,18,77,15,23,48,52,26,2,28,3,66,19,47,70,60,39,9,49,59])],
      .power 2687 0,
      .solve (.binary 7) [(2687,[2463])],
      .power 2689 0,
      .solve (.binary 1) [(2689,[224])]] (by decide +kernel)
  have b2691 : Scope 2691 2701 :=
    certify 2691 [
      .solve (.binary 0) [(2689,[2018]),(23,[1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,13])],
      .solve (.binary 2) [(2689,[632])],
      .power 2693 0,
      .solve (.binary 1) [(2693,[1122])],
      .solve (.binary 0) [(2693,[402]),(11,[1,1,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,8,8,8,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,6,6,1])],
      .solve (.binary 3) [(2693,[1834])],
      .solve (.binary 0) [(2693,[2101]),(31,[17,27,28,25,22,21,26,22,9,27,11,19,9,22,4,0,0,0,0,0,0,0,0,0,29,0,0,0,0,0,0,12,30,7,14,21,13,22,21,10,30,26,28,10,21,1,0,0,0,0,0,0,0,0,0,22,0,0,0,0,0,0,9,7,13,26,8,2,1,8,23,7,4,21,23,8,24,0,0,0,0,0,0,0,0,0,13])],
      .solve (.binary 1) [(2693,[2203]),(71,[28,15,2,64,25,57,20,40,63,4,23,47,64,20,49,22,47,52,23,49,19,13,15,34,51,66,30,8,17,1,25,34,32,70,0,0,70])],
      .power 2699 0,
      .solve (.binary 2) [(2699,[2474])]] (by decide +kernel)
  have b2701 : Scope 2701 2711 :=
    certify 2701 [
      .solve (.binary 0) [(2699,[2681]),(73,[17,65,60,54,36,55,43,47,47,55,2,26,42,28,60,44,35,45,21,71,47,60,70,35,14,31,72,55,62,31,28,8,56,47,37,36,55])],
      .solve (.binary 1) [(2699,[969]),(193,[36,17,22,69,176,181,42,73,16,66,105,82,167,54])],
      .solve (.binary 0) [(2699,[1018]),(53,[38,9,2,2,34,11,48,2,36,30,50,46,7,27,12,3,20,1,12,35,4,46,28,43,25,49,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47])],
      .solve (.binary 4) [(2699,[146])],
      .solve (.binary 0) [(2699,[2108]),(541,[84,490,34,117,490])],
      .solve (.binary 1) [(2699,[1744]),(41,[28,4,39,33,33,3,36,12,9,21,15,39,22,30,32,32,27,21,15,8,0,0,0,0,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,8,37,25,25,6,31,24,18,1,30,37,3,19,23,23,13,1,30,16,0,0,0,0,10])],
      .power 2707 0,
      .solve (.binary 2) [(2707,[1579])],
      .solve (.binary 0) [(2707,[2307]),(43,[13,10,14,36,40,0,12,25,10,28,21,24,37,16,23,26,5,23,40,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,20,28,29,37,0,24,7,20,13,42,5,31,32,3,9,10,3,37,14])],
      .solve (.binary 1) [(2707,[1208]),(271,[92,76,78,122,123,235,221,248,114,138])]] (by decide +kernel)
  have b2711 : Scope 2711 2721 :=
    certify 2711 [
      .power 2711 0,
      .solve (.binary 3) [(2711,[2485])],
      .power 2713 0,
      .solve (.binary 1) [(2713,[226])],
      .solve (.binary 0) [(2713,[533]),(181,[154,4,166,129,109,18,156,128,169,141,171,13,26,159,41])],
      .solve (.binary 2) [(2713,[2537])],
      .solve (.binary 0) [(2713,[357]),(19,[2,10,6,6,11,12,7,13,5,6,0,0,0,0,0,0,0,0,0,6,11,18,18,14,17,2,1,15,6,0,0,0,0,0,0,0,0,0,10,12,11,11,17,3,16,8,6,9,0,0,0,0,0,0,0,0,0,18,14,16,16,4,13,6,3,7,4,0,0,0,0,0,0,0,0,0,6,11,18,18,14,17,2,1,15,8,0,0,0,0,0,0,0,0,0,2,10,6,6,11,12,7,13,5,17,0,0,0,0,0,0,0,0,0,17,9,13,13,8,7,12,6,14,5,0,0,0,0,0,0,0,0,0,5,6,15,15,18,11,8,4,3,10])],
      .solve (.binary 1) [(2713,[302]),(151,[28,133,105,31,89,88,55,139,110,43,142,130,146,88,121,54,97,111])],
      .power 2719 0,
      .solve (.binary 5) [(2719,[1586])]] (by decide +kernel)
  have b2721 : Scope 2721 2731 :=
    certify 2721 [
      .solve (.binary 0) [(2719,[1727]),(907,[844,299,499])],
      .solve (.binary 1) [(2719,[2477]),(1361,[938,105])],
      .solve (.binary 0) [(2719,[1530]),(389,[267,284,287,313,151,238,185])],
      .solve (.binary 2) [(2719,[1955]),(227,[216,133,163,134,30,75,32,148,76,57,100,215])],
      .solve (.binary 0) [(2719,[1685]),(109,[86,10,100,10,43,45,51,67,47,94,18,12,72,108,84,54,66,4,77,53,58,43,77,34,99])],
      .solve (.binary 1) [(2719,[374]),(47,[19,28,31,42,16,21,26,46,40,18,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38,9,15,37,32,42,5,45,33,36,40])],
      .solve (.binary 0) [(2719,[292]),(101,[58,99,68,24,53,7,78,79,37,82,28,50,17,14,1,73,36,49,25,31,72,2,17,33,35,40,81])],
      .solve (.binary 3) [(2719,[478]),(31,[19,5,16,11,20,1,15,11,1,2,21,8,10,16,13,0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,28,9,4,26,5,8,27,26,8,16,13,2,18,4,11,0,0,0,0,0,0,0,0,0,0,20,0,0,0,0,0,21,30,3,4,27,6,28,4,6,12,2,17,29,3,16,0,0,0,0,0,0,0,0,0,0,10])],
      .power 2729 0,
      .solve (.binary 1) [(2729,[1137])]] (by decide +kernel)
  have b2731 : Scope 2731 2741 :=
    certify 2731 [
      .power 2731 0,
      .solve (.binary 2) [(2731,[1593])],
      .solve (.binary 0) [(2731,[267]),(911,[172,772,791])],
      .solve (.binary 1) [(2731,[1137]),(1367,[887,404])],
      .solve (.binary 0) [(2731,[2644]),(547,[191,92,157,282,19])],
      .solve (.binary 4) [(2731,[1414])],
      .solve (.binary 0) [(2731,[2369]),(23,[22,13,13,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,6,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,3,3,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,10,10,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,3,3,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,10,10,1])],
      .solve (.binary 1) [(2731,[1063]),(37,[19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33])],
      .solve (.binary 0) [(2731,[2373]),(83,[53,22,3,42,51,64,57,14,31,59,29,76,81,60,79,79,64,43,50,71,82,47,34,53,12,10,53,33,33,36,25,33,11])],
      .solve (.binary 2) [(2731,[2329]),(137,[98,93,11,56,71,106,118,94,24,9,95,105,65,8,16,65,80,85,88,127])]] (by decide +kernel)
  have b2741 : Scope 2741 2751 :=
    certify 2741 [
      .power 2741 0,
      .solve (.binary 1) [(2741,[1142])],
      .solve (.binary 0) [(2741,[1049]),(211,[24,97,157,161,147,79,69,193,1,12,169,10,117])],
      .solve (.binary 3) [(2741,[699])],
      .solve (.binary 0) [(2741,[1179]),(61,[27,6,39,46,21,9,40,11,24,41,55,9,42,50,22,30,25,6,1,32,10,2,37,38,35,6,9,20,26,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56])],
      .solve (.binary 1) [(2741,[1334]),(1373,[212,689])],
      .solve (.binary 0) [(2741,[1486]),(67,[49,36,52,10,1,33,8,9,11,50,26,14,12,21,44,60,35,7,31,43,16,1,26,3,26,52,52,25,23,40,40,2,51,0,0,0,0,0,0,0,58])],
      .solve (.binary 2) [(2741,[2534]),(229,[171,121,196,125,184,220,138,89,155,52,9,183])],
      .power 2749 0,
      .solve (.binary 1) [(2749,[229])]] (by decide +kernel)
  exact (append (append (append (append b2501 (append b2511 b2521)) (append b2531 (append b2541 b2551))) (append (append b2561 (append b2571 b2581)) (append b2591 (append b2601 b2611)))) (append (append (append b2621 (append b2631 b2641)) (append b2651 (append b2661 b2671))) (append (append b2681 (append b2691 b2701)) (append (append b2711 b2721) (append b2731 b2741)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block2751 : Scope 2751 3001 := by
  have b2751 : Scope 2751 2761 :=
    certify 2751 [
      .solve (.binary 0) [(2749,[2207]),(131,[41,39,84,92,125,129,85,104,28,6,42,23,44,75,41,19,39,78,15,122,43])],
      .solve (.binary 6) [(2749,[1032])],
      .power 2753 0,
      .solve (.binary 1) [(2753,[1147])],
      .solve (.binary 0) [(2753,[1929]),(29,[28,3,14,5,15,27,6,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,25,20,3,9,22,21,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,17,2,9,27,8,5,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,2,19,13,10,18,4,10])],
      .solve (.binary 2) [(2753,[1280])],
      .solve (.binary 0) [(2753,[1065]),(919,[660,33,632])],
      .solve (.binary 1) [(2753,[1128]),(197,[164,71,84,164,96,69,95,41,68,66,193,171,40,186])],
      .solve (.binary 0) [(2753,[1049]),(89,[18,55,48,23,31,80,18,29,6,13,56,29,36,6,66,61,6,48,68,14,77,30,32,12,40,65,46,21,35,30,82])],
      .solve (.binary 3) [(2753,[2728])]] (by decide +kernel)
  have b2761 : Scope 2761 2771 :=
    certify 2761 [
      .solve (.binary 0) [(2753,[2078]),(251,[101,54,40,220,130,182,25,119,54,169,228])],
      .solve (.binary 1) [(2753,[770]),(1381,[262,1133])],
      .solve (.binary 0) [(2753,[1657]),(307,[222,273,152,217,57,84,103,151,77])],
      .solve (.binary 2) [(2753,[1072]),(691,[623,378,119,549])],
      .solve (.binary 0) [(2753,[1892]),(79,[14,42,59,26,58,4,3,59,42,12,8,70,42,25,16,0,76,15,55,58,51,11,45,25,29,12,7,13,40,4,56,69,73,31,64])],
      .solve (.binary 1) [(2753,[608]),(461,[207,265,89,14,255,139])],
      .power 2767 0,
      .solve (.binary 4) [(2767,[1614])],
      .solve (.binary 0) [(2767,[2486]),(71,[46,12,38,20,12,70,63,68,64,3,43,47,62,3,59,68,60,46,24,22,49,5,55,8,31,54,8,6,45,24,16,47,38,9,50,0,0,0,50])],
      .solve (.binary 1) [(2767,[2389]),(277,[135,15,164,234,24,207,276,86,81,263])]] (by decide +kernel)
  have b2771 : Scope 2771 2781 :=
    certify 2771 [
      .solve (.binary 0) [(2767,[204]),(163,[137,5,128,93,96,59,65,95,98,136,56,136,139,17,5,143,106])],
      .solve (.binary 2) [(2767,[165]),(11,[5,9,9,5,5,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,7,6,6,7,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,8,10,10,8,8,0,0,0,0,9])],
      .solve (.binary 0) [(2767,[1967]),(59,[43,31,56,16,11,48,47,17,2,35,25,23,26,50,18,16,48,30,45,28,58,5,46,52,24,50,21,34,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5])],
      .solve (.binary 1) [(2767,[2708]),(73,[33,55,7,11,69,28,65,14,51,0,18,41,52,55,0,16,69,69,50,20,64,25,57,54,50,31,50,57,66,3,52,51,38,61,42,45,0,48])],
      .solve (.binary 0) [(2767,[206]),(37,[20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25])],
      .solve (.binary 3) [(2767,[1604]),(347,[335,151,66,65,281,76,222,180])],
      .power 2777 0,
      .solve (.binary 1) [(2777,[1157])],
      .solve (.binary 0) [(2777,[151]),(397,[96,133,211,219,19,363,245])],
      .solve (.binary 2) [(2777,[342])]] (by decide +kernel)
  have b2781 : Scope 2781 2791 :=
    certify 2781 [
      .solve (.binary 0) [(2777,[286]),(103,[46,45,82,19,23,28,28,81,92,15,101,98,21,49,78,74,80,74,39,89,32,14,7,42,100,46,64])],
      .solve (.binary 1) [(2777,[1800]),(107,[52,17,74,29,97,85,9,83,102,14,94,106,51,87,49,63,53,1,66,70,85,52,6,87,51,99])],
      .solve (.binary 0) [(2777,[1108]),(11,[6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])],
      .solve (.binary 5) [(2777,[199])],
      .solve (.binary 0) [(2777,[2723]),(557,[306,528,198,125,101])],
      .solve (.binary 1) [(2777,[1194]),(199,[54,22,72,183,73,142,46,54,127,8,171,143,45,69])],
      .solve (.binary 0) [(2777,[632]),(929,[617,582,869])],
      .solve (.binary 2) [(2777,[2256]),(41,[36,27,28,29,19,27,16,18,13,0,9,21,22,22,28,32,34,36,30,27,0,0,0,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,13,15,17,38,13,32,36,26,0,18,1,3,3,15,23,27,31,19,13,0,0,0,0,0,0,30])],
      .power 2789 0,
      .solve (.binary 1) [(2789,[1162])]] (by decide +kernel)
  have b2791 : Scope 2791 2801 :=
    certify 2791 [
      .power 2791 0,
      .solve (.binary 3) [(2791,[1628])],
      .solve (.one 137) [(2791,[129]),(349,[154,188,314,102,255,35,180,72])],
      .solve (.binary 1) [(2791,[1139]),(127,[110,41,45,20,118,27,80,46,123,92,97,106,83,36,83,29,52,104,11,68,78,97])],
      .solve (.binary 0) [(2791,[2465]),(43,[29,20,10,36,8,31,31,8,9,30,4,22,40,5,41,4,14,18,33,18,20,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,40,20,29,16,19,19,16,18,17,8,1,37,10,39,8,28,36,23,36,40,34])],
      .solve (.binary 2) [(2791,[1955]),(233,[130,110,124,8,22,39,128,170,24,77,191,121])],
      .power 2797 0,
      .solve (.binary 1) [(2797,[233])],
      .solve (.binary 0) [(2797,[358]),(311,[162,208,94,208,126,194,193,213,308])],
      .solve (.binary 4) [(2797,[436])]] (by decide +kernel)
  have b2801 : Scope 2801 2811 :=
    certify 2801 [
      .power 2801 0,
      .solve (.binary 1) [(2801,[1167])],
      .power 2803 0,
      .solve (.binary 2) [(2803,[1635])],
      .solve (.one 137) [(2803,[1278]),(701,[249,493,36,48])],
      .solve (.binary 1) [(2803,[967]),(61,[41,25,52,30,55,37,14,37,55,24,18,25,57,35,49,16,43,2,35,58,17,45,14,24,59,0,41,17,15,44,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47])],
      .solve (.binary 0) [(2803,[1350]),(401,[246,232,239,287,46,339,7])],
      .solve (.binary 3) [(2803,[1184])],
      .power 53 1,
      .solve (.binary 1) [(2803,[1863]),(281,[19,97,211,134,153,6,44,265,273,93])]] (by decide +kernel)
  have b2811 : Scope 2811 2821 :=
    certify 2811 [
      .solve (.binary 0) [(2803,[1533]),(937,[750,620,587])],
      .solve (.binary 2) [(2803,[760]),(37,[5,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,30])],
      .solve (.binary 0) [(2803,[2124]),(97,[30,58,57,24,15,28,57,59,84,8,3,77,57,60,53,92,43,69,48,71,34,43,94,38,48,1,27,65,2])],
      .solve (.binary 1) [(2803,[177]),(67,[62,47,39,17,46,7,8,56,30,11,44,42,59,21,55,62,45,25,38,25,40,24,40,3,57,50,54,27,28,45,44,20,11,0,0,0,0,0,0,0,0,51])],
      .solve (.binary 0) [(2803,[361]),(563,[207,322,10,195,176])],
      .solve (.binary 8) [(2803,[673])],
      .solve (.binary 0) [(2803,[2073]),(313,[268,158,296,235,29,85,132,255,123])],
      .solve (.binary 1) [(2803,[1698]),(1409,[497,425])],
      .power 2819 0,
      .solve (.binary 2) [(2819,[2584])]] (by decide +kernel)
  have b2821 : Scope 2821 2831 :=
    certify 2821 [
      .solve (.binary 0) [(2819,[155]),(31,[19,4,14,15,5,12,13,30,28,22,15,20,17,17,18,0,0,0,0,0,0,0,0,0,0,0,0,0,26,0,0,28,1,19,27,9,3,11,23,7,21,27,5,12,12,20,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,0,21,24,22,28,30,10,16,25,13,8,28,27,9,9,15,0,0,0,0,0,0,0,0,0,0,0,0,0,6])],
      .solve (.binary 1) [(2819,[1571]),(83,[10,9,72,25,77,76,44,4,55,57,60,73,57,21,35,64,66,74,20,4,68,44,75,79,1,47,41,5,47,36,63,29,43,4])],
      .solve (.binary 0) [(2819,[866]),(941,[586,293,672])],
      .solve (.binary 3) [(2819,[1964])],
      .solve (.binary 0) [(2819,[1672]),(113,[57,111,4,24,103,2,68,73,62,42,111,90,44,78,56,89,31,83,62,87,12,16,78,12,87])],
      .solve (.binary 1) [(2819,[1456]),(157,[78,3,98,70,152,7,110,31,108,143,98,101,126,8,156,8,155,29])],
      .solve (.binary 0) [(2819,[385]),(257,[15,228,19,13,147,130,30,86,116,166,84])],
      .solve (.binary 2) [(2819,[1000]),(101,[26,16,90,73,80,26,10,67,63,86,19,51,52,34,81,50,82,74,34,44,85,5,98,31,89,55,37,35])],
      .solve (.binary 0) [(2819,[861]),(41,[21,37,39,27,6,24,36,7,20,29,18,39,33,2,37,29,29,2,2,24,0,0,0,0,0,0,0,29,0,0,0,0,0,0,0,0,0,0,0,0,0,1,33,37,13,12,7,31,14,40,17,36,37,25,4,33,17,17,4,4,7,0,0,0,0,0,0,0,30])],
      .solve (.binary 1) [(2819,[1849]),(283,[158,262,119,241,92,223,162,139,119,64])]] (by decide +kernel)
  have b2831 : Scope 2831 2841 :=
    certify 2831 [
      .solve (.binary 0) [(2819,[2414]),(149,[95,87,122,15,107,97,33,27,65,6,18,145,122,6,17,105,29,55,44])],
      .solve (.binary 4) [(2819,[95])],
      .power 2833 0,
      .solve (.binary 1) [(2833,[236])],
      .solve (.one 211) [(2833,[2098]),(109,[66,0,78,67,61,16,45,51,23,68,89,88,71,50,14,96,11,93,31,72,19,44,8,98,59,16])],
      .solve (.binary 2) [(2833,[846])],
      .power 2837 0,
      .solve (.binary 1) [(2837,[1182])],
      .solve (.binary 0) [(2837,[637]),(167,[32,27,84,144,125,90,79,94,81,30,79,51,15,9,147,148,123])],
      .solve (.binary 3) [(2837,[2753])]] (by decide +kernel)
  have b2841 : Scope 2841 2851 :=
    certify 2841 [
      .solve (.binary 0) [(2837,[1310]),(947,[696,157,785])],
      .solve (.binary 1) [(2837,[397]),(29,[9,26,13,12,22,0,8,25,27,26,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,4,2,13,19,0,28,15,22,4,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,12,6,10,28,0,26,16,8,12,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,27,28,8,5,0,15,7,18,27,14])],
      .power 2843 0,
      .solve (.binary 2) [(2843,[2606])],
      .solve (.binary 0) [(2843,[2608]),(569,[568,100,246,255,246])],
      .solve (.binary 1) [(2843,[2752]),(1423,[854,616])],
      .solve (.binary 0) [(2843,[2225]),(73,[21,54,27,66,58,55,9,59,48,11,71,24,56,52,61,14,33,46,10,35,48,64,59,9,34,47,71,56,25,63,9,29,30,70,58,10,0,0,15])],
      .solve (.binary 5) [(2843,[552])],
      .solve (.binary 0) [(2843,[2677]),(37,[8,30,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,18,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,32,30])],
      .solve (.binary 1) [(2843,[491]),(19,[9,1,11,15,10,16,9,1,8,0,0,0,0,0,0,0,14,0,0,8,3,14,7,11,10,8,3,5,0,0,0,0,0,0,0,18,0,0,7,5,17,18,12,4,7,5,2,0,0,0,0,0,0,0,13,0,0,5,9,4,2,14,11,5,9,15,0,0,0,0,0,0,0,14,0,0,8,3,14,7,11,10,8,3,5,0,0,0,0,0,0,0,17,0,0,9,1,11,15,10,16,9,1,8,0,0,0,0,0,0,0,15,0,0,10,18,8,4,9,3,10,18,11,0,0,0,0,0,0,0,9,0,0,13,12,18,9,6,2,13,12,1,0,0,0,0,0,0,0,12])]] (by decide +kernel)
  have b2851 : Scope 2851 2861 :=
    certify 2851 [
      .power 2851 0,
      .solve (.binary 2) [(2851,[1663])],
      .solve (.binary 0) [(2851,[1413]),(317,[214,142,166,230,152,290,194,282,100])],
      .solve (.binary 1) [(2851,[2257]),(1427,[1410,386])],
      .solve (.binary 0) [(2851,[1917]),(571,[262,387,418,346,505])],
      .solve (.binary 3) [(2851,[2614])],
      .power 2857 0,
      .solve (.binary 1) [(2857,[238])],
      .solve (.binary 0) [(2857,[1116]),(953,[879,40,467])],
      .solve (.binary 2) [(2857,[2091])]] (by decide +kernel)
  have b2861 : Scope 2861 2871 :=
    certify 2861 [
      .power 2861 0,
      .solve (.binary 1) [(2861,[1192])],
      .solve (.binary 0) [(2861,[1293]),(409,[157,332,174,91,355,5,78])],
      .solve (.binary 4) [(2861,[655])],
      .solve (.binary 0) [(2861,[2558]),(191,[147,60,13,91,49,44,146,46,128,100,48,132,10,146,12])],
      .solve (.binary 1) [(2861,[2576]),(1433,[862,254])],
      .solve (.binary 0) [(2861,[842]),(61,[29,6,34,19,56,17,40,9,13,13,54,42,8,4,9,5,28,7,27,37,56,1,57,0,3,7,28,34,59,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,45])],
      .solve (.binary 2) [(2861,[1665]),(239,[1,224,122,160,225,68,237,157,206,7,109,160])],
      .solve (.binary 0) [(2861,[2555]),(151,[62,23,69,26,70,107,104,102,58,142,8,67,26,74,98,84,45,11,69])],
      .solve (.binary 1) [(2861,[444]),(41,[18,34,5,0,31,10,0,15,11,3,25,40,16,37,21,37,5,20,15,34,0,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,0,0,0,0,0,36,27,10,0,21,20,0,30,22,6,9,39,32,33,1,33,10,40,30,27,0,0,0,0,0,0,0,0,40])]] (by decide +kernel)
  have b2871 : Scope 2871 2881 :=
    certify 2871 [
      .solve (.binary 0) [(2861,[129]),(29,[2,2,19,17,15,25,7,26,16,19,25,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,7,23,16,9,15,10,4,27,23,15,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,21,11,19,27,16,1,12,23,11,16,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,11,3,21,10,7,24,27,1,3,7,23])],
      .solve (.binary 3) [(2861,[428]),(359,[170,37,270,209,279,145,82,181])],
      .solve (.binary 0) [(2861,[1025]),(13,[6,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,6])],
      .solve (.binary 1) [(2861,[2747]),(479,[16,332,0,184,102,463])],
      .solve (.binary 0) [(2861,[2721]),(23,[11,8,11,21,8,18,5,19,14,4,0,0,0,0,0,0,0,0,0,0,0,0,0,21,9,21,15,9,3,20,7,10,8,0,0,0,0,0,0,0,0,0,0,0,0,0,22,16,22,19,16,13,10,15,5,19,0,0,0,0,0,0,0,0,0,0,0,0,0,12,15,12,2,15,5,18,4,9,15,0,0,0,0,0,0,0,0,0,0,0,0,0,22,16,22,19,16,13,10,15,5,7,0,0,0,0,0,0,0,0,0,0,0,0,0,12,15,12,2,15,5,18,4,9,9])],
      .solve (.binary 2) [(2861,[2464]),(719,[146,510,96,544])],
      .solve (.binary 0) [(2861,[460]),(137,[33,128,4,17,9,20,117,23,71,55,91,120,103,32,13,54,30,97,130,85,54])],
      .solve (.binary 1) [(2861,[2809]),(1439,[784,695])],
      .power 2879 0,
      .solve (.binary 6) [(2879,[2639])]] (by decide +kernel)
  have b2881 : Scope 2881 2891 :=
    certify 2881 [
      .solve (.binary 0) [(2879,[846]),(67,[45,12,7,1,12,57,47,1,39,33,27,17,53,14,11,5,0,12,5,20,30,46,10,11,22,0,30,39,47,20,18,2,32,0,0,0,0,0,0,0,0,0,33])],
      .solve (.binary 1) [(2879,[2423]),(131,[40,48,68,105,52,45,104,37,85,108,99,7,55,88,34,112,1,13,63,124,4,82])],
      .solve (.binary 0) [(2879,[2138]),(31,[16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6])],
      .solve (.binary 2) [(2879,[1720]),(103,[41,76,100,59,72,22,4,47,72,68,91,75,79,24,88,5,15,28,59,50,10,82,63,51,16,35,53,29])],
      .solve (.binary 0) [(2879,[2134]),(577,[391,56,18,545,363])],
      .solve (.binary 1) [(2879,[2516]),(37,[12,36,5,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,29,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,35,31,30,9])],
      .power 2887 0,
      .solve (.binary 3) [(2887,[1684])],
      .solve (.one 89) [(2887,[1148]),(19,[15,8,3,13,12,14,10,18,2,15,8,3,13,12,14,10,18,2,15,17,4,11,16,6,7,5,9,1,17,4,11,16,6,7,5,9,1,17,8,3,13,12,14,10,18,2,15,8,3,13,12,14,10,18,2,15,8,6,7,5,9,1,17,4,11,16,6,7,5,9,1,17,4,11,16,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,10,18,2,15,8,3,13,12,14,10,18,2,15,8,3,13,12,14,10,18,2,15,8,3,13,12,14,10,18,2,15,8,3,13,12,14,10,7,5,9,1,17,4,11,16,6,7,5,9,1,17,4,11,16,6,7])],
      .solve (.binary 1) [(2887,[2200]),(17,[8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7])]] (by decide +kernel)
  have b2891 : Scope 2891 2901 :=
    certify 2891 [
      .solve (.binary 0) [(2887,[430]),(59,[35,57,16,32,22,40,18,48,30,12,29,28,53,26,39,16,21,24,2,16,13,29,51,38,2,36,19,43,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42])],
      .solve (.binary 2) [(2887,[1315]),(241,[162,224,98,79,133,209,18,233,220,221,229,132])],
      .solve (.binary 0) [(2887,[1734]),(263,[40,82,75,127,237,75,151,41,208,128,126])],
      .solve (.binary 1) [(2887,[2443]),(1447,[207,152])],
      .solve (.binary 0) [(2887,[321]),(193,[181,29,36,178,157,141,29,123,176,102,96,167,16,91,56])],
      .solve (.binary 4) [(2887,[337])],
      .power 2897 0,
      .solve (.binary 1) [(2897,[1207])],
      .solve (.binary 0) [(2897,[2447]),(223,[110,93,118,86,113,151,5,162,199,121,201,108,59])],
      .solve (.binary 2) [(2897,[252])]] (by decide +kernel)
  have b2901 : Scope 2901 2911 :=
    certify 2901 [
      .solve (.binary 0) [(2897,[1065]),(967,[126,826,407])],
      .solve (.binary 1) [(2897,[839]),(1451,[1053,885])],
      .power 2903 0,
      .solve (.binary 3) [(2903,[2661])],
      .solve (.binary 0) [(2903,[7]),(83,[11,49,18,51,3,75,77,32,22,20,77,31,8,29,78,59,56,78,39,2,48,44,2,58,73,33,66,14,65,18,19,52,76,50,18])],
      .solve (.binary 1) [(2903,[2066]),(1453,[1108,596])],
      .solve (.binary 0) [(2903,[1307]),(17,[6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12])],
      .solve (.binary 2) [(2903,[447]),(727,[135,537,714,441])],
      .power 2909 0,
      .solve (.binary 1) [(2909,[1212])]] (by decide +kernel)
  have b2911 : Scope 2911 2921 :=
    certify 2911 [
      .solve (.binary 0) [(2909,[1399]),(71,[2,24,22,20,12,5,30,25,57,39,11,51,46,16,30,35,0,2,0,68,34,67,0,43,14,68,18,47,10,67,53,64,52,8,3,0,0,0,0,0,61])],
      .solve (.binary 5) [(2909,[1110])],
      .solve (.binary 0) [(2909,[2747]),(971,[183,808,173])],
      .solve (.binary 1) [(2909,[2383]),(47,[35,39,39,41,10,21,2,29,7,13,20,16,6,19,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,31,31,35,20,42,4,11,14,26,40,32,12,38,5])],
      .solve (.binary 0) [(2909,[692]),(53,[38,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,36])],
      .solve (.binary 2) [(2909,[1192]),(11,[6,10,2,7,8,6,10,2,7,8,6,3,8,6,10,2,7,8,6,10,2,7,0,0,0,0,0,0,0,0,0,0,0,0,7,8,6,10,2,7,8,6,10,2,7,5,1,9,4,3,5,1,9,4,3,5,7,8,6,10,2,7,8,6,10,2,7,7,8,6,10,2,7,8,6,10,2,7,10,2,7,8,6,10,2,7,8,6,10,9,4,3,5,1,9,4,3,5,1,9,1,9,4,3,5,1,9,4,3,5,1,4,3,5,1,9,4,3,5,1,9,8,5,1,9,4,3,5,1,9,4,3,4,7,8,6,10,2,7,8,6,10,2,9,0,0,0,0,0,0,0,0,0,0,0,3,5,1,9,4,3,5,1,9,4,3,10,2,7,8,6,10,2,7,8,6,10,3,5,1,9,4,3,5,1,9,4,3,3,5,1,9,4,3,5,1,9,4,3,9,4,3,5,1,9,4,3,5,1,9,7,8,6,10,2,7,8,6,10,2,7,2,7,8,6,10,2,7,8,6,10,2,8,6,10,2,7,8,6,10,2,7,0,9,4,3,5,1,9,4,3,5,1,0,0,0,0,0,0,0,0,0,0,0,7])],
      .power 2917 0,
      .solve (.binary 1) [(2917,[243])],
      .solve (.binary 0) [(2917,[580]),(139,[105,25,80,61,89,26,94,128,57,59,134,102,88,79,50,39,18,116,27,14,14])],
      .solve (.binary 3) [(2917,[731])]] (by decide +kernel)
  have b2921 : Scope 2921 2931 :=
    certify 2921 [
      .solve (.binary 0) [(2917,[922]),(127,[17,47,106,55,87,16,24,107,115,19,4,27,51,120,63,73,88,121,83,119,3,94,79])],
      .solve (.binary 1) [(2917,[2802]),(487,[360,205,152,132,254,299])],
      .solve (.binary 0) [(2917,[2703]),(79,[37,66,24,2,61,51,19,15,43,36,11,4,38,51,8,63,72,47,69,26,53,73,14,55,1,51,35,38,78,58,49,52,55,31,58,39,11])],
      .solve (.binary 2) [(2917,[2631]),(43,[38,21,28,12,11,9,27,27,41,20,29,38,13,22,14,33,32,22,27,19,16,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,42,13,24,22,18,11,11,39,40,15,33,26,1,28,23,21,1,11,38,32,0,0,0,34])],
      .solve (.binary 0) [(2917,[107]),(13,[4,5,10,5,0,0,0,0,0,0,0,0,0,11,4,8,7,0,0,0,0,0,0,0,0,0,6,1,2,8,0,0,0,0,0,0,0,0,0,6,1,2,12,0,0,0,0,0,0,0,0,0,7,12,11,5,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,10,7,8,0,0,0,0,0,0,0,0,0,9,8,3,1,0,0,0,0,0,0,0,0,0,12,2,4,2,0,0,0,0,0,0,0,0,0,12,2,4,7,0,0,0,0,0,0,0,0,0,1,11,9,0])],
      .solve (.binary 1) [(2917,[1983]),(19,[11,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,13])],
      .power 2927 0,
      .solve (.binary 4) [(2927,[2683])],
      .solve (.binary 0) [(2927,[1822]),(101,[82,4,97,36,59,53,33,29,26,53,47,15,5,82,46,87,45,89,93,64,44,13,46,45,48,41,2,39,99])],
      .solve (.binary 1) [(2927,[1592]),(293,[59,74,8,81,75,19,128,147,172,277])]] (by decide +kernel)
  have b2931 : Scope 2931 2941 :=
    certify 2931 [
      .solve (.binary 0) [(2927,[603]),(977,[1,328,421])],
      .solve (.binary 2) [(2927,[355]),(733,[302,148,238,144])],
      .solve (.binary 0) [(2927,[2467]),(419,[137,209,170,244,329,277,237])],
      .solve (.binary 1) [(2927,[663]),(163,[98,112,132,44,35,46,34,152,26,4,52,128,38,135,105,125,33,88])],
      .solve (.binary 0) [(2927,[2027]),(587,[148,113,66,531,480])],
      .solve (.binary 3) [(2927,[1768]),(367,[91,86,121,196,33,11,310,122])],
      .solve (.binary 0) [(2927,[609]),(89,[8,38,6,14,66,56,59,36,57,50,49,55,71,62,27,26,20,26,61,53,16,19,80,60,80,33,82,53,64,77,29,56,63])],
      .solve (.binary 1) [(2927,[502]),(113,[17,38,6,81,108,101,42,43,15,15,42,51,84,76,32,86,85,56,105,64,22,75,29,50,67,76])],
      .power 2939 0,
      .solve (.binary 2) [(2939,[2694])]] (by decide +kernel)
  have b2941 : Scope 2941 2951 :=
    certify 2941 [
      .solve (.binary 0) [(2939,[2438]),(173,[38,149,162,157,98,46,92,153,24,59,29,120,88,161,70,40,141])],
      .solve (.binary 1) [(2939,[1730]),(1471,[557,866])],
      .solve (.binary 0) [(2939,[638]),(109,[8,91,84,22,1,70,80,51,100,78,54,43,12,96,14,3,2,98,95,78,22,28,29,52,20,15,45])],
      .solve (.binary 7) [(2939,[861])],
      .solve (.binary 0) [(2939,[445]),(31,[24,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,18])],
      .solve (.binary 1) [(2939,[560]),(491,[9,398,342,59,214,488])],
      .solve (.binary 0) [(2939,[632]),(421,[314,226,110,75,94,391,289])],
      .solve (.binary 2) [(2939,[643]),(67,[61,60,29,51,41,3,64,25,36,25,3,54,57,27,39,50,8,45,51,44,61,25,29,28,5,6,59,50,41,0,3,60,52,0,0,0,0,0,0,0,0,0,0,43])],
      .solve (.binary 0) [(2939,[1105]),(983,[674,594,801])],
      .solve (.binary 1) [(2939,[2144]),(59,[44,56,5,29,17,17,15,51,14,50,24,54,25,1,14,15,32,0,12,42,50,23,53,38,21,57,48,4,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41])]] (by decide +kernel)
  have b2951 : Scope 2951 2961 :=
    certify 2951 [
      .solve (.binary 0) [(2939,[2350]),(227,[68,224,172,1,125,95,41,192,223,58,6,205,110])],
      .solve (.binary 3) [(2939,[2751]),(41,[1,37,25,4,7,12,14,4,38,28,35,23,2,27,37,15,23,33,29,38,0,0,0,0,0,0,0,0,0,0,25,0,0,0,0,0,0,0,0,0,0,2,33,9,8,14,24,28,8,35,15,29,5,4,13,33,30,5,25,17,35,0,0,0,0,0,0,0,0,0,0,19])],
      .power 2953 0,
      .solve (.binary 1) [(2953,[246])],
      .solve (.binary 0) [(2953,[2628]),(197,[49,86,125,11,132,167,189,13,59,128,38,151,60,119,166])],
      .solve (.binary 2) [(2953,[2391])],
      .power 2957 0,
      .solve (.binary 1) [(2957,[1232])],
      .solve (.binary 0) [(2957,[578]),(269,[27,267,95,175,229,159,230,142,6,3,65])],
      .solve (.binary 4) [(2957,[1516])]] (by decide +kernel)
  have b2961 : Scope 2961 2971 :=
    certify 2961 [
      .solve (.binary 0) [(2957,[2705]),(47,[2,37,40,26,37,7,42,33,38,20,5,1,9,20,14,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,27,33,5,27,14,37,19,29,40,10,2,18,40,28,5])],
      .solve (.binary 1) [(2957,[2301]),(1481,[455,1338])],
      .power 2963 0,
      .solve (.binary 2) [(2963,[2716])],
      .solve (.binary 0) [(2963,[1964]),(593,[18,338,444,282,323])],
      .solve (.binary 1) [(2963,[2456]),(1483,[295,1232])],
      .solve (.binary 0) [(2963,[1221]),(43,[2,38,28,17,23,8,31,31,4,28,42,6,8,19,16,17,22,17,34,30,21,0,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,33,13,34,3,16,19,19,8,13,41,12,16,38,32,34,1,34,25,17,42,0,0,0,0,23])],
      .solve (.binary 3) [(2963,[2557])],
      .power 2969 0,
      .solve (.binary 1) [(2969,[1237])]] (by decide +kernel)
  have b2971 : Scope 2971 2981 :=
    certify 2971 [
      .power 2971 0,
      .solve (.binary 2) [(2971,[1733])],
      .solve (.binary 0) [(2971,[1757]),(991,[321,291,804])],
      .solve (.binary 1) [(2971,[1332]),(1487,[854,9])],
      .solve (.binary 0) [(2971,[2910]),(17,[4,3,9,12,12,0,0,0,0,0,0,0,0,0,0,0,0,1,5,15,3,15,0,0,0,0,0,0,0,0,0,0,0,0,14,2,6,8,6,0,0,0,0,0,0,0,0,0,0,0,0,12,9,10,2,7,0,0,0,0,0,0,0,0,0,0,0,0,16,12,2,14,13,0,0,0,0,0,0,0,0,0,0,0,0,11,4,12,16,9,0,0,0,0,0,0,0,0,0,0,0,0,14,2,6,8,6,0,0,0,0,0,0,0,0,0,0,0,0,9,11,16,10,12,0,0,0,0,0,0,0,0,0,0,0,0,8,6,1,7,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9])],
      .solve (.binary 5) [(2971,[1696])],
      .solve (.binary 0) [(2971,[379]),(229,[68,133,222,12,221,128,170,180,91,224,124,137,85])],
      .solve (.binary 1) [(2971,[2549]),(1489,[828,156])],
      .solve (.binary 0) [(2971,[2828]),(331,[157,324,171,125,247,11,130,93,169])],
      .solve (.binary 2) [(2971,[251]),(149,[11,6,118,106,106,119,116,97,102,31,79,6,15,118,145,72,5,132,32,131])]] (by decide +kernel)
  have b2981 : Scope 2981 2991 :=
    certify 2981 [
      .solve (.binary 0) [(2971,[1098]),(271,[17,246,216,134,166,28,172,61,20,27,228])],
      .solve (.binary 1) [(2971,[656]),(71,[60,15,49,4,33,63,42,36,26,11,14,32,34,37,19,6,18,68,64,22,19,12,9,22,52,31,58,38,48,22,51,7,33,24,46,0,0,0,0,0,0,18])],
      .solve (.binary 0) [(2971,[878]),(19,[12,0,3,5,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,4,13,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,0,14,17,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,3,5,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,17,3,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,15,6,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,9,15,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,5,2,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,2,16,12])],
      .solve (.binary 3) [(2971,[1763]),(373,[150,341,257,108,157,185,337,54])],
      .solve (.binary 0) [(2971,[400]),(199,[30,157,90,104,139,123,156,178,134,78,43,52,54,76,74])],
      .solve (.binary 1) [(2971,[988]),(1493,[251,362])],
      .solve (.binary 0) [(2971,[2181]),(103,[17,38,30,68,100,76,90,0,57,60,102,19,37,1,85,1,71,100,48,53,33,94,63,56,6,61,13,69,2])],
      .solve (.binary 2) [(2971,[1012]),(83,[59,66,41,19,60,5,74,71,20,46,52,19,16,29,40,81,74,48,60,77,7,73,54,30,39,72,12,40,78,11,43,52,59,44,34,26])],
      .solve (.binary 0) [(2971,[424]),(61,[54,58,21,42,60,40,30,30,15,12,23,5,27,12,41,9,3,17,58,13,18,26,7,27,3,43,2,2,60,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27])],
      .solve (.binary 1) [(2971,[1878]),(23,[4,0,13,19,11,20,4,4,9,6,2,0,0,0,12,0,0,0,0,0,0,0,0,16,0,6,7,21,11,16,16,13,1,8,0,0,0,6,0,0,0,0,0,0,0,0,8,0,3,15,22,17,8,8,18,12,4,0,0,0,16,0,0,0,0,0,0,0,0,19,0,10,4,12,3,19,19,14,17,21,0,0,0,16,0,0,0,0,0,0,0,0,8,0,3,15,22,17,8,8,18,12,4,0,0,0,6,0,0,0,0,0,0,0,0,19,0,10,4,12,3,19,19,14,17,21,0,0,0,11])]] (by decide +kernel)
  have b2991 : Scope 2991 3001 :=
    certify 2991 [
      .solve (.binary 0) [(2971,[1421]),(997,[385,425,665])],
      .solve (.binary 4) [(2971,[691]),(997,[290,316,750])],
      .solve (.binary 0) [(2971,[428]),(73,[9,54,54,5,38,15,44,39,35,13,63,67,12,19,16,68,31,12,17,63,54,33,72,34,3,67,8,43,58,72,23,10,37,56,30,45,0,0,0,0,46])],
      .solve (.binary 1) [(2971,[919]),(499,[318,446,258,236,115,426])],
      .solve (.binary 0) [(2971,[1311]),(599,[417,154,171,230,406])],
      .solve (.binary 2) [(2971,[1386]),(107,[97,45,61,65,65,14,81,86,38,33,75,50,39,57,1,64,77,69,81,52,97,80,41,17,44,44,86,41])],
      .solve (.binary 0) [(2971,[2482]),(37,[10,34,32,23,19,6,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,13,34,36,4,11,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,19,7,27,3,36,0])],
      .solve (.binary 1) [(2971,[2075]),(1499,[827,1005])],
      .power 2999 0,
      .solve (.binary 3) [(2999,[2749])]] (by decide +kernel)
  exact (append (append (append (append b2751 (append b2761 b2771)) (append b2781 (append b2791 b2801))) (append (append b2811 (append b2821 b2831)) (append b2841 (append b2851 b2861)))) (append (append (append b2871 (append b2881 b2891)) (append b2901 (append b2911 b2921))) (append (append b2931 (append b2941 b2951)) (append (append b2961 b2971) (append b2981 b2991)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block3001 : Scope 3001 3251 := by
  have b3001 : Scope 3001 3011 :=
    certify 3001 [
      .power 3001 0,
      .solve (.binary 1) [(3001,[250])],
      .solve (.binary 0) [(3001,[1164]),(13,[7,6,7,12,5,9,0,0,0,1,0,0,0,3,10,3,7,4,2,0,0,0,0,0,0,0,4,9,4,5,1,7,0,0,0,6,0,0,0,4,9,4,5,1,7,0,0,0,8,0,0,0,9,4,9,8,12,6,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,1,12,1,11,10,5,0,0,0,3,0,0,0,6,7,6,1,8,4,0,0,0,9,0,0,0,8,5,8,10,2,1,0,0,0,0,0,0,0,8,5,8,10,2,1,0,0,0,1,0,0,0,5,8,5,3,11,12,0,0,0,4])],
      .solve (.binary 2) [(3001,[839])],
      .solve (.binary 0) [(3001,[1497]),(601,[55,301,356,351,59])],
      .solve (.binary 1) [(3001,[888]),(167,[20,105,90,117,49,92,120,75,150,40,87,62,53,135,77,24,14,32])],
      .solve (.binary 0) [(3001,[2468]),(97,[16,43,52,19,65,35,35,16,18,96,42,57,36,95,74,24,27,83,50,82,9,85,67,25,15,29,65,6,96,80,84])],
      .solve (.binary 6) [(3001,[138])],
      .solve (.binary 0) [(3001,[2681]),(59,[19,42,31,38,4,10,20,41,25,21,49,19,38,51,34,38,7,8,20,23,21,24,4,35,43,4,9,41,52,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27])],
      .solve (.binary 1) [(3001,[1973]),(43,[7,35,9,6,14,34,37,33,39,5,33,1,27,36,16,37,39,42,11,6,15,0,0,0,0,0,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,27,18,12,28,25,31,23,35,10,23,2,11,29,32,31,35,41,22,12,30,0,0,0,0,0,16])]] (by decide +kernel)
  have b3011 : Scope 3011 3021 :=
    certify 3011 [
      .power 3011 0,
      .solve (.binary 2) [(3011,[2760])],
      .solve (.binary 0) [(3011,[1350]),(131,[34,5,118,101,24,4,0,28,83,83,93,118,97,23,64,117,115,63,7,68,91,94,28])],
      .solve (.binary 1) [(3011,[377]),(137,[100,74,107,120,118,6,118,64,48,8,100,10,85,48,36,130,48,60,108,78,117,55])],
      .solve (.binary 0) [(3011,[2366]),(67,[61,61,61,46,65,9,36,12,64,7,29,20,38,58,8,49,9,18,19,28,21,3,1,17,51,8,56,59,61,45,54,39,0,0,0,0,0,0,0,0,0,0,0,0,12])],
      .solve (.binary 3) [(3011,[479])],
      .solve (.binary 0) [(3011,[443]),(431,[242,297,79,128,25,322,181])],
      .solve (.binary 1) [(3011,[2890]),(503,[360,183,278,107,443,262])],
      .power 3019 0,
      .solve (.binary 2) [(3019,[1761])]] (by decide +kernel)
  have b3021 : Scope 3021 3031 :=
    certify 3021 [
      .solve (.binary 0) [(3019,[757]),(53,[21,4,24,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,8,48,35])],
      .solve (.binary 1) [(3019,[2021]),(1511,[1051,1371])],
      .power 3023 0,
      .solve (.binary 4) [(3023,[2771])],
      .solve (.binary 0) [(3023,[1137]),(11,[5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3])],
      .solve (.binary 1) [(3023,[223]),(89,[3,17,26,12,66,77,20,61,33,57,8,81,19,1,85,64,81,28,19,16,5,74,39,9,17,43,45,82,1,78,66,23,77,72])],
      .solve (.binary 0) [(3023,[152]),(1009,[838,580,709])],
      .solve (.binary 2) [(3023,[1379]),(757,[112,196,443,94])],
      .solve (.binary 0) [(3023,[249]),(233,[117,229,149,86,36,226,210,187,166,74,42,68,221])],
      .solve (.binary 1) [(3023,[353]),(101,[89,74,26,23,72,27,67,57,58,94,45,86,79,70,3,83,16,15,100,27,81,51,84,79,95,11,87,19,45,30])]] (by decide +kernel)
  have b3031 : Scope 3031 3041 :=
    certify 3031 [
      .solve (.binary 0) [(3023,[952]),(433,[190,155,260,7,263,411,304])],
      .solve (.binary 3) [(3023,[2094]),(379,[246,202,316,136,228,187,77,170])],
      .solve (.binary 0) [(3023,[889]),(337,[42,140,285,220,112,176,175,209,325])],
      .solve (.binary 1) [(3023,[1853]),(41,[21,7,29,10,26,21,31,15,0,1,34,34,31,26,3,13,16,5,11,11,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,1,14,17,20,11,1,21,30,0,2,27,27,21,11,6,26,32,10,22,22,0,0,0,0,0,0,0,0,0,0,0,0,30])],
      .solve (.binary 0) [(3023,[1363]),(607,[281,45,531,373,547])],
      .solve (.binary 2) [(3023,[2459]),(23,[15,1,22,7,18,13,15,5,5,9,3,0,0,0,0,0,21,0,0,0,0,0,0,14,4,19,5,3,6,14,20,20,13,12,0,0,0,0,0,3,0,0,0,0,0,0,7,2,21,14,13,3,7,10,10,18,6,0,0,0,0,0,12,0,0,0,0,0,0,8,22,1,16,5,10,8,18,18,14,20,0,0,0,0,0,9,0,0,0,0,0,0,7,2,21,14,13,3,7,10,10,18,6,0,0,0,0,0,4,0,0,0,0,0,0,8,22,1,16,5,10,8,18,18,14,20,0,0,0,0,0,22])],
      .power 3037 0,
      .solve (.binary 1) [(3037,[253])],
      .solve (.binary 0) [(3037,[114]),(1013,[714,378,420])],
      .solve (.binary 5) [(3037,[874])]] (by decide +kernel)
  have b3041 : Scope 3041 3051 :=
    certify 3041 [
      .power 3041 0,
      .solve (.binary 1) [(3041,[1267])],
      .solve (.binary 0) [(3041,[400]),(179,[170,37,14,159,17,28,28,143,1,92,26,88,125,37,107,62,86])],
      .solve (.binary 2) [(3041,[453])],
      .solve (.binary 0) [(3041,[1381]),(29,[10,19,15,4,18,23,5,1,27,14,18,11,19,19,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,6,23,9,14,5,8,3,18,22,20,5,24,23,23,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,18,11,27,13,15,24,9,25,8,2,15,14,11,11,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,26,3,10,22,12,25,13,20,18,19,12,17,3,3,0,0,0,28])],
      .solve (.binary 1) [(3041,[1883]),(1523,[1476,501])],
      .solve (.binary 0) [(3041,[1764]),(277,[236,99,226,59,274,47,71,70,270,139,114])],
      .solve (.binary 3) [(3041,[1666])],
      .power 3049 0,
      .solve (.binary 1) [(3049,[254])]] (by decide +kernel)
  have b3051 : Scope 3051 3061 :=
    certify 3051 [
      .solve (.binary 0) [(3049,[829]),(113,[92,29,65,78,81,20,73,22,30,24,68,92,31,48,109,83,30,1,3,15,68,32,106,66,70,13,104])],
      .solve (.binary 2) [(3049,[2231])],
      .solve (.binary 0) [(3049,[28]),(71,[1,11,52,39,43,42,14,64,22,25,52,69,59,28,61,11,15,68,61,12,9,65,9,58,30,53,32,3,59,44,24,37,68,62,6,0,0,0,0,0,0,0,53])],
      .solve (.binary 1) [(3049,[1277]),(509,[54,257,380,43,447,83])],
      .solve (.binary 0) [(3049,[620]),(47,[6,40,31,9,31,1,6,39,6,1,27,36,32,22,18,2,27,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,33,15,18,15,2,12,31,12,2,7,25,17,44,36,4,7,45])],
      .solve (.binary 4) [(3049,[1137])],
      .solve (.binary 0) [(3049,[449]),(1019,[557,552,105])],
      .solve (.binary 1) [(3049,[1773]),(139,[14,133,130,8,86,67,93,99,24,104,71,1,100,78,11,45,64,134,125,20,23,13])],
      .solve (.binary 0) [(3049,[2281]),(19,[10,18,6,10,8,12,18,15,4,0,0,0,0,0,0,0,0,0,0,7,5,8,7,17,16,5,1,9,0,0,0,0,0,0,0,0,0,0,15,8,9,15,12,18,8,13,16,0,0,0,0,0,0,0,0,0,0,10,18,6,10,8,12,18,15,11,0,0,0,0,0,0,0,0,0,0,6,7,15,6,1,11,7,9,9,0,0,0,0,0,0,0,0,0,0,12,14,11,12,2,3,14,18,11,0,0,0,0,0,0,0,0,0,0,11,16,18,11,5,17,16,7,15,0,0,0,0,0,0,0,0,0,0,4,11,10,4,7,1,11,6,5,0,0,0,0,0,0,0,0,0,0,13,12,4,13,18,8,12,10,6])],
      .solve (.binary 2) [(3049,[1816]),(19,[15,4,12,1,15,16,16,8,6,12,14,10,18,2,15,8,3,13,12,15,9,15,16,16,4,18,11,1,2,15,8,3,13,12,14,10,18,2,9,14,2,5,6,0,15,11,11,5,9,1,17,4,11,16,6,7,5,5,5,10,5,7,13,3,15,11,9,1,17,4,11,16,6,7,5,9,10,8,15,4,6,8,9,6,5,11,16,6,7,5,9,1,17,4,11,15,7,10,10,8,5,2,6,3,10,18,2,15,8,3,13,12,14,10,6,14,13,11,10,4,3,0,9,0,0,0,0,0,0,0,0,0,0,6,13,1,8,6,14,14,7,10,12,14,10,18,2,15,8,3,13,12,5,0,7,9,6,6,1,12,16])]] (by decide +kernel)
  have b3061 : Scope 3061 3071 :=
    certify 3061 [
      .power 3061 0,
      .solve (.binary 1) [(3061,[255])],
      .solve (.binary 0) [(3061,[866]),(1021,[417,850,778])],
      .solve (.binary 3) [(3061,[1978])],
      .solve (.binary 0) [(3061,[2777]),(613,[440,246,372,188,405])],
      .solve (.binary 1) [(3061,[2277]),(73,[32,7,34,55,72,64,23,21,61,26,5,45,30,54,41,52,46,20,44,52,6,1,25,18,32,17,10,13,25,50,40,10,40,13,46,21,0,0,0,0,0,9])],
      .power 3067 0,
      .solve (.binary 2) [(3067,[1789])],
      .solve (.binary 0) [(3067,[711]),(31,[9,2,5,21,22,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,5,28,6,24,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,15,22,18,10,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,9,7,17,6,23])],
      .solve (.binary 1) [(3067,[557]),(307,[263,213,263,36,248,214,223,100,84,293])]] (by decide +kernel)
  have b3071 : Scope 3071 3081 :=
    certify 3071 [
      .solve (.binary 0) [(3067,[2733]),(83,[50,44,65,69,69,82,41,62,44,66,1,28,43,39,72,78,38,34,49,80,37,8,62,6,82,81,77,14,6,22,43,31,80,66,15,34,13])],
      .solve (.binary 10) [(3067,[1557])],
      .solve (.binary 0) [(3067,[1739]),(439,[303,361,153,345,206,184,94])],
      .solve (.binary 1) [(3067,[1389]),(29,[11,24,5,12,9,1,11,23,4,24,14,4,28,1,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,24,26,3,13,17,18,24,8,14,26,20,14,11,18,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,14,20,9,10,22,25,14,24,13,20,2,13,4,25,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,17,16,13,8,6,20,17,25,22,16,19,22,9,20,0,0,0,0,26])],
      .solve (.binary 0) [(3067,[2107]),(41,[12,5,3,14,35,36,6,33,5,27,22,38,15,10,3,21,35,4,24,35,0,0,0,0,0,0,0,0,0,0,0,0,0,39,0,0,0,0,0,0,0,24,10,6,28,29,31,12,25,10,13,3,35,30,20,6,1,29,8,7,29,0,0,0,0,0,0,0,0,0,0,0,0,0,7])],
      .solve (.binary 2) [(3067,[94]),(769,[588,677,507,456])],
      .solve (.binary 0) [(3067,[2156]),(181,[28,111,34,65,113,49,93,106,40,90,29,110,66,49,78,130,113])],
      .solve (.binary 1) [(3067,[1956]),(19,[16,17,17,12,0,2,3,10,7,0,0,0,0,0,0,0,0,0,0,15,10,10,16,0,9,4,7,3,0,0,0,0,0,0,0,0,0,0,5,16,16,18,0,3,14,15,1,0,0,0,0,0,0,0,0,0,0,16,17,17,12,0,2,3,10,14,0,0,0,0,0,0,0,0,0,0,2,14,14,11,0,5,17,6,15,0,0,0,0,0,0,0,0,0,0,4,9,9,3,0,10,15,12,18,0,0,0,0,0,0,0,0,0,0,10,13,13,17,0,6,9,11,18,0,0,0,0,0,0,0,0,0,0,14,3,3,1,0,16,5,4,6,0,0,0,0,0,0,0,0,0,0,17,5,5,8,0,14,2,13,18])],
      .power 3079 0,
      .solve (.binary 3) [(3079,[1796])]] (by decide +kernel)
  have b3081 : Scope 3081 3091 :=
    certify 3081 [
      .solve (.binary 0) [(3079,[1118]),(79,[21,59,26,0,37,62,41,75,51,64,34,46,61,62,53,49,46,70,18,8,54,11,5,78,64,73,40,21,52,51,64,2,11,14,32,13,6,35,12])],
      .solve (.binary 1) [(3079,[2550]),(67,[66,57,35,9,1,4,38,16,11,56,1,59,51,50,0,21,46,3,26,14,10,19,46,23,0,0,45,54,65,45,22,2,20,0,0,0,0,0,0,0,0,0,0,0,0,45])],
      .power 3083 0,
      .solve (.binary 2) [(3083,[2826])],
      .solve (.binary 0) [(3083,[2751]),(617,[393,15,170,570,445])],
      .solve (.binary 1) [(3083,[1731]),(1543,[532,391])],
      .solve (.binary 0) [(3083,[520]),(7,[3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])],
      .solve (.binary 4) [(3083,[439])],
      .power 3089 0,
      .solve (.binary 1) [(3089,[1287])]] (by decide +kernel)
  have b3091 : Scope 3091 3101 :=
    certify 3091 [
      .solve (.binary 0) [(3089,[1466]),(281,[68,1,32,29,231,88,242,268,235,184,128])],
      .solve (.binary 2) [(3089,[1371])],
      .solve (.binary 0) [(3089,[1609]),(1031,[643,226,511])],
      .solve (.binary 1) [(3089,[1382]),(13,[12,0,0,1,0,0,0,0,0,0,0,0,0,2,0,0,4,0,0,0,0,0,0,0,0,0,11,0,0,7,0,0,0,0,0,0,0,0,0,2,0,0,2,0,0,0,0,0,0,0,0,0,5,0,0,12,0,0,0,0,0,0,0,0,0,8,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,11,0,0,2,0,0,0,0,0,0,0,0,0,4,0,0,7,0,0,0,0,0,0,0,0,0,9,0,0,1,0,0,0,0,0,0,0,0,0,4,0,0,10,0,0,0,0,0,0,0,0,0,10,0,0,9,0,0,0,0,0,0,0,0,0,3,0,0,3])],
      .solve (.binary 0) [(3089,[1478]),(619,[302,429,459,141,265])],
      .solve (.binary 3) [(3089,[1950])],
      .solve (.binary 0) [(3089,[1704]),(163,[111,7,99,18,113,114,118,74,132,115,96,102,162,146,162,68,62,104,162])],
      .solve (.binary 1) [(3089,[964]),(1549,[1047,348])],
      .solve (.binary 0) [(3089,[2120]),(1033,[572,478,440])],
      .solve (.binary 2) [(3089,[273]),(31,[27,6,29,25,27,3,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,15,26,16,21,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,14,16,17,1,7,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,27,22,4,13,29,7])]] (by decide +kernel)
  have b3101 : Scope 3101 3111 :=
    certify 3101 [
      .solve (.binary 0) [(3089,[2165]),(443,[400,404,311,199,401,203,276])],
      .solve (.binary 1) [(3089,[1201]),(47,[40,32,27,12,27,25,44,2,0,20,16,11,32,16,37,1,3,19,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,17,7,24,7,3,41,4,0,40,32,22,17,32,27,2,6,38,11])],
      .solve (.binary 0) [(3089,[1042]),(107,[61,74,102,87,9,15,94,10,63,62,72,89,27,63,29,27,65,104,54,102,45,9,33,54,92,63,77,27,65])],
      .solve (.binary 5) [(3089,[1851])],
      .solve (.one 103) [(3089,[2852]),(97,[37,55,60,89,60,42,16,14,9,96,46,23,39,60,84,39,21,64,17,43,50,52,54,9,69,68,69,28,14,63,47,94])],
      .solve (.binary 1) [(3089,[1603]),(1553,[1042,223])],
      .solve (.binary 0) [(3089,[697]),(239,[165,192,154,57,145,227,45,56,220,171,74,210,53])],
      .solve (.binary 2) [(3089,[664]),(37,[12,3,2,6,3,31,16,17,13,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,24,16,11,24,26,17,25,30,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,35,18,12,36,18,1,22,28,4,24])],
      .power 3109 0,
      .solve (.binary 1) [(3109,[259])]] (by decide +kernel)
  have b3111 : Scope 3111 3121 :=
    certify 3111 [
      .solve (.binary 0) [(3109,[1001]),(61,[15,55,58,56,20,49,55,9,6,8,5,21,32,13,3,35,60,58,29,46,37,16,10,21,9,32,35,46,56,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])],
      .solve (.binary 3) [(3109,[833])],
      .solve (.binary 0) [(3109,[5]),(283,[40,18,194,243,75,265,216,38,43,266,128])],
      .solve (.binary 1) [(3109,[1156]),(173,[101,127,50,98,44,36,156,45,102,72,60,170,89,84,56,35,127,143])],
      .solve (.binary 0) [(3109,[1745]),(89,[70,31,29,1,5,53,57,65,28,41,5,9,40,15,49,70,48,43,51,38,85,25,2,59,26,72,36,3,78,64,87,68,45,6,61])],
      .solve (.binary 2) [(3109,[1464]),(41,[30,28,16,40,16,30,8,38,17,35,1,4,13,10,8,14,16,34,18,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,0,0,0,0,0,0,19,15,32,39,32,19,16,35,34,29,2,8,26,20,16,28,32,27,36,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30])],
      .solve (.binary 0) [(3109,[2182]),(1039,[235,233,269])],
      .solve (.binary 1) [(3109,[525]),(1559,[3,672])],
      .power 3119 0,
      .solve (.binary 4) [(3119,[2859])]] (by decide +kernel)
  have b3121 : Scope 3121 3131 :=
    certify 3121 [
      .power 3121 0,
      .solve (.binary 1) [(3121,[260])],
      .solve (.binary 0) [(3121,[519]),(347,[47,110,256,321,344,1,78,214,313])],
      .solve (.binary 2) [(3121,[2984])],
      .power 5 4,
      .solve (.binary 1) [(3121,[2034]),(521,[447,221,105,281,116,466])],
      .solve (.binary 0) [(3121,[1464]),(59,[38,14,11,2,9,28,30,56,48,24,10,33,56,17,46,39,12,24,6,52,55,47,3,41,12,27,4,48,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1])],
      .solve (.binary 3) [(3121,[866])],
      .solve (.binary 0) [(3121,[2061]),(149,[32,97,108,33,108,99,36,126,140,98,99,19,28,59,145,77,75,111,112,42,66])],
      .solve (.binary 1) [(3121,[1653]),(313,[78,220,54,210,196,12,278,10,180,106])]] (by decide +kernel)
  have b3131 : Scope 3131 3141 :=
    certify 3131 [
      .solve (.binary 0) [(3121,[2817]),(101,[24,64,28,46,44,37,36,27,26,39,17,59,86,65,39,36,42,91,69,25,25,50,58,18,68,1,60,51,62,69,39])],
      .solve (.binary 2) [(3121,[1118]),(29,[21,24,17,2,5,22,7,24,16,12,9,2,26,16,0,0,0,0,0,0,19,0,0,0,0,0,0,0,0,1,26,16,7,3,19,10,26,27,13,17,7,4,27,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,3,20,19,21,9,28,1,20,23,10,22,21,12,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,16,21,11,13,5,24,16,1,8,6,11,27,1,0,0,0,0,0,0,1])],
      .solve (.binary 0) [(3121,[1908]),(241,[86,104,203,4,87,82,151,45,191,160,139,208,183])],
      .solve (.binary 1) [(3121,[727]),(1567,[1418,1362])],
      .solve (.binary 0) [(3121,[749]),(19,[14,3,9,6,15,17,3,11,6,0,0,0,4,0,0,0,0,0,0,6,4,12,8,1,10,4,2,8,0,0,0,7,0,0,0,0,0,0,2,14,4,9,13,16,14,7,9,0,0,0,13,0,0,0,0,0,0,14,3,9,6,15,17,3,11,6,0,0,0,10,0,0,0,0,0,0,16,17,13,15,9,14,17,18,15,0,0,0,17,0,0,0,0,0,0,13,15,7,11,18,9,15,17,11,0,0,0,2,0,0,0,0,0,0,4,9,8,18,7,13,9,14,18,0,0,0,5,0,0,0,0,0,0,17,5,15,10,6,3,5,12,10,0,0,0,17,0,0,0,0,0,0,3,2,6,4,10,5,2,1,4,0,0,0,8])],
      .solve (.binary 6) [(3121,[562])],
      .power 3137 0,
      .solve (.binary 1) [(3137,[1307])],
      .solve (.binary 0) [(3137,[3023]),(73,[13,64,17,24,18,14,47,5,26,36,71,30,42,58,46,36,45,6,62,42,64,60,39,50,6,22,55,9,50,57,1,62,48,64,32,33,0,0,0,0,0,0,7])],
      .solve (.binary 2) [(3137,[315])]] (by decide +kernel)
  have b3141 : Scope 3141 3151 :=
    certify 3141 [
      .solve (.binary 0) [(3137,[2096]),(349,[29,123,319,51,52,288,33,123,307])],
      .solve (.binary 1) [(3137,[967]),(1571,[652,86])],
      .solve (.binary 0) [(3137,[2422]),(449,[224,200,87,8,276,348,217])],
      .solve (.binary 3) [(3137,[383])],
      .solve (.binary 0) [(3137,[1095]),(37,[36,3,5,10,11,36,36,36,29,22,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,24,3,6,14,29,29,29,10,28,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,18,30,23,29,31,31,31,26,21,23])],
      .solve (.binary 1) [(3137,[1838]),(13,[6,0,11,3,5,6,0,6,0,0,0,0,0,1,0,4,7,3,1,0,7,0,0,0,0,0,12,0,9,6,10,12,0,4,0,0,0,0,0,1,0,4,7,3,1,0,5,0,0,0,0,0,9,0,10,11,1,9,0,11,0,0,0,0,0,4,0,3,2,12,4,0,7,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,12,0,9,6,10,12,0,7,0,0,0,0,0,2,0,8,1,6,2,0,11,0,0,0,0,0,11,0,5,12,7,11,0,11,0,0,0,0,0,2,0,8,1,6,2,0,11,0,0,0,0,0,5,0,7,9,2,5,0,10,0,0,0,0,0,8,0,6,4,11,8,0,12])],
      .solve (.binary 0) [(3137,[353]),(1049,[288,170,772])],
      .solve (.binary 2) [(3137,[21]),(787,[558,514,721,394])],
      .solve (.binary 0) [(3137,[2627]),(67,[48,11,45,35,34,54,65,1,58,0,27,41,7,40,62,38,17,32,13,20,58,8,50,7,44,66,51,3,1,4,28,17,1,0,0,0,0,0,0,0,0,0,0,0,0,0,60])],
      .solve (.binary 1) [(3137,[3021]),(67,[20,23,5,8,14,8,31,30,21,40,55,19,63,62,61,59,59,7,63,40,46,11,42,40,24,37,0,64,3,17,10,5,24,43,48,38,58,18,31,5,57,20,27,13,41,52,30])]] (by decide +kernel)
  have b3151 : Scope 3151 3161 :=
    certify 3151 [
      .solve (.binary 0) [(3137,[2114]),(137,[6,47,31,91,85,2,3,7,15,69,25,93,17,86,11,24,49,27,122,21,42,78,134])],
      .solve (.binary 4) [(3137,[871])],
      .solve (.binary 0) [(3137,[1894]),(1051,[869,130,101])],
      .solve (.binary 1) [(3137,[2008]),(83,[11,58,81,36,79,35,26,0,67,49,59,12,55,18,45,53,76,46,19,10,6,16,24,49,13,49,71,0,19,5,45,71,38,81,75,2,16,31])],
      .solve (.binary 0) [(3137,[873]),(631,[399,519,501,249,230])],
      .solve (.binary 2) [(3137,[1986]),(263,[106,207,180,152,242,173,87,209,65,250,137,235])],
      .solve (.binary 0) [(3137,[1106]),(41,[38,27,13,22,36,28,26,9,38,0,38,16,0,35,12,30,21,13,30,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,0,0,0,0,0,35,13,26,3,31,15,11,18,35,0,35,32,0,29,24,19,1,26,19,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18])],
      .solve (.binary 1) [(3137,[1584]),(1579,[1128,999])],
      .solve (.binary 0) [(3137,[2135]),(1579,[100,1109]),(13,[10,7,9,4,8,5,0,0,7,0,0,0,0,6,12,8,5,10,3,0,0,12,0,0,0,0,7,1,5,8,3,10,0,0,10,0,0,0,0,6,12,8,5,10,3,0,0,7,0,0,0,0,2,4,7,6,12,1,0,0,7,0,0,0,0,11,9,6,7,1,12,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,7,1,5,8,3,10,0,0,12,0,0,0,0,12,11,3,10,7,6,0,0,9,0,0,0,0,1,2,10,3,6,7,0,0,5,0,0,0,0,12,11,3,10,7,6,0,0,12,0,0,0,0,4,8,1,12,11,2,0,0,10,0,0,0,0,9,5,12,1,2,11,0,0,7])],
      .solve (.binary 3) [(3137,[460]),(79,[43,42,25,47,39,31,57,68,41,67,51,45,73,5,8,27,21,51,20,31,2,26,14,29,9,27,70,6,63,12,33,73,24,16,23,44,4,3,71,59])]] (by decide +kernel)
  have b3161 : Scope 3161 3171 :=
    certify 3161 [
      .solve (.binary 0) [(3137,[931]),(109,[92,29,22,57,45,12,20,96,85,51,24,103,72,89,75,72,107,57,67,58,85,90,3,67,105,68,51,30,0])],
      .solve (.binary 1) [(3137,[117]),(31,[29,14,20,14,17,8,26,18,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,4,19,4,27,20,3,14,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,12,26,12,19,29,9,11,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,1,28,1,30,5,24,19,16])],
      .power 3163 0,
      .solve (.binary 2) [(3163,[1845])],
      .solve (.binary 0) [(3163,[2971]),(211,[87,19,86,83,52,67,161,193,92,43,60,98,5,26,57])],
      .solve (.binary 1) [(3163,[601]),(1583,[976,55])],
      .power 3167 0,
      .solve (.binary 5) [(3167,[2903])],
      .power 3169 0,
      .solve (.binary 1) [(3169,[264])]] (by decide +kernel)
  have b3171 : Scope 3171 3181 :=
    certify 3171 [
      .solve (.binary 0) [(3169,[1469]),(151,[109,76,97,14,148,47,90,125,60,118,95,82,139,44,79,25,15,119,21,125,64])],
      .solve (.binary 2) [(3169,[2792])],
      .solve (.binary 0) [(3169,[3095]),(167,[100,23,126,88,128,137,152,134,39,120,151,162,139,147,74,84,68,138,45])],
      .solve (.binary 1) [(3169,[1032]),(23,[8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8])],
      .solve (.binary 0) [(3169,[2548]),(127,[94,76,6,97,46,79,62,121,26,4,46,29,124,115,87,72,103,0,105,103,126,108,8,35,74])],
      .solve (.binary 3) [(3169,[413])],
      .solve (.binary 0) [(3169,[1090]),(353,[124,72,158,331,192,187,294,339,291])],
      .solve (.binary 1) [(3169,[2906]),(227,[28,49,39,219,118,117,191,20,109,18,187,100,147,104])],
      .solve (.binary 0) [(3169,[2957]),(17,[9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16])],
      .solve (.binary 2) [(3169,[2001]),(53,[35,51,35,33,14,25,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,49,17,13,28,50,13])]] (by decide +kernel)
  have b3181 : Scope 3181 3191 :=
    certify 3181 [
      .power 3181 0,
      .solve (.binary 1) [(3181,[265])],
      .solve (.binary 0) [(3181,[3046]),(1061,[674,245,588])],
      .solve (.binary 4) [(3181,[1249])],
      .solve (.binary 0) [(3181,[2131]),(7,[6,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,5])],
      .solve (.binary 1) [(3181,[1222]),(59,[3,40,12,7,9,34,29,14,33,41,47,40,47,39,37,14,26,34,16,30,11,14,10,22,29,16,14,15,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19])],
      .power 3187 0,
      .solve (.binary 2) [(3187,[1859])],
      .solve (.binary 0) [(3187,[1568]),(1063,[676,781,1047])],
      .solve (.binary 1) [(3187,[2867]),(29,[15,4,19,9,20,28,16,11,27,7,21,8,10,25,0,0,0,0,0,0,0,0,27,0,0,0,0,0,0,9,14,23,17,12,11,27,24,22,10,1,28,6,15,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,27,13,11,22,7,4,23,14,8,1,3,26,18,16,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,10,22,3,6,23,9,1,17,18,24,14,15,26,7,0,0,0,0,0,0,0,0,15])]] (by decide +kernel)
  have b3191 : Scope 3191 3201 :=
    certify 3191 [
      .power 3191 0,
      .solve (.binary 3) [(3191,[2925])],
      .solve (.binary 0) [(3191,[2519]),(103,[79,72,64,96,28,59,101,7,90,42,95,78,93,36,9,38,21,0,73,71,20,32,51,9,96,72,91,100,33,6,36])],
      .solve (.binary 1) [(3191,[2776]),(1597,[1086,660])],
      .solve (.binary 0) [(3191,[472]),(71,[40,32,51,55,70,63,19,14,20,31,3,34,19,34,55,12,44,11,0,22,6,9,1,21,10,49,55,64,34,38,24,19,54,67,7,0,0,0,0,0,0,0,0,0,9])],
      .solve (.binary 2) [(3191,[1319]),(47,[31,1,38,45,30,18,31,35,38,28,34,23,31,35,5,6,33,29,30,44,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,2,29,43,13,36,15,23,29,9,21,46,15,23,10,12,19,11,13,41,28])],
      .solve (.binary 0) [(3191,[781]),(139,[119,114,44,18,22,54,105,25,131,80,105,116,15,106,137,111,113,1,95,79,49,103,50])],
      .solve (.binary 1) [(3191,[2710]),(41,[39,21,6,9,25,9,11,30,32,6,26,9,1,31,4,22,5,36,26,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,0,37,1,12,18,9,18,22,19,23,12,11,18,2,21,8,3,10,31,11,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])],
      .solve (.binary 0) [(3191,[2639]),(457,[425,208,105,10,357,104,425])],
      .solve (.binary 7) [(3191,[768])]] (by decide +kernel)
  have b3201 : Scope 3201 3211 :=
    certify 3201 [
      .solve (.binary 0) [(3191,[1627]),(97,[22,19,88,28,84,10,92,33,17,10,41,36,63,26,18,46,36,1,94,82,44,80,31,96,67,21,13,69,50,37,46,15,46])],
      .solve (.binary 1) [(3191,[2321]),(1601,[251,534])],
      .power 3203 0,
      .solve (.binary 2) [(3203,[2936])],
      .solve (.binary 0) [(3203,[2835]),(641,[229,450,353,481,150])],
      .solve (.binary 1) [(3203,[2373]),(229,[209,194,85,71,167,36,176,170,9,169,35,70,154,20])],
      .solve (.binary 0) [(3203,[2921]),(1069,[622,759,118])],
      .solve (.binary 3) [(3203,[747])],
      .power 3209 0,
      .solve (.binary 1) [(3209,[1337])]] (by decide +kernel)
  have b3211 : Scope 3211 3221 :=
    certify 3211 [
      .solve (.binary 0) [(3209,[184]),(13,[10,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,7])],
      .solve (.binary 2) [(3209,[2582])],
      .solve (.binary 0) [(3209,[1838]),(17,[4,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14])],
      .solve (.binary 1) [(3209,[279]),(1607,[650,1159])],
      .solve (.binary 0) [(3209,[874]),(643,[154,375,332,470,493])],
      .solve (.binary 4) [(3209,[1984])],
      .power 3217 0,
      .solve (.binary 1) [(3217,[268])],
      .solve (.binary 0) [(3217,[1936]),(37,[24,28,1,24,10,30,21,27,3,17,4,33,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,8,7,6,18,20,31,24,25,32,5,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,20,6,33,23,32,15,14,18,28,24,13,32])],
      .solve (.binary 2) [(3217,[2554])]] (by decide +kernel)
  have b3221 : Scope 3221 3231 :=
    certify 3221 [
      .power 3221 0,
      .solve (.binary 1) [(3221,[1342])],
      .solve (.binary 0) [(3221,[59]),(293,[118,58,230,241,22,156,212,96,40,111,46])],
      .solve (.binary 3) [(3221,[301])],
      .solve (.binary 0) [(3221,[2221]),(43,[10,36,20,7,2,20,20,1,41,42,38,36,42,10,27,22,36,37,0,26,5,0,0,0,0,0,0,0,0,0,0,33,0,0,0,0,0,0,0,0,0,0,0,20,29,40,14,4,40,40,2,39,41,33,29,41,20,11,1,29,31,0,9,10,0,0,0,0,0,0,0,0,0,0,31])],
      .solve (.binary 1) [(3221,[2106]),(1613,[1060,316])],
      .solve (.binary 0) [(3221,[1358]),(461,[172,101,329,132,334,377,402])],
      .solve (.binary 2) [(3221,[877]),(269,[109,224,82,188,238,227,142,95,170,24,204,98])],
      .power 3229 0,
      .solve (.binary 1) [(3229,[269])]] (by decide +kernel)
  have b3231 : Scope 3231 3241 :=
    certify 3231 [
      .solve (.binary 0) [(3229,[934]),(359,[57,209,218,63,238,228,156,326,62])],
      .solve (.binary 5) [(3229,[3189])],
      .solve (.binary 0) [(3229,[3048]),(61,[47,21,45,52,42,47,51,14,35,26,9,23,25,49,20,33,21,10,57,51,41,37,9,52,26,51,16,52,7,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])],
      .solve (.binary 1) [(3229,[392]),(11,[5,4,8,1,2,0,0,4,0,0,0,6,7,3,10,9,0,0,9,0,0,0,2,6,1,7,3,0,0,8,0,0,0,5,4,8,1,2,0,0,10,0,0,0,9,5,10,4,8,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,7,0,0,0,7,10,9,8,5,0,0,2,0,0,0,4,1,2,3,6,0,0,1,0,0,0,5,4,8,1,2,0,0,0,0,0,0,7,10,9,8,5,0,0,9,0,0,0,6,7,3,10,9,0,0,10,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,5,0,0,0,8,2,4,6,1,0,0,6,0,0,0,3,9,7,5,10,0,0,6,0,0,0,1,3,6,9,7,0,0,9,0,0,0,8,2,4,6,1,0,0,6,0,0,0,10,8,5,2,4,0,0,2])],
      .solve (.binary 0) [(3229,[1396]),(647,[186,585,479,5,327])],
      .solve (.binary 2) [(3229,[1505]),(809,[645,735,504,280])],
      .solve (.binary 0) [(3229,[1687]),(83,[10,60,55,48,53,32,66,6,63,31,9,7,35,9,15,49,63,1,82,10,59,23,53,34,11,52,7,57,29,23,10,62,82,82,52,48,39,48,32])],
      .solve (.binary 1) [(3229,[856]),(1619,[587,1383])],
      .solve (.binary 0) [(3229,[1542]),(79,[30,21,1,20,56,76,45,24,42,32,15,52,29,25,52,68,13,23,54,31,51,74,77,35,30,11,66,76,34,20,17,8,70,28,54,68,22,5,29,0,32])],
      .solve (.binary 3) [(3229,[2364]),(79,[77,60,71,10,41,17,38,23,75,54,76,44,2,18,70,60,66,23,31,6,8,39,45,60,5,55,29,27,16,29,24,11,0,26,51,36,19,11,61,71,16])]] (by decide +kernel)
  have b3241 : Scope 3241 3251 :=
    certify 3241 [
      .solve (.binary 0) [(3229,[570]),(463,[355,250,399,168,103,432,293])],
      .solve (.binary 1) [(3229,[1497]),(1621,[860,1215])],
      .solve (.binary 0) [(3229,[1427]),(47,[16,2,0,11,0,35,32,10,23,16,44,16,24,23,39,36,16,41,27,25,40,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,4,0,22,0,23,17,20,46,32,41,32,1,46,31,25,32,35,7,3,33,43])],
      .solve (.binary 2) [(3229,[372]),(811,[239,59,640,449])],
      .solve (.binary 0) [(3229,[857]),(59,[43,1,36,58,56,36,38,12,14,20,40,25,5,3,36,42,15,16,14,17,10,29,0,5,23,25,58,42,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37])],
      .solve (.binary 1) [(3229,[1980]),(541,[535,32,96,455,217])],
      .solve (.binary 0) [(3229,[1348]),(191,[63,72,21,103,144,106,163,87,87,138,95,166,14,112,178,98,25])],
      .solve (.binary 4) [(3229,[2649]),(29,[1,11,26,23,7,15,27,9,18,16,17,5,10,22,0,0,0,0,0,0,0,0,0,0,28,0,0,0,0,18,24,4,8,10,9,22,17,5,27,16,3,6,19,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,25,14,12,24,1,27,8,22,15,23,19,9,18,28,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,20,17,27,25,24,10,18,6,12,1,21,13,26,5,0,0,0,0,0,0,0,0,0,0,28])],
      .solve (.binary 0) [(3229,[1051]),(29,[7,3,1,11,28,26,13,14,23,20,24,12,12,1,23,12,5,19,20,18,22,14,1,27,4,20,18,22,14,11,23,22,16,27,1,8,8,3,22,6,24,20,4,7,15,28,2,25,8,13,3,23,12,5,23,12,5,19,21,6,18,28,5,10,10,23,11,4,26,27,5,6,4,21,16,26,6,17,24,10,9,11,7,21,16,26,6,12,26,1,26,20,5,14,18,27,19,24,21,11,14,8,13,3,23,12,5,19,20,18,22,14]),(19,[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])],
      .solve (.binary 1) [(3229,[2390]),(29,[15,4,1,2,17,12,17,24,11,21,9,27,11,2,22,10,20,12,16,3,25,14,28,11,5,10,5,16,16,17,28,3,14,21,18,4,5,3,5,24,0,13,24,7,0,16,17,0,14,4,0,5,18,0,8,27,26,7,18,14,13,24,9,14,18,4,3,13,8,2,1,16,1,3,28,19,28,10,13,10,16,15,16,14,1,24,5,0,14,28,24,14,15,7,28,5,9,2,22,9,22,23,19,0,2,13,0,9,15,0,26,24]),(13,[12,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,2,7,0,0,0,0,0,0,0,0,0,0,0,8,3,0,0,0,0,0,0,0,0,0,0,0,6,7,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,12,5,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,11,9,0,0,0,0,0,0,0,0,0,0,0,12,2,0,0,0,0,0,0,0,0,0,0,0,4,3,0,0,0,0,0,0,0,0,0,0,0,3,7,0,0,0,0,0,0,0,0,0,0,0,12,4,0,0,0,0,0,0,0,0,0,0,0,4,12,0,0,0,0,0,0,0,0,0,0,0,11,9])]] (by decide +kernel)
  exact (append (append (append (append b3001 (append b3011 b3021)) (append b3031 (append b3041 b3051))) (append (append b3061 (append b3071 b3081)) (append b3091 (append b3101 b3111)))) (append (append (append b3121 (append b3131 b3141)) (append b3151 (append b3161 b3171))) (append (append b3181 (append b3191 b3201)) (append (append b3211 b3221) (append b3231 b3241)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block3251 : Scope 3251 3501 := by
  have b3251 : Scope 3251 3261 :=
    certify 3251 [
      .power 3251 0,
      .solve (.binary 2) [(3251,[2980])],
      .power 3253 0,
      .solve (.binary 1) [(3253,[271])],
      .solve (.binary 0) [(3253,[857]),(31,[26,13,20,0,9,0,27,0,24,15,26,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,17,19,0,7,0,21,0,29,22,3,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,20,26,0,21,0,1,0,25,4,9,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,12,28,0,25,0,13,0,15,21,24,28])],
      .solve (.binary 3) [(3253,[2121])],
      .power 3257 0,
      .solve (.binary 1) [(3257,[1357])],
      .power 3259 0,
      .solve (.binary 2) [(3259,[1901])]] (by decide +kernel)
  have b3261 : Scope 3261 3271 :=
    certify 3261 [
      .solve (.binary 0) [(3259,[2070]),(1087,[138,730,27])],
      .solve (.binary 1) [(3259,[1301]),(233,[15,166,115,138,26,221,21,103,18,227,47,202,166,199])],
      .solve (.binary 0) [(3259,[2980]),(251,[105,186,246,213,136,37,43,152,42,12,227,87,68])],
      .solve (.binary 6) [(3259,[3252])],
      .solve (.binary 0) [(3259,[1683]),(653,[620,652,27,1,244])],
      .solve (.binary 1) [(3259,[484]),(71,[41,69,15,10,5,50,54,68,30,2,52,13,56,43,4,61,40,44,30,54,59,26,7,10,35,21,54,38,5,9,55,2,23,18,55,0,0,0,0,0,0,0,0,0,0,21])],
      .solve (.binary 0) [(3259,[1331]),(11,[3,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,4])],
      .solve (.binary 2) [(3259,[3129]),(43,[6,8,39,23,1,17,24,34,17,4,23,26,21,16,31,26,26,36,31,40,31,0,0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,12,16,35,3,2,34,5,25,34,8,3,9,42,32,19,9,9,29,19,37,19,0,0,0,0,0,0,0,0,0,0,0,34])],
      .solve (.binary 0) [(3259,[1951]),(467,[53,216,130,358,251,269,379])],
      .solve (.binary 1) [(3259,[2922]),(109,[60,14,21,95,56,41,66,35,41,103,38,92,36,14,48,82,6,57,106,90,66,79,75,80,16,6,84,33,49,47])]] (by decide +kernel)
  have b3271 : Scope 3271 3281 :=
    certify 3271 [
      .power 3271 0,
      .solve (.binary 3) [(3271,[1908])],
      .solve (.binary 0) [(3271,[475]),(1091,[422,418,420])],
      .solve (.binary 1) [(3271,[851]),(1637,[589,66])],
      .solve (.binary 0) [(3271,[1936]),(131,[19,108,115,72,81,121,9,77,123,61,18,18,91,60,20,86,85,118,85,120,83,128,75,8,108])],
      .solve (.binary 2) [(3271,[2874]),(13,[10,7,10,10,8,0,0,0,0,0,0,0,0,5,10,5,5,3,0,0,0,0,0,0,0,0,6,12,6,6,4,0,0,0,0,0,0,0,0,11,9,11,11,6,0,0,0,0,0,0,0,0,5,10,5,5,10,0,0,0,0,0,0,0,0,6,12,6,6,5,0,0,0,0,0,0,0,0,10,7,10,10,10,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,7,1,7,7,10,0,0,0,0,0,0,0,0,10,7,10,10,9,0,0,0,0,0,0,0,0,12,11,12,12,11,0,0,0,0,0,0,0,0,9,5,9,9,2,0,0,0,0,0,0,0,0,10,7,10,10,12,0,0,0,0,0,0,0,0,12,11,12,12,0,0,0,0,0,0,0,0,0,7,1,7,7,9])],
      .solve (.binary 0) [(3271,[461]),(113,[96,8,58,48,94,15,111,79,86,75,49,22,22,98,77,20,96,112,102,76,43,14,86,27,75,12,10,82,76])],
      .solve (.binary 1) [(3271,[3178]),(149,[38,108,131,5,140,101,77,103,66,50,106,135,70,81,132,7,111,17,31,85,11,9])],
      .solve (.binary 0) [(3271,[3183]),(1093,[1041,653,816])],
      .solve (.binary 4) [(3271,[1082])]] (by decide +kernel)
  have b3281 : Scope 3281 3291 :=
    certify 3281 [
      .solve (.binary 0) [(3271,[164]),(193,[109,20,188,140,156,137,96,161,36,94,187,116,22,43,119,116,128])],
      .solve (.binary 1) [(3271,[2062]),(547,[438,458,181,342,3,455])],
      .solve (.binary 0) [(3271,[138]),(67,[39,16,61,43,28,22,62,42,31,1,19,50,26,22,20,20,42,54,9,42,21,32,55,23,47,5,66,7,25,17,33,20,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42])],
      .solve (.binary 2) [(3271,[842]),(821,[110,767,627,513])],
      .solve (.binary 0) [(3271,[3239]),(73,[47,32,33,35,35,45,13,65,51,33,0,31,14,3,60,55,68,55,66,71,32,30,72,61,15,65,15,41,71,30,60,23,61,69,58,66,0,0,0,0,0,0,0,0,36])],
      .solve (.binary 1) [(3271,[1025]),(53,[36,46,3,44,6,25,0,21,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,39,6,35,12,50,0,42,4])],
      .solve (.binary 0) [(3271,[1235]),(173,[163,118,10,166,90,137,72,47,25,148,36,7,107,118,68,15,94,4,86])],
      .solve (.binary 3) [(3271,[546]),(137,[92,0,112,135,22,10,15,66,65,80,17,1,89,114,134,133,87,63,37,77,105,20,136,55])],
      .solve (.binary 0) [(3271,[541]),(23,[16,3,22,19,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,9,20,11,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,7,5,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,11,4,16,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,8,5,20,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,7,13,6,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,12,19,7,13])],
      .solve (.binary 1) [(3271,[78]),(47,[7,42,26,7,28,16,37,0,3,26,21,4,7,42,38,0,5,29,41,33,21,17,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,37,5,14,9,32,27,0,6,5,42,8,14,37,29,0,10,11,35,19,42,34,18])]] (by decide +kernel)
  have b3291 : Scope 3291 3301 :=
    certify 3291 [
      .solve (.binary 0) [(3271,[1714]),(1097,[899,305,484])],
      .solve (.binary 2) [(3271,[1423]),(823,[729,776,329,675])],
      .solve (.binary 0) [(3271,[1521]),(89,[39,56,31,35,86,75,33,60,80,70,29,5,14,80,79,87,87,67,78,47,25,82,74,0,14,57,8,6,80,52,31,35,79,68,0,62,73])],
      .solve (.binary 1) [(3271,[2067]),(89,[19,88,8,42,43,22,85,62,1,51,46,55,10,35,73,22,26,36,79,37,24,8,62,65,3,24,1,52,81,13,28,35,24,34,56,80,88])],
      .solve (.binary 0) [(3271,[3060]),(659,[115,208,103,456,505])],
      .solve (.binary 5) [(3271,[3067])],
      .solve (.binary 0) [(3271,[2103]),(157,[123,12,139,100,116,147,45,116,141,53,76,119,77,100,79,110,25,112,76,63,21])],
      .solve (.binary 1) [(3271,[597]),(97,[11,90,63,68,38,35,89,40,81,12,17,53,18,73,78,96,61,23,48,49,7,83,84,81,54,47,63,74,43,70,47,6,1,78])],
      .power 3299 0,
      .solve (.binary 2) [(3299,[3024])]] (by decide +kernel)
  have b3301 : Scope 3301 3311 :=
    certify 3301 [
      .power 3301 0,
      .solve (.binary 1) [(3301,[275])],
      .solve (.binary 0) [(3301,[862]),(367,[246,78,232,155,343,291,202,165,343])],
      .solve (.binary 3) [(3301,[868])],
      .solve (.binary 0) [(3301,[2223]),(661,[381,413,455,386,433])],
      .solve (.binary 1) [(3301,[2847]),(29,[12,8,21,6,27,19,6,8,15,3,4,18,19,3,0,0,0,0,0,0,0,0,0,0,0,0,19,0,0,13,28,1,21,22,23,21,28,9,25,14,5,23,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,26,3,5,8,11,5,26,27,17,13,15,11,17,0,0,0,0,0,0,0,0,0,0,0,0,26,0,0,8,15,14,4,18,3,4,15,10,2,22,12,3,2,0,0,0,0,0,0,0,0,0,0,0,0,7])],
      .power 3307 0,
      .solve (.binary 2) [(3307,[1929])],
      .solve (.binary 0) [(3307,[1970]),(1103,[1033,450,373])],
      .solve (.binary 1) [(3307,[3099]),(331,[149,130,111,233,138,212,185,114,229,40])]] (by decide +kernel)
  have b3311 : Scope 3311 3321 :=
    certify 3311 [
      .solve (.binary 0) [(3307,[1065]),(43,[40,0,24,19,30,34,33,16,7,28,4,39,18,23,27,13,36,2,22,10,14,0,0,0,0,0,0,0,0,0,0,0,0,42,0,0,0,0,0,0,0,0,0,37,0,5,38,17,25,23,32,14,13,8,35,36,3,11,26,29,4,1,20,28,0,0,0,0,0,0,0,0,0,0,0,0,42])],
      .solve (.binary 4) [(3307,[1407])],
      .power 3313 0,
      .solve (.binary 1) [(3313,[276])],
      .solve (.binary 0) [(3313,[1997]),(17,[14,4,11,15,2,9,11,11,0,0,0,0,0,0,0,0,0,5,16,10,9,8,2,10,15,0,0,0,0,0,0,0,0,0,1,10,2,12,5,14,2,2,0,0,0,0,0,0,0,0,0,13,11,9,3,14,12,9,7,0,0,0,0,0,0,0,0,0,12,1,7,8,9,15,7,4,0,0,0,0,0,0,0,0,0,13,11,9,3,14,12,9,1,0,0,0,0,0,0,0,0,0,8,12,16,11,6,10,16,6,0,0,0,0,0,0,0,0,0,5,16,10,9,8,2,10,6,0,0,0,0,0,0,0,0,0,10,15,3,1,16,4,3,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16])],
      .solve (.binary 2) [(3313,[1506])],
      .solve (.binary 0) [(3313,[1375]),(107,[74,71,74,75,6,31,104,74,2,51,59,56,61,30,41,89,73,19,75,49,48,27,18,95,96,41,0,5,15,82,6])],
      .solve (.binary 1) [(3313,[1365]),(79,[53,74,19,78,0,18,48,75,11,16,18,9,62,0,37,2,1,14,30,54,74,4,8,19,25,74,4,9,25,56,43,24,76,9,47,77,11,19,31,0,0,10])],
      .power 3319 0,
      .solve (.binary 3) [(3319,[1936])]] (by decide +kernel)
  have b3321 : Scope 3321 3331 :=
    certify 3321 [
      .solve (.binary 0) [(3319,[2216]),(41,[32,5,29,29,37,6,33,32,24,30,13,39,3,11,16,37,22,32,12,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,0,23,10,17,17,33,12,25,23,7,19,26,37,6,22,32,33,3,23,24,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34])],
      .solve (.binary 1) [(3319,[2491]),(151,[140,48,112,85,20,48,117,42,17,98,129,116,69,150,39,134,20,122,38,134,38,100])],
      .power 3323 0,
      .solve (.binary 2) [(3323,[3046])],
      .solve (.one 137) [(3323,[1357]),(277,[205,233,21,12,5,255,61,193,113,232,66,147])],
      .solve (.binary 1) [(3323,[2282]),(1663,[1055,1101])],
      .solve (.binary 0) [(3323,[3208]),(1109,[93,447,721])],
      .solve (.binary 8) [(3323,[2229])],
      .power 3329 0,
      .solve (.binary 1) [(3329,[1387])]] (by decide +kernel)
  have b3331 : Scope 3331 3341 :=
    certify 3331 [
      .power 3331 0,
      .solve (.binary 2) [(3331,[1943])],
      .solve (.binary 0) [(3331,[1248]),(101,[44,7,86,16,69,59,93,12,37,10,8,33,1,88,22,12,63,29,33,82,45,97,17,77,24,43,86,15,95,34,96,29,81])],
      .solve (.binary 1) [(3331,[970]),(1667,[1176,589])],
      .solve (.binary 0) [(3331,[2989]),(29,[18,14,9,22,10,17,27,20,4,1,14,22,14,11,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,5,20,17,19,6,16,22,12,14,18,20,19,20,24,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,15,2,22,28,18,19,8,7,13,25,2,28,2,14,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,12,19,6,5,26,21,18,23,22,20,19,5,19,17,0,0,0,0,0,0,0,0,0,0,0,0,0,6])],
      .solve (.binary 3) [(3331,[1493])],
      .solve (.binary 0) [(3331,[1730]),(71,[32,3,22,54,28,58,13,54,26,32,54,34,12,55,60,10,17,68,56,11,26,5,13,6,26,65,58,17,51,16,60,19,49,5,63,0,0,0,0,0,0,0,0,0,0,0,66])],
      .solve (.binary 1) [(3331,[1446]),(1669,[1114,1279])],
      .solve (.binary 0) [(3331,[685]),(53,[9,34,22,25,16,31,12,6,41,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,15,44,50,32,9,24,12,29,15])],
      .solve (.binary 2) [(3331,[2234]),(167,[97,58,99,163,93,14,0,164,60,41,94,145,93,7,132,114,141,116,133,111])]] (by decide +kernel)
  have b3341 : Scope 3341 3351 :=
    certify 3341 [
      .solve (.binary 0) [(3331,[2508]),(257,[156,211,225,39,73,228,96,55,156,67,21,19,33])],
      .solve (.binary 1) [(3331,[1396]),(557,[443,63,532,448,302,51])],
      .power 3343 0,
      .solve (.binary 4) [(3343,[1950])],
      .solve (.binary 0) [(3343,[1080]),(223,[129,201,179,209,35,122,76,119,15,139,72,102,66,62,68])],
      .solve (.binary 1) [(3343,[478]),(239,[101,105,34,73,158,59,160,230,27,67,47,76,130,48])],
      .power 3347 0,
      .solve (.binary 2) [(3347,[3068])],
      .solve (.binary 0) [(3347,[3293]),(197,[125,59,102,6,107,173,112,133,115,105,21,52,87,156,63,73,12])],
      .solve (.binary 1) [(3347,[153]),(67,[33,64,20,1,50,31,38,1,61,50,17,42,23,29,1,10,36,54,55,52,50,60,41,47,51,18,13,52,63,25,16,21,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37])]] (by decide +kernel)
  have b3351 : Scope 3351 3361 :=
    certify 3351 [
      .solve (.binary 0) [(3347,[407]),(1117,[642,854,722])],
      .solve (.binary 3) [(3347,[79])],
      .solve (.binary 0) [(3347,[1907]),(479,[76,318,404,233,55,249,347])],
      .solve (.binary 1) [(3347,[2783]),(43,[39,29,16,35,24,17,15,18,17,4,15,26,12,14,8,22,34,27,42,11,24,0,0,0,0,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0,0,0,0,35,15,32,27,5,34,30,36,34,8,30,9,24,28,16,1,25,11,41,22,5,0,0,0,0,0,0,0,0,0,0,0,0,0,20])],
      .solve (.binary 0) [(3347,[2033]),(61,[31,50,43,6,27,50,33,40,10,38,7,24,57,33,47,4,18,10,33,48,47,11,34,12,23,50,43,56,31,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34])],
      .solve (.binary 2) [(3347,[540]),(839,[120,267,644,448])],
      .solve (.binary 0) [(3347,[449]),(373,[154,279,286,96,53,330,239,351,80])],
      .solve (.binary 1) [(3347,[778]),(73,[1,41,8,5,2,21,39,23,72,5,7,13,64,30,52,41,25,71,57,24,63,22,61,8,40,40,45,49,27,40,56,31,0,9,16,65,0,0,0,0,0,0,0,0,0,46])],
      .power 3359 0,
      .solve (.binary 5) [(3359,[3079])]] (by decide +kernel)
  have b3361 : Scope 3361 3371 :=
    certify 3361 [
      .power 3361 0,
      .solve (.binary 1) [(3361,[280])],
      .solve (.binary 0) [(3361,[67]),(59,[53,45,32,56,20,9,43,52,21,37,12,54,32,27,53,26,2,31,41,38,27,34,3,53,37,37,34,15,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53])],
      .solve (.binary 2) [(3361,[1395])],
      .solve (.binary 0) [(3361,[1745]),(673,[180,476,83,323,134])],
      .solve (.binary 1) [(3361,[3346]),(673,[380,205,638,593,126])],
      .solve (.binary 0) [(3361,[173]),(37,[14,8,29,1,25,9,3,27,13,30,35,29,1,4,11,11,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,27,10,8,15,35,24,31,30,18,21,10,8,32,14,14,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,11,26,6,2,17,18,14,4,32,25,26,6,24,29,29,36])],
      .solve (.binary 3) [(3361,[2139])],
      .solve (.binary 0) [(3361,[653]),(1123,[294,175,256])],
      .solve (.binary 1) [(3361,[365]),(337,[9,112,3,129,301,133,251,274,130,49])]] (by decide +kernel)
  have b3371 : Scope 3371 3381 :=
    certify 3371 [
      .power 3371 0,
      .solve (.binary 2) [(3371,[3090])],
      .power 3373 0,
      .solve (.binary 1) [(3373,[281])],
      .solve (.binary 0) [(3373,[2357]),(5,[3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4])],
      .solve (.binary 4) [(3373,[1106])],
      .solve (.binary 0) [(3373,[1784]),(307,[232,60,162,260,1,255,63,193,103,200,280])],
      .solve (.binary 1) [(3373,[1706]),(563,[377,492,343,315,402,139])],
      .solve (.binary 0) [(3373,[1220]),(109,[27,30,58,27,37,83,96,69,89,19,26,90,18,39,76,8,70,52,89,18,59,1,82,54,34,20,46,81,11,108,90])],
      .solve (.binary 2) [(3373,[2680]),(13,[8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,6])]] (by decide +kernel)
  have b3381 : Scope 3381 3391 :=
    certify 3381 [
      .solve (.binary 0) [(3373,[777]),(109,[107,31,44,94,47,73,20,26,68,69,73,71,88,65,68,77,76,43,33,104,56,54,66,46,54,60,74,94,20,77,32]),(7,[6,0,0,0,0,0,0,3,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,3,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,4,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,6,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,6,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,1,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5])],
      .solve (.binary 1) [(3373,[706]),(89,[75,71,15,88,16,67,20,26,50,70,14,67,83,46,42,13,82,60,18,22,77,41,66,5,77,30,15,24,33,77,14,80,42,25,21,14,7,68])],
      .solve (.binary 0) [(3373,[2003]),(199,[64,136,83,5,95,112,125,173,57,157,149,38,34,95,159,147,54])],
      .solve (.binary 3) [(3373,[1048]),(47,[14,14,42,36,24,5,42,34,26,32,18,35,8,44,21,2,28,6,14,23,9,46,6,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,28,37,25,1,10,37,21,5,17,36,23,16,41,42,4,9,12,28,46,18,45,12,0,11])],
      .solve (.binary 0) [(3373,[3316]),(677,[206,532,296,359,326])],
      .solve (.binary 1) [(3373,[401]),(1693,[666,1003])],
      .solve (.binary 0) [(3373,[2478]),(1129,[214,447,214])],
      .solve (.binary 2) [(3373,[1588]),(1129,[24,239,844])],
      .power 3389 0,
      .solve (.binary 1) [(3389,[1412])]] (by decide +kernel)
  have b3391 : Scope 3391 3401 :=
    certify 3391 [
      .power 3391 0,
      .solve (.binary 6) [(3391,[1978])],
      .solve (.binary 0) [(3391,[1941]),(29,[13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22])],
      .solve (.binary 1) [(3391,[539]),(1697,[986,850])],
      .solve (.binary 0) [(3391,[2653]),(97,[65,11,91,38,36,13,95,48,67,91,75,89,64,15,94,49,37,31,2,51,23,29,52,65,67,57,81,20,33,40,23,10,18,28,94])],
      .solve (.binary 2) [(3391,[1792]),(283,[163,241,125,145,76,173,190,226,183,101,210,138])],
      .solve (.binary 0) [(3391,[829]),(79,[46,67,12,21,36,55,74,31,68,17,26,27,62,56,33,73,44,40,9,31,10,31,42,42,45,8,41,16,15,39,53,63,71,71,28,47,24,63,51,0,0,0,49])],
      .solve (.binary 1) [(3391,[2834]),(1699,[1136,1522])],
      .solve (.binary 0) [(3391,[594]),(103,[83,35,73,42,91,11,29,53,31,87,71,56,53,83,63,88,67,86,0,30,94,32,40,20,15,30,90,43,40,8,95,61,56])],
      .solve (.binary 3) [(3391,[1210]),(103,[21,80,32,26,32,36,4,80,23,73,74,3,102,6,76,36,3,83,46,46,33,39,59,31,65,61,11,60,52,33,57,92,87])]] (by decide +kernel)
  have b3401 : Scope 3401 3411 :=
    certify 3401 [
      .solve (.binary 0) [(3391,[833]),(179,[144,48,89,178,71,5,40,7,41,98,15,129,54,60,93,12,35,127,176])],
      .solve (.binary 1) [(3391,[641]),(179,[11,162,134,47,26,70,63,9,173,110,109,48,79,53,109,133,8,170,154])],
      .solve (.binary 0) [(3391,[909]),(83,[9,66,81,30,65,24,21,80,8,78,81,69,46,4,21,14,64,34,78,10,82,1,58,55,38,3,19,0,72,77,25,77,61,19,5,33,12,28,21,26,26])],
      .solve (.binary 2) [(3391,[2321]),(37,[1,14,35,13,10,25,17,23,30,15,22,7,22,0,30,29,2,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,1,21,30,6,15,25,36,18,9,28,19,28,0,18,10,16,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,10,25,4,23,2,28,27,32,16,21,5,21,0,32,26,12,3])],
      .solve (.binary 0) [(3391,[2980]),(227,[119,165,151,198,197,17,176,140,209,31,109,118,216,120,151])],
      .solve (.binary 1) [(3391,[457]),(131,[54,97,129,122,77,99,19,74,8,102,73,46,14,25,52,18,44,119,3,30,94,7,8,34,2,44])],
      .power 3407 0,
      .solve (.binary 4) [(3407,[3123])],
      .solve (.binary 0) [(3407,[2877]),(487,[477,149,346,282,258,29,283])],
      .solve (.binary 1) [(3407,[1164]),(31,[11,13,19,23,22,16,28,15,26,26,7,20,27,28,12,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,17,1,11,24,9,8,22,3,3,2,19,21,8,30,0,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,20,3,2,10,27,24,4,9,9,6,26,1,24,28,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,12,8,26,6,10,2,21,24,24,16,28,13,2,23,0,25])]] (by decide +kernel)
  have b3411 : Scope 3411 3421 :=
    certify 3411 [
      .solve (.binary 0) [(3407,[3097]),(379,[332,255,115,65,161,64,234,297,237])],
      .solve (.binary 2) [(3407,[323]),(853,[233,148,206,281])],
      .power 3413 0,
      .solve (.binary 1) [(3413,[1422])],
      .solve (.binary 0) [(3413,[2557]),(683,[572,544,3,182,195])],
      .solve (.binary 3) [(3413,[2131])],
      .solve (.binary 0) [(3413,[571]),(67,[56,23,48,62,14,61,3,36,18,4,26,36,8,0,22,55,33,56,50,64,58,59,44,43,40,2,38,20,18,32,8,36,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11])],
      .solve (.binary 1) [(3413,[1890]),(1709,[796,1598])],
      .solve (.binary 0) [(3413,[390]),(263,[142,137,86,160,254,77,116,121,164,169,107,249,24])],
      .solve (.binary 2) [(3413,[3104]),(263,[245,226,152,125,119,93,249,231,208,16,139,240,10])]] (by decide +kernel)
  have b3421 : Scope 3421 3431 :=
    certify 3421 [
      .solve (.binary 0) [(3413,[749]),(311,[288,165,203,139,0,246,176,90,95,171,305])],
      .solve (.binary 1) [(3413,[1871]),(59,[39,38,54,1,48,31,2,2,46,24,57,29,23,22,57,26,30,52,51,57,56,15,34,43,34,46,10,37,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58])],
      .solve (.binary 0) [(3413,[1833]),(163,[142,144,8,13,97,108,56,132,63,124,145,83,161,136,147,26,150,105,96,112,121])],
      .solve (.binary 5) [(3413,[1703])],
      .solve (.binary 0) [(3413,[2088]),(137,[128,104,75,67,89,11,118,10,122,6,125,20,31,1,56,56,56,75,43,75,23,69,110,91,27])],
      .solve (.binary 1) [(3413,[1825]),(571,[242,150,266,80,188,261])],
      .solve (.binary 0) [(3413,[2086]),(149,[131,16,103,31,75,80,80,12,120,22,137,92,131,40,27,40,87,142,121,95,8,2,18])],
      .solve (.binary 2) [(3413,[2558]),(857,[484,655,250,766])],
      .solve (.binary 0) [(3413,[2507]),(127,[66,65,70,125,89,120,118,61,88,56,81,20,66,123,47,0,125,79,60,52,108,84,94,29,73,0,10])],
      .solve (.binary 1) [(3413,[2485]),(127,[28,41,115,123,32,112,25,76,63,17,107,5,61,19,120,110,43,15,23,112,0,64,10,76,0,63,26])]] (by decide +kernel)
  have b3431 : Scope 3431 3441 :=
    certify 3431 [
      .solve (.binary 0) [(3413,[1637]),(73,[21,14,68,49,53,50,4,55,64,23,3,54,15,13,57,20,66,15,17,12,19,53,47,65,46,14,6,14,67,69,59,41,16,24,47,33,0,0,0,0,0,0,0,0,0,0,65])],
      .solve (.binary 3) [(3413,[427]),(73,[59,38,24,48,41,19,44,39,52,63,67,62,18,46,68,20,63,31,7,44,66,55,47,57,44,10,15,9,47,16,35,54,32,13,60,69,71,4,65,16,41,64,18,37,72,2,69])],
      .power 3433 0,
      .solve (.binary 1) [(3433,[286])],
      .solve (.binary 0) [(3433,[1010]),(229,[41,190,146,226,10,147,9,190,103,168,41,199,68,131,64])],
      .solve (.binary 2) [(3433,[817])],
      .solve (.binary 0) [(3433,[289]),(491,[319,202,33,103,137,246,463])],
      .solve (.binary 1) [(3433,[1581]),(191,[76,104,45,7,190,71,53,22,52,61,49,53,164,28,184,48,174,49])],
      .solve (.binary 0) [(3433,[297]),(181,[126,80,112,151,14,127,101,109,56,72,79,16,87,37,120,114,70,31,134])],
      .solve (.binary 4) [(3433,[1710])]] (by decide +kernel)
  have b3441 : Scope 3441 3451 :=
    certify 3441 [
      .solve (.binary 0) [(3433,[67]),(37,[21,4,27,20,32,23,11,15,21,13,4,6,36,24,11,35,33,5,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,32,31,12,34,36,14,9,20,30,32,11,29,7,14,21,5,3,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,24,14,9,7,27,29,16,15,4,24,36,31,33,29,25,13,30,33])],
      .solve (.binary 1) [(3433,[319]),(1721,[1421,403])],
      .solve (.binary 0) [(3433,[1913]),(313,[279,102,40,110,146,131,95,11,214,193,195])],
      .solve (.binary 2) [(3433,[73]),(41,[7,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,18])],
      .solve (.binary 0) [(3433,[2863]),(53,[11,31,24,39,30,42,40,17,43,0,28,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,9,48,25,7,31,27,34,33,0,3,33])],
      .solve (.binary 1) [(3433,[2445]),(1723,[1086,1547])],
      .solve (.binary 0) [(3433,[105]),(383,[113,356,151,25,311,289,344,303,263])],
      .solve (.binary 3) [(3433,[550]),(431,[318,355,411,127,74,396,375,412])],
      .power 3449 0,
      .solve (.binary 1) [(3449,[1437])]] (by decide +kernel)
  have b3451 : Scope 3451 3461 :=
    certify 3451 [
      .solve (.binary 0) [(3449,[2872]),(29,[2,28,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,26,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,16,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,28,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,17,14])],
      .solve (.binary 2) [(3449,[479])],
      .solve (.binary 0) [(3449,[1763]),(1151,[1148,550,438])],
      .solve (.binary 1) [(3449,[2749]),(157,[66,135,11,89,28,134,133,7,72,140,46,117,7,29,89,2,90,151,140,149,38,115])],
      .solve (.binary 0) [(3449,[686]),(691,[690,215,77,137,452])],
      .solve (.binary 7) [(3449,[2368])],
      .power 3457 0,
      .solve (.binary 1) [(3457,[288])],
      .solve (.binary 0) [(3457,[1738]),(1153,[214,93,1084])],
      .solve (.binary 2) [(3457,[1116])]] (by decide +kernel)
  have b3461 : Scope 3461 3471 :=
    certify 3461 [
      .power 3461 0,
      .solve (.binary 1) [(3461,[1442])],
      .power 3463 0,
      .solve (.binary 3) [(3463,[2020])],
      .solve (.one 107) [(3463,[414]),(433,[222,299,36,304,93,258,13,289])],
      .solve (.binary 1) [(3463,[2502]),(1733,[678,833])],
      .power 3467 0,
      .solve (.binary 2) [(3467,[3178])],
      .power 3469 0,
      .solve (.binary 1) [(3469,[289])]] (by decide +kernel)
  have b3471 : Scope 3471 3481 :=
    certify 3471 [
      .solve (.binary 0) [(3469,[651]),(89,[19,63,52,60,34,33,47,35,6,1,71,54,33,67,29,22,69,81,71,47,26,25,64,37,57,23,49,71,18,49,16,9,38,85,16,16,17,44,6])],
      .solve (.binary 4) [(3469,[1491])],
      .solve (.binary 0) [(3469,[2657]),(151,[15,35,86,120,62,114,88,42,4,24,8,98,29,88,52,143,57,88,59,132,23,47,24])],
      .solve (.binary 1) [(3469,[2317]),(193,[103,140,55,59,157,33,183,89,190,25,103,73,10,92,7,2,143,126])],
      .solve (.binary 0) [(3469,[740]),(139,[15,94,19,118,25,112,128,19,106,132,128,24,136,57,93,116,76,105,64,117,107,126,126,65,81])],
      .solve (.binary 2) [(3469,[1696]),(79,[11,77,20,30,75,10,56,43,41,27,57,26,14,43,39,43,24,60,46,20,17,20,2,47,46,41,24,33,15,0,51,8,76,26,43,48,9,41,33,0,0,0,0,36])],
      .solve (.binary 0) [(3469,[1993]),(61,[14,55,42,52,2,10,2,3,59,54,54,0,12,55,19,11,53,16,26,38,26,47,45,45,21,38,42,59,3,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43])],
      .solve (.binary 1) [(3469,[46]),(47,[9,1,41,8,20,17,35,33,39,30,46,31,0,41,43,29,22,27,4,41,0,20,2,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,2,35,16,40,34,23,19,31,13,45,15,0,35,39,11,44,7,8,35,0,40,4,0,0,0,7])],
      .solve (.binary 0) [(3469,[423]),(71,[5,55,70,1,63,37,14,26,24,64,56,46,53,65,65,67,7,32,20,53,44,64,0,68,33,22,47,11,30,18,68,66,60,59,12,0,0,0,0,0,0,0,0,0,0,0,0,0,54])],
      .solve (.binary 3) [(3469,[2831]),(29,[9,6,3,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,18,9,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,20,10,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,6,3,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,14,7,2])]] (by decide +kernel)
  have b3481 : Scope 3481 3491 :=
    certify 3481 [
      .power 59 1,
      .solve (.binary 1) [(3469,[225]),(1741,[1673,825])],
      .solve (.binary 0) [(3469,[3086]),(43,[10,23,3,34,0,1,34,11,17,21,16,42,3,36,41,1,30,34,22,36,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,20,3,6,25,0,2,25,22,34,42,32,41,6,29,39,2,17,25,1,29,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24])],
      .solve (.binary 2) [(3469,[341]),(67,[39,3,1,13,9,30,48,60,2,10,0,52,52,44,42,0,53,43,51,60,18,59,24,0,12,45,54,24,47,36,1,64,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34])],
      .solve (.binary 0) [(3469,[3042]),(41,[17,35,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,34,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,5,12])],
      .solve (.binary 1) [(3469,[64]),(83,[12,34,70,22,10,24,17,39,34,48,45,63,69,33,19,58,29,27,5,43,81,35,79,18,21,64,28,12,74,9,54,21,73,43,73,12,35,68,6,79,7,62])],
      .solve (.binary 0) [(3469,[1576]),(317,[20,167,143,201,17,102,242,20,158,176,292])],
      .solve (.binary 5) [(3469,[2290])],
      .solve (.binary 0) [(3469,[2135]),(1163,[1007,745,981])],
      .solve (.binary 1) [(3469,[1154]),(349,[288,20,281,155,123,56,158,307,250,269])]] (by decide +kernel)
  have b3491 : Scope 3491 3501 :=
    certify 3491 [
      .power 3491 0,
      .solve (.binary 2) [(3491,[3200])],
      .solve (.binary 0) [(3491,[879]),(499,[125,281,303,415,209,274,197])],
      .solve (.binary 1) [(3491,[1778]),(1747,[1249,1541])],
      .solve (.binary 0) [(3491,[277]),(233,[30,2,24,84,107,212,220,174,91,144,94,26,54,46,1])],
      .solve (.binary 3) [(3491,[2623])],
      .solve (.binary 0) [(3491,[140]),(269,[137,258,137,110,10,48,191,6,150,49,217,135,166])],
      .solve (.binary 1) [(3491,[713]),(53,[28,3,6,34,14,34,43,46,42,29,12,34,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,6,12,15,28,15,33,39,31,5,24,15,14])],
      .power 3499 0,
      .solve (.binary 2) [(3499,[2041])]] (by decide +kernel)
  exact (append (append (append (append b3251 (append b3261 b3271)) (append b3281 (append b3291 b3301))) (append (append b3311 (append b3321 b3331)) (append b3341 (append b3351 b3361)))) (append (append (append b3371 (append b3381 b3391)) (append b3401 (append b3411 b3421))) (append (append b3431 (append b3441 b3451)) (append (append b3461 b3471) (append b3481 b3491)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block3501 : Scope 3501 3751 := by
  have b3501 : Scope 3501 3511 :=
    certify 3501 [
      .solve (.binary 0) [(3499,[1990]),(389,[309,365,99,40,92,191,247,158])],
      .solve (.binary 1) [(3499,[3307]),(103,[3,93,88,92,31,28,97,40,33,38,33,29,47,83,63,62,12,21,93,1,90,98,36,28,62,78,8,27,21,58,28,96,32,94])],
      .solve (.binary 0) [(3499,[165]),(113,[112,41,85,3,89,103,85,91,1,20,29,61,92,3,24,37,64,6,81,97,44,21,79,91,78,87,20,30,13,41,24])],
      .solve (.binary 4) [(3499,[2696])],
      .solve (.binary 0) [(3499,[2018]),(701,[219,13,542,127,639])],
      .solve (.binary 1) [(3499,[3304]),(1753,[666,1652])],
      .solve (.binary 0) [(3499,[475]),(167,[159,94,19,136,166,7,11,91,143,137,107,44,57,80,14,125,16,30,93,126,157])],
      .solve (.binary 2) [(3499,[2020]),(877,[855,515,379,252])],
      .solve (.binary 0) [(3499,[896]),(29,[16,2,9,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,6,27,13,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,26,1,8,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,2,9,14,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,24,21,23,15])],
      .solve (.binary 1) [(3499,[366]),(29,[7,11,20,8,11,26,6,17,24,10,9,11,7,15,28,2,25,8,13,3,23,12,5,19,20,18,22,14,1,19,8,23,11,1,28,2,25,8,13,3,23,12,5,19,20,18,22,14,1,27,4,21,16,26,6,17,24,10,13,9,6,3,26,23,12,5,19,20,18,22,14,1,27,4,21,16,26,6,17,24,10,9,11,7,15,28,2,3,19,4,11,5,4,21,16,26,6,17,24,10,9,11,7,15,28,2,25,8,13,3,23,12,5,19,20,18,19,1,9,7,20])]] (by decide +kernel)
  have b3511 : Scope 3511 3521 :=
    certify 3511 [
      .power 3511 0,
      .solve (.binary 3) [(3511,[2048])],
      .solve (.binary 0) [(3511,[715]),(1171,[847,936,223])],
      .solve (.binary 1) [(3511,[2620]),(251,[145,171,77,33,236,175,24,166,198,166,41,41,136,124])],
      .solve (.binary 0) [(3511,[2966]),(37,[17,11,30,29,29,34,14,30,21,30,35,36,9,3,33,36,19,11,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,14,18,10,10,13,1,18,20,18,21,29,35,24,5,29,4,14,0,0,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,29,32,26,26,19,10,32,15,32,25,31,17,18,13,31,3,29,0,0,3])],
      .solve (.binary 2) [(3511,[1965]),(293,[219,184,15,2,33,200,234,38,64,162,50,30])],
      .power 3517 0,
      .solve (.binary 1) [(3517,[293])],
      .solve (.binary 0) [(3517,[1541]),(23,[6,10,21,3,3,3,7,2,22,12,21,0,0,0,20,0,0,0,0,0,0,0,0,18,7,17,9,9,9,21,6,20,13,17,0,0,0,19,0,0,0,0,0,0,0,0,4,22,14,2,2,2,20,9,7,8,14,0,0,0,21,0,0,0,0,0,0,0,0,22,6,8,11,11,11,18,15,4,21,8,0,0,0,7,0,0,0,0,0,0,0,0,16,19,10,8,8,8,11,13,5,9,10,0,0,0,20,0,0,0,0,0,0,0,0,14,8,3,7,7,7,1,20,13,5,3,0,0,0,2,0,0,0,0,0,0,0,0,1,17,15,12,12,12,5,8,19,2,15,0,0,0,22])],
      .solve (.binary 6) [(3517,[848])]] (by decide +kernel)
  have b3521 : Scope 3521 3531 :=
    certify 3521 [
      .solve (.binary 0) [(3517,[2225]),(503,[4,331,285,254,136,118,326])],
      .solve (.binary 1) [(3517,[3179]),(587,[403,18,1,93,461,540])],
      .solve (.binary 0) [(3517,[2682]),(271,[250,10,175,57,227,151,68,14,155,135,257,102,175])],
      .solve (.binary 2) [(3517,[2237]),(881,[538,252,745,578])],
      .solve (.binary 0) [(3517,[2585]),(47,[25,41,15,38,31,35,33,4,40,34,38,11,38,6,24,2,33,27,34,34,40,4,12,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,35,30,29,15,23,19,8,33,21,29,22,29,12,1,4,19,7,21,21,33,8,24,0,0,0,0,24])],
      .solve (.binary 1) [(3517,[1930]),(43,[39,31,2,1,21,16,23,6,14,27,16,8,8,11,15,15,28,18,36,13,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,35,19,4,2,42,32,3,12,28,11,32,16,16,22,30,30,13,36,29,26,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34])],
      .power 3527 0,
      .solve (.binary 3) [(3527,[3233])],
      .power 3529 0,
      .solve (.binary 1) [(3529,[294])]] (by decide +kernel)
  have b3531 : Scope 3531 3541 :=
    certify 3531 [
      .solve (.binary 0) [(3529,[2675]),(107,[95,65,90,9,99,102,58,40,58,92,23,64,12,81,105,85,3,12,53,90,103,41,10,26,18,104,92,82,74,55,2,47,94])],
      .solve (.binary 2) [(3529,[70])],
      .power 3533 0,
      .solve (.binary 1) [(3533,[1472])],
      .solve (.binary 0) [(3533,[2494]),(101,[57,90,29,77,0,10,84,72,54,54,15,32,63,73,9,24,35,33,0,41,43,47,5,85,67,79,66,22,72,85,10,16,50,12,0])],
      .solve (.binary 4) [(3533,[806])],
      .solve (.binary 0) [(3533,[2720]),(131,[128,5,42,113,108,122,29,61,23,57,57,124,84,44,94,94,43,88,102,65,57,47,34,11,52,70,17])],
      .solve (.binary 1) [(3533,[264]),(61,[50,35,12,42,45,45,8,30,42,12,33,2,0,1,36,51,35,15,14,18,26,35,13,28,29,40,43,42,5,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31])],
      .power 3539 0,
      .solve (.binary 2) [(3539,[3244])]] (by decide +kernel)
  have b3541 : Scope 3541 3551 :=
    certify 3541 [
      .power 3541 0,
      .solve (.binary 1) [(3541,[295])],
      .solve (.binary 0) [(3541,[2754]),(1181,[579,557,1041])],
      .solve (.binary 3) [(3541,[810])],
      .solve (.binary 0) [(3541,[2093]),(709,[554,511,479,76,566])],
      .solve (.binary 1) [(3541,[285]),(197,[123,144,31,172,61,126,181,115,82,3,187,177,37,24,133,177,128,87])],
      .power 3547 0,
      .solve (.binary 2) [(3547,[2069])],
      .solve (.binary 0) [(3547,[1838]),(13,[9,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12])],
      .solve (.binary 1) [(3547,[1513]),(71,[64,28,1,53,10,33,39,10,28,41,37,20,54,48,51,60,66,41,12,8,19,25,16,41,5,33,41,39,45,3,42,18,44,56,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33])]] (by decide +kernel)
  have b3551 : Scope 3551 3561 :=
    certify 3551 [
      .solve (.binary 0) [(3547,[84]),(67,[58,57,44,15,26,26,46,58,65,0,25,29,27,18,14,27,39,1,12,55,56,20,12,31,3,36,51,33,43,64,49,56,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29])],
      .solve (.binary 5) [(3547,[3014])],
      .solve (.binary 0) [(3547,[1210]),(17,[13,10,15,16,0,0,0,0,0,0,0,0,0,0,0,0,0,4,7,2,1,4,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,10,16,0,0,0,0,0,0,0,0,0,0,0,0,5,13,11,14,0,0,0,0,0,0,0,0,0,0,0,0,0,2,12,1,9,9,0,0,0,0,0,0,0,0,0,0,0,0,10,9,5,11,12,0,0,0,0,0,0,0,0,0,0,0,0,3,1,10,5,8,0,0,0,0,0,0,0,0,0,0,0,0,1,6,9,13,8,0,0,0,0,0,0,0,0,0,0,0,0,1,6,9,13,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6])],
      .solve (.binary 1) [(3547,[177]),(1777,[1675,830])],
      .solve (.binary 0) [(3547,[2285]),(79,[67,50,3,72,39,13,25,31,63,56,15,12,15,6,23,77,11,54,56,45,0,27,47,47,33,4,74,25,54,78,40,32,56,57,72,66,10,29,4,0,0,0,0,0,2])],
      .solve (.binary 2) [(3547,[2775]),(127,[2,37,42,103,6,12,33,122,82,8,102,83,108,39,7,6,113,88,11,106,126,74,115,90,71,112,117,95])],
      .power 3557 0,
      .solve (.binary 1) [(3557,[1482])],
      .power 3559 0,
      .solve (.binary 3) [(3559,[2076])]] (by decide +kernel)
  have b3561 : Scope 3561 3571 :=
    certify 3561 [
      .solve (.binary 0) [(3559,[617]),(1187,[1168,320,547])],
      .solve (.binary 1) [(3559,[2649]),(137,[71,24,42,75,109,84,100,72,127,66,10,62,135,44,7,119,135,18,115,46,60,103,37,104,3,60])],
      .solve (.binary 0) [(3559,[2345]),(509,[11,247,19,74,447,385,169])],
      .solve (.binary 2) [(3559,[1549]),(11,[8,10,8,10,9,0,0,0,0,0,0,3,1,3,1,0,0,0,0,0,0,0,4,5,4,5,0,0,0,0,0,0,0,2,8,2,8,0,0,0,0,0,0,0,7,6,7,6,4,0,0,0,0,0,0,3,1,3,1,4,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,3,9,3,0,0,0,0,0,0,0,2,8,2,8,2,0,0,0,0,0,0,10,7,10,7,3,0,0,0,0,0,0,5,9,5,9,4,0,0,0,0,0,0,1,4,1,4,0,0,0,0,0,0,0,2,8,2,8,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,4,5,4,5,5,0,0,0,0,0,0,7,6,7,6,5,0,0,0,0,0,0,2,8,2,8,6,0,0,0,0,0,0,1,4,1,4,0,0,0,0,0,0,0,9,3,9,3,0,0,0,0,0,0,0,7,6,7,6,5,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1])],
      .solve (.binary 0) [(3559,[3097]),(31,[8,21,12,29,4,26,24,0,0,25,6,0,14,3,22,0,0,0,0,0,0,27,0,0,0,0,0,0,0,0,0,20,6,30,26,10,3,29,0,0,16,15,0,4,23,24,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,29,18,28,16,30,9,25,0,0,17,14,0,12,7,10,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,5,17,23,22,18,24,15,0,0,4,27,0,1,29,6,0,0,0,0,0,0,16])],
      .solve (.binary 1) [(3559,[2037]),(1783,[1261,86])],
      .solve (.binary 0) [(3559,[1507]),(41,[12,12,13,19,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,14,22,29,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,31,37,32,39])],
      .solve (.binary 4) [(3559,[1157])],
      .solve (.binary 0) [(3559,[770]),(83,[32,67,9,41,54,15,80,42,48,19,67,77,51,81,33,66,29,9,29,53,4,74,20,9,65,24,32,47,52,17,25,1,17,24,5,15,14,26,75,67,50,0,44])],
      .solve (.binary 1) [(3559,[2852]),(83,[52,27,11,20,51,55,18,70,53,22,18,16,48,59,60,17,55,28,57,14,64,21,37,74,1,44,36,78,44,46,49,6,31,5,27,18,62,76,31,9,16,72,22])]] (by decide +kernel)
  have b3571 : Scope 3571 3581 :=
    certify 3571 [
      .power 3571 0,
      .solve (.binary 2) [(3571,[2083])],
      .solve (.binary 0) [(3571,[2576]),(397,[127,240,302,170,117,232,259,274,75])],
      .solve (.binary 1) [(3571,[904]),(1787,[327,348])],
      .solve (.binary 0) [(3571,[3010]),(13,[6,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,2])],
      .solve (.binary 3) [(3571,[2682])],
      .solve (.binary 0) [(3571,[2208]),(73,[67,24,35,49,31,48,0,33,16,63,1,43,9,14,59,22,39,11,9,13,26,72,35,35,12,16,71,11,66,10,63,22,28,63,14,61,0,0,0,0,0,0,0,0,0,0,0,0,11])],
      .solve (.binary 1) [(3571,[2089]),(1789,[316,650])],
      .solve (.binary 0) [(3571,[2306]),(1193,[528,603,508])],
      .solve (.binary 2) [(3571,[2852]),(179,[5,115,176,114,175,39,165,46,9,173,168,40,143,147,12,107,54,135,21,161])]] (by decide +kernel)
  have b3581 : Scope 3581 3591 :=
    certify 3581 [
      .power 3581 0,
      .solve (.binary 1) [(3581,[1492])],
      .power 3583 0,
      .solve (.binary 9) [(3583,[2090])],
      .solve (.binary 0) [(3583,[2768]),(239,[59,173,96,18,70,59,47,143,14,85,215,223,44,199,131])],
      .solve (.binary 1) [(3583,[932]),(163,[7,89,96,93,42,145,98,63,151,51,135,84,18,7,68,44,3,128,94,119,4,126])],
      .solve (.binary 0) [(3583,[1165]),(211,[60,91,118,180,92,173,158,95,171,4,17,38,90,140,179,93,26])],
      .solve (.binary 2) [(3583,[344]),(23,[15,15,13,13,0,6,4,8,19,20,5,0,0,0,0,0,0,18,0,0,0,0,0,22,22,16,16,0,18,12,1,11,14,15,0,0,0,0,0,0,10,0,0,0,0,0,10,10,1,1,0,4,18,13,5,21,11,0,0,0,0,0,0,3,0,0,0,0,0,9,9,17,17,0,22,7,14,16,12,3,0,0,0,0,0,0,11,0,0,0,0,0,17,17,4,4,0,16,3,6,20,15,21,0,0,0,0,0,0,11,0,0,0,0,0,12,12,15,15,0,14,17,11,6,16,4,0,0,0,0,0,0,19,0,0,0,0,0,14,14,6,6,0,1,16,9,7,11,20,0,0,0,0,0,0,10])],
      .solve (.binary 0) [(3583,[2188]),(97,[58,31,34,88,8,30,73,28,79,3,67,17,14,18,52,20,71,48,69,15,56,70,73,88,83,59,19,38,95,36,33,54,21,35,44,1,48])],
      .solve (.binary 1) [(3583,[1331]),(359,[16,10,294,266,56,251,304,209,142,86])]] (by decide +kernel)
  have b3591 : Scope 3591 3601 :=
    certify 3591 [
      .solve (.one 97) [(3583,[992]),(359,[181,333,129,305,6,134,84,186,110,203])],
      .solve (.binary 3) [(3583,[1482]),(449,[390,123,171,316,206,110,201,237])],
      .power 3593 0,
      .solve (.binary 1) [(3593,[1497])],
      .solve (.binary 0) [(3593,[931]),(719,[165,474,34,308,357])],
      .solve (.binary 2) [(3593,[1163])],
      .solve (.binary 0) [(3593,[1569]),(109,[22,40,55,39,98,0,12,10,2,3,30,82,7,104,34,46,25,48,31,41,27,36,70,78,101,17,106,97,8,74,73,15,57])],
      .solve (.binary 1) [(3593,[785]),(257,[205,46,225,158,236,70,145,206,195,236,222,18,211,254])],
      .solve (.binary 0) [(3593,[3308]),(61,[26,11,54,5,22,48,30,43,52,50,52,42,43,23,45,51,23,10,54,47,35,29,50,2,3,4,11,1,3,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55])],
      .solve (.binary 4) [(3593,[2605])]] (by decide +kernel)
  have b3601 : Scope 3601 3611 :=
    certify 3601 [
      .solve (.binary 0) [(3593,[1201]),(277,[77,19,31,143,130,157,91,254,174,25,51,244,137])],
      .solve (.binary 1) [(3593,[931]),(1801,[1690,1002])],
      .solve (.binary 0) [(3593,[3379]),(1201,[551,1178,330])],
      .solve (.binary 2) [(3593,[2943]),(53,[38,3,18,39,2,33,27,5,10,13,21,20,46,0,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,6,36,25,4,13,1,10,20,26,42,40,39,0,35])],
      .solve (.binary 0) [(3593,[3330]),(103,[19,52,66,35,93,23,90,87,44,81,60,66,71,66,48,9,35,10,44,45,79,35,60,2,87,75,35,89,76,91,5,98,29,26,74])],
      .solve (.binary 1) [(3593,[280]),(601,[422,153,68,237,198,360])],
      .power 3607 0,
      .solve (.binary 3) [(3607,[2104])],
      .solve (.binary 0) [(3607,[3419]),(401,[95,15,311,143,138,36,242,307,46])],
      .solve (.binary 1) [(3607,[2745]),(19,[6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14])]] (by decide +kernel)
  have b3611 : Scope 3611 3621 :=
    certify 3611 [
      .solve (.binary 0) [(3607,[2118]),(157,[71,87,72,57,154,39,42,44,84,31,151,153,5,142,21,153,122,44,73,149,97,16,28])],
      .solve (.binary 2) [(3607,[689]),(43,[30,35,4,26,34,33,10,11,8,17,29,8,25,20,36,22,12,27,25,13,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,17,27,8,9,25,23,20,22,16,34,15,16,7,40,29,1,24,11,7,26,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42])],
      .power 3613 0,
      .solve (.binary 1) [(3613,[301])],
      .solve (.binary 0) [(3613,[2293]),(241,[25,214,44,50,69,199,175,115,84,39,2,183,126,97,35])],
      .solve (.binary 5) [(3613,[647])],
      .power 3617 0,
      .solve (.binary 1) [(3617,[1507])],
      .solve (.binary 0) [(3617,[295]),(47,[41,12,19,30,41,40,20,8,45,26,45,21,14,42,44,13,31,7,5,38,4,4,18,0,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,35,24,38,13,35,33,40,16,43,5,43,42,28,37,41,26,15,14,10,29,8,8,36,0,0,0,0,0,0,20])],
      .solve (.binary 2) [(3617,[1582])]] (by decide +kernel)
  have b3621 : Scope 3621 3631 :=
    certify 3621 [
      .solve (.binary 0) [(3617,[2209]),(71,[46,41,68,37,60,53,7,23,61,12,26,39,26,52,58,68,26,1,46,47,42,15,0,70,10,33,41,1,16,47,60,56,55,54,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60])],
      .solve (.binary 1) [(3617,[53]),(1811,[1205,679])],
      .power 3623 0,
      .solve (.binary 3) [(3623,[3321])],
      .solve (.binary 0) [(3623,[322]),(29,[1,12,3,4,13,24,8,10,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,7,9,12,10,14,24,1,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,11,10,23,24,22,17,14,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,12,3,4,13,24,8,10,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,28,7,19,11,27,9,4,25])],
      .solve (.binary 1) [(3623,[2699]),(37,[4,25,30,35,4,3,35,3,7,31,19,28,3,22,11,3,1,2,0,0,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,0,0,32,15,18,21,32,24,21,24,19,26,4,2,24,28,14,24,8,16,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,24,2,32,25,24,18,25,18,5,1,3,20,18,21,29,18,6,12,0,0,0,0,0,34])],
      .solve (.binary 0) [(3623,[842]),(31,[17,13,2,18,19,26,21,21,11,27,5,6,3,24,6,0,0,0,0,0,0,0,0,29,0,0,0,0,0,0,0,27,17,5,14,1,3,6,6,12,21,28,15,23,29,15,0,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,19,20,15,11,3,9,18,18,5,1,22,14,7,25,14,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,30,12,9,19,8,24,17,17,3,13,7,27,29,15,27,0,0,0,0,0,0,0,0,1])],
      .solve (.binary 2) [(3623,[1118]),(907,[147,751,75,765])],
      .solve (.binary 0) [(3623,[1585]),(191,[180,137,154,105,174,132,132,154,157,177,143,14,39,63,65,72,152,20,124])],
      .solve (.binary 1) [(3623,[729]),(11,[10,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10])]] (by decide +kernel)
  have b3631 : Scope 3631 3641 :=
    certify 3631 [
      .power 3631 0,
      .solve (.binary 4) [(3631,[2118])],
      .solve (.binary 0) [(3631,[3492]),(173,[138,57,166,101,126,157,75,8,88,43,130,117,90,158,50,28,103,26,170,152,29])],
      .solve (.binary 1) [(3631,[793]),(79,[71,19,31,10,73,10,26,6,60,24,69,71,30,60,12,2,58,3,66,10,8,70,55,69,25,70,6,38,39,62,35,72,37,74,57,38,27,34,6,0,0,0,0,0,0,17])],
      .solve (.binary 0) [(3631,[102]),(727,[455,483,22,519,165])],
      .solve (.binary 2) [(3631,[1921]),(101,[18,86,65,79,19,71,0,63,29,59,39,20,17,66,83,26,98,9,24,11,33,26,1,18,36,7,84,66,70,93,98,5,92,40,11,25])],
      .power 3637 0,
      .solve (.binary 1) [(3637,[303])],
      .solve (.binary 0) [(3637,[2750]),(1213,[343,399,58])],
      .solve (.binary 3) [(3637,[1533])]] (by decide +kernel)
  have b3641 : Scope 3641 3651 :=
    certify 3641 [
      .solve (.binary 0) [(3637,[2924]),(331,[124,95,326,249,79,183,14,292,313,272,201])],
      .solve (.binary 1) [(3637,[2480]),(607,[37,318,176,297,322,311])],
      .power 3643 0,
      .solve (.binary 2) [(3643,[2125])],
      .solve (.one 103) [(3643,[1716]),(911,[812,803,179,402])],
      .solve (.binary 1) [(3643,[2174]),(1823,[876,1275])],
      .solve (.binary 0) [(3643,[3050]),(521,[369,170,137,359,96,92,60])],
      .solve (.binary 6) [(3643,[2478])],
      .solve (.binary 0) [(3643,[2350]),(89,[64,22,49,7,42,27,6,8,75,48,75,24,33,37,10,44,44,44,51,4,11,35,12,74,11,69,46,48,57,25,67,79,58,45,52,79,82,27,26,66,0])],
      .solve (.binary 1) [(3643,[975]),(73,[60,32,65,16,12,54,16,11,57,68,30,63,30,22,1,7,0,43,38,8,39,6,55,60,44,37,16,38,12,2,11,60,11,31,13,51,0,0,0,0,0,0,0,0,0,0,0,0,0,19])]] (by decide +kernel)
  have b3651 : Scope 3651 3661 :=
    certify 3651 [
      .solve (.binary 0) [(3643,[100]),(1217,[1190,262,130])],
      .solve (.binary 2) [(3643,[687]),(83,[66,33,40,21,65,2,51,26,29,53,48,22,5,63,64,71,67,76,52,44,56,28,80,75,23,25,28,27,27,76,38,20,80,26,76,51,24,47,48,44,9,0,0,76])],
      .solve (.binary 0) [(3643,[939]),(281,[200,138,125,218,131,7,126,238,0,208,110,220,23])],
      .solve (.binary 1) [(3643,[2288]),(29,[11,10,27,11,16,15,7,6,26,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,1,23,4,19,16,21,18,20,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,14,3,27,5,21,4,20,19,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,10,27,11,16,15,7,6,26,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,4,5,16,18,6,26,14,22,25])],
      .solve (.binary 0) [(3643,[2263]),(43,[34,7,37,12,2,10,20,25,15,25,21,11,40,36,40,3,9,19,41,41,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,0,25,14,31,24,4,20,40,7,30,7,42,22,37,29,37,6,18,38,39,39,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7])],
      .solve (.binary 3) [(3643,[2300]),(457,[301,41,79,232,253,279,396,283])],
      .solve (.binary 0) [(3643,[1769]),(53,[1,15,7,30,10,10,39,27,4,24,29,46,39,4,26,44,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,30,14,7,20,20,25,1,8,48,5,39,25,8,52,24])],
      .solve (.binary 1) [(3643,[1486]),(59,[27,15,43,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,54,30,5])],
      .power 3659 0,
      .solve (.binary 2) [(3659,[3354])]] (by decide +kernel)
  have b3661 : Scope 3661 3671 :=
    certify 3661 [
      .solve (.binary 0) [(3659,[2398]),(523,[514,318,0,226,507,21,73])],
      .solve (.binary 1) [(3659,[1046]),(1831,[1391,77])],
      .solve (.binary 0) [(3659,[2451]),(37,[35,5,29,1,13,11,12,36,2,27,8,18,2,34,15,15,18,24,0,0,0,0,0,0,29,0,0,0,0,0,0,0,0,0,0,0,0,21,3,10,8,30,14,22,29,16,31,27,33,16,13,9,9,33,7,0,0,0,0,0,0,28,0,0,0,0,0,0,0,0,0,0,0,0,25,30,26,6,4,29,35,31,12,14,11,34,12,19,16,16,34,33,0,0,0,0,0,0,20])],
      .solve (.binary 4) [(3659,[2896])],
      .solve (.binary 0) [(3659,[3524]),(733,[515,226,640,269,231])],
      .solve (.binary 1) [(3659,[3647]),(47,[18,12,27,0,2,41,14,18,29,6,45,1,12,19,18,45,45,34,22,13,37,19,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,24,7,0,4,35,28,36,11,12,43,2,24,38,36,43,43,21,44,26,27,38,28,0,0,0,0,0,0,0,2])],
      .solve (.binary 0) [(3659,[3445]),(193,[33,153,9,7,152,88,59,20,130,169,87,63,16,156,36,176,149,152,134])],
      .solve (.binary 2) [(3659,[1205]),(131,[11,79,73,46,5,11,103,123,46,12,106,81,130,122,64,75,40,40,86,53,106,106,110,115,19,63,67,45])],
      .solve (.binary 0) [(3659,[1776]),(1223,[1040,894,1149])],
      .solve (.binary 1) [(3659,[2162]),(367,[19,53,325,260,102,207,92,137,32,280])]] (by decide +kernel)
  have b3671 : Scope 3671 3681 :=
    certify 3671 [
      .power 3671 0,
      .solve (.binary 3) [(3671,[3365])],
      .power 3673 0,
      .solve (.binary 1) [(3673,[306])],
      .solve (.binary 0) [(3673,[2836]),(5,[4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2])],
      .solve (.binary 2) [(3673,[905])],
      .power 3677 0,
      .solve (.binary 1) [(3677,[1532])],
      .solve (.binary 0) [(3677,[2620]),(283,[276,26,247,30,89,155,250,22,73,14,210,44,51])],
      .solve (.binary 5) [(3677,[1989])]] (by decide +kernel)
  have b3681 : Scope 3681 3691 :=
    certify 3681 [
      .solve (.binary 0) [(3677,[3439]),(409,[337,386,255,251,287,154,66,234,294])],
      .solve (.binary 1) [(3677,[1608]),(263,[154,171,118,211,191,70,105,127,140,88,229,28,153,186])],
      .solve (.binary 0) [(3677,[3062]),(127,[58,94,120,109,120,78,58,105,98,69,20,117,28,48,31,89,122,24,107,1,14,13,84,82,93,124,41,73,125])],
      .solve (.binary 2) [(3677,[2788]),(307,[132,237,125,22,245,305,64,15,161,160,162,19])],
      .solve (.binary 0) [(3677,[290]),(67,[40,18,28,41,9,11,13,48,24,44,55,6,40,62,8,11,24,54,25,10,45,21,19,55,37,30,17,52,31,57,9,63,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,52])],
      .solve (.binary 1) [(3677,[2567]),(97,[92,72,13,53,76,71,20,91,69,3,24,81,34,26,11,52,37,49,7,82,44,47,61,35,15,2,83,60,21,5,15,16,23,13,19,16,86,6])],
      .solve (.binary 0) [(3677,[675]),(1229,[807,627,412])],
      .solve (.binary 3) [(3677,[2795]),(461,[219,210,1,161,310,401,191,54])],
      .solve (.binary 0) [(3677,[1553]),(31,[27,23,5,19,11,10,26,5,29,1,15,1,0,8,17,0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,21,11,28,1,12,25,3,28,26,18,22,18,0,20,27,0,0,0,0,0,0,0,0,0,0,30,0,0,0,0,0,1,2,22,3,5,13,9,22,16,23,4,23,0,29,19,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,13,26,7,8,3,14,24,7,22,20,21,20,0,5,30,0,0,0,0,0,0,0,0,0,0,11])],
      .solve (.binary 1) [(3677,[2345]),(41,[19,36,39,8,5,9,6,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,1,25,23,40,31,7,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,11,29,7,30,13,36,34])]] (by decide +kernel)
  have b3691 : Scope 3691 3701 :=
    certify 3691 [
      .power 3691 0,
      .solve (.binary 2) [(3691,[2153])],
      .solve (.binary 0) [(3691,[55]),(1231,[528,164,601])],
      .solve (.binary 1) [(3691,[2929]),(1847,[693,1551])],
      .solve (.binary 0) [(3691,[271]),(739,[122,424,289,253,214])],
      .solve (.binary 4) [(3691,[2437])],
      .power 3697 0,
      .solve (.binary 1) [(3697,[308])],
      .solve (.binary 0) [(3697,[2097]),(137,[30,41,25,12,17,82,68,1,56,22,84,121,1,125,129,25,130,119,32,67,37,110,46,131,135,43,104])],
      .solve (.binary 2) [(3697,[2861])]] (by decide +kernel)
  have b3701 : Scope 3701 3711 :=
    certify 3701 [
      .power 3701 0,
      .solve (.binary 1) [(3701,[1542])],
      .solve (.binary 0) [(3701,[3696]),(23,[16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7])],
      .solve (.binary 3) [(3701,[2344])],
      .solve (.binary 0) [(3701,[1440]),(19,[7,3,15,16,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,11,17,8,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,8,2,11,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,13,8,6,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,1,5,18,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,14,13,5,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,17,9,2,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,4,1,15,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,3,15,16,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,4,1,15,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18])],
      .solve (.binary 1) [(3701,[2999]),(109,[60,100,88,99,95,91,27,12,18,48,5,92,70,24,27,10,7,35,34,70,31,2,52,27,0,0,82,92,63,53,4,101,2,44])],
      .solve (.binary 0) [(3701,[2893]),(337,[218,125,280,71,226,209,71,178,215,133,250])],
      .solve (.binary 2) [(3701,[1695]),(103,[80,86,53,102,77,41,87,36,68,75,33,50,45,47,63,34,38,56,65,52,40,100,28,82,31,5,33,40,88,13,59,99,27,91,69,81])],
      .power 3709 0,
      .solve (.binary 1) [(3709,[309])]] (by decide +kernel)
  have b3711 : Scope 3711 3721 :=
    certify 3711 [
      .solve (.binary 0) [(3709,[559]),(1237,[1074,663,457])],
      .solve (.binary 7) [(3709,[2180])],
      .solve (.binary 0) [(3709,[358]),(79,[35,19,11,7,12,70,74,64,77,17,51,38,0,20,42,40,76,6,10,59,18,16,35,26,47,32,38,30,29,52,60,55,16,41,21,75,71,51,35,0,0,0,0,0,0,0,37])],
      .solve (.binary 1) [(3709,[535]),(619,[307,565,159,358,381,303])],
      .solve (.binary 0) [(3709,[3005]),(743,[184,601,57,554,692])],
      .solve (.binary 2) [(3709,[1241]),(929,[882,27,840,535])],
      .solve (.binary 0) [(3709,[1618]),(59,[17,28,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,56,35,6])],
      .solve (.binary 1) [(3709,[3436]),(13,[8,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7])],
      .power 3719 0,
      .solve (.binary 3) [(3719,[3409])]] (by decide +kernel)
  have b3721 : Scope 3721 3731 :=
    certify 3721 [
      .power 61 1,
      .solve (.binary 1) [(3719,[3401]),(1861,[822,363])],
      .solve (.binary 0) [(3719,[1805]),(73,[10,37,49,39,5,12,30,60,40,60,72,24,4,17,24,55,72,46,54,45,4,37,62,56,2,3,67,62,22,55,7,63,12,1,51,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16])],
      .solve (.binary 2) [(3719,[191]),(19,[9,14,8,18,10,5,0,0,0,0,0,0,0,0,0,0,0,0,0,14,7,4,9,5,15,0,0,0,0,0,0,0,0,0,0,0,0,0,5,12,15,10,14,15,0,0,0,0,0,0,0,0,0,0,0,0,0,1,10,3,2,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,11,9,6,16,2,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,12,8,15,2,0,0,0,0,0,0,0,0,0,0,0,0,0,13,16,1,7,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,12,6,17,5,7,10,0,0,0,0,0,0,0,0,0,0,0,0,0,9,14,8,18,10,14,0,0,0,0,0,0,0,0,0,0,0,0,0,12,6,17,5,7,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17])],
      .solve (.binary 0) [(3719,[2096]),(149,[25,9,19,10,131,93,131,44,28,77,53,18,110,148,46,58,87,99,92,1,144,129,51,57,120])],
      .solve (.binary 1) [(3719,[779]),(23,[11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7])],
      .power 3727 0,
      .solve (.binary 4) [(3727,[2174])],
      .solve (.binary 0) [(3727,[3214]),(113,[61,23,12,19,36,46,112,75,36,1,23,47,79,4,38,6,17,71,72,13,82,65,71,100,36,47,0,0,32,30,90,95,49])],
      .solve (.binary 1) [(3727,[95]),(373,[74,287,234,131,157,134,156,181,129,91])]] (by decide +kernel)
  have b3731 : Scope 3731 3741 :=
    certify 3731 [
      .solve (.binary 0) [(3727,[3478]),(41,[32,12,0,20,1,11,19,5,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,14,0,37,8,6,29,40,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,31,0,38,6,25,32,30,24])],
      .solve (.binary 2) [(3727,[706]),(311,[238,202,111,288,59,131,199,153,255,8,52,52])],
      .power 3733 0,
      .solve (.binary 1) [(3733,[311])],
      .solve (.binary 0) [(3733,[2159]),(83,[54,76,75,60,72,44,29,7,69,44,55,24,38,66,29,23,77,50,3,26,30,58,25,41,8,43,66,9,23,31,38,6,12,51,61,52,10,47,47,3,67,0,0,0,36])],
      .solve (.binary 3) [(3733,[677])],
      .solve (.binary 0) [(3733,[2277]),(101,[66,47,55,36,10,18,11,38,40,32,92,15,48,32,50,88,60,5,88,62,59,27,69,95,7,57,65,19,63,17,89,41,8,53,52,96,65])],
      .solve (.binary 1) [(3733,[3534]),(89,[16,85,16,34,36,45,83,38,62,21,18,7,33,28,16,34,25,35,26,65,46,55,13,22,88,9,49,41,9,82,73,73,66,64,60,87,74,17,41,30,1,88])],
      .power 3739 0,
      .solve (.binary 2) [(3739,[2181])]] (by decide +kernel)
  have b3741 : Scope 3741 3751 :=
    certify 3741 [
      .solve (.binary 0) [(3739,[2185]),(43,[3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3])],
      .solve (.binary 1) [(3739,[1581]),(1871,[1868,665])],
      .solve (.binary 0) [(3739,[1960]),(197,[170,81,29,35,45,153,180,185,170,42,119,61,168,11,10,58,51,11,134])],
      .solve (.binary 5) [(3739,[2901])],
      .solve (.binary 0) [(3739,[3561]),(107,[19,104,51,9,100,66,90,76,32,64,71,20,14,104,70,16,5,0,69,25,12,44,11,27,84,29,81,25,43,103,85,63,56,73,4])],
      .solve (.binary 1) [(3739,[223]),(1873,[244,1327])],
      .solve (.binary 0) [(3739,[2860]),(1249,[1189,536,1137])],
      .solve (.binary 2) [(3739,[3329]),(937,[798,60,484,37])],
      .solve (.binary 0) [(3739,[3485]),(163,[150,22,85,55,58,99,140,29,147,5,134,153,23,31,37,93,92,104,113,42,157,28,125])],
      .solve (.binary 1) [(3739,[939]),(163,[76,72,9,157,59,145,135,30,9,117,158,69,134,73,37,82,95,80,143,73,83,42,153])]] (by decide +kernel)
  exact (append (append (append (append b3501 (append b3511 b3521)) (append b3531 (append b3541 b3551))) (append (append b3561 (append b3571 b3581)) (append b3591 (append b3601 b3611)))) (append (append (append b3621 (append b3631 b3641)) (append b3651 (append b3661 b3671))) (append (append b3681 (append b3691 b3701)) (append (append b3711 b3721) (append b3731 b3741)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block3751 : Scope 3751 4001 := by
  have b3751 : Scope 3751 3761 :=
    certify 3751 [
      .solve (.binary 0) [(3739,[3537]),(31,[24,21,8,28,1,2,8,0,4,14,17,28,9,30,20,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,29,6,20,8,18,5,20,0,10,4,27,8,7,13,19,0,0,0,0,0,0,0,0,0,0,0,0,24,0,0,0,25,18,29,24,23,15,29,0,30,12,19,24,21,8,26,0,0,0,0,0,0,0,0,0,0,0,0,24,0,0,0,15,17,5,2,20,9,5,0,18,1,30,2,25,11,28,0,0,0,0,0,0,0,0,0,0,0,0,2])],
      .solve (.binary 3) [(3739,[1410]),(67,[34,6,18,30,3,30,64,6,58,20,31,5,53,34,8,63,54,54,37,13,12,51,65,26,1,49,14,42,38,52,20,6,52,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27])],
      .solve (.binary 0) [(3739,[1027]),(139,[54,44,63,44,126,49,93,126,2,4,2,67,136,111,59,7,138,44,24,0,132,0,108,29,78,72,14])],
      .solve (.binary 1) [(3739,[1421]),(1877,[1666,837])],
      .solve (.binary 0) [(3739,[130]),(751,[711,102,5,279,254])],
      .solve (.binary 2) [(3739,[2315]),(313,[57,39,111,89,169,80,18,100,191,61,195,40])],
      .solve (.binary 0) [(3739,[794]),(313,[40,255,294,258,62,308,80,57,98,122,284,141]),(17,[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13])],
      .solve (.binary 1) [(3739,[391]),(1879,[280,201])],
      .solve (.binary 0) [(3739,[2432]),(179,[103,53,11,96,114,5,130,110,80,158,83,157,126,100,59,78,72,97,103,82])],
      .solve (.binary 4) [(3739,[3077]),(47,[30,10,18,32,11,28,20,35,12,29,22,29,41,43,13,10,12,13,25,14,6,24,21,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,20,36,17,22,9,40,23,24,11,44,11,35,39,26,20,24,26,3,28,12,1,42,0,0,0,0,0,0,0,0,0,41])]] (by decide +kernel)
  have b3761 : Scope 3761 3771 :=
    certify 3761 [
      .power 3761 0,
      .solve (.binary 1) [(3761,[1567])],
      .solve (.binary 0) [(3761,[2282]),(71,[1,62,1,47,56,17,37,62,23,21,66,8,38,57,7,60,6,35,59,54,50,13,21,56,20,12,33,22,33,68,67,39,60,54,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,44])],
      .solve (.binary 2) [(3761,[2870])],
      .solve (.binary 0) [(3761,[2703]),(251,[82,201,219,85,146,232,127,184,12,250,236,97,111,215,223])],
      .solve (.binary 1) [(3761,[13]),(269,[179,37,225,25,253,3,38,127,118,134,106,134,241,109])],
      .power 3767 0,
      .solve (.binary 3) [(3767,[3453])],
      .power 3769 0,
      .solve (.binary 1) [(3769,[314])]] (by decide +kernel)
  have b3771 : Scope 3771 3781 :=
    certify 3771 [
      .solve (.binary 0) [(3769,[2493]),(419,[171,81,142,332,105,35,338,272,409])],
      .solve (.binary 2) [(3769,[3223])],
      .solve (.binary 0) [(3769,[544]),(7,[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2])],
      .solve (.binary 1) [(3769,[1652]),(37,[23,24,1,36,8,10,12,9,2,17,2,14,4,15,34,11,31,26,0,0,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,0,0,36,7,8,29,27,6,22,35,16,25,16,1,32,9,13,14,26,23,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,27,33,6,31,11,23,35,17,12,28,12,10,24,16,19,29,1,8,0,0,0,0,0,0,0,0,0,33])],
      .solve (.binary 0) [(3769,[1220]),(151,[63,124,144,85,104,138,92,120,38,52,16,76,116,6,56,32,63,124,18,62,28,75,9,124,71])],
      .solve (.binary 6) [(3769,[637])],
      .solve (.binary 0) [(3769,[3310]),(1259,[665,751,975])],
      .solve (.binary 1) [(3769,[44]),(1889,[64,221])],
      .power 3779 0,
      .solve (.binary 2) [(3779,[3464])]] (by decide +kernel)
  have b3781 : Scope 3781 3791 :=
    certify 3781 [
      .solve (.binary 0) [(3779,[1321]),(199,[150,143,163,193,2,137,102,43,100,51,178,138,74,74,111,106,129,5,164])],
      .solve (.binary 1) [(3779,[1291]),(61,[53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50])],
      .solve (.binary 0) [(3779,[569]),(97,[91,75,24,85,55,82,70,48,13,41,7,61,45,42,52,48,33,26,11,51,22,88,89,64,93,31,58,87,88,43,47,28,48,24,75,13,9,44,74])],
      .solve (.binary 3) [(3779,[3343])],
      .solve (.binary 0) [(3779,[3433]),(757,[320,14,105,458,523])],
      .solve (.binary 1) [(3779,[275]),(631,[486,118,498,40,59,117])],
      .solve (.binary 0) [(3779,[2863]),(541,[247,41,151,522,187,11,374])],
      .solve (.binary 2) [(3779,[2472]),(947,[314,554,173,616])],
      .solve (.binary 0) [(3779,[929]),(421,[224,307,164,82,380,312,269,188,97])],
      .solve (.binary 1) [(3779,[2765]),(379,[356,65,62,336,188,355,307,286,254,338])]] (by decide +kernel)
  have b3791 : Scope 3791 3801 :=
    certify 3791 [
      .solve (.binary 0) [(3779,[2083]),(223,[29,150,144,72,132,133,46,177,171,169,137,187,88,153,119,138,68])],
      .solve (.binary 4) [(3779,[1703])],
      .power 3793 0,
      .solve (.binary 1) [(3793,[316])],
      .solve (.binary 0) [(3793,[2518]),(23,[9,3,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,18,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,15,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,18,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,11,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,13,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,15,0,5])],
      .solve (.binary 2) [(3793,[2656])],
      .power 3797 0,
      .solve (.binary 1) [(3797,[1582])],
      .solve (.binary 0) [(3797,[3559]),(131,[103,42,26,25,76,122,54,123,37,21,85,117,66,120,100,114,93,74,70,107,124,90,52,124,76,102,42,99,20])],
      .solve (.binary 3) [(3797,[1631])]] (by decide +kernel)
  have b3801 : Scope 3801 3811 :=
    certify 3801 [
      .solve (.binary 0) [(3797,[925]),(181,[33,48,80,128,77,118,54,133,99,74,77,21,149,164,86,110,45,139,44,80,3])],
      .solve (.binary 1) [(3797,[2140]),(1901,[720,1501])],
      .power 3803 0,
      .solve (.binary 2) [(3803,[3486])],
      .solve (.binary 0) [(3803,[2721]),(761,[139,658,241,137,302])],
      .solve (.binary 1) [(3803,[1330]),(173,[108,92,65,152,121,158,99,57,163,92,163,49,131,160,66,89,41,161,158,74,87,9])],
      .solve (.binary 0) [(3803,[1084]),(47,[5,35,24,18,4,32,33,32,39,29,31,34,8,20,18,46,40,20,5,4,9,33,26,0,0,0,0,0,0,0,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0,0,0,10,23,1,36,8,17,19,17,31,11,15,21,16,40,36,45,33,40,10,8,18,19,5,0,0,0,0,0,0,0,0,0,0,9])],
      .solve (.binary 5) [(3803,[2687])],
      .solve (.binary 0) [(3803,[3476]),(293,[1,162,131,190,126,62,129,107,254,82,203,111,195])],
      .solve (.binary 1) [(3803,[3509]),(127,[15,83,60,19,18,38,114,59,108,11,1,31,68,74,116,88,27,18,1,74,10,37,90,59,41,90,94,19,120,118])]] (by decide +kernel)
  have b3811 : Scope 3811 3821 :=
    certify 3811 [
      .solve (.binary 0) [(3803,[2500]),(103,[60,78,40,75,33,21,93,28,50,92,35,17,15,77,94,47,37,16,60,63,95,78,23,27,14,49,82,19,71,45,64,43,96,29,60,46,89])],
      .solve (.binary 2) [(3803,[1549]),(953,[257,314,184,288])],
      .solve (.binary 0) [(3803,[1723]),(41,[24,38,7,0,36,26,5,13,31,24,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,17,15,0,1,3,40,22,2,28,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,23,1,0,11,33,30,37,22,21,10])],
      .solve (.binary 1) [(3803,[2137]),(1907,[1446,662])],
      .solve (.binary 0) [(3803,[765]),(109,[77,54,94,39,38,8,90,2,93,39,11,28,102,50,21,7,100,67,52,3,100,99,16,20,107,105,55,86,1,94,76,29,76,24,67])],
      .solve (.binary 3) [(3803,[1909]),(53,[16,44,3,38,4,2,46,52,23,48,24,5,33,8,12,33,11,11,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,35,6,23,8,4,39,51,46,43,48,10,13,16,24,13,22,22,24])],
      .solve (.binary 0) [(3803,[3022]),(347,[278,139,327,61,97,123,146,62,126,37,103])],
      .solve (.binary 1) [(3803,[2510]),(83,[32,58,53,11,45,40,74,57,29,5,23,6,49,43,37,12,32,25,0,72,73,11,72,30,6,30,31,38,11,6,7,49,4,81,18,29,29,82,14,77,12,0,0,0,0,62])],
      .solve (.binary 0) [(3803,[1949]),(67,[41,42,48,12,4,2,35,44,12,49,43,51,20,64,51,46,46,64,49,20,55,50,64,8,30,65,2,62,49,58,57,21,57,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16])],
      .solve (.binary 2) [(3803,[768]),(191,[41,3,168,32,73,120,104,135,100,95,182,138,39,119,153,110,131,170,129,93])]] (by decide +kernel)
  have b3821 : Scope 3821 3831 :=
    certify 3821 [
      .power 3821 0,
      .solve (.binary 1) [(3821,[1592])],
      .power 3823 0,
      .solve (.binary 4) [(3823,[2230])],
      .solve (.binary 0) [(3823,[2162]),(17,[3,8,14,4,0,0,0,0,0,0,0,0,0,0,0,0,0,11,1,6,3,0,0,0,0,0,0,0,0,0,0,0,0,0,15,6,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,12,4,15,0,0,0,0,0,0,0,0,0,0,0,0,0,6,16,11,3,0,0,0,0,0,0,0,0,0,0,0,0,0,13,12,4,10,0,0,0,0,0,0,0,0,0,0,0,0,0,1,14,16,7,0,0,0,0,0,0,0,0,0,0,0,0,0,11,1,6,11,0,0,0,0,0,0,0,0,0,0,0,0,0,7,13,10,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15])],
      .solve (.binary 1) [(3823,[3002]),(1913,[1652,1395])],
      .solve (.binary 0) [(3823,[3504]),(89,[54,14,35,34,6,44,17,4,27,31,55,81,12,35,29,59,83,9,85,48,23,84,22,11,57,50,38,68,11,2,75,2,50,86,49,32,82,15,41,33,44,65,86])],
      .solve (.binary 2) [(3823,[3385]),(29,[22,20,11,6,13,17,1,10,8,26,25,24,9,18,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,8,2,4,18,10,22,3,1,24,20,17,14,27,25,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,25,28,27,20,24,18,13,14,17,19,6,22,1,2,0,22,0,0,0,0,0,0,0,0,0,0,0,0,0,22,20,11,6,13,17,1,10,8,26,25,24,9,18,0,21,0,0,0,0,0,0,0,0,0,0,0,0,0,3,8,16,14,11,1,12,4,9,22,10,27,21,13,0,18])],
      .solve (.binary 0) [(3823,[1311]),(547,[535,214,119,418,380,380,373])],
      .solve (.binary 1) [(3823,[2680]),(383,[338,80,360,352,350,366,338,142,380,103])]] (by decide +kernel)
  have b3831 : Scope 3831 3841 :=
    certify 3831 [
      .solve (.binary 0) [(3823,[1707]),(1277,[133,196,347])],
      .solve (.binary 3) [(3823,[1066]),(479,[447,166,240,130,422,246,8,303])],
      .power 3833 0,
      .solve (.binary 1) [(3833,[1597])],
      .solve (.binary 0) [(3833,[2774]),(59,[2,2,21,14,9,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,42,28,18,21])],
      .solve (.binary 2) [(3833,[1893])],
      .solve (.binary 0) [(3833,[236]),(1279,[341,995,528])],
      .solve (.binary 1) [(3833,[2657]),(101,[74,80,52,40,96,14,57,4,4,23,56,47,87,50,69,100,84,49,56,53,87,81,0,16,33,45,72,52,65,57,68,77,93,48,94,11,50,16])],
      .solve (.binary 0) [(3833,[2893]),(349,[293,154,96,166,163,273,140,141,207,158,179])],
      .solve (.binary 8) [(3833,[2207])]] (by decide +kernel)
  have b3841 : Scope 3841 3851 :=
    certify 3841 [
      .solve (.binary 0) [(3833,[473]),(167,[127,79,22,45,10,144,69,145,131,143,94,131,136,55,88,102,96,58,16,39,94,129,85])],
      .solve (.binary 1) [(3833,[3384]),(113,[52,17,74,9,63,71,61,34,52,76,78,64,29,87,102,11,62,79,77,41,85,54,39,97,47,56,0,3,9,63,79,30,34,97])],
      .solve (.binary 0) [(3833,[3016]),(61,[40,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,24])],
      .solve (.binary 2) [(3833,[3441]),(31,[16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16])],
      .solve (.binary 0) [(3833,[526]),(769,[635,399,696,677,408])],
      .solve (.binary 1) [(3833,[3071]),(641,[31,162,220,429,388,599])],
      .power 3847 0,
      .solve (.binary 3) [(3847,[2244])],
      .solve (.binary 0) [(3847,[1684]),(1283,[668,641,870])],
      .solve (.binary 1) [(3847,[3238]),(5,[2,0,0,0,0,3,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,4,0,0,0,0,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,3,0,0,0,0,2,0,0,0,0,0,0,0,0,0,1])]] (by decide +kernel)
  have b3851 : Scope 3851 3861 :=
    certify 3851 [
      .power 3851 0,
      .solve (.binary 2) [(3851,[3530])],
      .power 3853 0,
      .solve (.binary 1) [(3853,[321])],
      .solve (.binary 0) [(3853,[1027]),(257,[254,186,191,190,45,190,154,147,194,80,85,132,188,242,164])],
      .solve (.binary 4) [(3853,[2289])],
      .solve (.binary 0) [(3853,[1206]),(29,[9,27,24,26,15,28,9,2,5,9,20,13,1,28,0,0,28,0,0,0,0,0,0,0,0,0,0,0,0,27,23,14,20,16,26,27,6,15,27,2,10,3,26,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,1,3,22,19,21,16,1,26,7,1,28,24,13,16,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,9,27,24,26,15,28,9,2,5,9,20,13,1,28,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,21,5,27,22,6,17,21,24,2,21,8,11,12,17,0,0,2])],
      .solve (.binary 1) [(3853,[1043]),(643,[36,301,123,377,132,559])],
      .solve (.binary 0) [(3853,[714]),(227,[205,49,66,122,32,40,46,54,170,202,70,6,192,191,65,142,144])],
      .solve (.binary 2) [(3853,[2608]),(193,[33,91,97,44,93,159,85,23,53,113,173,184,77,160,109,61,2,89,12,88])]] (by decide +kernel)
  have b3861 : Scope 3861 3871 :=
    certify 3861 [
      .solve (.one 89) [(3853,[2962]),(193,[96,86,174,67,188,171,91,24,55,53,155,13,65,102,16,192,44,176,156,44])],
      .solve (.binary 1) [(3853,[904]),(1931,[1898,1193])],
      .power 3863 0,
      .solve (.binary 3) [(3863,[3541])],
      .solve (.binary 0) [(3863,[1789]),(773,[84,640,233,244,612])],
      .solve (.binary 1) [(3863,[1314]),(1933,[804,1561])],
      .solve (.binary 0) [(3863,[122]),(1289,[421,1054,726])],
      .solve (.binary 2) [(3863,[1908]),(967,[887,403,533,728])],
      .solve (.binary 0) [(3863,[1879]),(73,[52,52,39,3,20,41,23,69,4,8,49,59,54,16,56,64,21,59,72,2,19,46,38,13,47,60,19,0,41,50,37,11,29,19,25,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20])],
      .solve (.binary 1) [(3863,[1692]),(43,[36,36,14,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,30,26,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,41,11])]] (by decide +kernel)
  have b3871 : Scope 3871 3881 :=
    certify 3871 [
      .solve (.binary 0) [(3863,[3547]),(79,[36,13,18,47,19,38,2,43,59,38,19,46,71,58,12,57,57,62,57,16,68,48,73,59,50,22,18,38,61,12,27,37,29,25,55,35,24,47,6,0,0,0,0,0,0,0,0,0,13])],
      .solve (.binary 5) [(3863,[1325])],
      .solve (.binary 0) [(3863,[1789]),(1291,[849,596,645])],
      .solve (.binary 1) [(3863,[315]),(149,[141,134,91,82,133,16,0,146,39,129,22,74,99,146,148,76,32,103,113,39,123,18,88,70,52,111])],
      .solve (.binary 0) [(3863,[1968]),(31,[18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19])],
      .solve (.binary 2) [(3863,[1786]),(17,[1,10,13,6,5,5,0,0,0,0,0,0,0,0,0,0,0,15,14,8,5,7,0,0,0,0,0,0,0,0,0,0,0,0,5,16,14,13,8,9,0,0,0,0,0,0,0,0,0,0,0,10,15,11,9,16,8,0,0,0,0,0,0,0,0,0,0,0,2,3,9,12,10,11,0,0,0,0,0,0,0,0,0,0,0,10,15,11,9,16,1,0,0,0,0,0,0,0,0,0,0,0,6,9,10,2,13,11,0,0,0,0,0,0,0,0,0,0,0,15,14,8,5,7,15,0,0,0,0,0,0,0,0,0,0,0,8,12,2,14,6,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2])],
      .power 3877 0,
      .solve (.binary 1) [(3877,[323])],
      .solve (.binary 0) [(3877,[2718]),(431,[157,412,81,315,64,427,243,90,202])],
      .solve (.binary 3) [(3877,[683])]] (by decide +kernel)
  have b3881 : Scope 3881 3891 :=
    certify 3881 [
      .power 3881 0,
      .solve (.binary 1) [(3881,[1617])],
      .solve (.binary 0) [(3881,[2531]),(353,[236,115,237,162,225,117,286,29,194,340,188])],
      .solve (.binary 2) [(3881,[782])],
      .solve (.binary 0) [(3881,[1292]),(37,[2,19,20,20,20,29,27,28,7,20,13,36,3,7,30,12,32,16,0,0,0,0,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,16,4,12,12,12,10,31,2,19,12,30,29,24,19,18,22,34,17,0,0,0,0,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0,12,3,9,9,9,26,14,20,5,9,4,31,18,5,32,35,7,22,0,0,0,0,0,0,0,0,0,0,0,0,26])],
      .solve (.binary 1) [(3881,[2192]),(67,[33,11,42,40,64,41,26,6,1,28,3,64,21,42,1,19,40,9,4,21,10,58,63,64,17,28,43,44,32,62,29,6,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32])],
      .solve (.binary 0) [(3881,[3095]),(23,[15,11,13,15,3,8,16,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,20,9,21,18,2,4,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,11,13,15,3,8,16,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,9,19,6,15,17,11,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,20,9,21,18,2,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,2,17,9,11,14,5,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,17,18,19,13,4,8,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,9,19,6,15,17,11,15])],
      .solve (.binary 4) [(3881,[61])],
      .power 3889 0,
      .solve (.binary 1) [(3889,[324])]] (by decide +kernel)
  have b3891 : Scope 3891 3901 :=
    certify 3891 [
      .solve (.binary 0) [(3889,[2730]),(1297,[533,693,1155])],
      .solve (.binary 2) [(3889,[1096])],
      .solve (.binary 0) [(3889,[2849]),(229,[174,90,54,80,173,152,115,138,45,228,202,123,184,0,202,121,16])],
      .solve (.binary 1) [(3889,[2848]),(59,[53,37,6,12,57,23,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47,15,12,24,55,46,8])],
      .solve (.binary 0) [(3889,[2294]),(41,[20,8,17,28,3,21,10,16,38,14,26,27,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,23,13,19,24,4,39,5,17,30,3,11,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38,7,20,4,18,3,19,14,23,2,33,39,2])],
      .solve (.binary 3) [(3889,[1281])],
      .solve (.binary 0) [(3889,[303]),(433,[143,125,190,93,270,25,147,90,46])],
      .solve (.binary 1) [(3889,[2848]),(1949,[1804,1211])],
      .solve (.binary 0) [(3889,[3555]),(557,[278,538,510,57,415,37,554])],
      .solve (.binary 2) [(3889,[345]),(557,[84,237,187,178,300,26,42])]] (by decide +kernel)
  have b3901 : Scope 3901 3911 :=
    certify 3901 [
      .solve (.binary 0) [(3889,[2542]),(47,[9,10,18,12,28,6,27,21,26,42,26,33,7,38,15,41,37,27,8,15,44,0,9,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,18,20,36,24,9,12,7,42,5,37,5,19,14,29,30,35,27,7,16,30,41,0,18,0,0,0,0,0,0,0,0,0,0,0,0,27])],
      .solve (.binary 1) [(3889,[2595]),(1951,[681,1355])],
      .solve (.binary 0) [(3889,[812]),(1301,[705,731,324])],
      .solve (.binary 6) [(3889,[183])],
      .solve (.binary 0) [(3889,[1190]),(71,[58,11,29,70,41,2,40,36,24,65,51,13,41,51,28,33,8,44,15,29,55,54,19,32,27,59,18,52,0,57,34,29,29,33,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8])],
      .solve (.binary 1) [(3889,[2460]),(71,[2,63,6,69,29,0,35,45,43,28,36,21,44,21,19,25,20,59,56,17,42,34,58,70,39,17,5,34,13,28,17,50,55,32,51,59,24,23,25,21,29,13,45,52,38,66,10,51,40,62,18,35,1,69,4])],
      .power 3907 0,
      .solve (.binary 2) [(3907,[2279])],
      .solve (.binary 0) [(3907,[2586]),(1303,[24,459,398])],
      .solve (.binary 1) [(3907,[65]),(23,[22,0,1,15,8,1,10,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,6,21,2,6,14,15,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,0,1,15,8,1,10,14,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,0,5,6,17,5,4,1,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,6,21,2,6,14,15,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,19,9,14,19,6,13,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,12,19,4,12,5,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,0,5,6,17,5,4,1,9])]] (by decide +kernel)
  have b3911 : Scope 3911 3921 :=
    certify 3911 [
      .power 3911 0,
      .solve (.binary 3) [(3911,[3585])],
      .solve (.binary 0) [(3911,[3345]),(43,[8,23,18,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,12,15,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,9,22,27])],
      .solve (.binary 1) [(3911,[2078]),(103,[99,29,35,68,23,83,20,81,51,57,45,73,14,81,50,66,90,56,78,19,24,4,82,20,23,74,94,14,45,87,40,30,71,51,32,32,58,84])],
      .solve (.binary 0) [(3911,[753]),(29,[24,24,27,23,18,7,23,24,11,11,13,25,14,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,14,14,23,11,25,21,11,14,4,4,10,17,13,0,0,0,0,0,20,0,0,0,0,0,0,0,0,0,0,22,22,3,9,2,4,9,22,27,27,24,6,8,0,0,0,0,0,18,0,0,0,0,0,0,0,0,0,0,24,24,27,23,18,7,23,24,11,11,13,25,14,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,0,27,27,5,15,13,26,15,27,16,16,11,10,23,0,0,0,0,0,9])],
      .solve (.binary 2) [(3911,[742]),(29,[9,10,27,13,4,28,7,26,24,23,28,14,15,27,10,9,11,7,15,3,23,12,5,19,20,18,22,14,1,25,5,15,26,9,3,9,15,24,20,8,20,2,22,3,23,12,5,19,11,7,15,28,2,25,8,13,3,23,13,19,22,15,12,9,18,20,20,13,8,24,18,9,2,25,8,13,3,12,5,19,20,18,22,14,1,27,4,1,26,24,19,21,23,17,6,6,1,14,13,17,23,18,22,14,1,27,13,3,23,12,5,19,20,18,22,14,22,2,9,3,6,14,3,10,22,25,26,5,13,20,3,23,12,5,19])],
      .power 3917 0,
      .solve (.binary 1) [(3917,[1632])],
      .power 3919 0,
      .solve (.binary 4) [(3919,[2286])]] (by decide +kernel)
  have b3921 : Scope 3921 3931 :=
    certify 3921 [
      .solve (.binary 0) [(3919,[3551]),(1307,[619,217,88])],
      .solve (.binary 1) [(3919,[561]),(53,[51,48,21,48,24,45,38,46,49,30,4,35,19,35,10,1,22,32,33,42,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49,43,42,43,48,37,23,39,45,7,8,17,38,17,20,2,44,11,13,31,3])],
      .power 3923 0,
      .solve (.binary 2) [(3923,[3596])],
      .solve (.binary 0) [(3923,[3276]),(157,[73,85,134,48,31,22,142,106,51,96,156,0,12,54,128,2,90,142,99,68,106,17,106,5,93])],
      .solve (.binary 1) [(3923,[3256]),(151,[125,82,140,75,110,145,89,127,143,82,38,105,94,98,146,24,27,11,63,133,94,128,48,90,18,108])],
      .solve (.one 149) [(3923,[423]),(151,[44,142,67,56,32,26,22,91,43,124,0,49,37,4,85,128,56,118,142,49,4,126,83,26,91,126])],
      .solve (.binary 3) [(3923,[2999])],
      .power 3929 0,
      .solve (.binary 1) [(3929,[1637])]] (by decide +kernel)
  have b3931 : Scope 3931 3941 :=
    certify 3931 [
      .power 3931 0,
      .solve (.binary 2) [(3931,[2293])],
      .solve (.binary 0) [(3931,[892]),(23,[6,7,15,12,12,14,5,12,22,15,0,0,0,0,0,0,0,0,0,0,0,0,0,13,19,21,3,3,15,7,3,17,21,0,0,0,0,0,0,0,0,0,0,0,0,0,6,7,15,12,12,14,5,12,22,19,0,0,0,0,0,0,0,0,0,0,0,0,0,7,12,6,14,14,1,2,14,18,22,0,0,0,0,0,0,0,0,0,0,0,0,0,13,19,21,3,3,15,7,3,17,2,0,0,0,0,0,0,0,0,0,0,0,0,0,22,18,9,21,21,13,3,21,4,20,0,0,0,0,0,0,0,0,0,0,0,0,0,3,15,19,6,6,7,14,6,11,3,0,0,0,0,0,0,0,0,0,0,0,0,0,7,12,6,14,14,1,2,14,18,5])],
      .solve (.binary 1) [(3931,[603]),(281,[67,164,85,6,237,91,66,279,85,57,162,244,36,44])],
      .solve (.binary 0) [(3931,[3318]),(787,[338,293,417,133,759])],
      .solve (.binary 5) [(3931,[1122])],
      .solve (.binary 0) [(3931,[152]),(127,[111,55,102,66,73,12,63,121,80,91,37,94,38,71,93,6,23,96,91,55,94,20,40,78,58,8,77,21,93,101,86])],
      .solve (.binary 1) [(3931,[3805]),(179,[113,149,103,83,98,130,136,91,37,37,97,78,71,53,62,82,99,164,81,149,32,157])],
      .solve (.binary 0) [(3931,[755]),(101,[100,98,45,21,90,68,94,79,51,2,58,11,66,32,51,89,55,53,99,71,55,55,47,14,67,28,3,20,20,40,1,93,44,42,55,6,39,26,92])],
      .solve (.binary 2) [(3931,[1191]),(197,[135,44,132,78,81,83,108,117,132,110,148,104,159,86,32,93,146,189,107,106])]] (by decide +kernel)
  have b3941 : Scope 3941 3951 :=
    certify 3941 [
      .solve (.binary 0) [(3931,[2562]),(563,[496,372,184,526,170,180,343])],
      .solve (.binary 1) [(3931,[1419]),(73,[28,7,46,20,12,13,30,7,46,36,72,71,24,41,44,48,68,13,2,64,38,54,35,6,8,1,45,11,14,16,7,16,62,32,41,67,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3])],
      .power 3943 0,
      .solve (.binary 3) [(3943,[2300])],
      .solve (.binary 0) [(3943,[3276]),(263,[97,192,91,223,61,106,143,99,197,252,0,56,230,100,207])],
      .solve (.binary 1) [(3943,[2998]),(1973,[360,1311])],
      .power 3947 0,
      .solve (.binary 2) [(3947,[3618])],
      .solve (.binary 0) [(3947,[2764]),(359,[329,305,44,46,167,346,195,152,86,258,284])],
      .solve (.binary 1) [(3947,[302]),(79,[60,31,28,76,50,26,59,4,11,39,53,40,35,46,68,35,4,58,29,39,32,30,10,61,52,77,76,20,4,67,63,17,61,60,31,8,34,48,74,0,0,0,0,0,0,0,0,0,0,36])]] (by decide +kernel)
  have b3951 : Scope 3951 3961 :=
    certify 3951 [
      .solve (.binary 0) [(3947,[1409]),(439,[168,391,70,245,316,182,224,74,264])],
      .solve (.binary 4) [(3947,[2351])],
      .solve (.binary 0) [(3947,[488]),(67,[21,20,7,66,62,31,29,66,60,3,31,34,2,48,42,21,10,19,21,39,12,10,54,12,61,57,15,22,20,52,61,22,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43])],
      .solve (.binary 1) [(3947,[1634]),(659,[267,378,596,548,601,465])],
      .solve (.binary 0) [(3947,[1170]),(113,[53,92,27,73,75,41,10,31,80,86,33,58,31,8,3,44,107,87,75,13,23,106,73,23,9,43,42,1,71,28,43,60,41,27,100])],
      .solve (.binary 2) [(3947,[710]),(43,[13,15,42,29,9,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,34,35,17,29,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,35,4,37,2,11,34])],
      .solve (.binary 0) [(3947,[2796]),(1319,[949,1211,814])],
      .solve (.binary 1) [(3947,[2827]),(1979,[487,1094])],
      .solve (.binary 0) [(3947,[2029]),(107,[10,92,77,59,24,28,58,69,46,49,14,57,94,43,77,90,47,25,63,60,31,17,2,89,6,33,93,40,11,61,13,69,13,103,101,58,22])],
      .solve (.binary 3) [(3947,[1582]),(107,[73,15,53,53,50,43,95,35,73,34,0,49,98,83,23,54,86,30,44,24,41,15,65,91,49,102,70,85,34,101,55,11,34,43,71,58,55])]] (by decide +kernel)
  have b3961 : Scope 3961 3971 :=
    certify 3961 [
      .solve (.binary 0) [(3947,[2146]),(233,[118,176,111,123,49,127,156,125,67,13,120,0,220,59,134,77,222])],
      .solve (.binary 1) [(3947,[444]),(283,[257,263,109,18,270,245,155,189,150,259,132,96,268,122])],
      .solve (.binary 0) [(3947,[3945]),(1321,[905,169,700])],
      .solve (.binary 2) [(3947,[610]),(991,[66,152,69,365])],
      .solve (.binary 0) [(3947,[1578]),(61,[53,24,7,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,45,48,14,29])],
      .solve (.binary 1) [(3947,[2860]),(661,[186,268,473,309,487,304])],
      .power 3967 0,
      .solve (.binary 7) [(3967,[2314])],
      .solve (.one 101) [(3967,[3377]),(31,[27,17,0,18,16,30,2,27,8,15,1,29,4,23,16,30,2,27,8,15,1,29,4,23,16,30,2,27,8,15,1,25,21,23,3,11,9,13,5,21,20,22,18,26,10,11,9,13,5,21,20,22,18,26,10,11,9,13,5,21,20,22,22,9,10,24,20,22,18,26,10,11,9,13,5,21,20,22,18,26,10,11,9,13,5,21,20,22,18,26,10,11,9,4,20,21,14,8,15,1,29,4,23,16,30,2,27,8,15,1,29,4,23,16,30,2,27,8,15,1,29,4,23,16,29,14,27,28])],
      .solve (.binary 1) [(3967,[2936]),(397,[304,393,291,259,258,371,218,97,363,263])]] (by decide +kernel)
  have b3971 : Scope 3971 3981 :=
    certify 3971 [
      .solve (.binary 0) [(3967,[431]),(19,[6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10])],
      .solve (.binary 2) [(3967,[1606]),(331,[214,255,89,79,99,238,24,141,1,179,44,96])],
      .solve (.binary 0) [(3967,[884]),(137,[43,37,90,36,87,49,94,118,134,53,64,83,59,5,62,128,23,93,74,82,89,58,98,85,135,136,119,130,79])],
      .solve (.binary 1) [(3967,[2077]),(1987,[95,594])],
      .solve (.binary 0) [(3967,[1745]),(53,[50,4,29,16,26,12,29,50,1,52,2,2,37,10,26,40,43,4,48,41,43,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47,8,5,32,52,24,5,47,2,51,4,4,21,20,52,27,33,8,43,29,33,20])],
      .solve (.binary 3) [(3967,[2787]),(71,[24,67,61,42,42,61,60,7,31,49,40,39,19,64,33,64,14,45,1,19,52,17,44,33,2,3,62,5,28,52,45,17,30,18,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34])],
      .solve (.binary 0) [(3967,[3770]),(97,[73,2,69,80,43,27,89,60,90,60,72,71,66,77,56,23,87,24,13,54,70,64,8,94,25,74,71,52,44,77,47,66,52,12,88,39,94,68,25,11,22])],
      .solve (.binary 1) [(3967,[3354]),(97,[73,59,33,52,95,78,92,4,6,19,92,25,93,40,45,54,47,0,77,44,46,40,72,30,80,4,41,41,1,69,6,13,88,62,11,29,66,37,68,52,55])],
      .solve (.binary 0) [(3967,[2395]),(173,[33,164,93,47,19,12,89,0,161,124,130,27,5,127,56,87,157,118,13,15,135,51,138])],
      .solve (.binary 2) [(3967,[3450]),(199,[12,104,177,62,49,80,123,103,185,137,41,42,129,169,72,39,137,124,39,93])]] (by decide +kernel)
  have b3981 : Scope 3981 3991 :=
    certify 3981 [
      .solve (.binary 0) [(3967,[1004]),(1327,[1291,1096,869])],
      .solve (.binary 1) [(3967,[3037]),(181,[89,109,126,73,78,71,167,103,16,152,105,87,177,80,139,161,60,116,166,33,46,59])],
      .solve (.binary 0) [(3967,[2912]),(569,[413,428,344,322,226,450,420])],
      .solve (.binary 4) [(3967,[3463]),(569,[285,431,405,459,142,453,304])],
      .solve (.binary 0) [(3967,[3512]),(797,[357,539,587,240,191])],
      .solve (.binary 1) [(3967,[684]),(1993,[693,1906])],
      .solve (.binary 0) [(3967,[2781]),(443,[30,361,133,433,66,190,240,257,277])],
      .solve (.binary 2) [(3967,[2156]),(997,[150,266,531,201])],
      .power 3989 0,
      .solve (.binary 1) [(3989,[1662])]] (by decide +kernel)
  have b3991 : Scope 3991 4001 :=
    certify 3991 [
      .solve (.binary 0) [(3989,[2224]),(307,[232,260,128,286,211,250,65,289,162,58,157,271,296])],
      .solve (.binary 3) [(3989,[3662])],
      .solve (.binary 0) [(3989,[1579]),(11,[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6])],
      .solve (.binary 1) [(3989,[1295]),(1997,[1796,782])],
      .solve (.binary 0) [(3989,[2035]),(47,[8,16,11,25,26,6,28,43,18,44,28,45,1,33,35,46,30,3,21,1,0,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41,0,0,0,0,0,0,0,0,0,16,32,22,3,5,12,9,39,36,41,9,43,2,19,23,45,13,6,42,2,0,8,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7])],
      .solve (.binary 2) [(3989,[3988]),(37,[3,14,18,22,18,22,33,9,31,8,31,28,19,35,8,28,2,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,0,0,0,24,1,33,28,33,28,5,35,26,27,26,2,4,21,27,2,16,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,0,0,0,18,10,34,21,34,21,13,17,1,11,1,20,3,25,11,20,12,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36])],
      .solve (.binary 0) [(3989,[3234]),(571,[395,281,549,467,20,457,372])],
      .solve (.binary 1) [(3989,[563]),(1999,[249,1405])],
      .solve (.binary 0) [(3989,[958]),(43,[26,12,17,5,11,23,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,10,7,40,2,12,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,29,16,30,23,9,5])],
      .solve (.binary 5) [(3989,[3187])]] (by decide +kernel)
  exact (append (append (append (append b3751 (append b3761 b3771)) (append b3781 (append b3791 b3801))) (append (append b3811 (append b3821 b3831)) (append b3841 (append b3851 b3861)))) (append (append (append b3871 (append b3881 b3891)) (append b3901 (append b3911 b3921))) (append (append b3931 (append b3941 b3951)) (append (append b3961 b3971) (append b3981 b3991)))))

theorem degree_band : Scope 1001 4001 :=
  (append (append (append block1001 (append block1251 block1501)) (append block1751 (append block2001 block2251))) (append (append block2501 (append block2751 block3001)) (append block3251 (append block3501 block3751))))

end SunCluster

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R1_H3_R1.H1 := by
  intro n hl hu hn
  exact SunCluster.degree_band n hl (by omega) hn
