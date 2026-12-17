import OMAReductions.R_oeis_a002893_R1_H2_R1_H3_R1

-- Credit: @damred
/-!
# Sun's Barrucand polynomial: all degrees 8001 to 10000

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
a, not just the single root -2. For the special case b=0 see also
@jiyongparkphysics's A002893.R1.H2 desk note 978669. Prime powers use
@qtyan0721's results in the imported R1. The Babbage congruence and binary bound
below reuse results of @teamwong111 (reductions/oeis-a002893.R3.lean).
-/

open Polynomial Finset
namespace SunCluster10000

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
end SunCluster10000

namespace SunCluster10000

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

end SunCluster10000

namespace SunCluster10000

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

end SunCluster10000

namespace SunCluster10000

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

end SunCluster10000

namespace SunCluster10000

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

end SunCluster10000

namespace SunCluster10000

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

end SunCluster10000

/- One-step Babbage congruence: from the family block of
reductions/oeis-a002893.R1.H2.R1.H2.R1.lean (see also
reductions/oeis-a002893.R3.lean, @teamwong111), namespace changed. -/

namespace SunCluster10000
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
end SunCluster10000

namespace SunCluster10000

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

end SunCluster10000

namespace SunCluster10000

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

end SunCluster10000

namespace SunCluster10000

/-! When a is small, compute X^p mod P_a just once. Horner evaluation
at that residue then costs a further a(a+1) shifts, instead of ap. -/

def slice (b r : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => r%b^(i+1)/b^i :: slice b r i

lemma slice_len (b r i : ℕ) : (slice b r i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [slice, List.length_cons, ih]

lemma word_slice {b a m : ℕ} {r : ℕ → ℕ} (hr : ∀ i < a, r i < b)
    {i : ℕ} (hi : i ≤ a) : word m (slice b (num b a r) i) = vec m i r := by
  induction i with
  | zero => simp [word, slice, vec]
  | succ i ih =>
    have hlt := num_lt (k:=i) (r:=r) (b:=b) (fun j hj => hr j (by omega))
    rw [slice, word, slice_len, num_prefix hi (fun j hj => hr j (by omega)),
      num_succ, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add,
      ih (by omega), vec_succ, add_comm]

lemma power_rem {m b a p : ℕ} (hm : 1 < m) (ha : 0 < a) (hb : (p+1)*(m*1+m*m) < b) :
    ∃ t : ℕ → ℕ, (∀ i < a, t i ≤ (p+1)*(m*1+m*m)) ∧
      skip (fun r => r%b^(a-1)*b+(r/b^(a-1)%m)*pack b (negRow m a)) p 1 = num b a t ∧
      red m (P a) ∣ X^p - vec m a t := by
  let one : ℕ → ℕ := fun i => if i=0 then 1 else 0
  have hone : ∀ i < a, one i ≤ 1 := by intro i _; unfold one; split <;> omega
  have en : num b a one = 1 := by simp [num, one, ha]
  have ev : vec m a one = 1 := by simp [vec, one, ha]
  let f := pack b (negRow m a)
  let u := b^(a-1)
  let step0 (r : ℕ) := r%u * b + (r/u%m)*f
  have hzero (l r : ℕ) :
      (List.replicate l 0).foldl (step m b u f 1) r = step0^[l] r := by
    induction l generalizing r with
    | zero => rfl
    | succ i ih =>
      rw [List.replicate_succ, List.foldl_cons, ih]
      rw [show step m b u f 1 r 0 = step0 r by simp [step,step0]]
      rfl
  have hw (l : ℕ) : word m (List.replicate l 0) = 0 := by
    induction l with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, word, ih]
  have hh : step m b u f 1 0 1 = 1 := by simp [step,Nat.mod_eq_of_lt hm]
  have h := reduceRow_sound (show 0 < m by omega) ha hone (1::List.replicate p 0) (b:=b)
    (by simpa only [List.length_cons, List.length_replicate] using hb)
  rw [en, ev, List.length_cons, List.length_replicate, word, hw,
    List.length_replicate, Nat.cast_one, map_one, one_mul, add_zero, mul_one, mul_one] at h
  have he : reduceRow m b a 1 (1::List.replicate p 0) = step0^[p] 1 := by
    rw [reduceRow, run, List.foldl_cons, hh, hzero]
  rw [he] at h
  rw [skip_eq]
  simpa only [step0, u, f, mul_one] using h

def constAdd (r : ℕ → ℕ) (c i : ℕ) := r i + if i=0 then c else 0

lemma num_const {b a : ℕ} (ha : 0 < a) (r : ℕ → ℕ) (c : ℕ) :
    num b a (constAdd r c) = num b a r + c := by
  simp [num, constAdd, add_mul, sum_add_distrib, ha]

lemma vec_const {m a : ℕ} (ha : 0 < a) (r : ℕ → ℕ) (c : ℕ) :
    vec m a (constAdd r (c%m)) = vec m a r + C (c : ZMod m) := by
  simp [vec, constAdd, Nat.cast_add, map_add, add_mul, sum_add_distrib]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr ha)]
  · simp
  · intro j _ hj; simp [hj]

def horner (m b a t r x : ℕ) := reduceRow m b a t (slice b r a) + x%m

lemma horner_sound {m b a p w : ℕ} {t : ℕ → ℕ} (hm : 0 < m) (ha : 0 < a)
    (ht : ∀ i < a, t i ≤ w) (hd : red m (P a) ∣ X^p - vec m a t)
    (hb : a*(m*w+m*m)+m < b) (cs : List ℕ)
    (r : ℕ → ℕ) (hr : ∀ i < a, r i ≤ a*(m*w+m*m)+m) :
    ∃ s : ℕ → ℕ, (∀ i < a, s i ≤ a*(m*w+m*m)+m) ∧
      cs.foldl (horner m b a (num b a t)) (num b a r) = num b a s ∧
      red m (P a) ∣ vec m a r * (X^p)^cs.length + (word m cs).comp (X^p) - vec m a s := by
  induction cs generalizing r with
  | nil => exact ⟨r, hr, rfl, by simp [word]⟩
  | cons x xs ih =>
    have h1 := reduceRow_sound hm ha ht (slice b (num b a r) a) (b:=b)
      (by rw [slice_len]; omega)
    rw [slice_len, word_slice (fun i hi => (hr i hi).trans_lt hb) le_rfl] at h1
    obtain ⟨s,hs,es,ds⟩ := h1
    let s' := constAdd s (x%m)
    have hs' : ∀ i < a, s' i ≤ a*(m*w+m*m)+m := by
      intro i hi
      exact Nat.add_le_add (hs i hi) (by split; exact (Nat.mod_lt x hm).le; omega)
    have en : horner m b a (num b a t) (num b a r) x = num b a s' := by
      rw [horner, es, num_const ha]
    have hstep : red m (P a) ∣ vec m a r * X^p + C (x : ZMod m) - vec m a s' := by
      rw [vec_const ha]
      convert dvd_add (dvd_mul_of_dvd_right hd (vec m a r)) ds using 1
      ring
    obtain ⟨u,hu,eu,du⟩ := ih _ hs'
    refine ⟨u,hu,?_,?_⟩
    · rw [List.foldl_cons, en, eu]
    · rw [word, add_comp, mul_comp, C_comp, pow_comp, X_comp, List.length_cons, pow_succ]
      convert dvd_add (dvd_mul_of_dvd_left hstep ((X^p)^xs.length)) du using 1
      ring

end SunCluster10000

namespace SunCluster10000

def firstWeight (m p : ℕ) := (p+1)*(m*1+m*m)

def nextWeight (m a p : ℕ) := a*(m*firstWeight m p+m*m)+m

def radix (m a p len : ℕ) :=
  firstWeight m p + nextWeight m a p + len*(m*nextWeight m a p+m*m)+1

def shortEval (m b a p : ℕ) :=
  let f := pack b (negRow m a)
  let t := skip (fun r => r%b^(a-1)*b+(r/b^(a-1)%m)*f) p 1
  (row a).foldl (horner m b a t) 0

def shortCheck (a p : ℕ) (u : List ℕ) : Bool :=
  let m := p^2
  let b := radix m a p u.length
  clean m b p (reduceRow m b a (shortEval m b a p) u) a

lemma shortEval_sound {a p : ℕ} (hp : p.Prime) (ha : 0 < a) {b : ℕ}
    (hb : firstWeight (p^2) p < b) (hb' : nextWeight (p^2) a p < b) :
    ∃ r : ℕ → ℕ, (∀ i < a, r i ≤ nextWeight (p^2) a p) ∧
      shortEval (p^2) b a p = num b a r ∧
      red (p^2) (P a) ∣ red (p^2) (P (a*p)) - vec (p^2) a r := by
  have hm : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
  obtain ⟨t,ht,et,dt⟩ := power_rem hm ha hb
  have h := horner_sound (show 0<p^2 by omega) ha ht dt hb' (row a) (fun _ => 0)
    (fun _ _ => Nat.zero_le _)
  rw [row_sound, ← sparse hp] at h
  simp only [show vec (p^2) a (fun _ => 0) = 0 by simp [vec], zero_mul, zero_add,
    show num b a (fun _ => 0) = 0 by simp [num]] at h
  unfold shortEval
  simp only [et]
  exact h

lemma shortCheck_sound {p a : ℕ} {u : List ℕ} (hp : p.Prime) (ha : 0 < a)
    (h : shortCheck a p u = true) :
    ∃ U : ℤ[X], red (p^2) (P a) ∣ red (p^2) (U * P (a*p) - C (p : ℤ)) := by
  let m := p^2
  let b := radix m a p u.length
  have hm := pow_pos hp.pos 2
  have hb : firstWeight (p^2) p < b := by unfold b m radix; omega
  have hb' : nextWeight (p^2) a p < b := by unfold b m radix; omega
  obtain ⟨r, hr, er, dr⟩ := shortEval_sound hp ha hb hb'
  have h2 := reduceRow_sound hm ha hr u (b:=b) (by unfold b m radix; omega)
  obtain ⟨s, hs, es, ds⟩ := h2
  change clean (p^2) b p (reduceRow (p^2) b a (shortEval (p^2) b a p) u) a = true at h
  rw [er, es] at h
  have vs := clean_sound ha (r:=s) (fun i hi => (hs i hi).trans_lt (by unfold b m radix; omega)) h
  rw [vs] at ds
  obtain ⟨U, hU⟩ := red_surj (p^2) (word (p^2) u)
  refine ⟨U, ?_⟩
  rw [red_sub, red_mul, hU, show red (p^2) (C (p : ℤ)) = C (p : ZMod (p^2)) by simp [red]]
  convert dvd_add (dvd_mul_of_dvd_right dr (word (p^2) u)) ds using 1
  ring

end SunCluster10000

namespace SunCluster10000

/-! A certificate for degree n with p ∣ n transports to np by composition
with X^p. Remove repeated powers of p before checking the numerical data. -/

def Carries (p n : ℕ) : Prop :=
  ∃ U : ℤ[X], red (p^2) (P (n/p)) ∣ red (p^2) (U * P n - C (p : ℤ))

lemma transport {p n : ℕ} (hp : p.Prime) (hn : p ∣ n)
    (h : Carries p n) : Carries p (n*p) := by
  obtain ⟨U,Q,hQ⟩ := h
  obtain ⟨V,hV⟩ := red_surj (p^2) ((red (p^2) U).comp (X^p))
  have hc : red (p^2) (C (p : ℤ)) = C (p : ZMod (p^2)) := by simp [red]
  rw [red_sub, red_mul, hc] at hQ
  have H := congrArg (fun f : (ZMod (p^2))[X] => f.comp (X^p)) hQ
  simp only [sub_comp, mul_comp, C_comp] at H
  rw [← sparse hp (n / p), Nat.div_mul_cancel hn] at H
  refine ⟨V, Q.comp (X^p), ?_⟩
  rw [red_sub, red_mul, hc, hV, sparse hp n, Nat.mul_div_cancel _ hp.pos]
  exact H

def shrink (p n : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => if n%(p*p)=0 then shrink p (n/p) k else n

lemma shrink_sound {p n : ℕ} (hp : p.Prime) (k : ℕ) (h : Carries p (shrink p n k)) :
    Carries p n := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [shrink] at h
    split at h
    · rename_i h0
      obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero h0
      have he : n=(a*p)*p := by rw [ha]; ring
      rw [he, Nat.mul_div_cancel _ hp.pos] at h
      rw [he]
      exact transport hp (dvd_mul_left _ _) (ih h)
    · exact h

/- The scalar z packs the coefficients of U as base-p digits, with the
highest-degree coefficient stored in the least significant digit. -/
def unpack (p z : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => z%p :: unpack p (z/p) k

def route (v p : ℕ) (u : List ℕ) : Bool :=
  if v%p=0 ∧ 1 < v/p ∧ 5*(v/p)^2 < v then shortCheck (v/p) p u
  else verify v p u

lemma route_sound {p v : ℕ} {u : List ℕ} (hp : p.Prime) (ha : 0 < v/p)
    (h : route v p u = true) : Carries p v := by
  unfold route at h
  split at h
  · rename_i hf
    have H := shortCheck_sound hp ha h
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hf.1)] at H
    exact H
  · exact verify_sound hp ha h

def quick (n p z : ℕ) : Bool :=
  let v := shrink p n 14
  decide (0 < v/p) && route v p (unpack p z (v/p))

lemma quick_sound {n p z : ℕ} (hp : p.Prime) (h : quick n p z = true) :
    Carries p n := by
  simp only [quick, Bool.and_eq_true, decide_eq_true_eq] at h
  exact shrink_sound hp 14 (route_sound hp h.1 h.2)

end SunCluster10000

/- Binary lower bound and reciprocal transfer: from
reductions/oeis-a002893.R3.lean (@teamwong111), namespace changed.
This source also credits the mathematics.distributed.systems project,
OeisA002893.lean, Copyright (c) 2026, released under the Apache 2.0 license:
https://mathematics.distributed.systems/proofs/open-arithmetic-galois-domb/OeisA002893.lean -/

namespace SunCluster10000.Binary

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

end SunCluster10000.Binary
open Polynomial Finset

namespace SunCluster10000.Binary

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

end SunCluster10000.Binary

open Polynomial Finset
namespace SunCluster10000.Binary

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

end SunCluster10000.Binary
open Polynomial Finset OMA.S_oeis_a002893

namespace SunCluster10000

lemma g_natDegree (n : ℕ) : (g n).natDegree = n := by
  have hc (i : ℕ) : (g n).coeff i =
      if i ≤ n then (((n.choose i)^2 * (2*i).choose i : ℕ) : ℚ) else 0 := by
    simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by simp [hc, hi.not_ge])
  · simpa [hc] using (Nat.choose_pos (show n ≤ 2*n by omega)).ne'

end SunCluster10000

namespace SunCluster10000

/- Trial division up to 100 suffices for the primes used here. -/
def primeCheck (p : ℕ) :=
  if p ≤ 100 then decide p.Prime
  else decide (p < 101^2 ∧ p.Coprime (Nat.factorial 100))

lemma primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hlo
    rw [decide_eq_true_eq] at h
    obtain ⟨hhi,hc⟩ := h
    by_contra hn
    have hm := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have he := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
    nlinarith

end SunCluster10000

namespace SunCluster10000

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

/-! For the residual quadratic tests use an explicit inverse of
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

abbrev Chain := List (ℕ × ℕ)

def accepts (n : ℕ) (e : EndTest) : ℕ → Chain → Bool
  | d, [] => match e with
    | .binary r => decide (2^r ∣ n ∧ d < 2^r)
    | .one p => decide (d ≤ 1 ∧ primeCheck p = true ∧ n%p*2 < p) && rootFree n p
    | .two p u v =>
      decide (d ≤ 2 ∧ primeCheck p = true ∧ 0 < n/p ∧ d < p ∧ 0 < n%p ∧ n%p*2 < p) &&
        verify n p u && quadFree p (n%p) v
  | d, (p,u)::tail =>
      decide (primeCheck p = true ∧ d < p ∧ n%p*2 < p) &&
        quick n p u && accepts n e (n%p) tail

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
    obtain ⟨⟨⟨hp,hd,hb⟩,hv⟩,ht⟩ := h
    have hp := primeCheck_sound hp
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨U,hU⟩ := quick_sound hp hv
    have H := cluster_support hp hm (Pmd (n/p)).1 hdiv (hdeg.trans_lt hd) (lucas n p hb) hU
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

end SunCluster10000

namespace SunCluster10000

/-! A ticket gives either a prime-power argument or a complete degree
certificate. Each list covers consecutive integers starting at the indicated
lower endpoint. -/

inductive Ticket where
  | power (p r : ℕ)
  | solve (e : EndTest) (chain : Chain)

def Ticket.valid (n : ℕ) : Ticket → Bool
  | .power p r => decide (primeCheck p = true ∧ n = p^(r+1) ∧ (p=2 ∨ 2^(p-1) % (p^2) ≠ 1))
  | .solve e chain => decide (0 < n) && accepts n e (n/2) chain

def allValid : ℕ → List Ticket → Bool
  | _, [] => true
  | l, t::ts => t.valid l && allValid (l+1) ts

abbrev Scope (l u : ℕ) : Prop :=
  ∀ n : ℕ, l ≤ n → n < u → Irreducible (g n)

lemma certify (l : ℕ) (ts : List Ticket) (h : allValid l ts = true) : Scope l (l+ts.length) := by
  intro n hl hu
  induction ts generalizing l with
  | nil => simp at hu; omega
  | cons t ts ih =>
    rw [allValid, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hl with rfl | hlt
    · obtain ⟨ht,_⟩ := h
      cases t with
      | power p r =>
        rw [Ticket.valid, decide_eq_true_eq] at ht
        obtain ⟨hp,hpow,hc⟩ := ht
        have hp := primeCheck_sound hp
        rw [hpow]
        by_cases he : p=2
        · subst p
          exact OMA.R_oeis_a002893_R1.PrimePower.barrucand_irreducible_two_pow (r+1)
        · apply OMA.R_oeis_a002893_R1.PrimePower.sun_primePower hp he
          intro hmod
          have hp2 := hp.two_le
          change 2^(p-1) % p^2 = 1 % p^2 at hmod
          rw [Nat.mod_eq_of_lt (by nlinarith : 1 < p^2)] at hmod
          exact (hc.resolve_left he) hmod
      | solve e chain => exact checked e chain ht
    · rw [List.length_cons] at hu
      exact ih (l+1) h.2 hlt (by omega)

lemma append {l m u : ℕ} (a : Scope l m) (b : Scope m u) : Scope l u := by
  intro n hl hu
  rcases lt_or_ge n m with hm | hm
  · exact a n hl hm
  · exact b n hm hu

end SunCluster10000

namespace SunCluster10000

/- A solve ticket lists its final test and the pairs (p, U) in order.
U is packed in base p as described at unpack; when a=1 the scalar is
given before including the tail denominators. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block8001 : Scope 8001 8251 := by
  have b8001 : Scope 8001 8009 :=
    certify 8001 [
      .solve (.binary 0) [(7993,1350),(127,1154206134506171525220009024981251359306711206591850732457341148209560383433925100666885713362854384452680612971780890871738712164799)],
      .solve (.binary 1) [(7993,160),(4001,1963759)],
      .solve (.binary 0) [(7993,2696),(151,6989431749726112678105827031562182708721193612468973458403420404713975355979607479590729116157225224963687589160915)],
      .solve (.binary 2) [(7993,7368),(29,21083601898923682924528392536042995427600027593426506558841270422683128719527815364609455778392337357701290342379933919760441791229817615430331925175835921931021245883962034467228018461108364803544622339831911416884703847905421637601674691335662472427063189290899913589458709028534446245935328086847633029898529503892955333358260110992381211178503221734464051532704262569156219155802529643358057679102131)],
      .solve (.binary 0) [(7993,4780),(1601,1472576183548189)],
      .solve (.binary 1) [(7993,4341),(4003,9425051)],
      .solve (.binary 0) [(7993,6240),(157,7363075148542015336916506895495460608651987078400340307805083940508232923900326510120082889681456064954036515417)],
      .solve (.binary 3) [(7993,7112),(157,330139848952676273800919994146267327974667920826923098439593451541971795642493305350452606302078672011992731600)]] (by decide +kernel)
  have b8009 : Scope 8009 8017 :=
    certify 8009 [
      .power 8009 0,
      .solve (.binary 1) [(8009,3337)],
      .power 8011 0,
      .solve (.binary 2) [(8011,4673)],
      .solve (.binary 0) [(8011,841),(2671,1019682147)],
      .solve (.binary 1) [(8011,5292),(4007,12065900)],
      .solve (.binary 0) [(8011,3415),(229,10302579186407521026072246605934975407356852944668145140934554321372752720774056177)],
      .solve (.binary 4) [(8011,6630)]] (by decide +kernel)
  have b8017 : Scope 8017 8025 :=
    certify 8017 [
      .power 8017 0,
      .solve (.binary 1) [(8017,668)],
      .solve (.binary 0) [(8017,7709),(11,952736569194651312654443836775451792642279215576322242945474376220188738944442047905899511829021368339582223197193508838608476395257344314012557298476204846849166518532033999106904656998480763581597792682878632356306247519624578250335658052226980394227171737207466645863637679031052511621500753990513716892169517076561295758330140248644136918096708376777419282920876540863139266130272740381952162917802982987065892278108825652723960823289697626841386514607600419380567164223144228906318593055480545648181264788135470902455663616285629365882928805500017154942235866746579440122149271529234612105615875749411296395178530971229415209396165173794683948583867787430742507483415540051411518428028793633901994101455979564450863245175186811537505166533398658204915151)],
      .solve (.binary 2) [(8017,6892)],
      .solve (.binary 0) [(8017,3940),(617,215638535383857183551030866308415321)],
      .solve (.binary 1) [(8017,4496),(191,536311000788198182726552417999210568404906816858392639837986462782811012900288703747863427288520)],
      .solve (.binary 0) [(8017,7065),(113,38434635219924888399145848950258458685424612255518089980050514516593031215744030018095421014501545934271160025868319545217495037001467244094711676)],
      .solve (.binary 3) [(8017,4690)]] (by decide +kernel)
  have b8025 : Scope 8025 8033 :=
    certify 8025 [
      .solve (.binary 0) [(8017,5955),(107,68731746618491964882743999978504289751196323874118569746845765524716948216910816696480685346566125327086012701862334529734554251358850510904091336638769)],
      .solve (.binary 1) [(8017,2018),(4013,6270759)],
      .solve (.binary 0) [(8017,735),(349,21666550728957977522980381691596980325618560359041237078922)],
      .solve (.binary 2) [(8017,7149),(223,774668316515771335719312735950034731102206239612623511792396218600892980657184423794)],
      .solve (.binary 0) [(8017,7761),(37,13474492194008278579529508514451672036417211648670262667861902438343275750520058613383199288908024632749976600899923426523338402629220665527211343540265103464379059317833256341759172776879697520055543645014936094419461073212787173981544978281161617735363597481336527496511235164444693477470433852148097705810609636705692232198723988551359724)],
      .solve (.binary 1) [(8017,2470),(73,8912917801277736399669195363302044854441855240564239060674595413972638101226051491668934540499521831314159874176178993093569034946586861338546028488402452682932944353731513590293866769476749899002055484399)],
      .solve (.binary 0) [(8017,2096),(2677,1702105209)],
      .solve (.binary 5) [(8017,6774)]] (by decide +kernel)
  have b8033 : Scope 8033 8041 :=
    certify 8033 [
      .solve (.binary 0) [(8017,631),(277,23171897597387471363916724321380868555648995292023410472724943740325012)],
      .solve (.binary 1) [(8017,7696),(103,7108683235789033627933035726495898824823669912648933766043363659253990088981817013277583852253090290095787067453609107478622664917806851547829941541387709227)],
      .solve (.binary 0) [(8017,1382),(1607,3204037376181497)],
      .solve (.binary 2) [(8017,6071),(41,3110656531255846817027333906868832712093396438758188891226704064997167066525057667838142495900411815156665757763690846891213529305383327066599485819547191779879365056039135484148912647887526265404949169757101332126902258587705126253807408619858252624317849931784824673263072214160820771917129474379211816683873955679)],
      .solve (.binary 0) [(8017,5288),(47,3791884879430011241790069232891758873778691543870892892062029391650154662343151786997983680901413858628242678144069862268754879102930390667747683864416365506642470482379184672804658685869874150007975740026007924993387071432017397928909590545129423127849466732153783946030643802087018791)],
      .solve (.binary 1) [(8017,6256),(4019,8503358)],
      .power 8039 0,
      .solve (.binary 3) [(8039,7369)]] (by decide +kernel)
  have b8041 : Scope 8041 8049 :=
    certify 8041 [
      .solve (.binary 0) [(8039,1435),(43,217526528542909873563488385886404426462949797978776521887502905416452459390067671469439024440944717809507472094699166857951725285447224540663080460323385356044648659983645398080810454253878025029503311922258084263696368769046119149850891199492530295487760703929576322292932403308680242588764917541585590654)],
      .solve (.binary 1) [(8039,1212),(4021,11049982)],
      .solve (.binary 0) [(8039,4087),(383,605878423427345082943711685104740729468737692477760114)],
      .solve (.binary 2) [(8039,4218),(2011,9528778591415)],
      .solve (.binary 0) [(8039,2226),(1609,365862704100256)],
      .solve (.binary 1) [(8039,6637),(149,1721473754226411482952973169745999539916975865404044389416195277536424825896115189748915554643853134413994658509622354)],
      .solve (.binary 0) [(8039,336),(619,471742786559152314761865702240972280)],
      .solve (.binary 4) [(8039,875)]] (by decide +kernel)
  have b8049 : Scope 8049 8057 :=
    certify 8049 [
      .solve (.binary 0) [(8039,1857),(2683,5252574368)],
      .solve (.binary 1) [(8039,1813),(23,104994372063274945347525183278661599073416765555609690473121907880583115270901101028659216672989919716958963837232851406088819217210634736157673611211269381158520559956837804845427822183001472025522871919055972564316677937706128805895454590534462191442371430728558599674235001357088552868152120354780611171154186333176748740515672742252253656136992563478063556711426614250938000788311283374129379985008355657504174065481687017837038584023944974760791129394379492934665219947545)],
      .solve (.binary 0) [(8039,7652),(97,501894047378040171277631671428339202610199553220228388790773573530114591996277388815842343083908351195806183706126078927723175947031798067497834124064837396676862759)],
      .solve (.binary 2) [(8039,4347),(61,42335653071435421229011155858561470958942457066861192218938440019796484210112784996096319677025350811998778359721086593602417673559517852085073805783410295072152982761792035658092908699182174473367925147342155504129732571492930726814697)],
      .power 8053 0,
      .solve (.binary 1) [(8053,671)],
      .solve (.binary 0) [(8053,3966),(179,104280100756730750171236607213501310160090129683406675400880367220524535037156385468863510964540696278)],
      .solve (.binary 3) [(8053,1536)]] (by decide +kernel)
  have b8057 : Scope 8057 8065 :=
    certify 8057 [
      .solve (.binary 0) [(8053,455),(1151,1044528165515400545690)],
      .solve (.binary 1) [(8053,3448),(79,16645055962553278318310430491885759379786936523906395066120894650475965646912786017548480339575611901824178160799935529334386250342835652189968481182451767502817820779827050624257447032485896146)],
      .power 8059 0,
      .solve (.binary 2) [(8059,4701)],
      .solve (.binary 0) [(8059,1149),(2687,15513501362)],
      .solve (.binary 1) [(8059,6848),(139,11872967851045006065338563803414647256536733504143268635689477485678732005078743607945612183532152082806864058617380240970929)],
      .solve (.binary 0) [(8059,3446),(733,3380623007192305205364741877557)],
      .solve (.binary 7) [(8059,5962)]] (by decide +kernel)
  have b8065 : Scope 8065 8073 :=
    certify 8065 [
      .solve (.binary 0) [(8059,3054),(1613,4495765387742848)],
      .solve (.binary 1) [(8059,2143),(109,2752355488543750474472010981135413371260506064135078555876254093082047925658547676075461876486978902135286161154715164381863130010610802548460421406109)],
      .solve (.binary 0) [(8059,3355),(2689,12478764056)],
      .solve (.binary 2) [(8059,881),(2017,3698910197088)],
      .power 8069 0,
      .solve (.binary 1) [(8069,3362)],
      .solve (.binary 0) [(8069,2714),(1153,294327357899331057705)],
      .solve (.binary 3) [(8069,1044)]] (by decide +kernel)
  have b8073 : Scope 8073 8081 :=
    certify 8073 [
      .solve (.binary 0) [(8069,5920),(23,4024784262425539571655132025682047239835639782259224616212481835400213053432980935103488258489707703455916587838183763782661191039078535406704632110147123457168118703558615958390239249740017997137477365637908403996651565477368133420080032194408801673680890525205240025414345745113425526314716122175466717587066178802227522175605372428464706483452812098383543825924009543501631108219919215823823197881923818321153195232839951816262115850191032777557444321938176314270677937805380)],
      .solve (.binary 1) [(8069,2517),(367,188859708731039797658096228004080920046988106840623896350)],
      .solve (.one 191) [(8069,6929),(367,222012899369941006403092246101905267480802428553410680636)],
      .solve (.binary 2) [(8069,5764),(673,2682993552582616593690726483930425)],
      .solve (.binary 0) [(8069,6038),(197,5897483212312249778548582425684314547665040482541843343389800916433319725081508214755897627377)],
      .solve (.binary 1) [(8069,5579),(577,333402420251341970087889184805734319362)],
      .solve (.binary 0) [(8069,6650),(2693,656018035)],
      .solve (.binary 4) [(8069,5383)]] (by decide +kernel)
  have b8081 : Scope 8081 8089 :=
    certify 8081 [
      .power 8081 0,
      .solve (.binary 1) [(8081,3367)],
      .solve (.binary 0) [(8081,5728),(137,120016945318106969394954796916044879928439518894297306814640634459565954677721473183528004812189974660894472060252006987401389)],
      .solve (.binary 2) [(8081,3882)],
      .solve (.one 59) [(8081,5089),(47,348579790705567187215754365186089287777513071038865666683146771902465029589725704956696265298228103335261619906802394588879122958083026201786197352390732158385217417278503124760715926527598462428937196855438446649538129885433946430681703200603525605633280306678112073914130355475400228881)],
      .solve (.binary 1) [(8081,2246),(311,59098734052704779260397781415347152356464805345203002578202725755)],
      .power 8087 0,
      .solve (.binary 3) [(8087,7413)]] (by decide +kernel)
  have b8089 : Scope 8089 8097 :=
    certify 8089 [
      .power 8089 0,
      .solve (.binary 1) [(8089,674)],
      .solve (.binary 0) [(8087,2977),(31,123868422922922340447163992370946972962748433016203437276019176498423894814168748683151763767846155943882147020930451416185397141297578989401133396221046191084549999537857724735448686208013820129530521320407283786788979653247077559861951626010764808389421845880458459714794435823768918597356125750865596911883440834340412628572593207210573704853135972267999682052097295082880614858348203583)],
      .solve (.binary 2) [(8089,5665)],
      .power 8093 0,
      .solve (.binary 1) [(8093,3372)],
      .solve (.binary 0) [(8093,5890),(1619,2397076339729067)],
      .solve (.binary 5) [(8093,4771)]] (by decide +kernel)
  have b8097 : Scope 8097 8105 :=
    certify 8097 [
      .solve (.binary 0) [(8093,1826),(2699,971525452)],
      .solve (.binary 1) [(8093,5218),(4049,14832272)],
      .solve (.binary 0) [(8093,4541),(89,2434193664195098683173138697527642633129186467566029074029697469157279920392744769684120861107261521892523502331830458331267667515052340847108391893794023527385695165869196397139)],
      .solve (.binary 2) [(8093,6749),(4049,12397348)],
      .power 8101 0,
      .solve (.binary 1) [(8101,675)],
      .solve (.binary 0) [(8101,6436),(73,73966384890615699316913566106874031266983917730475244916656098305674619496129458304601535227838465280800789706036721326591218923288222154622501835879652140685212232762144543618836340785144301467113331552351)],
      .solve (.binary 3) [(8101,5559)]] (by decide +kernel)
  have b8105 : Scope 8105 8113 :=
    certify 8105 [
      .solve (.binary 0) [(8101,7811),(1621,4010622915437354)],
      .solve (.binary 1) [(8101,7115),(193,85157284599651808832888894775389400963687556615290451450882739008115764173073114177870642980321)],
      .solve (.binary 0) [(8101,5518),(67,68635136257125563928803212930271513380357114532821378243469815520181479104427441863190689562487481265773998033040590922790225863778678104842979465627907012850089907217742396143226899017189041966642932102248593953068590657)],
      .solve (.binary 2) [(8101,1580),(2027,11492136498142)],
      .solve (.binary 0) [(8101,6784),(53,36902299904695743785005791863961008074631337953783590421528182744584235062113449813719289697896999588425403918304760840459815608176716906015725141855694636088390924546326639593532805170451619034423338877433539494480302498298919879300796692963983132863086896699473)],
      .solve (.binary 1) [(8101,4343),(811,51624335689478282698218344777)],
      .power 8111 0,
      .solve (.binary 4) [(8111,7435)]] (by decide +kernel)
  have b8113 : Scope 8113 8121 :=
    certify 8113 [
      .solve (.binary 0) [(8111,3602),(61,972092031543573125685338954210872465208751570334080996368728619534570981326953618363958805347496218735144611597109677914009119933043090342614566295022589360725534354360697971785741140154875728543195199270242717455918617596529890143434828)],
      .solve (.binary 1) [(8111,5389),(4057,3145745)],
      .solve (.binary 0) [(8111,4731),(541,58103360133301403219179509805280056251633)],
      .solve (.binary 2) [(8111,391),(2029,2298797303283)],
      .power 8117 0,
      .solve (.binary 1) [(8117,3382)],
      .solve (.binary 0) [(8117,2380),(353,35651976602645016196146847806788514405929034570470919806734)],
      .solve (.binary 3) [(8117,856)]] (by decide +kernel)
  have b8121 : Scope 8121 8129 :=
    certify 8121 [
      .solve (.binary 0) [(8117,7664),(2707,16971861029)],
      .solve (.binary 1) [(8117,3691),(131,166467826338962442295209082122155122855933871490539859704897397244578726653882966159105285687679541501103117490128657248227366913383)],
      .power 8123 0,
      .solve (.binary 2) [(8123,7446)],
      .solve (.binary 0) [(8123,1031),(13,756489822968452888189959277603145684983565552507513281977907594939738833105738632808099380668158010291531855446155302904380186333290205591815171291664111064776581618185182569730826196989935037990392352262770186094901618731126490415998050234693947953757924709452520050410614464492360574882859530926373464717228997268380085850857955653786885566147834170072621537436554374926535467691892332186101314029244449042422074561469570719347936728191356867423011318152271099307280929082347921210519137747336313425442283198239007616181344916529294808659208001885772452346624214416488276121733315498078051816834146654971576827937883673716446125583670400524735445912385293999088424387037069380451231670500758457)],
      .solve (.binary 1) [(8123,4996),(239,340185579289438933200258350419996419235244816451190378707510486427338967969085880)],
      .solve (.binary 0) [(8123,366),(43,13981809790983818358612091927809159897101580185703451607852258260764073754591778521875432099848760244153245780017624308256057017371250739755654951235030365199173345191156327964758209020803352273889626397784523956477002661644598408497301561717314208333946024410233328863273541656439560503640543461519878340051)],
      .solve (.binary 6) [(8123,1091)]] (by decide +kernel)
  have b8129 : Scope 8129 8137 :=
    certify 8129 [
      .solve (.binary 0) [(8123,2077),(739,32591488249069162664989704431796)],
      .solve (.binary 1) [(8123,2398),(271,1478154119052143515006264300060660461488638857632367414784244949581275639)],
      .solve (.binary 0) [(8123,3426),(173,1122413733881223375896354483844124331640158631515585566584042048751715892722687517719064772001438945306035)],
      .solve (.binary 2) [(8123,915),(107,4796280579246939288556700868065190654376960859715844030138396786909493372602411452846378567611294659125832513168412653758020327000371849064575792866287764)],
      .solve (.binary 0) [(8123,1453),(2711,11229902514)],
      .solve (.binary 1) [(8123,839),(83,115103418603218995041513575799752646574179743768866408933428863981087456833311362550180501098137642706849458941902549998816599550941816873076068926232039825131159767744120755926140432318825)],
      .solve (.binary 0) [(8123,7233),(1627,3242928614560215)],
      .solve (.binary 3) [(8123,4470),(113,1232505261849753515826663507553415546742764512292827951929527866773923818199031104139784303106044378410877480589950796493741090040754960288786568282)]] (by decide +kernel)
  have b8137 : Scope 8137 8145 :=
    certify 8137 [
      .solve (.binary 0) [(8123,4672),(103,411232456229275191928235751684824393660689836179677360149852377312083482444582692562383603975315636117789208897266780037200528049342200036681538847563085975960)],
      .solve (.binary 1) [(8123,4955),(313,22897269843076858152262550922793560068278231935522523610904281091)],
      .solve (.binary 0) [(8123,7359),(2713,19367361492)],
      .solve (.binary 2) [(8123,6976),(37,54601876248248106791108584076870388627416121627609672606824743018695213051973099420399581856414981793733022779119976554007668091251502167758333083523294543783519866581795742721105718438567222058232289229923142672373390597800523718928097239642746209975780542619471366940618822117412337067060149245546957810255475652335145688492716665860169086608)],
      .solve (.binary 0) [(8123,3721),(1163,2588856757092032351150)],
      .solve (.binary 1) [(8123,403),(59,6976239567281370634624359701184650879019830281611800995937789959262523469205222241104218700005556481282248930580158401627794006391786977345734094808152267681375909311552251672875740874229652946191252568241644923424820531148629801416072192211542)],
      .solve (.binary 0) [(8123,506),(479,32236546388754521916337372239018673917613539)],
      .solve (.binary 4) [(8123,2174),(509,13497697981242515120244079655092865764951856)]] (by decide +kernel)
  have b8145 : Scope 8145 8153 :=
    certify 8145 [
      .solve (.binary 0) [(8123,5458),(181,16082090737621755833106892006274750182349329501386776659568825700337989241815242235241225309049351261)],
      .solve (.binary 1) [(8123,6840),(4073,14070417)],
      .power 8147 0,
      .solve (.binary 2) [(8147,7468)],
      .solve (.binary 0) [(8147,3366),(281,30955649094819668479281943078979321696382798599840775024578952018565387)],
      .solve (.binary 1) [(8147,1185),(163,264819680412200932274846969859612936548722816176916290611167863567489397695688919753006328857940271691505203507)],
      .solve (.binary 0) [(8147,3227),(19,344844608862160403876582546013387345599967662346398261507435469627743182006458925164054004689920533695501163727328712651728564090986982454152367649526114265784739531814787358866099161022967673201905232149365976359859732292068615972403004389515032812576039956112861468540680569949276881433347189074442515231521163367074676051270726286251496700933293468777294906238856797785037080202457572216558562950198116348704580273594479563653445626631710188117942274403435588026826651891873847506086487594401474234959179611664264110033517720922180085290167258325)],
      .solve (.binary 3) [(8147,1912)]] (by decide +kernel)
  have b8153 : Scope 8153 8161 :=
    certify 8153 [
      .solve (.binary 0) [(8147,5702),(263,842875683931544413829924730358241422852148434912432120659827053220319430327)],
      .solve (.binary 1) [(8147,4085),(151,3982035182318390793982759391092217595469185755933345818018646756582284030387387252871052645487594924591102465483499989)],
      .solve (.binary 0) [(8147,4972),(233,36795825641746936205176792733060956595018425886084307300526190421442489067642441226)],
      .solve (.binary 2) [(8147,4440),(2039,8044313459954)],
      .solve (.binary 0) [(8147,6323),(2719,13421537559)],
      .solve (.binary 1) [(8147,4804),(4079,5873096)],
      .solve (.binary 0) [(8147,1080),(199,12679974981940113886833859130062642430512881810938652513152773199837279946475060891036155751459)],
      .solve (.binary 5) [(8147,4308)]] (by decide +kernel)
  have b8161 : Scope 8161 8169 :=
    certify 8161 [
      .power 8161 0,
      .solve (.binary 1) [(8161,680)],
      .solve (.binary 0) [(8161,180),(907,185724724250343801989803316)],
      .solve (.binary 2) [(8161,4002)],
      .solve (.binary 0) [(8161,4189),(71,641032055664205386068012867301106931055689895160224447755920288300107066102102576327918772133656856273266684466605862075957652909081624345263900517165923307423645940108820771577694332818012051484671124858969407936)],
      .solve (.binary 1) [(8161,6634),(1361,1722206179375542967)],
      .power 8167 0,
      .solve (.binary 3) [(8167,4764)]] (by decide +kernel)
  have b8169 : Scope 8169 8177 :=
    certify 8169 [
      .solve (.binary 0) [(8167,7931),(389,1167409252061903657525384768542878535222855895547833271)],
      .solve (.binary 1) [(8167,2151),(43,14594327932667716328193442013198249412011337474900310438790989060575957934236335623529132903929252471785322299212706800362088196386151677101328269860191234285166877440106961993045867891296835667692426075607854172794785474424576175167258812622111705409360237906349041140179771430818480171285579756497392162981220)],
      .power 8171 0,
      .solve (.binary 2) [(8171,7490)],
      .solve (.binary 0) [(8171,6165),(743,15282596063065516997865549078484)],
      .solve (.binary 1) [(8171,6059),(67,2795199568746074436865181828552430064513648841083784805836861313295544970543798794667893893120401816258773944815343479261177855412062067264611206176319426224719407191025333738001413185959438802704856941965315154583717418504)],
      .solve (.binary 0) [(8171,1742),(109,241181895652980801380694452444983575611038376742745591209298641783360636117590161969900712141210767355021660988975086867727656124835075340872298691609332)],
      .solve (.binary 4) [(8171,6192)]] (by decide +kernel)
  have b8177 : Scope 8177 8185 :=
    certify 8177 [
      .solve (.binary 0) [(8171,7623),(37,25253367764814749390887719202129159224298672488790377035044807590921643493530406907505658126275440014879373352597777431360304682542474466652923019206880222992605948192294729926054210422498622787352951604863983564836071588681911435859733599064039579904895013908214397745759129311612401699343428626745149198292362864696838889801033746663882219843312)],
      .solve (.binary 1) [(8171,2697),(47,674888338005398445925256800236227539616516612124099043812881119818018808935146786973205806671853126626426376260506711198990684650710510200588947111928328084508626829529933278000025157881826938234964687700494542061176459517975410663615094222905431434590142259560355643308314160133279329236810)],
      .power 8179 0,
      .solve (.binary 2) [(8179,4771)],
      .solve (.binary 0) [(8179,1309),(101,1573867804207922288823968234502917115626567126885576040832554729681663232167377708234015256518987207873849242821885513513368935943543830377990729518426586777959752)],
      .solve (.binary 1) [(8179,2133),(4091,1462346)],
      .solve (.binary 0) [(8179,7966),(167,602114825427089090809766811997785063214831373858983179165859046263107472886171500981439557021783701736187692)],
      .solve (.binary 3) [(8179,173)]] (by decide +kernel)
  have b8185 : Scope 8185 8193 :=
    certify 8185 [
      .solve (.binary 0) [(8179,4843),(1637,4670036257816993)],
      .solve (.binary 1) [(8179,3749),(4093,15362219)],
      .solve (.binary 0) [(8179,2681),(2729,5337672119)],
      .solve (.binary 2) [(8179,4020),(89,208014592583105957434233092074844520558795898740889185582849870078181967099896030370399064514860553071435328760046642211570969680036944499950948144894814748639646447626282142244113)],
      .solve (.binary 0) [(8179,2632),(431,4390382822668569058829016571596655365448262169994)],
      .solve (.binary 1) [(8179,5170),(13,561758751678850165364087020549160529759462367346845268589576527164974690030689670760392095122533327520299801738166427560756550540300614228056418951954136130724972608673058386217434525744455962409676334099765884871719697042040869791161045430614822566167721479162458158051653619046985149215619366158119135829807012244607043879592313437699037229296058064925768817148762693774176664178723456581057020874373383648862501463725736459046482505083708654422752651118067804979141193887158526681629579775264482032861914541425348721641793937285064914456623833345430489610402949407321420737844575003151912559988521229440974537750864566878735107523817202359321644479364220836067600259969220176043519971886418501240889)],
      .power 8191 0,
      .power 2 12] (by decide +kernel)
  have b8193 : Scope 8193 8201 :=
    certify 8193 [
      .solve (.binary 0) [(8191,4560),(2731,12228483175)],
      .solve (.binary 1) [(8191,4117),(241,972489294010437098172383221515585906913907021315992182626698652483044169080163798)],
      .solve (.binary 0) [(8191,7645),(149,253490917232873294673725733052062451824085787324507634135671684990174108228094704271999390203295135972617110484406403260)],
      .solve (.binary 2) [(8191,7058),(683,1087370176097783813293007860598894)],
      .solve (.binary 0) [(8191,6947),(1171,2388447187899924064823)],
      .solve (.binary 1) [(8191,5058),(4099,9973382)],
      .solve (.binary 0) [(8191,5580),(911,108022193463110404145602500)],
      .solve (.binary 3) [(8191,2536),(41,35159887641672211824959390388017715900918016191885151308884204450522092185581375067723482909463425391848513108756275561384310524806842942285103915807254887179184934345861547060243714852867559145949946727333480382929364994342921115926520124348177343323237687874580815720328506792979847940671468039962834408695307171517494807)]] (by decide +kernel)
  have b8201 : Scope 8201 8209 :=
    certify 8201 [
      .solve (.binary 0) [(8191,412),(139,1704234763181673636321027040093737304676637300220986996098587031886379774357367174862169878063961764112661239013674557018617302)],
      .solve (.binary 1) [(8191,4108),(1367,1688599855902445024)],
      .solve (.binary 0) [(8191,2853),(631,636957446948571059298087848885312325)],
      .solve (.binary 2) [(8191,3367),(293,362591592073227033389854744444229987280843375331008411374072535048196)],
      .solve (.binary 0) [(8191,6697),(547,74605003417079899275512425285365490904539)],
      .solve (.binary 1) [(8191,5105),(373,225893744484701467473073025902798427063007552457381527910)],
      .solve (.binary 0) [(8191,5199),(283,120275852391176383261305024057719229683915723947513083057542735308558477)],
      .solve (.binary 4) [(8191,4980),(19,1667183030935673205268622770148215095490596903281188183396410829250024807285310129051820303577444228843515321863193921406312911122574019316522021960599683198386579230425709703916231040452843477834745282447429796224630313041049624458503969475393867601087274368431213899923062696999715581526699771342264060862752725664757968861063109159128346809128036218648222064397545475282502323019752541640597589175602982994467315627374240898164394659373608700384546061798063212478506176292728487084476486941238725606199128496918568877316740585103902638373226222459781)]] (by decide +kernel)
  have b8209 : Scope 8209 8217 :=
    certify 8209 [
      .power 8209 0,
      .solve (.binary 1) [(8209,684)],
      .solve (.binary 0) [(8209,7789),(17,1192285066294119282282170241291541099151620422404028519065619051575994209380640862852687040822841313114100122197890767422226153980065376661946060493872818676463599544309891487012487767428092920841239219034164408315681938270434511295982584173258022942891179402900607536259428381744571166285153335992120733841635986826524364767197205776402810662839021272669290031967771460169812494850207944934991712579463128749866969172778386753487925720463559624780278014480089175655208318375782853981779741911649863964321438382389464981585223925534782890519610921783201210314776240947365913381643475363146331901)],
      .solve (.binary 2) [(8209,4622)],
      .solve (.binary 0) [(8209,3258),(191,120034417009947045729195905181461689892206179717084059047576252580161831752553526127573307416317682)],
      .solve (.binary 1) [(8209,6801),(37,1476191807)],
      .solve (.binary 0) [(8209,3689),(53,449187095206591491932352167165421377171033620741839694515268507893908178189793080581507872261335519848732252643496230726708283286084375962453387133044478948715031885554754519388508119420710823540305584818441924935694010721203980407476680922521205828248380369815797879)],
      .solve (.binary 3) [(8209,947)]] (by decide +kernel)
  have b8217 : Scope 8217 8225 :=
    certify 8217 [
      .solve (.binary 0) [(8209,575),(83,3293487613297890815927499551547942553105549837456697936015400934719484625580226273101738338836049890523617854448093368286229716447347954589819415831356184291765943069776522604337564076945706)],
      .solve (.binary 1) [(8209,4318),(587,182294205491272065177544278264102722388)],
      .power 8219 0,
      .solve (.binary 2) [(8219,7534)],
      .power 8221 0,
      .solve (.binary 1) [(8221,685)],
      .solve (.binary 0) [(8221,6240),(2741,742303877)],
      .solve (.binary 5) [(8221,550)]] (by decide +kernel)
  have b8225 : Scope 8225 8233 :=
    certify 8225 [
      .solve (.binary 0) [(8221,5920),(47,35244168762504140359212643800617811158217426897676437652269774751592196446218925138636043114806998352009378439836282313684347305708682634252860225874790077816443565428081040000245447828251140510880583703864419642549212248077705002342348534304313393926646961118768882181363907458683557522190986)],
      .solve (.binary 1) [(8221,1688),(457,416321262070974426766437805672718653612585718432)],
      .solve (.binary 0) [(8221,7983),(433,30837668858441655742328137551891041332451137079945)],
      .solve (.binary 2) [(8221,420),(17,28376384577800038918305361001625657127220843259533032805244499860314281684710129762287152020417245346215533906357605913883025647670205647716309569499443008154596251737749583237673184842668397232172941373813698519327558289848318457746051418286993489680051760206811694884470245632893142780766270988023314816714670527653338066534863073066109657582802929330136245172863839950522478998439854300320041453101886985764352706002445054779115771962587749021008469903599132544154090950504271261473167635875173918226398989241118893124305829688083019901638407741972207357604120455729743736584334645354600152746)],
      .solve (.binary 0) [(8221,750),(211,862142190224067322338236751070285233665638128490782946989889252627992407903019545943947320)],
      .solve (.binary 1) [(8221,3151),(823,42471132186167389289286215644)],
      .power 8231 0,
      .solve (.binary 3) [(8231,7545)]] (by decide +kernel)
  have b8233 : Scope 8233 8241 :=
    certify 8233 [
      .power 8233 0,
      .solve (.binary 1) [(8233,686)],
      .solve (.binary 0) [(8233,3031),(61,1872832404006310963278961015710904288264191799787062216586647060214461891373554403621557571219089589333382492832572219491574220610503102193280939755854678568442863275325333251680162512926290551486060472257281785592041862444331939917841281571)],
      .solve (.binary 2) [(8233,2235)],
      .power 8237 0,
      .solve (.binary 1) [(8237,3432)],
      .solve (.binary 0) [(8237,2787),(107,1026404043958845007751133985765950800036669623959474481811246741752758593446302108600583586064975110169758816459052663470970717785151567065347044877930998681)],
      .solve (.binary 4) [(8237,398)]] (by decide +kernel)
  have b8241 : Scope 8241 8249 :=
    certify 8241 [
      .solve (.binary 0) [(8237,947),(67,229567035549274371492217836628854417556485226460631721201281296357257806923574462452991387438353051810730157894055993768783590952882726774798940458906526329243532161134092068222510518118621740825076612660111059488067987366064)],
      .solve (.binary 1) [(8237,582),(317,11684893974904746532347377889824392147323389836058480517116676274)],
      .power 8243 0,
      .solve (.binary 2) [(8243,7556)],
      .solve (.binary 0) [(8243,5578),(97,4644905991914734398247117767018928089205935340572913682097431363945752005531621536729307164373673490807035174215457403031219881036372801632992937659172883635551210638258)],
      .solve (.binary 1) [(8243,3107),(31,4387520531173356027814748018521540025542371116323337787166252312338286411625683021140919208047434054410563086316257898332112674849412012160435100860144032893603159327555102082505580191711492136295483464134046822705272823842440351430954955502243266136087592083731797594819621836503673519670741344216957370443004516729554670741844890764776869531347571346984443208047355728050054321482923078617436264)],
      .solve (.binary 0) [(8243,2221),(2749,15792764300)],
      .solve (.binary 3) [(8243,7414)]] (by decide +kernel)
  have b8249 : Scope 8249 8251 :=
    certify 8249 [
      .solve (.binary 0) [(8243,6018),(113,6632052123286768918495856016835051430844078317707886865587571354886263458213693481036454530702767907990936667501326744338733324141752142222505524484)],
      .solve (.binary 1) [(8243,882),(11,10072126775829606284551249282969173401839994225184011996582407431594995442066453264169941050313349354046609235317698982771076611029807754874843954359318002001630690367073764438106439129658464462718819210304613742316905517474289461579277038766046492522783595380647856318795214488991679214513973790010658844804251764402893774193446115927529544568521303584324304169754580392187774967222412750591026195819505430288024908943980623977680202032677563877988314642825796120268667128604892983936170128922590764731639284814119666212793814820041338898322289661977047579888547443527511656735269603816378086186824507441933037386153131499608296314231839884158285975826429835768766516948271056294680795074976723986092379930254250390498513990953737843255880289423331299854603096459774923808060599630)]] (by decide +kernel)
  exact (append (append (append (append (append b8001 b8009) (append b8017 b8025)) (append (append b8033 b8041) (append b8049 b8057))) (append (append (append b8065 b8073) (append b8081 b8089)) (append (append b8097 b8105) (append b8113 b8121)))) (append (append (append (append b8129 b8137) (append b8145 b8153)) (append (append b8161 b8169) (append b8177 b8185))) (append (append (append b8193 b8201) (append b8209 b8217)) (append (append b8225 b8233) (append b8241 b8249)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block8251 : Scope 8251 8501 := by
  have b8251 : Scope 8251 8259 :=
    certify 8251 [
      .solve (.binary 0) [(8243,3931),(223,245169271772348690009769509724189428150134253025317540039406558667466081231519605682686)],
      .solve (.binary 2) [(8243,3936),(2063,2606815654369)],
      .solve (.binary 0) [(8243,3679),(131,13675981553156646676713917205568130692128958040602878391892899542452001952036996667629321467593590025110427917286389652968192363204340)],
      .solve (.binary 1) [(8243,3364),(4127,10898469)],
      .solve (.binary 0) [(8243,8083),(127,50600920170355010626348732579452469433979670521135911242249706205149419374725982944326749870462487756845167127533348572595428794716741244)],
      .solve (.binary 6) [(8243,5910)],
      .solve (.binary 0) [(8243,6846),(359,14787636142790485284136523051072385602925162642937310803691)],
      .solve (.binary 1) [(8243,4482),(4129,13691780)]] (by decide +kernel)
  have b8259 : Scope 8259 8267 :=
    certify 8259 [
      .solve (.binary 0) [(8243,6702),(2753,7962637123)],
      .solve (.binary 2) [(8243,4396),(2753,20328891815)],
      .solve (.binary 0) [(8243,79),(751,7848442684457362213328010820556)],
      .solve (.binary 1) [(8243,847),(751,27359226864809076559721597884359)],
      .power 8263 0,
      .solve (.binary 3) [(8263,4820)],
      .solve (.binary 0) [(8263,3496),(29,272254304925136161184382907201983367908928141224511980288985366102547872135000425920765011531824550432924881643511780690774101238974063356242464653895452422737906824827677830601980318177846541126386236366127858296613762901814770947759270329411272929759715188959034220952380937668457173208637465256281864398762940852575693530721631745165820983540830108044223307963755273496527915615460777059933521763386458569623250542)],
      .solve (.binary 1) [(8263,2216),(4133,10964264)]] (by decide +kernel)
  have b8267 : Scope 8267 8275 :=
    certify 8267 [
      .solve (.binary 0) [(8263,2524),(1181,973262835304377647425)],
      .solve (.binary 2) [(8263,642),(53,95227664183797396289658659439069331960255499778154130710110646593667100373923113731207292702388068168019360796441608252790998757770864586765085274758038216610084076973699814916979308600872874131439661343406486063051452272561359066809272956013904798757624884567475221261)],
      .power 8269 0,
      .solve (.binary 1) [(8269,689)],
      .solve (.binary 0) [(8269,2423),(919,99002168199000505398412622)],
      .solve (.binary 4) [(8269,2713)],
      .power 8273 0,
      .solve (.binary 1) [(8273,3447)]] (by decide +kernel)
  have b8275 : Scope 8275 8283 :=
    certify 8275 [
      .solve (.binary 0) [(8273,5211),(331,281083272515001834750896116291931519355267506392040615110634697)],
      .solve (.binary 2) [(8273,4151)],
      .solve (.binary 0) [(8273,6291),(89,15262143152388696519525434938716300121478197041072114211413775575998668365784537621882225724929691046132785878549201860792929201911949945573247751862756031657836561413498314330515429)],
      .solve (.binary 1) [(8273,7439),(4139,16852)],
      .solve (.binary 0) [(8273,708),(487,1960496471019840310875520702716107883389480229)],
      .solve (.binary 3) [(8273,665)],
      .solve (.binary 0) [(8273,3463),(13,2946365038601197114963884703899802764086164525653942059)],
      .solve (.binary 1) [(8273,1826),(101,35822117909859188996331446013474845899331443338691420873033921704483995713900568117781950718722972962335995297387589628335334571483008690289790041855752332709388524)]] (by decide +kernel)
  have b8283 : Scope 8283 8291 :=
    certify 8283 [
      .solve (.binary 0) [(8273,3419),(251,14890821095455389474752027607690518650201466735160499166382987628159253554071645)],
      .solve (.binary 2) [(8273,6006),(109,57065989505599189126685777638263065048845927695764564334264882727996844874436259113791652831373050089066259139289796138939619333378993475365940460374078622)],
      .solve (.binary 0) [(8273,3137),(1657,1216260647073569)],
      .solve (.binary 1) [(8273,6423),(1381,5079732008181248706)],
      .power 8287 0,
      .solve (.binary 5) [(8287,4834)],
      .solve (.binary 0) [(8287,1253),(307,5800888268016324426588845563648984741073729476661331497850677976773)],
      .solve (.binary 1) [(8287,2124),(829,45329080180101572089920313751)]] (by decide +kernel)
  have b8291 : Scope 8291 8299 :=
    certify 8291 [
      .power 8291 0,
      .solve (.binary 2) [(8291,7600)],
      .power 8293 0,
      .solve (.binary 1) [(8293,691)],
      .solve (.binary 0) [(8293,2407),(79,13066051319619272258325597664066790922539390787103315813756280097611038245846993235709323973754399786804278255445847343528326182064199735119636835209690680967759745838546681354343267274085612935234375)],
      .solve (.binary 3) [(8293,5867)],
      .power 8297 0,
      .solve (.binary 1) [(8297,3457)]] (by decide +kernel)
  have b8299 : Scope 8299 8307 :=
    certify 8299 [
      .solve (.binary 0) [(8297,3729),(193,148794444535208727878111410709410934449307356173431541435306339411797398890545617456364947825920704)],
      .solve (.binary 2) [(8297,7420)],
      .solve (.binary 0) [(8297,7262),(2767,1049608566)],
      .solve (.binary 1) [(8297,2598),(593,621326959539359778245147695488852846521)],
      .solve (.binary 0) [(8297,1169),(19,112967762338203905938979291371)],
      .solve (.binary 4) [(8297,5974)],
      .solve (.binary 0) [(8297,5454),(151,275992654970816013714814212972914471958671749978587795316602434727817357815817107852453623329053383671158690670522549922)],
      .solve (.binary 1) [(8297,4096),(4153,7246751)]] (by decide +kernel)
  have b8307 : Scope 8307 8315 :=
    certify 8307 [
      .solve (.binary 0) [(8297,2401),(71,2172866570888398527647701708825858600500228850280623010077569180163069010216356978618707931431310681094744634475156566302246342678555292254455167566624188472988822502598130021935978040952433375187560836574947719303039)],
      .solve (.binary 2) [(8297,1137),(67,10119073277500909796038549377719240773871387827366970474278121045608229450348032635227960455897901727435078692321307098713508222644328483247067950924958088244802724211021504432827169676450005278957449276437026270093305398085557)],
      .solve (.binary 0) [(8297,5834),(1187,2261724695431804543292)],
      .solve (.binary 1) [(8297,1164),(277,3767780109569181405033412921134395272901863364971245022582676678765585551)],
      .power 8311 0,
      .solve (.binary 3) [(8311,4848)],
      .solve (.binary 0) [(8311,5108),(163,32485472874272979255392802478411743393589472471439696491733425957420276506322237524910287316834702901957797383598)],
      .solve (.binary 1) [(8311,3338),(4157,2026176)]] (by decide +kernel)
  have b8315 : Scope 8315 8323 :=
    certify 8315 [
      .solve (.binary 0) [(8311,4802),(1663,7976129438714237)],
      .solve (.binary 2) [(8311,592),(1663,7510029957809680)],
      .power 8317 0,
      .solve (.binary 1) [(8317,693)],
      .solve (.binary 0) [(8317,3301),(59,2462134208343124401720967862022529240518036588861394090430740554718607141776183429068179951343999984170087971663755542262759781503601665866939227304583915551141536277193361008632840312669642967011121212387111327434483419645087586817314637695542265585)],
      .solve (.binary 7) [(8317,7014)],
      .solve (.binary 0) [(8317,7047),(157,201510961041724082313743220274767097766597526438059605997474646640023546586914409019267529437248441246137401849496354)],
      .solve (.binary 1) [(8317,4592),(73,114982877339647218139082291345315556346751837998867012840747835195566441085832348277631244197915548473589575437995946464901172139789918531739719747971367045437970181595432867015326329171609075396440389674578958528)]] (by decide +kernel)
  have b8323 : Scope 8323 8331 :=
    certify 8323 [
      .solve (.binary 0) [(8317,4312),(41,969301846460676204475210442822369963553598022670795857326090424532835608789625866481246947654282601035229177662556052088497206169028602320708544064837350390132349292183174271888904011385165645554522656624203451014068650203516129265377066239380240169286596346690076094087287189989784990665298688256958553459631529805585302681156)],
      .solve (.binary 2) [(8317,2466),(2081,11953708267193)],
      .solve (.binary 0) [(8317,7277),(37,14080427332234385299599507127869262735453796198001621469138201062444623309071330933584766303490516768800983340575753573587799677759298158004131435654987633680402684929472896909685206825471242268760956958483680875572072997063246687670691624115374821819786832862159264294312115562037574205291649738534848572375131863619101220462854660733719808327760898729)],
      .solve (.binary 1) [(8317,6901),(181,17915391229953509548841062207887693506765240634584230052901312842487504561606271193561947106832947822349)],
      .solve (.binary 0) [(8317,7945),(757,10668023190057708665409628691879)],
      .solve (.binary 3) [(8317,1985),(347,3329333332223706302023541276592659967005435680708651214968007)],
      .power 8329 0,
      .solve (.binary 1) [(8329,694)]] (by decide +kernel)
  have b8331 : Scope 8331 8339 :=
    certify 8331 [
      .solve (.binary 0) [(8329,3025),(2777,17141152246)],
      .solve (.binary 2) [(8329,3281)],
      .solve (.binary 0) [(8329,6933),(641,385747980795887326444522742183800513)],
      .solve (.binary 1) [(8329,250),(463,688483891636827838517378035067369890170949762726)],
      .solve (.binary 0) [(8329,1701),(1667,7637601473603244)],
      .solve (.binary 4) [(8329,3954)],
      .solve (.binary 0) [(8329,3395),(397,421669930820495405969969842949631299861727194849968781)],
      .solve (.binary 1) [(8329,7478),(379,231476225087424210037976829611123493662576550803135662915)]] (by decide +kernel)
  have b8339 : Scope 8339 8347 :=
    certify 8339 [
      .solve (.binary 0) [(8329,3865),(269,1558866874567843773798313394690192960138582786589157388496080584943134637591)],
      .solve (.binary 2) [(8329,2277),(139,310711801254453412723266260297259216829680369792129779012344552741495120137575755424218325362522081852264749517684835904781473557)],
      .solve (.binary 0) [(8329,5085),(439,67046808903599841007001136152606878238257238875611)],
      .solve (.binary 1) [(8329,6252),(97,202750146547078156483486690530376211093839077616007682223552879036232075031838554982530783162018621800026471473661235364836745816463988460223885143348297981269098808499813)],
      .solve (.binary 0) [(8329,2635),(103,8938348067401364949707289256791252862367944186598452623438158412689662586315464570912137983298609769818821373588172963809477777167394517370452440096825748792176706)],
      .solve (.binary 3) [(8329,1961),(149,34472102323709528283085919072445008346745603640931768310086669115545542072567712262323945828643858771017832622027732858459)],
      .solve (.binary 0) [(8329,7228),(1669,10523168018426535)],
      .solve (.binary 1) [(8329,297),(107,40269251991318685804102823374884136388105338246672697568535153980691356223908510181610345987841093455955336511654617949579819473997670489070201803973135590953)]] (by decide +kernel)
  have b8347 : Scope 8347 8355 :=
    certify 8347 [
      .solve (.binary 0) [(8329,4639),(491,1422868788418957339892738384993724753054021850)],
      .solve (.binary 2) [(8329,2486),(2087,1935188383179)],
      .solve (.binary 0) [(8329,6785),(2087,13627534846650),(11,456878404762446912374788642059534619877811530792388347076936247205442403)],
      .solve (.binary 1) [(8329,7014),(167,367778143544007428714672781105690281088470969034055644444896910335651024877087707599506081560833641551085716875)],
      .solve (.binary 0) [(8329,7808),(1193,2188282961941401879455)],
      .solve (.binary 5) [(8329,5626)],
      .power 8353 0,
      .solve (.binary 1) [(8353,696)]] (by decide +kernel)
  have b8355 : Scope 8355 8363 :=
    certify 8355 [
      .solve (.binary 0) [(8353,308),(557,82748804207251601326343643543515101006764)],
      .solve (.binary 2) [(8353,1645)],
      .solve (.binary 0) [(8353,7759),(137,14574933928057627010349428596697588814581189941971376758439496377163991820415779027279831598352357638738186381164589391361009057625)],
      .solve (.binary 1) [(8353,2142),(199,2721826108920138854361794113847055188178031566704198074757257296508651254387699095948890520956209)],
      .solve (.binary 0) [(8353,2130),(643,539493737335294050782541052967341460)],
      .solve (.binary 3) [(8353,6529)],
      .solve (.binary 0) [(8353,276),(929,161811610057463110514357262)],
      .solve (.binary 1) [(8353,6581),(113,23232078587873551521490983626973155285345480224660136734668583772156204623687786334301055973528698243884679248432533254421953017015852498288516343314362)]] (by decide +kernel)
  have b8363 : Scope 8363 8371 :=
    certify 8363 [
      .power 8363 0,
      .solve (.binary 2) [(8363,7666)],
      .solve (.binary 0) [(8363,2067),(239,57200803862622116995104131421726349483398424365339235444646674988454693151860416624)],
      .solve (.binary 1) [(8363,6044),(89,1652424668791878112900615316507548770716941470774904878998958501366721120631092591869701399000022619730959514971954129871845028874403582702488520846120739646933498461585080333211526561)],
      .solve (.binary 0) [(8363,1980),(2789,7340416543)],
      .solve (.binary 4) [(8363,2802)],
      .power 8369 0,
      .solve (.binary 1) [(8369,3487)]] (by decide +kernel)
  have b8371 : Scope 8371 8379 :=
    certify 8371 [
      .solve (.binary 0) [(8369,3040),(761,42057644639934890717052135698992)],
      .solve (.binary 2) [(8369,4493)],
      .solve (.binary 0) [(8369,3219),(2791,466823792)],
      .solve (.binary 1) [(8369,3240),(79,874606267955063264296450541650119793254578375819699783093654451940579901044191531995431406818174669792160741160462165701207561468998645369653321796337781655570193565161711817373261580355413710237727466)],
      .solve (.binary 0) [(8369,1988),(67,1355955819185121912669165616614378263698765955189271937987584204673540246730259035434894615086604540714208280459042829968445984879330100772085227805745200180952317225151550117853044589906403796395717247977560864278026691335197249)],
      .solve (.binary 3) [(8369,592)],
      .power 8377 0,
      .solve (.binary 1) [(8377,698)]] (by decide +kernel)
  have b8379 : Scope 8379 8387 :=
    certify 8379 [
      .solve (.binary 0) [(8377,6473),(19,332710873794646260810720376432718911116427606585018337372728944269223656028253213190958997412673009017828199588536888377866645094106835181142077801756501545224749523417930039579828795671435289288321575577103908866168966080431678358696016228915257082724738873202515588022363775425827463296866398555675320462911998856836176758631206724052174286817406532552803846121000541412086759237052322634274467565361452005618794859006600564243349989028975408611563823758664100531792602912949819646142403615519434971404271391559944025085838021416522960397502369972337804058820452)],
      .solve (.binary 2) [(8377,409)],
      .solve (.binary 0) [(8377,2504),(29,29624661083346890426419726948168722625009662155915835670669551801358010074271321031134057989500099220073118737127741490016565726976915213118020814000690003776809877415297159298652992720521283863278853489885438322913739912895575395473099722113758627221616285071121794271513450620738789086486521306201697835240870763249325851745795346484815976867418831032154566110768309124289820426151350200236858523323968385368057925545317)],
      .solve (.binary 1) [(8377,8065),(127,1564589524353031398481596997608291662891627447555114564461683169710323139129277984812961070553370950416341297807526362806105948520062549636)],
      .solve (.binary 0) [(8377,1057),(101,5200923744037681002404871818081379189009183929736260668003612505479008652371405246493508453416449231287873514216240527447572160676275726745289764847236690928277677547)],
      .solve (.binary 6) [(8377,7321)],
      .solve (.binary 0) [(8377,1190),(43,1955346040596368760793092455447463686346626463242478054812546315459583402728795618343010862049547251855639846974110910414401587726945343999978077784936838053656093848157233849775660944638526341671506572056506606579674977355266048713156184409342187621056454513957532406737577892298176916772067512460052400980379819819547)],
      .solve (.binary 1) [(8377,3491),(599,323935211656291406764723253548759816358)]] (by decide +kernel)
  have b8387 : Scope 8387 8395 :=
    certify 8387 [
      .power 8387 0,
      .solve (.binary 2) [(8387,7688)],
      .power 8389 0,
      .solve (.binary 1) [(8389,699)],
      .solve (.binary 0) [(8389,1833),(2797,11346864019)],
      .solve (.binary 3) [(8389,6073)],
      .solve (.binary 0) [(8389,1297),(109,2585922872764961008403637541742864509460625015390233760559712780116650658544634803950751974940340618718222047855877830644044524219713566438192794937201274931)],
      .solve (.binary 1) [(8389,4048),(1399,2248159734742259622)]] (by decide +kernel)
  have b8395 : Scope 8395 8403 :=
    certify 8395 [
      .solve (.binary 0) [(8389,2941),(73,9967578171827182606788969420967177920143754245533926046157649725583699373613427434949382941777976506677258606074774186441293591120072792645587039227158404032887348129077007976880759868083216548913845636180377592991)],
      .solve (.binary 2) [(8389,2631),(2099,11098301842669)],
      .solve (.binary 0) [(8389,1042),(311,2016728380770635701854505513214048897604619994642392450585410057475)],
      .solve (.binary 1) [(8389,7420),(19,7924562142950510597550045769531755620649972533524204876227001981621430417497501943416557419055227061719881657564267207112010480634696400911960144139630789450376381462106272975929077486533458517316386290646276740008225076931832323460208346046216087189794079990587078752134204185376847891555767982273788420430298240822527296875197761142554915646251292405577645221965129517097434637543302578570598321258064430535339788930484655337014867286268029871698850593152979647875131171492457963363972760026010576493495008220522615909217697157921371969748965788252912862789707554)],
      .solve (.binary 0) [(8389,5459),(227,387488362093991714735055892450493176897524279612414832868258654628064357035066696428957)],
      .solve (.binary 4) [(8389,2557)],
      .solve (.binary 0) [(8389,3201),(271,1357453272514926340787347459378558891908364410508541924007537290178365230737)],
      .solve (.binary 1) [(8389,3995),(4201,13336321)]] (by decide +kernel)
  have b8403 : Scope 8403 8411 :=
    certify 8403 [
      .solve (.binary 0) [(8389,6683),(2801,399142380)],
      .solve (.binary 2) [(8389,5374),(191,5120638328054455656097279173042194231857761481743397123015911386139126743061004010886202018429648155)],
      .solve (.binary 0) [(8389,1800),(41,107769844)],
      .solve (.binary 1) [(8389,4951),(467,746639282273412906734711571712420766792742534032)],
      .solve (.binary 0) [(8389,5730),(1201,2252057319964204556688)],
      .solve (.binary 3) [(8389,1392),(1051,1410802217309027594296407)],
      .solve (.binary 0) [(8389,1471),(2803,1739119820)],
      .solve (.binary 1) [(8389,7306),(29,178740689420663)]] (by decide +kernel)
  have b8411 : Scope 8411 8419 :=
    certify 8411 [
      .solve (.binary 0) [(8389,3617),(647,1577470381415882873528879553739789437)],
      .solve (.binary 2) [(8389,4173),(701,10681056926688111765711507344105659)],
      .solve (.binary 0) [(8389,2113),(179,5677098684156234591161062184298143355018184848997477866846937262022937830768625224047869926890858212859310)],
      .solve (.binary 1) [(8389,8020),(601,337319877717624636870421144316004161180)],
      .solve (.binary 0) [(8389,2617),(601,443654573428383470292401851466240142895),(17,555721434191930948244370749573171799120277468838277439751075919008754832475375220429475652837647624141272343329412393991794468886086613382510640513385457755283047827374703722850196427278256391145340158172209765439926342143625582992622941024794070934053250708836458962179916320511617869095712472834136094280120462447518222696454295960244601631645239653895301293589000325273862978485919229699387048439291116714420985092167012485202418568619693299548939670706301527732746732722645853853101132307057027562193314091768698662085188794713491019509842773670481096865405803892365088424225430278568851010713481807545663)],
      .solve (.binary 5) [(8389,4419)],
      .solve (.binary 0) [(8389,6488),(443,63540129292064007090634233760628010329831501680121)],
      .solve (.binary 1) [(8389,3863),(61,399970004763879716031298940128667847742463117875449270434204413373909737704896426214114051699881303688612341828073381884750684830276762105100326158458295105442332034594746620597581693872029246736426729677898387458134330430221708687953791743005457)]] (by decide +kernel)
  have b8419 : Scope 8419 8427 :=
    certify 8419 [
      .power 8419 0,
      .solve (.binary 2) [(8419,4911)],
      .solve (.binary 0) [(8419,8154),(401,624740920166152619061318929760180808066042231399357965)],
      .solve (.binary 1) [(8419,918),(4211,5616353)],
      .power 8423 0,
      .solve (.binary 3) [(8423,7721)],
      .solve (.binary 0) [(8423,3322),(337,181909817571305953825538885021570219870334580669870311617812021)],
      .solve (.binary 1) [(8423,3026),(383,576046207720842228019794841484353225151681959799890889058)]] (by decide +kernel)
  have b8427 : Scope 8427 8435 :=
    certify 8427 [
      .solve (.binary 0) [(8423,7582),(53,136590)],
      .solve (.binary 2) [(8423,8216),(43,107522722547764684948572828622604501131471410838972282460113011706107840918363168635364592885690952533437583906168640535724622754865078517078054056959181340655881017313422873708855945333064932635174624138452651623481600533826088429676934544422097871566590379699276367937762439820643110638006211406600154726820953328982512)],
      .power 8429 0,
      .solve (.binary 1) [(8429,3512)],
      .power 8431 0,
      .solve (.binary 4) [(8431,4918)],
      .solve (.binary 0) [(8431,6795),(937,120009270158420009422063027)],
      .solve (.binary 1) [(8431,7513),(4217,1910871)]] (by decide +kernel)
  have b8435 : Scope 8435 8443 :=
    certify 8435 [
      .solve (.binary 0) [(8431,3487),(241,146184431217519558628942292561485497575428196931952248788361157370506149909597420289)],
      .solve (.binary 2) [(8431,530),(37,2558391698667087014208386412156274187227901107106627631771858781744835429765717613023152399368467775189768789797528009374161355568273764756057395312509596065681145633429001494663094473302041691285510348944979589558174139290742267683335661150023878760119539439909238542222557356595304736990569530033737755436458340381326756505719981835619459149648189942849073)],
      .solve (.binary 0) [(8431,6385),(59,6797492595078698116989957523560247762014260451637120933463445687532890920732865357868540310164277092393625281315579797485006763366139412600911413837013848189912718346409730253991894894477776109515420117949807360545725323460116991999080584471598817376146)],
      .solve (.binary 1) [(8431,4288),(4219,6908910)],
      .solve (.binary 0) [(8431,6998),(97,34963136382340588762485704855904875513070916495560435867883785362692464494353314262135782361309377722017810585990532397887372833708663189592475747963738016349088147358056945)],
      .solve (.binary 3) [(8431,7994),(211,217204136136956718098643089635624059856883216623550454023315505461010843414824336854269211791)],
      .solve (.binary 0) [(8431,6761),(367,44689494811943353855859963061003763525096054270795271288040)],
      .solve (.binary 1) [(8431,2735),(67,114469790255607991867530961354585813021449821906321432252878704090984639380770446957499844277916126117293168278339208511405095162965199959803819480161205989504292611430420710308464779734707013692485150630375242297103638715971697564)]] (by decide +kernel)
  have b8443 : Scope 8443 8451 :=
    certify 8443 [
      .power 8443 0,
      .solve (.binary 2) [(8443,4925)],
      .solve (.binary 0) [(8443,6578),(563,130141544911275217205533723038810736770263)],
      .solve (.binary 1) [(8443,5985),(103,854889147303601976261290022488820541622191233275380575913120759143288499062607795966126523128425339084998006494843227818818115860982067725028118695673214706484569984)],
      .power 8447 0,
      .solve (.binary 8) [(8447,7743)],
      .solve (.binary 0) [(8447,7950),(71,3089426262111091968096351792470869699776831440820895015451809947521266030275306368759599870731010431560638345971598238025659677687910483186687812603120050152779970661504939950687699126438586861803278532140401897938450918)],
      .solve (.binary 1) [(8447,4801),(13,7660564743432474004339428721319918484040097702161317631)]] (by decide +kernel)
  have b8451 : Scope 8451 8459 :=
    certify 8451 [
      .solve (.binary 0) [(8447,2187),(313,8457942036797226597632820488508684268732353247944121904222874785952)],
      .solve (.binary 2) [(8447,2308),(2113,6049456924613)],
      .solve (.binary 0) [(8447,1084),(107,17235239852284397524156008404450410374109084769575770379290657109825999102907005970544706202382598814454310394848508235383747501208827653234198744631465561459692)],
      .solve (.binary 1) [(8447,817),(1409,6743231442573277707)],
      .solve (.binary 0) [(8447,1648),(89,101025340933065766600218038516193768579450131692366920846338360976555742955858819322602739113834290792320520573295208097856840310581943573051754461900937367395173170721862197765332329601)],
      .solve (.binary 3) [(8447,5385),(151,82716420890682581428884265188109746608588351657766772676058200418371506158891817563487596476594209903394677877898142590270)],
      .solve (.binary 0) [(8447,4510),(2819,21033290569)],
      .solve (.binary 1) [(8447,3890),(4229,4605371)]] (by decide +kernel)
  have b8459 : Scope 8459 8467 :=
    certify 8459 [
      .solve (.binary 0) [(8447,4195),(769,14834514336545429360395889461284)],
      .solve (.binary 2) [(8447,1907),(47,3031152799329635027851293796027916435583610411928851105567492528282540693033673649926668537351833477846855043376860252272607515289121304050535654387380664768325138575895263138918591804111299585413724435406143863288458026652484234631487852101289579063495009320670922141127197143945659502080504084364227)],
      .power 8461 0,
      .solve (.binary 1) [(8461,705)],
      .solve (.binary 0) [(8461,3761),(31,93885823004204497042622391275122178795518708385797162779480425191989498907285128467494141418297574937199994007304024965863410089006866777072474393922759450964430260885258829897902738996725732725697379846630499861760235516324346208501674949403544513312087381526553830281296125876433240173010456743905648162036969342488882972300288339073754323489704142129706899636878113949202404747499896110969800639684995777)],
      .solve (.binary 4) [(8461,7407)],
      .solve (.binary 0) [(8461,1185),(1693,4186570167854603)],
      .solve (.binary 1) [(8461,3465),(83,2108811013773352134422311141385501005489336667010852154128147987665977569330956017477751065609995491344068260317122831841551034815948439313766044999348499515526384205534219715814922178049914070338)]] (by decide +kernel)
  have b8467 : Scope 8467 8475 :=
    certify 8467 [
      .power 8467 0,
      .solve (.binary 2) [(8467,4939)],
      .solve (.binary 0) [(8467,6434),(941,261395192715212658410520647)],
      .solve (.binary 1) [(8467,8222),(11,1435903557831990122058389187008916445641593556858982160314475952203597822)],
      .solve (.binary 0) [(8467,5207),(197,283218494453756879728034338770507824946183779171548837878751001311301947325165629087252352641740938)],
      .solve (.binary 3) [(8467,4263)],
      .solve (.binary 0) [(8467,1216),(229,541350017458298249758760726410406018893447985180810244647399941513443337309306641917755)],
      .solve (.binary 1) [(8467,6088),(223,42855748681561360264970325421992242312222074341514933523706179784788417851448940157884294)]] (by decide +kernel)
  have b8475 : Scope 8475 8483 :=
    certify 8475 [
      .solve (.binary 0) [(8467,6084),(113,3133332921803203835850122662721766523488792182501657477964753031631594593471015707610851959975122969548373299510447792395676031316164515721568584574261931)],
      .solve (.binary 2) [(8467,7327),(163,4645501203057742016924525255613094618103555944963903119487685751792684788769069993333098392192568153091184839495622)],
      .solve (.binary 0) [(8467,1878),(173,2272656776055654558807983607538204400897204348107459659337675048125008780457232948229530763485759188887981703)],
      .solve (.binary 1) [(8467,7898),(157,24896502533803753741968144436031629144182565312172222669623607135409571507146400160887364660837010001996545637498343227)],
      .solve (.binary 0) [(8467,631),(139,38591338621484409292618472861759232665217384666808171718723366124915088144610371116706253370136864777706517648377747188880455705801)],
      .solve (.binary 5) [(8467,6769)],
      .solve (.binary 0) [(8467,7990),(257,16262887527025917162074635288135038894403540895464508177212556707978014280307230)],
      .solve (.binary 1) [(8467,7885),(4241,9042626)]] (by decide +kernel)
  have b8483 : Scope 8483 8491 :=
    certify 8483 [
      .solve (.binary 0) [(8467,5475),(499,5136220749909883918480367812723482135652283940)],
      .solve (.binary 2) [(8467,6772),(101,753681688646851773087627729115879862476852610339606817672001760032813383820081436677111142319607627872693727955853374607513727599192832524752321701027804409809394947873)],
      .solve (.binary 0) [(8467,7271),(1697,3250662273780414)],
      .solve (.binary 1) [(8467,6080),(4243,15879339)],
      .solve (.binary 0) [(8467,3123),(41,2450917703291927960764332476985518405665999367877809744489876523508167759728799708678039475562011613402490445021249298479537130727258549308988547680936696281464277585507936276405772576295756987225455667834148586049375645784608600193782339937353961151087079074104542124274969291071315233108919746255402578176096239704362029853462300432)],
      .solve (.binary 3) [(8467,320),(1061,585482054251452929431929)],
      .solve (.binary 0) [(8467,2246),(653,592758631572975521774614790786131613)],
      .solve (.binary 1) [(8467,4418),(283,3269734464239757854623711125740762452170417522110751361610649803957621169)]] (by decide +kernel)
  have b8491 : Scope 8491 8499 :=
    certify 8491 [
      .solve (.binary 0) [(8467,2732),(1213,1604293678936411461307)],
      .solve (.binary 2) [(8467,1011),(193,35549912399644786318383561059165406266973576778106878163487483564579719197182644504966661226303085658)],
      .solve (.binary 0) [(8467,6706),(149,922500459430078412433225715061484471424289710340405302341897787957927442798043468655312095365492498430286375933778149655830)],
      .solve (.binary 1) [(8467,5704),(137,1035487017396053512485928041372483521906740756391164428496375650096673974062541030138822106935955021884818811293209872544686068430302)],
      .solve (.binary 0) [(8467,638),(1699,2886982263518760)],
      .solve (.binary 4) [(8467,368),(59,749916159075553556905585372597406967440270075441243078760220286699668523519961922620229693090251817082710049096260408762137828288587615016656345593961315685999176536635692090918827019938475146509452516952464912811394880679602394241971250805524888719115413)],
      .solve (.binary 0) [(8467,5278),(293,7392363929161239463518622250754860623916253559580580582060537015947244)],
      .solve (.binary 1) [(8467,5199),(607,467404199371536462464644880060029351581)]] (by decide +kernel)
  have b8499 : Scope 8499 8501 :=
    certify 8499 [
      .solve (.binary 0) [(8467,4927),(2833,8780967094)],
      .solve (.binary 2) [(8467,2335),(2833,16108595306)]] (by decide +kernel)
  exact (append (append (append (append (append b8251 b8259) (append b8267 b8275)) (append (append b8283 b8291) (append b8299 b8307))) (append (append (append b8315 b8323) (append b8331 b8339)) (append (append b8347 b8355) (append b8363 b8371)))) (append (append (append (append b8379 b8387) (append b8395 b8403)) (append (append b8411 b8419) (append b8427 b8435))) (append (append (append b8443 b8451) (append b8459 b8467)) (append (append b8475 b8483) (append b8491 b8499)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block8501 : Scope 8501 8751 := by
  have b8501 : Scope 8501 8509 :=
    certify 8501 [
      .power 8501 0,
      .solve (.binary 1) [(8501,3542)],
      .solve (.binary 0) [(8501,3577),(773,34224761451701067618576701858296)],
      .solve (.binary 3) [(8501,6260)],
      .solve (.one 61) [(8501,6285),(1063,1423218442638014853850301)],
      .solve (.binary 1) [(8501,4842),(4253,8525718)],
      .solve (.binary 0) [(8501,1551),(181,5673524545384760220411692262284159587651657437299760370857537699320161814149353922430562505298822419076540)],
      .solve (.binary 2) [(8501,5594),(709,9001954190291848876650519410417843)]] (by decide +kernel)
  have b8509 : Scope 8509 8517 :=
    certify 8509 [
      .solve (.binary 0) [(8501,2591),(127,809003563513490113574191217740129195413569754503747082531926513755047475842771904565697032601934185815891399165164283824260114950852432836804)],
      .solve (.binary 1) [(8501,4334),(37,4603249230887592725189444993748440836826649893177817385642359716630708895762257314280385029987608989767878193162157320533972804856153447949752473103744227297359715974790632736834043952979199992132197950473952888962687399262832035989423636859207025638466644145034596532325593685306512419845429286494518303210946210582234493818533749016664542890430951497856003703)],
      .solve (.binary 0) [(8501,379),(2837,14760539131)],
      .solve (.binary 6) [(8501,3080)],
      .power 8513 0,
      .solve (.binary 1) [(8513,3547)],
      .solve (.binary 0) [(8513,4610),(131,330580772908711009280149294950578006660492046072066158678681848180086778759864573365579638437604065547131392122879129412843765222162322582)],
      .solve (.binary 2) [(8513,7907)]] (by decide +kernel)
  have b8517 : Scope 8517 8525 :=
    certify 8517 [
      .solve (.binary 0) [(8513,748),(167,64514638447672026610257044389564208825610009085221415165910144823250840609788165959971064138968733702908132940454)],
      .solve (.binary 1) [(8513,2470),(4259,4958022)],
      .solve (.binary 0) [(8513,7496),(1217,1498054667631749616035)],
      .solve (.binary 3) [(8513,4498)],
      .power 8521 0,
      .solve (.binary 1) [(8521,710)],
      .solve (.binary 0) [(8521,8217),(947,319609709952402808780363169)],
      .solve (.binary 2) [(8521,622)]] (by decide +kernel)
  have b8525 : Scope 8525 8533 :=
    certify 8525 [
      .solve (.binary 0) [(8521,7023),(31,8592788181622906007583676998410041589049852614499170180578716328660542519730950203088694657202287153155279452566539610422249563444657683275151076160811192493400239491850078484660157662644456082461280251435284057650664077105338758190750438787565793151339355243990679902142192096205867316162737101777685380176783121208523032865108173276786395400075064156995473012417732000525151098633664305560954171290343623076)],
      .solve (.binary 1) [(8521,4958),(29,3511539190055961855751664178289987843169687204877061657304326243241509845611752380648657054272240499988457247696449574857109577726565764780638023884371695264329887721043747820510541532041680059503850828869370166095203253557512499824800923744222252325949781549732576604822352042349387825715780542132093086057620250334364009523887508213497321173002546211305909486109909770140774236559294172328751093769829760929122118447498223828649)],
      .power 8527 0,
      .solve (.binary 4) [(8527,4974)],
      .solve (.binary 0) [(8527,1125),(2843,8955438216)],
      .solve (.binary 1) [(8527,6368),(853,188951503699699987548210180324)],
      .solve (.binary 0) [(8527,3472),(449,34727175104956598756301819664953668219932406810025)],
      .solve (.binary 2) [(8527,1785),(79,2622956242982395869323466843462080148618331264033016476885155614500828193784832910153670350792823886346047642341932362049925853986481732636209050933695267317643172257425337457283715011598158244290208347238)]] (by decide +kernel)
  have b8533 : Scope 8533 8541 :=
    certify 8533 [
      .solve (.binary 0) [(8527,2814),(53,19507294252643379142664998093572187481641654988149380505597009840088440658065919115557298199546253980891148623503768550851512555026063092888556476365726179994622248675211577756808366430063385860071688053653345848819654642316944357867239987428583128928045261401177547578659543180)],
      .solve (.binary 1) [(8527,5129),(251,2966535692195947312001469017472679383734825475042692653931566409539768336299184776)],
      .solve (.binary 0) [(8527,4852),(569,180309889819697414704133018540277425388589)],
      .solve (.binary 3) [(8527,1169),(97,2967496200451157471215974199644926309171894037560691994286636282658522923958220901682258776975290107122258098921078655260931829664362295962191431813133918856855676168863026491)],
      .power 8537 0,
      .solve (.binary 1) [(8537,3557)],
      .power 8539 0,
      .solve (.binary 2) [(8539,4981)]] (by decide +kernel)
  have b8541 : Scope 8541 8549 :=
    certify 8541 [
      .solve (.binary 0) [(8539,3541),(73,19569503607507335910550939208567312850459442477335115942450716139846123698778302650458130547399477287692473642374232150032511177047972839618248769169077283917239051082925821736572465036888774943459359696456775815120141)],
      .solve (.binary 1) [(8539,2241),(4271,5898631)],
      .power 8543 0,
      .solve (.binary 5) [(8543,7831)],
      .solve (.binary 0) [(8543,2957),(1709,6631853362849872)],
      .solve (.binary 1) [(8543,5451),(4273,16782974)],
      .solve (.binary 0) [(8543,5312),(37,139195891152656588519166284908094768633778143344639545521830252105853800595185585329844650870393641674495618021441305689752830318975134896008456263846690158270531335562436862729182652407858545131144296473713383673018492142342462839609380605099626861949552422153305969604996347898652262482902040298561252003241945384181736455079692121603536391926133059068633852569)],
      .solve (.binary 2) [(8543,1023),(2137,17840047355164)]] (by decide +kernel)
  have b8549 : Scope 8549 8557 :=
    certify 8549 [
      .solve (.binary 0) [(8543,7108),(103,15804489107843513458574105287549733602810253312603830647009232472198467578844884390957989257008794405029104283268915500723089736799287697791122464107684871756180395990)],
      .solve (.binary 1) [(8543,7760),(19,188066470027847445939570912442825985095044337417722675706668988065215375508152662216519896142839610561778756673493189302253497526712508390799352320998367640160785508388895209249353220831193653969237898700744963601806292096617560476627717496783423063494433347658139086682571640399247192044384996314846910205629591553558459974585783835070583374216273937978505837126020431274105272475026548841659404355989746040369862846097429985432528623188919276848450985853130163080345026938114748190454930874338321946752190566070473403346016886377872516073325349092833673579391504805614477809)],
      .solve (.binary 0) [(8543,1675),(503,6720291946864023364972439249407968340740843890)],
      .solve (.binary 3) [(8543,3323),(1069,1646750279561188340641929)],
      .solve (.binary 0) [(8543,6487),(2851,17716760849)],
      .solve (.binary 1) [(8543,4366),(47,20533837370072102248005424438883449075746765964723996302984718779146370896121206590568115399971986438018162568166750308501732039930709568845741090906763325881081776765571808622725271750523381761543204956887246935764367860775698464746345779172936676780271067263791643229753878844702383452908540852551633506)],
      .solve (.binary 0) [(8543,1559),(59,18646610947754662295047529966638387366531066023710632652965523700710969072758571404575718732882169023613116032135767580844214087852244130536669119231391959946093213951153838755368718935909001041164308759646937978866051097804241768259661801373860873310050551)],
      .solve (.binary 2) [(8543,5156),(31,3596081854009186132276169228907692694581460814557196480410280987391832185457844994951539237789085388886944808821404053589431386363175099041972825794802471205511830492044027901826448480918089847944890613050633622839346316766323405554835070849640831624222688516235381934862758369765077955544135232418357926815950826378330524724718965522855090870977878456944775223374336126461063226462784831626862984026315058426948)]] (by decide +kernel)
  have b8557 : Scope 8557 8565 :=
    certify 8557 [
      .solve (.binary 0) [(8543,115),(199,9762923545316515649495523688117928957353116734018852212501932777115308476222361102062260542500234)],
      .solve (.binary 1) [(8543,2855),(389,615066614343374872930217156654710251287758581492483634441)],
      .solve (.binary 0) [(8543,183),(317,19271986541068598244778162590522913139315486165150224691978761735531)],
      .solve (.binary 4) [(8543,7180),(107,901128847276824011461838575782685660582680670736569536839091694463123742737398959258864288561684139531872066902924325434913660539400547129175510713999067317455495)],
      .solve (.binary 0) [(8543,239),(1223,2861971239069950884817)],
      .solve (.binary 1) [(8543,7875),(1427,344630732432584271)],
      .power 8563 0,
      .solve (.binary 2) [(8563,4995)]] (by decide +kernel)
  have b8565 : Scope 8565 8573 :=
    certify 8565 [
      .solve (.binary 0) [(8563,449),(571,85990689007143763194303937450572503675676)],
      .solve (.binary 1) [(8563,5230),(4283,15755790)],
      .solve (.binary 0) [(8563,2820),(659,78306377999504545673168499413531091)],
      .solve (.binary 3) [(8563,5344)],
      .solve (.binary 0) [(8563,5925),(41,10846909987799934221968155434406550041408282429022676434754653570019427121849748726462780493057815093363723863115773056405517581498487414587429244289909666270230492450483654719422574745027665266787117402819117719409122314975292676657630943499786395793001139324340245269168905332948280114444636365865509491933337301713497633286271758131201)],
      .solve (.binary 1) [(8563,783),(857,186974317253387571884246869786)],
      .solve (.binary 0) [(8563,7550),(2857,20958690333)],
      .solve (.binary 2) [(8563,4813),(2143,10591434388956)]] (by decide +kernel)
  have b8573 : Scope 8573 8581 :=
    certify 8573 [
      .power 8573 0,
      .solve (.binary 1) [(8573,3572)],
      .solve (.one 193) [(8573,5015),(1429,8382220609558017056)],
      .solve (.binary 7) [(8573,3068)],
      .solve (.binary 0) [(8573,8426),(953,104118077371599025865121719)],
      .solve (.binary 1) [(8573,1394),(4289,7666920)],
      .solve (.binary 0) [(8573,4699),(373,71387992508981390584101656833664786274943321423544388958311)],
      .solve (.binary 2) [(8573,2353),(373,115439409674377747977618111466765337508632454089153849899079)]] (by decide +kernel)
  have b8581 : Scope 8581 8589 :=
    certify 8581 [
      .power 8581 0,
      .solve (.binary 1) [(8581,715)],
      .solve (.binary 0) [(8581,4089),(2861,8801318003)],
      .solve (.binary 3) [(8581,686)],
      .solve (.binary 0) [(8581,8368),(101,18453781952322916141054642579564573602463542701648554808453861275954679838343652654906480406987151437381003142291757000069127194687237357626193748005861151906014140152028)],
      .solve (.binary 1) [(8581,1187),(53,274836101248353386143324639807217041408017983610815716456633427524801586160306504872518379143932237676096050666582846623793497950251205275790087748058984238391335636166291676401438596071427961103195359072932952127988522272550890391977303679050135846886431389398613892139474280644)],
      .solve (.binary 0) [(8581,5533),(277,2913246580588271873875609961672176343786262829672915120621559385065572534836)],
      .solve (.binary 2) [(8581,7222),(113,354066620163762033451063860887559617153737309592499591251460753560825892299903994036799616482546355457587779437623407516461694435419978472398377117834797274)]] (by decide +kernel)
  have b8589 : Scope 8589 8597 :=
    certify 8589 [
      .solve (.binary 0) [(8581,3097),(409,5480724146733247720141575081828715620041879177305687075)],
      .solve (.binary 1) [(8581,4213),(859,134132914810878920354949610608)],
      .solve (.binary 0) [(8581,3101),(11,23692408704058603558467415801098917562695244894483398028377801024667439558)],
      .solve (.binary 4) [(8581,8099)],
      .solve (.binary 0) [(8581,1954),(661,2412737241837801403203721723589389005)],
      .solve (.binary 1) [(8581,1319),(4297,107643)],
      .solve (.binary 0) [(8581,303),(191,715882000989631759429656923091174823986741599558496385080871929755940030383334751108427111053909306556)],
      .solve (.binary 2) [(8581,6787),(307,1258122956095447007378239961957592431046687933312564434368872987400913)]] (by decide +kernel)
  have b8597 : Scope 8597 8605 :=
    certify 8597 [
      .power 8597 0,
      .solve (.binary 1) [(8597,3582)],
      .power 8599 0,
      .solve (.binary 3) [(8599,5016)],
      .solve (.binary 0) [(8599,3161),(61,426632979798995536314740600279267547425836563584066749677168297666691721241953794357368116608124657030143546430856213135035908755290370455878725318682476955456463938272285882980401133692229964300605823221316274654798356474642613259612582257863111855313)],
      .solve (.binary 1) [(8599,2562),(23,84039378997867960158046511629216820931869115382208742499722555706632595515610214322511947737685620015286986624237354706844481326758442081161849633540913341959975384427454200705928132330807838724552829296022895534096933969449329619746607852243161855976578776721569750680404594832750632267093514648829759398900718727905157834511484985926477755633534918483159468554133673643628790371604558575033433712419876100720253920400832709651059386165848925986932353937483785087579345891232691720237830736270123205261868695)],
      .solve (.binary 0) [(8599,4860),(1229,446257755072152589788)],
      .solve (.binary 2) [(8599,3222),(239,10614909501393528146982634046223746633197827361686961363236783052899034998024061144364)]] (by decide +kernel)
  have b8605 : Scope 8605 8613 :=
    certify 8605 [
      .solve (.binary 0) [(8599,5588),(1721,7079520615800371)],
      .solve (.binary 1) [(8599,3946),(331,185452539019467538889920315860064868656006550756780739590275562002)],
      .solve (.binary 0) [(8599,1061),(151,11711045836134550450367254127443839743301431727256548377094010842042812318554029534815026691106322221056794988369604822543465)],
      .solve (.binary 5) [(8599,2817)],
      .power 8609 0,
      .solve (.binary 1) [(8609,3587)],
      .solve (.binary 0) [(8609,4346),(109,20759020034676014689759201103680387322230868788452854366258519080095024935981784431944290087853971541851658599254831187769615682283405238905662538537817873181676)],
      .solve (.binary 2) [(8609,5987)]] (by decide +kernel)
  have b8613 : Scope 8613 8621 :=
    certify 8613 [
      .solve (.binary 0) [(8609,8213),(29,112650469001287827808500556509980635132904862578679408912727752013703620117540410428626860822367929243923234205701934150929798016652030433554277956463334847239280564116392723560154286581642428579765509402944950258821562002665139135064735539649019672221876322162151256182024046231203877687403795910037197271108746262354420517683820068356066466767899729875793279701917660995094604897127601361816760053891032680706168409036666915625055545)],
      .solve (.binary 1) [(8609,3672),(73,612245898577726014692618552123452829870391327665275243662213662848221263331852762058414933748304405140329818071636488624688376305340959480842729593198368006220433686699533863638030826303858534521727985233101985229354353)],
      .solve (.binary 0) [(8609,6846),(1723,7970413907683652)],
      .solve (.binary 3) [(8609,2295)],
      .solve (.binary 0) [(8609,4287),(1231,1021668471267927588930)],
      .solve (.binary 1) [(8609,8284),(139,6482865668738742621527035567014941222631145514969491665523263262883839738456455434428618644290998780591858579393938558523514079942305)],
      .solve (.binary 0) [(8609,2139),(13,448136346550255598741978047367722406785415641534455593636)],
      .solve (.binary 2) [(8609,6418),(431,7663502580769504314932731531397886594750030040700567)]] (by decide +kernel)
  have b8621 : Scope 8621 8629 :=
    certify 8621 [
      .solve (.binary 0) [(8609,3383),(233,3381331304607493401380445406201169423127985215337378283898696698145243692613658953000030)],
      .solve (.binary 1) [(8609,4696),(479,942608194684943814944960984744378585781188597277)],
      .power 8623 0,
      .solve (.binary 4) [(8623,5030)],
      .solve (.binary 0) [(8623,3138),(23,1546324573560770466908055813977554328531938123816784596140990570638960921303942370179193445519782148207571419369021296238191915768949032933845184386590262810988906175026587228365286184441196676059480747686739328586030723975002046603196637738552828648078883158306024545327468621358412603115521823411122052661299711712549906900311120870090961261011857793801136423015825900408130783274424674430666448328677602193639881116839942739286392406391006790643950074498433146986787420607761261627076771533319598415428908764)],
      .solve (.binary 1) [(8623,4560),(227,142596149532462280352115355598309495130173816341648447073207210494402874844789978530431214)],
      .power 8627 0,
      .solve (.binary 2) [(8627,7908)]] (by decide +kernel)
  have b8629 : Scope 8629 8637 :=
    certify 8629 [
      .power 8629 0,
      .solve (.binary 1) [(8629,719)],
      .solve (.binary 0) [(8629,5448),(137,284010233998437883183635888214989770150164292209751641991221258690625787672459926613451058242902508202223407887867881436616742607303993)],
      .solve (.binary 3) [(8629,2810)],
      .solve (.binary 0) [(8629,5760),(97,185044584499561462312253248306430047707647392485034579358016676768635036615394766682665522491402030942199309614972819244224071485935760154286158627717827176761062481958961400820)],
      .solve (.binary 1) [(8629,5969),(1439,5198774398505469818)],
      .solve (.binary 0) [(8629,3923),(157,5310793172645560019425896754296170393358593130656388541168214145955979859824141511631488056042287203432864830596498833)],
      .solve (.binary 2) [(8629,6844),(127,36050334220189805764010705023614629813190511757831654874295332573764850655306414981024105449769600688990980887970453363108429055498882599403194)]] (by decide +kernel)
  have b8637 : Scope 8637 8645 :=
    certify 8637 [
      .solve (.binary 0) [(8629,5290),(2879,16313171960)],
      .solve (.binary 1) [(8629,2426),(617,113118001111810104400470189291218859479)],
      .solve (.binary 0) [(8629,620),(163,876111262237726350754592080705092813474277315644694326309629843586695156192629357556566646212471046558496418972052821)],
      .solve (.binary 6) [(8629,6595)],
      .power 8641 0,
      .solve (.binary 1) [(8641,720)],
      .solve (.binary 0) [(8641,6348),(67,15847937274171037575929717799472849104306969377636503574056930485528266708691431002835658833669159838136641947584666710999982127950159409233518098510246478532945211351989231563471492170103270867961058641459604608503597282114847912315328)],
      .solve (.binary 2) [(8641,8036)]] (by decide +kernel)
  have b8645 : Scope 8645 8653 :=
    certify 8645 [
      .solve (.one 191) [(8641,7181),(2161,13326726897248)],
      .solve (.binary 1) [(8641,7880),(131,41410998633431750237938729783435504691629579541351520287237382587134858174674296142776593461070218018401054093207332711939834923483867463808)],
      .power 8647 0,
      .solve (.binary 3) [(8647,5044)],
      .solve (.binary 0) [(8647,5287),(31,16871094204886)],
      .solve (.binary 1) [(8647,8026),(173,6285359106919608136489187831045211559166076869262682615431743382805193479125475377579358251704385414851078130789)],
      .solve (.binary 0) [(8647,7851),(211,40514828686422849772743853309113582377881127406675881118185597957195969227206545730396966008360)],
      .solve (.binary 2) [(8647,2806),(103,9302070732045039349903616254957843206225463378275397466525433967419387731646144124424519571020531380351888854843889011526431304442116005639602907864072968570060739406655)]] (by decide +kernel)
  have b8653 : Scope 8653 8661 :=
    certify 8653 [
      .solve (.binary 0) [(8647,7266),(509,4603267006211349590573768032154255935091178388)],
      .solve (.binary 1) [(8647,5400),(4327,18440910)],
      .solve (.binary 0) [(8647,5005),(577,197609447300474654795116927738201109854124)],
      .solve (.binary 4) [(8647,1458)],
      .solve (.binary 0) [(8647,1930),(787,42166605035378578121343963757083)],
      .solve (.binary 1) [(8647,8322),(37,6634701519463986294503612114140123363523271708946261315377059652965638181041821348156844418054605656324114935645339400037238566414272293415797175539669169836953097802163462753988520237785540444741281794313764314884496579734388471953292861168898514498671225266121794356478089102624844231486853393088829991358527136955445169771376314157463310293130803600989156956963145)],
      .solve (.binary 0) [(8647,8340),(1237,2416755982251832324597)],
      .solve (.binary 2) [(8647,7593),(433,49387203395770075900414803840323397614059891732460204)]] (by decide +kernel)
  have b8661 : Scope 8661 8669 :=
    certify 8661 [
      .solve (.binary 0) [(8647,1661),(2887,21322759455)],
      .solve (.binary 1) [(8647,2810),(71,1005217857180402761266662765319486545293188879917293060698848766828118393619940543773370693565507082535753679603440795407815692805686551834576320963979539368245919074903293843804255788935916131576428932253541111747086221656238)],
      .power 8663 0,
      .solve (.binary 3) [(8663,7941)],
      .solve (.binary 0) [(8663,7280),(1733,1987758681321110)],
      .solve (.binary 1) [(8663,6460),(619,103180002614812386573121392243991275910)],
      .solve (.binary 0) [(8663,2414),(107,132298288671129999636246207649211501750196815682789848477015135134491771072397242617103302288888988794103929515447544420824101818558754783985311784353628018034291182)],
      .solve (.binary 2) [(8663,281),(197,11962345870718520821117474648233684274563093012107792602214361215353167681692882468290664382406523063)]] (by decide +kernel)
  have b8669 : Scope 8669 8677 :=
    certify 8669 [
      .power 8669 0,
      .solve (.binary 1) [(8669,3612)],
      .solve (.binary 0) [(8669,1549),(29,32609407736132320221242929445152596936241831693126560606569552412280240366010808056402883340829732236749166274636027798864590066984309738562185155318811463828245453208290520396500239969235659993597882452104017604558184127011620994686851848519090105495585925703762433246767413450779724346978430050946248068552514774628064909309822240993745688671463323644076318629257144516914365552691992568540920753248397047096804992093345866595318643533)],
      .solve (.binary 5) [(8669,7872)],
      .solve (.binary 0) [(8669,1339),(59,148096732951312690076025501277323271110677725084820472297606430288805685800581109549169756480217971735605756566167546122551184148346893283381010836182313887913079892434769871685628936214816676984763330849882609561401790630081610439502888195919130405968405024928)],
      .solve (.binary 1) [(8669,6250),(4337,18465429)],
      .solve (.binary 0) [(8669,3556),(347,421493248181813789350403156359209423876769944942022132791840284)],
      .solve (.binary 2) [(8669,6505),(241,3298904415182701352554822054313893528191105478169955001877248348316085356345441025502)]] (by decide +kernel)
  have b8677 : Scope 8677 8685 :=
    certify 8677 [
      .power 8677 0,
      .solve (.binary 1) [(8677,723)],
      .solve (.binary 0) [(8677,1258),(263,60356181658125797155602475021959033375251105894534032940561933376766753419359835)],
      .solve (.binary 3) [(8677,2391)],
      .power 8681 0,
      .solve (.binary 1) [(8681,3617)],
      .solve (.binary 0) [(8681,198),(457,144968119770971608700585178418520977592298477558214)],
      .solve (.binary 2) [(8681,4760)]] (by decide +kernel)
  have b8685 : Scope 8685 8693 :=
    certify 8685 [
      .solve (.binary 0) [(8681,5584),(193,6148344767102178966468514204136264500076452525257110113864844149330821107405202730830742585432353473882)],
      .solve (.binary 1) [(8681,8231),(101,6523411920146150855862816151876076768470862345032764124788439961049976987082433840418168824753379380427796665139946140777841966765382331719070470658939547343655047714534507)],
      .solve (.binary 0) [(8681,4159),(73,238367736512927976098535333647858665701031986272179397768196297725095241059101160986654272081506072084794214979250266749400098465318069439842925358161109297419360198608110622499875057578288643765988988680409790633891772966)],
      .solve (.binary 4) [(8681,3667)],
      .power 8689 0,
      .solve (.binary 1) [(8689,724)],
      .solve (.binary 0) [(8689,5780),(2897,1153757697)],
      .solve (.binary 2) [(8689,4926)]] (by decide +kernel)
  have b8693 : Scope 8693 8701 :=
    certify 8693 [
      .power 8693 0,
      .solve (.binary 1) [(8693,3622)],
      .solve (.binary 0) [(8693,8562),(47,1390359519960649481540000335771722400099248925639560129987978345994561929177034596562687238052830422358081896221378339082931637348651543018809325990928258629020451745793035941889536930420512894390825779867696153599855754686570839620619098000939863417729924770343539759007287227741955585556199449447840661134980)],
      .solve (.binary 3) [(8693,3465)],
      .solve (.binary 0) [(8693,3374),(223,2263671278881833738297902838377723516879464384784813844819590469253850914215755470416152879)],
      .solve (.binary 1) [(8693,641),(4349,9925877)],
      .power 8699 0,
      .solve (.binary 2) [(8699,7974)]] (by decide +kernel)
  have b8701 : Scope 8701 8709 :=
    certify 8701 [
      .solve (.binary 0) [(8699,5636),(113,110296536865068140474512488124054382359835825534196376197696448168185250384294265681468649742769859298906734805264076414211151324319730929521642722698072773455)],
      .solve (.binary 1) [(8699,2748),(229,374119372104565798612512731551198139269684570797549507785677249774214411586228886347701000)],
      .solve (.binary 0) [(8699,5654),(967,332264119705765715833371354)],
      .solve (.binary 9) [(8699,4846)],
      .solve (.binary 0) [(8699,6173),(1741,9547876059661192)],
      .solve (.binary 1) [(8699,4525),(1451,4620318805839236169)],
      .power 8707 0,
      .solve (.binary 2) [(8707,5079)]] (by decide +kernel)
  have b8709 : Scope 8709 8717 :=
    certify 8709 [
      .solve (.binary 0) [(8707,3595),(2903,14023013334)],
      .solve (.binary 1) [(8707,6584),(67,2416537194013252695198662486526515128939497192686504082716050921966148575720412602304321865072470592993557657670267181122782348121191188672060925381123617920142216910626597316906614623603347734771101410895315482678466976587802604552438125)],
      .solve (.binary 0) [(8707,3307),(281,2933234688632304054764121057490565805169487811992549901641493873029535367269)],
      .solve (.binary 3) [(8707,5989)],
      .power 8713 0,
      .solve (.binary 1) [(8713,726)],
      .solve (.binary 0) [(8713,6750),(83,2077680115589114308770577182512940879796167249730720946776987459777800541150297741662454729209250555109958144051157365520118909408980112132635295710437404505524311627591998671652700888875083120711779026)],
      .solve (.binary 2) [(8713,962)]] (by decide +kernel)
  have b8717 : Scope 8717 8725 :=
    certify 8717 [
      .solve (.binary 0) [(8713,3204),(379,66962176535167998188615707615705001062600126376109424183256)],
      .solve (.binary 1) [(8713,977),(1453,788238263645122726)],
      .power 8719 0,
      .solve (.binary 4) [(8719,5086)],
      .solve (.binary 0) [(8719,2263),(19,81777512435229050999871851006876673336601054249747618680839924798486400480216576873461676329279245923281268754378907980274995330519925007899945193335640892024071679461007531441004377899389002533088431451216496339481890692847045552592726137453159566860817509072375902873274646121468374183830261073222277388455451677582263901111679825429419213408192016231780423549903380381900427034417709833428290979628481775069032148852464178328840076789619072155272312900533554616150264781365930454685493453377926521189275961584438221786396493058548282579435672002083809985935882131608864200073558623763)],
      .solve (.binary 1) [(8719,8509),(89,3886744042960145423859489469335310144028559911821091197706571330268337567579343043856087278146089102041006760696456801798766470984013297350087644308255539630305792602407303485830650023601767)],
      .solve (.binary 0) [(8719,6877),(61,696260500956552807411513025789572201626881246873123844790135967201553112320393297539456856749099717435096386373528252608146307120647635670138494101558471526831185332132566228439087612643402909144681725305522680595025447154759184706485519536301073745109422)],
      .solve (.binary 2) [(8719,5678),(727,16772758082056413822692137814279908)]] (by decide +kernel)
  have b8725 : Scope 8725 8733 :=
    certify 8725 [
      .solve (.binary 0) [(8719,2437),(349,1169947130775819654632108850349256093933520335955423780664183181)],
      .solve (.binary 1) [(8719,7305),(4363,4597956)],
      .solve (.binary 0) [(8719,8385),(2909,14923094704)],
      .solve (.binary 3) [(8719,20),(1091,417501395688415811799227)],
      .solve (.binary 0) [(8719,1761),(43,5479983835846842516297171013819239112855302960880093902150734936135791801029892156224894416282581724496932974779532138638947386964952680258893472610162973936412798861870291455532578808648080485332584708864301932512383053950625921509124895180803545689601953567727022524916138914635107295600956161281391025430551033690515469496518225)],
      .solve (.binary 1) [(8719,7567),(97,10636636857159977389208038569317756816380324190250876561616366012774873215818247321937804371765772634645541348170764189590035944291531524340162176274010075198797861779689710659192)],
      .power 8731 0,
      .solve (.binary 2) [(8731,5093)]] (by decide +kernel)
  have b8733 : Scope 8733 8741 :=
    certify 8733 [
      .solve (.binary 0) [(8731,634),(41,13587978825085479938473058164429962463156144348690538512312450727106373032686495888933155916804274231430205043209135805209750638626002063498770143088895926583685387908246124641887617215813954224264791843845340884425655566133505929494142130263211916110361117977997638592424744634865967241601781340429397217929000509719267834821774464946673385171)],
      .solve (.binary 1) [(8731,7444),(397,153920825315588965622378884982968395022610751217714370526)],
      .solve (.binary 0) [(8731,8528),(1747,7933599674622298)],
      .solve (.binary 5) [(8731,270)],
      .power 8737 0,
      .solve (.binary 1) [(8737,728)],
      .solve (.binary 0) [(8737,2076),(971,683413066269619176849823700)],
      .solve (.binary 2) [(8737,1235)]] (by decide +kernel)
  have b8741 : Scope 8741 8749 :=
    certify 8741 [
      .power 8741 0,
      .solve (.binary 1) [(8741,3642)],
      .solve (.binary 0) [(8741,2405),(1249,4536134402138400847950)],
      .solve (.binary 3) [(8741,6768)],
      .solve (.binary 0) [(8741,4719),(53,22075622316420638907034728273138792886972514112760873783147985940875548033579422742992209590997300070436230167847618017015773368993169105348551934965738929060417172922250103239618757707065496487422574050538741718436099649938766335346832183340344724679630732344466059534716764507992881)],
      .solve (.binary 1) [(8741,1163),(4373,8188689)],
      .power 8747 0,
      .solve (.binary 2) [(8747,8018)]] (by decide +kernel)
  have b8749 : Scope 8749 8751 :=
    certify 8749 [
      .solve (.binary 0) [(8747,1912),(673,2807517440504748207450369368324592954)],
      .solve (.binary 1) [(8747,4159),(673,1705100220034036392903113399851534222)]] (by decide +kernel)
  exact (append (append (append (append (append b8501 b8509) (append b8517 b8525)) (append (append b8533 b8541) (append b8549 b8557))) (append (append (append b8565 b8573) (append b8581 b8589)) (append (append b8597 b8605) (append b8613 b8621)))) (append (append (append (append b8629 b8637) (append b8645 b8653)) (append (append b8661 b8669) (append b8677 b8685))) (append (append (append b8693 b8701) (append b8709 b8717)) (append (append b8725 b8733) (append b8741 b8749)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block8751 : Scope 8751 9001 := by
  have b8751 : Scope 8751 8759 :=
    certify 8751 [
      .solve (.binary 0) [(8747,2755),(2917,20339148214)],
      .solve (.binary 4) [(8747,3202)],
      .power 8753 0,
      .solve (.binary 1) [(8753,3647)],
      .solve (.binary 0) [(8753,7824),(103,766490628320511242432057979408526280192978182369892751241695758915143847836996804909474434405132794706107406012020734956845897920475614072203703631048955640954027857237447)],
      .solve (.binary 2) [(8753,1602)],
      .solve (.binary 0) [(8753,4021),(139,245274048474560463037334739183334850133060801469775750597087598750537322940190777880053746541336859256879746033218249699741844770733481)],
      .solve (.binary 1) [(8753,1482),(151,321319653828661751562207666903437001667051120129395516105683531195881051574451023226523837003019853662835042998297807478231056)]] (by decide +kernel)
  have b8759 : Scope 8759 8767 :=
    certify 8759 [
      .solve (.binary 0) [(8753,1616),(461,355414407131510510195994869512106794080475958010580)],
      .solve (.binary 3) [(8753,8423)],
      .power 8761 0,
      .solve (.binary 1) [(8761,730)],
      .solve (.binary 0) [(8761,6018),(127,1259057922608283173496917966614325819825353812293149260005037054194457892672080188653149786199622121811524733530664753337516694767104460066343768)],
      .solve (.binary 2) [(8761,5904)],
      .solve (.binary 0) [(8761,2585),(1753,9974628738930182)],
      .solve (.binary 1) [(8761,4975),(487,2280096834946395264689237068158629328528448174774)]] (by decide +kernel)
  have b8767 : Scope 8767 8775 :=
    certify 8767 [
      .solve (.binary 0) [(8761,4242),(797,38529008552518689672762596542762)],
      .solve (.binary 6) [(8761,629)],
      .solve (.binary 0) [(8761,4973),(79,1104879274358900666858702689196139806334594413802378055202072528312806235501617851704316638375381280483737187440380188829207737595594513630629734096522612611328614543139294752655736422905801416395581004974648655)],
      .solve (.binary 1) [(8761,1380),(877,219226490605780842089202709701)],
      .solve (.binary 0) [(8761,2209),(179,175998395970111779085599004357719598929645166253121264313944911845803705631013114434098997394171163650299052726)],
      .solve (.binary 2) [(8761,2514),(43,864010784785185380684623603328107094627328534468899318112858142123714679983809015728238841726628271597785950252773532190604884969852821947578191162215666033324189679596194191715296266820113445240112210688470313300041373338824873673748999210296605617314042217636133235561261531485687955628649467183941017785352498843875871345035756486)],
      .solve (.binary 0) [(8761,8107),(283,2907586967070518510558056691141467716043220839085203260027942915372158045858)],
      .solve (.binary 1) [(8761,4651),(107,6238200662425146762509100842035701658797415953042734889195804545843237237910317208281492438180101753614089741886109079822469189885996213875624690348868940227794783384)]] (by decide +kernel)
  have b8775 : Scope 8775 8783 :=
    certify 8775 [
      .solve (.one 313) [(8761,980),(107,3225137318634730642802297227506779002591020656482412731972563511002271739715083161431630044895550887953313245634099441376547322871805945692588092964201005315173885652)],
      .solve (.binary 3) [(8761,2595),(1097,1244346547066136980032657)],
      .solve (.binary 0) [(8761,2661),(131,220172673841082988451555116746460973932564666204687898662572702140240742896429564809999521102862101565811797072777119816373726292621326505899)],
      .solve (.binary 1) [(8761,8065),(131,164514845323953789898493572430561065448166121038195582231302045702832711741127341813153075178834613356674774480031747275921663578011474128993)],
      .power 8779 0,
      .solve (.binary 2) [(8779,5121)],
      .solve (.binary 0) [(8779,1231),(2927,8344643144)],
      .solve (.binary 1) [(8779,7405),(4391,18708057)]] (by decide +kernel)
  have b8783 : Scope 8783 8791 :=
    certify 8783 [
      .power 8783 0,
      .solve (.binary 4) [(8783,8051)],
      .solve (.binary 0) [(8783,2919),(251,836025457862835633441318909430046144481281681938725884530887408188658581105610564635)],
      .solve (.binary 1) [(8783,6234),(191,148966217515012667337702836055356154407350992659153410549530828705981624791990658899439850791895864478568)],
      .solve (.binary 0) [(8783,2809),(101,1388321844005389748217375766036769337975638168358937193557654061710600456816138143888953066816385664683047019942804413734961166537118887493888634326421845973841321570632751065)],
      .solve (.binary 2) [(8783,4472),(13,13267)],
      .solve (.binary 0) [(8783,7786),(47,102376805986435823490728691390657825233152223772004577636685777930563441218321158972746656597100600967822942719239312638470389514705154590262714748231592143274413611451762313360858900376865668416328279364051813118164961309488773984743864780735989699701572837825624641376876362198621188886561543926092374240467437)],
      .solve (.binary 1) [(8783,5600),(293,88428459416960422066781096111519464392600059988250390347358362531701871423)]] (by decide +kernel)
  have b8791 : Scope 8791 8799 :=
    certify 8791 [
      .solve (.binary 0) [(8783,5868),(149,99954194595186389841508458862111153118943034951400118854608688848392959230437801094291738259114831929494659975136904926571040595)],
      .solve (.binary 3) [(8783,801),(157,345979393910700200705396743841638895539263041349838870801036079709678564182087685952693948739174498437775424031670669945928)],
      .solve (.binary 0) [(8783,5179),(977,415254817227884482685464814)],
      .solve (.binary 1) [(8783,641),(4397,4190237)],
      .solve (.binary 0) [(8783,7115),(1759,11687645814006211)],
      .solve (.binary 2) [(8783,1553),(733,293677318305434622762915391912449)],
      .solve (.binary 0) [(8783,1454),(463,288255679834962793430793473122421251886016019483120)],
      .solve (.binary 1) [(8783,975),(83,147048192284179071016091583545607811660294120245218656890404837886866837149841367322447710404115991883485771664491458102175474849274668401149275961790109520539051804519524193370245545430383898813774635930)]] (by decide +kernel)
  have b8799 : Scope 8799 8807 :=
    certify 8799 [
      .solve (.binary 0) [(8783,7250),(419,9493774334800885475934963610629317616674660959842145933)],
      .solve (.binary 5) [(8783,4339)],
      .solve (.binary 0) [(8783,7991),(677,424359881467829624858654758565464924)],
      .solve (.binary 1) [(8783,2755),(163,81491854097410873027627046138040336058254507022460756590327538509649108843285885831577424528305370336288357097592339906)],
      .power 8803 0,
      .solve (.binary 2) [(8803,5135)],
      .solve (.binary 0) [(8803,2940),(587,161909908977512420621453919132587675675299)],
      .solve (.binary 1) [(8803,2831),(37,11633648524377879964592197149785727957165167824012868838331239413133869438105470631529204950389075012466361949357255349479197703155047477272780980361889526427210535448872458168771793599045291107026695871622619395088130102613228418723333612284831014541929279194190875450001270343798274190925517669094632553342832622193659377149248791089649831810922673321453123557931131475493)]] (by decide +kernel)
  have b8807 : Scope 8807 8815 :=
    certify 8807 [
      .power 8807 0,
      .solve (.binary 3) [(8807,8073)],
      .solve (.binary 0) [(8807,4403),(383,235542927233801058603101334084616650631885899067447665867760)],
      .solve (.binary 1) [(8807,5960),(881,152934324300740207264365182174)],
      .solve (.binary 0) [(8807,8029),(89,4172807452674658422840630642227371765834819179498619755201676363049377619219321726375876318704468087332479404680094993049204274011711041116185166781523385063769802273606527827619961911871353693)],
      .solve (.binary 2) [(8807,5936),(2203,4798991395949)],
      .solve (.binary 0) [(8807,1701),(1259,1022738276123696798739)],
      .solve (.binary 1) [(8807,7938),(113,1710677660005272531673321139335823851894708544117382476239837543747886601632483266102733025900638960271055263810495012327283744541344177932204205879841335878949)]] (by decide +kernel)
  have b8815 : Scope 8815 8823 :=
    certify 8815 [
      .solve (.binary 0) [(8807,1194),(43,64172437379045132302626998966692593573076772117909967075967312292894433089627583136392661129942189064297865047430204122856144943608984339688419303104075065319742819753964489286488746499558324957808913810802884780060724980497992365879005102995532306367516182818095622050291804099113665933197588365942437275820523317052252284952887718661)],
      .solve (.binary 4) [(8807,1289)],
      .solve (.binary 0) [(8807,8004),(2939,15448701427)],
      .solve (.binary 1) [(8807,7030),(4409,605976)],
      .power 8819 0,
      .solve (.binary 2) [(8819,8084)],
      .power 8821 0,
      .solve (.binary 1) [(8821,735)]] (by decide +kernel)
  have b8823 : Scope 8823 8831 :=
    certify 8823 [
      .solve (.binary 0) [(8821,8416),(173,1258632087748118378323496386661614626215879771849566039346595638380279513662722830391847124568769543897246886697286)],
      .solve (.binary 3) [(8821,5475)],
      .solve (.binary 0) [(8821,7656),(353,2665935839165521128919337452562538116909179143216222741606309131)],
      .solve (.binary 1) [(8821,7321),(1471,7595606675395465364)],
      .solve (.binary 0) [(8821,2468),(97,2643869048807826879805023086886044928671534331539233505346767977050354423706823099918418314809208523051313265469593715440189808810640331158385993769209773670131820374440879447464859)],
      .solve (.binary 2) [(8821,7313),(2207,21691613481202)],
      .solve (.binary 0) [(8821,4784),(109,29596550043838287663483488197539201813050994249072894554526463533622407940567040765359007155750682904932336502443307982794599403010185449350172645159580450595888505)],
      .solve (.binary 1) [(8821,3024),(883,247929490342703522508162317493)]] (by decide +kernel)
  have b8831 : Scope 8831 8839 :=
    certify 8831 [
      .power 8831 0,
      .solve (.binary 7) [(8831,8095)],
      .solve (.binary 0) [(8831,2583),(73,1786305470452584165372721927967711236273381359090286684858474306571008181851265145875227900811419797205766156231797182073363346604988399045525795692210285019235912917145333732091268137410642457579532032311569796629612846843211)],
      .solve (.binary 1) [(8831,7866),(631,1330329378085277719782103625811040539231)],
      .solve (.binary 0) [(8831,554),(31,101444681571239976655463382880716823304668699644174403343730042755423554766110290133756550537299615576589610850524688152655191238755128450182628747421738249228056742215416340565941145179943581314782139941610306190515320555607536012422770111561890181680007428780971111613369670467631842882654896601738911647712615519843453243079037069623853733899999221357716824634195338397315826987472660394116842126232570805183325444366758606)],
      .solve (.binary 2) [(8831,5920),(47,480682)],
      .power 8837 0,
      .solve (.binary 1) [(8837,3682)]] (by decide +kernel)
  have b8839 : Scope 8839 8847 :=
    certify 8839 [
      .power 8839 0,
      .solve (.binary 3) [(8839,5156)],
      .solve (.binary 0) [(8839,3252),(421,5397985466035939219100568024571429993839707782785503373)],
      .solve (.binary 1) [(8839,8088),(4421,12597164)],
      .solve (.binary 0) [(8839,2051),(239,3776554944266102935986305691442016371253171213778106844665739268896331358759530812703768)],
      .solve (.binary 2) [(8839,283),(67,10847835463925491348746795902017526413809402897969716826628985595826462218674778279034537124205030555237820208438404594269395161449040416042784110002318025020694235298880561223358337686694116253858181571710200445516091420080244033219207540211)],
      .solve (.binary 0) [(8839,1395),(61,5668982127179943338952322723927161980381689318538038137624609149713957009504811884177705770520879850172392933458635982626366588891080279281291816848321573040641290130197517752299531324275125575929614178819457608082654660276599178534539139052815655144180259644)],
      .solve (.binary 1) [(8839,4189),(4423,1240733)]] (by decide +kernel)
  have b8847 : Scope 8847 8855 :=
    certify 8847 [
      .solve (.binary 0) [(8839,1042),(983,726738406419112006724581193)],
      .solve (.binary 4) [(8839,2118)],
      .power 8849 0,
      .solve (.binary 1) [(8849,3687)],
      .solve (.binary 0) [(8849,8282),(167,4082565045418139838023564181773394977752681708726073385675059534045321821863797286628195903224226373222870924413637472)],
      .solve (.binary 2) [(8849,158)],
      .solve (.binary 0) [(8849,875),(227,66933895084819815919553894060965753097490605120247163522740298499011093364926561520047627687)],
      .solve (.binary 1) [(8849,6270),(233,792912302121141774736633372390125574723161517158568776159479345004832926004649280301724668)]] (by decide +kernel)
  have b8855 : Scope 8855 8863 :=
    certify 8855 [
      .solve (.one 47) [(8849,7505),(233,313338504240745060510630016023216022971981769652635376211726178380716285599151758026390672)],
      .solve (.binary 3) [(8849,2162)],
      .solve (.binary 0) [(8849,7535),(521,12374325008333252388919419324150943257370502281)],
      .solve (.binary 1) [(8849,2418),(103,117189231220565664174963864508006713307629554913896883920312390640385493547833147388453391192571256864692748498950887531921219650495162081593282223557230126978376617181015838)],
      .solve (.binary 0) [(8849,542),(2953,10411572587)],
      .solve (.binary 2) [(8849,4476),(443,60163854855321529771000811890300752919134980276321436)],
      .power 8861 0,
      .solve (.binary 1) [(8861,3692)]] (by decide +kernel)
  have b8863 : Scope 8863 8871 :=
    certify 8863 [
      .power 8863 0,
      .solve (.binary 5) [(8863,5170)],
      .solve (.binary 0) [(8863,7951),(197,13099890313087459639139588383207417155095268281165529777650622678975397989008117337132097590700183132394)],
      .solve (.binary 1) [(8863,2796),(31,1240215899471433403322707030757476680648831467969397867070177303120478253348663122494223854118286473015487863877570519209545287596397567842870163143283598791330399880551423549897326214441257600780981891908055852150424541177810462585543312930523660350386174897610141379349913870139861437916429295417997198306446369440107232646671478254610082098443086651622661389394260428597411529844720563701970405667716265009716723053722973163)],
      .power 8867 0,
      .solve (.binary 2) [(8867,8128)],
      .solve (.binary 0) [(8867,8065),(181,63417135285161383657227598717983877157952433093852091062725069262059218444252866323230045119971886968294841035)],
      .solve (.binary 1) [(8867,8626),(887,186450746220588102480158417978)]] (by decide +kernel)
  have b8871 : Scope 8871 8879 :=
    certify 8871 [
      .solve (.binary 0) [(8867,1026),(2957,16364338698)],
      .solve (.binary 3) [(8867,80)],
      .solve (.binary 0) [(8867,5389),(467,30912508519879266521496819610666990662731960801687)],
      .solve (.binary 1) [(8867,586),(29,2473293606144744821869629329252956597239814965509831976930747422468150458606773925585286703574082074297506246715160357803060286783372986880221597604611128181751322297109455761280731854451654861278076994401218185200930535825117567663026206985257839987179002519394452436564353089247448450988630984950635630472670172332585087146399317513150538118523844310563287951022398370042205960363330279075475941874009309768331802576232538292271474881796259804791)],
      .solve (.binary 0) [(8867,2103),(71,1475091966773310044019621401685010289187145390170946499370965380651430519078683450836576057774949005563703819294718907739369278282771671953574184386613461329424905791179709251948746614988745699129490211513414668381462984130180759071)],
      .solve (.binary 2) [(8867,1526),(317,3056072930172739053505416510984791018000577388808137285751293954633409)],
      .solve (.binary 0) [(8867,6009),(269,51303793442843888446935955270812214510500556706490835188078836507107363703537479)],
      .solve (.binary 1) [(8867,2220),(193,374107254146354014876236968256953690048182496751145858861246837053499427928392732722657988734813805592570)]] (by decide +kernel)
  have b8879 : Scope 8879 8887 :=
    certify 8879 [
      .solve (.binary 0) [(8867,561),(683,2934414554869243684405516250981588762)],
      .solve (.binary 4) [(8867,7670)],
      .solve (.binary 0) [(8867,126),(107,51345190067653131045267214622909236730101808228890202549532281073470133178709979626110145252223386244715508310710884394078140340524993181324986073813216789290440081230)],
      .solve (.binary 1) [(8867,4153),(4441,16546321)],
      .solve (.binary 0) [(8867,6524),(47,9724465670233579565913846209124414845366611388276672922103478909204377304105457525003814581042252412554217507477523499414439169966909893796398825450626939968209204205343061210417634151177717169052954027168559586644013543664965010264446858630192341996028191988637769029271831290596825551712627820558248574565738796105)],
      .solve (.binary 2) [(8867,1427),(2221,6469108395568)],
      .solve (.binary 0) [(8867,4818),(1777,15221158975961176)],
      .solve (.binary 1) [(8867,3722),(1481,9337455379742607299)]] (by decide +kernel)
  have b8887 : Scope 8887 8895 :=
    certify 8887 [
      .power 8887 0,
      .solve (.binary 3) [(8887,5184)],
      .solve (.binary 0) [(8887,659),(2963,22635683409)],
      .solve (.binary 1) [(8887,6093),(127,1235593661321672644454158455204192319808945932391034745889532784885532832676410432513912724401362407746252242182580552579898511407834765959945260454)],
      .solve (.binary 0) [(8887,7483),(523,310330710209213162476608866056127281811270854)],
      .solve (.binary 2) [(8887,4216),(19,1509096347838835640118708484151050063674859706557064670042884715918914508673157486893261272042896508269795043182762035156604030109341338128670771634487794722961795105929073913121015810450496233390297637632925032946368829855850223064878414525863898261924773401690922927157899970958456236284865337729274813796188835263029306232415330875205266669381824688989528854748941346495480629466719908682514493600516991279518097674374322880866623589716341423151226997974554491882983560034985822794040744184616181416684365000514003119577986167861172197562561986428148954064355242494273741894342253644135733642556)],
      .power 8893 0,
      .solve (.binary 1) [(8893,741)]] (by decide +kernel)
  have b8895 : Scope 8895 8903 :=
    certify 8895 [
      .solve (.binary 0) [(8893,6663),(593,8813624820798014690458944132652044862196)],
      .solve (.binary 6) [(8893,1386)],
      .solve (.binary 0) [(8893,3709),(41,53524470074108992923945694622439450908847153960435759168300712388194755638452778172607634891334579087928827118093034835635711689095775973036757810398646652155844918836766294003999145735987884352582230602332964762547972835920727672407770297804370920493715116895562431363952125146142384256736013809242854066870108467015296228437063796558241313616656868)],
      .solve (.binary 1) [(8893,357),(1483,8587509086588885549)],
      .solve (.binary 0) [(8893,7075),(809,95565329608951030334358133541352)],
      .solve (.binary 2) [(8893,7339),(89,735600833980564927406553829045917954964196876830288535131799004819450166303206437186892902273696749437332041140841872273149395630722871432165466737766675778432015830259343106179825864098930363701)],
      .solve (.binary 0) [(8893,2682),(43,109287349604865940444859381959152752237750339007851022262444768736250295305366639689305487459466408193025656584906673371846706361430933003019923428355193603914443269903048434401624989327224327575502156732410238411252299090834432827964611632013426622274710017007774396092310153835131701972981362454625880453264768563390806627947126133532046)],
      .solve (.binary 1) [(8893,4903),(4451,11193330)]] (by decide +kernel)
  have b8903 : Scope 8903 8911 :=
    certify 8903 [
      .solve (.binary 0) [(8893,4646),(307,358500440867511759825639737803188213324570577187906317655880693283127781)],
      .solve (.binary 3) [(8893,7631),(53,7674092089319157806099975822022133086556024635415797897981558006534308733553146426964664363243675851788548634542934324598453546974363953577716091668342658077071577843456374490647209029054747137537114980246293879644975055817794425310657347786124219205430903489453016453246165576853287496873)],
      .solve (.binary 0) [(8893,1170),(137,202813495707864223141223215981058993010890045884471110870259382514212445661838157083676172162182206899059934975677733733224623210952780804)],
      .solve (.binary 1) [(8893,1246),(73,40568982017834244822463788166711765006979953857098046901166045401395688794107043044879759729462327559429578847082372815705121963386447853220635852180814471643164847864639599043110670662277085229221078484778317886366281303732947)],
      .solve (.binary 0) [(8893,7612),(2969,23576765972)],
      .solve (.binary 2) [(8893,6300),(131,244712310566244055761088542390386578679426883818907437931633828750427453157237910481566771953640584737980191389777945054599621720305248086623900)],
      .solve (.binary 0) [(8893,5798),(151,160917190119037905687160178419695336049809940206425473014564938666997162835547970802276002381674928225128267540188225456196572677)],
      .solve (.binary 1) [(8893,7975),(151,61732581730184271843850799226386358829591609888461239108123356242945829493711941541902148751076129363845226721361253926947177389)]] (by decide +kernel)
  have b8911 : Scope 8911 8919 :=
    certify 8911 [
      .solve (.binary 0) [(8893,3856),(67,121134162680501320061005887572529044954204999027328504564020020620703281313333343613674868860506582816906867272251256357527477593094167273548646878242038352984101516071449740122828257483639495360983323677317313834380651725083549804583093792843)],
      .solve (.binary 4) [(8893,8405),(557,35089875699535351917905625748319649619660563)],
      .solve (.binary 0) [(8893,8288),(2971,21745247423)],
      .solve (.binary 1) [(8893,2485),(4457,12516180)],
      .solve (.binary 0) [(8893,1100),(1783,15035015496771979)],
      .solve (.binary 2) [(8893,7394),(743,16898857582505270599526080080796138)],
      .solve (.binary 0) [(8893,4311),(241,10755112060136405641548229532859631878841083800810385283161607581144888660450656522657140)],
      .solve (.binary 1) [(8893,6473),(241,4798495398258682739982570587597915298921163819911317421527103773946294622286518846592781)]] (by decide +kernel)
  have b8919 : Scope 8919 8927 :=
    certify 8919 [
      .solve (.binary 0) [(8893,8794),(991,120247639509754299075496510)],
      .solve (.binary 3) [(8893,3246),(223,3721832168247917966749661572582067220013051962927830282599736577548665146264652458143696910218)],
      .solve (.binary 0) [(8893,1501),(811,81816305196295267532363174961453)],
      .solve (.binary 1) [(8893,2638),(1487,7570785877379961442)],
      .power 8923 0,
      .solve (.binary 2) [(8923,5205)],
      .solve (.one 137) [(8923,1992),(97,457449865215644517804215553895565920586996130500573576511598641817357407942183989032736757032980598129685026322335947997807869102624251765992941222679306068609638881218315479954664168)],
      .solve (.binary 1) [(8923,1775),(4463,7172213)]] (by decide +kernel)
  have b8927 : Scope 8927 8935 :=
    certify 8927 [
      .solve (.binary 0) [(8923,1100),(113,138076125414711282913632349103534353760072903901533713684895911756890984729888928852056172862156491465230814322826192419456610528255359315429901863555217196031411)],
      .solve (.binary 5) [(8923,3290)],
      .power 8929 0,
      .solve (.binary 1) [(8929,744)],
      .solve (.binary 0) [(8929,8483),(229,63952881053048615804144782159471321046980547838776436296520297375999500962851128540780719486)],
      .solve (.binary 2) [(8929,1502)],
      .power 8933 0,
      .solve (.binary 1) [(8933,3722)]] (by decide +kernel)
  have b8935 : Scope 8935 8943 :=
    certify 8935 [
      .solve (.binary 0) [(8933,7387),(1787,7804338841068939)],
      .solve (.binary 3) [(8933,3102)],
      .solve (.binary 0) [(8933,5123),(331,24413656962763564261504047985464573700741907166573767887262533086600)],
      .solve (.binary 1) [(8933,2283),(109,87102646779016080593631905765357870935809076075021528473426186163957095525983254090267669807552595185716695851327109659911304060311403994343229214443288082893024955047)],
      .solve (.binary 0) [(8933,3999),(1277,2101998765125934609370)],
      .solve (.binary 2) [(8933,3306),(149,13829484569693233650872772694293817321861744820093248086177564505333597832703225031638443271173855267557932958166852716493267858086)],
      .power 8941 0,
      .solve (.binary 1) [(8941,745)]] (by decide +kernel)
  have b8943 : Scope 8943 8951 :=
    certify 8943 [
      .solve (.binary 0) [(8941,4825),(271,113527278166639605064620305955370893004858831015033310370352486053757069571711405)],
      .solve (.binary 4) [(8941,7842)],
      .solve (.binary 0) [(8941,1676),(1789,1207055317332569)],
      .solve (.binary 1) [(8941,4441),(71,63860688805429886052068975316851055138539586117370389030845531980167295110937470451795811179858335681667030422850154668485739761980501447789939391407277781067271511360985151370212418642339013408218088752132368420017650743019797136997)],
      .solve (.binary 0) [(8941,3945),(389,293707650257036453822146551666029337304563644282565831081369)],
      .solve (.binary 2) [(8941,661),(2237,3472608172388)],
      .solve (.binary 0) [(8941,5835),(157,28281205565386799288090847450819244082901350326032582411987230766480683334968371292487068333436344121997710680359304375265522)],
      .solve (.binary 1) [(8941,7150),(179,22939896111766796309986758088640198058745689474160666863345414912051504471730682413453067193976527863459285944097)]] (by decide +kernel)
  have b8951 : Scope 8951 8959 :=
    certify 8951 [
      .power 8951 0,
      .solve (.binary 3) [(8951,8205)],
      .solve (.binary 0) [(8951,5764),(1279,2985440318384662902876)],
      .solve (.binary 1) [(8951,5513),(37,10386144274884720685643442467426133763330581058923427567341412426856076728586672442195832568470032493875986621754585063139315103660359098136046965511781570498966899941947806724323760439408036408126247750639542202090390415509378016332044959412070568555131086211282932925226524487784486132005541448296248192791342318257120825404527121403495001566234299909175058781518068896260104700)],
      .solve (.binary 0) [(8951,4727),(199,16684318617995536396689354357929003411711729019964536682292487799584239400003859800858268093546882611885)],
      .solve (.binary 2) [(8951,8230),(2239,4555080962402)],
      .solve (.binary 0) [(8951,2445),(53,987086411466824240141736010096686968844054332142914437802004826172543836073303061018123012379415642695881049313917888011750994034767230101757491075632931499506844137984056593637601036734349521343316321240507521829078495175471733802881485826817626521925499391157534321110481263462122053345954)],
      .solve (.binary 1) [(8951,969),(1493,6624534432936201998)]] (by decide +kernel)
  have b8959 : Scope 8959 8967 :=
    certify 8959 [
      .solve (.binary 0) [(8951,7759),(31,77009944176280607133278074921783143125432384964621326624342842250516864601882732373850028064792758507807587353836931736078938758471538920863770189018409884009178120698536414160620296033344424904624680299638623958187107082232736592847220808844684729783269197151945123952568670602267424011179629213183000058271739864009039260960206391232930605806472714031870333240446469421036488019985605605719382491170883800783571175840948747877039)],
      .solve (.binary 8) [(8951,2185)],
      .solve (.binary 0) [(8951,3848),(103,6098774306889227828221277327658791479925479152571644148442362729748061706410847697887554651537963263436210294811331789057829082335146851090528603776911137592883510689524154373)],
      .solve (.binary 1) [(8951,8737),(4481,15189165)],
      .power 8963 0,
      .solve (.binary 2) [(8963,8216)],
      .solve (.binary 0) [(8963,556),(163,34988896452843093118586979573193120621870550339029379209503682801058359487344767118319491410299967951075701116201106073897)],
      .solve (.binary 1) [(8963,7698),(4483,15617661)]] (by decide +kernel)
  have b8967 : Scope 8967 8975 :=
    certify 8967 [
      .solve (.binary 0) [(8963,713),(61,10884621773375064385665409100559797072394995296390009978392202528345746863551052895835583809717231397420183096984044768745029607816596281465231150260614751058130553388834769481253897751659385523819368025334113327531109894114945360869375701280325037480530678672727)],
      .solve (.binary 3) [(8963,6359)],
      .power 8969 0,
      .solve (.binary 1) [(8969,3737)],
      .power 8971 0,
      .solve (.binary 2) [(8971,5233)],
      .solve (.binary 0) [(8971,3228),(997,847635212240946161405489707)],
      .solve (.binary 1) [(8971,1774),(641,790138618798014758561920524039829863370)]] (by decide +kernel)
  have b8975 : Scope 8975 8983 :=
    certify 8975 [
      .solve (.binary 0) [(8971,6990),(359,6601986227576401482533049309694993368886706692761275733468824978)],
      .solve (.binary 4) [(8971,5418)],
      .solve (.binary 0) [(8971,3870),(191,44018396925223172950987982215984310681851699656460893577806817048998481927138713027481282680121177456973487)],
      .solve (.binary 1) [(8971,5629),(191,130353613165243655055221076188215536680985659173402846312509085689111016584495155616221561119985724194903333)],
      .solve (.binary 0) [(8971,3219),(73,13538448856237256557896447136516169962784967737264409983052883961456032300313166552073776469449819730313610407935131869601112115678768591667825571702699794524890067892053356792140356259691232521513757678346483670687716261833293680)],
      .solve (.binary 2) [(8971,4496),(449,15495671406264008840626098259754506769441422987645357)],
      .solve (.binary 0) [(8971,5492),(1283,4663061666139747568725)],
      .solve (.binary 1) [(8971,7547),(499,3583413338721018432241309473581951241909052413654)]] (by decide +kernel)
  have b8983 : Scope 8983 8991 :=
    certify 8983 [
      .solve (.binary 0) [(8971,2726),(691,6970498729625173678611748136407182151)],
      .solve (.binary 3) [(8971,4412),(1123,81669689374486380979867)],
      .solve (.binary 0) [(8971,3944),(599,329849197631686286418382345052002649109906)],
      .solve (.binary 1) [(8971,2970),(4493,14145550)],
      .solve (.binary 0) [(8971,2258),(43,173204836645197534756466642475852423514665688717453689524305035838290059994800041730397941168589999640201930823470183157256950228366008566346936621451811203059490098662483734739079594333590579781196668407702018036537947967045707933321022886384057811358976650946501866106037526205170998293503534304187963389718345403602262965260228157911121624)],
      .solve (.binary 2) [(8971,3031),(107,238986187169891498450196250462331042360258866401369447766796555725325021047068876418994675637790973486645352263424141556369555790897435365036889382994051248842041774290932)],
      .solve (.binary 0) [(8971,8202),(101,1680269456184624843236578836023518442658074486237400477633413620077438081684453054675917622780601115321209701905406364433208592444285087511162984582267509393367603096456785953785)],
      .solve (.binary 1) [(8971,5809),(31,612283465245213663462057808678668112412153419867484856138883191598652358414542185925620941054515867712187312982308746775869850818253606318836261648726055103766929588975090793776624640569013737439503402063898352534006290063925723370535553570946484548372693816561747841502930892700498312835174072717693394954724726153125779132283457876766010408781193983100486971852026489050011858273004498726296870905623979448044496199088616994998521)]] (by decide +kernel)
  have b8991 : Scope 8991 8999 :=
    certify 8991 [
      .solve (.binary 0) [(8971,5458),(37,415682579408161468065995739318463029993956632793910547207027014954682483197043041894672796717199525244931302095836179665259789544566342259123379809167142673379413466410470301037877503038193239934639010229854406651799914724264893943054075692020759082758194260362465090746320028350558708947432621427996321647645388880781831606309116840569323939343451247271236567893483112149336556463)],
      .solve (.binary 5) [(8971,2492)],
      .solve (.binary 0) [(8971,7957),(23,67458714695000792053802)],
      .solve (.binary 1) [(8971,3535),(1499,845229342417229464)],
      .solve (.binary 0) [(8971,6586),(257,1671495509738189766347407498640417873600676164825133367516860113507943316630385221459)],
      .solve (.binary 2) [(8971,4601),(173,196484934873565124639967656799533752543571337757864675487209833634366233931891654316469428807652673311131268239101530)],
      .solve (.binary 0) [(8971,3216),(2999,8258293748)],
      .solve (.binary 1) [(8971,3063),(409,2233396234653646412113161189187263556383243584346176164811)]] (by decide +kernel)
  have b8999 : Scope 8999 9001 :=
    certify 8999 [
      .power 8999 0,
      .solve (.binary 3) [(8999,8249)]] (by decide +kernel)
  exact (append (append (append (append (append b8751 b8759) (append b8767 b8775)) (append (append b8783 b8791) (append b8799 b8807))) (append (append (append b8815 b8823) (append b8831 b8839)) (append (append b8847 b8855) (append b8863 b8871)))) (append (append (append (append b8879 b8887) (append b8895 b8903)) (append (append b8911 b8919) (append b8927 b8935))) (append (append (append b8943 b8951) (append b8959 b8967)) (append (append b8975 b8983) (append b8991 b8999)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block9001 : Scope 9001 9251 := by
  have b9001 : Scope 9001 9009 :=
    certify 9001 [
      .power 9001 0,
      .solve (.binary 1) [(9001,750)],
      .solve (.binary 0) [(9001,7902),(3001,15608520443)],
      .solve (.binary 2) [(9001,8910)],
      .solve (.binary 0) [(9001,1161),(1801,7992979563057372)],
      .solve (.binary 1) [(9001,3620),(79,1391024249829050276752442332907997142566541682150745588279164172907029245838393854631544446169113015987826601367866576481486134215708635015804283852209164003538985665641155836546960275203272385575318276883643128847940)],
      .power 9007 0,
      .solve (.binary 4) [(9007,5254)]] (by decide +kernel)
  have b9009 : Scope 9009 9017 :=
    certify 9009 [
      .solve (.one 317) [(9007,749),(563,43166056277899440829874477562075711699980013)],
      .solve (.binary 1) [(9007,8693),(53,38784693423817165092114207670676986931835375567967546504940951828787577535283955504245622197205044988749399083068721911617564787784769243773212377681325228635403179397234271003385293334333670363598368215944547729684589784672267921220663169701896570621307383373560463689224514832487251591370474)],
      .power 9011 0,
      .solve (.binary 2) [(9011,8260)],
      .power 9013 0,
      .solve (.binary 1) [(9013,751)],
      .solve (.binary 0) [(9013,6421),(601,19039589220809367617195312545990101578810)],
      .solve (.binary 3) [(9013,4671)]] (by decide +kernel)
  have b9017 : Scope 9017 9025 :=
    certify 9017 [
      .solve (.binary 0) [(9013,3545),(127,155074272693877531559046399409563103201757293372728262530961166895919437399495762433991359094119368148558357831209354789925342440564162041480949659237)],
      .solve (.binary 1) [(9013,4644),(167,32956009192819059559916571343266102401277067577657947555961267933022076469967990800711509664652227455366046373140162651)],
      .solve (.binary 0) [(9013,6605),(311,30061473625006492169548674871674467952026316653292609629851356030647627)],
      .solve (.binary 2) [(9013,2522),(41,809502420066553386716384840509854213523262872697211412686086481938043415029671132862378391388267849088813110352889956966919537982076854209988608958949688737482116231622871324564440619646410797374426718343435697781276576395741621294169834779853759019630003868433490856867306440358266957545701430496206713122552976849933314604229628312915718748014877888545)],
      .solve (.binary 0) [(9013,6536),(97,32763728037379842147624755124965439600707443716449829141405315960673326285939144427929693149783715084956039072253755206095937208169034767217776187553728705581298057905594555724995447557)],
      .solve (.binary 1) [(9013,4707),(347,1098218324330565280004755886151460019471546290983181144620575014901)],
      .solve (.binary 0) [(9013,3498),(1289,1080966445580988530251)],
      .solve (.binary 6) [(9013,5549)]] (by decide +kernel)
  have b9025 : Scope 9025 9033 :=
    certify 9025 [
      .solve (.binary 0) [(9013,7622),(19,14571280368519987878706531557573)],
      .solve (.binary 1) [(9013,8996),(4513,11296402)],
      .solve (.binary 0) [(9013,5620),(17,82428914533767137370625597473069399923292846600590760071578832397366210523118882114070607966954319371174151578206297976470619478125048627140305206703322519175326619495916705805955118551468236204562220697683424255136531813371140035054245230684086068671943842725241875935566150100205884359265769014604694413390851949530152400752543689931511974407590282991204801450264093330372097033984591371305819839683601717930157271063296171029193221522655669368022582130832770922540112661827299465317194279534152821956773973491256957462184329919176232320944870084968261386678018213731964892393614295321190622057075910997730160209730177712056290869047136380188025932919)],
      .solve (.binary 2) [(9013,368),(61,554365731513661393559658428216903767540984050170556582702259790976720725649215604669904839812177373720945180560392169916523839626591324259829029845284783013313864589982419270274990318814176890196734020541846053842979387509034930612850792037067222633793910304758776)],
      .power 9029 0,
      .solve (.binary 1) [(9029,3762)],
      .solve (.binary 0) [(9029,8763),(821,90083829144493571889646710985406)],
      .solve (.binary 3) [(9029,5761)]] (by decide +kernel)
  have b9033 : Scope 9033 9041 :=
    certify 9033 [
      .solve (.binary 0) [(9029,3069),(3011,18207623775)],
      .solve (.binary 1) [(9029,1444),(4517,12498857)],
      .solve (.binary 0) [(9029,2026),(139,14956916327962462710669838448262839070416355422809841875904257204172498705617048521116014006635692333903342206519178494759548763524203519965)],
      .solve (.binary 2) [(9029,1346),(251,112269270215482329520341257539996083442494637841468496237863159246776178953914217325717)],
      .solve (.binary 0) [(9029,8213),(1291,5121980509010153800354)],
      .solve (.binary 1) [(9029,876),(4519,8290937)],
      .solve (.binary 0) [(9029,3710),(131,122572052063142693959601500108686332388497516089384771434951389539717601334786473909674306193223546353314897658156954933054166298177487844165402001)],
      .solve (.binary 4) [(9029,953)]] (by decide +kernel)
  have b9041 : Scope 9041 9049 :=
    certify 9041 [
      .power 9041 0,
      .solve (.binary 1) [(9041,3767)],
      .power 9043 0,
      .solve (.binary 2) [(9043,5275)],
      .solve (.binary 0) [(9043,6777),(67,2076217523950577989241993457377225552506900191510405599408285870922323708622262938119695932150358845144208164575589569344959422563892773606583149608694613245452040629430068439217252729409553012758333880360167022139584421388766052415049134572273137)],
      .solve (.binary 1) [(9043,3762),(4523,16161755)],
      .solve (.binary 0) [(9043,6834),(109,7149944425107134813173562239924252887064130207689112874316980855416867254429196336863356946998594523001888551466966254837805128671568421645359471893059880303848905301708)],
      .solve (.binary 3) [(9043,5295)]] (by decide +kernel)
  have b9049 : Scope 9049 9057 :=
    certify 9049 [
      .power 9049 0,
      .solve (.binary 1) [(9049,754)],
      .solve (.binary 0) [(9049,4716),(431,15061105142591255041297092411654889371457134341803163718)],
      .solve (.binary 2) [(9049,5211)],
      .solve (.binary 0) [(9049,8456),(823,104799944568619667479138075588724)],
      .solve (.binary 1) [(9049,8799),(503,3736021799291610610423571807460976453812657945077)],
      .solve (.binary 0) [(9049,6473),(1811,18093498179020685)],
      .solve (.binary 5) [(9049,226)]] (by decide +kernel)
  have b9057 : Scope 9057 9065 :=
    certify 9057 [
      .solve (.binary 0) [(9049,2398),(3019,23414509203)],
      .solve (.binary 1) [(9049,2739),(647,1570160582596129971035313669479232029917)],
      .power 9059 0,
      .solve (.binary 2) [(9059,8304)],
      .solve (.binary 0) [(9059,402),(41,163039400900797844005499013134632828460751899692018845548512457388038818837646290741674223625787670136602963849947759513140257679094838601391711235435151945989948307241055398877013796343588750741176084544604898328736013102883322219732232805503583621136656437304134641392355040673628857581930993775267169878211416433021709899362264365460367097677812014495141)],
      .solve (.binary 1) [(9059,2022),(197,836529041968488373293763013206678788206660299534134703825076569106720438326405779416548479806585353706119)],
      .solve (.binary 0) [(9059,5283),(53,3565884264655167176310248676306952053099323150967410797805830832409009386716745399396753528720694815510004069637628910709048234652448630185826315462250671196469967892733680096522377175738223889508931740450702482289008456566267812743019641334257283385828676253649469722829775240703573503409863403)],
      .solve (.binary 3) [(9059,5564)]] (by decide +kernel)
  have b9065 : Scope 9065 9073 :=
    certify 9065 [
      .solve (.binary 0) [(9059,4467),(37,875488970635993322773134457587003108955465098698348114666150503563787800154193643801604906192644207988052402402562942158923542215773102606691171511338060312893384481930914299338219069029526736585358088281663435923613831105503247054395014545099855911447230262296691514747668565710767860120536946508717766909284442214372229868336345117419080784966272111018747998033376489896906866058390)],
      .solve (.binary 1) [(9059,8197),(1511,6380570956868226285)],
      .power 9067 0,
      .solve (.binary 2) [(9067,5289)],
      .solve (.binary 0) [(9067,2159),(3023,4723889142)],
      .solve (.binary 1) [(9067,7657),(907,171486802128355322072490173072)],
      .solve (.binary 0) [(9067,2498),(193,184524192296259371320479803260388958970900255084238594165286083504371763580201003917540457160712526309211622)],
      .solve (.binary 4) [(9067,7127)]] (by decide +kernel)
  have b9073 : Scope 9073 9081 :=
    certify 9073 [
      .solve (.binary 0) [(9067,4720),(211,2123681457415900859687090331929409479854401122353887170144564836383296902171351575155566226645516682)],
      .solve (.binary 1) [(9067,855),(349,1189407118981078333464438271360477777592288495311816948532787943264)],
      .solve (.one 167) [(9067,4423),(349,413535355455319205422299234695450225174589597355394616826334160765)],
      .solve (.binary 2) [(9067,7647),(2269,16334203689324)],
      .solve (.binary 0) [(9067,8834),(313,1629503496405951633844772560749134307016705589769102566716986698525664580)],
      .solve (.binary 1) [(9067,5973),(89,3684355623375782564841598409070734588435092324041432153076441960475642264987063500027182999558610455852033059144316085722065479385519246433768550450924667923242188601151157765471353774557204040964376)],
      .solve (.binary 0) [(9067,1754),(1297,2757812860162914662268)],
      .solve (.binary 3) [(9067,593),(227,15391733165241807923500107915380833118261367175791453590940182208437230614966034675104633864785)]] (by decide +kernel)
  have b9081 : Scope 9081 9089 :=
    certify 9081 [
      .solve (.binary 0) [(9067,4880),(1009,121886759893577738649244832)],
      .solve (.binary 1) [(9067,4250),(239,881373513940928836491615522043378152690630722062358962246376682594065984615086203931779858)],
      .solve (.binary 0) [(9067,1572),(293,20841857548756185686673932402902389299954764459111010137862335929370926319132)],
      .solve (.binary 2) [(9067,1924),(757,25913386187850246051406792445045278)],
      .solve (.binary 0) [(9067,2552),(79,70376685592853515608733795994343092382802290148398108566013786685530725028646418620363870531057201063473994889043922379976376636208271811170768262620847080474264693762764869980061384035372280442829051937449697337137648)],
      .solve (.binary 1) [(9067,728),(23,5689230848331065486162898553644404350747876789208629944230332394021257550587730955332862205200636603353728376388681835249977045547958810761531810671307069490762199012607412020201174619161799184482632092295122568863328505825522216568956364832283927097090809942140123986516080171125384623738799209637120641421731872485721635642173560160273841788094884555392782761788778640845118564577102347623007319782892822632236035482442575517651547340037078375336165050646022333812630297052624897037253212206794078076586971626392603910558249649100751666)],
      .solve (.binary 0) [(9067,3226),(233,143822568612816726314496628149304006135356903812967933010749614720297678425453960068838762045)],
      .solve (.binary 7) [(9067,4546)]] (by decide +kernel)
  have b9089 : Scope 9089 9097 :=
    certify 9089 [
      .solve (.binary 0) [(9067,1422),(149,2072375094510609629993702691792799912329855528010862228773728264877052145466118099206246961978068575434831512894117256887049115010218)],
      .solve (.binary 1) [(9067,3712),(101,945511626844462465358412005013805592232879343041302925914002321355004086250720264080144095672952917030202129157627859603802453083547196647467514231503104998462534919432147465808137)],
      .power 9091 0,
      .solve (.binary 2) [(9091,5303)],
      .solve (.binary 0) [(9091,7648),(433,9114576099787998414034523459934529115242486272002174028)],
      .solve (.binary 1) [(9091,5513),(4547,12176613)],
      .solve (.binary 0) [(9091,7450),(107,2057478783795962440680425190761907479630274608443973751463570346444226950710642412207254534050842512887958221018469505030930532283439330603207443760270815470206786468732454)],
      .solve (.binary 3) [(9091,6183)]] (by decide +kernel)
  have b9097 : Scope 9097 9105 :=
    certify 9097 [
      .solve (.binary 0) [(9091,6651),(827,87631026742143639296716311999425)],
      .solve (.binary 1) [(9091,2586),(4549,1658081)],
      .solve (.binary 0) [(9091,474),(337,109922733250433324468661694189133725339777566823871687737534340630786)],
      .solve (.binary 2) [(9091,3823),(337,47340459939496954415920573908706341387001413300332504870081698034475)],
      .solve (.binary 0) [(9091,379),(479,321532952574867552160324169390399953493083832941835)],
      .solve (.binary 1) [(9091,6180),(41,421613938676154115793990586119022495898531273456961872586461454079977553553334063139412663234240052471157861143300029530967016182652726772178416974290255366069594378047333235143661085262000460292055194021474504066313177383925505914669272014938771915681972237472880089692837376189592817453624128773620387365721075147687459705834442543137599349016617309255431)],
      .power 9103 0,
      .solve (.binary 4) [(9103,5310)]] (by decide +kernel)
  have b9105 : Scope 9105 9113 :=
    certify 9105 [
      .solve (.binary 0) [(9103,7532),(607,516153315896439141524023599504328575043256)],
      .solve (.binary 1) [(9103,1628),(157,1993102469883921566248981973748690566471008438003599860505362957913068063492949062645603928541457901419161691223052734358454984)],
      .solve (.binary 0) [(9103,8403),(1301,1689903624002681091992)],
      .solve (.binary 2) [(9103,7922),(1301,3499964692433295211388)],
      .power 9109 0,
      .solve (.binary 1) [(9109,759)],
      .solve (.binary 0) [(9109,2317),(3037,18491831355)],
      .solve (.binary 3) [(9109,5211)]] (by decide +kernel)
  have b9113 : Scope 9113 9121 :=
    certify 9113 [
      .solve (.binary 0) [(9109,817),(701,7226188854859004304089775509702052038)],
      .solve (.binary 1) [(9109,2945),(701,9804425330802525557983919272031821191)],
      .solve (.binary 0) [(9109,1625),(1823,17892410452328907)],
      .solve (.binary 2) [(9109,6895),(53,108477075598923254840204271275468396896536281613995640334979930641924761854978366205695936891675521272988958003371368552489328575050367928435616311377420662734477140968438552922324706056578382035834276738832672741441312420053067426320674906158818299066316180720991840386026253691880451950700910294)],
      .solve (.binary 0) [(9109,3382),(1013,682538013547539499853963427)],
      .solve (.binary 1) [(9109,2113),(97,3943175342869103594766912658465747999351808828022359992407280526452147176524416659946575475913846989592217729256205523074123454103018313495343754166410754039068681198481204367679929909920)],
      .solve (.binary 0) [(9109,6395),(829,17732853779558709059026961806358)],
      .solve (.binary 5) [(9109,4855)]] (by decide +kernel)
  have b9121 : Scope 9121 9129 :=
    certify 9121 [
      .solve (.binary 0) [(9109,7207),(1303,2674029327111239784075)],
      .solve (.binary 1) [(9109,1170),(4561,9456907)],
      .solve (.binary 0) [(9109,8609),(3041,6439438096)],
      .solve (.binary 2) [(9109,6875),(2281,5166752182274)],
      .solve (.binary 0) [(9109,6741),(73,42836921410714951991986661441152995404469444861264324327501029639853326007811629472722447266239483042839930692424329174187140454314376738195432058678888200552528161909747871620304715031154998508337612748458277072230259103654661007508)],
      .solve (.two 43 [39,34,26,7,3,33,38,30,11,41,10,8,25,27,10,28,24,0,6,21,24,4,4,9,31,1,29,35,6,2,27,39,35,35,32,9,28,20,3,17,15,8,32,15,1,28,30,37,39,14,42,5,4,4,21,12,31,12,33,23,14,6,4,13,2,26,37,14,18,34,20,0,26,5,12,9,22,1,13,18,25,29,31,21,20,38,4,10,30,13,29,4,4,0,41,4,9,25,36,12,13,37,16,22,31,14,32,15,12,15,13,17,37,1,10,37,8,34,38,16,19,35,2,19,37,40,34,31,22,20,20,33,15,40,2,34,15,23,9,5,7,25,17,19,10,39,23,3,13,13,30,26,11,42,26,8,10,39,37,32,5,40,13,40,34,35,5,7,27,0,23,30,24,8,31,26,33,21,17,29,17,11,9,14,35,32,18,16,27,28,32,40,0,8,35,27,12,6,25,10,18,3,2,15,40,7,41,19,23,37,2,40] [23,34,19,21,12,40,9,40,16]) [(9109,2496),(2281,8007593709514)],
      .power 9127 0,
      .solve (.binary 3) [(9127,5324)]] (by decide +kernel)
  have b9129 : Scope 9129 9137 :=
    certify 9129 [
      .solve (.binary 0) [(9127,4559),(179,1074067165329751417846266005052680629482827633316449190612372880172875977209520944408890786141704592233218872953173)],
      .solve (.binary 1) [(9127,6704),(83,8374703699627165119943195331446687500166759726644832616840581417076112779753310601361450854324625516576757628807581773168643850459293879841083778156245762095543425227980829686817519403330895030647347872832998298)],
      .solve (.binary 0) [(9127,911),(397,322612604073041483533939737885800776050691249173622344812561)],
      .solve (.binary 2) [(9127,3407),(761,11546795414254317625039186345729196)],
      .power 9133 0,
      .solve (.binary 1) [(9133,761)],
      .solve (.binary 0) [(9133,1446),(29,43664588494044472999523809458730864336916245490609785274610777501471193498682036393347769882543854822906382527564141799224294471802442840095695581923349556237344395470293959738457879553503590700856104395172205103126453921428662810937163329938037509137921863984676446242555231475903407671707888523582818997586812923660546337290264436402718531906174097491474660824406547348439591559707668607457868870807814908018961492975110679993967696789857183268286175458290143)],
      .solve (.binary 4) [(9133,1658)]] (by decide +kernel)
  have b9137 : Scope 9137 9145 :=
    certify 9137 [
      .power 9137 0,
      .solve (.binary 1) [(9137,3807)],
      .solve (.one 157) [(9137,8735),(1523,5778836694799711811)],
      .solve (.binary 2) [(9137,3852)],
      .solve (.binary 0) [(9137,4472),(277,13364393484611493082909456417092820572448145919983575650832626454617654618945341)],
      .solve (.binary 1) [(9137,708),(653,2345700249642113741742258992390559229183)],
      .solve (.binary 0) [(9137,8218),(223,19908175133335194680109827258305895206246811108348623764248037132571174660478596293005100653694)],
      .solve (.binary 3) [(9137,8021)]] (by decide +kernel)
  have b9145 : Scope 9145 9153 :=
    certify 9145 [
      .solve (.binary 0) [(9137,8928),(31,56797663548943527553010694128357502138712695714415804508927119439301029947198920087091174689153497195068372640967767236517486070929514554334854128091417881799218554373826944485302875046021888667068107316291477024698537579319834882266912537708722523392111157761668423127755267245860986157644100541788683213538851450772139683695881669923730232786140505416585389652624560940910049033728643376205463757851135416850096017863950935278872871055506)],
      .solve (.binary 1) [(9137,1905),(269,34157943812323153648890355221737595954902824124589885125197026263080925220788758364)],
      .solve (.binary 0) [(9137,1898),(3049,15823979946)],
      .solve (.binary 2) [(9137,2000),(2287,3784377614970)],
      .solve (.binary 0) [(9137,3542),(1307,1320944756577867932561)],
      .solve (.binary 1) [(9137,4572),(61,2495478888530081731715898154972244552809538216029189065565856846318248873134615868496666479121543267126895819410104578571732445932684943339118625950982944348834042006579259586386352475096429484719292234460090138686199754080739823162704682354731529289311902626436381484)],
      .power 9151 0,
      .solve (.binary 6) [(9151,5338)]] (by decide +kernel)
  have b9153 : Scope 9153 9161 :=
    certify 9153 [
      .solve (.binary 0) [(9151,3391),(113,17102012240578349203784463217319392582674997825214901151881013001895946432158441885885635884053775183542491576693773867040684318157323357452506373926270855518770343540)],
      .solve (.binary 1) [(9151,1457),(199,3502769123329238016889970572813250493014785864003790723386549223286150930307043528094198028571993933334692)],
      .solve (.binary 0) [(9151,7468),(1831,17753916052799629)],
      .solve (.binary 2) [(9151,8257),(109,996538155774768199698387314161245869603594016815948158318736117325661433579374282043815771888937090143090483113842610413292823828748848055053894764826838011515081931777753)],
      .power 9157 0,
      .solve (.binary 1) [(9157,763)],
      .solve (.binary 0) [(9157,6571),(71,47541401421363649169306682771229314220380091828665582016988250863245568786836372312108106985297373193441898062764623646199072753219991804365291177176149467425304379654974990923262430869829570509869646529869486137585281493490196024446914121)],
      .solve (.binary 3) [(9157,7234)]] (by decide +kernel)
  have b9161 : Scope 9161 9169 :=
    certify 9161 [
      .power 9161 0,
      .solve (.binary 1) [(9161,3817)],
      .solve (.one 179) [(9161,1799),(509,1364786172554800546732718879665078422969447923096)],
      .solve (.binary 2) [(9161,5587)],
      .solve (.one 157) [(9161,7399),(29,156421699677680028234671348028898564537954887976785201316799428286564256065468321451213691272318181482090069034037308347328216924691790675203360121209247377405942602965154855077840848566975670722277216723352297244233235243653348014805613387527446201127523785926147380667670869652887901199972092586733295666698772668014779041063065015637256587109880763312510479132181029450334594114045526619231120097972974896849256673673504113180425857650711149863488147482851376)],
      .solve (.binary 1) [(9161,5526),(4583,46845)],
      .solve (.binary 0) [(9161,5540),(103,17523430335067534049683206358306615511185048089275488458765111262472154703397474441825834920169097015600785877406918529277810156226982490521768758517609833313260873444171976882413)],
      .solve (.binary 4) [(9161,1849)]] (by decide +kernel)
  have b9169 : Scope 9169 9177 :=
    certify 9169 [
      .solve (.binary 0) [(9161,5638),(173,27561557537558538344610540850328990087553914202543071348107542668844728912380973574748379938089640567760145628035129383)],
      .solve (.binary 1) [(9161,6308),(131,1482178968102083620707535551846941555544419880352872784025292274840377688755997045020735656649334157959565571815588702157824463750132677425563808106)],
      .solve (.binary 0) [(9161,8628),(1019,161869254598111285391545666)],
      .solve (.binary 2) [(9161,5864),(2293,6455302589011)],
      .power 9173 0,
      .solve (.binary 1) [(9173,3822)],
      .solve (.binary 0) [(9173,3125),(367,7196730736635580849646428579762916182992756188607851902215346663)],
      .solve (.binary 3) [(9173,4450)]] (by decide +kernel)
  have b9177 : Scope 9177 9185 :=
    certify 9177 [
      .solve (.binary 0) [(9173,9113),(23,1392419170948359633586833579399164375512229509346042621925278859057210661436265583604852052565335805600878273727150616698011457448010867936596272170485464951696747542210705715244954584272553275005100947641372665323220509148056743555417812996954646380549604449361798000674337929960073572820675798567240146775813305107685585349903488136632486032237610088123558503044194990179614844158472583631925659641665104812833689686118523442528248824599080310827817711016016758456252078473185149970083910564801269792011001146324617065044961554927941911071472)],
      .solve (.binary 1) [(9173,4599),(353,1073650008535826145606494074316021612766810112638900377550309616601)],
      .solve (.binary 0) [(9173,2061),(137,49835932660827962539773002522679163886144459517358886444803499847297833879313611353753534829512584160047892906149769286040213499252715834576596)],
      .solve (.binary 2) [(9173,6268),(137,21594429660477467716084059581557586367497017557534948809177708332716852902860517538138249566087236152698305481452465373005084880825156151630647)],
      .power 9181 0,
      .solve (.binary 1) [(9181,765)],
      .solve (.binary 0) [(9181,476),(3061,8696881942)],
      .solve (.binary 5) [(9181,2228)]] (by decide +kernel)
  have b9185 : Scope 9185 9193 :=
    certify 9185 [
      .solve (.binary 0) [(9181,1141),(167,97353989408318631717907829740148340343701347120418073967103620626573562186662126480635390983164244518128798468685472249703)],
      .solve (.binary 1) [(9181,5674),(1531,9463486994185328540)],
      .power 9187 0,
      .solve (.binary 2) [(9187,5359)],
      .solve (.binary 0) [(9187,1840),(1021,239850421210860869373104398)],
      .solve (.binary 1) [(9187,7706),(919,328145767980312515060066134171)],
      .solve (.binary 0) [(9187,3554),(101,164058389201448141104624975331498011349740884983602484606668043810495196196374974185500128709498829600186852491227539161973797779517278668337288705867899189309680603985750783300917232)],
      .solve (.binary 3) [(9187,6224)]] (by decide +kernel)
  have b9193 : Scope 9193 9201 :=
    certify 9193 [
      .solve (.binary 0) [(9187,8593),(317,2425473070645820507504131360924385889344331754103076408722919756335737749)],
      .solve (.binary 1) [(9187,5848),(4597,18324382)],
      .solve (.binary 0) [(9187,534),(613,37579618217763221864692095189301218420572)],
      .solve (.binary 2) [(9187,1684),(19,1251416044061335023447899007782274899365800748502019651373127197051967236488336643567225625568331547736262362774696707485170676044279252653383626215073935900620397148941524032943217073584939192140080051417800138653452653709009826050305379394365203804799044187654680478990618915761031350776102599820122691369499943537259003621075572670349459921501783804152334879415057927651163772686247689996638461778115992048478484335363606786838899311146587076591206063095103953682353625365177499060342899698844183176355936019525006881626176399531753429523625610074239704991001388816013892584364047153534965668520296786636508839466946)],
      .solve (.binary 0) [(9187,1151),(541,20342469760079660072686765591135903713466070687)],
      .solve (.binary 1) [(9187,5315),(73,4279182991449314677936351758689975028994029296546571455447033565446119778968758425977075550106790724277579971557426209889900593175791358796649314448908509462389838541838723317629067545033947852061549778525704130130623277155701743554192)],
      .power 9199 0,
      .solve (.binary 4) [(9199,5366)]] (by decide +kernel)
  have b9201 : Scope 9201 9209 :=
    certify 9201 [
      .solve (.binary 0) [(9199,231),(3067,9313296896)],
      .solve (.binary 1) [(9199,4856),(107,3145003283802399730754364220164630004577705472907217020094314672025573025575172253871465656913442949544792587445184997411250224851602974048315560282253164073209956023049282584)],
      .power 9203 0,
      .solve (.binary 2) [(9203,8436)],
      .solve (.binary 0) [(9203,8860),(263,518165414938784180069886713415347645226708633199600514154022957350016091600516774739)],
      .solve (.binary 1) [(9203,5397),(4603,5126306)],
      .solve (.binary 0) [(9203,9044),(31,47153855823696437879783948607341478532945562325211076544623298277636668783886598822439523158056561736864123837042230504916884741895254701630043625272411850012920507882982940084493374333855367030585412360803768850768286428408049856057286272544974128667603862474148545116935557565118984471792619688992164923913863045346559087653512763665981878580943780949391185276398739972914028166753641772297475146776438040781136752858301963887872859376835177)],
      .solve (.binary 3) [(9203,7152)]] (by decide +kernel)
  have b9209 : Scope 9209 9217 :=
    certify 9209 [
      .power 9209 0,
      .solve (.binary 1) [(9209,3837)],
      .solve (.binary 0) [(9209,8808),(151,7114209265487756520623698627858483638583550722251829978597914198886997964221283711898738888205677163683390475124333804280877565314509)],
      .solve (.binary 2) [(9209,4637)],
      .solve (.binary 0) [(9209,4213),(83,380681124466296150408945541926543334517850486894828423571834036467496148091884750563866161312035501079471747986266881433483296341563717555454248466935238311654647083156565393543279377284963193394077052367503238017)],
      .solve (.binary 1) [(9209,2836),(271,10881799864936270490370050172427593360963142955650152816129926103998269807248337623)],
      .solve (.binary 0) [(9209,5401),(97,519498638082172797477724448302644143138483828730647338104165152343180643689269042646991369033717632147910620023705416110879877595651157426816006358491841367992939014886268349957286610743665)],
      .solve (.binary 10) [(9209,5861)]] (by decide +kernel)
  have b9217 : Scope 9217 9225 :=
    certify 9217 [
      .solve (.binary 0) [(9209,5611),(709,5189437853685384286836044070928618665)],
      .solve (.binary 1) [(9209,5498),(419,465082302202893870964328055847366296104706332899301012926)],
      .solve (.binary 0) [(9209,6335),(439,5131436828463755230551626689638291086930775691705375350)],
      .solve (.binary 2) [(9209,3691),(461,121948643770904754403536869099659737001666875538309086)],
      .power 9221 0,
      .solve (.binary 1) [(9221,3842)],
      .solve (.binary 0) [(9221,8160),(401,437765120697057563612468704806577946286046972555313452843159)],
      .solve (.binary 3) [(9221,6467)]] (by decide +kernel)
  have b9225 : Scope 9225 9233 :=
    certify 9225 [
      .solve (.one 173) [(9221,7486),(1153,760248946455224271346084)],
      .solve (.binary 1) [(9221,3054),(659,2829065813681278213239516073320546190281)],
      .power 9227 0,
      .solve (.binary 2) [(9227,8458)],
      .solve (.binary 0) [(9227,6296),(839,27691334112231695529444106801753)],
      .solve (.binary 1) [(9227,4642),(839,95347363304598801985398689550349)],
      .solve (.binary 0) [(9227,2047),(181,5981318318321988599944471607872397445832889445436411064245302506252840144408566846328342233617447829584561268411051)],
      .solve (.binary 4) [(9227,5967)]] (by decide +kernel)
  have b9233 : Scope 9233 9241 :=
    certify 9233 [
      .solve (.binary 0) [(9227,6728),(1319,2789179771091256190832)],
      .solve (.binary 1) [(9227,5927),(19,944983782774978104745864415700014792880210597855140180029191235060627601210201916208646054113465282753658436292945104487457663854371026965105339795921783976214369499224727137374899013601739886686673759754195137718797907239720481002042852929727643290091009668670946392934071463125870547061583585953902930533322099709137823392679962045833712419911850220617278109820425616122809600920302923212669820089521193911093932164322933134859484387430780714961491324593255593231085763187389342618216259613281278992163673599759833493346876199307164991596072139702173156420444431906825651300115477495568462498661959013350095951188533614)],
      .solve (.binary 0) [(9227,9050),(1847,1594490183250029)],
      .solve (.binary 2) [(9227,1379),(2309,5148644498408)],
      .solve (.binary 0) [(9227,7212),(3079,25539133223)],
      .solve (.binary 1) [(9227,240),(149,545742404181381903196652364895547438929812943305260598827946769973805150442737559534662303296275022259653892596793205531427699663115916)],
      .power 9239 0,
      .solve (.binary 3) [(9239,8469)]] (by decide +kernel)
  have b9241 : Scope 9241 9249 :=
    certify 9241 [
      .power 9241 0,
      .solve (.binary 1) [(9241,770)],
      .solve (.binary 0) [(9241,9051),(79,409216631889324796263632235085311572962775938287014220468736198732941517306350844173299797584836797579956506083937087060236570480167536335909193071730446796276347654594008777174230706435333790713694798143612964182509716811)],
      .solve (.binary 2) [(9241,9205)],
      .solve (.binary 0) [(9241,2061),(43,47771989)],
      .solve (.binary 1) [(9241,8621),(67,935962221291959334676558947146489032673386093695105670584225741169860259228158663787211120006795725114853559784846995481915103727324126134596459965382455615836726283753484130797198267533714111871641129908471202701727963226914213838849272683529557368955)],
      .solve (.binary 0) [(9241,9211),(1321,1705691605403076205832)],
      .solve (.binary 5) [(9241,1664)]] (by decide +kernel)
  have b9249 : Scope 9249 9251 :=
    certify 9249 [
      .solve (.binary 0) [(9241,8049),(3083,21569982300)],
      .solve (.binary 1) [(9241,3039),(37,97135788743584225492714403732583209056842230434025901559643297963015266722232216721368236333717728089683224374022501274447214483891229707071673947873837565041393487689422373407617780400062433269314457810221058924517052299571480035743514315423573138950980992289411475975625340879501401616406854234192022940441131830957248896012753434147548431779039778203078389334089893173924020253341677005285)]] (by decide +kernel)
  exact (append (append (append (append (append b9001 b9009) (append b9017 b9025)) (append (append b9033 b9041) (append b9049 b9057))) (append (append (append b9065 b9073) (append b9081 b9089)) (append (append b9097 b9105) (append b9113 b9121)))) (append (append (append (append b9129 b9137) (append b9145 b9153)) (append (append b9161 b9169) (append b9177 b9185))) (append (append (append b9193 b9201) (append b9209 b9217)) (append (append b9225 b9233) (append b9241 b9249)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block9251 : Scope 9251 9501 := by
  have b9251 : Scope 9251 9259 :=
    certify 9251 [
      .solve (.binary 0) [(9241,490),(29,9916327516916328)],
      .solve (.binary 2) [(9241,917),(257,567876882609522186849906829890158543269315016869377894107790808453647971304265914273677)],
      .solve (.binary 0) [(9241,6432),(487,711637591058342361647718681123970370588243227107813)],
      .solve (.binary 1) [(9241,3760),(661,2353529028241449601565712399086920423335)],
      .solve (.binary 0) [(9241,8588),(617,191833824192504475533513735888328143967011)],
      .solve (.binary 3) [(9241,3683),(89,20364206786648480752764719887313096634126164973940188376499795117119186147382425617805058735781136490838127394403841881565603043401757486047348745628495275876343438895742592327212075226860123562266533369)],
      .power 9257 0,
      .solve (.binary 1) [(9257,3857)]] (by decide +kernel)
  have b9259 : Scope 9259 9267 :=
    certify 9259 [
      .solve (.binary 0) [(9257,205),(197,27573489648281793978030950328456248163164649476705889385469211095333546865786237863046635362575256762484460)],
      .solve (.binary 2) [(9257,1123)],
      .solve (.one 257) [(9257,2705),(463,29078522790021342819391023907412987493051547365665399)],
      .solve (.binary 1) [(9257,1484),(421,4480829834768293070923267630454842726589374117286429976064)],
      .solve (.binary 0) [(9257,2000),(157,1470216372609782813021856399973619839600268730182118862767215812158794577447973683179849639629221424509336813544385232551452070654)],
      .solve (.binary 4) [(9257,2699)],
      .solve (.binary 0) [(9257,6264),(109,38992749377238365967685616446411825564489345375926586912676698605728515240117529465661738528509479876302871083392255943144389455513701869040564903788491446105556298328167710)],
      .solve (.binary 1) [(9257,2507),(113,278921477985514932375123925874219371812287077932886237892014805816644193443519729120527822794759794727217163524228911757634008516828838711416890023101664058717486873644)]] (by decide +kernel)
  have b9267 : Scope 9267 9275 :=
    certify 9267 [
      .solve (.binary 0) [(9257,2934),(3089,8840789289)],
      .solve (.binary 2) [(9257,4174),(331,35445155348342776656961582776512644980314187584429596991339165678140215)],
      .solve (.binary 0) [(9257,8692),(31,5331075259081413710833079105556637358234390413821414858984636019105072478456033502757329083863505718954120613978233934859506859109301263861097263716495460148567124377797115381325378443226427231230410439748458452587589811805593866315215736065164582810870788035964102065875581302900668093577453289045432747135931460923922996589100766828903691668176459631240889136976211103921176825062001931483863859540656263647210331881561754180427125098527149423)],
      .solve (.binary 1) [(9257,4854),(103,6525455865543225564193569383120178899203601369244818432990915663202130839933268118430415372014116733526691157086044193682263370939771443040595440686409175124350486646927565942886930)],
      .solve (.binary 0) [(9257,2331),(127,1012387620303627664175520201075778225274994271029974779293997422815217169504704201026865820012073650867068135943175767641263185607106703979369615413259554)],
      .solve (.binary 3) [(9257,4482),(61,10545426436885602391777689577178760127829873939783982430936840263902050629068731641606192414265360270749250597088850714674319925980159667674182723240399139157060719686923593867323648979875915773766798738411351734407136807700061287948838438277095575364973638352540126770122)],
      .solve (.binary 0) [(9257,6796),(281,30909909683567027700264093623652075933486642956672317081367666858116478698455688)],
      .solve (.binary 1) [(9257,1793),(4637,5634108)]] (by decide +kernel)
  have b9275 : Scope 9275 9283 :=
    certify 9275 [
      .solve (.binary 0) [(9257,1766),(53,13177937925082979473106601887590461550720368120232057545462776307145378148207023513580483315739258596799915860479804318465220340086193111016663482037285109404749220307947875032173156892845547274121306494773893486894740816783586170554951992705449219811872868193830190579973701771396971770506228041362988)],
      .solve (.binary 2) [(9257,8289),(773,43317037788636805481033584130922068)],
      .power 9277 0,
      .solve (.binary 1) [(9277,773)],
      .solve (.binary 0) [(9277,7628),(1031,546944768298793632865368659)],
      .solve (.binary 6) [(9277,963)],
      .power 9281 0,
      .solve (.binary 1) [(9281,3867)]] (by decide +kernel)
  have b9283 : Scope 9283 9291 :=
    certify 9283 [
      .power 9283 0,
      .solve (.binary 2) [(9283,5415)],
      .solve (.binary 0) [(9283,2525),(619,743686790038711122416111944686348111590856)],
      .solve (.binary 1) [(9283,1800),(4643,20127915)],
      .solve (.binary 0) [(9283,4314),(251,38809719101606309240778622779031638632024478454542266083892844834475186247885960433249604)],
      .solve (.binary 3) [(9283,7739)],
      .solve (.binary 0) [(9283,1232),(1327,6213397305581776586549)],
      .solve (.binary 1) [(9283,5996),(929,274089760478955307785765902897)]] (by decide +kernel)
  have b9291 : Scope 9291 9299 :=
    certify 9291 [
      .solve (.binary 0) [(9283,8771),(163,278876687252480903459404868745722397186216356946471874568436206702747394583886676530587576692286669269723725741076599271651798)],
      .solve (.binary 2) [(9283,8172),(101,19043016310741226766726394524672537824879624813693679444568020547973449862973256331261882897736965896963795268812024163473055613280440361489057894279067947932188952392794086787985284859)],
      .power 9293 0,
      .solve (.binary 1) [(9293,3872)],
      .solve (.binary 0) [(9293,8094),(13,7396788400277286418622959200946179825614461668032178143367236)],
      .solve (.binary 4) [(9293,3914)],
      .solve (.binary 0) [(9293,606),(1033,106603119229595946014427249)],
      .solve (.binary 1) [(9293,883),(4649,14078262)]] (by decide +kernel)
  have b9299 : Scope 9299 9307 :=
    certify 9299 [
      .solve (.binary 0) [(9293,5059),(547,8745904771548582792009722994305400199853542567)],
      .solve (.binary 2) [(9293,5100),(31,2478949681436638870807222996028588988654976554710213215639166547250848733505079846768287300357912688054921329925646637356002332398650538062280221513545297735894770915172104371343417286466259700101234739225546531697842583107222907432897493999422981862233064023699238169611826186335733515936253448307277852958478009778563997458779622539293273556161560085220775106159115404962809373970360187925966701600022709999819458133896935674220514503604818759357)],
      .solve (.binary 0) [(9293,6144),(131,1537143104463335275653982765892724100325672253063215563684549674010834600943654490395308922422792507003143732324726134481795953598699313480485745393459)],
      .solve (.binary 1) [(9293,1984),(4651,10036792)],
      .solve (.binary 0) [(9293,3901),(443,127530072684927279325244030842710427303478894431093860)],
      .solve (.binary 3) [(9293,6278),(1163,443783821380479586233807)],
      .solve (.binary 0) [(9293,5526),(1861,13021811620555565)],
      .solve (.binary 1) [(9293,2112),(47,11323238750129141598380348772905079597865970927726293041918828260663340625507809959888670702165390126378014476519068001068242780392764804325881787651583434562761947753684978722234021375921519417744924481330634118670123338178684416179078967002383432748721849960706207362028175056935226136574315064720000001498177107088407485984288161)]] (by decide +kernel)
  have b9307 : Scope 9307 9315 :=
    certify 9307 [
      .solve (.binary 0) [(9293,5476),(227,524198635177647810575217339633360772981543043381842469687639580604589957760923583197098271486927)],
      .solve (.binary 2) [(9293,1249),(179,1298619309057818818957118911576182890637117297710734624816402873570555546597712817873607697942841736649014106774335908)],
      .solve (.binary 0) [(9293,1264),(107,90859144869051328221493582320556160832249911112289499710524750874818636234959146271860411035544966237806136038753161940807794501208997459995895704646494583773971011118970452393)],
      .solve (.binary 1) [(9293,4180),(19,224855526673306527758356198103430859058416278196402002835873664271653808235769817040347989451287887472999566004555118382287461008111039623390854088811081534706155130190385826621994670561259427723058083251625833412854876835778487396838920994964392229660987260885058976474873958954402136717845670801275526355737595058825158850529281478302311573235862066338924957644623604886281105674352431937773041942941566332706695327846876251560973649662052508678853247283000050679550258159397087940999562028179487993158617497067119340381325683501770034530552448040949479023546229693129488863746875231340475357923395427991782418461102633683632)],
      .power 9311 0,
      .solve (.binary 5) [(9311,8535)],
      .solve (.binary 0) [(9311,4169),(139,197422056371266563839404396657525292510244659107409319148194065280603654966833608030860875296926775280802959191510707074216086068827675467127610)],
      .solve (.binary 1) [(9311,6342),(4657,20092607)]] (by decide +kernel)
  have b9315 : Scope 9315 9323 :=
    certify 9315 [
      .solve (.one 257) [(9311,6413),(4657,4865269)],
      .solve (.binary 2) [(9311,1949),(137,13993791730833262524163341511931630224899039670164275554915883680377175021480023427188034601774942869305082282335609740511420943619916459217396202)],
      .solve (.binary 0) [(9311,1012),(11,5387715)],
      .solve (.binary 1) [(9311,7317),(1553,756192596561015175)],
      .power 9319 0,
      .solve (.binary 3) [(9319,5436)],
      .solve (.binary 0) [(9319,8892),(239,337152747629669551332407453665370892989436022544020731133788538651314279414546245386514031324)],
      .solve (.binary 1) [(9319,5641),(79,28528894952758853662150482929186669669919573359148394659855908404640488226027527115509757437567491455285616147283454567060822542822111574263443690063641176489197610144978129792907580488712015541937678806628567126853874905835)]] (by decide +kernel)
  have b9323 : Scope 9323 9331 :=
    certify 9323 [
      .power 9323 0,
      .solve (.binary 2) [(9323,8546)],
      .solve (.binary 0) [(9323,8113),(373,1677095758969291005029844641526492161284660923456496003497508287)],
      .solve (.binary 1) [(9323,1458),(4663,14838466)],
      .solve (.binary 0) [(9323,612),(3109,24463966286)],
      .solve (.binary 4) [(9323,7171)],
      .solve (.binary 0) [(9323,7954),(491,342279369314422558495378113383684432260411109224799)],
      .solve (.binary 1) [(9323,3652),(311,475059941489446178778953562990994555469994449030728702222931434186959448182)]] (by decide +kernel)
  have b9331 : Scope 9331 9339 :=
    certify 9331 [
      .solve (.binary 0) [(9323,5400),(43,618321248825383000941009002357052412677919113005248799895815172936478751960310892631984901001375893562441613258263085903636333034523060571772206922485143225960100138007322470170387681664358643064935923453766130212794704102647864331883389183784980566750510701548863573232685689164143277127103885276267610359788498226532254045753029076301046539006685478033)],
      .solve (.binary 2) [(9323,5114),(2333,20347671370305)],
      .solve (.binary 0) [(9323,2107),(61,706655560785195202422820315726453184292466589007407748503935388413170324109628574362934312232224537968225479582771423642020013884388269583158219548668995902292601234124804404511219529320728727510859936665386533574514663189899556177661939549638906838929611948038251071043757)],
      .solve (.binary 1) [(9323,2261),(359,2601744038867040926405574122675930056490084750797372865125161519271)],
      .solve (.binary 0) [(9323,981),(1867,11500042600428993)],
      .solve (.binary 3) [(9323,6629),(389,70794038642711930080437018803943777864452828115435319996210552)],
      .power 9337 0,
      .solve (.binary 1) [(9337,778)]] (by decide +kernel)
  have b9339 : Scope 9339 9347 :=
    certify 9339 [
      .solve (.binary 0) [(9337,1367),(283,276793622857237872984614303610837813318864113210661428649265521553905293501049178)],
      .solve (.binary 2) [(9337,5375)],
      .power 9341 0,
      .solve (.binary 1) [(9341,3892)],
      .power 9343 0,
      .solve (.binary 7) [(9343,5450)],
      .solve (.binary 0) [(9343,8963),(89,3564049925049008816908403269665560231099520934864847864358787436539346702494997717421846999477416659987230859753821937296255258484495056829303276888525723122193338485536466656896764306659792548203668989114)],
      .solve (.binary 1) [(9343,235),(4673,5547293)]] (by decide +kernel)
  have b9347 : Scope 9347 9355 :=
    certify 9347 [
      .solve (.binary 0) [(9343,3410),(719,11754623620567621398381426523824916408)],
      .solve (.binary 2) [(9343,2636),(41,8852283702467143907100315330765344491163718940497456012366850357433013504512950237957414700208145927318580123506303767749246857441438586838296010262793643485353277816375069622445863137262088632977526035540244418392171584634339110587119335977814383736708498688589491684580205104532593501452186281105581840871410510527579755134679981899933891711981686774063619937674495)],
      .power 9349 0,
      .solve (.binary 1) [(9349,779)],
      .solve (.binary 0) [(9349,5115),(1039,380759571900826894433816554)],
      .solve (.binary 3) [(9349,3869)],
      .solve (.binary 0) [(9349,7413),(199,944092541623474176808367017569000475403594418147562649579526862796470628955781352542626151688515255053638555)],
      .solve (.binary 1) [(9349,8896),(1559,13968354841327363846)]] (by decide +kernel)
  have b9355 : Scope 9355 9363 :=
    certify 9355 [
      .solve (.binary 0) [(9349,8109),(1871,20409947804299796)],
      .solve (.binary 2) [(9349,4634),(2339,9559014360029)],
      .solve (.binary 0) [(9349,4912),(3119,26919955187)],
      .solve (.binary 1) [(9349,5577),(4679,277598)],
      .solve (.binary 0) [(9349,423),(191,4729946618260859228469172573059615977218797213561403646470446507053799359112945568658327967875613064819818047192)],
      .solve (.binary 4) [(9349,3264)],
      .solve (.binary 0) [(9349,2131),(37,2152595859412587276439925078593183997968917656592082879430254995024772246251950842060497091721077297039285655735138216585832563446273767372302232426183611017835679032249802883327729666170680720515650406583167235001242309874722455962232275420059048921033471374951610747448748941345621618176645788274786244258817401406797601708183306439264771151507221245721871476698085566386437282082011954078265051)],
      .solve (.binary 1) [(9349,3744),(151,618518658201032470114721819098509499778206860884522582553672904018156371897128223346574409820189252533257656360243377450410164854936195)]] (by decide +kernel)
  have b9363 : Scope 9363 9371 :=
    certify 9363 [
      .solve (.binary 0) [(9349,6154),(3121,7796295167)],
      .solve (.binary 2) [(9349,4415),(2341,28256919950073)],
      .solve (.binary 0) [(9349,6773),(1873,6247106022050034)],
      .solve (.binary 1) [(9349,7913),(223,258466386552154126731378003706100244608647242699417644117432128539235418875976156852186974014365144)],
      .solve (.binary 0) [(9349,3616),(29,7039277618992593368334598360773981818899874629520234480558325520273560603924557320998825297794703906074495386126205859816620477432490279398671128323033089217721104665852772115192409215381042308735974016096577291687243827619309936171367347211601626020662576963664247762423414175258607829413583854627277798922531914812348895255181311597237497425623190110376397425909657983203272810907930815066651192650165598601916284949394858619713027813111032842754865389195018295701335955)],
      .solve (.binary 3) [(9349,70),(1171,2455320569700193142223707)],
      .solve (.binary 0) [(9349,4128),(347,35888121937463664803749359433281204394230977116780241319009078611374)],
      .solve (.binary 1) [(9349,4805),(937,472211637622398832587979808207)]] (by decide +kernel)
  have b9371 : Scope 9371 9379 :=
    certify 9371 [
      .power 9371 0,
      .solve (.binary 2) [(9371,8590)],
      .solve (.binary 0) [(9371,2767),(103,514816815945410221107016069629991986345679869726803973394262027216031939456862665592182484026691853139597726027421604184891822005743526461830330624859032190073650608241495277916960928)],
      .solve (.binary 1) [(9371,5017),(109,5616348508514368926702717540299246160770911782182568750672325907866185548205531740932821998611324910296130019313874357080737355844576599441029529949189999399506062023764483549)],
      .solve (.binary 0) [(9371,2260),(5,124)],
      .solve (.binary 5) [(9371,5257)],
      .power 9377 0,
      .solve (.binary 1) [(9377,3907)]] (by decide +kernel)
  have b9379 : Scope 9379 9387 :=
    certify 9379 [
      .solve (.binary 0) [(9377,4909),(113,20261653079376334730392930901005792938078282732696092874828864383874030850984805290637799480575556741446335573815093731914721540565837523386857509452084576567316432955988)],
      .solve (.binary 2) [(9377,2765)],
      .solve (.binary 0) [(9377,2888),(59,87246070374465158974016700996695524265362933189206502148403456068022283227255061805409088332528243469620056977084844800402059747137864840690492723747824399076642539424730722743867746287593266650605046452962375273925766265727926573139498481071351430353824164365078454639960730107345)],
      .solve (.binary 1) [(9377,1190),(4691,19250842)],
      .solve (.binary 0) [(9377,5452),(853,73034428705085491317341466486903)],
      .solve (.binary 3) [(9377,8273)],
      .solve (.binary 0) [(9377,5223),(1877,22819986996200190)],
      .solve (.binary 1) [(9377,5831),(19,1465573603706966039234014392250122)]] (by decide +kernel)
  have b9387 : Scope 9387 9395 :=
    certify 9387 [
      .solve (.binary 0) [(9377,8576),(149,2811396348590562663555054687253327727859042250023519056300461649740046584315652348912373199308922087483222465147733380800024897811466679)],
      .solve (.binary 2) [(9377,9143),(2347,5187712473475)],
      .solve (.binary 0) [(9377,8282),(229,2220824220050413135815691274999783324426070272776937923183347383831510786935629046183522827848243)],
      .solve (.binary 1) [(9377,2493),(313,227372145920449740927228803850151481125245856253601451902915267498563770191)],
      .power 9391 0,
      .solve (.binary 4) [(9391,5478)],
      .solve (.binary 0) [(9391,413),(101,749355057422674248093259420905945319602406015395998035286248081303370819283233333554825219953985687972527076489336886574952688169786213007568553752642451322542459709040191422679689602436)],
      .solve (.binary 1) [(9391,5786),(61,81557216756139494681824564120346000901789564831157309717842696444234660235537053747337480573067766773205290880364234110047157075884958273151062849692994009437993908059632375209441942930343285981160803292556230431358852816596543779072316479710014031973955823496837443162440211)]] (by decide +kernel)
  have b9395 : Scope 9395 9403 :=
    certify 9395 [
      .solve (.binary 0) [(9391,5864),(1879,9611999141210062)],
      .solve (.binary 2) [(9391,5877),(29,28584860629777464534553256619762898957105947514240561428659126797852087695170310968910795148732476763060799663929347622869250236501506447686356485484286252405320838298475480529330415569583971507932383966085067830167297856213928019910915496318410446925766635034298675740093818742894390325118511298002429787736978025273769863749391760730015022340805658700578532774256046675043972969481885635715419024440120467761756961135485213344233945855720354594873788852263309730005116905)],
      .power 9397 0,
      .solve (.binary 1) [(9397,783)],
      .solve (.binary 0) [(9397,4310),(241,117258761264189092817939861735635548804249811303748008818093627233860649054226894676101647437)],
      .solve (.binary 3) [(9397,3859)],
      .solve (.binary 0) [(9397,5825),(79,1978931683205363870501249991714248493910347974191987768199757781392085733903326905929535596071107821470778667039371844662694215651010043735605660923799529892804274753603053327365987716230338318337959114599597195975268937753149)],
      .solve (.binary 1) [(9397,1804),(1567,3360272683691138720)]] (by decide +kernel)
  have b9403 : Scope 9403 9411 :=
    certify 9403 [
      .power 9403 0,
      .solve (.binary 2) [(9403,5485)],
      .solve (.binary 0) [(9403,4322),(5,1158473727563716965413115121212799097797024595712137363875176678270908896659803298880687749662555749934934524808340868826683435977992713280435639244774225124303319716220241884766770495510903393855562691712501962340646998604938326123122892064479667801395335505352499260496394686462190951102411814861512621881348090974453517446550565422794106940754964115020414268226555529186256049168496373929269239954619551627666583633630055830927906069572573314190660212788018568081471030213204018822148894657603105388968219080749257171698719038897102291185760976689734447979473366407311737149670710789330914679754139747237369343883659105922579500200122444180969826366067699806173568983198493094095223071784154370868384786160515630213768579828678094267423451434930960870377447244360664108273215869839177940487977248167492165453199483058115790493679205818553898673496560309183720709125203427494670713786989585056011164527087630471703929799379379304371818671411546002220818901353434719728270736863292897140268307372318786230978739265971469785450804838759021155706261785942542113513463065714425733460458384469011387073691261980806838189628919802533070348245233433303004395358835708637757963809929093877508386641119419947827603623580678486477338561694624013994490952001549564867917122154721326980075879532741973525844514369964599618753)],
      .solve (.binary 1) [(9403,2709),(4703,2657599)],
      .solve (.binary 0) [(9403,821),(409,746916364949089804009392701769002411865726641491069283430947)],
      .solve (.binary 6) [(9403,7118)],
      .power 97 1,
      .solve (.binary 1) [(9403,549),(941,506340613978810746166315014142)]] (by decide +kernel)
  have b9411 : Scope 9411 9419 :=
    certify 9411 [
      .solve (.binary 0) [(9403,8386),(3137,18629192043)],
      .solve (.binary 2) [(9403,799),(181,1469966085025032507814274340834806134144039996084663319361735836623763914333447471559243788669093251405507143891629239)],
      .power 9413 0,
      .solve (.binary 1) [(9413,3922)],
      .solve (.binary 0) [(9413,4451),(269,10922283242909036957813038659715535458893875157377325245409563588118989526183158448177)],
      .solve (.binary 3) [(9413,8011)],
      .solve (.binary 0) [(9413,2022),(73,704285547216577635720554741277414654436316649970695309393969972517790692296921111671181605233585394148191376079003212925925057308487495461929662229730454556788960240180306034796673578729985853475388849753003440854031374636475587249225943485)],
      .solve (.binary 1) [(9413,2060),(277,109030784374215957957729980495840212706087983985073786538796991406283028171684894216)]] (by decide +kernel)
  have b9419 : Scope 9419 9427 :=
    certify 9419 [
      .power 9419 0,
      .solve (.binary 2) [(9419,8634)],
      .power 9421 0,
      .solve (.binary 1) [(9421,785)],
      .solve (.binary 0) [(9421,9254),(349,150799062497175849786752008233739025846712419892216269988417905995679)],
      .solve (.binary 4) [(9421,9052)],
      .solve (.binary 0) [(9421,5741),(29,1324487648947743351304916183283570138004070366245494467676413938279565247347405313479324178932128421773824805640222873279625908055861260452809368834078828439493992803782016181003474398622442818436207766476577662144614640469789518179783167907969369200250000794718008741744893771093342927520436499216776732589914092788514980080498350383179925603375908313380578705132146700278687934977204920214066066310327092777336788954305050204038626285730244181030432364478462254123839182603)],
      .solve (.binary 1) [(9421,6812),(1571,6475984733341354249)]] (by decide +kernel)
  have b9427 : Scope 9427 9435 :=
    certify 9427 [
      .solve (.binary 0) [(9421,737),(857,170472329373724719740391296252249)],
      .solve (.binary 2) [(9421,9329),(2357,3576439251517)],
      .solve (.binary 0) [(9421,7217),(449,10524387000468740311084499116895274094862006499267377500)],
      .solve (.binary 1) [(9421,1439),(41,57394060759802210867726867811079336723945401098280823218485811428917162488848669707749850846118655234502098415219480702196905401284527026003428931793534929015582683005076067231230971479854106371920044296267316423601753212295006746856268557804106908043753413159219579280913872578755962044377190412849714387824669254571928068159839604104114177191704711344352672317639475220)],
      .power 9431 0,
      .solve (.binary 3) [(9431,8645)],
      .power 9433 0,
      .solve (.binary 1) [(9433,786)]] (by decide +kernel)
  have b9435 : Scope 9435 9443 :=
    certify 9435 [
      .solve (.binary 0) [(9433,2676),(37,5262328092028271395424127011094278212759682035611225199767337162190062431135324547407590714122223003188896502091488372095006294656372453475999180390496728282419991501216655863891516347291724348690084909465895945869114371299580481952629191471312699377059805873164642473432877026626335885366700564659846548656203332998869764510132364627043194807676577245963647618550736378802605024221238192683255063084)],
      .solve (.binary 2) [(9433,4779)],
      .power 9437 0,
      .solve (.binary 1) [(9437,3932)],
      .power 9439 0,
      .solve (.binary 5) [(9439,5506)],
      .solve (.binary 0) [(9439,107),(1049,905055459784707108507851752)],
      .solve (.binary 1) [(9439,7267),(4721,2770816)]] (by decide +kernel)
  have b9443 : Scope 9443 9451 :=
    certify 9443 [
      .solve (.binary 0) [(9439,8791),(71,673751940176279797940456846130184307955669398085784515749721287952967230395049542574892039067062782907188173705542508173235432785483719227280962598421490294929807117732648161135635207689832533566450961118690248095847817463093440159684147182089517)],
      .solve (.binary 2) [(9439,8877),(787,766896913952760235541393836290351)],
      .solve (.binary 0) [(9439,6188),(1889,711840005933621)],
      .solve (.binary 1) [(9439,9137),(4723,17883280)],
      .solve (.binary 0) [(9439,5442),(67,98909309758776704555111089656123446501569079977645076578030142555618028346757346077571257319828283421758792592275925299154401628428131804613974174948784113093809277202727258114119356504011163272250160130467955982208270408575896523054124859028958564367972630)],
      .solve (.binary 3) [(9439,984),(1181,262352628735422524043614)],
      .solve (.binary 0) [(9439,1257),(859,132856273161835735179663277711260)],
      .solve (.binary 1) [(9439,7606),(859,178965246237412713975583730418192)]] (by decide +kernel)
  have b9451 : Scope 9451 9459 :=
    certify 9451 [
      .solve (.binary 0) [(9439,2991),(727,2343888752793699554047061085470148882)],
      .solve (.binary 2) [(9439,5907),(139,1489020557329915584078018802304204787046191569368169438742677397244674641758023398696761219881749759606003272526251785634160648831705728043205234)],
      .solve (.binary 0) [(9439,74),(137,2055388444816973701262615355391639195080931062122821380571545233483040600881347038678816050592346217628420899187181697301541996718174921822759477682)],
      .solve (.binary 1) [(9439,7825),(163,55300684117464953099971153140351016252471036490405386902233850285513796262810625077102858785614689333519306156057479119551998823)],
      .solve (.binary 0) [(9439,5412),(61,1221599453859139134476055602321365762319980284804291376342817253020327962954533768852325451065162679243546980077177753687859818277787656692128419579980626168489945711193915163478067948753910438382983278977793507490899825416126442236531512717527597347580405437474339263727023137)],
      .solve (.binary 4) [(9439,161),(197,11886994173236304496990136182467850756326999876548299085100499988346456795852402987839135591170012209128749102)],
      .solve (.binary 0) [(9439,194),(193,6830361611322951314474195017784995159099074310877952718584570791782922733341678738314280014125026736034032733571)],
      .solve (.binary 1) [(9439,7354),(4729,15028855)]] (by decide +kernel)
  have b9459 : Scope 9459 9467 :=
    certify 9459 [
      .solve (.binary 0) [(9439,6410),(1051,290200906888049621486397818)],
      .solve (.binary 2) [(9439,8157),(1051,1125187523410094873530715272)],
      .power 9461 0,
      .solve (.binary 1) [(9461,3942)],
      .power 9463 0,
      .solve (.binary 3) [(9463,5520)],
      .solve (.binary 0) [(9463,2541),(631,842772025036162459935910320168834948151847)],
      .solve (.binary 1) [(9463,8298),(4733,9909042)]] (by decide +kernel)
  have b9467 : Scope 9467 9475 :=
    certify 9467 [
      .power 9467 0,
      .solve (.binary 2) [(9467,8678)],
      .solve (.binary 0) [(9467,5345),(557,12463262783707307965556886219386040147245881584)],
      .solve (.binary 1) [(9467,8053),(947,465748736227877700346017358895)],
      .solve (.binary 0) [(9467,1395),(41,2701772266914211336108792440320303612040133108940772761221359531794748767592690409343682651908611857485646488979824407891087405267944220230180636260411855699591147101580801244970090990968399021780077470897473723895941180462391013894796963715555873834115192098899304322086258070983778047804138575559563415069144344492977960349446624870788773503143956461046666249959112201003)],
      .solve (.binary 8) [(9467,9117)],
      .power 9473 0,
      .solve (.binary 1) [(9473,3947)]] (by decide +kernel)
  have b9475 : Scope 9475 9483 :=
    certify 9475 [
      .solve (.binary 0) [(9473,9105),(379,18803729857892319412115670351416526268167945670889808495463136164)],
      .solve (.binary 2) [(9473,47)],
      .solve (.binary 0) [(9473,2660),(13,53568776804991897447568135932108325080834913654061866575172387283065067454699184993786674163318038832563349073487966666686915090675703315183508710279079845873264518518432862403193551645951973068178424635820832707133505242222254619313873998730997443526835177884819317374507058043466830916887853712082604556058835714298827323191662018037452034024905002225395058353968706526456885805890619354891193440379645064373134214555934281110819438756529374714275428634289651072126631895835762883862461660536067542116138615016405214121614649944457316926158699505659153875887393033677413090514248512040549702978910965761194768267248690945391621274709671428792303768676694619011337844301956942823956523503601916226411211804435958364031228336168244267574200548229345814059624051805514640193609899781242206289566060624537545607587)],
      .solve (.binary 1) [(9473,5260),(677,1391210124392666242480576981627815264916)],
      .power 9479 0,
      .solve (.binary 3) [(9479,8689)],
      .solve (.binary 0) [(9479,8201),(499,675965985639178230935943183159778079941175124999749)],
      .solve (.binary 1) [(9479,6764),(431,1737414957006966526639604121076817162704546537301652596713)]] (by decide +kernel)
  have b9483 : Scope 9483 9491 :=
    certify 9483 [
      .solve (.binary 0) [(9479,1061),(109,430181937111614095629067608356974692422290918667713509173118151964847861946650350120673618521339015609734518823288221758434805623000953819492071687845632929079268489445918060625)],
      .solve (.binary 2) [(9479,2350),(2371,10649487884207)],
      .solve (.binary 0) [(9479,6471),(271,11483631680266387197456040918111501435318553032707806725645802514800360313014819528218)],
      .solve (.binary 1) [(9479,4011),(31,513351292091897214723478270231673589975595599672747366441598836550932268400817483471459284871003283881340364951487564475124186752342513335615778349033681893815929350946410847621074060934911945574576358857389352452407664317411696248993676693139234794673914070471099475672492360656712203413398772747944644064414623867975940312886427725281991771619788724970914990413281299167976160122749199587135103132978972515062848419775244908768530918133598244342302568116)],
      .solve (.binary 0) [(9479,606),(179,1119106996948491277042304413262377336137486591421831211719477458866330161157995676044866102297828486193066293314352457)],
      .solve (.binary 4) [(9479,4598)],
      .solve (.binary 0) [(9479,3924),(3163,22917265311)],
      .solve (.binary 1) [(9479,6378),(73,126195164869443138182292126823434934877809384830894416683839533113163157685050289247256952597004715710707503326212181555402690106338718816387269118532125210712255403645980566974017503028594637959474123902509822419846854795531950656432367450740)]] (by decide +kernel)
  have b9491 : Scope 9491 9499 :=
    certify 9491 [
      .power 9491 0,
      .solve (.binary 2) [(9491,8700)],
      .solve (.binary 0) [(9491,5169),(863,156453441444198036414606646887733)],
      .solve (.binary 1) [(9491,7972),(101,17659800853261023113397813686016778031963368429499020364912579782716105641108198894108674626010606709508311278115350760177665407859524178042846655825152954271355954329318441467865448120975)],
      .solve (.binary 0) [(9491,7259),(211,298397891387039399424966063296920528840219305975406935770712811934118819699173018580145025891821077850190)],
      .solve (.binary 3) [(9491,5109)],
      .power 9497 0,
      .solve (.binary 1) [(9497,3957)]] (by decide +kernel)
  have b9499 : Scope 9499 9501 :=
    certify 9499 [
      .solve (.binary 0) [(9497,1904),(59,607407141947026436777097523626791112373652461607451215317422662561332665332012014031561904988410486767218186728878591878072991339917298756990044111192675212378301603760135159972808568082223204686766995509925035312961930175807871026666556906220083653544544876851056415195943912927602537)],
      .solve (.binary 2) [(9497,8114)]] (by decide +kernel)
  exact (append (append (append (append (append b9251 b9259) (append b9267 b9275)) (append (append b9283 b9291) (append b9299 b9307))) (append (append (append b9315 b9323) (append b9331 b9339)) (append (append b9347 b9355) (append b9363 b9371)))) (append (append (append (append b9379 b9387) (append b9395 b9403)) (append (append b9411 b9419) (append b9427 b9435))) (append (append (append b9443 b9451) (append b9459 b9467)) (append (append b9475 b9483) (append b9491 b9499)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block9501 : Scope 9501 9751 := by
  have b9501 : Scope 9501 9509 :=
    certify 9501 [
      .solve (.binary 0) [(9497,5908),(3167,23475110089)],
      .solve (.binary 1) [(9497,2236),(4751,13753496)],
      .solve (.binary 0) [(9497,8229),(43,6083527483525598820075305546932055979337582987023065519668463002128187535186378570616702506717841505992325542846966271788909569478874889008877623514090912741153939173572355384642492181394372312926774019220094163471126984731195396578334596601249427312311273444929277292104201063656697584037023516319044895967765534937748798463898047508771130089958454831935163063)],
      .solve (.binary 5) [(9497,478)],
      .solve (.binary 0) [(9497,524),(1901,10393428423548727)],
      .solve (.binary 1) [(9497,5052),(97,119835656613522313765108854113533408518290960248780002793620687999381068958349160814004656442329635436573166562274268177303633762756028581821075830635308071879001372507659720021997366305172129007)],
      .solve (.binary 0) [(9497,6),(3169,1462334392)],
      .solve (.binary 2) [(9497,277),(2377,12885194952478)]] (by decide +kernel)
  have b9509 : Scope 9509 9517 :=
    certify 9509 [
      .solve (.binary 0) [(9497,3771),(257,13504568457855493005185159492180561702410116589589649587345808058522479306545063748359688)],
      .solve (.binary 1) [(9497,1195),(317,742807613722063229124675310752458709069426348233446828077685284214940367145)],
      .power 9511 0,
      .solve (.binary 3) [(9511,5548)],
      .solve (.binary 0) [(9511,2015),(151,132702948411626071348952868419824328364278941972011175204102643818038061184419969492474904516869376496742344887320158211927251887845247587)],
      .solve (.binary 1) [(9511,1165),(71,18144836733712914558327475752678411879771648272585907757083279921823223201042385122279171353348256631343501761594217422916512603546092379364450605859405246645824163492477402853575048638911390832397569611819571045485784226539397634387692608203321595)],
      .solve (.binary 0) [(9511,2301),(173,856914704790590461354175608398688163265133120957392165233035863226511339864577334704691734962569484533008745972973281811600)],
      .solve (.binary 2) [(9511,7340),(61,319356444424098373538460514177693746424600370702615758811805810108142102044773457904308097741279870179593415203669469005753356741684672681119305680999966854471752046620240537422954008226542404502318063456632059295852929021632241353799468544537577602633070075548264587143272280824)]] (by decide +kernel)
  have b9517 : Scope 9517 9525 :=
    certify 9517 [
      .solve (.binary 0) [(9511,7051),(307,53834278403297936752583208955668060730007276486053500729711300900539293355966)],
      .solve (.binary 1) [(9511,1349),(4759,3967566)],
      .solve (.binary 0) [(9511,613),(167,2540563970327783934270550960587764714869472035699836541096822876658968389427398713538553974220543738523584397736415860082722960)],
      .solve (.binary 4) [(9511,8541)],
      .power 9521 0,
      .solve (.binary 1) [(9521,3967)],
      .solve (.binary 0) [(9521,6618),(107,2542824410147434494419262280859671630900604790126806067565283688983062155429984768134938017754384446628805077124220703351296460283169390477157435719990355731538549708095154484656659)],
      .solve (.binary 2) [(9521,5222)]] (by decide +kernel)
  have b9525 : Scope 9525 9533 :=
    certify 9525 [
      .solve (.binary 0) [(9521,7897),(127,48025882140815325280700821293935055822085128308952327602329755207203118909511772655037187268199037383466734221038497819049948665985152794127199749550529000809)],
      .solve (.binary 1) [(9521,8426),(433,2989132499169828002058954005510724263084054963959160043968)],
      .solve (.binary 0) [(9521,6396),(1361,734395877470363650350)],
      .solve (.binary 3) [(9521,1446)],
      .solve (.binary 0) [(9521,6390),(733,7782548593047372506516695156170447560)],
      .solve (.binary 1) [(9521,1821),(953,526057843784363177429909959095)],
      .solve (.binary 0) [(9521,7882),(353,336049995538773763062912996948093530517032261600326997030501122769495)],
      .solve (.binary 2) [(9521,1894),(2383,25469208183756)]] (by decide +kernel)
  have b9533 : Scope 9533 9541 :=
    certify 9533 [
      .power 9533 0,
      .solve (.binary 1) [(9533,3972)],
      .solve (.binary 0) [(9533,3132),(1907,6689300717343449)],
      .solve (.binary 6) [(9533,5403)],
      .solve (.binary 0) [(9533,6501),(17,33150762330690753743340300442513496390445)],
      .solve (.binary 1) [(9533,1074),(251,4609217624946471763390404085522188410592331010237919788621740801878679516094043758224606333)],
      .power 9539 0,
      .solve (.binary 2) [(9539,8744)]] (by decide +kernel)
  have b9541 : Scope 9541 9549 :=
    certify 9541 [
      .solve (.binary 0) [(9539,4420),(47,617526138657390650460411861159474457475457814913667381951686803339870368938347943146285826579677615048357159196441637491674895219916822274651412660322364895219267460374547556448834649296361763814092439160094979285009214129543393423233733220565207568469880804261055893595546291196321942539302696327420391452858373847518987563187954236191011)],
      .solve (.binary 1) [(9539,2927),(367,4357295146729692483671362352012772838883966475446826390595540161797)],
      .solve (.binary 0) [(9539,1803),(3181,6924599847)],
      .solve (.binary 3) [(9539,1661)],
      .solve (.binary 0) [(9539,2061),(83,4746533481953644273251816139464384119357401127287298717007518436808259108296606361775122841454179616285925466119511500863765810097832823226812509251931746012372598077348376210019320362030638489950763404478060903965179171)],
      .solve (.binary 1) [(9539,8339),(43,367449636786815371486460980740700705089268783260194652936782157812669256709239999136186923007567650048183344111508557225388239405709422750847387199759226504599659915234623466851587920643393742749345465336362347087221538440653617177813391341366683058843566834405788879392823656142659257527258753852830609251222642056227921008093777990915166900844519804564930255274)],
      .power 9547 0,
      .solve (.binary 2) [(9547,5569)]] (by decide +kernel)
  have b9549 : Scope 9549 9557 :=
    certify 9549 [
      .solve (.binary 0) [(9547,4361),(1061,1027104096307351072201149731)],
      .solve (.binary 1) [(9547,4726),(191,382362888926506494700798454122749069969022585803898561506982617177649131183451819430736357233555802392696908676939)],
      .power 9551 0,
      .solve (.binary 4) [(9551,8755)],
      .solve (.binary 0) [(9551,6238),(233,5339336510071980890958781159933876472239381062228381398974084309938197750998173759851381274676316)],
      .solve (.binary 1) [(9551,3128),(281,34275677305682099860170319235025408668434595137877623008161104033575633502532313444)],
      .solve (.binary 0) [(9551,253),(13,428612381005415741228783584439752917617304951888603059860609884099494988387000559641794189017853720256539981685173373037420336758884250502332954071621913587888033049438506139285175127746485827287251402456229319673553675072358546788200759115121481321713262993101628689003554840915941551753916676804092181167843526857193878598079610348958227596357304355420142075045477573630450127257798756767057698003517247045808511465223170031708958061972434867450831657471683399558976918507793727289094290249525973206676006044921843038176279839596274002096475820790954892546045896056617088140817143849884854003445102324011990222329579091330949835327732118882230915668272108418653296843126841664835017701253377849131718736410382330584845991916151198015491059579726682737481149858970213687625665356481940126466273248353283409746256172380)],
      .solve (.binary 2) [(9551,2740),(2389,12212781602901)]] (by decide +kernel)
  have b9557 : Scope 9557 9565 :=
    certify 9557 [
      .solve (.binary 0) [(9551,4836),(503,1741243381923070201349387174988565473771411520943015)],
      .solve (.binary 1) [(9551,7321),(59,28157659651687154104881157503552531490986667760156466742863125881727147166523514747718013606912734098650568066261429069667070420453175920483596254009693796614640005684382732853534107795099155549664540161659174081705411821337211613075269096667113856681853739800520586162782922108577632360)],
      .solve (.binary 0) [(9551,4047),(79,14534873949768257298645829877653941097539993459977968273392383962512214903321481166343806713836063059965221760153567388639472531584897846994293543117752191115696849740296632997260362779382839558473258646706330394788206731570173728)],
      .solve (.binary 3) [(9551,4381),(239,100117660035366134529036600567568183929409346805580043766843401193994750140283996976210529491582)],
      .solve (.binary 0) [(9551,6817),(3187,24069024956)],
      .solve (.binary 1) [(9551,7662),(683,2418502749603089520726369567157951093007)],
      .solve (.binary 0) [(9551,3866),(131,20547784719589348905851778233829075769869686313515204147725712713182788478573420802849835533739481670996985358688711257063049148965601136011833730662413308)],
      .solve (.binary 2) [(9551,8402),(797,28417611852881470803379499009276361)]] (by decide +kernel)
  have b9565 : Scope 9565 9573 :=
    certify 9565 [
      .solve (.binary 0) [(9551,3403),(1913,20186738650187567)],
      .solve (.binary 1) [(9551,7492),(4783,3374481)],
      .solve (.binary 0) [(9551,6669),(1063,484713049496761474837823450)],
      .solve (.binary 5) [(9551,8221)],
      .solve (.binary 0) [(9551,7749),(1367,8675178698212239916228)],
      .solve (.binary 1) [(9551,3727),(29,381210494477226573649212276683729516078032098641088094281766688841420359134506930140235940206546432340086342650251219438411870672444889612773274432054469087532781582080783830694749451015621895719951156980942457554656718532023648564139157734300826653760059298076957568572915257560503229145782073540696532518444285010139918016488063480662605075410450690604999892050549637292862935242441365252571286495566702021390492260308200848805605626320958487239982377087974264809775693192398607573)],
      .solve (.binary 0) [(9551,1671),(563,37971206537808821845848392573764735949835753532)],
      .solve (.binary 2) [(9551,8971),(2393,4685680188405)]] (by decide +kernel)
  have b9573 : Scope 9573 9581 :=
    certify 9573 [
      .solve (.binary 0) [(9551,761),(3191,6005004365)],
      .solve (.binary 1) [(9551,7600),(4787,8493889)],
      .solve (.binary 0) [(9551,1198),(383,2406491619932420475758943391475739528399591211185422649282701655)],
      .solve (.binary 3) [(9551,2839),(383,1549461932979568082456244710768666764625632993988559220252166574)],
      .solve (.binary 0) [(9551,1357),(157,13451909534848416305878618963648177668366879096668748676264204376169415334309562071038735706376215460462700449907390342532071299451333)],
      .solve (.binary 1) [(9551,4264),(4789,10885544)],
      .solve (.binary 0) [(9551,234),(103,4096268700273642776793250112028438737355988303448747515304794385051162134273392004185734991053802087812803862176409509147519143801467726531917682491248706279088513238283204350733397119468)],
      .solve (.binary 2) [(9551,6289),(479,210788291308637787321615665636798152225199394760816041)]] (by decide +kernel)
  have b9581 : Scope 9581 9589 :=
    certify 9581 [
      .solve (.binary 0) [(9551,1868),(67,519796633776573859822001522848506736866858186194756417214374008294895622447755962613545938441171631472394790312069403427813177281181623856268608682130501294802530100647697677179321923247719520720983536391908420085881253204379305302280729214736004289904359171068)],
      .solve (.binary 1) [(9551,722),(1597,3985047055444474579)],
      .solve (.binary 0) [(9551,506),(37,31485553032)],
      .solve (.binary 4) [(9551,4858),(599,23731337493151020261665872918020871964226802)],
      .solve (.binary 0) [(9551,3919),(71,6675650387394196837959208579189957534312350959923194261763623351946703916719832350036233970077374178256518305470238926919790488553496560804441402206183946128066639385437811708635667721174225158535029153713751581840592420710480425873673966547728915734)],
      .solve (.binary 1) [(9551,5783),(4793,20164195)],
      .power 9587 0,
      .solve (.binary 2) [(9587,8788)]] (by decide +kernel)
  have b9589 : Scope 9589 9597 :=
    certify 9589 [
      .solve (.binary 0) [(9587,5731),(223,46448517475675540154777681729618471620764337063953313765153818694975629766419479682413127654834226914)],
      .solve (.binary 1) [(9587,6345),(137,244334609991175662122821962399548988998919847597294830689802866041194073225193647193751403614213063584766879753030116136469895455788153604390116738805)],
      .solve (.binary 0) [(9587,4561),(139,3309966418199874116823213821674490007412174174384815109799430518667068690055270054621364730826229122276124833311440851968413577400115159372710584491)],
      .solve (.binary 3) [(9587,6484)],
      .solve (.binary 0) [(9587,7254),(181,118693208059115985743716895826950391144036698171607909290571578357192409325168096820687212901856822085588445752514820815)],
      .solve (.binary 1) [(9587,7392),(41,156175161481666095124848849897089081028118009082529324902071215562239601756252763201074702034087201327643888116539749496404889453710946751269461204748024352064573526043071319118795290418498720934432998187560591303415315097036197967040143298677368179282829186362003293099489478563260615364966507990136462407576669812985030668160325216943737470144451595985528072107359681741783395)],
      .solve (.binary 0) [(9587,6813),(101,14269119089434906675625433458301556649826401691035208454849364464434613358015424706439800923173476940117535803906668981801707105663393166249251917836294146921950368493130294276172266647036260)],
      .solve (.binary 2) [(9587,3394),(2399,7683564205636)]] (by decide +kernel)
  have b9597 : Scope 9597 9605 :=
    certify 9597 [
      .solve (.binary 0) [(9587,1265),(457,28818298070521805531099153741945940326597013022474952258)],
      .solve (.binary 1) [(9587,4373),(4799,19296927)],
      .solve (.binary 0) [(9587,8048),(331,4333011835946197987840381463741544823749301011784310808490647715613202219)],
      .solve (.binary 7) [(9587,4846)],
      .power 9601 0,
      .solve (.binary 1) [(9601,800)],
      .solve (.binary 0) [(9601,3434),(97,6554489392165698726804649498905435996348262086650662761494557630574842815200141056696428600193507886052567110232218668132520490154221041562213625866922502366251466374549388164681421165735066882976)],
      .solve (.binary 2) [(9601,4158)]] (by decide +kernel)
  have b9605 : Scope 9605 9613 :=
    certify 9605 [
      .solve (.binary 0) [(9601,7335),(113,2385982999795131412034238753113362945798299128193900224497699321562939209851961015758579211693342033059520540088468942500850252108944244969618673925557382728958331449385772197)],
      .solve (.binary 1) [(9601,1687),(1601,610262886095273206)],
      .solve (.binary 0) [(9601,6096),(739,12781172985038353959661855299687335097)],
      .solve (.binary 3) [(9601,8123)],
      .solve (.binary 0) [(9601,8064),(3203,13790961982)],
      .solve (.binary 1) [(9601,5149),(31,787154457156347)],
      .solve (.binary 0) [(9601,6391),(1373,978273986798592939958)],
      .solve (.binary 2) [(9601,1351),(89,1307101086815905576224477070480809900606561805774478295593284426941415845822881118829854895765106993184486442970218010361419735168289717809450928028886392047525339120608135077782500424807576346306200205690196211)]] (by decide +kernel)
  have b9613 : Scope 9613 9621 :=
    certify 9613 [
      .power 9613 0,
      .solve (.binary 1) [(9613,801)],
      .solve (.binary 0) [(9613,7267),(641,105620160376009389078511683474146912717198)],
      .solve (.binary 4) [(9613,8302)],
      .solve (.binary 0) [(9613,6146),(163,23850952628084393964752158031535249944259037626778446082889202341559443372862782775212441117088619232273073834311441155009660722182)],
      .solve (.binary 1) [(9613,9298),(229,232798454898419964267404905972736214053583814889526778644587108206022563632189335087622301458056195)],
      .power 9619 0,
      .solve (.binary 2) [(9619,5611)]] (by decide +kernel)
  have b9621 : Scope 9621 9629 :=
    certify 9621 [
      .solve (.binary 0) [(9619,3730),(1069,72333949764436207572884437)],
      .solve (.binary 1) [(9619,5087),(283,39986167325021786515176492385189377398770621036702437520510960538783960098379641499)],
      .power 9623 0,
      .solve (.binary 3) [(9623,8821)],
      .solve (.binary 0) [(9623,8024),(7,2922387262375588332770610305689740299233616011788783543734093224639037463550438393683336944390764607424446468961760561881137817278196334200051439912626406955413762998047671732980908980275212179648805071480116821148217022740331676726641910258285582774467609901881827529315427524290045113638627249655647606849184766192605837896170366679750199216252830234122470556968461444531287123656500229337202117474205886405802373834795555629851761053069949317979982594465264442967732862830217750101335881469577912338648681086639803441411315846290072640474253034049511393194347159150715913520818075696025429456094287341486939745041536906096620467689313707186619686294266710059122106524076496015481217527125785811718368303676766367187275187868653034668915215519283060625277532497468955877076508125381644600354408016658657106316760374671112603771564238817775771518738493185705612404966733722181442758493063463503544908646632119255007002789725223105736251741623112466672513967349693485328507098128316146198580101587038395730016814252059513276155763166569430363668052911489426001711206818836761981592643312421385451062762023081225097398939295014393426440758260956409954045261924438)],
      .solve (.binary 1) [(9623,552),(4813,14750820)],
      .solve (.binary 0) [(9623,8892),(3209,803381167)],
      .solve (.binary 2) [(9623,5831),(83,530014998402190812362152488582821004265574382447656913378628376836138858764708549824134826747423764704740261416504658692538232679118617288204225842225678173015826108174652332258410841607549438241924795478302647075602954034)]] (by decide +kernel)
  have b9629 : Scope 9629 9637 :=
    certify 9629 [
      .power 9629 0,
      .solve (.binary 1) [(9629,4012)],
      .power 9631 0,
      .solve (.binary 5) [(9631,5618)],
      .solve (.binary 0) [(9631,5011),(19,1904471370280584152350353624946669928760083302857047819461571423839654891428045308737473134053326445225628976973268521155632064683225879180153000743230180602238403484003400178752599903984631421774206741845652053908928307727520699522296954539035549312785098667755661020975324317046967924460780006428999213806648734451116068503220337475488919761516925030559170758992038098331620790931572250535191202361918153948602443434316443429222664083882471686009285403930955062197523677484380955284318244297009321493664818869292335358022876592436718474182101665543212066912899118347646677404334271026603943661275578514515018351136114860527386279389095400560730867)],
      .solve (.binary 1) [(9631,7531),(4817,6844958)],
      .solve (.binary 0) [(9631,3243),(47,4930990686914193370251126048753634994465304507019827978559142824198634600959119940955805512891398864777937120535358075826426520544740206753135296934788250408565162716077724427129969222264552205389965632354694916912798778650800400265053906818515145152905864212362100705381447998929997565181303459079335444189267241352674176666139644930160832069)],
      .solve (.binary 2) [(9631,5745),(73,112082338931543747228905790640347461327209795951749660404195262271556046805546119183918421706106819985001586925596297102663356997233665518310412096752277097637263297694522608071076721366832758748755117699045142233343621140967000528212857539062304)]] (by decide +kernel)
  have b9637 : Scope 9637 9645 :=
    certify 9637 [
      .solve (.binary 0) [(9631,5047),(419,1974852408230854181571797844309053207158072476170204102916809)],
      .solve (.binary 1) [(9631,8916),(79,3034658150340286606226208333428042110862447031986454949525090939539166066707102747415548981256964749391643415236947067048067726882038856389207365364858617218098823698575185901426275795488070209203865679465606085713043273047308780257)],
      .solve (.binary 0) [(9631,3915),(17,21735993077482755004448742335200505830849340160613364247944237617950832524406302741911135495898238797474450091170663847981332911320653230158103474496547875631993055428177509654392406251738147453988276139577199581563709072612132363324508205619302718676589231237902986511097798560643327602031295716862006791708070555546190749353336780086105711682495853982586291188862788561518304507741861707410263431030207595959813601325789990467181405112069182838386336653543552253749759415581673773199079599205651923989363546940295933899990483367200442069628635494071342652284312702674510154241749203412544292517761314146998659145419256294529065564258622054444053256480537311830807270377582188962508446577157005877)],
      .solve (.binary 3) [(9631,2641),(241,152549093387619533080964130678191410346479453636401682486557357575293993928128130456817163929438)],
      .solve (.binary 0) [(9631,4467),(311,55162200691803409030465560036741440783447411534857933650502680882176500531302)],
      .solve (.binary 1) [(9631,8764),(1607,12864156199253814297)],
      .power 9643 0,
      .solve (.binary 2) [(9643,5625)]] (by decide +kernel)
  have b9645 : Scope 9645 9653 :=
    certify 9645 [
      .solve (.binary 0) [(9643,4195),(643,685281899889856616468570486483979108225924)],
      .solve (.binary 1) [(9643,1235),(53,52857641943087459702085274571860730620012486086177520876059254709072986547201698609880717909498529174181678030344142827735717405145999273718713663265403514628402279178131232992053291980540879836981467681881736232402321932285940219578333866790941047575254955114569323076635111956599359343819141351693396365571536467)],
      .solve (.binary 0) [(9643,5152),(877,235647731322977696980458705588779)],
      .solve (.binary 4) [(9643,6935)],
      .power 9649 0,
      .solve (.binary 1) [(9649,804)],
      .solve (.binary 0) [(9649,5915),(3217,10474635394)],
      .solve (.binary 2) [(9649,5192)]] (by decide +kernel)
  have b9653 : Scope 9653 9661 :=
    certify 9653 [
      .solve (.binary 0) [(9649,5325),(197,534204342556482389599079361911346727366434537080767113523371364140813049298067850002908099206408047690078944111)],
      .solve (.binary 1) [(9649,9623),(1609,9300871810487417893)],
      .solve (.binary 0) [(9649,9595),(1931,3022000792298585)],
      .solve (.binary 3) [(9649,4963)],
      .solve (.binary 0) [(9649,3759),(37,218946391760100296657171477189820894709974707692996449703386084464757852864676220833872808834106034441230390098416275634880242314832309978613341064409809011243782119263403123698589207459724140683700512762883388123744038941593891545480683154887930018417375497844236985392508982951233270237970773880319955793496872543625260366500898209630448077299328745888089851245282907809378292278558570652419343042024653644)],
      .solve (.binary 1) [(9649,70),(439,6552365371903776924155538579176624202021552381286281856362)],
      .solve (.binary 0) [(9649,5141),(743,8006157057952767727727423999423323398)],
      .solve (.binary 2) [(9649,1626),(23,54960990437357245335665436860589923282643403860506549563083235886114914384791207042941279003708199809710576751237017394720210884416609886059652196456140860083637137152334715978317494549642342164573973533015836055874874154873926491139906916357079584136402913443840795030945257283176639968071220936433974715391767675004132219217466850354876978079963690063484070349846819004271685815948737478413220570220847242590485957834194295848860403838861976123241902802273202526524267617083319516808835091943332104620888201969629749990146899020156804304985439434038660336552292074687524)]] (by decide +kernel)
  have b9661 : Scope 9661 9669 :=
    certify 9661 [
      .power 9661 0,
      .solve (.binary 1) [(9661,805)],
      .solve (.binary 0) [(9661,7873),(3221,13634529145)],
      .solve (.binary 6) [(9661,273)],
      .solve (.binary 0) [(9661,3019),(1933,21243791293034868)],
      .solve (.binary 1) [(9661,1494),(179,19578355750760397098392722744963421326851616424208352938960075355689663282968495490171464498087747941387027946354428431924)],
      .solve (.binary 0) [(9661,1400),(1381,5116023872122877482373)],
      .solve (.binary 2) [(9661,65),(2417,33250877352853)]] (by decide +kernel)
  have b9669 : Scope 9669 9677 :=
    certify 9669 [
      .solve (.binary 0) [(9661,5263),(293,1638282321924609260281964774054469513804772307459724091157185673314463997079696730)],
      .solve (.binary 1) [(9661,7016),(967,321025080785881285954171615666)],
      .solve (.binary 0) [(9661,8857),(509,55017926214253982000445495787914606500623629249742)],
      .solve (.binary 3) [(9661,1706),(31,384216647613422529292679929319178417419658398135206876362338711228678433550840289625920617142051472595690750567661100966131490801932988044594578234596275132994993125514042199458316028010425856021289500433080441186122118778684858421188258611364868604083855353562578519218436035694242147156274793854878890611830792417432638889228892674678801257091802257911828593244596689977881943478069571804636804915652556284182365052825550900163065960997657350772009143248011548299)],
      .solve (.binary 0) [(9661,7318),(569,30435130696082780816059388442174078595191913311)],
      .solve (.binary 1) [(9661,3728),(691,5415195462522659867961689905761687725232)],
      .solve (.binary 0) [(9661,1436),(43,22658223849710037982496309258993421864289960213445560987166596901446942976178407964684738541673414838774820486635643475640576467476465768034693859308066196758272798308511809433801856125917240308029607247839817562520925599823574267924470519078730054898685800014588184153557194864768058598442353169287479014736727722855993736843369732999029054906541017833949804189602893)],
      .solve (.binary 2) [(9661,9361),(59,98016813247522983439091309011663670387989304530537538707401248891055160552502000742584281676235423873312603861592952385382650301332466583947229685292134136628981395354803689467608966071783768644210322998920670391294654975537597376857440715838526606565823691463388036679788067206191153720603)]] (by decide +kernel)
  have b9677 : Scope 9677 9685 :=
    certify 9677 [
      .power 9677 0,
      .solve (.binary 1) [(9677,4032)],
      .power 9679 0,
      .solve (.binary 4) [(9679,5646)],
      .solve (.binary 0) [(9679,6579),(461,32848130918766486231534670933343371203234984148909062307)],
      .solve (.binary 1) [(9679,7730),(103,1328253054477620092993514990029962264650062133210880907277536105226774980946798036912343188860141587208248414176546492948583121584885635706108238365550469377913983284999414067367993590856809)],
      .solve (.binary 0) [(9679,3057),(421,869130019553152075366311916210646218544423908170669627293613)],
      .solve (.binary 2) [(9679,6903),(269,1356373802548884435112927150408537511201369063268609274677819380531528699389053575948789)]] (by decide +kernel)
  have b9685 : Scope 9685 9693 :=
    certify 9685 [
      .solve (.binary 0) [(9679,2060),(149,311338994190274831542535238098002393361436749947602134962327562475606927569709266801905050120132658149014747221219523367003793569193422382975)],
      .solve (.binary 1) [(9679,9105),(167,3009528915102710248801858202045128307379293160918838576366748898585225858124405604054580607553989776071951058602311376132055304)],
      .solve (.binary 0) [(9679,220),(3229,6854782278)],
      .solve (.binary 3) [(9679,4703),(173,126129022680682583320403691627360238049640199070455131225195189322673446980053410537566471313532506521791227179496351596175036)],
      .power 9689 0,
      .solve (.binary 1) [(9689,4037)],
      .solve (.binary 0) [(9689,5655),(881,31777581616113869437690371229312)],
      .solve (.binary 2) [(9689,8041)]] (by decide +kernel)
  have b9693 : Scope 9693 9701 :=
    certify 9693 [
      .solve (.binary 0) [(9689,5955),(359,16430560174873380705240099811058226095825642506928496786261086245723)],
      .solve (.binary 1) [(9689,5729),(131,4437766153898337409553317429294504848248915541315839033407250540017571067338885103886690689940661570979232311082553085845105772688130060360718584905096745592)],
      .solve (.binary 0) [(9689,8745),(277,28964686503113353596868452713761465710588763000749601443485824765087334726780566486425)],
      .solve (.binary 5) [(9689,5172)],
      .power 9697 0,
      .solve (.binary 1) [(9697,808)],
      .solve (.binary 0) [(9697,7336),(61,27787006823531953814781308483948147023811529234249656308105250117915628259149276126329158920878123403438844144458167050809727994324682586686186401659127988477435194343158319299381429009893647929560068265101205075815134501322877070700124427658654247756271285801427173884283228701799538)],
      .solve (.binary 2) [(9697,8760)]] (by decide +kernel)
  have b9701 : Scope 9701 9709 :=
    certify 9701 [
      .solve (.binary 0) [(9697,885),(109,1179459598805327785423604366512896074000593478005639431342880791575450276689087049913113981100269284183376061844176022597620568188983296756245874088422880033323702416101792854857991)],
      .solve (.binary 1) [(9697,7531),(11,2344475028780479874234524815318679942121757526262345203441028701578619113172684486384234439596185305953651081141277756124723673757696452303940770403055624787234683998314175998163141208470645307321387102390206034818236234221083564748791991721487082633123273089455987750160214804748556994267371252198523714440606721539645305145338305961787721096119235487848351758089980025474055407839345790586782836319834432030228284942376316293063186103421180450256032905753107514621975654519529983528129359829443513373029646948220624450746838308076905513100066199022362586614455554598430788024817621315172643139840287268778197348188012011117867172046739310720787357953505848765054222955335927680495943715058836489219797971060831820279232699192258482212189491856489872549488203107801296675812058311257827841493397209751443649947136991798325244443348925051555722113328691035125056422051387988999931033873184664630092869280962845273632494)],
      .solve (.binary 0) [(9697,6890),(313,6172670530794088614114175543312101673893003219711915309694825016432513961458)],
      .solve (.binary 3) [(9697,6694)],
      .solve (.binary 0) [(9697,9537),(647,833607086800207386865794487526164142764481)],
      .solve (.binary 1) [(9697,2781),(211,82424881174272994482478279245761676727002301634044764025319925339223464476659163644829840722810293858741707)],
      .solve (.binary 0) [(9697,6846),(571,69924322200143745249924992670988013465545169437)],
      .solve (.binary 2) [(9697,606),(809,74064102082972866214851283474814055)]] (by decide +kernel)
  have b9709 : Scope 9709 9717 :=
    certify 9709 [
      .solve (.binary 0) [(9697,6197),(73,57274075194018854833970859017217552738204194569664465324592110791744544384925530922407771474081008492606847094579288230347661756028857700730081213357810619359351695965584043903319020330086233202103391836633791281132154210851974861533365823812320266)],
      .solve (.binary 1) [(9697,7079),(971,335002589657897910562030330107)],
      .solve (.binary 0) [(9697,2877),(83,80452868835901765005477475829003405912916272883147469858332510748407554294353861359526147276759802443500010800185386230639497994228816551970974091972765801834530548372405226410403834342311063275306802322445354236174573202117)],
      .solve (.binary 4) [(9697,8148)],
      .solve (.binary 0) [(9697,367),(883,202348560853979941891440581951619)],
      .solve (.binary 1) [(9697,3803),(1619,5167225883119917095)],
      .solve (.binary 0) [(9697,7210),(67,3453610749987586890025743563141754184643574376926590134497438550132354677035812220247589290161094650592532500418409210672330490946075454921415247494845478541897203709755694791011023795934617016675033698885384435932464904120753831813460766025758134759875950039313217)],
      .solve (.binary 2) [(9697,2836),(347,40589138409368744214741091150376114683092940694757979645590926101415083)]] (by decide +kernel)
  have b9717 : Scope 9717 9725 :=
    certify 9717 [
      .solve (.binary 0) [(9697,4779),(79,19438215369407673319356531430137627842291499330856708723139354281311515870440384021879891420785136864492520826384579080759142999228638481099830889268010895429434385674546389525597306493307976036205727038460313779050251567378899768110)],
      .solve (.binary 1) [(9697,3474),(113,142929005722667390128123314222646271885652328498555083327741302384876164208389787540566741581511707277461050480582466142523787114081483321980375261177605585775431219666930624763)],
      .power 9719 0,
      .solve (.binary 3) [(9719,8909)],
      .power 9721 0,
      .solve (.binary 1) [(9721,810)],
      .solve (.binary 0) [(9721,6266),(463,15092005165643705564574112910450970825260558066766582379)],
      .solve (.binary 2) [(9721,2030)]] (by decide +kernel)
  have b9725 : Scope 9725 9733 :=
    certify 9725 [
      .solve (.binary 0) [(9721,6192),(389,31277222999695142112863379913966287860100569754268005904221046353)],
      .solve (.binary 1) [(9721,8086),(1621,15321731195249823397)],
      .solve (.binary 0) [(9721,2930),(137,4091036261007425508351927022956277918366353330955867640872488479962018315256879087833764093748579956302145232638211354992565608694836449625233163422277)],
      .solve (.binary 9) [(9721,6155)],
      .solve (.binary 0) [(9721,8536),(47,12193067218602844024143863703701615771531684620473781484043694967964776962780277705834189478027873020393588880517273508249503300695686599217416199140942638622718420389019011636798965021511111803157704915279710844260411403985025229205076390321732329996209810770297436001284084589995894011554151645331733939813863017442873244828693290259093766771562)],
      .solve (.binary 1) [(9721,2791),(139,770953139628255567840000033922235513609131537715213280436439310335213951532924496369241683946527688983975807229171501136864843029520057782935271385840)],
      .solve (.binary 0) [(9721,1553),(263,226092657609639849049481877084251137246782303918183850735744434907534064085859821840747178)],
      .solve (.binary 2) [(9721,5116),(811,27723752432696976625984872671639947)]] (by decide +kernel)
  have b9733 : Scope 9733 9741 :=
    certify 9733 [
      .power 9733 0,
      .solve (.binary 1) [(9733,811)],
      .solve (.binary 0) [(9733,3180),(59,2628632718910843646775630559856459163505654412726244653621750848629286287153556103242868480780691037295011506975911422054566559475036708147549960755039142482189275618353961907787828828215233495025999886165100375835658753107863448110180955853721614717839902760772446723849603611219360175453668)],
      .solve (.binary 3) [(9733,7677)],
      .solve (.binary 0) [(9733,9493),(107,4411029798754239019182747553570057651845609733660879192053777720479860396586079463170222302305351052690815087403526490750056041334167783512125720981294026353836791797402071732544691909)],
      .solve (.binary 1) [(9733,9316),(541,5793073755389942918795888976613716029322425254891)],
      .power 9739 0,
      .solve (.binary 2) [(9739,5681)]] (by decide +kernel)
  have b9741 : Scope 9741 9749 :=
    certify 9741 [
      .solve (.binary 0) [(9739,8867),(191,35770963631953644603173539827328455583769728228142268817711631475854270834829978581563101739406275210340440800077491)],
      .solve (.binary 1) [(9739,8717),(4871,12878088)],
      .power 9743 0,
      .solve (.binary 4) [(9743,8931)],
      .solve (.binary 0) [(9743,5316),(1949,22183646238353331)],
      .solve (.binary 1) [(9743,3917),(443,13448234690105857143162372656922563798009490313962594179777)],
      .solve (.binary 0) [(9743,4791),(19,2246038866112625533848585938757449)],
      .solve (.binary 2) [(9743,577),(2437,22493319708469)]] (by decide +kernel)
  have b9749 : Scope 9749 9751 :=
    certify 9749 [
      .power 9749 0,
      .solve (.binary 1) [(9749,4062)]] (by decide +kernel)
  exact (append (append (append (append (append b9501 b9509) (append b9517 b9525)) (append (append b9533 b9541) (append b9549 b9557))) (append (append (append b9565 b9573) (append b9581 b9589)) (append (append b9597 b9605) (append b9613 b9621)))) (append (append (append (append b9629 b9637) (append b9645 b9653)) (append (append b9661 b9669) (append b9677 b9685))) (append (append (append b9693 b9701) (append b9709 b9717)) (append (append b9725 b9733) (append b9741 b9749)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block9751 : Scope 9751 10001 := by
  have b9751 : Scope 9751 9759 :=
    certify 9751 [
      .solve (.binary 0) [(9749,6647),(199,19898505514873035865494439931890274349538625365551504398027582509379246804522205996626591722688813062209677997809)],
      .solve (.binary 3) [(9749,9380)],
      .solve (.binary 0) [(9749,4777),(3251,19770081324)],
      .solve (.binary 1) [(9749,4117),(4877,16980004)],
      .solve (.binary 0) [(9749,5034),(1951,12042548214757563)],
      .solve (.binary 2) [(9749,8040),(271,2079816812156281422457935932186786101215958205750057276668115915957606122241645963128641)],
      .solve (.binary 0) [(9749,4607),(887,117419446159497828967064424284054)],
      .solve (.binary 1) [(9749,6192),(41,678944123820912135558268629215341129837912968395211406518208466451371276532651443522696734845960481584869993808865662733694437599980889914648648243132663113979290694093199005384749767785712398386844343769810780555963462278079446368682937637486615816259657486399396576937014310474929516437070661233888836655010594303551271692184650383449770036363996640286811667480388750243093789923832)]] (by decide +kernel)
  have b9759 : Scope 9759 9767 :=
    certify 9759 [
      .solve (.binary 0) [(9749,4454),(3253,34001040565)],
      .solve (.binary 5) [(9749,8785)],
      .solve (.binary 0) [(9749,5693),(227,8101148454446339155396970080436952565124182874626664353667654177971559554439469933181201209928575656)],
      .solve (.binary 1) [(9749,866),(1627,3175598647852635855)],
      .solve (.binary 0) [(9749,5089),(751,4304973507194163689738517178740758300)],
      .solve (.binary 2) [(9749,8364),(2441,32351391783710)],
      .solve (.binary 0) [(9749,555),(31,41761511011384639058378768954893931518760849416240800920378222579940344640662647531282777903280874967070420342194736256797884752791872110268143417418722640912238427138831540605699971279881313478456496103761348661066629246539898059865364802472062455217386805588507018818398613998813457580625047852772313526495938347201755262899626098299445535935838135318534520322412373647844685625392596791938201311005091920579875226336841950922203261006280226601609600977045157611083270)],
      .solve (.binary 1) [(9749,3818),(257,1133342524859083383473330906035451575179686423186267364373909455324270743788217977574764148)]] (by decide +kernel)
  have b9767 : Scope 9767 9775 :=
    certify 9767 [
      .power 9767 0,
      .solve (.binary 3) [(9767,8953)],
      .power 9769 0,
      .solve (.binary 1) [(9769,814)],
      .solve (.binary 0) [(9769,3026),(3257,20427974445)],
      .solve (.binary 2) [(9769,7346)],
      .solve (.binary 0) [(9769,8713),(337,6933827553552980015319560519008440974713837235465167415831770433115834842)],
      .solve (.binary 1) [(9769,1194),(181,24497085930004494068992993185904653834507932500745785460403517123352430695439374711366591040862297314444960956813729496708)]] (by decide +kernel)
  have b9775 : Scope 9775 9783 :=
    certify 9775 [
      .solve (.one 37) [(9769,6442),(181,7603828711566343606086330542208746711098984783968504834367155511038415801890300827239469828959693716950336858720113049161)],
      .solve (.binary 4) [(9769,5397)],
      .solve (.binary 0) [(9769,56),(3259,24288907113)],
      .solve (.binary 1) [(9769,877),(4889,8288725)],
      .solve (.binary 0) [(9769,3229),(127,271113308567223633508348241297029917025940216556725228570963271156649845445299040137238952607740108428118167000841098154537435304734993383766664107052622067415685)],
      .solve (.binary 2) [(9769,7314),(163,3726487507186332508195748293629378035590451889219561700038941126780580734371644539576656746486113124221954490813422768574318769279977)],
      .power 9781 0,
      .solve (.binary 1) [(9781,815)]] (by decide +kernel)
  have b9783 : Scope 9783 9791 :=
    certify 9783 [
      .solve (.binary 0) [(9781,2025),(1087,616493469915000796270595949)],
      .solve (.binary 3) [(9781,202)],
      .solve (.binary 0) [(9781,6314),(103,32190603437928204606666363287784967825636799934287231399902639726672428950004752423993162698749833892756440832646975336699821147181746060635377998352358724904243783052057799267971530505405172)],
      .solve (.binary 1) [(9781,1542),(233,2093222953377658136396500547557380526976592738892102559691433525855392903615063099615835678319388457)],
      .power 9787 0,
      .solve (.binary 2) [(9787,5709)],
      .solve (.binary 0) [(9787,2040),(251,2716807654162317849168222309931570751295915527329752816217762869394820282087862401223741043695)],
      .solve (.binary 1) [(9787,2667),(89,16057450693951981929960904356034402601791462631164869032421042269368949837805385677285835173249556636551226897129608818265332423396916681844116443373834079856592654592135390507013009318425495564809604136272131499116)]] (by decide +kernel)
  have b9791 : Scope 9791 9799 :=
    certify 9791 [
      .power 9791 0,
      .solve (.binary 6) [(9791,8975)],
      .solve (.binary 0) [(9791,3073),(1399,1692579882332952205525)],
      .solve (.binary 1) [(9791,6443),(83,6392510500095986886493655733678314093312752911066275291060372113691597275312356758936017963865215350815656006462242720981368564004310627289413594802125873024011306024797647592587607206044981974584996378196397063829311900778333)],
      .solve (.binary 0) [(9791,9230),(653,1575765043288576759689275369540028426862451)],
      .solve (.binary 2) [(9791,7591),(79,13564634567628061822197907226092903623320500837416868103877263238945047261951862937758514972243597638244008424501263464287327768200771437261438846975550657237276723222213236856524357070617494117549485860629292414960787180193063851667301)],
      .solve (.binary 0) [(9791,2774),(101,161154921384681784747846658855434270033259029755634107317338191926879364886377706083648738668142689280926296188832548997549400877129543345399132847520921341361713368337467477531932478999547267309)],
      .solve (.binary 1) [(9791,6333),(71,1006016297180060793461397179699560796237165408175608579409718630068950863672030994961095793825623259145630400365059113221755752842440460516165846089859105583128532605644577949610894651385376910903424256564540749091221572126537391612657920448586862889167042)]] (by decide +kernel)
  have b9799 : Scope 9799 9807 :=
    certify 9799 [
      .solve (.binary 0) [(9791,1808),(239,25506561822920076296773718040626601020221335765578790341819525611470848160736376136259476280194989)],
      .solve (.binary 3) [(9791,7985),(239,9733247350555877763015288954239206831530035405205036610337929029638010951221696031146459529876055)],
      .solve (.binary 0) [(9791,789),(11,1843560193131227018985820428876672798387181459723296731391882710045835453824486386407)],
      .solve (.binary 1) [(9791,3798),(29,67317090731093812872793171919709948816909956697762497833022085025543269303355042641561050852178018795178140281573905818273282282655191352726387170091457640994309118533491686436423114176706889058746789134678615108063014263838564526232483526902591416632630383369919927573928317035396580534830406724501039760892569105062710161877841209546106343474965410199347130848668335278238508386171933362798712202069500110311577468922784408529989771045198387884702304309456981311756172910805420954211614195256)],
      .power 9803 0,
      .solve (.binary 2) [(9803,8986)],
      .solve (.binary 0) [(9803,1916),(53,7783733774299947888131907203640604968781920170236574037795630216839482723887518382694986100334585142761018583317908539043083460114763881455384262108043123676063761979971705938667415706670722035974486191187970183797372726121474892954942014042523176251845887262547400043124609321816865554856596972425503109512599596888645)],
      .solve (.binary 1) [(9803,4575),(4903,14001918)]] (by decide +kernel)
  have b9807 : Scope 9807 9815 :=
    certify 9807 [
      .solve (.binary 0) [(9803,950),(467,79557505973364956210993547131358933454830703628093867120)],
      .solve (.binary 4) [(9803,6496)],
      .solve (.binary 0) [(9803,4189),(577,70438810516689732385390008707236989667141002749)],
      .solve (.binary 1) [(9803,5720),(109,749939728240387583565175109707783087052044019765252405095515036643390431340906873348821660211802315164240063349215555453796920134152159026548938412839952188927043239159400297466966178)],
      .power 9811 0,
      .solve (.binary 2) [(9811,5723)],
      .solve (.binary 0) [(9811,2580),(3271,27935797085)],
      .solve (.binary 1) [(9811,4077),(701,6380749517243298279536811393876859648383)]] (by decide +kernel)
  have b9815 : Scope 9815 9823 :=
    certify 9815 [
      .solve (.binary 0) [(9811,5576),(151,58639331348009623212390398672404077803893846069922879677780756374799466909464227722831144875458325546118689658770077083321717704172336185023)],
      .solve (.binary 3) [(9811,7559)],
      .power 9817 0,
      .solve (.binary 1) [(9817,818)],
      .solve (.binary 0) [(9817,4808),(1091,53837506604594528855882650)],
      .solve (.binary 2) [(9817,6772)],
      .solve (.binary 0) [(9817,9728),(61,161836360263115985713946165566901748128782935370069846278550155141060666360235180467044801931555925155943110661043571804823024838143922536851662855640709071838060370950393999474740863383273568073120269559504454388565701764034492623675924068857814807165424064394496593429146994901290598555)],
      .solve (.binary 1) [(9817,2659),(1637,5030316895524780147)]] (by decide +kernel)
  have b9823 : Scope 9823 9831 :=
    certify 9823 [
      .solve (.binary 0) [(9817,9692),(47,21973801964393175484997326212494871253607642625342754699826027451544546557797866996234215178909324631838293656917337938518327718542900416581662814111604519485271144245132296207314479002608996214109166094470609440894561019478406049579012773184774699400007715754651862046612824968839823374152962233245040630434007662808561844865869399756373530444630160)],
      .solve (.binary 5) [(9817,5306)],
      .solve (.binary 0) [(9817,328),(131,66711992838111072203682232032153932058638959707864157419617515621518012573892251747324072312821063546152071561243703854142385762588032322620966833663519502798)],
      .solve (.binary 1) [(9817,6858),(17,189)],
      .solve (.binary 0) [(9817,9091),(317,208045637392549678419739171103306886572467754163387087393753430007163937523235)],
      .solve (.binary 2) [(9817,5074),(317,256097557728526755168866583853314608572520215182913856912313077842723079852632)],
      .power 9829 0,
      .solve (.binary 1) [(9829,819)]] (by decide +kernel)
  have b9831 : Scope 9831 9839 :=
    certify 9831 [
      .solve (.binary 0) [(9829,8286),(113,40744511790441297144932971143060277005948571735394918413178616999233119829856226106776527494628563790297614825536965360734362918779138327061196806178504679902502408852811282328674)],
      .solve (.binary 3) [(9829,2269)],
      .power 9833 0,
      .solve (.binary 1) [(9833,4097)],
      .solve (.binary 0) [(9833,9182),(281,46686837100102004774942590981794927228614263673989877834649594815551998370310877142997)],
      .solve (.binary 2) [(9833,3440)],
      .solve (.binary 0) [(9833,1710),(1093,329151155799567383104092183)],
      .solve (.binary 1) [(9833,9547),(4919,3580006)]] (by decide +kernel)
  have b9839 : Scope 9839 9847 :=
    certify 9839 [
      .power 9839 0,
      .solve (.binary 4) [(9839,9019)],
      .solve (.binary 0) [(9839,1648),(757,8509717045195760560039247958666712011)],
      .solve (.binary 1) [(9839,4074),(37,694241281355778187705653400963081706459177248700639512555867477822321281285854303607820907268839384799584683600589763942052927790642464606640571694632996428810313187520100588611539699111570641711063174844166965703821585349158698695172966819095774032182633413313042434576541603575330522019016259382471113200122528843961049423039648739747101762618495465401312401424269721319038311460139420786308460482619994914547507928)],
      .solve (.binary 0) [(9839,3673),(193,343787471148735809207687508860205515101569203068879023661697856446486611730909511701215353062350643650812682506071636)],
      .solve (.binary 2) [(9839,7312),(107,3209465281573584310357367119977573947482865642211655700138328669421146424555795394164172643059478652624882697363711304229599359626149044817683585696625414669623010527665037054987364920579)],
      .solve (.binary 0) [(9839,6755),(179,7304325538796313026650731992559117797803469211175250047812408999433014711190839776349488912021772775738337505428118281628231)],
      .solve (.binary 1) [(9839,1380),(547,9887642747024995333155405333929010721485448953377)]] (by decide +kernel)
  have b9847 : Scope 9847 9855 :=
    certify 9847 [
      .solve (.binary 0) [(9839,5000),(229,51253638671557955282623886944317621886017298085248559945208937363511705969156067944125541511495304414)],
      .solve (.binary 3) [(9839,126),(1231,3609241111383899009642761)],
      .solve (.binary 0) [(9839,8411),(67,2661612912906940804815202466319033227036863807218567910531670588250025957267447929921691107948160017089013101273965191046520034329883801770196482553661748021637358588476922065646150348276784894196978331812284087804121281651103881068495063198550686998846257859114183104)],
      .solve (.binary 1) [(9839,544),(197,649818875926932732317219019210010325956171476022293290689193527720997111574159357663404541110396518130829456319786)],
      .power 9851 0,
      .solve (.binary 2) [(9851,9030)],
      .solve (.binary 0) [(9851,146),(167,106477828139406226764567146959732743282387607630874961166172908709752829458866416919482684027807809286661817767321922091641473043200)],
      .solve (.binary 1) [(9851,7111),(379,6030344062814067385714207205931941942447645174698623779343023958334)]] (by decide +kernel)
  have b9855 : Scope 9855 9863 :=
    certify 9855 [
      .solve (.binary 0) [(9851,1143),(73,295524227765785954317842431267744327794528560092223812945599607247510465454255694222894251597280488457585423876855085449124430179676147411334384782489763771939285751363335115503325429824591364165726538969298188400105154252387704851632607933358285933790)],
      .solve (.binary 7) [(9851,1172)],
      .power 9857 0,
      .solve (.binary 1) [(9857,4107)],
      .power 9859 0,
      .solve (.binary 2) [(9859,5751)],
      .solve (.binary 0) [(9859,416),(173,33273231321791540163197059406723772111088824866553424793051654928715869250723378027841779085953830382775823204256162325559313878)],
      .solve (.binary 1) [(9859,8479),(4931,2231654)]] (by decide +kernel)
  have b9863 : Scope 9863 9871 :=
    certify 9863 [
      .solve (.binary 0) [(9859,3684),(1409,9016480165814025855050)],
      .solve (.binary 3) [(9859,7589)],
      .solve (.binary 0) [(9859,1977),(1973,12205869773932744)],
      .solve (.binary 1) [(9859,6789),(4933,11524094)],
      .solve (.binary 0) [(9859,9037),(13,74357649928802972183598583798799120057483030737209643099759973278063339478546475018616070308222409807513073438328882990202586619192874631735056213976065779389326714035415736200640399498228126783020254397168440534603328337882758014980956836649337741469846611406489378933392058351918320986398460389541987857973184081798644081214923609058785827773843356259505648318897562036380421434190570590072078939042199340535582267366045006556306047529200901424951982976874935729978296415500424161054982026027530154697512066400858796045804362314098547610799931016241079846114292448473776346479139467352152658221138139743359542888893007539393608460364936575235195262212486994390645168199143533144112672049045679331424229155683905815189115462291851023316129668785910326384469622507660672034624672891789341888030833783440010874072342980727032156317256295605051521)],
      .solve (.binary 2) [(9859,4571),(2467,22600627814680)],
      .solve (.binary 0) [(9859,3969),(139,40006284229270852847938545007063163118597807230999669340218489618942708361662993681500359181451459040535707497369192436008144759651130514856010796346960)],
      .solve (.binary 1) [(9859,5718),(47,782960256741129439600956588676510640779577368795795164749172121096035995005180932360294506198995076154566120058537438260990814655133147299528460893530569561820123553304847280478960143177153848206088392185025747829809883710086371228662485984642610618452759568157510576063624417884853169315361286953353988041842958318080016271075880664744699719905173152)]] (by decide +kernel)
  have b9871 : Scope 9871 9879 :=
    certify 9871 [
      .power 9871 0,
      .solve (.binary 4) [(9871,5758)],
      .solve (.binary 0) [(9871,9456),(1097,2023998402857000803821108661)],
      .solve (.binary 1) [(9871,4446),(4937,1961477)],
      .solve (.binary 0) [(9871,1261),(79,323503737612132938040552847727203327572885009213530582281313907134269695257567953929152276484157897774623779018216942978695215038467860774894484841869947479336616589789623500056886942718241616106121375649779233839440048454223958208920298)],
      .solve (.binary 2) [(9871,1363),(823,20636677723676932796752712424134742)],
      .solve (.binary 0) [(9871,6872),(83,1262004664629355348031363848602542768006697394311585148378141576796131489646506929100284575354094870776327380341492628878844370370101908341787164499669983191491523882254621723106138409841941310974391605265643249128101376305702464)],
      .solve (.binary 1) [(9871,4289),(449,19092091261121681743421721981500704372594992672778890066973)]] (by decide +kernel)
  have b9879 : Scope 9879 9887 :=
    certify 9879 [
      .solve (.binary 0) [(9871,5534),(89,2388899074629214776977164300674250731859259821089828956623451385984334127309825706661486746871165659679582736193991137809617332035786713054069347130191853583080266069724949609161924109660476664058125569603018791318789)],
      .solve (.binary 3) [(9871,8749),(19,61485308332012832097475003190706116632953614545548925013416961551776525505619901013014850620828673465023041100503186182905635986848266074688582433894013818614345441773178456179407603552635108802009467607649304123248993057190672525741115288032110109357639811646289770021098757311214234241951946736538955944376399482091922943770508295465941773835521690276312581823526284667627952436313400702401866551557872146307513901053371866296892249051908754495999124665111683012385920608886450967941814691524072953059661490032808742501538858909359468862129383964254464163370388793083844236087408828945845430876583923435935504647410574239481333576657312016292203367786159259504537)],
      .solve (.binary 0) [(9871,5073),(241,15240404093006781541620162302238387040663531368049278634418586710394248983684643538257601737145013)],
      .solve (.binary 1) [(9871,3656),(61,10968908862277860921295446068389628718023963743070058937142525805854074775905025367349252883541979446498653533952541272645184217990571401965490049092728038107303748236500192888734293014791754270294793001517736354777260675633656008228917649957435436856924150763316071674039616702035050994554)],
      .power 9883 0,
      .solve (.binary 2) [(9883,5765)],
      .solve (.binary 0) [(9883,3207),(659,909996315158499175714229652877000918051410)],
      .solve (.binary 1) [(9883,6486),(4943,15552483)]] (by decide +kernel)
  have b9887 : Scope 9887 9895 :=
    certify 9887 [
      .power 9887 0,
      .solve (.binary 5) [(9887,9063)],
      .solve (.binary 0) [(9887,106),(31,37065204327052729026375740627883200953515920791409706267174602080488699178045353643078906673562483931540631024295128369515382049330847444230823353236895903922402985917460431553110350983362745821379100652066086606822843262768005899858085859000579312705861038479886582706508399598932742738966812413346233262153128563446900499096052584910384460935476548329791024696674613946890969349533327290352054813484726692578428038589269262967223102588609330582878086203402471950447931262235)],
      .solve (.binary 1) [(9887,8228),(43,796468095788118091678013200368004125938478841948825312814070268575601611727060256682696271920406456489885050476843847874480913903738926078358933080749630004572538620096813747787785445494855516293505618461990828289758060917582732696867711575023880492487383643752171504579468486372353178227871274709045360438259793221342030656034743158671534533972300394378795680033520869958482)],
      .solve (.binary 0) [(9887,661),(157,1025345101930999657885238310062849492734787923469276779794374736200349529965231581448583285125300560507895765691409425071730403482356512839)],
      .solve (.binary 2) [(9887,8711),(2473,14038791999276)],
      .solve (.binary 0) [(9887,4416),(761,2442037133328218955742549402782099292)],
      .solve (.binary 1) [(9887,2393),(97,16901407789876596038924595847232017670999026858663311558183812994588575588864479444567738852775928762162498069173805046775747123438046216181885671505577020513804549040516538609349358100280550698864271121)]] (by decide +kernel)
  have b9895 : Scope 9895 9903 :=
    certify 9895 [
      .solve (.binary 0) [(9887,169),(1979,17643024501514258)],
      .solve (.binary 3) [(9887,9852),(1237,4584754248421582265318834)],
      .solve (.binary 0) [(9887,2727),(3299,17369871896)],
      .solve (.binary 1) [(9887,2812),(101,18639386149186339974625941784714825006588717780284712638268260875929869767745395650416856532083246046600668738822452310401513812103743809254255493106346657170516468040923005464685301862969279760672)],
      .solve (.binary 0) [(9887,5648),(521,2509495852857497617385649390564456142540305644119267)],
      .solve (.binary 2) [(9887,9510),(521,2766057401432108364177783536940171892183986221939705)],
      .power 9901 0,
      .solve (.binary 1) [(9901,825)]] (by decide +kernel)
  have b9903 : Scope 9903 9911 :=
    certify 9903 [
      .solve (.binary 0) [(9901,9461),(3301,1492861529)],
      .solve (.binary 4) [(9901,590)],
      .solve (.binary 0) [(9901,4533),(283,15348773707774512440125093246009767935816927428207911051504913935361646941873607616640)],
      .solve (.binary 1) [(9901,1805),(127,16723818091332452135557824370250611112059240476356743472298910644866378689779379166798797941340519686231153883949173701347784844870292493987166301660123910387030539)],
      .power 9907 0,
      .solve (.binary 2) [(9907,5779)],
      .solve (.binary 0) [(9907,4787),(367,1611842052353519534193628391595987837312859683808471318421973204081672)],
      .solve (.binary 1) [(9907,6724),(991,248968180540661794031232158585)]] (by decide +kernel)
  have b9911 : Scope 9911 9919 :=
    certify 9911 [
      .solve (.binary 0) [(9907,1541),(53,1047942530737954366092820729676092090253596833859518498556875172705550336293185192282335493755543152191605490726531309614199332703750063094227996915505150400299336406534689150749402865165724367320550828396438048591744148677816582914654024741417253346167201603584783154171762312303664747438838242064580076684360926310854999)],
      .solve (.binary 3) [(9907,7235)],
      .solve (.binary 0) [(9907,8379),(431,2182519159782043292771043047247824855072805916159044099005523)],
      .solve (.binary 1) [(9907,4018),(4957,8299956)],
      .solve (.binary 0) [(9907,7369),(661,1923192214478878411715688864991368521880404)],
      .solve (.binary 2) [(9907,32),(67,3670847455394525333535705469311119205120670468172103720285767339459822099068180711863962704284808031554462313921291038476032581728154286266506920495101115882482321662142122782990911079902047733249466854443711287342341584012339145783854223908330280247245790932423788003)],
      .solve (.binary 0) [(9907,2888),(211,6618616892430081146444407356602301462044960089693217004525815289196929271945582958284062284317210567620105247)],
      .solve (.binary 1) [(9907,9679),(29,38089675304788250523997660003841308825583962442875746282759400819372877917957158972315891180757377244552772341933159672801070606418566547155857577065950097671598433594735706480352537359344478339381152843780068674454027679187186457450043676225652012820879280709883472374621505766584679218905325497458891254799451632413095199252554039475356943876279155139034301224432124573610802408332010379680180419557697486063559825845315284504494689701697992583755379280579744411012676134121825473391365586110361622)]] (by decide +kernel)
  have b9919 : Scope 9919 9927 :=
    certify 9919 [
      .solve (.binary 0) [(9907,9682),(109,212532918983325841182370626091185726870549275201472531604068961384736848220608993981145629247778874206572311628335045661877582183561554771271008745556900548714003810061769867113870353226)],
      .solve (.binary 6) [(9907,3980)],
      .solve (.binary 0) [(9907,1779),(3307,27018765784)],
      .solve (.binary 1) [(9907,6839),(41,911303567479344636115468488423480530990853490396739082341436987681991150821662533557414427986863611236481172536321784104502016244002472791493443580817064356763941414698204347859815730396591839118833507204619836864660482533756535646435584238112356405968169372614315884288267957235470264789456872743190017938053249524311748352640732506220850006952787374894660264601118802833970397148840720044)],
      .power 9923 0,
      .solve (.binary 2) [(9923,9096)],
      .solve (.binary 0) [(9923,9696),(397,22151397892126435757011735993793635984497017048954863728719962760)],
      .solve (.binary 1) [(9923,3764),(709,386786085838261070032533366748972935874)]] (by decide +kernel)
  have b9927 : Scope 9927 9935 :=
    certify 9927 [
      .solve (.binary 0) [(9923,5527),(1103,2305199544517770251805725124)],
      .solve (.binary 3) [(9923,2809)],
      .power 9929 0,
      .solve (.binary 1) [(9929,4137)],
      .power 9931 0,
      .solve (.binary 2) [(9931,5793)],
      .solve (.binary 0) [(9931,9509),(43,24358880632548548756523210186514718637294716083505015338575729183369782371023508816802717541578144151334905595534680641159783348874499574343218337515743106690160794420535001367440448175337687223835018829025431659091277102571223428792217014928433431224804083153143124001015671546615645348781218608051630234228255615161846222074508488959115193023512097297890609887892538611781405)],
      .solve (.binary 1) [(9931,650),(4967,19681194)]] (by decide +kernel)
  have b9935 : Scope 9935 9943 :=
    certify 9935 [
      .solve (.binary 0) [(9931,4756),(1987,12639863305123575)],
      .solve (.binary 4) [(9931,6434)],
      .solve (.binary 0) [(9931,523),(523,3729462569203047853617257432052761362026173975815047)],
      .solve (.binary 1) [(9931,4713),(4969,19092879)],
      .solve (.binary 0) [(9931,7638),(3313,4376835445)],
      .solve (.binary 2) [(9931,8781),(71,14791373782747002174530134283357667423675356565955291642346054984352516561651779679328654056460567381960024559202400906386090717039988198811095277616085643296103098746200785051600766234615125752186174431165235837182569851936694974177384790929449778839638550623)],
      .power 9941 0,
      .solve (.binary 1) [(9941,4142)]] (by decide +kernel)
  have b9943 : Scope 9943 9951 :=
    certify 9943 [
      .solve (.binary 0) [(9941,3165),(163,612538832297499079074814630135154232880903620804679050554234656191124945492557153029851075730341672605122745837883804110639031460444595)],
      .solve (.binary 3) [(9941,7126)],
      .solve (.binary 0) [(9941,6105),(17,632760419417202913684419252798067666069881346788054673579512895172241226160705927292898562226687677340527560151274394844062674158069888065924774315887851618573835798250993684355056141854854553693492192760208155129646504991076924704576243750512679340739334729351449611253928004004835681877919513973627608380338786109275758241626227039553260623580194737768442599295041121298361190556428189686764039259865018474766979400773255800873974550861261642010463913584198093620599800179934596983907670424569953155035216435069106255544895645203196461271970114897504830135575770905266222848023390046229999108431407293505629088725448962052412173477693489403839245690691841212222043299595175666369536719562459309306368997137051577087909)],
      .solve (.binary 1) [(9941,3492),(4973,19347888)],
      .solve (.binary 0) [(9941,4609),(29,2071126094697792745125694901318451724674764564612158550523069981553016574578051366509588481047069032748675917568999374500009547620069868027990234832951298166843170291113087533691409863692987993756245335000800225243538305973511878863045288549952216685217035152326609877868682858389886470913550768264148450750739936432486419285295308860972234294065691159029014810058053870078149163517462982510112328955615024954789547975882297445008360104090897369459901530789962912620591090587285517807596841831114851980)],
      .solve (.binary 2) [(9941,2005),(829,12560871931520587554339126675156949)],
      .power 9949 0,
      .solve (.binary 1) [(9949,829)]] (by decide +kernel)
  have b9951 : Scope 9951 9959 :=
    certify 9951 [
      .solve (.binary 0) [(9949,959),(107,287860716945842510424552677422694463319088199291895413457995096394111353578908736123311783216379536059948128047864336023265958103384526562271444593501407762868119995346149205165234522546645)],
      .solve (.binary 5) [(9949,3387)],
      .solve (.binary 0) [(9949,1142),(269,738849477643620601312085324263515028808120359225517859758701764849708337925886009071783346)],
      .solve (.binary 1) [(9949,4769),(79,115005578721100753265481348003575322278815190914228129352406527846439793036551781169958828517023736540564428238537827954018143243985833882858789465462414882556697237632271746940570956032392664554504958931989738522944643074873967267967209347)],
      .solve (.binary 0) [(9949,6862),(181,846405187382640995835171563009558555763436406445741091480313110556169923080212191667715361785443437193505406451211460109557)],
      .solve (.binary 2) [(9949,522),(131,49314458134400820445296508691618122626866775448898085378287658003850471592855093202456972134336161554587138998333412214395591276771449526765372953783733313650240)],
      .solve (.binary 0) [(9949,1333),(3319,1324691854)],
      .solve (.binary 1) [(9949,197),(383,12448524034471687082864776587695263269266501905071028508828946616586)]] (by decide +kernel)
  have b9959 : Scope 9959 9967 :=
    certify 9959 [
      .solve (.binary 0) [(9949,727),(433,1769592288217882307068231062311829728725731028119918922190472)],
      .solve (.binary 3) [(9949,2656),(83,155177284768885249473906622083895910192262675345301627127060243275425070288153332653375026532645290141642182402897079391698529301620100279754002402367721893837851622518687494772279386756410522772653028738398779440995418694769627454)],
      .solve (.binary 0) [(9949,3247),(1423,7244104385830887163156)],
      .solve (.binary 1) [(9949,4670),(293,600150097660721151121629165294343191542489539732835389721993526899191602885095954875)],
      .solve (.binary 0) [(9949,3824),(41,13765480203503784766586287156700928820544832763257803237914755868284718659160770977264414741221402389175989780547451495820136127590838936290402427083641615655469426978735265822128664886056572185428660452417564977208571074405919298563100369558467678624216156773793553167340519880776663665514984665713257670161989149857930156169312009677906740343613071053563964641870798663226690400926964916036)],
      .solve (.binary 2) [(9949,7381),(53,1293267415281719037939441359232388449292604189032525411981587749326634632870694987899537976599652724174118893886137311592531525212740413900929604415495687882008880835687978341863067473253839675378804035717953244793123328907364815731014988445918874355578933725196459223646640731622060665220012511934097521417425184435439637775)],
      .solve (.binary 0) [(9949,1268),(1993,20942785869679325)],
      .solve (.binary 1) [(9949,350),(151,150161138653168265053674431817673352848687831237836175308246525296895883271062506865443653094391475854017465540243134604200902104044680790938382)]] (by decide +kernel)
  have b9967 : Scope 9967 9975 :=
    certify 9967 [
      .power 9967 0,
      .solve (.binary 4) [(9967,5814)],
      .solve (.binary 0) [(9967,3886),(3323,25508536443)],
      .solve (.binary 1) [(9967,5487),(997,726827721309211932018717326491)],
      .solve (.binary 0) [(9967,6060),(59,172001294593852784125698728080618351424862938681674768955440780585801295242574290072608727194281004897972448686620929761340034866694789902248080026975843512203909507150002296138712657418501835051733447568879335400309377352728223936562621481172193820552962075237478619589018392998626516062358709452295)],
      .solve (.binary 2) [(9967,8637),(277,2797824068887817887134088704870537263946065765599404540485448161872012795027811352164418)],
      .power 9973 0,
      .solve (.binary 1) [(9973,831)]] (by decide +kernel)
  have b9975 : Scope 9975 9983 :=
    certify 9975 [
      .solve (.one 199) [(9973,2990),(4987,8712649)],
      .solve (.binary 3) [(9973,2996)],
      .solve (.binary 0) [(9973,818),(907,233590851256170549512282142557701)],
      .solve (.binary 1) [(9973,2377),(1663,16071540876240686207)],
      .solve (.binary 0) [(9973,1317),(587,31363157937266698519270820826602831200831475647)],
      .solve (.binary 2) [(9973,7602),(499,908857975991481621872655555091144091048458127377603314)],
      .solve (.binary 0) [(9973,2265),(1109,2225261853323962561804282022)],
      .solve (.binary 1) [(9973,3585),(31,1227347769887612426327192977763768392121448287578951599674047283925976553325006497020708366137104742168984700551582452597767526691238050654120529842256520669731832122648479895812851743638319867308095945595542691994921771943587753957698385421632248958312705933264606223394081213579249094315069215666728379567470696673973949986980418055241776784597417109106336370742509558910593684567317037595258189600368193897372811927996155707732400436483916973630986108584297601692797908556805564)]] (by decide +kernel)
  have b9983 : Scope 9983 9991 :=
    certify 9983 [
      .solve (.binary 0) [(9973,8113),(149,16102725242145050381028591550174007319683681684488180668362526783419068505727491270311278985180443750187258440141523387481073491135946948181228139)],
      .solve (.binary 8) [(9973,2368)],
      .solve (.binary 0) [(9973,5749),(1997,13100932226326989)],
      .solve (.binary 1) [(9973,4864),(4993,21984015)],
      .solve (.binary 0) [(9973,8923),(3329,4334284115)],
      .solve (.binary 2) [(9973,5099),(227,22409639841878686109033400636346816416818230805890652887292965134568513180896141559725578359538735647855)],
      .solve (.binary 0) [(9973,6204),(1427,4766550273388603989659)],
      .solve (.binary 1) [(9973,9496),(37,2087498924817187026692734261443136865908483882849388063417239464506316615054752784071449914219718427684265697461715512579207859615104024267883947854956277178631325029916783722015387950672264499681258554277489576847647734097354524048294639146829811992119535704339296404185218259212544793025417095709807304631578553628623207391582863999356462602079884240556197814988560820643049555304016281010262511651189090835848418021039186)]] (by decide +kernel)
  have b9991 : Scope 9991 9999 :=
    certify 9991 [
      .solve (.binary 0) [(9973,8700),(103,153679550342841145202455551654049825647981364726283957064705197187120509428770188309764540624230589813772197141612687724343170992582440824509123497339810380592403093151129009120868415563082190768)],
      .solve (.binary 3) [(9973,7078),(1249,5502171922663895362702142)],
      .solve (.binary 0) [(9973,336),(3331,14920571796)],
      .solve (.binary 1) [(9973,5570),(263,53138550998004839614967363858051533367797183019521663536340564488335021090362752576959891897)],
      .solve (.binary 0) [(9973,2419),(1999,9282264988266807)],
      .solve (.binary 2) [(9973,9642),(1999,27790376025403255)],
      .solve (.binary 0) [(9973,6147),(769,32475087897667855936070236173277322998)],
      .solve (.binary 1) [(9973,8423),(4999,11003609)]] (by decide +kernel)
  have b9999 : Scope 9999 10001 :=
    certify 9999 [
      .solve (.binary 0) [(9973,6431),(101,2518942395794970874035717062314630224481954184532842503720900888796438034105874243179573780638572069431418213094689539056579348958621362549449498574610390419281294672757038394326832337727212991735322)],
      .solve (.binary 4) [(9973,9744),(101,2612334617981241178453386984786406416431470464614634079305819915635094188462728472509830728153108886000965274811578239895370688506775517129967551378429297178240952828204118415121331601206864004003063)]] (by decide +kernel)
  exact (append (append (append (append (append b9751 b9759) (append b9767 b9775)) (append (append b9783 b9791) (append b9799 b9807))) (append (append (append b9815 b9823) (append b9831 b9839)) (append (append b9847 b9855) (append b9863 b9871)))) (append (append (append (append b9879 b9887) (append b9895 b9903)) (append (append b9911 b9919) (append b9927 b9935))) (append (append (append b9943 b9951) (append b9959 b9967)) (append (append b9975 b9983) (append b9991 b9999)))))

theorem degree_band : Scope 8001 10001 :=
  (append (append (append block8001 block8251) (append block8501 block8751)) (append (append block9001 block9251) (append block9501 block9751)))

end SunCluster10000

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R1_H3_R1.H4 := by
  intro n hl hu _
  exact SunCluster10000.degree_band n hl (by omega)
