import OMAReductions.R_oeis_a002893_R1_H2_R1_H3_R1

-- Credit: @damred
/-!
# Sun's Barrucand polynomial: all degrees 6001 to 8000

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
namespace SunCluster8000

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
end SunCluster8000

namespace SunCluster8000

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

end SunCluster8000

namespace SunCluster8000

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

end SunCluster8000

namespace SunCluster8000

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

end SunCluster8000

namespace SunCluster8000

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

end SunCluster8000

namespace SunCluster8000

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

end SunCluster8000

/- One-step Babbage congruence: from the family block of
reductions/oeis-a002893.R1.H2.R1.H2.R1.lean (see also
reductions/oeis-a002893.R3.lean, @teamwong111), namespace changed. -/

namespace SunCluster8000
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
end SunCluster8000

namespace SunCluster8000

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

end SunCluster8000

namespace SunCluster8000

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

end SunCluster8000

namespace SunCluster8000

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

end SunCluster8000

namespace SunCluster8000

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

end SunCluster8000

namespace SunCluster8000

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

end SunCluster8000

/- Binary lower bound and reciprocal transfer: from
reductions/oeis-a002893.R3.lean (@teamwong111), namespace changed.
This source also credits the mathematics.distributed.systems project,
OeisA002893.lean, Copyright (c) 2026, released under the Apache 2.0 license:
https://mathematics.distributed.systems/proofs/open-arithmetic-galois-domb/OeisA002893.lean -/

namespace SunCluster8000.Binary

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

end SunCluster8000.Binary
open Polynomial Finset

namespace SunCluster8000.Binary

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

end SunCluster8000.Binary

open Polynomial Finset
namespace SunCluster8000.Binary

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

end SunCluster8000.Binary
open Polynomial Finset OMA.S_oeis_a002893

namespace SunCluster8000

lemma g_natDegree (n : ℕ) : (g n).natDegree = n := by
  have hc (i : ℕ) : (g n).coeff i =
      if i ≤ n then (((n.choose i)^2 * (2*i).choose i : ℕ) : ℚ) else 0 := by
    simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by simp [hc, hi.not_ge])
  · simpa [hc] using (Nat.choose_pos (show n ≤ 2*n by omega)).ne'

end SunCluster8000

namespace SunCluster8000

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

end SunCluster8000

namespace SunCluster8000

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

end SunCluster8000

namespace SunCluster8000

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

end SunCluster8000

namespace SunCluster8000

/- A solve ticket lists its final test and the pairs (p, U) in order.
U is packed in base p as described at unpack; when a=1 the scalar is
given before including the tail denominators. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block6001 : Scope 6001 6251 := by
  have b6001 : Scope 6001 6009 :=
    certify 6001 [
      .solve (.binary 0) [(5987,4817),(353,361561240132967325315825875940343369945578)],
      .solve (.binary 1) [(5987,2073),(3001,958696)],
      .solve (.binary 0) [(5987,1632),(29,2877201850065714612558286481340862185269960842031008901497445402166976554327272025180027722939649303905994067924965297987162508416005961593949341942631568644173377684149545187991236253042486389533643919490132984668464279835441237896520682849915252469911457083747009315153070441089724173121882853525271)],
      .solve (.binary 2) [(5987,2621),(79,1028555964145016720531454998427760348181586660278354387647349735028181207125539800739851824884923743943221994569264672143394116587833901458536570)],
      .solve (.binary 0) [(5987,3054),(1201,1171535205892643)],
      .solve (.binary 1) [(5987,1392),(1201,102892718456958)],
      .power 6007 0,
      .solve (.binary 3) [(6007,3504)]] (by decide +kernel)
  have b6009 : Scope 6009 6017 :=
    certify 6009 [
      .solve (.binary 0) [(6007,2714),(2003,5627972579)],
      .solve (.binary 1) [(6007,5577),(601,104080676941986324633814060)],
      .power 6011 0,
      .solve (.binary 2) [(6011,5510)],
      .solve (.binary 0) [(6011,5876),(859,179953362110576071244)],
      .solve (.binary 1) [(6011,3683),(97,670724616488997087078064152810220568476398542161981226274797614300178727569668305253571659334578242008591988118072927506590)],
      .solve (.binary 0) [(6011,1499),(401,175450781921781455638840292213385515448)],
      .solve (.binary 7) [(6011,1133)]] (by decide +kernel)
  have b6017 : Scope 6017 6025 :=
    certify 6017 [
      .solve (.binary 0) [(6011,953),(547,613721836698067549657111591857)],
      .solve (.binary 1) [(6011,5809),(59,1579340806502506401178220934077472069435779142480534426959981955830552623360699429738556445637629347600545165642445084458482520132113804921341311734913461033640234369170938414723035)],
      .solve (.binary 0) [(6011,2875),(463,5103285468504726411929621490958957)],
      .solve (.binary 2) [(6011,5340),(43,4841716082286651097206169864210680635494514472965095847673415249820005912459549738066934657065181243172836604336242878000005989623318278476881087768740161236951735330820702290603935715203032765275711678370246194726442053787413048)],
      .solve (.binary 0) [(6011,1172),(223,2180617769387276233669358006910413899843576124599236727410370185)],
      .solve (.binary 1) [(6011,4883),(3011,6439654)],
      .solve (.binary 0) [(6011,5245),(317,23315582635465389630391459507170196271337497829)],
      .solve (.binary 3) [(6011,3069),(251,1756113845565312543519440999385967198087158370671076016229)]] (by decide +kernel)
  have b6025 : Scope 6025 6033 :=
    certify 6025 [
      .solve (.binary 0) [(6011,3106),(241,227750867513211147771981587811992974493887520814411655676366)],
      .solve (.binary 1) [(6011,291),(131,8798739287791540764025132442086079192167110033877494346066185651777945101875973190316160241239460)],
      .solve (.binary 0) [(6011,2029),(41,673241850170961822981910242272629813272933296452064257846031248623895002090221851611379343684178711313239698711830348072609413088003540067228409725804685974439547580248128949559791915873775529743242976540982247865251797715817245748707411)],
      .solve (.binary 2) [(6011,5697),(137,3197550427449478034333387003181434259031142263465901583585226389280858883700629120204289542274)],
      .power 6029 0,
      .solve (.binary 1) [(6029,2512)],
      .solve (.binary 0) [(6029,5912),(163,1011946934714678194591922652917858454782851817473511116118918649901505361101326920)],
      .solve (.binary 4) [(6029,1906)]] (by decide +kernel)
  have b6033 : Scope 6033 6041 :=
    certify 6033 [
      .solve (.binary 0) [(6029,1055),(2011,712571424)],
      .solve (.binary 1) [(6029,55),(431,2751930601438288006501792451857002682)],
      .solve (.binary 0) [(6029,3231),(71,12825915665302242490256163798908880871741368801799198837088271657206568655368614307227471818891273918507040856974142880409166292740034990274935969092409992055)],
      .solve (.binary 2) [(6029,4262),(503,76460237690464879477657995236629)],
      .power 6037 0,
      .solve (.binary 1) [(6037,503)],
      .solve (.one 163) [(6037,1291),(3019,7520025)],
      .solve (.binary 3) [(6037,4100)]] (by decide +kernel)
  have b6041 : Scope 6041 6049 :=
    certify 6041 [
      .solve (.binary 0) [(6037,1745),(863,262008643971694205130)],
      .solve (.binary 1) [(6037,927),(53,12490781489487708534776835945619139324235506450031466499028877777763774562201839033732004789274709990398649672543108334136722708483190006778919860423957959862713777702755126928497889556553003059566)],
      .power 6043 0,
      .solve (.binary 2) [(6043,3525)],
      .solve (.binary 0) [(6043,4502),(31,216466943937236152610797199182925969737808262200206634964165344801140555293957573682825884520453356167062932156221649168639004596253196492237067525971781290361336566232303045691661049105167473529608386261957994837547622495054852340091256589727207801422100564794441631389717951913004067408978)],
      .solve (.binary 1) [(6043,1130),(3023,5827581)],
      .power 6047 0,
      .solve (.binary 5) [(6047,5543)]] (by decide +kernel)
  have b6049 : Scope 6049 6057 :=
    certify 6049 [
      .solve (.binary 0) [(6047,3897),(263,18461460911300787042155862091965203167890049424000403294)],
      .solve (.binary 1) [(6047,1330),(11,10785558486036312345338311746487586996788860962876874)],
      .solve (.binary 0) [(6047,1109),(2017,688176343)],
      .solve (.binary 2) [(6047,1136),(89,2358079478367437766474363404170414781468501351626872205589846978028541059408333804389173337560441567225442016016139770221080626411750)],
      .power 6053 0,
      .solve (.binary 1) [(6053,2522)],
      .solve (.binary 0) [(6053,1468),(173,1966662180169043631732903039766423890507985446022026925680285359429232277391091)],
      .solve (.binary 3) [(6053,3517)]] (by decide +kernel)
  have b6057 : Scope 6057 6065 :=
    certify 6057 [
      .solve (.binary 0) [(6053,2816),(673,18873327951332733972232994)],
      .solve (.binary 1) [(6053,5681),(233,471353052016676253355811577934388781513108403386786374133580)],
      .solve (.binary 0) [(6053,763),(83,14914979166803402167343670042057834654486319083879178248807610055299598224609433856019228012448297760060481247102508524962845260216047143895)],
      .solve (.binary 2) [(6053,2033),(101,269806440380805484907875793846270997761277390771633770196664887548755150735944489623401817166843289472775356673771520510)],
      .solve (.binary 0) [(6053,155),(29,381564166882057099124927649647370092929149385754554810929181141710958750115523319708075874431997698014720634774016512488487988372560450132144263115055157960435382362292859981686167998302871077725975853712092722182173526181694232039950257757123801001943956327468227279005050291783744645127997502488981136537)],
      .solve (.binary 1) [(6053,2850),(433,1447560711471208663421321641102967419)],
      .solve (.binary 0) [(6053,265),(47,277650949978222121507982811796089208006824247319369930442805170788687337364062068432883809412078201855951669326975705834442422764506054363359026761874064170762633394169141039818806341193923327393090722775754106793598)],
      .solve (.binary 4) [(6053,3067)]] (by decide +kernel)
  have b6065 : Scope 6065 6073 :=
    certify 6065 [
      .solve (.binary 0) [(6053,1266),(1213,2495827112875817)],
      .solve (.binary 1) [(6053,3659),(337,1374749473175999096811182190749756327717276081)],
      .power 6067 0,
      .solve (.binary 2) [(6067,3539)],
      .solve (.binary 0) [(6067,1697),(17,43823052873428690082330237)],
      .solve (.binary 1) [(6067,1955),(607,3790606922089022335539512343)],
      .solve (.binary 0) [(6067,3324),(467,11449364087916444747185380929011070)],
      .solve (.binary 3) [(6067,5825)]] (by decide +kernel)
  have b6073 : Scope 6073 6081 :=
    certify 6073 [
      .power 6073 0,
      .solve (.binary 1) [(6073,506)],
      .solve (.one 167) [(6073,240),(3037,2627963)],
      .solve (.binary 2) [(6073,2301)],
      .solve (.binary 0) [(6073,1283),(103,56089349939543729112164577036427859107146154992326578303945965855254704225516752914539641134860648582175097567844198581)],
      .solve (.binary 1) [(6073,2468),(1013,1028207960561571553)],
      .power 6079 0,
      .solve (.binary 6) [(6079,3546)]] (by decide +kernel)
  have b6081 : Scope 6081 6089 :=
    certify 6081 [
      .solve (.binary 0) [(6079,188),(2027,5094962340)],
      .solve (.binary 1) [(6079,1953),(3041,7019430)],
      .solve (.binary 0) [(6079,5218),(79,121054739698455335251120428080263141387004291220923872521678896365459607829734876976180499182373852988948908310271807162622044060529798489188535883)],
      .solve (.binary 2) [(6079,3261),(13,11673544147749076656269529933258246574151)],
      .solve (.binary 0) [(6079,3077),(1217,1267867567213580)],
      .solve (.binary 1) [(6079,1003),(179,35943323768994763705923079317660340074309242485571689176598699375870073205057)],
      .solve (.binary 0) [(6079,2663),(2029,5498646072)],
      .solve (.binary 3) [(6079,3101),(761,102826052528234306222825)]] (by decide +kernel)
  have b6089 : Scope 6089 6097 :=
    certify 6089 [
      .power 6089 0,
      .solve (.binary 1) [(6089,2537)],
      .power 6091 0,
      .solve (.binary 2) [(6091,3553)],
      .solve (.binary 0) [(6091,679),(677,18901286547269696033566533)],
      .solve (.binary 1) [(6091,3356),(277,390579860179778881121385388804399196713240957125526507)],
      .solve (.binary 0) [(6091,2687),(53,789521813010311356886975412499284348806082367495738231022185365042358618045910334467431375945220466435182571210505006597459305619770644592913490619056721524481890398337366802293050128447626715262857)],
      .solve (.binary 4) [(6091,3446)]] (by decide +kernel)
  have b6097 : Scope 6097 6105 :=
    certify 6097 [
      .solve (.binary 0) [(6091,2467),(67,6648646412863513926185906991221804746482835523740378893819832331941314262637971832376774424616482690759891202722849969519518196145208162441996219047311442427706195353)],
      .solve (.binary 1) [(6091,1659),(3049,5086870)],
      .solve (.binary 0) [(6091,181),(107,38902205607553344296307547205457008431736845745623000504222945404172185409397637566913247846484402305817225278182255)],
      .solve (.binary 2) [(6091,4435),(61,32440060809191716756986627741739433908588289632311527727419098432467732461999930623947141365122672651883412158675502646338885054572508648275713725088354894824446953955179481598354)],
      .power 6101 0,
      .solve (.binary 1) [(6101,2542)],
      .solve (.binary 0) [(6101,778),(359,2075974033555047032402444083867402161879028)],
      .solve (.binary 3) [(6101,419)]] (by decide +kernel)
  have b6105 : Scope 6105 6113 :=
    certify 6105 [
      .solve (.binary 0) [(6101,3422),(37,4378826480881707642462206329872072571733919394455907656580186163740342019057974695634638992103908561952326562257618885977212920782421730345028545634183947855871913396021419934799294232737816160621777955940533849243265052812763747062106353952178927107715719681)],
      .solve (.binary 1) [(6101,524),(71,117576489136503082629044035726694574599382468693312747862001228835048440157876322107658064049200914325966490721886658621138902125354993736849469524700706055920)],
      .solve (.binary 0) [(6101,5553),(197,25984332591069156685564671486983834522190997409792896483566237606542378)],
      .solve (.binary 2) [(6101,2041),(509,110529439646772329413023711738199)],
      .solve (.binary 0) [(6101,898),(149,81634528557924794111446498522946078246946963444121336941764037546442874072434439865139658)],
      .solve (.binary 1) [(6101,3747),(47,21582021919461034906331459746476029644700369380387879352477695089974008219425625291944016405455633061374552126160842575628330687103665498343628161880006284811184121556428312591744772485096294189175636797548412276347947)],
      .solve (.binary 0) [(6101,2966),(97,18156359385888200217648062177735828764987784098362643243968027625124390714237705657557214954102648664743089500601168684057285)],
      .solve (.binary 5) [(6101,5705)]] (by decide +kernel)
  have b6113 : Scope 6113 6121 :=
    certify 6113 [
      .power 6113 0,
      .solve (.binary 1) [(6113,2547)],
      .solve (.binary 0) [(6113,2354),(1223,2561874265552778)],
      .solve (.binary 2) [(6113,3119)],
      .solve (.binary 0) [(6113,1422),(2039,704896147)],
      .solve (.binary 1) [(6113,984),(2039,8199259219)],
      .solve (.binary 0) [(6113,1318),(211,5703803187890331743673998461526192747721243708286379322473206622959)],
      .solve (.binary 3) [(6113,3185)]] (by decide +kernel)
  have b6121 : Scope 6121 6129 :=
    certify 6121 [
      .power 6121 0,
      .solve (.binary 1) [(6121,510)],
      .solve (.binary 0) [(6121,4725),(157,19961777418937569599876817389164147589342856343860184773262961389414948353103259406391)],
      .solve (.binary 2) [(6121,5582)],
      .solve (.one 353) [(6121,1688),(1531,1575105877803)],
      .solve (.binary 1) [(6121,5271),(1021,550199597019626552)],
      .solve (.binary 0) [(6121,2250),(557,1314548659106318766562158525232)],
      .solve (.binary 4) [(6121,1363)]] (by decide +kernel)
  have b6129 : Scope 6129 6137 :=
    certify 6129 [
      .solve (.binary 0) [(6121,2037),(227,1531629710334307273817139296182428640693648306101047085430618711)],
      .solve (.binary 1) [(6121,5286),(613,6668123032358682862698875202)],
      .power 6131 0,
      .solve (.binary 2) [(6131,5620)],
      .power 6133 0,
      .solve (.binary 1) [(6133,511)],
      .solve (.binary 0) [(6133,2066),(409,1012391703229662100788563051680698526602)],
      .solve (.binary 3) [(6133,443)]] (by decide +kernel)
  have b6137 : Scope 6137 6145 :=
    certify 6137 [
      .solve (.binary 0) [(6133,1790),(19,3749738376559319985792)],
      .solve (.binary 1) [(6133,5188),(31,3934144771982964096734969910140272710626482245076741273089917397008091312980986046741923577770734187647128346796466496599303833677137743370751161759562372677560717351758245942456137594769489623498483278112903196507299496190462268268850596488899543570981741223137720594094442580781062710414182155)],
      .solve (.binary 0) [(6133,92),(877,243306408653588554426)],
      .solve (.binary 2) [(6133,528),(307,32375288391455064238853126022349867764843826787409)],
      .solve (.binary 0) [(6133,703),(89,90460807575302569489749285763434015323576129437129501142057415781709256696921607516368519832816148415939563876526529267272804292175448)],
      .solve (.binary 1) [(6133,1245),(83,10027340493841927277105149369275482238211152320091971536673354163819489176270345385575834146590505304861159163596788374316118105454579350214198)],
      .power 6143 0,
      .solve (.binary 11) [(6143,5631)]] (by decide +kernel)
  have b6145 : Scope 6145 6153 :=
    certify 6145 [
      .solve (.binary 0) [(6143,3944),(1229,2059842096212730)],
      .solve (.binary 1) [(6143,756),(439,3547081378591790149107646113562441461)],
      .solve (.binary 0) [(6143,4647),(683,4461382539764424619491930)],
      .solve (.binary 2) [(6143,1354),(53,32146110505507575588332350258951591834444687001561729131066653950225684499883410892195105741695373711432673730723685050369388150416479183571097381148200224760679440948117243958347818972114785643572946)],
      .solve (.binary 0) [(6143,3616),(43,341831042405998555492752943150211815258124028410263860626808511150143813278428865913964499134121406353019511275497745054663099332521985585142494750881852435196708665788777218131851965170049432850729616253099865336005032119726951481337)],
      .solve (.binary 1) [(6143,5566),(41,26226359108127656144439680322463022884067393953562835215278181052688724489162790204552941020724181048217000027707587371910462438943807982021185292213679571033257286364360879068964865813855401079711407813469441446456455473279253234809779581488)],
      .power 6151 0,
      .solve (.binary 3) [(6151,3588)]] (by decide +kernel)
  have b6153 : Scope 6153 6161 :=
    certify 6153 [
      .solve (.binary 0) [(6151,4173),(293,338040175553006719349140371648722954555657229329133)],
      .solve (.binary 1) [(6151,5057),(181,37155466236433818160481646548887879545066605790245362716996403876727796326882)],
      .solve (.binary 0) [(6151,5433),(1231,1943395352588849)],
      .solve (.binary 2) [(6151,3840),(19,1743946229783166726351253721606165661627655579702389001376587398566134237206570579457224236043137337874905212821065407805798078731280309260873256931808225759608409744229078051548762369146411828288391386095895480396108497789941790490053723341794768486615650998828356064758569683474264837459951504686166155240888109865309901322231729120580490114786610089823582396874387924530278691133873473231179451156576348451336775)],
      .solve (.binary 0) [(6151,4895),(131,211122116931714860572301838323521016453465242958862342044870236198561890780379961752009364908647842)],
      .solve (.binary 1) [(6151,746),(3079,7938130)],
      .solve (.binary 0) [(6151,5930),(2053,4408349498)],
      .solve (.binary 4) [(6151,4460)]] (by decide +kernel)
  have b6161 : Scope 6161 6169 :=
    certify 6161 [
      .solve (.binary 0) [(6151,1470),(101,156235916076511762789057409810385499430799785966837670480611507114010096813884446254568952084687613150701186581928501324151)],
      .solve (.binary 1) [(6151,1931),(79,10218346657833996929005535312747691468859184143881272636692950128821398677095107936095269779794667498828851550990462418037046246398444568339071765788)],
      .power 6163 0,
      .solve (.binary 2) [(6163,3595)],
      .solve (.binary 0) [(6163,64),(137,334264207902203008508974220108690982103122319363814133640926676789312555056211959361313476433472)],
      .solve (.binary 1) [(6163,1750),(3083,3557801)],
      .solve (.binary 0) [(6163,4987),(881,127150240352079392814)],
      .solve (.binary 3) [(6163,1214)]] (by decide +kernel)
  have b6169 : Scope 6169 6177 :=
    certify 6169 [
      .solve (.binary 0) [(6163,5636),(199,7319599326508135198863191678993588277010409303798198954235875494853977)],
      .solve (.binary 1) [(6163,1915),(617,7733127390705437723519509782)],
      .solve (.binary 0) [(6163,6008),(17,88802308369637691394206682887021619183939196673135790590865148906833926338489680293578282696740417910789523580071182708774249954303418709347864508922070738071197674761453043743688248735557523177477593824863323939836916795688277508677657971623660919613763084820894270494344083307211296965667474382903035522820669933422669750302659937642774702875583686233116334933380422810687481084935238024104268066572213488065988088979060530788517272190838314753)],
      .solve (.binary 2) [(6163,310),(1543,4934299015505)],
      .power 6173 0,
      .solve (.binary 1) [(6173,2572)],
      .solve (.binary 0) [(6173,5681),(19,37276850661615188775758050000321381702245185628564625104743408881106513585785819467656023539093158747643158090024280730142773226878928898827376926574700780957768233005788603162282340688111601793674932682804327217763897752579165712689427636100510328322309122678172570441259013451145752846454042189036934877040785061735545207559589041788223716700896499378443624322095985108372402280419123955188116407149244247930397609)],
      .solve (.binary 5) [(6173,1371)]] (by decide +kernel)
  have b6177 : Scope 6177 6185 :=
    certify 6177 [
      .solve (.binary 0) [(6173,941),(71,13437027854949538208358364232062292363536295284860502399032684870942220181141437235223827149177300678941946205820288401951990953285894540086833651787139614703629)],
      .solve (.binary 1) [(6173,1653),(3089,7436065)],
      .solve (.binary 0) [(6173,1396),(167,5963752407741000639155052742400375835813609156126489621532141872004165931167989373)],
      .solve (.binary 2) [(6173,4698),(103,1258400663000060265762595480901004428073367217538384046645089370893563858865394129029794636746523166070930497180904605929)],
      .solve (.binary 0) [(6173,81),(883,334134873662797382041)],
      .solve (.binary 1) [(6173,4132),(281,246338445081097844604284137039400815397376052431082745)],
      .solve (.binary 0) [(6173,4517),(229,1030628623859641823433860901170985760407358028463656484309856817)],
      .solve (.binary 3) [(6173,100),(773,25410230337246905721571)]] (by decide +kernel)
  have b6185 : Scope 6185 6193 :=
    certify 6185 [
      .solve (.binary 0) [(6173,5020),(1237,2224337258126222)],
      .solve (.binary 1) [(6173,457),(1031,222728410100198862)],
      .solve (.binary 0) [(6173,3379),(269,52081722843203380813861494167301769898358814746007976672)],
      .solve (.binary 2) [(6173,1760),(17,3014727412331936377320266434010607358921277737766545366956822455017525212536771265011537323172861730391884313965906771507802157712404518470557332671755232613506599965701979339003859435874377981105858502500310376765515121498999064436902118464719474596241443403042743446623417209804607498713664684954166195368779573959936920488609642929952479399560889608040418967837997821460179646942689051055270548099239796185450763543623464333082731859998379928918)],
      .solve (.binary 0) [(6173,2301),(2063,7445139934)],
      .solve (.binary 1) [(6173,2424),(619,1366795960068259288122599477)],
      .solve (.binary 0) [(6173,2793),(151,91850400868571656097247331822855520724952912216566708459881915264408417370290478653898307)],
      .solve (.binary 4) [(6173,4355),(43,10524006175909256199586053818205205241145994450359787391422048976934690769799383808722407210219925539746775479703907864543175131699016465220726553876396768646929820786303231364626815120732668279477035202076256919368738298080116256106240)]] (by decide +kernel)
  have b6193 : Scope 6193 6201 :=
    certify 6193 [
      .solve (.binary 0) [(6173,1912),(563,1459692384726821746165013214959)],
      .solve (.binary 1) [(6173,564),(163,550090792191277092594541013622141199083166346615569750627905004108780118772595290206)],
      .solve (.binary 0) [(6173,5180),(59,751933418656026880479394106653297401837509550651134829576929602873038103771254845669822864878754910630622660854820537457372745100406064542470945033663142533041132527869570877083562141694)],
      .solve (.binary 2) [(6173,4390),(1549,115847531309)],
      .power 6197 0,
      .solve (.binary 1) [(6197,2582)],
      .power 6199 0,
      .solve (.binary 3) [(6199,3616)]] (by decide +kernel)
  have b6201 : Scope 6201 6209 :=
    certify 6201 [
      .solve (.binary 0) [(6199,5219),(53,424086842957311334207113915696567964998356697585236934107641284857946317933135069313583493975608108893954985123505967875986942449370485189351695739626756958808220711538502531906677796587623190241899164)],
      .solve (.binary 1) [(6199,4644),(443,4257402678382754478972284917974468929)],
      .power 6203 0,
      .solve (.binary 2) [(6203,5686)],
      .solve (.binary 0) [(6203,5851),(73,57963428388070485518079658257420269920970559734784836345680707934753209121172461423485841582400515857701163703368792264846364803116564368568743929753656878928)],
      .solve (.binary 1) [(6203,3299),(107,4966662245950787474869790934147373399489574076538138172999142477931285934238201699155811749070381250719799897456841348)],
      .solve (.binary 0) [(6203,399),(2069,975658)],
      .solve (.binary 6) [(6203,2056)]] (by decide +kernel)
  have b6209 : Scope 6209 6217 :=
    certify 6209 [
      .solve (.binary 0) [(6203,863),(887,125458056433459186939)],
      .solve (.binary 1) [(6203,4277),(887,181128961965338396637)],
      .power 6211 0,
      .solve (.binary 2) [(6211,3623)],
      .solve (.binary 0) [(6211,3709),(109,73576036019480994343691427758620451009412146595686763413633824986260372763750310376422326958453107248280650461718329)],
      .solve (.binary 1) [(6211,593),(239,31374935521987444091585372374145634628804221753004049301194720)],
      .solve (.binary 0) [(6211,458),(113,16310954165629878867718156901963852370556857935234541086832585933296501814008535533015428733553414065253977339175)],
      .solve (.binary 3) [(6211,3160)]] (by decide +kernel)
  have b6217 : Scope 6217 6225 :=
    certify 6217 [
      .power 6217 0,
      .solve (.binary 1) [(6217,518)],
      .solve (.binary 0) [(6217,712),(691,768001290129435227771310)],
      .solve (.binary 2) [(6217,6004)],
      .power 6221 0,
      .solve (.binary 1) [(6221,2592)],
      .solve (.binary 0) [(6221,4636),(127,10676593444115468887966385124078214421326887261915392562235294292997256587814658116299694136731627695885)],
      .solve (.binary 4) [(6221,3124)]] (by decide +kernel)
  have b6225 : Scope 6225 6233 :=
    certify 6225 [
      .solve (.binary 0) [(6221,5545),(83,647320536324684416444232420394339464488964388663715051423024307518917301048015757621842406703381611113237536381004682141324950720785495000262225)],
      .solve (.binary 1) [(6221,3088),(283,334528908408590454551892088521901735149297806144268543)],
      .solve (.binary 0) [(6221,3968),(479,51146191177911741259284391177207951)],
      .solve (.binary 2) [(6221,2407),(173,295197596375164982770862934318252109612282428671913351313835411845908354219099100)],
      .power 6229 0,
      .solve (.binary 1) [(6229,519)],
      .solve (.binary 0) [(6229,2276),(67,56461001717616523595468675334364178580859648419109233857656612908595350809974008760332259874678950305856997017961230259032061330838275361060113567891946842137986158400582)],
      .solve (.binary 3) [(6229,718)]] (by decide +kernel)
  have b6233 : Scope 6233 6241 :=
    certify 6233 [
      .solve (.binary 0) [(6229,1598),(271,55111873753730696099149639072211327111379683172785555377)],
      .solve (.binary 1) [(6229,5084),(1039,1112886187055918600)],
      .solve (.binary 0) [(6229,5543),(43,383307186370175997020386571602292988063818277491305762709082201847923944084677920937122485846519760879408579486525820271127113104217900839853021280231657835616292596649512229563100535958350843988944960271465755494215938684463489620603624)],
      .solve (.binary 2) [(6229,3671),(1559,4957708638376)],
      .solve (.one 127) [(6229,5120),(1559,65557483782)],
      .solve (.binary 1) [(6229,1505),(3119,3554295)],
      .solve (.binary 0) [(6229,5191),(367,20863625781968984098837111875788580032168127)],
      .solve (.binary 5) [(6229,4833)]] (by decide +kernel)
  have b6241 : Scope 6241 6249 :=
    certify 6241 [
      .power 79 1,
      .solve (.binary 1) [(6229,5006),(3121,1862751)],
      .solve (.binary 0) [(6229,1328),(2081,1046092718)],
      .solve (.binary 2) [(6229,5077),(223,137209279911410948472567047773670624373106376806063923808396414262)],
      .solve (.binary 0) [(6229,4084),(1249,1528124630019545)],
      .solve (.binary 1) [(6229,1943),(347,4079850800537866114976409839533545977111961283)],
      .power 6247 0,
      .solve (.binary 3) [(6247,3644)]] (by decide +kernel)
  have b6249 : Scope 6249 6251 :=
    certify 6249 [
      .solve (.binary 0) [(6247,5037),(2083,1484437499)],
      .solve (.binary 1) [(6247,1694),(5,10)]] (by decide +kernel)
  exact (append (append (append (append (append b6001 b6009) (append b6017 b6025)) (append (append b6033 b6041) (append b6049 b6057))) (append (append (append b6065 b6073) (append b6081 b6089)) (append (append b6097 b6105) (append b6113 b6121)))) (append (append (append (append b6129 b6137) (append b6145 b6153)) (append (append b6161 b6169) (append b6177 b6185))) (append (append (append b6193 b6201) (append b6209 b6217)) (append (append b6225 b6233) (append b6241 b6249)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block6251 : Scope 6251 6501 := by
  have b6251 : Scope 6251 6259 :=
    certify 6251 [
      .solve (.binary 0) [(6247,4093),(47,1198519442328294642391629422118333819921741788901913921153649782219284889535494479706225448805711337934992119505862897816453556779530861655915857748324682498584422753260401392442969605979209504977782251898813716617754147503)],
      .solve (.binary 2) [(6247,2437),(521,104845223023795063196409398927667)],
      .solve (.binary 0) [(6247,2188),(37,4592168412782336356924354173616483100287430512683518617557927578890063004488488495365783014118999743811480986967989112271811135727118676476764860329977337938460295911009907328443754546825493355474649618410127490959657438539939136950178063921015773642009061100124713)],
      .solve (.binary 1) [(6247,1292),(59,43494187941868221517925737541670903712875306194116694671717190107490720892822076186279930045115980523535771672419235690248590663659063203970673359415492102508297286121889799441309211881037)],
      .solve (.binary 0) [(6247,3943),(139,210030548114794928370149035083276788456224369745002151702380460826161269094505848699213253551928)],
      .solve (.binary 4) [(6247,1935)],
      .power 6257 0,
      .solve (.binary 1) [(6257,2607)]] (by decide +kernel)
  have b6259 : Scope 6259 6267 :=
    certify 6259 [
      .solve (.binary 0) [(6257,4770),(569,408720816453791672105332991182)],
      .solve (.binary 2) [(6257,5744)],
      .solve (.binary 0) [(6257,1030),(2087,5148358351)],
      .solve (.binary 1) [(6257,497),(31,9431729833960680864901734004655313795459327617918501548925857471201633785837336681341007270003145116194174074928075887168148666416474012901781112839759705302045181019175331693073415858133464619941453100403904090131326955047617354664628593002739659045265759021374507844462178189763453323608546527433865)],
      .power 6263 0,
      .solve (.binary 3) [(6263,5741)],
      .solve (.binary 0) [(6263,531),(179,5280960452712588467647360873996189007328802006351774784441345659017856925416825)],
      .solve (.binary 1) [(6263,2477),(241,73862703623769128471253529076127315727615309588006083857100559)]] (by decide +kernel)
  have b6267 : Scope 6267 6275 :=
    certify 6267 [
      .solve (.binary 0) [(6263,4581),(2089,8437130005)],
      .solve (.binary 2) [(6263,2355),(1567,2831313871649)],
      .power 6269 0,
      .solve (.binary 1) [(6269,2612)],
      .power 6271 0,
      .solve (.binary 7) [(6271,3658)],
      .solve (.binary 0) [(6271,4829),(41,2641799309640588088350908133188371968056105779585246103273131881617614323864453604463980019862290279816494000230882574521057073021369989552769897004722239407024563351993470129087027740520559429544285706479425528566577973662517703465881223104683678)],
      .solve (.binary 1) [(6271,5973),(3137,2641123)]] (by decide +kernel)
  have b6275 : Scope 6275 6283 :=
    certify 6275 [
      .solve (.binary 0) [(6271,2309),(251,247028040427765011825467476997426214962908688274720836912371)],
      .solve (.binary 2) [(6271,5886),(523,260475070282030453486365766532406)],
      .power 6277 0,
      .solve (.binary 1) [(6277,523)],
      .solve (.one 281) [(6277,1839),(43,20904142757233162328020733813349656060599807076303273618399704319831963775100255146318273202034519183859958546612677870379240631247207580023292219179397875416117883831570506037883900116329576822979930107088895461138412516421185186935941741)],
      .solve (.binary 3) [(6277,940)],
      .solve (.binary 0) [(6277,6148),(571,797134776730752550430089220055)],
      .solve (.binary 1) [(6277,542),(349,5383834894878993605405182931557948394361708508)]] (by decide +kernel)
  have b6283 : Scope 6283 6291 :=
    certify 6283 [
      .solve (.binary 0) [(6277,3964),(103,253338933473966677479373911764540375885120271282284189377742356303959226281583744261693758755948433862040885378932166844687)],
      .solve (.binary 2) [(6277,154),(1571,1858888936945)],
      .solve (.binary 0) [(6277,5870),(419,285117198782750525909313465715712451381)],
      .solve (.binary 1) [(6277,395),(449,3474305486321439902810277404341684676)],
      .power 6287 0,
      .solve (.binary 4) [(6287,5763)],
      .solve (.binary 0) [(6287,6053),(331,271326593205293221126018636422103449280802153953)],
      .solve (.binary 1) [(6287,1918),(17,162833351001217302084364128661631065043256131216251847700298815867917998491329559242162475502800207610885120609019261003908628724913826841738320621700384999003813548982102686346039116333512567801082423300677255124338209993685462930126663257744863392578661317485108958804430207917840654671170953422639192451288540704630860912603562554840331489993330849474065554121151573666141158255896531069163258452793313220516924153525994799428913140409574503796655432355)]] (by decide +kernel)
  have b6291 : Scope 6291 6299 :=
    certify 6291 [
      .solve (.binary 0) [(6287,73),(233,4941754808192328468612981426355347050376125410704228858310942389)],
      .solve (.binary 2) [(6287,2433),(11,129344971724566480469033952574755313484809380780207122)],
      .solve (.binary 0) [(6287,3707),(31,108056125498526111250153705508822646552506087628005887623545155346840994047549575357398573914277909481158104079833482860437225170758588336005630053805446160137814213643275989487627506464743276606062673594420250267297498777166642357480665800325299206997414533785964299956219861954670623699408211634966506)],
      .solve (.binary 1) [(6287,2120),(1049,1167841968698376957)],
      .solve (.binary 0) [(6287,2843),(1259,1449980907664854)],
      .solve (.binary 3) [(6287,2664),(787,44567761840087022657853)],
      .solve (.binary 0) [(6287,3415),(2099,214187572)],
      .solve (.binary 1) [(6287,4212),(67,1779947607761475140504739912303389895535070872161210743384917614242996176137440535029286801520616884920169398912571920831515537620040410092680716815241981686591382284369500)]] (by decide +kernel)
  have b6299 : Scope 6299 6307 :=
    certify 6299 [
      .power 6299 0,
      .solve (.binary 2) [(6299,5774)],
      .power 6301 0,
      .solve (.binary 1) [(6301,525)],
      .solve (.binary 0) [(6301,5324),(191,823180847498013663598746632705423686134249851950895341775148624109491265339)],
      .solve (.binary 5) [(6301,1490)],
      .solve (.binary 0) [(6301,4446),(97,185069284250307248835171501782112144094467239665647327231582449904668265677735201594943728740443965929916515317777965707963720453)],
      .solve (.binary 1) [(6301,4690),(1051,229730943061244533)]] (by decide +kernel)
  have b6307 : Scope 6307 6315 :=
    certify 6307 [
      .solve (.binary 0) [(6301,913),(53,6047558005118243647159565566637791296363724623989889835803757791362100537922799830709726268568947621763189784249162169223109565583108161725981547842848704287305627643213352704276087014780913433763319439751)],
      .solve (.binary 2) [(6301,1048),(83,19614839743552738904635550643377683138244968539032254494707196873748684248712193950291452877122473292449140891453526319115601278018299894447894612)],
      .solve (.binary 0) [(6301,3941),(701,5800774345944917430017242)],
      .solve (.binary 1) [(6301,1590),(631,9827255979058809462239821629)],
      .power 6311 0,
      .solve (.binary 3) [(6311,5785)],
      .solve (.binary 0) [(6311,917),(107,349227308200110975030181085612037871304735850530970110574675533365452205939182995963625513664627581174755134966719382146)],
      .solve (.binary 1) [(6311,3672),(41,148218845477729814479400145147958817415401188109447530840292184406927428801499556571568602915340594482456023748687512397316352282221358098668881782622542922037498947879780193385240570189084627257012459636102828243176030804991908190370607541689041304)]] (by decide +kernel)
  have b6315 : Scope 6315 6323 :=
    certify 6315 [
      .solve (.binary 0) [(6311,522),(421,481275371618308012446478037717267158518)],
      .solve (.binary 2) [(6311,42),(1579,4200946880680)],
      .power 6317 0,
      .solve (.binary 1) [(6317,2632)],
      .solve (.binary 0) [(6317,5498),(89,1948988954506802895964987131687477472228286537857588761661952759754517355873377115887486694790493991852590934176556347370663308590702275302)],
      .solve (.binary 4) [(6317,6003)],
      .solve (.binary 0) [(6317,2072),(43,612300721210622940919514589356978965084093406989713254691263094441109960462618995841672885642335929472702801076264423376425803523292262213325634092470489074588876438608214467846859009291948840263463512056967387305125108827378736662323598851)],
      .solve (.binary 1) [(6317,2308),(109,6660494425814016720494639968385906784472482543378325661456776149130174025567790592351193799232260373140226037315141499)]] (by decide +kernel)
  have b6323 : Scope 6323 6331 :=
    certify 6323 [
      .power 6323 0,
      .solve (.binary 2) [(6323,5796)],
      .solve (.binary 0) [(6323,184),(11,28732359067285038865154238635917557061344863590807649586038776243239845898495400293076005367009991375589289893119795863389995965441438393578328854272044317819189395824818708083192603433043658399981359126485629534264033619399689965587590996451591404003501156901392860905265759125504143271170364628440935120413394988210224447762745707499575530471122435163902270334720146553922331920499127336692516695838947394328363251816965214209547878014317038572813999093016207491826160872103731430268742558323294183648816014073509186725259667716944976777664737811657704688234281523659095828377068821516452758462644)],
      .solve (.binary 1) [(6323,313),(3163,8866049)],
      .solve (.binary 0) [(6323,5859),(37,14144760377807671910057873370442017603956856174209144425449415895404978779942743330535791792389468048299134778683375241139939691880424983998281010584322240745683774533420309182700294870840817656489886853525382869701699834954127604753210902413158322731526975958354766555)],
      .solve (.binary 3) [(6323,966)],
      .power 6329 0,
      .solve (.binary 1) [(6329,2637)]] (by decide +kernel)
  have b6331 : Scope 6331 6339 :=
    certify 6331 [
      .solve (.binary 0) [(6329,2789),(487,83603086003084219500986744323275060)],
      .solve (.binary 2) [(6329,2148)],
      .solve (.binary 0) [(6329,245),(2111,2548423403)],
      .solve (.binary 1) [(6329,5654),(3167,951648)],
      .solve (.binary 0) [(6329,3628),(181,870149388377448595645250770954558149551667332085272915030341441865833970884396)],
      .solve (.binary 6) [(6329,3930)],
      .power 6337 0,
      .solve (.binary 1) [(6337,528)]] (by decide +kernel)
  have b6339 : Scope 6339 6347 :=
    certify 6339 [
      .solve (.binary 0) [(6337,3943),(2113,6738918713)],
      .solve (.binary 2) [(6337,80)],
      .solve (.binary 0) [(6337,2729),(373,39707802478323584530239611804992948020927399)],
      .solve (.binary 1) [(6337,6126),(151,25848361938213756118911473505694598546781751317610059426879941448030276333714126869765191017)],
      .power 6343 0,
      .solve (.binary 3) [(6343,3700)],
      .solve (.binary 0) [(6343,2473),(47,1266209736049357891977139271774447946320514735467576261440611223790365136019604560934394030854755186481380259754716565136966980153867861992908730177619762181739338814666249790983986932078132995448394135357802108093837552806316)],
      .solve (.binary 1) [(6343,5269),(167,791950222196274810554068095295337782291078936981649838964444553315393125736618622255)]] (by decide +kernel)
  have b6347 : Scope 6347 6355 :=
    certify 6347 [
      .solve (.binary 0) [(6343,2427),(577,1786809427840704576178480142473)],
      .solve (.binary 2) [(6343,3286),(577,1738144411258460986850984640834)],
      .solve (.binary 0) [(6343,3154),(907,403282716522258221910)],
      .solve (.binary 1) [(6343,5981),(127,1339624540811862072495314209675968382936634770155527461165707540368568477393575912523399748220561551756817)],
      .solve (.binary 0) [(6343,121),(73,1056095929806939659726682274248701129663604650242791930023696710012918565745224591687974276295435451175364249534228091666596594976005851135555515493332154514311469)],
      .solve (.binary 4) [(6343,2731)],
      .power 6353 0,
      .solve (.binary 1) [(6353,2647)]] (by decide +kernel)
  have b6355 : Scope 6355 6363 :=
    certify 6355 [
      .solve (.binary 0) [(6353,4280),(41,934918871474911137596286441579175012380977306762559467558604926820128004050044816013860378804326867302530137833916245107839374323514686709940690365475424552230612305542912174547947692450182227711603466659997539430141264367794152491469252586113520443)],
      .solve (.binary 2) [(6353,3881)],
      .solve (.binary 0) [(6353,5933),(163,91613474124027309717189185110437869156662993119577388491419697124444311121718573406447)],
      .solve (.binary 1) [(6353,4227),(17,985734532622187570173827526)],
      .power 6359 0,
      .solve (.binary 3) [(6359,5829)],
      .power 6361 0,
      .solve (.binary 1) [(6361,530)]] (by decide +kernel)
  have b6363 : Scope 6363 6371 :=
    certify 6363 [
      .solve (.binary 0) [(6361,1182),(101,852477659014405100485008121210265471846595480744857404903911807796534741012061684040042075631054332656171961452679537858194776)],
      .solve (.binary 2) [(6361,3890)],
      .solve (.binary 0) [(6361,848),(67,297963086615520119431792076942838536722752571546860057961154315035983343935580598007669423104924321970466380594650245485236031719441744908220665051840619300003466467698738398)],
      .solve (.binary 1) [(6361,16),(1061,163003521949440957)],
      .power 6367 0,
      .solve (.binary 5) [(6367,3714)],
      .solve (.binary 0) [(6367,3496),(193,136407064016067724184531176882966934158254337773364594586816179048996171480)],
      .solve (.binary 1) [(6367,1337),(193,2230849900815093059453991706421015808014224912845143209832895691803587578758)]] (by decide +kernel)
  have b6371 : Scope 6371 6379 :=
    certify 6371 [
      .solve (.binary 0) [(6367,1976),(277,33306764531062657956928499070247743623604257402348328907)],
      .solve (.binary 2) [(6367,3290),(59,21196457551590059074545928933557865459095966378130621226597070321730062299047253860782030362292065594634762047419613714868938535216652301709071335261508602025859683034153154627353013342607742)],
      .power 6373 0,
      .solve (.binary 1) [(6373,531)],
      .solve (.binary 0) [(6373,4963),(5,88931556095487439334774108896490629)],
      .solve (.binary 3) [(6373,1649)],
      .solve (.binary 0) [(6373,1615),(911,215709287725334996827)],
      .solve (.binary 1) [(6373,5608),(1063,1149106314222456826)]] (by decide +kernel)
  have b6379 : Scope 6379 6387 :=
    certify 6379 [
      .power 6379 0,
      .solve (.binary 2) [(6379,3721)],
      .solve (.binary 0) [(6379,3977),(709,13383592137254494837139716)],
      .solve (.binary 1) [(6379,1421),(3191,5424212)],
      .solve (.binary 0) [(6379,6347),(491,27125878977547109883369410007805368)],
      .solve (.binary 4) [(6379,836)],
      .solve (.binary 0) [(6379,1870),(1277,542364435082533)],
      .solve (.binary 1) [(6379,5154),(103,6068351197167108786052336425350495051376223619114769367881703509790836499887613837108170260839097450643211727666134763154655)]] (by decide +kernel)
  have b6387 : Scope 6387 6395 :=
    certify 6387 [
      .solve (.binary 0) [(6379,4024),(2129,8529575176)],
      .solve (.binary 2) [(6379,3737),(1597,164214890708)],
      .power 6389 0,
      .solve (.binary 1) [(6389,2662)],
      .solve (.binary 0) [(6389,5331),(83,3539199345032342019749458050870321087987679105955819832740646392436484221873582354641530263877377497823565055537449315880696226586706770591660215082)],
      .solve (.binary 3) [(6389,6019)],
      .solve (.binary 0) [(6389,6259),(2131,5339836039)],
      .solve (.binary 1) [(6389,1898),(139,117084727502995301252085788785903475318808349272201329943879415103738248053972511556267487228901326)]] (by decide +kernel)
  have b6395 : Scope 6395 6403 :=
    certify 6395 [
      .solve (.binary 0) [(6389,1620),(1279,2263597062270145)],
      .solve (.binary 2) [(6389,55),(41,124577939624031909040477198747300084435774606634881915147582046374099477209503523718932143610871540720949767193790492048032163751494714796976121232278077188826922601727348081007885132507678222031625421641371442979034136212209313516626195894735660946346)],
      .power 6397 0,
      .solve (.binary 1) [(6397,533)],
      .solve (.binary 0) [(6397,5394),(79,5002069073400689769665951970971786399395445247491407330918270427318141898207447511208905629241561881838143378681522909563679864377318957491651096749078582)],
      .solve (.binary 8) [(6397,5537)],
      .solve (.binary 0) [(6397,5100),(173,61463866344100605232616490939684408027733854576879434659345018067664696870668702669)],
      .solve (.binary 1) [(6397,551),(97,60759669629254718309885536123542625607096116472427458117675792601805080198030936342539716898512229152641956789143318238930419336309)]] (by decide +kernel)
  have b6403 : Scope 6403 6411 :=
    certify 6403 [
      .solve (.binary 0) [(6397,798),(337,600318226940884267665707906483713654573056909573)],
      .solve (.binary 2) [(6397,1644),(1601,1893369311723)],
      .solve (.binary 0) [(6397,5307),(61,3779138670849433126520901806982136427978769430418136203109284171061771185728074021522476066269149246481999406619527416418671128608031091597998366158350077952710007525304746049039855015846)],
      .solve (.binary 1) [(6397,2321),(3203,4328649)],
      .solve (.binary 0) [(6397,2320),(149,2459145444424615445167304893617568796265320759811257057319559367217405418767133419393336920894)],
      .solve (.binary 3) [(6397,3432),(89,191316195166660431331857192706086943045938421179403010044049656537852677855417689099081081908944481821502281905039392299675068067436269404897)],
      .solve (.binary 0) [(6397,2084),(29,5340417844360975989815394272271931425273476385262185337035190352039211361213820638328322674478970431402124460142109702482192409885390732698920747820185986214790352919036883415155449645128903003159840092493811278871250946971996777180101816322017459192314228936856146450518082386062672087541631028010458108753049216216431630)],
      .solve (.binary 1) [(6397,2288),(641,1027399296468325775235581884)]] (by decide +kernel)
  have b6411 : Scope 6411 6419 :=
    certify 6411 [
      .solve (.binary 0) [(6397,113),(2137,681881739)],
      .solve (.binary 2) [(6397,2311),(229,980651780689372646308860886852436661216816017742694506307352079980)],
      .solve (.binary 0) [(6397,3471),(53,15556216430650317657252190093589908792765381072414866525755077999777422852372021355137118301060414371975858237041698191899709248310793026890121918881442018089827966295262195243255103805657776737687815926503902)],
      .solve (.binary 1) [(6397,299),(1069,822155973770690614)],
      .solve (.binary 0) [(6397,3937),(1283,1171485995673571)],
      .solve (.binary 4) [(6397,4883),(401,68143016076207689121631055010272209827044)],
      .solve (.binary 0) [(6397,2373),(31,365537225448864776611289696298704682722793771828582842005674009935804726798554627228739123485094091037613077949951466713909596662275038849523743050060357171654559542443171765434776702508470781246382141320013650017954761847300456009149298891773081447046140487005397218342389473249850505692143997935773166502866)],
      .solve (.binary 1) [(6397,5285),(3209,6705965)]] (by decide +kernel)
  have b6419 : Scope 6419 6427 :=
    certify 6419 [
      .solve (.binary 0) [(6397,499),(131,9520496974298669190945362403544038163108360432669015278809966069581812795940842820462283030100769976109)],
      .solve (.binary 2) [(6397,4780),(107,6498664691723687933242926148398656371185917958853238530687331026704587229665653288999700390247066513508007778943587331864)],
      .power 6421 0,
      .solve (.binary 1) [(6421,535)],
      .solve (.binary 0) [(6421,3837),(2141,3058251322)],
      .solve (.binary 3) [(6421,3995)],
      .solve (.binary 0) [(6421,4120),(257,1108687261005582104520485658235346601546014156196465227781641)],
      .solve (.binary 1) [(6421,3366),(17,68450617239250891720000169653966881784168502250498351157802706427201986792483190979812390134941798641002993520093428910553719378678245663239671662043216214539784795132110822304273698966800059512710753174671816886119721119659440835843468541601930083841434037294605344335601626381685038125314176000035204378027266164473358155253442189776407467483286802097050039261885214078600436026620655855115470107382374355947148565593032042969355063379344619128546134195769947137)]] (by decide +kernel)
  have b6427 : Scope 6427 6435 :=
    certify 6427 [
      .power 6427 0,
      .solve (.binary 2) [(6427,3749)],
      .solve (.binary 0) [(6427,5352),(2143,2096365257)],
      .solve (.binary 1) [(6427,795),(643,1462676743571652434510882887)],
      .solve (.binary 0) [(6427,5956),(109,355588839973888408757684768190075581393547630456100322449589050082851519258905911425613423454094966607719941639590816929)],
      .solve (.binary 5) [(6427,5099)],
      .solve (.binary 0) [(6427,5082),(919,66350244906423619050)],
      .solve (.binary 1) [(6427,4842),(3217,1884737)]] (by decide +kernel)
  have b6435 : Scope 6435 6443 :=
    certify 6435 [
      .solve (.binary 0) [(6427,4495),(13,155276604853450375697821756068839565251892481382686449400886136352496404623610234309499490165786422139528335442890407270731079559925137604332460068492450877140506983181966264616894621365084950786484569559855194984807576510236731969060194280160993328261870461759440033064840800321665031720021618073202012789679591491550673530350829925653733422002144342344245257853817072796713064615703637194148371498127039823133944770506726725868572485953803173841227033934483066677365266912277093133279659695623301522887612038811279994270990061638137555820533327953297)],
      .solve (.binary 2) [(6427,3642),(1609,2541568178629)],
      .solve (.binary 0) [(6427,4054),(157,97869671545514112315437599866220898851840880657748115798081339199845757156525852253721210)],
      .solve (.binary 1) [(6427,1288),(37,358237271691907182569032740631680792915738938967294052859181899942052196781558800488794903725578591300667721054012052266493341541284412065894855045227349365755280495971820247067210920751919071163698181272333552214373079305114832048521507489892743658312545474889037057276884)],
      .solve (.binary 0) [(6427,3424),(137,10283726985996391720079334946279534924889324145081911917717593245499709926615426605080857562027730581)],
      .solve (.binary 3) [(6427,4984),(137,19926358625211580631628627392789355871612605617576453662580287076367660127503392509183279585303969353)],
      .solve (.binary 0) [(6427,2327),(113,805562986155711798377820812951628770143394396061041501535471450443883524649856513560981631978894361735056442596469855)],
      .solve (.binary 1) [(6427,5973),(3221,9554226)]] (by decide +kernel)
  have b6443 : Scope 6443 6451 :=
    certify 6443 [
      .solve (.binary 0) [(6427,5953),(379,28720713667222386934920087052517168456152583)],
      .solve (.binary 2) [(6427,4271),(179,1072001500493852776269707928641560835798093105182823832063787903560129030748386772)],
      .solve (.binary 0) [(6427,491),(1289,1299883619070279)],
      .solve (.binary 1) [(6427,6044),(293,1042570712949249386705218647569463160779096250456493718)],
      .solve (.binary 0) [(6427,4325),(307,5165073410118479372586366842023533208809610609059089)],
      .solve (.binary 4) [(6427,3423),(31,7726127712834203690383867139063243448432146862256180203480189404433891262968811003846460048450793032446586459223827537629996723516085054387412167293431288214444742056139837523271593845562223643429628177794683586227602830856935581747919488078729913126853160210655245915084173334843950989878566576697563776479824)],
      .power 6449 0,
      .solve (.binary 1) [(6449,2687)]] (by decide +kernel)
  have b6451 : Scope 6451 6459 :=
    certify 6451 [
      .power 6451 0,
      .solve (.binary 2) [(6451,3763)],
      .solve (.binary 0) [(6451,593),(239,5440153711025952119022222393922557807233635069428764985764105789)],
      .solve (.binary 1) [(6451,1498),(461,18268073220674341643265615304386976931)],
      .solve (.binary 0) [(6451,6188),(1291,148725744768902)],
      .solve (.binary 3) [(6451,224)],
      .solve (.binary 0) [(6451,4159),(587,2517291789432203088347822359525)],
      .solve (.binary 1) [(6451,1119),(3229,2584549)]] (by decide +kernel)
  have b6459 : Scope 6459 6467 :=
    certify 6459 [
      .solve (.binary 0) [(6451,6237),(2153,6920458514)],
      .solve (.binary 2) [(6451,5616),(2153,6389406749)],
      .solve (.binary 0) [(6451,1521),(71,2572843766555600192950789666781030334810727038676421581680328430712264487806941546248268344732833499613006433481383459499704712945618192688294470654061328501291791501480)],
      .solve (.binary 1) [(6451,721),(359,2841081452058300097346351596880320795974166491)],
      .solve (.binary 0) [(6451,3324),(281,201392114508213336734407254229920571867479754370302254683)],
      .solve (.binary 6) [(6451,1526)],
      .solve (.binary 0) [(6451,4796),(431,638517171583272582267465192961493395183)],
      .solve (.binary 1) [(6451,502),(61,1440796618261346379486092915904677336241512214301321611567709711069018167306614675588433753152785033495826684580296377601106503758549002269802227749051223908225296438240846864135511101020719)]] (by decide +kernel)
  have b6467 : Scope 6467 6475 :=
    certify 6467 [
      .solve (.binary 0) [(6451,5974),(223,29909257302872386386195672654573731797536969544494652387694310915885)],
      .solve (.binary 2) [(6451,5462),(223,95889673339499215403556809448305276437403898751441415299104478699963)],
      .power 6469 0,
      .solve (.binary 1) [(6469,539)],
      .solve (.binary 0) [(6469,4418),(719,5161372991998566437114864)],
      .solve (.binary 3) [(6469,797)],
      .power 6473 0,
      .solve (.binary 1) [(6473,2697)]] (by decide +kernel)
  have b6475 : Scope 6475 6483 :=
    certify 6475 [
      .solve (.binary 0) [(6473,6383),(37,26509558105199435832775354252234363517979090211115951408171971365831890085253018355752041604067653789379868795526273277249978083312679823762160422696959463071175209353812738459473454158023743638392882722421780008224534453663833985933580439520848840244197456686690241149734552)],
      .solve (.binary 2) [(6473,5783)],
      .solve (.binary 0) [(6473,3135),(127,151372562589788965413299307645368988734863534047847502429324481281794363751630152462795245870975669333040535)],
      .solve (.binary 1) [(6473,3287),(79,302231913948210555553314232377490784051605344769071371548314156525264743021832074550255252875805374651278915507789211458563382037592509184120425158886928583)],
      .solve (.binary 0) [(6473,3104),(31,143705975457920816905342648629321250523978624830444734100839157457137551883243309800854670378384014012906180358179394219808066204449171807703472486305938054044441109919272606530096104970624645942964209721320220381971081960348575977303511528659288640607116694335780375306427495752089398655985445854659585067793704)],
      .solve (.binary 4) [(6473,5363)],
      .power 6481 0,
      .solve (.binary 1) [(6481,540)]] (by decide +kernel)
  have b6483 : Scope 6483 6491 :=
    certify 6483 [
      .solve (.binary 0) [(6481,5829),(2161,9599186032)],
      .solve (.binary 2) [(6481,5081)],
      .solve (.binary 0) [(6481,1901),(1297,273764200816647)],
      .solve (.binary 1) [(6481,5588),(47,549748899780837662114741491655200311543663754678706950039717209859494721987552395082227376516363677118538489805136701323816171222788820961175477775501744137288576785516852123481368543179905882728762778026348708719247274997812309933)],
      .solve (.binary 0) [(6481,5411),(499,78633647790568125736233301611650322)],
      .solve (.binary 3) [(6481,3777)],
      .solve (.binary 0) [(6481,2730),(103,1187576329285603189429707430613934212917497070603349378683160180147729547578757852047534900957862687436375013655913614544493332)],
      .solve (.binary 1) [(6481,2996),(59,358383648151555693101258410428901085760925104203111009346788878498658113294448120885382668522234413951998885226711870346300110835987064179672185431714397949060487029322354172041651366066953041354)]] (by decide +kernel)
  have b6491 : Scope 6491 6499 :=
    certify 6491 [
      .power 6491 0,
      .solve (.binary 2) [(6491,5950)],
      .solve (.binary 0) [(6491,2838),(151,727157210721023245243693736157020464524812643663275702514011966377562298843400475759333543308)],
      .solve (.binary 1) [(6491,5084),(191,167534788497791415078641683432879331220099151567213866207171528439464033231476)],
      .solve (.binary 0) [(6491,4670),(433,17272130848947463150910660576177611756)],
      .solve (.binary 5) [(6491,5171)],
      .solve (.binary 0) [(6491,689),(89,454057103195540757027607737355779678162360519599116477084317893420726370763388405267801906967588046122510990734561004572956343455953688553741)],
      .solve (.binary 1) [(6491,3383),(19,98646963440239355289748)]] (by decide +kernel)
  have b6499 : Scope 6499 6501 :=
    certify 6499 [
      .solve (.binary 0) [(6491,3573),(97,1875264349011997896927830864903883757354158999281784961185229666964238106678981560587969928917434927794961515778582372886554336619264)],
      .solve (.binary 2) [(6491,267),(13,21619918667194618838492926729745273477208380944010076466648606866715140039318568298966614160237948501483277052438561216043474353868264341283743851541935888896554588603276221023719400267103584624015057090677570367003996971292483975738203529619115619241600768219504219610818754994859831768294028852408007165209196238474053974992480961832258887626186481572839822631197297826629878189482128952631803248298692382529339442293159912815064211319003947646536703792014065308752152943401761254186190055482291368125171404764648122134563783806493666798070112568856499560)]] (by decide +kernel)
  exact (append (append (append (append (append b6251 b6259) (append b6267 b6275)) (append (append b6283 b6291) (append b6299 b6307))) (append (append (append b6315 b6323) (append b6331 b6339)) (append (append b6347 b6355) (append b6363 b6371)))) (append (append (append (append b6379 b6387) (append b6395 b6403)) (append (append b6411 b6419) (append b6427 b6435))) (append (append (append b6443 b6451) (append b6459 b6467)) (append (append b6475 b6483) (append b6491 b6499)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block6501 : Scope 6501 6751 := by
  have b6501 : Scope 6501 6509 :=
    certify 6501 [
      .solve (.binary 0) [(6491,4203),(197,1010202422277632055114447547748719539409730890052101377949185635612127373842)],
      .solve (.binary 1) [(6491,1528),(3251,1635143)],
      .solve (.binary 0) [(6491,2592),(929,500156711247867305146)],
      .solve (.binary 3) [(6491,1962),(271,11618594627218903957226571250882807181397103749039416944894)],
      .solve (.binary 0) [(6491,1076),(1301,873177368220231)],
      .solve (.binary 1) [(6491,2221),(3253,3223413)],
      .solve (.binary 0) [(6491,4611),(241,871086298534987787747478452140995093436186986076182423233039997)],
      .solve (.binary 2) [(6491,4622),(1627,2955307554434)]] (by decide +kernel)
  have b6509 : Scope 6509 6517 :=
    certify 6509 [
      .solve (.binary 0) [(6491,4663),(283,68392354517625005897428303043970214154974417431115650544)],
      .solve (.binary 1) [(6491,5093),(31,14849617463978961085244494249857497492973433925064746407753919858007392598134618470114486602581819200022004209239551107366720312853915839330898201890143454521516229669366113656173563885192865025047048126942598725444625078599993214900146965111337219315551627418755569658866061651891139437964555262699943522727161211)],
      .solve (.binary 0) [(6491,3526),(383,22540569626074388137830029462841986429567803)],
      .solve (.binary 4) [(6491,5639),(37,762886172138514345846858227594385603154243650565124838583433250460877134714883318700556712216222733396169710682822801854253186771540819848221198997927270997530403400641787762092397154357683214512151226250471652927451398549480174260462402852000747993296389110656893650235416061)],
      .solve (.binary 0) [(6491,5586),(167,337927755962112266237846864247924176129312743172242839726480336027773147768868236601075)],
      .solve (.binary 1) [(6491,6094),(3257,10035481)],
      .solve (.binary 0) [(6491,6354),(1303,3105063922003368)],
      .solve (.binary 2) [(6491,2148),(181,1305818087489339993684996850454115567148199696776786919756491212218381919888032526)]] (by decide +kernel)
  have b6517 : Scope 6517 6525 :=
    certify 6517 [
      .solve (.binary 0) [(6491,270),(181,346642348350185427319076237245360059460753741688689398768016054083481633915600104),(19,1940769843422464594002757943867728686500543491959630637556428541079084166053487496811685165166591064012116684471040363593572236894525230851261818366975870008827625067920518289560395906516261813396473127834574095544599280798396297743602211988877096798748932159148239929123073562116129384974816768217226357019498039658592095396886097184594291710724922167093643885487447223292037557198041964316482057862430215962659044143437290752257289433227)],
      .solve (.binary 1) [(6491,2574),(3259,4034632)],
      .solve (.binary 0) [(6491,1194),(53,99224287506108630308194227721525107251297109519083293766561229434591280798307964494644451228805535366866913939311316235686755091331897437906283698797072977075730226859658600917090772781852704755828824044849279157)],
      .solve (.binary 3) [(6491,3790),(163,20181814025041601044889628491473634098204373633839315547735444521810746337618603843965)],
      .power 6521 0,
      .solve (.binary 1) [(6521,2717)],
      .solve (.binary 0) [(6521,1620),(593,2176289529370130024864777874458)],
      .solve (.binary 2) [(6521,5952)]] (by decide +kernel)
  have b6525 : Scope 6525 6533 :=
    certify 6525 [
      .solve (.binary 0) [(6521,2291),(29,83094869515837395245931337004668520917621497131575610020728209735530735669679111218173320603091477409472540273205214841806808897279096898936473536232575103359157156937206493361995962987500878888491875035094585558805279279059401106504937613822152155122617927024933379438213364452748215720069436699885636009970068967354908577032620)],
      .solve (.binary 1) [(6521,5889),(251,85343010145906362548143670325075969011665369409087327364551620)],
      .solve (.binary 0) [(6521,1),(107,4172142732086411529805960285974985038844026405577338151004423421265314557729208823817055195232208932308788892508807761257300)],
      .solve (.binary 7) [(6521,1755)],
      .power 6529 0,
      .solve (.binary 1) [(6529,544)],
      .solve (.binary 0) [(6529,3225),(311,17273426988671865575073556114021797717205842637963303)],
      .solve (.binary 2) [(6529,3737)]] (by decide +kernel)
  have b6533 : Scope 6533 6541 :=
    certify 6533 [
      .solve (.binary 0) [(6529,5738),(139,12872695682501643862079172716807553239710758930361759312519922942243761930646943806824775763576636886)],
      .solve (.binary 1) [(6529,5048),(11,109374012844986115925655760920369304692875201965044229044)],
      .solve (.binary 0) [(6529,4177),(1307,1986284457647294)],
      .solve (.binary 3) [(6529,1196)],
      .solve (.binary 0) [(6529,808),(2179,2379088121)],
      .solve (.binary 1) [(6529,2095),(467,9577419589641412438147390526580105688)],
      .solve (.binary 0) [(6529,5583),(503,44801508724580852109703349346442613)],
      .solve (.binary 2) [(6529,5280),(109,116277550652742404277424202698947505287457695964290889163519628770069834375082261495951354747184305329387344698871259792495)]] (by decide +kernel)
  have b6541 : Scope 6541 6549 :=
    certify 6541 [
      .solve (.binary 0) [(6529,674),(211,13747004815146891301435430454387576230175801350194824388928335818935277)],
      .solve (.binary 1) [(6529,30),(3271,5527399)],
      .solve (.binary 0) [(6529,303),(727,38414813531762423016352323)],
      .solve (.binary 4) [(6529,142)],
      .solve (.binary 0) [(6529,4618),(17,248685428974615327446775717178038196402235722523670233999690050890970220545879224245448091471193268152400763617845620499601059609709585343361815565356723515533112793264663384793578092671380665558041338091847177799919311192745124613221109965885883727454424096573760908583525033634916154632138716625524513236669084213711907181014458078599259661857794706305851720008157788380740571963789281953697152418874018066686188792220889039020142432715713321865800329225045293520987822354)],
      .solve (.binary 1) [(6529,2740),(1091,293716637937697569)],
      .power 6547 0,
      .solve (.binary 2) [(6547,3819)]] (by decide +kernel)
  have b6549 : Scope 6549 6557 :=
    certify 6549 [
      .solve (.binary 0) [(6547,276),(59,2487604145993151281526381907682960477631126388197475494751616121413353311171727402965831172314234553825763585615906999048297346990914305014883866135194380989354974623590683786383195673210298676467)],
      .solve (.binary 1) [(6547,3301),(131,840940077822110684151660290331016413559730185343333130890523303069361879747545648651731280893769815645222)],
      .power 6551 0,
      .solve (.binary 3) [(6551,6005)],
      .power 6553 0,
      .solve (.binary 1) [(6553,546)],
      .solve (.binary 0) [(6553,4943),(19,1401235826951019436869991471559220968549587980995644400245627077867277606110031206675416133081494437890992878082925284892981402727500953414685743527284800327834606911441092559270286934735378116457391559224531170893463462655160031478000050223900366835974982102380670154639734892873097390732899983584016470490170450881711217901516705699420877987488984313331219003310887277253449364377026924909420273523513378830513335181203799981801047905822298)],
      .solve (.binary 2) [(6553,740)]] (by decide +kernel)
  have b6557 : Scope 6557 6565 :=
    certify 6557 [
      .solve (.binary 0) [(6553,2740),(83,12678403029722458170508088586471733827076503107683414270430162758697359845213491650627261786982567004650491219231014148112446482934979329930870938578413)],
      .solve (.binary 1) [(6553,525),(1093,1597117370411245817)],
      .solve (.binary 0) [(6553,4420),(937,506533411897532967836)],
      .solve (.binary 5) [(6553,3113)],
      .power 3 7,
      .solve (.binary 1) [(6553,1470),(193,281792863448518762133100915959415258369476677763346330650300905262289449248442)],
      .power 6563 0,
      .solve (.binary 2) [(6563,6016)]] (by decide +kernel)
  have b6565 : Scope 6565 6573 :=
    certify 6565 [
      .solve (.binary 0) [(6563,1083),(101,1512369495583642857399577011295658461335927714883682319832463220888465081267324247582258631602996509196356764788200506004193710925)],
      .solve (.binary 1) [(6563,1462),(67,62280942524864770226674537452599880388959055456570805543430799859866579777245156511849884474446467751961169483184590186554198428001496895329053399234877159234434101320507060572953)],
      .solve (.binary 0) [(6563,6533),(199,1112799070574157896382162786367175258760251378772984255949080480914130257979)],
      .solve (.binary 3) [(6563,5009)],
      .power 6569 0,
      .solve (.binary 1) [(6569,2737)],
      .power 6571 0,
      .solve (.binary 2) [(6571,3833)]] (by decide +kernel)
  have b6573 : Scope 6573 6581 :=
    certify 6573 [
      .solve (.binary 0) [(6571,3483),(313,3185626299077662022893291126280024550642319092266661)],
      .solve (.binary 1) [(6571,1291),(173,663828804188525918107639723481716239445865673804903031496604215581307158307710041323)],
      .solve (.binary 0) [(6571,4524),(263,2300755609297083869181742948960039200532883816702895785705875)],
      .solve (.binary 4) [(6571,5271)],
      .power 6577 0,
      .solve (.binary 1) [(6577,548)],
      .solve (.binary 0) [(6577,811),(43,2906040665511182670800994465140051152084471698967754056835126996165224981341713058883930298082511328018887042159123920906818710841229519625674989637894298718547426005107997950877913026517518803074925098365145271164633595225808253677550563650955659257)],
      .solve (.binary 2) [(6577,5636)]] (by decide +kernel)
  have b6581 : Scope 6581 6589 :=
    certify 6581 [
      .power 6581 0,
      .solve (.binary 1) [(6581,2742)],
      .solve (.binary 0) [(6581,5496),(227,41358293113834224864156546019932722642681192556577698075665391699437)],
      .solve (.binary 3) [(6581,6512)],
      .solve (.binary 0) [(6581,4195),(439,3463577952920418746919889161292867254870)],
      .solve (.binary 1) [(6581,476),(89,1576032205191721967642826456361911262901553363528533291891029277297864748435121913134914564659275386828994875645505729691312086442538950341919406)],
      .solve (.binary 0) [(6581,6519),(941,344793592837436297960)],
      .solve (.binary 2) [(6581,4062),(61,4074515204578357107331491318772287717212320860948239214123117580554701224563791008034400548956056062011942049057339187858090148498025708284769277195319169753731680253927748486965447241247338242)]] (by decide +kernel)
  have b6589 : Scope 6589 6597 :=
    certify 6589 [
      .solve (.binary 0) [(6581,3898),(599,1461861881326880427491343209747)],
      .solve (.binary 1) [(6581,6553),(659,8131841166182124657111268493)],
      .solve (.binary 0) [(6581,3624),(13,3)],
      .solve (.binary 6) [(6581,1729)],
      .solve (.binary 0) [(6581,1063),(347,869817526780650000273950363244927737868674172205)],
      .solve (.binary 1) [(6581,1426),(157,73996337991400248500972067296239614260315221580908064290640194789276553087147661236018200888)],
      .solve (.binary 0) [(6581,1354),(1319,2698235069214944)],
      .solve (.binary 2) [(6581,4777),(97,1091403851124982776011997563374060346651169656163074048104376436967196123323132417912873189436078297062134955691255102970123900975337015)]] (by decide +kernel)
  have b6597 : Scope 6597 6605 :=
    certify 6597 [
      .solve (.binary 0) [(6581,6086),(733,53206552817861068603826233)],
      .solve (.binary 1) [(6581,2874),(3299,120741)],
      .power 6599 0,
      .solve (.binary 3) [(6599,6049)],
      .solve (.binary 0) [(6599,301),(41,35527696771071274545727619470860218395061848233140935604596663421118855968966584256567882854880175767844991096661901333485282470290921204674194936208851366107903630133264768904829449348279273109211241307074105281073280850736410231600173292096964032957928358518)],
      .solve (.binary 1) [(6599,4512),(3301,10383361)],
      .solve (.binary 0) [(6599,942),(71,12929412292130129770940840473490789272787959716890607911586197525595948802092566012297900574607099926425853119659156323761605524449444214063557862112692174510088201520451360)],
      .solve (.binary 2) [(6599,2313),(127,13585236395946154587969187407848196344317870539301273862059105400496482455148695230440336490459665945803393429)]] (by decide +kernel)
  have b6605 : Scope 6605 6613 :=
    certify 6605 [
      .solve (.binary 0) [(6599,2278),(1321,3310208978054890)],
      .solve (.binary 1) [(6599,6339),(367,10696133378136250046989994821836539267370593463)],
      .power 6607 0,
      .solve (.binary 4) [(6607,3854)],
      .solve (.binary 0) [(6607,4193),(2203,4055095218)],
      .solve (.binary 1) [(6607,5821),(661,7174250771208270215124031063)],
      .solve (.binary 0) [(6607,2766),(601,2273386190859846583182263163217)],
      .solve (.binary 2) [(6607,3298),(29,92118216937197840924118710073148923913801337235950714096930762905252765136761186749485303237784813221705691838297291947053648334738170196964385942913645868922457256686115625522874720818604527122429050116839936792109467098977144017032087469270170708002307673393045492995285366662526557049676683345062663671225411871734230556021952221)]] (by decide +kernel)
  have b6613 : Scope 6613 6621 :=
    certify 6613 [
      .solve (.binary 0) [(6607,2213),(389,58490424684624042338191885787792902536841107)],
      .solve (.binary 1) [(6607,4877),(3307,2898859)],
      .solve (.one 401) [(6607,1279),(3307,716618)],
      .solve (.binary 3) [(6607,1997),(827,130062634340360390047370)],
      .solve (.binary 0) [(6607,1156),(509,104834660362562327070887413039808757)],
      .solve (.binary 1) [(6607,2498),(1103,1171560460703793013)],
      .power 6619 0,
      .solve (.binary 2) [(6619,3861)]] (by decide +kernel)
  have b6621 : Scope 6621 6629 :=
    certify 6621 [
      .solve (.binary 0) [(6619,4527),(2207,3493990968)],
      .solve (.binary 1) [(6619,2283),(43,349883168959387161957410923690364236723738929021402530503984870936615232880042352832449525105459033063452043687105712955448091027716690423449209181553745892315617634392766789059513881116006738555105032829969399870192239049608040986907624778731631808368)],
      .solve (.binary 0) [(6619,141),(179,149296355140617257358864468869156441664031573384514502452103697871612829844428759072)],
      .solve (.binary 5) [(6619,6080)],
      .solve (.binary 0) [(6619,6606),(53,125253120180016722976041556440838472923406669388427618644805314233948898727485976338485494110750329205665572413814378905597726826946497001846084273782083026308543615665484763315582189988136625588704768779636965762267)],
      .solve (.binary 1) [(6619,2961),(3313,8811482)],
      .solve (.binary 0) [(6619,2348),(47,22975)],
      .solve (.binary 2) [(6619,2751),(1657,7256024432907)]] (by decide +kernel)
  have b6629 : Scope 6629 6637 :=
    certify 6629 [
      .solve (.binary 0) [(6619,3185),(947,31933459270901448151)],
      .solve (.binary 1) [(6619,5933),(17,352955865220536850982304073929842379576012992161197913152873347952557967469555859074807785135401731294858125228796551635251299975991235958979048424897486112300824163022126750129539785804175821098168251632802462717472154082766971327002971336594772361724115599801371171345538780374786654069424765785717395959904728205092680253896826334423918051232348733500629175168248425385929561232044065850607139727463850271797967789262765041864066673639882836437433387913927015829139419993187703)],
      .solve (.binary 0) [(6619,2596),(349,1876627094625011912498537021725324379310520538041)],
      .solve (.binary 3) [(6619,4955),(829,89775402484877352013439)],
      .solve (.binary 0) [(6619,5330),(67,5254895792775255534044105978670753433994426300180161647698839602791554289419300514251739241899344806127083047515957505912568416182665346961732784457241800362019417009821908778990662)],
      .solve (.binary 1) [(6619,139),(107,533223019731377194349408425579411961922693651241481154729276764751422462870008231180291481435373621436955169320664354957396948)],
      .solve (.binary 0) [(6619,1817),(1327,1905285608093190)],
      .solve (.binary 2) [(6619,356),(79,603593154737333092874189135359236648208880483494381332171848183931191875863943720207669866369759853932927614203530591277826664999870639058398218472777844422578)]] (by decide +kernel)
  have b6637 : Scope 6637 6645 :=
    certify 6637 [
      .power 6637 0,
      .solve (.binary 1) [(6637,553)],
      .solve (.binary 0) [(6637,4561),(2213,9035864792)],
      .solve (.binary 4) [(6637,413)],
      .solve (.binary 0) [(6637,2286),(229,235918799678724704661073178522695480572280121810405911196886306632593)],
      .solve (.binary 1) [(6637,4597),(41,1411115706125987185863118885856400790675357106786774501479145442024823491470766394487136634266680057497796880685216076073221496215603967661474479807411074274871384371826053477520933169463133365006146955818237896988685990076255928399936980464700769748741802786719)],
      .solve (.binary 0) [(6637,2556),(73,25978579111036539761968549097466877213797238598060952704587690205243837202755827534883320162964662185113840830368358863610566044248243608419806858401814463921624149034837)],
      .solve (.binary 2) [(6637,2055),(151,635980930969923543916369763264129890903409273040287853519180977040640632960252484037947113190191)]] (by decide +kernel)
  have b6645 : Scope 6645 6653 :=
    certify 6645 [
      .solve (.binary 0) [(6637,2485),(443,2971344572404319389325797036154378213317)],
      .solve (.binary 1) [(6637,3871),(3323,8790543)],
      .solve (.binary 0) [(6637,3134),(17,6688944807774945556307083631)],
      .solve (.binary 3) [(6637,3089),(277,3412496873571016777855077188518473586133535910401179404449)],
      .solve (.binary 0) [(6637,5332),(109,13026315605058452925622100773117340202144066765293303159434656539464608911615950867775034016050246617699166633184152485316440)],
      .solve (.binary 1) [(6637,5134),(19,1542043835501152122939711733220976433222475221125857833052897630439381274315534543614375670332138361935288185795210146399099789749029614116947014973789709694808927656292431884881123579202269356310363160940798981991063938648936139250007714127793523056406468769293760187094858809898188198963788115723940429982726518038270599693146562104996664627066123927180914225031456090072681924515672543549273650239914828632495729554375716394728448899459253512211)],
      .solve (.binary 0) [(6637,1415),(739,4238702206577648274957143)],
      .solve (.binary 2) [(6637,4337),(1663,1305007601832)]] (by decide +kernel)
  have b6653 : Scope 6653 6661 :=
    certify 6653 [
      .power 6653 0,
      .solve (.binary 1) [(6653,2772)],
      .solve (.binary 0) [(6653,3642),(11,139900)],
      .solve (.binary 9) [(6653,3454)],
      .solve (.binary 0) [(6653,4914),(317,24498441038878094474917408631433621730630461406787519)],
      .solve (.binary 1) [(6653,6533),(3329,109384)],
      .power 6659 0,
      .solve (.binary 2) [(6659,6104)]] (by decide +kernel)
  have b6661 : Scope 6661 6669 :=
    certify 6661 [
      .power 6661 0,
      .solve (.binary 1) [(6661,555)],
      .solve (.binary 0) [(6661,1588),(2221,1924617973)],
      .solve (.binary 3) [(6661,5641)],
      .solve (.binary 0) [(6661,3450),(43,12895692325477246008169243276247315134555101238846590786159524906164449931084626620168000538619427796916599344478068039170096034449999478525569997884696245401922657287016467495378686733296620833753978481952255320922249538811404218166983355619911010633101)],
      .solve (.binary 1) [(6661,1269),(101,553716281570561241165420133259416023935610059454691221922372189276272918054905750139711282715087431706321007583891623465037260230707)],
      .solve (.binary 0) [(6661,1029),(113,10185179860421052941227331238710423275129073305467484325245035045595837395264794825751405901038655593032536808144165696332)],
      .solve (.binary 2) [(6661,2326),(1667,4285531402856)]] (by decide +kernel)
  have b6669 : Scope 6669 6677 :=
    certify 6669 [
      .solve (.binary 0) [(6661,3082),(13,10358605604087331942169557295745812967310535230649185222984868819353180707972649176996488338719059601396673424502801009410522199792133954390103761637009558954085353944365813213032562544596968723581007753371832730710753754302399504026746451492118783444399101820275630860358521337680547191575217707756764936346341182634951836506899851499419484348581119667197916132039708969241455203602416941315513523036681001040362907762849640127528559399965294252582583186941937364139402282858242407772236271337281277439508123610823377356871834624589436268463255237720675551870035328471908)],
      .solve (.binary 1) [(6661,6141),(29,1704371249772031514936797932193061673386994449067010646137456123827842095404964340137267093680080440562535886734886520999547914885538213779638983761148211345827659014686409184082232461748341366605330380266769264266340287257964650885714342932727423880550857188090498367376121369173299540665507904244452111200205308738321222025112264130785)],
      .solve (.binary 0) [(6661,1333),(953,68109353441989467483)],
      .solve (.binary 4) [(6661,5393)],
      .power 6673 0,
      .solve (.binary 1) [(6673,556)],
      .solve (.binary 0) [(6673,4985),(89,127678814161621680942756671509627144490704047488933357326400542629263080614459688820821618388493005495213613077796773724852961035735474447028417461)],
      .solve (.binary 2) [(6673,966)]] (by decide +kernel)
  have b6677 : Scope 6677 6685 :=
    certify 6677 [
      .solve (.binary 0) [(6673,1941),(607,2273463360114790581355752762660)],
      .solve (.binary 1) [(6673,6630),(53,11395677519989543083165110459875312616030466951300054361154656491837917167604820930444873504045317942069895333693491422870424828635428581911249679247250300840607030829953860708232722779385000161969100042147261494339714)],
      .power 6679 0,
      .solve (.binary 3) [(6679,3896)],
      .solve (.binary 0) [(6679,6532),(131,479075635915309163653035424059327343207880317101005044052385776815009368776296562045375513983344154839341682)],
      .solve (.binary 1) [(6679,4681),(257,334821733929349659364819404651214317493769260296320479266926777)],
      .solve (.binary 0) [(6679,4858),(163,4225766345502591000613055233812405436121465973848239508680104361385430677297824559004765647)],
      .solve (.binary 2) [(6679,3670),(557,654974971956714666926105966323121)]] (by decide +kernel)
  have b6685 : Scope 6685 6693 :=
    certify 6685 [
      .solve (.binary 0) [(6679,5149),(191,66957911860827272887210476200877909107863065660017866537968455119952950724674607)],
      .solve (.binary 1) [(6679,4948),(3343,5125613)],
      .solve (.binary 0) [(6679,4394),(743,65206349677960664818066246)],
      .solve (.binary 5) [(6679,4266)],
      .power 6689 0,
      .solve (.binary 1) [(6689,2787)],
      .power 6691 0,
      .solve (.binary 2) [(6691,3903)]] (by decide +kernel)
  have b6693 : Scope 6693 6701 :=
    certify 6693 [
      .solve (.binary 0) [(6691,1975),(97,109647108329092019604348183777543991254617171752755199314958235471078237789757235550477254683703437327853207030146808950429753815049028412)],
      .solve (.binary 1) [(6691,750),(3347,3286788)],
      .solve (.binary 0) [(6691,686),(13,396263576201044480978257190137005895634881353505801517359933375865595694524099657185071916287166181543325233576223943937797103199996869280339465283392412947360976637596391979755183463671156232649567728675584493451847299900476057281494035949003636716965605759502202694862128443885676681289042516344970467302980473021616875295178839170185132372678134255960564899054522846564518320635541182763892962875963692326038173554385562882485434437561746576628956623075810124942736379291420713108471452328411790901175008310523046765062442120277759745040096980845561428105635884470583871)],
      .solve (.binary 3) [(6691,1265)],
      .solve (.binary 0) [(6691,3641),(181,238962688950810351852600129028821783194483696244226617432444322373808551597844625730)],
      .solve (.binary 1) [(6691,176),(197,251928372558914514212310404699504537129132287669119013553455727921485195645016)],
      .solve (.binary 0) [(6691,1185),(29,51673437436270228197101828193357765257350098132663597813922398223829991679124726235861917982937727620634177294483014748004651190297149722408568480144885696675865415673652331295783756003927767283590108658743757645210693540267118773016411060122897903519096061981824667596714463193207800170235923900590665914996445792428047378579902651163115)],
      .solve (.binary 2) [(6691,5553),(67,304543784975759514276464685211063979127965250869369766761797948768297356669887969351953826827629951601660089423647983083265856923101437914687799484377077859887226155939482438709802296)]] (by decide +kernel)
  have b6701 : Scope 6701 6709 :=
    certify 6701 [
      .power 6701 0,
      .solve (.binary 1) [(6701,2792)],
      .power 6703 0,
      .solve (.binary 4) [(6703,3910)],
      .solve (.binary 0) [(6703,4977),(149,47564005165988836125652092770598412846467367987896330648624131821446778945679526622227253094996992)],
      .solve (.binary 1) [(6703,4179),(479,16807453239180610349132239633977219936)],
      .solve (.binary 0) [(6703,4047),(353,1122626380830057027275024883951135534652707111451)],
      .solve (.binary 2) [(6703,3088),(43,616127518196540105078275859197643381393721510451167001347963886977948661974682522003477071502649994689470361630236727122411664276622185799993965362140704736607944819305513241548667359539981511118601152805828955669784438775956757464880517223414039892065921)]] (by decide +kernel)
  have b6709 : Scope 6709 6717 :=
    certify 6709 [
      .power 6709 0,
      .solve (.binary 1) [(6709,559)],
      .solve (.binary 0) [(6709,2686),(2237,8817673461)],
      .solve (.binary 3) [(6709,6130)],
      .solve (.binary 0) [(6709,6583),(137,472674540845466206138812021911836511399211672597344306022191740877016953101982687007564693956950916059614)],
      .solve (.binary 1) [(6709,2474),(373,3887628437342999708960516304677254124400159567)],
      .solve (.binary 0) [(6709,4657),(79,38496959876486175071806045559806176303482251257050189005489338449674484435093354601502241241780071391225453528710113930931933953845666469837159826108487147208943)],
      .solve (.binary 2) [(6709,1003),(73,2033055709078088448208025092565303498245805952406233915127699254894582191996989817531258510547792714436247283355608715716614830609327572665927273486922745110371966469560515)]] (by decide +kernel)
  have b6717 : Scope 6717 6725 :=
    certify 6717 [
      .solve (.binary 0) [(6709,1269),(2239,3962559127)],
      .solve (.binary 1) [(6709,1888),(3359,4406642)],
      .power 6719 0,
      .solve (.binary 6) [(6719,6159)],
      .solve (.binary 0) [(6719,4967),(47,2682599261031457703905723876741539509645801902782506138663329212388632004195038274737434674073989363939142050956748031086791036359074436885974750113354377098477667994710850244755260328258797022954701805335724336037568321124998068943677721)],
      .solve (.binary 1) [(6719,2941),(3361,4452484)],
      .solve (.binary 0) [(6719,1697),(83,258665266243283350150789504421526562452854319345384236538172735609203485445588695560094600034048130847877966925307773502020403132415306405731992287105371138)],
      .solve (.binary 2) [(6719,6251),(41,2752320)]] (by decide +kernel)
  have b6725 : Scope 6725 6733 :=
    certify 6725 [
      .solve (.binary 0) [(6719,1725),(269,3330064736335899878118575424088459040470361562996614070620930)],
      .solve (.binary 1) [(6719,3061),(59,2043606607599709668194427159272074959741484476788143391785342406329708388037481692481478936104147315997530353834763794114084976683902295215353197955320083867923827710332618287611194004515078390541271873)],
      .solve (.binary 0) [(6719,2202),(31,19963750760)],
      .solve (.binary 3) [(6719,5169),(29,290848616010)],
      .solve (.binary 0) [(6719,1543),(2243,4478915821)],
      .solve (.binary 1) [(6719,6352),(673,11214218329409301754506797303)],
      .solve (.binary 0) [(6719,160),(127,1866151845309921516809537343628015734659560775900697775806341399704077945470559566913013257631924578885420683578)],
      .solve (.binary 2) [(6719,3420),(17,15426586498502847066335282833727533167550418861156717339860024129520615930586737586676443013141242605030283486530311799262335802677197793329794510133151106932345248647353451499446335093011947549554577015633303651579314243899171464161426106684309735762232169051172450696261424553016363691644582480570482311721806509624373379811644387674285433373003139025578507404938465230204463917635446423871708541543607251364475895842517467875329195794542156536390388948275101919775336458093920779754988)]] (by decide +kernel)
  have b6733 : Scope 6733 6741 :=
    certify 6733 [
      .power 6733 0,
      .solve (.binary 1) [(6733,561)],
      .solve (.binary 0) [(6733,4888),(449,4606163338330665337288343849541516427399)],
      .solve (.binary 4) [(6733,273)],
      .power 6737 0,
      .solve (.binary 1) [(6737,2807)],
      .solve (.binary 0) [(6737,5080),(293,413303442746316982422347884494001627953444358690768462309)],
      .solve (.binary 2) [(6737,2175)]] (by decide +kernel)
  have b6741 : Scope 6741 6749 :=
    certify 6741 [
      .solve (.binary 0) [(6737,4071),(107,64352578160371673249028327830661210432298305096708999659404255123198611820940530902781928775835706079704162752372208818860552352)],
      .solve (.binary 1) [(6737,2965),(3371,8670485)],
      .solve (.binary 0) [(6737,5381),(613,2718039949000509873855953999175)],
      .solve (.binary 3) [(6737,5228)],
      .solve (.binary 0) [(6737,6693),(71,25848340114741279262616172602702868388410223204547721105921926865477504469955034857367150435766379006657153954294181878480768062831300560531877530930975773747004567743356819707)],
      .solve (.binary 1) [(6737,5802),(3373,6257831)],
      .solve (.binary 0) [(6737,3798),(173,812904008646692038289343105204020147124838309011645759529075761196978112772021672326632)],
      .solve (.binary 2) [(6737,1395),(241,3344524055517543648333226703339870691445088113490549594838979630925)]] (by decide +kernel)
  have b6749 : Scope 6749 6751 :=
    certify 6749 [
      .solve (.binary 0) [(6737,243),(397,128416113529818472053306041018568774221043221)],
      .solve (.binary 1) [(6737,2732),(397,105414559138486667916880693719418751744175827)]] (by decide +kernel)
  exact (append (append (append (append (append b6501 b6509) (append b6517 b6525)) (append (append b6533 b6541) (append b6549 b6557))) (append (append (append b6565 b6573) (append b6581 b6589)) (append (append b6597 b6605) (append b6613 b6621)))) (append (append (append (append b6629 b6637) (append b6645 b6653)) (append (append b6661 b6669) (append b6677 b6685))) (append (append (append b6693 b6701) (append b6709 b6717)) (append (append b6725 b6733) (append b6741 b6749)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block6751 : Scope 6751 7001 := by
  have b6751 : Scope 6751 6759 :=
    certify 6751 [
      .solve (.binary 0) [(6737,3136),(157,598214810275804842487246020543586277289032515065909157431367881698694376429223789394070770804)],
      .solve (.binary 5) [(6737,2169)],
      .solve (.binary 0) [(6737,3067),(2251,1516261182)],
      .solve (.binary 1) [(6737,3924),(307,2192089945951801455735132629400753663030927849364197808)],
      .solve (.binary 0) [(6737,5303),(193,81516190503307629140003267562522047321980595586297527776510792555203898292554078)],
      .solve (.binary 2) [(6737,6061),(563,632002282426005414370834488451863)],
      .solve (.binary 0) [(6737,4267),(233,19386726474530052859311496839768976121072188679601010349784953786312)],
      .solve (.binary 1) [(6737,61),(109,1650117330835372730903400725281903086906699063307613066995409238774855670825990750430600462856457614096335665940747799362903590)]] (by decide +kernel)
  have b6759 : Scope 6759 6767 :=
    certify 6759 [
      .solve (.binary 0) [(6737,6003),(751,42076325858925522563011022)],
      .solve (.binary 3) [(6737,2077),(751,66630456634218610654819831)],
      .power 6761 0,
      .solve (.binary 1) [(6761,2817)],
      .power 6763 0,
      .solve (.binary 2) [(6763,3945)],
      .solve (.binary 0) [(6763,2794),(41,18823646241659837968426841948149050088375552721817911364107348135539218329815073791575619919194651492920564375130425487324433798406803608635359554374984844761509226039140696587701380595158126795033530216731173817470725906702112336377491132623809179416810561650500844)],
      .solve (.binary 1) [(6763,3043),(199,759710215996191837200621187440900033898465409299301955326993422321064004705315)]] (by decide +kernel)
  have b6767 : Scope 6767 6775 :=
    certify 6767 [
      .solve (.binary 0) [(6763,2758),(101,25069981989729203781041263274813606191291358001315047842774587464827670267360845231932017743004730447730038897705355687427867352677708)],
      .solve (.binary 4) [(6763,893)],
      .solve (.binary 0) [(6763,232),(967,757176297100877510986)],
      .solve (.binary 1) [(6763,3431),(677,9662111023663209669559076859)],
      .solve (.binary 0) [(6763,3929),(61,365067448283052661018108906983827708672217255194663386412142928523670491291856221881156700245542657274931058461878557858907502645332030451570995082826163061353892526189987467482259916510810921848664)],
      .solve (.binary 2) [(6763,6698),(1693,3613365908999)],
      .solve (.binary 0) [(6763,633),(521,105193585195951071070022520791422220)],
      .solve (.binary 1) [(6763,4763),(1129,1767727158415837933)]] (by decide +kernel)
  have b6775 : Scope 6775 6783 :=
    certify 6775 [
      .solve (.binary 0) [(6763,3085),(271,1689309199997138641282636058660875941335912199047724878235577)],
      .solve (.binary 3) [(6763,3316),(271,4857625517422197801011080213727189547909856481746345652187760)],
      .solve (.binary 0) [(6763,6116),(251,16827433739797177050405992319932791734216028131628265324915208573)],
      .solve (.binary 1) [(6763,5930),(3389,6083366)],
      .power 6779 0,
      .solve (.binary 2) [(6779,6214)],
      .power 6781 0,
      .solve (.binary 1) [(6781,565)]] (by decide +kernel)
  have b6783 : Scope 6783 6791 :=
    certify 6783 [
      .solve (.binary 0) [(6781,3901),(17,49111065824195029622679729330052904511307100796681961116038250266331722610420048053365830937032290822116936393298358634725801166131875427913642754110415232420384165394325103021358780941446260989869530098395187719390420137966062529637011972044541199329207797057640190747023832176420113690319795581294449955096104374316627065902485408350909585072013573640576616513819667909549423747507980570040587768744380725721757025839481040411129794127155474700671280044180687662966780163048940597900462)],
      .solve (.binary 7) [(6781,4408)],
      .solve (.binary 0) [(6781,3483),(59,406933165738292187679215308090051926358523096348175081585095809030808565465065062634568567036839384788621005945588126992044249436154573329830394349871504773862726906238448132581300597758500094630458943179)],
      .solve (.binary 1) [(6781,5851),(29,1031639958374399174125108384102726900691717348122711551027267866206010912294340769385178841672615219905308322733335105415709537183793638283546459808486156875376207193432745286850579594155145001849696991449085998834813886486392538184450990444847179205235532786606975325284248830527593746358496790223608268705978596450554115869228230023766974651)],
      .solve (.binary 0) [(6781,3696),(617,4258103788415061345325209233329)],
      .solve (.binary 2) [(6781,1163),(1697,5150304727981)],
      .solve (.binary 0) [(6781,192),(73,183488951267510697880055954925141430466846891715985622665170021624023856315988430429509898731870723841088598590747844337184982926878595966004618284470555992422271284242721245)],
      .solve (.binary 1) [(6781,6580),(97,2934005381495703696999110021081866800468372810564748629309290600677643936091353762525739540737111159602742811563648458307619749948063004133)]] (by decide +kernel)
  have b6791 : Scope 6791 6799 :=
    certify 6791 [
      .power 6791 0,
      .solve (.binary 3) [(6791,6225)],
      .power 6793 0,
      .solve (.binary 1) [(6793,566)],
      .solve (.binary 0) [(6793,4468),(151,72255137888693691464720358041980102815374292989818225295283739263290025094531600755934664927130900)],
      .solve (.binary 2) [(6793,6138)],
      .solve (.binary 0) [(6793,3254),(971,697521326210647287021)],
      .solve (.binary 1) [(6793,3996),(103,2800292921180107472179692515453052498977879492386795647447306159866553628532532447699152151644088944360567262960608764257160714293359)]] (by decide +kernel)
  have b6799 : Scope 6799 6807 :=
    certify 6799 [
      .solve (.binary 0) [(6793,2054),(523,165440015420010790602242521962457048)],
      .solve (.binary 4) [(6793,6611)],
      .solve (.binary 0) [(6793,1316),(2267,11199975451)],
      .solve (.binary 1) [(6793,1524),(179,2091178931585528235618968286347055160052096409128905929263751043922811881414390359981)],
      .power 6803 0,
      .solve (.binary 2) [(6803,6236)],
      .solve (.binary 0) [(6803,5299),(1361,1500996702748504)],
      .solve (.binary 1) [(6803,1785),(83,22863322104568655599042511260946880312391253213827079401023423877353752233021704589063380739390923100939917473081729367840231286723065916507048185233596563476)]] (by decide +kernel)
  have b6807 : Scope 6807 6815 :=
    certify 6807 [
      .solve (.binary 0) [(6803,977),(2269,42366865)],
      .solve (.binary 3) [(6803,4270)],
      .solve (.binary 0) [(6803,5685),(619,1131093236721769688630449215947)],
      .solve (.binary 1) [(6803,5946),(227,42824813744786066314821186304392908019322315551579056262682330638165536)],
      .solve (.binary 0) [(6803,4568),(139,732866291707569964562271190069787906110581973328767955485178884012879727274275331327628795722233582455858)],
      .solve (.binary 2) [(6803,5850),(131,49143556440316190463997630705187416434382604026585017700249468797410563174560203741391132995450795365294659515)],
      .solve (.binary 0) [(6803,1708),(757,29817224519983132662160609)],
      .solve (.binary 1) [(6803,4840),(3407,5103267)]] (by decide +kernel)
  have b6815 : Scope 6815 6823 :=
    certify 6815 [
      .solve (.binary 0) [(6803,2365),(47,138349750006550607977827808489188737599213151223547901752460804934197448540001652424424605802037745414956390481754511040272756254414490739212401468756387907905954160484889804142754901894379224274896015693449437424923347567895479575521669493375)],
      .solve (.binary 5) [(6803,6187)],
      .solve (.binary 0) [(6803,5248),(401,51520147050501007423767996463381565997379045)],
      .solve (.binary 1) [(6803,4365),(487,3565588021942063697804663602535519550)],
      .solve (.binary 0) [(6803,2557),(2273,3132754517)],
      .solve (.binary 2) [(6803,3753),(31,4127980099715911761953175587700689469812317443176186271337647518589005902318848594669837672002558109361753028994242630090606612316478219433100724628623789193172650772848538236711445532792270935504788097470120124196489978207832020403551218772631697593744893079761785263191980203947078166715913696442256209856895930802481891540173)],
      .solve (.binary 0) [(6803,2935),(359,3443754438683510096377327789734667453166131070873)],
      .solve (.binary 1) [(6803,1190),(379,22969034997336108954874283105745965380407860867)]] (by decide +kernel)
  have b6823 : Scope 6823 6831 :=
    certify 6823 [
      .power 6823 0,
      .solve (.binary 3) [(6823,3980)],
      .solve (.binary 0) [(6823,1543),(13,505464005722149405510636244974594364634348458120774564047213261619387822776659384694107842266228529725528925518395216487529937426242378831553538601336144319578235651294218848622756680875233470005269319524860174260828021253082753309665962900334680288617911910787693515316295119417598494149055923658367805804814606865626274427044185092083584367696095478740957925512776254782290316643584001587762178517252639768307393871403072168415831194365272621576819177080810324208338947706453613182594434641491593673906204363327374298622484754728842928763100465969568898490276531070488108027627445540)],
      .solve (.binary 1) [(6823,5879),(3413,211242)],
      .power 6827 0,
      .solve (.binary 2) [(6827,6258)],
      .power 6829 0,
      .solve (.binary 1) [(6829,569)]] (by decide +kernel)
  have b6831 : Scope 6831 6839 :=
    certify 6831 [
      .solve (.one 139) [(6829,4787),(683,3225926244279756038292915121)],
      .solve (.binary 4) [(6829,4500)],
      .power 6833 0,
      .solve (.binary 1) [(6833,2847)],
      .solve (.binary 0) [(6833,2945),(1367,3141685792673768)],
      .solve (.binary 2) [(6833,5412)],
      .solve (.binary 0) [(6833,1249),(53,1787642477265296004954821919354623406816591689223242251733742119781487405643505920213796698043617182301522897118979005063005565270229651177329812054751146662393070906084391670634532464487727975600910623095675085613263678148)],
      .solve (.binary 1) [(6833,4923),(263,666123996807318701635698080074169226703457811577643427682916453)]] (by decide +kernel)
  have b6839 : Scope 6839 6847 :=
    certify 6839 [
      .solve (.binary 0) [(6833,4351),(977,37246369133248918617)],
      .solve (.binary 3) [(6833,1135)],
      .power 6841 0,
      .solve (.binary 1) [(6841,570)],
      .solve (.binary 0) [(6841,2784),(2281,3333432400)],
      .solve (.binary 2) [(6841,481)],
      .solve (.binary 0) [(6841,6125),(37,21117329)],
      .solve (.binary 1) [(6841,1798),(163,634386564039859825396173192415272341438708641679367076726636385326923557894075744576687811166)]] (by decide +kernel)
  have b6847 : Scope 6847 6855 :=
    certify 6847 [
      .solve (.binary 0) [(6841,1890),(167,2212368237020792166830191530111919389023966334405831508493698676902154475074248639950019872)],
      .solve (.binary 6) [(6841,17)],
      .solve (.binary 0) [(6841,6826),(761,38517605448868453274131188)],
      .solve (.binary 1) [(6841,716),(137,39139274287635624126820838764326584588122423098342145734919483818108162712445535307863564031607106941275236)],
      .solve (.binary 0) [(6841,3472),(31,146153208286065665006072777928414828288164781878679744955595235037383934282445259530969146457739257019928690529283059484697085769484479539099930806957412885475284617927181835240553584475691400523208432916731324107582448973881662467473125990777132334701357737734301268897037940136979870127536472439722392982120938561443607689734918)],
      .solve (.binary 2) [(6841,6631),(571,890978700140562508604873873628134)],
      .solve (.binary 0) [(6841,6720),(89,441572683045075568692603428814935985307561543168381335561337648622596523544677159182880368928486556326244635821783530578356408829267371110196820744223)],
      .solve (.binary 1) [(6841,6016),(149,701531584816795703301832787817573452514348440070060311065607748908392082930373392635266744951492029)]] (by decide +kernel)
  have b6855 : Scope 6855 6863 :=
    certify 6855 [
      .solve (.binary 0) [(6841,2319),(457,7705213808302010044988313248981137641279)],
      .solve (.binary 3) [(6841,4242),(857,194485923111930079429710)],
      .power 6857 0,
      .solve (.binary 1) [(6857,2857)],
      .power 19 2,
      .solve (.binary 2) [(6857,5212)],
      .solve (.binary 0) [(6857,2627),(2287,5602110022)],
      .solve (.binary 1) [(6857,3569),(73,1523448027121848322307702665883442567262113394266939183936674262104515024976967649366955713238913348839968526677768634769457017117254332755862087169994251805708368743025468381)]] (by decide +kernel)
  have b6863 : Scope 6863 6871 :=
    certify 6863 [
      .power 6863 0,
      .solve (.binary 4) [(6863,6291)],
      .solve (.binary 0) [(6863,1779),(1373,1598553122655131)],
      .solve (.binary 1) [(6863,6018),(3433,2175686)],
      .solve (.binary 0) [(6863,5981),(109,225874200216209390536199469494678673747154479696856021888879670602882451784595913197061509812431357879616194668256494968030893241)],
      .solve (.binary 2) [(6863,3107),(101,2532068180962649581885167590756172706902594486935178893505252226042790999804433502385306036304010518634838505518974350144727798934550075)],
      .power 6869 0,
      .solve (.binary 1) [(6869,2862)]] (by decide +kernel)
  have b6871 : Scope 6871 6879 :=
    certify 6871 [
      .power 6871 0,
      .solve (.binary 3) [(6871,4008)],
      .solve (.binary 0) [(6871,1153),(79,623706948523827743991707767643241507225289514326958089416585235701369218731893446933671812669704446005010501788945767128763823952436552068216298490790445002348753917)],
      .solve (.binary 1) [(6871,4545),(491,21892104866407108138912357634974041684)],
      .solve (.binary 0) [(6871,4631),(5,19537500)],
      .solve (.binary 2) [(6871,4201),(191,12185851486883885010869569941550936144182808663946062978130206901438980159254574213)],
      .solve (.binary 0) [(6871,4727),(23,328942643996697697)],
      .solve (.binary 1) [(6871,1352),(181,43057187550274717994486104730318617858338595151646935892502127481952339658350132795304)]] (by decide +kernel)
  have b6879 : Scope 6879 6887 :=
    certify 6879 [
      .solve (.binary 0) [(6871,6147),(2293,11271635417)],
      .solve (.binary 5) [(6871,5753)],
      .solve (.binary 0) [(6871,1649),(983,366585890886235796057)],
      .solve (.binary 1) [(6871,2752),(37,4061445652987390051795053688677527488636474961262311866966287481230798865721536275856181508016848516830730077849331483197513936518642520656150806003885141327031955145983198241503903325025858314694311384102798938376557085203931738774835814787548707901092677167833485377487986879308875565008815)],
      .power 6883 0,
      .solve (.binary 2) [(6883,4015)],
      .solve (.one 359) [(6883,5424),(1721,725207137242)],
      .solve (.binary 1) [(6883,3961),(313,829203014191680620976857712794367720646646096347440838)]] (by decide +kernel)
  have b6887 : Scope 6887 6895 :=
    certify 6887 [
      .solve (.binary 0) [(6883,162),(97,438756054757836690355408577735950831120041242710513298322308920681154134261271827466943314657397807595839182285522224058861732499611433957930)],
      .solve (.binary 3) [(6883,5352)],
      .power 83 1,
      .solve (.binary 1) [(6883,2769),(53,126682590047242938869061593834649691930850724703975725292312663866621436565515668409955714227816263163643735401468551634804339914897102599848948620521644268682819075719794827900217247817587508289516011358798188049893152466431)],
      .solve (.binary 0) [(6883,1287),(2297,9672279047)],
      .solve (.binary 2) [(6883,5783),(1723,347878540180)],
      .solve (.binary 0) [(6883,4932),(113,4590160427110088491796983815852111178062649670289763562840478718833918267050516781454661126337691082148176136826242070239622)],
      .solve (.binary 1) [(6883,5702),(383,24115237036623165038131291784135683516633161917)]] (by decide +kernel)
  have b6895 : Scope 6895 6903 :=
    certify 6895 [
      .solve (.binary 0) [(6883,4436),(197,48906093912745278832658569822789384963000515224446889348602135438366780144828322)],
      .solve (.binary 4) [(6883,4009)],
      .solve (.binary 0) [(6883,379),(19,11518971616019379366871631769649955386890860746766816281844792540544330240029387606428124393793911386994747110684300016239546124118488367192068003282939471014813147997499725273013838631293334217487529916755523185534455049296599650442205073940141929484159751200769221455058475424824258683339045410138784878447425332448165562886059342087034664061108702316470927649822627812041823933768978791457846272379942461592787321929528870913710786965064230008051445956910003492)],
      .solve (.binary 1) [(6883,3544),(3449,1731621)],
      .power 6899 0,
      .solve (.binary 2) [(6899,6324)],
      .solve (.binary 0) [(6899,968),(103,696453339445696485215032306831094327100958080205573993982830741542242632062105560163075040668745374850580535935060888966248831035727803)],
      .solve (.binary 1) [(6899,2260),(29,218640663703790592511022660866163049637475479676312139271557858770934422609447199551054290303819674627649927461727415732519593088025340751107151264608926072047503644620685422011807929021827887533185684100431757082687945911718907932657658212263775399897541761579655532142819026054099137982473346607129840072332370889868239471638908034632930700293387)]] (by decide +kernel)
  have b6903 : Scope 6903 6911 :=
    certify 6903 [
      .solve (.binary 0) [(6899,359),(59,1285373761978051114078816220103927167167535667053833599244882912731814886949387223260189041513235014901695204529481847980425069184736111424740222529721109232760360051775646650519378453633911991782182636357965)],
      .solve (.binary 3) [(6899,5316)],
      .solve (.binary 0) [(6899,2668),(1381,2838320890650838)],
      .solve (.binary 1) [(6899,474),(1151,896864737793649242)],
      .power 6907 0,
      .solve (.binary 2) [(6907,4029)],
      .solve (.binary 0) [(6907,4041),(47,536496588238960874061422121622896820734786730484869532138125938667087138380760924114627997618528943317061987118024316467025297422163695168758211506426093511684515141992042902251509062460656073714157555705342850349688655799186449262537601014576358)],
      .solve (.binary 1) [(6907,6672),(691,9761010622584513449043469646)]] (by decide +kernel)
  have b6911 : Scope 6911 6919 :=
    certify 6911 [
      .power 6911 0,
      .solve (.binary 8) [(6911,6335)],
      .solve (.binary 0) [(6911,1428),(223,2147218618750308998202071932182136874129742787582635270340742113761009209)],
      .solve (.binary 1) [(6911,6847),(3457,8869158)],
      .solve (.binary 0) [(6911,6720),(461,392638657824389451817824721899067260098)],
      .solve (.binary 2) [(6911,3012),(19,549924237520332592736943055045926368639161053338032715706672300395435319637388889193711753350044753801755421897379752302743796766021812892002133329202291779733529064667823966088958223095724273489115543618430984395771571185363464122197709826935291573120454281930055364900304493184050080980906747853215131432994180484749942900206963839665568113391578942502975431705195858767749631904456018084572465579716454316912832401399600216961361351985139556264268323001258277571)],
      .power 6917 0,
      .solve (.binary 1) [(6917,2882)]] (by decide +kernel)
  have b6919 : Scope 6919 6927 :=
    certify 6919 [
      .solve (.binary 0) [(6917,2009),(37,56991253517726279759059624341120143792156987359648569746137695522599110673908575742530428667958370192242401539331143864268638735762226389424573185362808218936652159532291873457813841111838896462404269037170552968768636927790391420653053724061781949440043446425514101843103173468870737600969683)],
      .solve (.binary 3) [(6917,6839)],
      .solve (.binary 0) [(6917,3821),(769,18820653876259984075789814)],
      .solve (.binary 1) [(6917,2138),(3461,1047073)],
      .solve (.binary 0) [(6917,312),(23,46182649093000589232949518977560725334547409499424073424179608976984845468705104117028866833026524348091837287620727708789081498589187355056505899995205708472966358485763410699186323628652948926586401094514162773338348555809398637760362115723872634276929682755113147871588051659176604810071153504885218713831187858650998728888264289013095202175153850213491512070946390270295969849040360678372168594005051669654)],
      .solve (.binary 2) [(6917,1365),(577,476436921278206560066548328668955)],
      .solve (.binary 0) [(6917,2920),(277,3059349700987149666246563498382053449723000085615594019167419)],
      .solve (.binary 1) [(6917,4439),(3463,1491271)]] (by decide +kernel)
  have b6927 : Scope 6927 6935 :=
    certify 6927 [
      .solve (.binary 0) [(6917,3337),(2309,6015264075)],
      .solve (.binary 4) [(6917,1274)],
      .solve (.binary 0) [(6917,2782),(41,103159680265678209854480864172647994776526662594644023278590238563589788206850184340101269710134205609831390779878940021109850533068582917253486565526767559350907546926950442519568022395836659946815886208921641348457474118658213910265761457659452207181757748210827985911825)],
      .solve (.binary 1) [(6917,872),(41,141897891121042891327588936782485598216656015728733828708184758259098422451722476994125399359232080916507277612107275623866197549535940280933210091094201174620000470338417061239158645038395559040503624578775002798623148734775573772427118867222583750215347565042055384011411)],
      .solve (.binary 0) [(6917,3620),(29,9142903940772662764063752318446074428093184823055578428115984701795418793521482259297786981670451740165610858393699728309355600647049811736190788288952258202920782033153186817344670474961405779188419150663787541564037517901316289212632851500569670373761428444076713890661184932893588775531496754159344162988606287854159267430469148995358378580398609)],
      .solve (.binary 2) [(6917,2279),(1733,1452036630663)],
      .solve (.binary 0) [(6917,3646),(2311,873029959)],
      .solve (.binary 1) [(6917,6509),(3467,7486616)]] (by decide +kernel)
  have b6935 : Scope 6935 6943 :=
    certify 6935 [
      .solve (.binary 0) [(6917,3312),(73,469374178057374368718804901233505421558473080770486820493279292798718008668276622459354870848160608696107792200407001181394229181846961606470089856083221691882006160519691448598)],
      .solve (.binary 3) [(6917,237),(3467,7023707)],
      .solve (.binary 0) [(6917,540),(991,710605467017104483247)],
      .solve (.binary 1) [(6917,2664),(3469,750754)],
      .solve (.binary 0) [(6917,5157),(257,90436320032179195477146657263770161180142785028626692841944548618)],
      .solve (.binary 2) [(6917,452),(347,256773826548719653286667975843118125384402390830727)],
      .solve (.binary 0) [(6917,635),(631,5026476336895199928009638783466)],
      .solve (.binary 1) [(6917,2003),(89,100151533370642784628312732516058545570885974516673844204250484106320405758438304243128200494031931571011178162543096638938328486323285749241157028207639)]] (by decide +kernel)
  have b6943 : Scope 6943 6951 :=
    certify 6943 [
      .solve (.binary 0) [(6917,3028),(131,13198382316908349304470892224411861078133000109984896280979638214034296268490291814347587023395773881918570335354)],
      .solve (.binary 5) [(6917,6106)],
      .solve (.binary 0) [(6917,2052),(463,8833767475683030733059464468065611059190)],
      .solve (.binary 1) [(6917,2821),(151,3159162320656187126063331464209780118847314965149274352029900631245702918919144341759303514674794571)],
      .power 6947 0,
      .solve (.binary 2) [(6947,6368)],
      .power 6949 0,
      .solve (.binary 1) [(6949,579)]] (by decide +kernel)
  have b6951 : Scope 6951 6959 :=
    certify 6951 [
      .solve (.binary 0) [(6949,4936),(331,20227802780770450214313947152153591163720707364065417)],
      .solve (.binary 3) [(6949,1258)],
      .solve (.binary 0) [(6949,1946),(409,28455150991952728609439418596646576928775474)],
      .solve (.binary 1) [(6949,4001),(61,116008724270229806470771928942534675553531483160740984352917905506718869083428536344272363415749121414139364626151856616960436559015416880985470314095528294968268139021898656592889247048427558782316820809)],
      .solve (.binary 0) [(6949,646),(107,189889862721158579130138917299818564936468106872943659383222443830789542112328267892225361189828505906753766109834004686372829505952)],
      .solve (.binary 2) [(6949,6448),(47,3310801507659411457702387152810641789328456226537302480969661974064249497155491849746349567763916957815506298574989230557033774629584323306253993255789885762635514392609792570983171079316033796282500945121981878290020141557932747840563503509516569)],
      .solve (.binary 0) [(6949,1800),(773,35508534137840333173158864)],
      .solve (.binary 1) [(6949,6511),(71,22445705846483241780564649031102051552840323375297155769584387621166537893063467790607667693625715612114142814444014918545061846944656929498862503660098785822575727086689149192179384)]] (by decide +kernel)
  have b6959 : Scope 6959 6967 :=
    certify 6959 [
      .power 6959 0,
      .solve (.binary 4) [(6959,6379)],
      .power 6961 0,
      .solve (.binary 1) [(6961,580)],
      .solve (.binary 0) [(6961,1655),(211,11591222705507587569797646204725632623086282365860938918717896304337653546789)],
      .solve (.binary 2) [(6961,2275)],
      .solve (.binary 0) [(6961,6577),(199,48676356293434995952628812710599364145382318656874633559665914504937207541258065)],
      .solve (.binary 1) [(6961,887),(43,4089504013134507732534854615135467823474730793036096832914399410889047179940584981809510165383315409805939181037317254369857722815150265967290021318803846941801946173655136636896892570792954311966673894686703433520064065853586153799563141008142094610704964228821295)]] (by decide +kernel)
  have b6967 : Scope 6967 6975 :=
    certify 6967 [
      .power 6967 0,
      .solve (.binary 3) [(6967,4064)],
      .solve (.binary 0) [(6967,5736),(101,1652466649791316850208750910767336093633192654339994491745849221242507168033817756430337901384454803736540078871972266695983378911923745068)],
      .solve (.binary 1) [(6967,2664),(41,10882631452612121601740772139842610454179156901037368568585825767958649410213485564147723794699022160258775837822085222684973118188884371132950936428712612640498786746642797779876795290774622595480260023063724142009184234873396421678691748938838196942035654311656423539805731)],
      .power 6971 0,
      .solve (.binary 2) [(6971,6390)],
      .solve (.binary 0) [(6971,2505),(367,2022341448257079100277108937247302695565136199575)],
      .solve (.binary 1) [(6971,6265),(317,9991947564483550826579932950469693539046058014710120460)]] (by decide +kernel)
  have b6975 : Scope 6975 6983 :=
    certify 6975 [
      .solve (.binary 0) [(6971,1102),(31,93538846101966562094682714586583467785430197953082317585942706869594887187014852949624030774826585150776308948702329284200679745222457509898208427241128227804493965737439214059840706316323474241679782576508510665188940143449868942561347854288253288234436160848465221668672982140199288105477299229873391736578578421002630099866430110016)],
      .solve (.binary 6) [(6971,5955)],
      .power 6977 0,
      .solve (.binary 1) [(6977,2907)],
      .solve (.binary 0) [(6977,3698),(997,176605012875186527347)],
      .solve (.binary 2) [(6977,1086)],
      .solve (.binary 0) [(6977,2473),(179,4444041104035957125710167129147714345640207501545219114107297116683775777425850473649773)],
      .solve (.binary 1) [(6977,2228),(3491,7778751)]] (by decide +kernel)
  have b6983 : Scope 6983 6991 :=
    certify 6983 [
      .power 6983 0,
      .solve (.binary 3) [(6983,6401)],
      .solve (.binary 0) [(6983,6654),(127,8582401098107508155882207495913391415793469637987194572406762398668929810767343220156033429952237377741355257916185)],
      .solve (.binary 1) [(6983,6904),(499,54828923602739395513833938504428820227)],
      .solve (.binary 0) [(6983,32),(137,2647605320067062729837829763228234483041746420559696671245925390433995479617947465124014699919958318770400144)],
      .solve (.binary 2) [(6983,3938),(1747,1773578980695)],
      .solve (.binary 0) [(6983,6803),(241,696443262171491982980903389014929994810083761688678278108466405302791)],
      .solve (.binary 1) [(6983,2066),(233,14184196400218550773434880431307144023965610037221691080680970836694947)]] (by decide +kernel)
  have b6991 : Scope 6991 6999 :=
    certify 6991 [
      .power 6991 0,
      .solve (.binary 4) [(6991,4078)],
      .solve (.binary 0) [(6991,2642),(37,64932034841196141405488598665982883827197527598426270464107753177957993526349436144894167639731290197899879196754986827422460909283827958924868687228327241806338184456923694889731645131875540004219641364041987852645518354205040019962578941891288365894788243082840357893482633896711347312556686015)],
      .solve (.binary 1) [(6991,573),(269,608711080622418343816170662284762308421137502229500329549606555)],
      .solve (.binary 0) [(6991,3333),(1399,5197343083048166)],
      .solve (.binary 2) [(6991,6056),(53,333320954039621055682529228028961013993927064390125152489884082591890926791932906432840698399180052387338494233599976689872469179928332132007211945088771431018748548930628035817738650691525444608026739689013175851141152166426580)],
      .power 6997 0,
      .solve (.binary 1) [(6997,583)]] (by decide +kernel)
  have b6999 : Scope 6999 7001 :=
    certify 6999 [
      .solve (.binary 0) [(6997,1383),(2333,7705649629)],
      .solve (.binary 3) [(6997,4838)]] (by decide +kernel)
  exact (append (append (append (append (append b6751 b6759) (append b6767 b6775)) (append (append b6783 b6791) (append b6799 b6807))) (append (append (append b6815 b6823) (append b6831 b6839)) (append (append b6847 b6855) (append b6863 b6871)))) (append (append (append (append b6879 b6887) (append b6895 b6903)) (append (append b6911 b6919) (append b6927 b6935))) (append (append (append b6943 b6951) (append b6959 b6967)) (append (append b6975 b6983) (append b6991 b6999)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block7001 : Scope 7001 7251 := by
  have b7001 : Scope 7001 7009 :=
    certify 7001 [
      .power 7001 0,
      .solve (.binary 1) [(7001,2917)],
      .solve (.binary 0) [(7001,6907),(149,901090592903225321579089814601040806950615422800904759228513996320142489324896899513392217090477039726)],
      .solve (.binary 2) [(7001,2668)],
      .solve (.binary 0) [(7001,6553),(467,5513979244889643799363999650724208303288)],
      .solve (.binary 1) [(7001,368),(113,19191460711957611669900582869957672801652876104898308411077714216079710646646711488644841678416752888181676337730678696470313352)],
      .solve (.one 137) [(7001,1264),(113,19451960801318561681255732097859120985369412928759603108260060831939084580328923875700715126170739710053394339687176302689263976)],
      .solve (.binary 5) [(7001,2683)]] (by decide +kernel)
  have b7009 : Scope 7009 7017 :=
    certify 7009 [
      .solve (.binary 0) [(7001,1215),(163,91350960832118608660101894589083831418860668941878914691614875390968285358244402596171509921390)],
      .solve (.binary 1) [(7001,2110),(701,15474606891006539544442318721)],
      .solve (.binary 0) [(7001,2973),(41,544497800676167650403243772706539978892678632196211879714375703646108149316014724992833330961263734026011606924623010987865547660193918871977561679509106964133913128377080079171677579004024986908360692110705301929096587981559316206380636908614646190350839230438254472521733434)],
      .solve (.binary 2) [(7001,1879),(1753,5653942775376)],
      .power 7013 0,
      .solve (.binary 1) [(7013,2922)],
      .solve (.binary 0) [(7013,6967),(23,19385698057251566837306739510298781675656918685606891522587096067635447428195573321319556744343942117800688485722733880165853182418223017718683701332620005354848045602176983183828146456563782252198834502831543512293392512943556781175936856783479286185398047895356017760484319271076374525684274947279048239519979251011949377811408317034306819835710159481372199761907361461795289414692668631875450889288820134588540638)],
      .solve (.binary 3) [(7013,3957)]] (by decide +kernel)
  have b7017 : Scope 7017 7025 :=
    certify 7017 [
      .solve (.binary 0) [(7013,4990),(2339,9800827857)],
      .solve (.binary 1) [(7013,3236),(29,474693891011738727203723432498243504738658438905394988074338673403742606193504247206023044847621096570613075656671449052061678716852021104719376832712008741034841639286278315209229612147374011244640044121324123565389256691537044466796601203827691463453022660436117516873726016160793793337892236811799789244673285135037375127956980256129782959500280576816)],
      .power 7019 0,
      .solve (.binary 2) [(7019,6434)],
      .solve (.binary 0) [(7019,2218),(59,4657014068116844741500537191250414161518770908321104274077422374784398145558496617000162642032664899009806358948677114135997091268950067852037665500676278459224483257969724321590367673598630236757238713665566337)],
      .solve (.binary 1) [(7019,5356),(3511,11415517)],
      .solve (.binary 0) [(7019,2026),(2341,6413028559)],
      .solve (.binary 4) [(7019,2702)]] (by decide +kernel)
  have b7025 : Scope 7025 7033 :=
    certify 7025 [
      .solve (.binary 0) [(7019,1196),(281,5324180180455263909301640459757012157459326683297773382256967)],
      .solve (.binary 1) [(7019,6281),(1171,1793256709289751807)],
      .power 7027 0,
      .solve (.binary 2) [(7027,4099)],
      .solve (.binary 0) [(7027,6707),(71,1020248441282055177333081804262801035856679696015492345152956150637869650455568819864351508330291249206137892063267804049316796640187042492496872250971531033728829687679168666633590983)],
      .solve (.binary 1) [(7027,3087),(37,4509319607154935947471244301105947311061593542546983665041990396253325820752280854818857517200791638117736891816127240737149889119885731750641827014219140214940429404240970434314747903158738038171900615448714589409542084339094703925976647166104275269245787830608575437973561370406073387869205266092)],
      .solve (.binary 0) [(7027,5190),(89,4513157706322636876921434528571752180156380623789352979330781309093059853885664390588839513544477972075367459772146700373468044905328535835102082087230010)],
      .solve (.binary 3) [(7027,2402)]] (by decide +kernel)
  have b7033 : Scope 7033 7041 :=
    certify 7033 [
      .solve (.binary 0) [(7027,4926),(541,117664346875922184410345989919162050)],
      .solve (.binary 1) [(7027,2584),(3517,3007801)],
      .solve (.binary 0) [(7027,3411),(67,457053993535793942981464707171151826214334833094807795607269914419757127536114782515085859752643141376049940726561808846687352848345318631547581229531432972573957460157675966442119516472227040)],
      .solve (.binary 2) [(7027,3749),(1759,7350557109623)],
      .solve (.binary 0) [(7027,3293),(227,10319452016972347593996363861798726885970028238078029079817280434809373090)],
      .solve (.binary 1) [(7027,167),(23,63695865045255148179722144105268732862819608380466825788827176522910445921821216357045097645290841722480751760945582855261639197812073036942198025935836157124985365256913673990818432293986478027871510660904654677608459710417578630093356392324471254800179772623532884044263451270081781331120495378772400151846123004913991339593467838399362525126262883464371915743416728668917280867592787172781566682805017317281511141)],
      .power 7039 0,
      .solve (.binary 7) [(7039,4106)]] (by decide +kernel)
  have b7041 : Scope 7041 7049 :=
    certify 7041 [
      .solve (.binary 0) [(7039,5379),(2347,11114941106)],
      .solve (.binary 1) [(7039,6993),(503,1503781621470487421418643846508119035)],
      .power 7043 0,
      .solve (.binary 2) [(7043,6456)],
      .solve (.binary 0) [(7043,5314),(1409,2298747093451189)],
      .solve (.binary 1) [(7043,4664),(271,1579754140159368254813248254805312273643659791274676705959920258)],
      .solve (.binary 0) [(7043,109),(29,7766382120895004680346847279091634993365478679376598824164554421477759793837173148415382287649490860241615507472992790397738215111685172186010123510178905376225524633211482173932798354177087873967118623619089406438890747419071511933283861183785906840280355774941390236416893048520843911827439843761071143027434653975253554098544109138485694518584114287295)],
      .solve (.binary 3) [(7043,6773)]] (by decide +kernel)
  have b7049 : Scope 7049 7057 :=
    certify 7049 [
      .solve (.binary 0) [(7043,2585),(53,7757807706224890276750729238682799288569223119418369887186221111700340499787449682709714999391769166114731569210410134146595334246292733271954867414835743567629618310016026268629030293260264553624834837159734513843668468101335746)],
      .solve (.binary 1) [(7043,6419),(47,48202863341166469165161695131969716562513435977456951758562206853774459762887616783397052113108686004535349259374264941968584384377376472830303735410514916776582132577011721096644998910395518404687780520572838187377546660009073540943559794159919721837)],
      .solve (.binary 0) [(7043,3618),(641,6346945164296638026683066076674)],
      .solve (.binary 2) [(7043,2652),(43,1260248820047617466237202612972749993966342985909273381401331645348369388149287437911622148191587416554810309840548647083410461297821566545443008559351897783340825014311717625430525560137308827072028241812590766894144931934408085829804282590415091600917132491286650159)],
      .solve (.binary 0) [(7043,2022),(2351,11357723604)],
      .solve (.binary 1) [(7043,6503),(3527,2913879)],
      .solve (.binary 0) [(7043,95),(83,11365361042854095276241627317970918499746326863889682386736941732658286888678734446929230676124923429721011105414044517805556529463174115025525476195835257194357026)],
      .solve (.binary 4) [(7043,520)]] (by decide +kernel)
  have b7057 : Scope 7057 7065 :=
    certify 7057 [
      .power 7057 0,
      .solve (.binary 1) [(7057,588)],
      .solve (.binary 0) [(7057,4600),(181,1795442945151329578843996570318928770606755728676125559019225456413741091834237781122794)],
      .solve (.binary 2) [(7057,3290)],
      .solve (.binary 0) [(7057,6247),(307,131819063132944273240885358159111001862159078170960135376)],
      .solve (.binary 1) [(7057,6026),(107,17067300861377733092216863204402180940113200160499879932772611419858423302907351997170428088797455573575159004069124444718160676079909)],
      .solve (.binary 0) [(7057,5606),(1009,480607967586910354845)],
      .solve (.binary 3) [(7057,6064)]] (by decide +kernel)
  have b7065 : Scope 7065 7073 :=
    certify 7065 [
      .solve (.binary 0) [(7057,5932),(157,312684540836833268679280548703411547799621834220564271066487627812463052869651309763894154936546030)],
      .solve (.binary 1) [(7057,3294),(3533,9440135)],
      .solve (.binary 0) [(7057,1465),(191,964807419820777124801098132071179333084046722867408061952613219952367637155037366098)],
      .solve (.binary 2) [(7057,2748),(31,5142386800305265210829483044941101683836988626778289546326306978985058414443530477961670781309701104170907994933608637558513920437690864410379590250111174807787270051935245101780320588018439869258943161938784330358084250640419377696926955733563197265371784799577738820894980453474365175362134447699240547589974820271481149829534981806664731)],
      .power 7069 0,
      .solve (.binary 1) [(7069,589)],
      .solve (.binary 0) [(7069,4850),(2357,10198262051)],
      .solve (.binary 5) [(7069,1319)]] (by decide +kernel)
  have b7073 : Scope 7073 7081 :=
    certify 7073 [
      .solve (.binary 0) [(7069,3049),(643,4129136249275936731247443063206)],
      .solve (.binary 1) [(7069,808),(131,40741982046246773090008334759054362657247667260074523039891481789416793545141756951040479923948394463254628385019)],
      .solve (.binary 0) [(7069,6529),(283,11530868933954583149893834920964711300038482067606011108491940)],
      .solve (.binary 2) [(7069,1794),(61,534446668487983469372442906546402843861993755664965445165587826607668596086940377075858691794772199768133688527967663048632520196559492624621566822382965704771193564710063978117922836552180630356664460454185)],
      .solve (.binary 0) [(7069,4092),(337,88423491390882386542460671573962207091194081864148581)],
      .solve (.binary 1) [(7069,2076),(3539,3145646)],
      .power 7079 0,
      .solve (.binary 3) [(7079,6489)]] (by decide +kernel)
  have b7081 : Scope 7081 7089 :=
    certify 7081 [
      .solve (.binary 0) [(7079,6367),(97,8368085917330713688285214813346408182449597403725016287079850942645283222852984877989159204633911166264393876872393841031766455229252216445618606)],
      .solve (.binary 1) [(7079,4756),(3541,12467870)],
      .solve (.binary 0) [(7079,3415),(787,29740850583910463363114681)],
      .solve (.binary 2) [(7079,6447),(23,44926816811919964516097352308921771262294011397606964417941838009267984237135494357205796200760450069510061048569087743008058492460005803252708267002869099618648728144083178439129120247963265679668631538889542310360577894981395418752592672600564649695956988790858774955664598684506913142413135270826035444916421112463163992273270511282198743742588092493095437957899090099497360930154036010504847480248351792758837015025)],
      .solve (.binary 0) [(7079,1313),(109,2335735824446904390535777395977666393212219649408019752611518651740722930210906876858514664484625011056234494288240666137962004065240)],
      .solve (.binary 1) [(7079,854),(1181,375272724501696971)],
      .solve (.binary 0) [(7079,963),(373,485891681856931055580209349719107015906225429473)],
      .solve (.binary 4) [(7079,3312)]] (by decide +kernel)
  have b7089 : Scope 7089 7097 :=
    certify 7089 [
      .solve (.binary 0) [(7079,6082),(139,8301496086660105845313471786617134730001674434706336302943539892089101400083736333208427642385709265571827455)],
      .solve (.binary 1) [(7079,3125),(709,17462840793402925488961057359)],
      .solve (.binary 0) [(7079,4755),(1013,660826204830314020933)],
      .solve (.binary 2) [(7079,636),(197,4163855105949163703010104516752575659888389103792024766482019852126590234084382431)],
      .solve (.binary 0) [(7079,1506),(173,22283066241890433562579680684991052330893916063435588118784691466147597261807870965414631494)],
      .solve (.binary 1) [(7079,6011),(3547,11193505)],
      .solve (.binary 0) [(7079,6120),(43,201279740116176618179013590368672925053524643074918912223503453198457231925582243368908993371395611007117794838783578434187214313551428677858025711364267910857699812075047665959200857450716851801308056800600178513409781185919547829424278407668213917851811601353528498418)],
      .solve (.binary 3) [(7079,2899),(887,70086198195713818778239)]] (by decide +kernel)
  have b7097 : Scope 7097 7105 :=
    certify 7097 [
      .solve (.binary 0) [(7079,1346),(151,579651664456161994520808670910244127572451758389210810071476692370945667695885561729859913656072425238)],
      .solve (.binary 1) [(7079,682),(151,433466771655207793037527771841313672393061096140349606908024497198848171924702664276124906301595176305)],
      .solve (.binary 0) [(7079,3076),(229,10643004402079754965888429692909164728874735887943499114809414584400950107)],
      .solve (.binary 2) [(7079,151),(71,18303533551737331855797235185895135427030720373494524353340132776714759693233248074100154797227990534002058429939446930659883149322272887560803042463956555690524795608886025588017210754)],
      .solve (.binary 0) [(7079,6570),(263,187449912863839317423839233904413993348707358492683936943941883027)],
      .solve (.binary 1) [(7079,5976),(67,1093664913288276489510080609955876366054836591897050133286701866674429073414359826557086017386339554713040115764416639127784181489163923203779376959075702499829021935015428366211941621855081874)],
      .power 7103 0,
      .solve (.binary 6) [(7103,6511)]] (by decide +kernel)
  have b7105 : Scope 7105 7113 :=
    certify 7105 [
      .solve (.binary 0) [(7103,3391),(29,9643939133008228599362682802463068020154468599244563268030648626955805412144902052097549070265492704329621477634746058617515181820790618356978623144945445692333370317171147031717997637757677460250418106544629461889610485841021844412904334832182641118666543010780261551489142402690732798001844227776344244515271956304935135000607375560256638799612842356755144)],
      .solve (.binary 1) [(7103,6692),(19,944290881438046814131171497895083039736141823579440708047900183495517242953359774273622544657731674912803278849345445343000015362965204788309932534094552827888224432649280263353707665052135329068531122958131597640886145214347543964813989158910241146556397883494363474039625972025403662469166246240241053304972872905726700894229894740595999131193777925207921867134659402028638850056730075198969340801092043885985817506007165151898595905816497328463261287222829965624820910638151)],
      .solve (.binary 0) [(7103,4232),(103,1119495981542332426007011779268338760261675811870530907392565192323128415523636518337691053083905395338484460012982976849285008413005473788)],
      .solve (.binary 2) [(7103,5406),(1777,6423106227312)],
      .power 7109 0,
      .solve (.binary 1) [(7109,2962)],
      .solve (.binary 0) [(7109,802),(547,174106922243349466260989048174873244)],
      .solve (.binary 3) [(7109,4452)]] (by decide +kernel)
  have b7113 : Scope 7113 7121 :=
    certify 7113 [
      .solve (.binary 0) [(7109,2675),(2371,220007945)],
      .solve (.binary 1) [(7109,1520),(3557,9075924)],
      .solve (.binary 0) [(7109,6196),(1423,2200483461769557)],
      .solve (.binary 2) [(7109,3720),(593,1179537757686490435575941373070313)],
      .solve (.binary 0) [(7109,2407),(647,5712288122567552545086746547351)],
      .solve (.binary 1) [(7109,1417),(3559,2092582)],
      .solve (.binary 0) [(7109,1225),(113,449356814327651649245230140696899474031149683497997449744143513211610550343590487163238288372500470212501056710426416302074079189)],
      .solve (.binary 4) [(7109,5363)]] (by decide +kernel)
  have b7121 : Scope 7121 7129 :=
    certify 7121 [
      .power 7121 0,
      .solve (.binary 1) [(7121,2967)],
      .solve (.binary 0) [(7121,827),(419,187000371392573853142934350862478505558073279)],
      .solve (.binary 2) [(7121,5870)],
      .solve (.binary 0) [(7121,3849),(19,143528136973592108443494706021062372995827759141042397788184085588133018711681773674378838495599589796527769049314038160936994064906384853350970799193245587919805386815918355033049374065782337612475794291103169347263875382490382189603876022580977083458832490464164932143946008898210334505442292254706606295255651810322129595620958485990327673244525606730146818543127843908755221860565818463379304572134570675411837299096784787706834079178621965690712077772709043765143813259069823)],
      .solve (.binary 1) [(7121,4982),(509,38703308105965549134033699191538977023)],
      .power 7127 0,
      .solve (.binary 3) [(7127,6533)]] (by decide +kernel)
  have b7129 : Scope 7129 7137 :=
    certify 7129 [
      .power 7129 0,
      .solve (.binary 1) [(7129,594)],
      .solve (.binary 0) [(7129,5065),(2377,5828684979)],
      .solve (.binary 2) [(7129,134)],
      .solve (.binary 0) [(7129,4576),(1019,918364647426019709952)],
      .solve (.binary 1) [(7129,6931),(41,35215969604053489475035277780845823822523766354411287799438892399893525433352451722017666812293419791262836452368353044326148881913655536211929203777088832317437052494656623430895627787041791803029129697415194572081319654271751348814862342775395424583632078385467182351430821033702)],
      .solve (.binary 0) [(7129,6219),(1427,5377852978986164)],
      .solve (.binary 5) [(7129,5364)]] (by decide +kernel)
  have b7137 : Scope 7137 7145 :=
    certify 7137 [
      .solve (.binary 0) [(7129,925),(61,21316199816232263759200895926485374964803366283126308114520619236492177625822815207476515179365971844793373038188898669349955092763147814637358751907321549987039721631212888404504863603280395569492372945860406)],
      .solve (.binary 1) [(7129,5520),(83,820211426580257621848841428225565275323251227329849013698641526265474232559749614431288214702748065449678431331668689169386095485084799374977148342612943752933442572)],
      .solve (.binary 0) [(7129,6849),(59,9284168457796940302011453291098105079296039109053561467809289511989296326536647579220736005948767417196533683391713363034909364180366443847264695087729991805855031040485996382320096945134761626697034831046910804523)],
      .solve (.binary 2) [(7129,5882),(17,723019804152055929393571156459825232895836315534948295842610427799672214818709088697150240543921666733060952123391741331134078485371141959669190494470618699004404875866042067500996125578316157834963010493403565882194236127400528847029963127188228160555219143700691975307137703630352056082559976501096440593464277929527239330110931842294635975554120324173933745909092958333202102748217374658758341093018137814936568357603213111707982020928840519549648733699425634823006472212095248663364605995713907842543735601080996)],
      .solve (.binary 0) [(7129,3394),(193,2933263761178350840965350679138137561057359909568100071181202116680749022623991157059)],
      .solve (.binary 1) [(7129,914),(3571,10400653)],
      .solve (.binary 0) [(7129,5841),(2381,11591988650)],
      .solve (.binary 3) [(7129,6984),(47,14499294604444789371202189976491883253119533590743587432182191090622081825736450243359312142183514912971935096145618063930571025017968347402314806304295353815749426337107095403687419096736142678767054348641419039081930613655428364828370690925420569305944)]] (by decide +kernel)
  have b7145 : Scope 7145 7153 :=
    certify 7145 [
      .solve (.binary 0) [(7129,1969),(1429,4165431744148543)],
      .solve (.binary 1) [(7129,769),(397,29788759574746143194075004995944030513480746354)],
      .solve (.binary 0) [(7129,501),(1021,456572340607599626619)],
      .solve (.binary 2) [(7129,5475),(1787,9055546193323)],
      .solve (.binary 0) [(7129,438),(2383,7291721041)],
      .solve (.binary 1) [(7129,5195),(2383,12146868550)],
      .power 7151 0,
      .solve (.binary 4) [(7151,6555)]] (by decide +kernel)
  have b7153 : Scope 7153 7161 :=
    certify 7153 [
      .solve (.binary 0) [(7151,3231),(311,1314870068869610340926873943278239496727304454520356691494)],
      .solve (.binary 1) [(7151,3718),(73,51933098788380788677399835382531248393334488805570040749297570512640142339781057416175946031512658292812266561240436902141651511134309479087283604376450616703234181760841080112892587)],
      .solve (.binary 0) [(7151,1850),(53,28242775632075505807307428051237975719803076315917365740146248650397075264589483842954869948000304836863473412693389763671377976512110539609276887669717861663156120997697351583029991934684218673198701394514762577645080852430563003580)],
      .solve (.binary 2) [(7151,3158),(1789,1100761367953)],
      .solve (.binary 0) [(7151,1025),(421,107829487420796883125069696664711014085546591)],
      .solve (.binary 1) [(7151,3093),(1193,285589112144022257)],
      .power 7159 0,
      .solve (.binary 3) [(7159,4176)]] (by decide +kernel)
  have b7161 : Scope 7161 7169 :=
    certify 7161 [
      .solve (.binary 0) [(7159,5485),(31,200688407324687798439694772505055780768595978435131104452418452992152298583120132417824152618525822190755105333716739944111916405323773123023149701407131898974607737982180007882132687008644807147218225453630054908844566411518043014001140160245800058194758434185303465259068285489068694479607208509167085842374497429826956053558142459248225072468)],
      .solve (.binary 1) [(7159,5178),(3581,1394538)],
      .solve (.binary 0) [(7159,3900),(29,8055250219368476477595399662169839731047562346255099112587716149714938745933475503534508824567295904657356021875305684645245808059516333352757979485194594498475288720199666454175531551434381449494073667554169631596185987092106872763569679419013662223663818133832586953108893162285548978348949592924098981408403127912898847574372680188061593793038039020895415929)],
      .solve (.binary 2) [(7159,4578),(199,23339144061190686617640371640893653287985094218699657566733151233798214754981190059)],
      .solve (.binary 0) [(7159,2723),(1433,4675825033223041)],
      .solve (.binary 1) [(7159,912),(3583,759069)],
      .solve (.binary 0) [(7159,3063),(2389,13593402723)],
      .solve (.binary 10) [(7159,6383)]] (by decide +kernel)
  have b7169 : Scope 7169 7177 :=
    certify 7169 [
      .solve (.binary 0) [(7159,4057),(67,1758613179962602925535276263534025926938743310436697355765267563935463746821453942074460081242402316351816763546665148509984728793319415185559181523695303791525741849559810975889605129168464028174)],
      .solve (.binary 1) [(7159,2003),(239,221453068119179080017055873319154688959097288335835719404221977461620289)],
      .solve (.binary 0) [(7159,1269),(101,13645990905088609248221474128216148730798795872062607157612607174038852202571480616058039713354232337102459243656623287318889933488698278885645)],
      .solve (.binary 2) [(7159,4860),(163,3713625122771417141891658122844957857989363986690961819509022029559217050209100954894464648253857)],
      .solve (.binary 0) [(7159,2059),(797,61455447300125218960602044)],
      .solve (.binary 1) [(7159,359),(211,8771683762802250900860872693496138695595229921696431795180634961658360375632945)],
      .solve (.binary 0) [(7159,6317),(41,572728159117932820162159142381205207034788302753158163618520693617230198776537225862907626318909315882175181244154675817953374865520329143804213300613988681489961929719229801117333036999599783136815943758650308863624483460499884591907663394126902115874624893770280113502853812880164)],
      .solve (.binary 3) [(7159,1178),(41,1216148885508244453534015984972176420298433879597461392652742223403750291720955453289169083456502984721269976045662274842882950727335714279239991423558229824723815651550102272819251518098280738739264240246828995596405856598339106744898493790602601744503613075754648403975568489066480)]] (by decide +kernel)
  have b7177 : Scope 7177 7185 :=
    certify 7177 [
      .power 7177 0,
      .solve (.binary 1) [(7177,598)],
      .solve (.binary 0) [(7177,3068),(2393,1114836117)],
      .solve (.binary 2) [(7177,4427)],
      .solve (.binary 0) [(7177,4341),(167,186861308728456568337297801289462596602788317802068644374819382620761066757753968046993872425801)],
      .solve (.binary 1) [(7177,5388),(19,1968917603432819625954787012962007330281856773581841208189256517290333828757083762006716681122997668315440857135672166523281306938359042385409669099954046355926521297408239921210221788145804114803324789124345144257075441653465653665996894007671594721862220066201094823879406248240540622411147027537114346050171213796945086998735774033100505172845252452765347358710314272134613879786405944058471392383414717178657545316247977608748268416765331276237275927173974484754178921953194269017)],
      .solve (.binary 0) [(7177,6840),(653,5158103011108223476977029727994)],
      .solve (.binary 4) [(7177,5695)]] (by decide +kernel)
  have b7185 : Scope 7185 7193 :=
    certify 7185 [
      .solve (.binary 0) [(7177,57),(479,5815190200615572471172140338883328771442)],
      .solve (.binary 1) [(7177,2724),(3593,1788962)],
      .power 7187 0,
      .solve (.binary 2) [(7187,6588)],
      .solve (.binary 0) [(7187,1580),(79,33274417743005997495672468477836262351119577592268677401576721420338704938994594506941274996576126532247088425274757758069303508298001876223681784798561449398096225012174084)],
      .solve (.binary 1) [(7187,1442),(719,34024828947489140927657335757)],
      .solve (.binary 0) [(7187,4831),(47,4789065867851720187691616101496822884556105636773269806085613254149700728067825033341027983571635594039515741182204381819721528036147883057598972168279836618402109590580125434014738260490022831644903556205916961517531988571438032350587697527366156949923921)],
      .solve (.binary 3) [(7187,5500)]] (by decide +kernel)
  have b7193 : Scope 7193 7201 :=
    certify 7193 [
      .power 7193 0,
      .solve (.binary 1) [(7193,2997)],
      .solve (.binary 0) [(7193,1105),(1439,4070008776890420)],
      .solve (.binary 2) [(7193,1795)],
      .solve (.binary 0) [(7193,2862),(2399,2538909923)],
      .solve (.binary 1) [(7193,868),(61,4436277349989985245885457046347368036792606464993794614157733188384819908086060649544283758493973836280849013796088031553264666609064721170418742667816043415318023637126825381998241363170510657115472668061688083)],
      .solve (.binary 0) [(7193,3959),(313,580858079979820915520166221452223128458950227172091245461)],
      .solve (.binary 5) [(7193,5192)]] (by decide +kernel)
  have b7201 : Scope 7201 7209 :=
    certify 7201 [
      .solve (.binary 0) [(7193,402),(379,1110704393380932582726868987019844912507328920771)],
      .solve (.binary 1) [(7193,6026),(277,2258420215522661075767208232674563872649186372981556996576876111)],
      .solve (.binary 0) [(7193,2486),(13,29966880968276923954300905908368989088107121264707649794710151887409711206511354112433239154214734765524732181070145286244171009959516089665474704968099927291728969231387718124204400678922258603498045302971663357982224532379356221191007215596831510707843403102745829906755023955954396599366901748384667555167873641258247560870323170263306523725279218054921910483359840142577603490636455553755396408847405702318485080352773763184410295394473723129424531253853173592393576443944329782458731514771564443730388139022429306183319894157040302972701688641822500748051158425170811088325547652258080655498411544717043135186460),(7,310)],
      .solve (.binary 2) [(7193,4132),(1801,7393185574124)],
      .solve (.binary 0) [(7193,6736),(131,39287986832513122603509408153128583497250577281430817334028491690694665218183703709100343924391572165498975607477135)],
      .solve (.binary 1) [(7193,4633),(1201,941127587457016716)],
      .power 7207 0,
      .solve (.binary 3) [(7207,4204)]] (by decide +kernel)
  have b7209 : Scope 7209 7217 :=
    certify 7209 [
      .solve (.binary 0) [(7207,2422),(89,45579620794521548545170720698541482499248830924320217810330876405390412513046615766314357980908781125128057289045800180045776733756894335667709057729378564746)],
      .solve (.binary 1) [(7207,4053),(103,46123234439544095951488885305855556754029745782861440956606342806042554536428372054213672291740629226442063141113981326294594344564578860680)],
      .power 7211 0,
      .solve (.binary 2) [(7211,6610)],
      .power 7213 0,
      .solve (.binary 1) [(7213,601)],
      .solve (.binary 0) [(7213,7058),(37,210409728297211024839362985776018471838761713349367533001103839811332754610846702973069591548390666714971121834364777466227745585562633909134502116040014758905499483440111522994605574694055920687508823157764639431156272656277092421495285081976539125194354882791565623540422032829000526036452796033856638362)],
      .solve (.binary 4) [(7213,6021)]] (by decide +kernel)
  have b7217 : Scope 7217 7225 :=
    certify 7217 [
      .solve (.binary 0) [(7213,356),(1031,413795488006815207506)],
      .solve (.binary 1) [(7213,2392),(401,56662172007343209047274092937196641952811561790)],
      .power 7219 0,
      .solve (.binary 2) [(7219,4211)],
      .solve (.binary 0) [(7219,1552),(83,23878185609120319185739754467250832948731281150272552786205063942709002600433504130045144837864109472718615941308432223112776673862882981006092973466396529000901573146)],
      .solve (.binary 1) [(7219,3545),(157,86259473431790750091695798913516533486193330524457380315673281475617557266388650071320178937314952994)],
      .solve (.binary 0) [(7219,2600),(233,20492965854916426616267099254784598159633088465012209891450442142204486560)],
      .solve (.binary 3) [(7219,2946)]] (by decide +kernel)
  have b7225 : Scope 7225 7233 :=
    certify 7225 [
      .solve (.two 53 [44,12,49,46,27,23,43,24,26,39,10,0,5,20,15,13,16,52,24,22,41,5,23,6,46,33,14,5,39,9,15,27,50,4,29,1,49,39,9,35,20,8,25,48,11,9,3,1,20,12,41,15,21,20,33,3,9,42,5,22,32,18,5,42,48,16,52,3,50,13,41,19,23,39,48,36,10,23,44,16,7,39,14,39,47,46,1,49,14,36,8,2,2,28,43,42,37,10,29,4,51,45,33,36,15,17,14,24,15,35,8,13,2,9,2,33,42,45,32,4,43,0,24,23,28,41,39,2,20,17,38,45,51,2,14,18] [34,6,5,38,45,52,44,26,49,1,3,34,29,38,34,18,46]) [(7219,4621),(233,3292565579938893720500019501285465284066678657248777816754627863752676843)],
      .solve (.binary 1) [(7219,6476),(3613,2381952)],
      .solve (.binary 0) [(7219,5740),(73,18505372666105385274511666317387003872076269298300706040725053765418175641975025144803258341926548591609277716450646628668669325781338213627986745756939915887739947290817641029462551573)],
      .solve (.binary 2) [(7219,2561),(139,1201995078026934677050086278511638488569672659659904478208667200578171301652071765464730576061846991166798614536)],
      .power 7229 0,
      .solve (.binary 1) [(7229,3012)],
      .solve (.binary 0) [(7229,242),(1033,451827958027671928112)],
      .solve (.binary 6) [(7229,6107)]] (by decide +kernel)
  have b7233 : Scope 7233 7241 :=
    certify 7233 [
      .solve (.binary 0) [(7229,6484),(2411,13120583348)],
      .solve (.binary 1) [(7229,5057),(3617,9359952)],
      .solve (.binary 0) [(7229,199),(1447,3982487350259897)],
      .solve (.binary 2) [(7229,5837),(67,78551388704995981624667451992283991538170297248350462850305451364975218076648765097395920192123601160461656310687047019683228794091149137669028702845212422995867662999764606915200655578490702451197)],
      .power 7237 0,
      .solve (.binary 1) [(7237,603)],
      .solve (.binary 0) [(7237,6405),(127,673656850166351271865979456691887677791097769042531225618150352904738284574577524310747492429623124242607542692857155841)],
      .solve (.binary 3) [(7237,5905)]] (by decide +kernel)
  have b7241 : Scope 7241 7249 :=
    certify 7241 [
      .solve (.binary 0) [(7237,1718),(557,359382629291015070125051807252472745)],
      .solve (.binary 1) [(7237,1549),(71,498683494187192507664381327268900267901953332586182940922899559098990786455954655338918803402346050960310407586832096144625471094473092068510855040429549600597551922138328667275506920164181)],
      .power 7243 0,
      .solve (.binary 2) [(7243,4225)],
      .solve (.one 373) [(7243,437),(1811,10499422080215)],
      .solve (.binary 1) [(7243,226),(3623,1625764)],
      .power 7247 0,
      .solve (.binary 4) [(7247,6643)]] (by decide +kernel)
  have b7249 : Scope 7249 7251 :=
    certify 7249 [
      .solve (.binary 0) [(7247,2417),(659,3422280960264932248515645248370)],
      .solve (.binary 1) [(7247,3895),(29,260528816258218913703954977998006779612295732917501936121469241420865389411697586734969933090313645988406808256726374123315553447648074630849636973830724322394946251381169372835813174464743637666423563883504738252907737113432034274889280501308385999662421443535620983735987132357829463466952179876807438525013189466979070994088244174963785771965625699034795573697995)]] (by decide +kernel)
  exact (append (append (append (append (append b7001 b7009) (append b7017 b7025)) (append (append b7033 b7041) (append b7049 b7057))) (append (append (append b7065 b7073) (append b7081 b7089)) (append (append b7097 b7105) (append b7113 b7121)))) (append (append (append (append b7129 b7137) (append b7145 b7153)) (append (append b7161 b7169) (append b7177 b7185))) (append (append (append b7193 b7201) (append b7209 b7217)) (append (append b7225 b7233) (append b7241 b7249)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block7251 : Scope 7251 7501 := by
  have b7251 : Scope 7251 7259 :=
    certify 7251 [
      .solve (.binary 0) [(7247,5376),(2417,12256238934)],
      .solve (.binary 2) [(7247,4432),(37,3934583806970681230585180298771665042905288432741192550380231178163472628177363566349998117461314683158262788798860463792791446174497058980325567108945534626339404796449234353904459709603392280379422193798408088686000864243709318702230575200055824913487617590054441226716289668083810304988810563541068204078)],
      .power 7253 0,
      .solve (.binary 1) [(7253,3022)],
      .solve (.binary 0) [(7253,4837),(1451,274118759934652)],
      .solve (.binary 3) [(7253,3290)],
      .solve (.binary 0) [(7253,2913),(59,33391363041930145819091209354717241598778530091456661567475929586588456253434422107416697967278422554885720569463428278953604966050260007141510975324908172935368225695905385547676368647014383684152556878595155378658294)],
      .solve (.binary 1) [(7253,3640),(191,6673655802451867576023649907731872483278003643496200530385364852590744357819216031246)]] (by decide +kernel)
  have b7259 : Scope 7259 7267 :=
    certify 7259 [
      .solve (.binary 0) [(7253,6890),(61,261281438406306717240426228798665676097992132489959605869891230855855261042545889939181354720138511029839930640432691243261300453344484707753129785701748547733549241919430876854244950134842189571775641268288126832)],
      .solve (.binary 2) [(7253,4491),(191,226151095172890794587302959116626012737886242718170040464272499167609629162267548637534)],
      .solve (.binary 0) [(7253,6998),(137,27453118476217732005692344010764775375220160310831110152953031908537686147293469284831670401558281489685077712390)],
      .solve (.binary 1) [(7253,4149),(3631,8711942)],
      .solve (.binary 0) [(7253,3658),(269,295947901204919908540614526140364791077951137816420612662610752711)],
      .solve (.binary 5) [(7253,1775)],
      .solve (.binary 0) [(7253,5170),(1453,5065578741194413)],
      .solve (.binary 1) [(7253,1196),(173,8247548035574050581990582769414416269592267015148630874565179303800473888549504241018572386842)]] (by decide +kernel)
  have b7267 : Scope 7267 7275 :=
    certify 7267 [
      .solve (.binary 0) [(7253,4903),(43,238200707350012409448587249843096975941305536089385081902341573308016509283349291289170522204712893089596897118139673150298491771290392131767737526364475743091066618345655387090429242205303276534690454432501116198888496958752928795600468612099910866600846706867378856570681273)],
      .solve (.binary 2) [(7253,4510),(79,800109270902833058143632740546808134463567487877405388649523989553002340688859720134634606740748889025785072773294231953578386883244200370538130782950607341869203363533104679)],
      .solve (.binary 0) [(7253,2287),(2423,5639936875)],
      .solve (.binary 1) [(7253,1518),(727,14342484890297622362777872)],
      .solve (.binary 0) [(7253,387),(661,8322152928949619008978631092800)],
      .solve (.binary 3) [(7253,38),(101,304024650311900632515522548591874490105296536595952809672650451694235890081024433136288618549895143567414416114793785638384605231343369463160683)],
      .solve (.binary 0) [(7253,2223),(1039,89667757913399885296)],
      .solve (.binary 1) [(7253,5293),(3637,13170678)]] (by decide +kernel)
  have b7275 : Scope 7275 7283 :=
    certify 7275 [
      .solve (.binary 0) [(7253,2095),(97,78735320396164685093075586178776354588668261971647377231525696183795582988100476151288015474841615898667695432103367632903537000226989922664304704380)],
      .solve (.binary 2) [(7253,2367),(107,353587335588224729265050133834260674121652513481713444963636683328841980651963308354440497337709666520576892690303710722100947621150786037)],
      .solve (.binary 0) [(7253,1702),(383,3279801024259120032512779811407373505290531052555)],
      .solve (.binary 1) [(7253,1715),(1213,3149206691188153137)],
      .solve (.binary 0) [(7253,448),(251,3442539505475004280895314310698175383371800454975810965742785907938554)],
      .solve (.binary 4) [(7253,3847),(251,1728439425004751896975258519430125377248543581275494066851661840855846)],
      .solve (.binary 0) [(7253,1726),(809,22561025426521885434720167)],
      .solve (.binary 1) [(7253,1160),(331,7332139803055187401551099661213323868243836826482416162)]] (by decide +kernel)
  have b7283 : Scope 7283 7291 :=
    certify 7283 [
      .power 7283 0,
      .solve (.binary 2) [(7283,6676)],
      .solve (.binary 0) [(7283,2446),(47,5879871487573580538387738749001667797626902999839985812972152206565093520940067499096058014836116379163460187254473674146670139587872167485930429897046487137350378033472650695476083183094257529140738737422726563630944942625752789334006596465582005471705226378)],
      .solve (.binary 1) [(7283,5543),(3643,451474)],
      .solve (.binary 0) [(7283,5792),(347,166081348130317617748667355800114783358985035258745047)],
      .solve (.binary 3) [(7283,3276)],
      .solve (.binary 0) [(7283,1748),(197,6567258754116982471501184296604855033890238752990527118080140007985882445415659176741)],
      .solve (.binary 1) [(7283,1726),(197,7374552965801918616837902281286672342414568113579838504157910507692930431649825598599)]] (by decide +kernel)
  have b7291 : Scope 7291 7299 :=
    certify 7291 [
      .solve (.binary 0) [(7283,718),(317,501365950541337070782111155519983138761682463193615850576)],
      .solve (.binary 2) [(7283,6361),(1823,10457939784315)],
      .solve (.one 127) [(7283,2898),(1823,4685766674960)],
      .solve (.binary 1) [(7283,289),(521,64042306553735817334942194493208542534)],
      .solve (.binary 0) [(7283,3219),(1459,3610047994079925)],
      .solve (.binary 7) [(7283,6652)],
      .power 7297 0,
      .solve (.binary 1) [(7297,608)]] (by decide +kernel)
  have b7299 : Scope 7299 7307 :=
    certify 7299 [
      .solve (.binary 0) [(7297,2665),(811,23414445898550309662396646)],
      .solve (.binary 2) [(7297,4775)],
      .solve (.binary 0) [(7297,2368),(149,12216450572976582811504571743114399239425394516541352045293110885803672691509414932677865978373397828090101)],
      .solve (.binary 1) [(7297,1156),(1217,2605722403712073778)],
      .solve (.binary 0) [(7297,1339),(109,23912990039899439959365405438917276047769524539099988794636864629461193974014715769839051384721955890276037163476319626533506398852703445)],
      .solve (.binary 3) [(7297,2562)],
      .solve (.binary 0) [(7297,2013),(487,14357117232513783812812536950000338200249)],
      .solve (.binary 1) [(7297,2490),(281,875398599440745955425818397688856670054205195226142777187027273)]] (by decide +kernel)
  have b7307 : Scope 7307 7315 :=
    certify 7307 [
      .power 7307 0,
      .solve (.binary 2) [(7307,6698)],
      .power 7309 0,
      .solve (.binary 1) [(7309,609)],
      .solve (.binary 0) [(7309,4900),(2437,2413169832)],
      .solve (.binary 4) [(7309,4209)],
      .solve (.binary 0) [(7309,2762),(103,23753465736365209415016775932515611726058124362434767286581737798520817578592921845904757233388309092437889315783117422250825548362100975872398)],
      .solve (.binary 1) [(7309,5763),(103,12221023498671619789695723592675026858539480087119502639996151281170910796506834649763536097255063634446126093936352408844751990136168303385384)]] (by decide +kernel)
  have b7315 : Scope 7315 7323 :=
    certify 7315 [
      .solve (.binary 0) [(7309,2816),(19,616762794696670540622658311647873229661027088835692178240403396842412171702261784970271382923230033556986851459693059055220959108948840735613340413001349453669069877823359000562003512820671063526576991572856217696014289452312440151292521080519159003785928318756068539764162496696830334562781466201087122778460490205280275680450723197318443772026040375765859467119550977203933048650642435807809763479669148043733907393152800293649346111144832365114576648450934780737961494651585569191875628711)],
      .solve (.binary 2) [(7309,226),(59,2821579794416345992346969235955529598942282253120040965105526920307496260128571148703783442766983258129652361595247102383062774381169425734865824155310336513756497747974170705043719660377887660048470353009507862929222024)],
      .solve (.binary 0) [(7309,7187),(271,158876671241671918148103994800214008496975626736350310878030008220)],
      .solve (.binary 1) [(7309,5070),(3659,4507985)],
      .solve (.binary 0) [(7309,2672),(563,357325348581503969117611559963924631)],
      .solve (.binary 3) [(7309,4947),(61,17076608295840760448213571382198506687833057230593717394693121779195182315730450991325414414198845141471316772939328840764739622081371649692916919384495373234332289375009533569282905727880193795148099357269909476235)],
      .power 7321 0,
      .solve (.binary 1) [(7321,610)]] (by decide +kernel)
  have b7323 : Scope 7323 7331 :=
    certify 7323 [
      .solve (.binary 0) [(7321,4333),(2441,10349348759)],
      .solve (.binary 2) [(7321,4714)],
      .solve (.binary 0) [(7321,5196),(293,38222201008750546030054314927983989475567879688216297776766178)],
      .solve (.binary 1) [(7321,1238),(37,31392091884621361981942802185440231258213578663486503661863011356616041422465123798609226409410170757067967954451404260659853857268656868527417783598965400279820113101981162214573198420969376379215456417434948641995150982714075392306796683092878983101756837423352125645900915032125651962445109414342382583258049)],
      .solve (.binary 0) [(7321,1637),(431,368494847023258513030736941142821755938301827)],
      .solve (.binary 5) [(7321,2111)],
      .solve (.binary 0) [(7321,6477),(349,494069993404021042070566467453414702511847839552352)],
      .solve (.binary 1) [(7321,613),(349,231182569136013135201638491853599603520088820880829334)]] (by decide +kernel)
  have b7331 : Scope 7331 7339 :=
    certify 7331 [
      .power 7331 0,
      .solve (.binary 2) [(7331,6720)],
      .power 7333 0,
      .solve (.binary 1) [(7333,611)],
      .solve (.binary 0) [(7333,6904),(163,3204263318104031124732675100168580483622863261331040623941423428531277035458767505083409201602177370)],
      .solve (.binary 3) [(7333,7231)],
      .solve (.binary 0) [(7333,1842),(29,3344224856689758727791322270872744709228986784880430974067388437963372442393461367932704803774295570569814944936805958625777048674272821552529862237110413647971114018373379008531512089227018900198018149777616847570643503000931936127830069774609756850611455863740272618312168817335981680566151968326445285615560423620834450115411366195837258970844086270424873678578692372)],
      .solve (.binary 1) [(7333,5485),(1223,2223650423099058784)]] (by decide +kernel)
  have b7339 : Scope 7339 7347 :=
    certify 7339 [
      .solve (.binary 0) [(7333,4248),(179,224248439446638233218951450635877981450258337278767504294925435106844166689878175782536530433)],
      .solve (.binary 2) [(7333,3065),(367,63073465794724426994123965583699531716067992630851)],
      .solve (.binary 0) [(7333,3953),(2447,4351412513)],
      .solve (.binary 1) [(7333,225),(3671,11982621)],
      .solve (.binary 0) [(7333,5097),(1049,797419054890898349293)],
      .solve (.binary 4) [(7333,1915)],
      .solve (.binary 0) [(7333,318),(113,4490481257334540922794851828561530722440306142407692814921876605339477838666504660701855423797228572808027300102716916524939397930760)],
      .solve (.binary 1) [(7333,4241),(3673,400072)]] (by decide +kernel)
  have b7347 : Scope 7347 7355 :=
    certify 7347 [
      .solve (.binary 0) [(7333,5844),(79,288359234700178502140237463994156189245506921784695449231892697563893016027612038974335167146890478424426708538281766619039284385866854263682936463662705227053028518635791528069)],
      .solve (.binary 2) [(7333,1327),(167,10141673786305316864627613191095918225732488301753701875553154275112137166430790437098183790423653)],
      .power 7349 0,
      .solve (.binary 1) [(7349,3062)],
      .power 7351 0,
      .solve (.binary 3) [(7351,4288)],
      .solve (.binary 0) [(7351,6921),(43,1908543467524082761971897241492586209984244962987688667905809811916134882834068656272543083509480054807318659498209840986208167524788389538323039616161000414264427530883271064865609534983908178789317732399024422375410191719383731393762284067309633725148902678142445959996394147645)],
      .solve (.binary 1) [(7351,2481),(3677,3302566)]] (by decide +kernel)
  have b7355 : Scope 7355 7363 :=
    certify 7355 [
      .solve (.binary 0) [(7351,6916),(1471,6450865927907323)],
      .solve (.binary 2) [(7351,4478),(613,184892040245238599545399916122666)],
      .solve (.binary 0) [(7351,4942),(1051,516216051868160799083)],
      .solve (.binary 1) [(7351,3534),(283,2839591234769180185041334301782654826503238510727541142882229588)],
      .solve (.binary 0) [(7351,787),(223,143085501705886622162667047143751216282381388162354863072447668474538995188128)],
      .solve (.binary 6) [(7351,3519)],
      .solve (.binary 0) [(7351,1720),(433,450368226961504292169629334914171618224932439)],
      .solve (.binary 1) [(7351,4813),(409,64225960139438916630402986094945995383819930356)]] (by decide +kernel)
  have b7363 : Scope 7363 7371 :=
    certify 7363 [
      .solve (.binary 0) [(7351,83),(199,4419057359062557338745405354406410290632587848525574558590296056764012529041672053210)],
      .solve (.binary 2) [(7351,1294),(263,32040715543148524924093935108243384506418118628950791202313672349578)],
      .solve (.binary 0) [(7351,1565),(491,10578288414168287425027973314845150653666)],
      .solve (.binary 1) [(7351,3250),(127,73349316366953394906981239437700019773842078643573874831049419192310745521040530687756943351132679717320535495593076429334)],
      .solve (.binary 0) [(7351,6485),(139,11614989862736887558060607868163732897187913453485744582731962454430947316083294335193069463369632489211933967877)],
      .solve (.binary 3) [(7351,3757),(307,63140167856488023254895064725492459343125101326935627311631)],
      .power 7369 0,
      .solve (.binary 1) [(7369,614)]] (by decide +kernel)
  have b7371 : Scope 7371 7379 :=
    certify 7371 [
      .solve (.binary 0) [(7369,673),(13,34289609794518569250656810540060999165919698386784235322389147460527029535734846775452875996707678534089295934476195622357402666349108429800556447845383417178229001460061737134042538593235155392765316160716108050533508402307907891195233204894327082961300629557951457760046383513055747771897387355188192536986986425075909857088589224274086770592157253374742642173331375114904870755013666094550952857913705294773500794484728558021059890513576142918479470296043080457651211622044781755473688089210876337797705915736396279622733791992111755133699295638573353202051941075303574362557965069519500254743178579032062776661907020571894850957)],
      .solve (.binary 2) [(7369,3024)],
      .solve (.binary 0) [(7369,4173),(101,18423893808901178330440666444667594100380969140271281851631861032129046823119986195972028004637422749234519652353754721713456294659167343788120614)],
      .solve (.binary 1) [(7369,447),(1229,918744087439582089)],
      .solve (.binary 0) [(7369,5028),(59,46128274082105646020171580123640271354051766022840989850797612063096142992302056273357352856160081929131678223145635441808132784482696527416339449721870834780796826124772703036077009714940586736734428873750657070765777506)],
      .solve (.binary 4) [(7369,3902)],
      .solve (.binary 0) [(7369,5300),(2459,175375305)],
      .solve (.binary 1) [(7369,966),(31,283609937847502015411786202210098664800629276554048441387564242759989220601183130557054747134305310630212421465919845454344904328519229833896212890615331728972624194038665833355562963061592492107218694528888154207872905998702507569388652532256580538709741722053947357737704300726781794609401903419940612048769982338759574970068633287749276024053749328232)]] (by decide +kernel)
  have b7379 : Scope 7379 7387 :=
    certify 7379 [
      .solve (.binary 0) [(7369,4392),(157,15846222995687244736398565520919542235275684012666725475153414712587235251286703742861237558649946816475)],
      .solve (.binary 2) [(7369,5760),(41,132501282714627932217661994506121965737354370977525568477789786618368278743117002372069401512397079497663273324970414160733857252389905232288213879796585496032189196318712961738318088710548839225711176426492186953828674647135457008915796955575363218112985679639801683833077538144137652229813)],
      .solve (.binary 0) [(7369,482),(61,173612184341047731223504642385684817992969415177702770563865408860412289421755274518008544515979962508564931130923969471562530598333065561904251547474686386695579448059281336764907829105172393543718631497502655963004)],
      .solve (.binary 1) [(7369,6098),(3691,9221958)],
      .solve (.binary 0) [(7369,2441),(107,32855707420053197869339263751781662374984401305392333363281663089102548436987842336344592100631760863378896992380709109696265740676237250928)],
      .solve (.binary 3) [(7369,2539),(71,329496940576748343525748107445198301564292272395440554679955082028224048613558018216767368171422607434373812648486132521343993696179653711519940147889541515082962687528733987479522490935787440)],
      .solve (.binary 0) [(7369,3582),(211,880830958327877957960183577618347188988781044294661626402781742381958917377256708)],
      .solve (.binary 1) [(7369,3644),(1231,178007944106411154)]] (by decide +kernel)
  have b7387 : Scope 7387 7395 :=
    certify 7387 [
      .solve (.binary 0) [(7369,6324),(89,538014694114094002705854768189003496051329396492491643940155809265478563676282110148603867502448824060820094418880630060496572323769798806054116658107263866783876)],
      .solve (.binary 2) [(7369,733),(1847,3770025225208)],
      .solve (.binary 0) [(7369,5403),(821,137230252029027100049354634)],
      .solve (.binary 1) [(7369,4541),(739,905663858924809464086583783)],
      .solve (.binary 0) [(7369,650),(389,4998476529698981434171380397251110986493415478285)],
      .solve (.binary 5) [(7369,2643)],
      .power 7393 0,
      .solve (.binary 1) [(7393,616)]] (by decide +kernel)
  have b7395 : Scope 7395 7403 :=
    certify 7395 [
      .solve (.binary 0) [(7393,1601),(29,1406246552220932730846667546164210814230397059626799371258780857887357191104976354363072983841677245804368542834025729377240255452425641084738835402508136300543527142673488066458702103917878761808270044937967754145556424127101626400561778449015581214818715396032951138991327163123831353473656536362772067808395566737582186682417174408969933910499693256156657030341588975705)],
      .solve (.binary 2) [(7393,4805)],
      .solve (.binary 0) [(7393,866),(569,266904958703600127537054756934929851)],
      .solve (.binary 1) [(7393,736),(137,9309096575904168663502327562537110036983604466891390278768804176736434280736571121352539822990382958639274048176012)],
      .solve (.binary 0) [(7393,4188),(151,6421115950380204523104726926310361140930654895180620373510897894215705256375702328372902067050351362519198)],
      .solve (.binary 3) [(7393,2165)],
      .solve (.binary 0) [(7393,1325),(2467,7539341149)],
      .solve (.binary 1) [(7393,7023),(3701,1708854)]] (by decide +kernel)
  have b7403 : Scope 7403 7411 :=
    certify 7403 [
      .solve (.binary 0) [(7393,708),(673,2959738965357464513932409857722)],
      .solve (.binary 2) [(7393,6841),(617,774951465563535296680728929083843)],
      .solve (.binary 0) [(7393,3864),(1481,7124742808865346)],
      .solve (.binary 1) [(7393,6626),(23,4536438436162172843)],
      .solve (.binary 0) [(7393,1667),(823,1502355063708580666410056)],
      .solve (.binary 4) [(7393,6268)],
      .solve (.binary 0) [(7393,3860),(239,34727695118747378123546882625114629140665518498759339678969834206505022424)],
      .solve (.binary 1) [(7393,656),(19,4639521354301728263643163086731072989394334111678615995329160451828602171004649378774708079147272910296654691534107362654237992814263705567364011342025649117518133967204718339056459235507840235356434404007182067327763203238184144663259052121403903558455565915061476024444663253650031145673217364868800880924083088560433681452986950254288257337522520380255172860205199818233793990261246419333292566845117397516984358710520989393994890297994864224334196490899193132857710047927041456881847419595509113)]] (by decide +kernel)
  have b7411 : Scope 7411 7419 :=
    certify 7411 [
      .power 7411 0,
      .solve (.binary 2) [(7411,4323)],
      .solve (.binary 0) [(7411,4896),(353,96133756862030218076348731725020002341344863918013613)],
      .solve (.binary 1) [(7411,3819),(337,40335603620526157533522744412016104011421389312480218604)],
      .solve (.binary 0) [(7411,6492),(1483,2406127379877178)],
      .solve (.binary 3) [(7411,92)],
      .power 7417 0,
      .solve (.binary 1) [(7417,618)]] (by decide +kernel)
  have b7419 : Scope 7419 7427 :=
    certify 7419 [
      .solve (.binary 0) [(7417,1893),(2473,1680115881)],
      .solve (.binary 2) [(7417,4849)],
      .solve (.binary 0) [(7417,1608),(181,189492870381898424786712267059064605035967247404872306930350862458596866455070216239585554406)],
      .solve (.binary 1) [(7417,2580),(1237,3355559388468945186)],
      .solve (.binary 0) [(7417,7279),(571,51090903011571042331180121212819342)],
      .solve (.binary 8) [(7417,2592)],
      .solve (.one 157) [(7417,2922),(29,172668184981228049140236119307858267208713985854607314431577893873029389194971686632014849054055925544108264106140666798725610096675711254558351853776998547167989483834628297629366570561018803871166980495075099907656480301937500745578022938837770646554154774560093398291251663854526364920161258894747891639481004351472733886784044460170740469954141495552191990294820271458310)],
      .solve (.binary 1) [(7417,4956),(79,22020229878315228008028532532015111322689977247918944184118647326493682696806018001317407502574531358422798157543402580878425824994159918060552756156968514830548376080156547024177)]] (by decide +kernel)
  have b7427 : Scope 7427 7435 :=
    certify 7427 [
      .solve (.binary 0) [(7417,4824),(1061,472357549848660853216)],
      .solve (.binary 2) [(7417,286),(619,274405133543432141458423465786935)],
      .solve (.binary 0) [(7417,1533),(23,47916289517247403841545199130350051371497223623659103657144865259347397749823415003331766792779376893106991369925938402721507218550043835196758934136717770615286941636582155432004664642696520141284666610273838750506557855315760395432244605881238150684353862744540088260563652800532510652834443997714079099190071918639392137847604068432801159509365217698017663804874013440977876632662797829577338234221449842060591346862431744063459347715838)],
      .solve (.binary 1) [(7417,3917),(743,23560614502223658295512755049)],
      .solve (.binary 0) [(7417,412),(2477,8946318719)],
      .solve (.binary 3) [(7417,5703),(929,512282508604417016370944)],
      .power 7433 0,
      .solve (.binary 1) [(7433,3097)]] (by decide +kernel)
  have b7435 : Scope 7435 7443 :=
    certify 7435 [
      .solve (.binary 0) [(7433,1158),(1487,4377253932118339)],
      .solve (.binary 2) [(7433,3274)],
      .solve (.binary 0) [(7433,1331),(67,46512410413377527255471416490876848161223385258689636050872601571644982429869315945664959423987512549804269398580499082017999423501052977388477216441770365489797836388650985443041414689041018899387632872)],
      .solve (.binary 1) [(7433,5328),(3719,5280066)],
      .solve (.binary 0) [(7433,1578),(173,874487619142558988392446158270892675664004787718712514306504210160009688671699793209529323222440)],
      .solve (.binary 4) [(7433,4886)],
      .solve (.binary 0) [(7433,281),(1063,933654046119556643565)],
      .solve (.binary 1) [(7433,5473),(61,2497)]] (by decide +kernel)
  have b7443 : Scope 7443 7451 :=
    certify 7443 [
      .solve (.binary 0) [(7433,93),(827,151926648482051023493529426)],
      .solve (.binary 2) [(7433,3340),(1861,507049177433)],
      .solve (.binary 0) [(7433,5907),(1489,2554917961495234)],
      .solve (.binary 1) [(7433,3939),(73,5091038588068814773837734276104705473885138545911950500354642194580219937074820588885419827963413153866008341819692159885403579597724221710854495354257659012352108313821062777598262929719780)],
      .solve (.binary 0) [(7433,3560),(677,2795514443004031507745353887295)],
      .solve (.binary 3) [(7433,2113),(19,589998444309205028233619841776678829890409293965591570451472176491892970246651451368387022441779267607749996479988846352897618964169215385168046265563338504043459793062709969334539720955417059241930513129655268001457686650872639994475590202345032442504698601364802549252591151193699376512585918984648614226230398049155848288185417372423716772141085560376746306374610920538650029001364497804851430531887727665162950055404461116757427237592112441763148240943681880551028354093775203687821224721804733852)],
      .solve (.binary 0) [(7433,6656),(191,17005214198762967327911059579414214270463177534299624941185044762451331073473939528876510)],
      .solve (.binary 1) [(7433,4731),(149,1140212208553051599653893414541454583690790030984354941398905787410255642487034782890042584537558185507663793)]] (by decide +kernel)
  have b7451 : Scope 7451 7459 :=
    certify 7451 [
      .power 7451 0,
      .solve (.binary 2) [(7451,6830)],
      .solve (.binary 0) [(7451,6676),(257,5984686511334169401431154631610501038784233081756657280654758954462995)],
      .solve (.binary 1) [(7451,5147),(3727,12117591)],
      .solve (.binary 0) [(7451,1123),(71,224848737554459352450476761834676492884638696072680926422022396062794930249073926649700247926426452097398663117575559302111765528473007963226406655286081594916838699271821291723757781447072343633)],
      .solve (.binary 5) [(7451,5159)],
      .power 7457 0,
      .solve (.binary 1) [(7457,3107)]] (by decide +kernel)
  have b7459 : Scope 7459 7467 :=
    certify 7459 [
      .power 7459 0,
      .solve (.binary 2) [(7459,4351)],
      .solve (.binary 0) [(7459,4896),(829,5073283204901677364116421)],
      .solve (.binary 1) [(7459,7431),(41,206892573581051761264829841874889089969904211002946097749238188401871868044493554324053667869441263989074484876157948587307640781528969315333048256863757834761448051738055614987575214384217668059044663921811650551620693885314990225029927256396085571689495007544054033408001426498908569348788526)],
      .solve (.binary 0) [(7459,5531),(439,153223080961843289365225471420575041013437264)],
      .solve (.binary 3) [(7459,686)],
      .solve (.binary 0) [(7459,1667),(1493,5170210889086919)],
      .solve (.binary 1) [(7459,6516),(3733,13121476)]] (by decide +kernel)
  have b7467 : Scope 7467 7475 :=
    certify 7467 [
      .solve (.binary 0) [(7459,5294),(131,4586327287056798893850082502366103956992006447540806969901062047495599406459642280521124668869771871276029110324543900372)],
      .solve (.binary 2) [(7459,516),(1867,7383570005734)],
      .solve (.binary 0) [(7459,1141),(97,404981944185440725382275677394671673777546223367205827138342948091922214194804431456604251837177857810198589328285930750793293047748922525881955968829148)],
      .solve (.binary 1) [(7459,2584),(83,18686016337356628343152727817845243546929703120440912223027111455589129089666565128752624525344896964551791216293003567688360551961739154655066725458853597338707139850119279)],
      .solve (.binary 0) [(7459,2962),(241,4906463804423693484239122290055017323809730774254243771238660387775996503)],
      .solve (.binary 4) [(7459,497)],
      .solve (.binary 0) [(7459,5875),(53,826296063917289462603215518092272168691154675592084634465883837223712880595853209206977479810308849831830230229236149608859040258870554647046619039642992381552653391261653191397715890024658762260504329546716090257534207835423934330785858246125)],
      .solve (.binary 1) [(7459,6643),(101,5582439824097057034123521932734281012415433648446693212376058922141606363518971400020946044612339594821759250169296726744117375444934176532983466395)]] (by decide +kernel)
  have b7475 : Scope 7475 7483 :=
    certify 7475 [
      .solve (.binary 0) [(7459,5405),(23,31684646443279845790221762924943686951296519742514486443571912611011449901670703939704024768109456986694054213695524707377510815399076264756585628468386960573774528306847711775516573623638062038768001098340032120249670469410279585536235466842487473235742887186726049512614989879546878969697903294099978977227368831700760973967557721384545672559248491915470765278908487524328256032281171040837288505869040594068165667540035583727188028848603415)],
      .solve (.binary 2) [(7459,3075),(89,51663568916377079365096422345307204133981604415818473914148119684466612601437747711204160401790359834869635714254936592575735192317907269068831581074592697276498736)],
      .power 7477 0,
      .solve (.binary 1) [(7477,623)],
      .solve (.binary 0) [(7477,6114),(277,315723918943345572955537098220458391799349509188310115765960984198)],
      .solve (.binary 3) [(7477,113)],
      .power 7481 0,
      .solve (.binary 1) [(7481,3117)]] (by decide +kernel)
  have b7483 : Scope 7483 7491 :=
    certify 7483 [
      .solve (.binary 0) [(7481,2921),(1069,1268164445382126353748)],
      .solve (.binary 2) [(7481,6128)],
      .solve (.binary 0) [(7481,136),(499,11896391371333137878360107316072347447256)],
      .solve (.binary 1) [(7481,5005),(197,1460949838382945036279426268909384554517547655317694075925398533410982180648243389796233)],
      .power 7487 0,
      .solve (.binary 6) [(7487,6863)],
      .power 7489 0,
      .solve (.binary 1) [(7489,624)]] (by decide +kernel)
  have b7491 : Scope 7491 7499 :=
    certify 7491 [
      .solve (.binary 0) [(7489,3491),(227,157523212677882471970925817413304670986468825176967921447330503801741749292391)],
      .solve (.binary 2) [(7489,5064)],
      .solve (.binary 0) [(7489,4407),(127,3122837160226153797748343500925225560470462886038735584652178732390690651222359678037692168004830132855566040143241147949232)],
      .solve (.binary 1) [(7489,6059),(1249,646559530665841124)],
      .solve (.binary 0) [(7489,2657),(1499,6594911847172828)],
      .solve (.binary 3) [(7489,2119)],
      .solve (.one 487) [(7489,6469),(937,185743263567879227677546)],
      .solve (.binary 1) [(7489,3428),(163,446724047682676102789147011910228780923917897479149460534447444021703946135014258517169007322553396599)]] (by decide +kernel)
  have b7499 : Scope 7499 7501 :=
    certify 7499 [
      .power 7499 0,
      .solve (.binary 2) [(7499,6874)]] (by decide +kernel)
  exact (append (append (append (append (append b7251 b7259) (append b7267 b7275)) (append (append b7283 b7291) (append b7299 b7307))) (append (append (append b7315 b7323) (append b7331 b7339)) (append (append b7347 b7355) (append b7363 b7371)))) (append (append (append (append b7379 b7387) (append b7395 b7403)) (append (append b7411 b7419) (append b7427 b7435))) (append (append (append b7443 b7451) (append b7459 b7467)) (append (append b7475 b7483) (append b7491 b7499)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block7501 : Scope 7501 7751 := by
  have b7501 : Scope 7501 7509 :=
    certify 7501 [
      .solve (.binary 0) [(7499,6559),(577,188011776619342718183773983072802445)],
      .solve (.binary 1) [(7499,971),(577,531174916113942406917028352033216889)],
      .solve (.binary 0) [(7499,1544),(61,3617661252425016204142900336175945963410299485706899233312776707859729330972871779377287398049560182791512181575591599549611910737412556243012183466256464030325928163016961501412176496436007739429940170629446342709986273)],
      .solve (.binary 4) [(7499,3867)],
      .solve (.binary 0) [(7499,2091),(79,527251758332191148790400558354659335196309127652401004125869374404528182297056314662762584605848542605055170113494657231920352823570132882685920921677702035811440935288428140297898)],
      .solve (.binary 1) [(7499,407),(139,25580440862909752121899661626777746835334058176589251753675853950699891996093827476012061809759426639564484850121698)],
      .power 7507 0,
      .solve (.binary 2) [(7507,4379)]] (by decide +kernel)
  have b7509 : Scope 7509 7517 :=
    certify 7509 [
      .solve (.binary 0) [(7507,7466),(2503,4783931485)],
      .solve (.binary 1) [(7507,460),(751,26026634906199762006151217101)],
      .solve (.binary 0) [(7507,1971),(37,402880735844938076664622727437247566563482132841471332103182206275683487820545746969090352033888370838955147639021328095440278101349502710854476513582084090591179773036595974044581246643689498739895779168957947516981438646202081907674582841297557041691504692826066547068182293918171410553434240222848842622628800926865)],
      .solve (.binary 3) [(7507,555)],
      .solve (.binary 0) [(7507,6677),(683,1725202650606116303978928233473)],
      .solve (.binary 1) [(7507,4672),(17,33237431127325364987814053241029)],
      .solve (.binary 0) [(7507,3008),(167,1541124562393672159585084981519848173777861244437563064343405455320373826311265101705089813731652432)],
      .solve (.binary 2) [(7507,562),(1879,1504126123537)]] (by decide +kernel)
  have b7517 : Scope 7517 7525 :=
    certify 7517 [
      .power 7517 0,
      .solve (.binary 1) [(7517,3132)],
      .solve (.binary 0) [(7517,326),(103,722401484925015719160550530821766624431568155660451710493719496951260590863612292480718429658842991982998563040990000275841089138187868147221829994)],
      .solve (.binary 5) [(7517,2270)],
      .solve (.binary 0) [(7517,5133),(109,3507533761284509211817535569043386434920025041949191929818354159040433428002156890934875210521776516024215445085898234912458948012549082680)],
      .solve (.binary 1) [(7517,4303),(3761,326157)],
      .power 7523 0,
      .solve (.binary 2) [(7523,6896)]] (by decide +kernel)
  have b7525 : Scope 7525 7533 :=
    certify 7525 [
      .solve (.binary 0) [(7523,3796),(43,3917437465452413966410362285928458170084720975076519453756015205682378088754911306962010646378011242873373846840982578026699836866142155543211529310170398363002967775552114980776119626725587351758632155966243747465989513625916066751180549713244692075492423059296505003826011508233897134)],
      .solve (.binary 1) [(7523,7335),(53,43793691387616320573415661841566233003996668348968667748173738056207393921701329670348830267518364948322963331218459226375011105532034016210971664270501400918670269815321786399538977082232386643739456398727193066301574680287634832290492892681871)],
      .solve (.binary 0) [(7523,6740),(193,37773305865262865384002976430085894104891716173783062944430574092910519321117448580794785)],
      .solve (.binary 3) [(7523,273)],
      .power 7529 0,
      .solve (.binary 1) [(7529,3137)],
      .solve (.binary 0) [(7529,6773),(443,388013301514437652944330073999055512648602300)],
      .solve (.binary 2) [(7529,1130)]] (by decide +kernel)
  have b7533 : Scope 7533 7541 :=
    certify 7533 [
      .solve (.one 311) [(7529,5856),(269,42455435253369511857591554711502054642249173548915511138272654738185)],
      .solve (.binary 1) [(7529,853),(3767,11594426)],
      .solve (.binary 0) [(7529,3454),(137,2195321031911919101587896615835385899736631741360449667924112613550565083947406806123377008766049027427374297223997079)],
      .solve (.binary 4) [(7529,1657)],
      .power 7537 0,
      .solve (.binary 1) [(7537,628)],
      .solve (.binary 0) [(7537,653),(359,356446966558151321418107792795835117777538331164409077)],
      .solve (.binary 2) [(7537,4205)]] (by decide +kernel)
  have b7541 : Scope 7541 7549 :=
    certify 7541 [
      .power 7541 0,
      .solve (.binary 1) [(7541,3142)],
      .solve (.binary 0) [(7541,6919),(397,19634682958837395882573785584599035665932464229781)],
      .solve (.binary 3) [(7541,2143)],
      .solve (.binary 0) [(7541,5818),(503,19758635268446062940023162246521341798222)],
      .solve (.binary 1) [(7541,4891),(7,1117091728170685735)],
      .power 7547 0,
      .solve (.binary 2) [(7547,6918)]] (by decide +kernel)
  have b7549 : Scope 7549 7557 :=
    certify 7549 [
      .power 7549 0,
      .solve (.binary 1) [(7549,629)],
      .solve (.binary 0) [(7549,3048),(839,18401455082900638438657881)],
      .solve (.binary 7) [(7549,6794)],
      .solve (.binary 0) [(7549,7286),(83,1858268034201899161406495088281630983301107965124848710394725124535265910499090294400803110084679364724319319917663279138142357320736393209369950131250376922013363548279598425)],
      .solve (.binary 1) [(7549,7099),(1259,403731904457561980)],
      .solve (.binary 0) [(7549,7208),(1511,1643924809069244)],
      .solve (.binary 2) [(7549,5213),(1889,7896576335781)]] (by decide +kernel)
  have b7557 : Scope 7557 7565 :=
    certify 7557 [
      .solve (.binary 0) [(7549,964),(229,535541552232782186250308859756061935828533202528029840092714747809443105382216)],
      .solve (.binary 1) [(7549,3815),(3779,2340622)],
      .power 7559 0,
      .solve (.binary 3) [(7559,6929)],
      .power 7561 0,
      .solve (.binary 1) [(7561,630)],
      .solve (.binary 0) [(7561,2709),(2521,4589864910)],
      .solve (.binary 2) [(7561,7330)]] (by decide +kernel)
  have b7565 : Scope 7565 7573 :=
    certify 7565 [
      .solve (.binary 0) [(7561,3811),(89,2130807196038869297716537809412548346111290074808513155824987082595927851439786037597775165397840809268847398111681541161115999660788043768486015123516917306044220598)],
      .solve (.binary 1) [(7561,2934),(97,53655168800373512689671255600191622730722709398308830561351689412843903895712178814392238586113706835836874364533307251749655549969439325881356672925976840)],
      .solve (.binary 0) [(7561,2766),(47,125833336268498792206803408606324936836066147854394512224445863214949687737925859050662804468026234162437780146457378221983641918679539833073537272082604130090863971231994126135233705709467578795293270562520743403942395038668674972840903815995193612645519099305635633856)],
      .solve (.binary 4) [(7561,880)],
      .solve (.binary 0) [(7561,803),(29,13218792700756)],
      .solve (.binary 1) [(7561,3655),(757,40099572747474843085125240119)],
      .solve (.binary 0) [(7561,1657),(113,293065770893957626174238815567657826293407860188543738140423549009018538883100072540045699352754257074438695702420654312523987157464206812)],
      .solve (.binary 2) [(7561,2022),(631,1197004800605565893660126469162084)]] (by decide +kernel)
  have b7573 : Scope 7573 7581 :=
    certify 7573 [
      .power 7573 0,
      .solve (.binary 1) [(7573,631)],
      .solve (.binary 0) [(7573,661),(101,2088246008273343557209169315578379193533180735157991548124060133568760756971001063884711522831975356664363746535140136570207750302853576075321975687145)],
      .solve (.binary 3) [(7573,3816)],
      .power 7577 0,
      .solve (.binary 1) [(7577,3157)],
      .solve (.binary 0) [(7577,5388),(53,562682580253009690274594157022961910383083774422173123994268623468657386633648962652355756309690701683784658448518860383294913555384947185681901568175971438226972401929519629382328135518671812377512934327927660560614927193321206782585916034502327)],
      .solve (.binary 2) [(7577,3636)]] (by decide +kernel)
  have b7581 : Scope 7581 7589 :=
    certify 7581 [
      .solve (.binary 0) [(7577,6544),(19,94964143471695052277951225)],
      .solve (.binary 1) [(7577,2422),(223,6821449823009745972725026947199550464347611932667287746397177643472699628118898)],
      .power 7583 0,
      .solve (.binary 5) [(7583,6951)],
      .solve (.binary 0) [(7583,3371),(41,7752254289224048670109993435595927167805289881336562898606232085078372598213143260390877082397596754532461985663664344487917762363967630559891645511341332090785478462645547261188061040848566985687669391314326788560894695365706483097172296508989600058441358083172081452744054975753879862918373727080)],
      .solve (.binary 1) [(7583,5259),(3793,5128007)],
      .solve (.binary 0) [(7583,4431),(281,714918518237370257899975204906989577514058031849981560043496262372)],
      .solve (.binary 2) [(7583,4986),(271,50853057250091956481196142256077149888303640310272308797147489174477)]] (by decide +kernel)
  have b7589 : Scope 7589 7597 :=
    certify 7589 [
      .power 7589 0,
      .solve (.binary 1) [(7589,3162)],
      .power 7591 0,
      .solve (.binary 3) [(7591,4428)],
      .solve (.binary 0) [(7591,3469),(2531,5711490479)],
      .solve (.binary 1) [(7591,3625),(3797,1894757)],
      .solve (.binary 0) [(7591,6852),(7,55867360536572551562887005682041121953128656196950480854559250108477467258624387005762926523540153202061967206127547796557743584817)],
      .solve (.binary 2) [(7591,654),(211,409212941090575721083895564081028789389205056909616841474299576036024300957662638606)]] (by decide +kernel)
  have b7597 : Scope 7597 7605 :=
    certify 7597 [
      .solve (.binary 0) [(7591,720),(107,250776662834792708270710153796098159227244847316385669468607583510209246137698194682548332628891147416426861182728792883707236471479808939826000)],
      .solve (.binary 1) [(7591,7550),(131,533768327303977356646135611964233553082337667934137399655249602163535605757769493252900376494223551925654760260586922751393)],
      .solve (.binary 0) [(7591,3228),(149,205062491290604316572668278483286971651590136352213571463422289130158718130940474667148537519428183169899628283)],
      .solve (.binary 4) [(7591,5165)],
      .solve (.binary 0) [(7591,6920),(691,15511894878631597353596318010639)],
      .solve (.binary 1) [(7591,6174),(181,13701000202219622240623021187662362098834573311371391134838192731620256894348964873195157728587)],
      .power 7603 0,
      .solve (.binary 2) [(7603,4435)]] (by decide +kernel)
  have b7605 : Scope 7605 7613 :=
    certify 7605 [
      .solve (.one 311) [(7603,1144),(1901,815430391200)],
      .solve (.binary 1) [(7603,783),(3803,3909427)],
      .power 7607 0,
      .solve (.binary 3) [(7607,6973)],
      .solve (.binary 0) [(7607,7238),(1087,700413411158474903762)],
      .solve (.binary 1) [(7607,754),(761,8691052028316888286284610923)],
      .solve (.binary 0) [(7607,1140),(59,2514410354257951486333894735318339295963053167829923037448566444693601245825951304875368830527378216896950494848504412237016948458960378771160242965867328690548083453026676466892146754520490803432326034537326599563487489837357866)],
      .solve (.binary 2) [(7607,7006),(173,42373153902685120320438723671186538475824323719984771130745306882959186349817555098826857222607688)]] (by decide +kernel)
  have b7613 : Scope 7613 7621 :=
    certify 7613 [
      .solve (.binary 0) [(7607,581),(331,8834825130021664435739261668524686323154849199709313780895)],
      .solve (.binary 1) [(7607,35),(47,2028790219831246378110695621674713866264304297282435113167197798273856299135865530658258270530772383203420414047146334357304049024737248485286618167827599897282443843886127563427589296148079149937068740500204628818304554362493053070907912357803314678685203676903563035892)],
      .solve (.binary 0) [(7607,46),(1523,2827988945431515)],
      .solve (.binary 6) [(7607,4142)],
      .solve (.binary 0) [(7607,6052),(2539,10779848621)],
      .solve (.binary 1) [(7607,82),(293,3041550804870626666475706956211253308063823418178548425207220616)],
      .solve (.binary 0) [(7607,3892),(401,2905750003198865231013107677686884461195429233367)],
      .solve (.binary 2) [(7607,5375),(127,378441355652949570380426781332379167317551458295047401014497990061353996333545951636937573949763086485805859930296251755356901)]] (by decide +kernel)
  have b7621 : Scope 7621 7629 :=
    certify 7621 [
      .power 7621 0,
      .solve (.binary 1) [(7621,635)],
      .solve (.binary 0) [(7621,5491),(7,193393579112671864942219470177710693821453317027804740576895866890156920654838927952746558313079940930661169540987335733513550551381249483190105781312060380087609500959303791435872810215696590837657984144379603637729906629609257891383951227626852995076296510413649009765325081193168456272596541923411076371177048891583220487864453997674294623189778724096936803910594263911853445643580529195046440450081035214668075031327714861510145388056822569327345264692841607682763227686739952845391089951349661760509131200912206991545370639218392501966602888789524964871447600933602329871451881802648051602329359723771078273776592682604069238296979935730742351116897123391278667240354732620614688044694752151962095764162998637483795595724556238203386905297447950389337499729889543372657091034536390972679622715094620028352286722112964571744240179563210016835403381486136834591261510031398213532800759013558874090615231112508375856197)],
      .solve (.binary 3) [(7621,3338)],
      .solve (.binary 0) [(7621,6873),(61,4937849205184973903211905894570439386771958062312366960669560722177969127540043345151470349237788966640214734280594325328293683562069048241839720150966990834508621647855303543626583336293146258241436031241736074339207056968)],
      .solve (.binary 1) [(7621,7356),(41,232140210440224111176237403330240724162742778648323566490101565679855451577304114223484682681959318522605245377569865352235401297352976648713083098313496391541665490277596503301748479842486707144876508595479921753527358807340309474356131581888318377356571873066004534698591315624805074123238105974461)],
      .solve (.binary 0) [(7621,2949),(263,3687021975106971089143336837848004800489570243442967270017121620120379)],
      .solve (.binary 2) [(7621,1235),(1907,6392945026577)]] (by decide +kernel)
  have b7629 : Scope 7629 7637 :=
    certify 7629 [
      .solve (.binary 0) [(7621,526),(2543,3830395131)],
      .solve (.binary 1) [(7621,3717),(109,35173548558161058376106246686172994216887896364040138434222293731195849096773244719495760483438212429726938278938715230642165372918914230621340)],
      .solve (.binary 0) [(7621,6204),(587,618167175944593892038515077011411282)],
      .solve (.binary 4) [(7621,4375)],
      .solve (.binary 0) [(7621,5329),(449,1024684544732137950170955074274527048596927449)],
      .solve (.binary 1) [(7621,3262),(347,17397576937053219808829777808650750176092848017648205290)],
      .solve (.binary 0) [(7621,3917),(509,34854730174857020906652162574593466355960)],
      .solve (.binary 2) [(7621,711),(83,140652438969769700165322856701129990149110712982540054715713624707405215544020745359422178918925070560505889249816484700608965473175874349472363698618266426313297759850579834976)]] (by decide +kernel)
  have b7637 : Scope 7637 7645 :=
    certify 7637 [
      .solve (.binary 0) [(7621,4297),(1091,1127222823065520878226)],
      .solve (.binary 1) [(7621,2623),(67,2220509856056930988863047794512601290741941662191405681551703789356367052284279789669112629821673179371524896590064617239378844733610462300112526595737359619801564636046741955238253359068267662292903302734323)],
      .power 7639 0,
      .solve (.binary 3) [(7639,4456)],
      .solve (.binary 0) [(7639,2459),(283,248499062195151208958914022532417062583112904543403040746801654896)],
      .solve (.binary 1) [(7639,7224),(3821,5662668)],
      .power 7643 0,
      .solve (.binary 2) [(7643,7006)]] (by decide +kernel)
  have b7645 : Scope 7645 7653 :=
    certify 7645 [
      .solve (.binary 0) [(7643,6677),(139,3462286123508992238603996686164023759617100967815380967291651444778742389740148851323124738545131858047959318644138323)],
      .solve (.binary 1) [(7643,968),(3823,12552811)],
      .solve (.binary 0) [(7643,1270),(2549,8482823509)],
      .solve (.binary 5) [(7643,654)],
      .power 7649 0,
      .solve (.binary 1) [(7649,3187)],
      .solve (.binary 0) [(7649,2740),(1093,1424874514362203421448)],
      .solve (.binary 2) [(7649,6196)]] (by decide +kernel)
  have b7653 : Scope 7653 7661 :=
    certify 7653 [
      .solve (.binary 0) [(7649,2824),(2551,7474576432)],
      .solve (.binary 1) [(7649,3864),(89,294443910168423754797619474663823456985010110074197436348342293966084661787113586197005964597095272567036510047941263391863722137639087160005907084088679966054704333070)],
      .solve (.binary 0) [(7649,5604),(1531,6823085909778401)],
      .solve (.binary 3) [(7649,4389)],
      .solve (.binary 0) [(7649,2237),(19,103077042795833255796905591923626734083231878959329775964594657279238631307402015371579662540599493402847958804698616798854177871892869273806515819631611909498366890114220862090370379000904948040918347190064840230601496685944843662348441904197165892373099842597060745454714172066134978950544507307146417934457963056759439057823566664785594300641929504068485001601551712424020747959642577554891893847025434084397928015655527133445758911924091469124343114313443452131773467963635461344057106692108529101659746163672156)],
      .solve (.binary 1) [(7649,6604),(547,202587062619070497134814528651137343847)],
      .solve (.binary 0) [(7649,2277),(37,2129652819494166381853173878972743476334309915173021738812204112502500875487273712975956964861420683776792126697018674651865102473760256969525292758426032917697811957423977216779321986905565377051559917300516237715087432444926151043975924230479737302693066848576184624867967899078420712736635729048303905384661543012170029737)],
      .solve (.binary 2) [(7649,3814),(383,431732524943245528569098180944682662507235086632647)]] (by decide +kernel)
  have b7661 : Scope 7661 7669 :=
    certify 7661 [
      .solve (.binary 0) [(7649,445),(163,15839447772719014313676687870900342303594284582428823502131243614620283039865404497079013811061539134908)],
      .solve (.binary 1) [(7649,1003),(1277,1132998177073279209)],
      .solve (.binary 0) [(7649,7218),(97,1022322591249973893569271959382222525958591623714205753731468842232154727232046872492078214229443353582138814031389894693605033527719735192192801369253247928)],
      .solve (.binary 4) [(7649,6343)],
      .solve (.binary 0) [(7649,1528),(73,3432940599856035858075039007560374716828169495160494375996117717334991794348564844531485262910326915889142245421875195326276510095130167298123541197177699087916141446078370368285435218428493642648)],
      .solve (.binary 1) [(7649,5587),(3833,11852431)],
      .solve (.binary 0) [(7649,979),(41,37056614437526572893831720462782749481272094262342466966024660066323088438529832913238195886535148258004689706942161365374974108970016927514544124192434077132814745343509632473645986221038700390015330832292294077537486642921343605816230782375709223917130624647473068227241484523866122424988973295440051)],
      .solve (.binary 2) [(7649,7030),(71,74141850716656986754362855376762401450538618554638595133716344778539957913577625301575597862383443194631580491028591717028923878051076081664990882082386452474205943827130777934214259672217987726277961)]] (by decide +kernel)
  have b7669 : Scope 7669 7677 :=
    certify 7669 [
      .power 7669 0,
      .solve (.binary 1) [(7669,639)],
      .solve (.binary 0) [(7669,7571),(2557,10027333477)],
      .solve (.binary 3) [(7669,6680)],
      .power 7673 0,
      .solve (.binary 1) [(7673,3197)],
      .solve (.binary 0) [(7673,7205),(307,13135342242684742906408039393482317686300975733891724346666098)],
      .solve (.binary 2) [(7673,2595)]] (by decide +kernel)
  have b7677 : Scope 7677 7685 :=
    certify 7677 [
      .solve (.binary 0) [(7673,494),(853,79281867684014509835609720)],
      .solve (.binary 1) [(7673,6362),(349,61220311528032399410661256701596351426087551232041748973)],
      .solve (.binary 0) [(7673,4067),(1097,1630503487657554366473)],
      .solve (.binary 9) [(7673,1679)],
      .power 7681 0,
      .solve (.binary 1) [(7681,640)],
      .solve (.binary 0) [(7681,7386),(197,272681944393308849831579179971115788737227535622286558408965477806079713089090115152455973)],
      .solve (.binary 2) [(7681,6683)]] (by decide +kernel)
  have b7685 : Scope 7685 7693 :=
    certify 7685 [
      .solve (.binary 0) [(7681,4802),(53,395143841982676054787980092192119063333897943935776250476536414681983785325305600538436622094986986773330034188984007332483138223396700466243737932465968180766454377960263582913307094756955591156019605979906440177709386779580647769278629230773530744)],
      .solve (.binary 1) [(7681,4811),(61,291496350069929139145714396157325863381144415440722174507407321657442348810922708202981150698866535435021136304281452943187095696331068953961589515986542964510829708295607592775318399185969133651640807062361536637668268569961)],
      .power 7687 0,
      .solve (.binary 3) [(7687,4484)],
      .solve (.binary 0) [(7687,3456),(233,1031141011008340072546960507932698765238899652432384332664216426947091270995861)],
      .solve (.binary 1) [(7687,5812),(769,57998241986022412118687005567)],
      .power 7691 0,
      .solve (.binary 2) [(7691,7050)]] (by decide +kernel)
  have b7693 : Scope 7693 7701 :=
    certify 7693 [
      .solve (.binary 0) [(7691,5770),(157,98359659178542041644019596285598925699210477653991320898962348890149010212748776950989329970391160448833961)],
      .solve (.binary 1) [(7691,539),(3847,11727427)],
      .solve (.one 31) [(7691,6494),(3847,853316)],
      .solve (.binary 4) [(7691,2952)],
      .solve (.binary 0) [(7691,4097),(43,2430681823791033501254207041992710901667632359899149170137890218895008582344648776761833022123407318857414896846126282106796601089592571212353865666775119919805476629195800818735310122454415967026497137555990847348116148744094583679087731656756016642869270546418720590779005077186326872708789)],
      .solve (.binary 1) [(7691,1151),(1283,1485312763758676477)],
      .power 7699 0,
      .solve (.binary 2) [(7699,4491)]] (by decide +kernel)
  have b7701 : Scope 7701 7709 :=
    certify 7701 [
      .solve (.binary 0) [(7699,7045),(151,971923627138908259835965720123214903731295835216387822452774851309312018917637941236935445750321783621389611399)],
      .solve (.binary 1) [(7699,4949),(3851,12027183)],
      .power 7703 0,
      .solve (.binary 3) [(7703,7061)],
      .solve (.binary 0) [(7703,1627),(67,981909458348374883275239633795034618212143044223949996742618059730707771774322657487874592045990527050604863070312333282077392857623926054392377861577709812243739572281770180063758036821647636259807249480232059)],
      .solve (.binary 1) [(7703,6410),(3853,3624899)],
      .solve (.binary 0) [(7703,614),(367,339419111330140724020321998711500698467974734588346834)],
      .solve (.binary 2) [(7703,7044),(41,1441394836605984737780918777454975680674567297350564621889771983380790427978001601715006245053820692364512413871347873846671053270875298008625592698088128919649052245157069991581150198795092623920187469587620329160255706282434818561733664281237911092108333062513093754005007673851654494683143036323234998)]] (by decide +kernel)
  have b7709 : Scope 7709 7717 :=
    certify 7709 [
      .solve (.binary 0) [(7703,5673),(593,978570904708425130505171476870803403)],
      .solve (.binary 1) [(7703,6105),(257,1455130564444639346228230779455146149463035694465560977368136266712337686)],
      .solve (.binary 0) [(7703,2129),(701,18271728573791276772459670014622)],
      .solve (.binary 5) [(7703,4095)],
      .solve (.binary 0) [(7703,1716),(857,233786245403277356447845056)],
      .solve (.binary 1) [(7703,2432),(19,1014428001752544323695253652599331085831109787065050094096505006073609169849385964569685417068900954350604261052474038321681808930749346590143420835402506195176515898250572240646203831695648553995383547596456451255967207537135834235686925723089586255423822499664058443614270800376665625207511851910472632265550914927276966132791344787244493065134409333927704078328841147497319594895034667878655089548720042107688810719215802465849073334543500828330974542501790391247071632470449328468915980286720332798873629727262839987)],
      .solve (.binary 0) [(7703,2671),(1543,4339126096277105)],
      .solve (.binary 2) [(7703,3354),(643,3800308925022652027601751185917174)]] (by decide +kernel)
  have b7717 : Scope 7717 7725 :=
    certify 7717 [
      .power 7717 0,
      .solve (.binary 1) [(7717,643)],
      .solve (.binary 0) [(7717,4975),(83,14896770560046864636779687077449181448545723824550187497925576425647342576508494101651240143502097876992047046360959798998052933261411284326153415757514788249155371778358467740558)],
      .solve (.binary 3) [(7717,3045)],
      .solve (.binary 0) [(7717,6117),(1103,433000226094841343477)],
      .solve (.binary 1) [(7717,5031),(1103,987751782027214584441)],
      .power 7723 0,
      .solve (.binary 2) [(7723,4505)]] (by decide +kernel)
  have b7725 : Scope 7725 7733 :=
    certify 7725 [
      .solve (.binary 0) [(7723,7035),(103,8287767835836775977969861559051108802666152422364782563185315650160198519681987532432806646804851014159962733371545469263890834368312941018072740013967)],
      .solve (.binary 1) [(7723,6515),(3863,14636360)],
      .power 7727 0,
      .solve (.binary 4) [(7727,7083)],
      .solve (.binary 0) [(7727,5330),(131,36334179005109656925738344848936553638905691281133836003304999371946174448743421235702804285272111083468144773842060064591215)],
      .solve (.binary 1) [(7727,5637),(773,47921075339775658830179282308)],
      .solve (.binary 0) [(7727,4109),(859,69703090749689508538766235)],
      .solve (.binary 2) [(7727,6403),(1933,13437588643230)]] (by decide +kernel)
  have b7733 : Scope 7733 7741 :=
    certify 7733 [
      .solve (.binary 0) [(7727,1879),(37,4603412161674739162575271991762182681130445330532981696778188572336137974987973908605399480345870762690625382283755962500897942118648105708196020763727037222547208804813710998830677371779347612033707615232174470389882862886129043331992806545748895479614230954284480453196810993229556833958369255286642505442477817787153865596746)],
      .solve (.binary 1) [(7727,4883),(1289,3909957023096780873)],
      .solve (.one 193) [(7727,2743),(1289,1616306881116431965)],
      .solve (.binary 3) [(7727,6033),(967,763656361853398866241960)],
      .solve (.binary 0) [(7727,5639),(2579,6503323143)],
      .solve (.binary 1) [(7727,7564),(73,53137959785274439710454655069475033540997645140254749403527323698332578821166192585285258466021192797855766768592929301995887790637158268178831830929868435450414090938965872278313166349987706273804)],
      .solve (.binary 0) [(7727,6245),(109,2833764586011845268301081526499060056519620846689657973677677478617142195455537163582728850822888621056048125875892044640927159341591480847207476)],
      .solve (.binary 2) [(7727,5219),(43,454672059646465455033909126197111270651242336901874143858316163722959835652613320339421231314370914746890253719987589818189781073518107703399069730759423248709131628487631445615226065973872121388119807050851417131625828921358195727883193962379745288821588792838450378311435222462768203872786678)]] (by decide +kernel)
  have b7741 : Scope 7741 7749 :=
    certify 7741 [
      .power 7741 0,
      .solve (.binary 1) [(7741,645)],
      .solve (.binary 0) [(7741,1932),(89,36865375668036377571017204395621421639801181069798245123817025856397752485108611200557798375777022551210503679980136074039070865482719530599296410207747649885836076342160)],
      .solve (.binary 6) [(7741,1573)],
      .solve (.binary 0) [(7741,1195),(1549,2089661761202484)],
      .solve (.binary 1) [(7741,3631),(1291,580279223043609721)],
      .solve (.binary 0) [(7741,7460),(127,88823248568978017904781592476866229595689553373865588517994591887681420293337354077707528577334735710234034391007752918049899312)],
      .solve (.binary 2) [(7741,7441),(149,99651067833401000967637970127629451856198750481973876494419005928450839991640135197528456893910917570834547033942)]] (by decide +kernel)
  have b7749 : Scope 7749 7751 :=
    certify 7749 [
      .solve (.binary 0) [(7741,5729),(41,6388885026733911013440755221182812322261766846002205186680902376411149568706748079814984100283961949730025371296930938370744098172084502174746304877870118696396418327019019661349085857837237326673711593256306084888888926141168464895958249271011207234763838619476047853428148875085310723832906595733403531)],
      .solve (.binary 1) [(7741,5523),(31,3199506825712186262857504179344060788830969441818988014131000514537663858178431714427661484920036134097884081676866532606170143847667607422180944552340123411632896153403683355550880409189742475207273307781949443373165708523938905496726285581415058894443670568498663012456191770601529324123033190577279002007700958960705370494455597601100500209157894678120950342479485990232)]] (by decide +kernel)
  exact (append (append (append (append (append b7501 b7509) (append b7517 b7525)) (append (append b7533 b7541) (append b7549 b7557))) (append (append (append b7565 b7573) (append b7581 b7589)) (append (append b7597 b7605) (append b7613 b7621)))) (append (append (append (append b7629 b7637) (append b7645 b7653)) (append (append b7661 b7669) (append b7677 b7685))) (append (append (append b7693 b7701) (append b7709 b7717)) (append (append b7725 b7733) (append b7741 b7749)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block7751 : Scope 7751 8001 := by
  have b7751 : Scope 7751 7759 :=
    certify 7751 [
      .solve (.binary 0) [(7741,3545),(337,522483170499542289871351173996763138129874014045926647731)],
      .solve (.binary 3) [(7741,5182),(19,304141060659775058760531867052422563882665694430534670029718285661702780718762304718474992511012841823235615308057420078752868246022117862455352441158724246092297966593198759553010340159260471953784157159222875377581100023356025650357060098116327762766658667829617369599809260627496843099819727945328697094251311603868887207174188840640335137169659377172587897007092049893965644479519305919555900884643532175626726666558940173068867871980543426010216794609586860486669102507787489830077745891520716436125883739656283605129)],
      .power 7753 0,
      .solve (.binary 1) [(7753,646)],
      .solve (.binary 0) [(7753,5625),(47,205498125347276381579694555554161340203845291431007629081590297989602234650414003360463302504103446790714593356175193148094727324335240958104107887338617541657402428422621152781530393321635455057420542557311191905926808496047667979846596341703892864699366518236416336164180387)],
      .solve (.binary 2) [(7753,3154)],
      .power 7757 0,
      .solve (.binary 1) [(7757,3232)]] (by decide +kernel)
  have b7759 : Scope 7759 7767 :=
    certify 7759 [
      .power 7759 0,
      .solve (.binary 4) [(7759,4526)],
      .solve (.binary 0) [(7759,3376),(199,190015215910147206553778352693506951462466484942269635475572278343651603902144315448726706)],
      .solve (.binary 1) [(7759,2532),(3881,7726408)],
      .solve (.binary 0) [(7759,5794),(1109,1725300489972500178299)],
      .solve (.binary 2) [(7759,6885),(647,5244805308279289666406636730063677)],
      .solve (.binary 0) [(7759,4953),(1553,5897892182765854)],
      .solve (.binary 1) [(7759,5153),(353,29396330308952145459862432584176862469207865718064853852)]] (by decide +kernel)
  have b7767 : Scope 7767 7775 :=
    certify 7767 [
      .solve (.binary 0) [(7759,1427),(863,2512136295632497401761087)],
      .solve (.binary 3) [(7759,4356),(971,372253554819705257162861)],
      .solve (.binary 0) [(7759,1892),(457,541877544004089580345178993990656303787693802)],
      .solve (.binary 1) [(7759,1716),(457,1100052271876052805078734846490927028249246080)],
      .solve (.binary 0) [(7759,1949),(409,16042706117120372326476628998614362808342180953452)],
      .solve (.binary 2) [(7759,214),(67,6977508120687694246304354367333614917183943144197681492688205590229312610793948077630142096125729954009022387019239251579462514746621843979144326187070341252401878596475175865617825324779415070386656946955139391)],
      .solve (.binary 0) [(7759,2727),(2591,1663049126)],
      .solve (.binary 1) [(7759,2111),(2591,1600486647)]] (by decide +kernel)
  have b7775 : Scope 7775 7783 :=
    certify 7775 [
      .solve (.binary 0) [(7759,3203),(311,177933069711367198434197037293423046309145957488464370866737816)],
      .solve (.binary 5) [(7759,1670)],
      .solve (.binary 0) [(7759,7687),(101,21089175555092413850819828826332895691699656912553168241840622602560001910011590665048978067464589320735558760683438940894436906324446972873588231730898669)],
      .solve (.binary 1) [(7759,928),(3889,1445911)],
      .solve (.binary 0) [(7759,6915),(2593,13394101740)],
      .solve (.binary 2) [(7759,4973),(389,2453268707008215414832495266114649585003758898756188)],
      .solve (.binary 0) [(7759,912),(251,96920168148069323729635371727759169049490112696893291985969898433461793501)],
      .solve (.binary 1) [(7759,6870),(1297,256045120690720675)]] (by decide +kernel)
  have b7783 : Scope 7783 7791 :=
    certify 7783 [
      .solve (.binary 0) [(7759,151),(181,9980016387767863849512792981702905792844694891782295711698042754834477696142462004402567438567020)],
      .solve (.binary 3) [(7759,1871),(139,71034928044109311096575812419559278290077289449235974558195413629131745754530259324104353982157802684829711810101897586)],
      .solve (.binary 0) [(7759,4000),(173,3104364512940989341257480617698359752637844868521621088624751852094843754664567850529640423188351342)],
      .solve (.binary 1) [(7759,5918),(229,77966460887385826363331518708181336844795026822670879201809083792514198428247145)],
      .solve (.binary 0) [(7759,4055),(599,465207287763519244294222811098408782)],
      .solve (.binary 2) [(7759,1118),(59,432007224571105604945649979446860635013594831771883996439736477624560581577959108720281514807925324617877902820804869354912271448933419573917665983406555085585509385099394491533902931295728862955109976922335864274257025315347270300595)],
      .power 7789 0,
      .solve (.binary 1) [(7789,649)]] (by decide +kernel)
  have b7791 : Scope 7791 7799 :=
    certify 7791 [
      .solve (.binary 0) [(7789,6058),(53,1109959052129337037898486019084910171898117425815531965113645321343499872489889457297333702137103988470616527763324230134260223419707776131548014025481467322243176082317423259307296392827404760956375810791502297305192228545597636781069499732093900451876)],
      .solve (.binary 4) [(7789,1820)],
      .power 7793 0,
      .solve (.binary 1) [(7793,3247)],
      .solve (.binary 0) [(7793,5712),(1559,221138314813615)],
      .solve (.binary 2) [(7793,5774)],
      .solve (.binary 0) [(7793,4306),(113,2359185826691378324563987574202480887499598044106365913759101721703917648107270096705746095750338683550642140508836480226251804909492131672655)],
      .solve (.binary 1) [(7793,4909),(557,58396637659843532090679938053045186344)]] (by decide +kernel)
  have b7799 : Scope 7799 7807 :=
    certify 7799 [
      .solve (.binary 0) [(7793,2006),(709,13789535479991810373760192774361)],
      .solve (.binary 3) [(7793,3780)],
      .solve (.binary 0) [(7793,368),(269,14701237260630054503774333428503933295513281607993008427714294516187368)],
      .solve (.binary 1) [(7793,7663),(83,2144472095609301786636217063402769971423451235797173059087659418099979419992968457352782435406452530567717684273061040487980061637323631468350338404231492268825835237445781529976939)],
      .solve (.binary 0) [(7793,4141),(17,396711772894967586893168495598399)],
      .solve (.binary 2) [(7793,836),(1951,10146474974452)],
      .solve (.binary 0) [(7793,2162),(223,10358515924986819577372150531135443782324978515627812930326675675429712046960846899)],
      .solve (.binary 1) [(7793,7545),(1301,2092084323377612039)]] (by decide +kernel)
  have b7807 : Scope 7807 7815 :=
    certify 7807 [
      .solve (.binary 0) [(7793,3990),(211,63641851293881847384840631395919714318137486006961649795698577546944825416449961324468)],
      .solve (.binary 7) [(7793,2363)],
      .solve (.binary 0) [(7793,6943),(137,59061870302832275428490941586006993438074439207441528722441689701932636305636858404826712022534581748017487362833771081912)],
      .solve (.binary 1) [(7793,1509),(71,196024348769276081789791691950802358973322849232238355934458354867149965546962474498613472505175432425105366050727183097797166451652264663119292855012905689629568071341148480223737924899638073925938938503)],
      .solve (.binary 0) [(7793,6965),(107,9004945403767835385109267182090700901982488897345681848025870097618674909944923838958684588865176367838588571489845220642305082105919247882625371940)],
      .solve (.binary 2) [(7793,2739),(31,1400202189843431280097558383063030999450828852332453786605451419915560094595437248207302336169059394510880036462860061498666986226245282073548863703130971532864059720924671899395718287957378231910618360621480474195744118747239162097198821227601322452051525632089695468425665716285716117073197905774142621811739466438910002775883910751142802526818780852618670656746879299031804)],
      .solve (.binary 0) [(7793,6279),(601,341197479275894208359106228331012966)],
      .solve (.binary 1) [(7793,6733),(3907,6427946)]] (by decide +kernel)
  have b7815 : Scope 7815 7823 :=
    certify 7815 [
      .solve (.binary 0) [(7793,6431),(521,48857904599465126270441748035735813967670)],
      .solve (.binary 3) [(7793,5343),(977,206750290590732455744710)],
      .power 7817 0,
      .solve (.binary 1) [(7817,3257)],
      .solve (.binary 0) [(7817,2392),(1117,17998058612400823455)],
      .solve (.binary 2) [(7817,6935)],
      .solve (.binary 0) [(7817,5100),(79,46868012392400693058803262837817862171072165015296266526700457799938453420875125862199594081906363372369230182562037492101738854157785319210239788394193772922082400003068163317153826734059)],
      .solve (.binary 1) [(7817,4174),(3911,3200815)]] (by decide +kernel)
  have b7823 : Scope 7823 7831 :=
    certify 7823 [
      .power 7823 0,
      .solve (.binary 4) [(7823,7171)],
      .solve (.binary 0) [(7823,1158),(313,220632273465991206754271154717783326803650352029773306616058581)],
      .solve (.binary 1) [(7823,138),(43,1780285317312176540786076502688558200634776161803587387227903179218922618408711495112024692677542207327129515555403900624871182016739124031693538290695785122467094110498397324622720606036547169883939164205397350353294242138327000815709277252485014185881697244699965338539602627929412412653449923915)],
      .solve (.binary 0) [(7823,3675),(2609,1723729800)],
      .solve (.binary 2) [(7823,3670),(103,321262398367651369898724203444938142296897628845388254700430017049700171963214804155738361021957526347810206958800883029129522034331812504543306642894979)],
      .power 7829 0,
      .solve (.binary 1) [(7829,3262)]] (by decide +kernel)
  have b7831 : Scope 7831 7839 :=
    certify 7831 [
      .solve (.binary 0) [(7829,26),(191,2568657502821700444063198096634930337681385281147588030274875431779436095444282431433456882145)],
      .solve (.binary 3) [(7829,7238)],
      .solve (.binary 0) [(7829,1802),(373,785980305095307728874293708495059053189518371620162334)],
      .solve (.binary 1) [(7829,6007),(3917,13700213)],
      .solve (.binary 0) [(7829,3177),(1567,5313493820600072)],
      .solve (.binary 2) [(7829,1718),(653,1458923127711508456246715102976321)],
      .solve (.binary 0) [(7829,775),(461,678905277759397841012096709127274366875634031)],
      .solve (.binary 1) [(7829,4229),(3919,5439357)]] (by decide +kernel)
  have b7839 : Scope 7839 7847 :=
    certify 7839 [
      .solve (.binary 0) [(7829,2030),(67,4140652676190954557021184005805565730865629312060486434083706547858346356792261159298895542014058068158052449426812524721671153769447446756511028636998853605136550474719488205292812606409174975047126061259907461657)],
      .solve (.binary 5) [(7829,5805)],
      .power 7841 0,
      .solve (.binary 1) [(7841,3267)],
      .solve (.binary 0) [(7841,2719),(31,78375011111198900094070163677746594702771372347197872550400827254756671355659302864976992212334831077151361939442469879904843625228336826288166978757879718625500357812785216565910752133313956613502797443526983886558815560027714329278650804974702102328352333085398384088752245361836062090675708503764283422305668318902543242255329239821131607181996262181848628989968587965945812)],
      .solve (.binary 2) [(7841,4511)],
      .solve (.binary 0) [(7841,4514),(523,56340443954645029252780534737647980480703)],
      .solve (.binary 1) [(7841,5695),(3923,4135396)]] (by decide +kernel)
  have b7847 : Scope 7847 7855 :=
    certify 7847 [
      .solve (.binary 0) [(7841,5972),(59,21757496041665381688190934321756368685996280226690363800986138282600701335127717712006027892906005944403440408044510792260468769094372550794673433554683980342863387257346020258771935343225377180788377306090190444294406745211385459392228)],
      .solve (.binary 3) [(7841,5328)],
      .solve (.binary 0) [(7841,5257),(167,37844864054227914679810937809337934060433788778577216462997307788428657596737492603040446187862460608787)],
      .solve (.binary 1) [(7841,4901),(157,3418700741169894450345808287262942300611179117201293211459035583415988803341254288791963467288327273739996044)],
      .solve (.binary 0) [(7841,7044),(2617,1074132938)],
      .solve (.binary 2) [(7841,5751),(151,13137682200895508627005636334724785838328676270521541363269662874167129782084929707930054130695440308763953478084)],
      .power 7853 0,
      .solve (.binary 1) [(7853,3272)]] (by decide +kernel)
  have b7855 : Scope 7855 7863 :=
    certify 7855 [
      .solve (.binary 0) [(7853,6250),(1571,3026709924428236)],
      .solve (.binary 4) [(7853,4889)],
      .solve (.binary 0) [(7853,681),(97,49844081443731568071074268395650719051311831771730620945544105297348092294942367352595274482621733725029262528501397008395446076748177765582496766282831678625296)],
      .solve (.binary 1) [(7853,4204),(3929,3129764)],
      .solve (.binary 0) [(7853,3339),(271,6999723887928532890347967509530900251410821314006304254993272985511307)],
      .solve (.binary 2) [(7853,2110),(131,7735962791931729477569594282816640568679333221501169785141018616194100171588503966039355167079498717303471955026541697060228511)],
      .solve (.binary 0) [(7853,5694),(1123,1803706905168999442181)],
      .solve (.binary 1) [(7853,3984),(3931,14671703)]] (by decide +kernel)
  have b7863 : Scope 7863 7871 :=
    certify 7863 [
      .solve (.binary 0) [(7853,1720),(2621,7409987207)],
      .solve (.binary 3) [(7853,4053),(983,593332355042189009889102)],
      .solve (.one 167) [(7853,5300),(983,814626666824747510014236)],
      .solve (.binary 1) [(7853,1164),(19,5337000223025058548528383969851266808211390473837321622972686803060248359612012019618522321879393841092077590714696202628226980377608896410539106839997227522325009616635239557642834716369739725120238569736513307008147940557041532047944960683698701451675780400109053436313164841925713642664275001575098806866326427146020292228418883152259232198141772190271807609389959662850327349389710867894053130826876680258504139391832911727435661506410913480568067774236969099201840023598959953439076558637288117564996087744631516946147851759)],
      .power 7867 0,
      .solve (.binary 2) [(7867,4589)],
      .solve (.binary 0) [(7867,4442),(61,68116467866571486285349783996999358131124039727439513026456168378504087017276479197484576837098750561261179806116291751697454951022813759965557129882854085968676996261495837895104776382361058582969768678890603242061656522986437526)],
      .solve (.binary 1) [(7867,1021),(787,74597069860859037876295915073)]] (by decide +kernel)
  have b7871 : Scope 7871 7879 :=
    certify 7871 [
      .solve (.binary 0) [(7867,7082),(463,461497751491721278665478692471223307382748736)],
      .solve (.binary 6) [(7867,7715)],
      .power 7873 0,
      .solve (.binary 1) [(7873,656)],
      .solve (.one 167) [(7873,7433),(127,6222308149447462706027583324864142654683722864787943222073294725066339128810301515315234385950503690878624496863369568126698474305)],
      .solve (.binary 2) [(7873,1169)],
      .power 7877 0,
      .solve (.binary 1) [(7877,3282)]] (by decide +kernel)
  have b7879 : Scope 7879 7887 :=
    certify 7879 [
      .power 7879 0,
      .solve (.binary 3) [(7879,4596)],
      .solve (.binary 0) [(7879,7168),(71,3914360940082076291074338631575297512448480503190347380776444116632514196514943400450213444972088553577105904280884603439267981350400248549380114042052026438831366338719872840997643695955509379898480238427)],
      .solve (.binary 1) [(7879,2119),(563,276944700053884573112759411006507075271)],
      .power 7883 0,
      .solve (.binary 2) [(7883,7226)],
      .solve (.binary 0) [(7883,6629),(83,115949071934839923429251222137675847986804108457370637419832420637754053856380913726613392091215473073960373989945510687150860236568398905092816803781006496835984752359914253185295802)],
      .solve (.binary 1) [(7883,2831),(3943,11165905)]] (by decide +kernel)
  have b7887 : Scope 7887 7895 :=
    certify 7887 [
      .solve (.binary 0) [(7883,3569),(239,437745268031081253977438077772080892007981259664809040217224435110886123364555)],
      .solve (.binary 4) [(7883,6295)],
      .solve (.one 223) [(7883,6196),(29,55030332558015676198670399122163712896046651477254706085538814688308308694260747351112925609186469858669264021873576836381802341311824446219139928962312890916494889307435712099381400256827137196546008608719040730626225486441370764522856086819864791740992634012211732554198210528641321817540046213472949655725111631102179500087920149395167622148627342418267425436018965728918617810255659658944101372)],
      .solve (.binary 1) [(7883,4789),(263,1134640955477702098953975088776040766377791680917012824305203779543177659)],
      .solve (.binary 0) [(7883,2402),(607,578980709882598038901278152486703641)],
      .solve (.binary 2) [(7883,1651),(1973,12331111244533)],
      .solve (.binary 0) [(7883,3530),(877,286028090351592266070562393)],
      .solve (.binary 1) [(7883,4745),(3947,8487910)]] (by decide +kernel)
  have b7895 : Scope 7895 7903 :=
    certify 7895 [
      .solve (.binary 0) [(7883,2938),(1579,1021797509812220)],
      .solve (.binary 3) [(7883,1169),(1579,378932172913822)],
      .solve (.binary 0) [(7883,4763),(149,2941327763379120312060991222559366834593237012925683775281227355357163964989231883149846452858847660916237463672799)],
      .solve (.binary 1) [(7883,1038),(359,71929205633406320859426979716278289399913477639678739626)],
      .solve (.binary 0) [(7883,3864),(2633,4509026074)],
      .solve (.binary 2) [(7883,4851),(79,5394312140567043254789916552429697910643244608159551503114058020883780472533205420928314668833310456079719364431059433722876070314110892392184718281814738376142171973842976591470881389416105)],
      .power 7901 0,
      .solve (.binary 1) [(7901,3292)]] (by decide +kernel)
  have b7903 : Scope 7903 7911 :=
    certify 7903 [
      .solve (.binary 0) [(7901,4928),(1129,622558950268958549874)],
      .solve (.binary 5) [(7901,3571)],
      .solve (.binary 0) [(7901,1044),(31,144700293875307858043480130845377011031658523062235229147309589163587520947666714002426004595658791824417262124510435813767692705048882211707513221258071659805118471478573696858916638575358204748853260757807348550513767268875615926555157949425407529925220634444190557936320956650315241077972672046800975922372528165112372179375846266146768511441674377684391940118179196110378230384)],
      .solve (.binary 1) [(7901,2313),(67,58169491628424539018797601113816338048735291424797829433247151878457900466303576137995299351613200243251888422601920822102019828544224437998624440798794568705226088896014923095861495583634867819314660797215544970552)],
      .power 7907 0,
      .solve (.binary 2) [(7907,7248)],
      .solve (.binary 0) [(7907,6011),(719,24839106625978485910294570319651)],
      .solve (.binary 1) [(7907,4406),(113,239009929614457569571344671782294851780792986020758482682943668518949359558593941204829744444929162066852064909870357130862406432080239531004134)]] (by decide +kernel)
  have b7911 : Scope 7911 7919 :=
    certify 7911 [
      .solve (.binary 0) [(7907,1118),(293,1008319180846885457578157567867393104571408058954484575597935127253)],
      .solve (.binary 3) [(7907,3201)],
      .solve (.binary 0) [(7907,7449),(193,3967871101681466900567324286328168111707322521633066479061601873987823076663795477417531289467)],
      .solve (.binary 1) [(7907,5974),(1319,3971741999967333900)],
      .solve (.binary 0) [(7907,1607),(1583,8871434394299908)],
      .solve (.binary 2) [(7907,7762),(1979,12737760277395)],
      .solve (.binary 0) [(7907,2968),(29,1419026700839411957448724474332244104287128107560045394740042080867469092977214505738586027827419398808895528269337275308383825033876679638342517877198182635071043116415248411013604121080758979277604785358835661221141399158376942997451886393206953635646707262540350633308999004268077394369334951425108694868310446445580600518436751345533825755827687852804814116539129196524081539641551697156458198876)],
      .solve (.binary 1) [(7907,2228),(107,181534479081754478560681023917219781951555055911389943942402494037814237421256160201883266147696111623168889323614519243872894194669466580399569850674)]] (by decide +kernel)
  have b7919 : Scope 7919 7927 :=
    certify 7919 [
      .power 7919 0,
      .solve (.binary 4) [(7919,7259)],
      .power 89 1,
      .solve (.binary 1) [(7919,7081),(233,210739984846877017556397940636331713989363528372842476109431049096288236823334621)],
      .solve (.binary 0) [(7919,7739),(139,5426181042993621877407856645076986035519309689648849807704390097635890303918874156212259670459191341489852498091530082328)],
      .solve (.binary 2) [(7919,7193),(283,370715283742562694084213002843547942356161579250273759427157552530739)],
      .solve (.binary 0) [(7919,7628),(317,13627645849450962532981703665503047414455340294486482568146703)],
      .solve (.binary 1) [(7919,3906),(1321,3641550399175934853)]] (by decide +kernel)
  have b7927 : Scope 7927 7935 :=
    certify 7927 [
      .power 7927 0,
      .solve (.binary 3) [(7927,4624)],
      .solve (.binary 0) [(7927,5781),(881,214937531356008439050095574)],
      .solve (.binary 1) [(7927,3437),(61,5268968336068632825637073087258380608356560419152429156159192577133307501439265630627262495648077484187307702749993925588703942684912141679962920190021660986390415037289895572741261959511562233979601835471229355579943801751574239539)],
      .solve (.binary 0) [(7927,6822),(103,59562048657362563979223467318691531581844820387934944528002672806669939300092221872970600392136438165066879132496830963709682806272369232210141593289469136)],
      .solve (.binary 2) [(7927,4719),(661,4254192306485742646988987843095258)],
      .power 7933 0,
      .solve (.binary 1) [(7933,661)]] (by decide +kernel)
  have b7935 : Scope 7935 7943 :=
    certify 7935 [
      .solve (.binary 0) [(7933,2836),(23,197078446505943395628)],
      .solve (.binary 8) [(7933,5494)],
      .power 7937 0,
      .solve (.binary 1) [(7937,3307)],
      .solve (.binary 0) [(7937,1203),(467,119119178509636900730378863459938213068121278)],
      .solve (.binary 2) [(7937,5592)],
      .solve (.binary 0) [(7937,1515),(2647,7761690403)],
      .solve (.binary 1) [(7937,5787),(19,7150008635556373311094060469)]] (by decide +kernel)
  have b7943 : Scope 7943 7951 :=
    certify 7943 [
      .solve (.binary 0) [(7937,2973),(47,3596605551760107862054448276143030051310264685512506969279476592502752154852522512645584206221350693794155640495125133115281958986149896236209564282165918892826970182057253999406909019588137093042506726338759861808880433511566541660741031217493199353892953153855643672781490670305224)],
      .solve (.binary 3) [(7937,5938)],
      .solve (.binary 0) [(7937,3239),(227,19769083509652773124680255107299588464419330383391842681893836246841489049383238670)],
      .solve (.binary 1) [(7937,4300),(137,4882338741728374099062200972433573267188642823492122392797571347282166364166291775609953155221780308273030495561374914304568)],
      .solve (.binary 0) [(7937,607),(883,224653963760043559303733135)],
      .solve (.binary 2) [(7937,6474),(1987,13499003033506)],
      .power 7949 0,
      .solve (.binary 1) [(7949,3312)]] (by decide +kernel)
  have b7951 : Scope 7951 7959 :=
    certify 7951 [
      .power 7951 0,
      .solve (.binary 4) [(7951,4638)],
      .solve (.binary 0) [(7951,490),(241,3961753288550078510625070707306307453986509785589974933146093093957365936670460)],
      .solve (.binary 1) [(7951,6161),(97,2629493910549137284030181141503889687496397862063052231285107449625451513302247625036001095086687675773341411658473291707390817085762265543417107517301652472548853)],
      .solve (.binary 0) [(7951,6579),(43,101959145991599948354365390635179840028072535889645629452094672263535794822909684201926602816841948839279681984973825657049241740740000223145017222100372883050315111768950338923084513434054289782660494878868883046529854269271500398858490669272936864541484146189558323165626672258910791699595397387130253)],
      .solve (.binary 2) [(7951,7717),(13,416282601036435128075418288779737938340464682665486355113601863437460197276537744487154346943503737042570125215723439825119730979384515871849101887399684387507897203705898280454836866181792191080353020075875314870245371853313469207800832827458158707904387978315036863548680267817620932442070762277416100815115810200381491668345779582162287612847492132150844367708722069419334112328777204390330125613532672725792879245707746043433465616966917009431638441281623084980577927290864135161987618720079216885753671066232951887499630178034240230486744277968538488801385775798538444315273887225122712940575329249592939861405005667339830295128383891979310222986088966661927182187896470842707)],
      .solve (.binary 0) [(7951,2322),(109,36143542123348405223323763558712929681972150517645019888930474535165182435956941825079746036495206130525417803890376846070231380228340224255549565392)],
      .solve (.binary 1) [(7951,3942),(173,7135078539077088076012166522302963973412211919938628647055855861854466136768044317015184845012767143707)]] (by decide +kernel)
  have b7959 : Scope 7959 7967 :=
    certify 7959 [
      .solve (.binary 0) [(7951,7015),(379,13197400599038533126600544191270720909756675072750452)],
      .solve (.binary 3) [(7951,2333),(199,16084501726236326814029122155089665775473323561468141810079503307909026689444978597879243556)],
      .solve (.binary 0) [(7951,7635),(419,17345305144203464920385959560742671239715360425520)],
      .solve (.binary 1) [(7951,5697),(1327,2870004055219763091)],
      .power 7963 0,
      .solve (.binary 2) [(7963,4645)],
      .solve (.binary 0) [(7963,7730),(59,22021718816292334174478001261101529499302585227216679394383967370637195285801102739151050488738861324375910963522461074792297486654809825587720442918490896393294207001145475503831491160666894972400138128833721375996496166970096370018598901)],
      .solve (.binary 1) [(7963,6065),(569,264901871654350545031628192387684979515)]] (by decide +kernel)
  have b7967 : Scope 7967 7975 :=
    certify 7967 [
      .solve (.binary 0) [(7963,1639),(257,482778525740638345670578902229166243160811635932313514623204838405628928056)],
      .solve (.binary 5) [(7963,6978)],
      .solve (.binary 0) [(7963,1160),(613,1183236517114376446130421815583325033)],
      .solve (.binary 1) [(7963,936),(797,91580593295356611168422657251)],
      .solve (.binary 0) [(7963,375),(2657,14918930146)],
      .solve (.binary 2) [(7963,5275),(1993,23220172539)],
      .solve (.binary 0) [(7963,591),(67,8394305099609571938404946129963013895765589516112245338010729710748712271734433342522768423767445941067844248835605156321532113400473141711921145347289975398475163209159466216420493197005444975449924693810805656884672)],
      .solve (.binary 1) [(7963,5363),(443,63895752060551245065488346575150928913156739797)]] (by decide +kernel)
  have b7975 : Scope 7975 7983 :=
    certify 7975 [
      .solve (.binary 0) [(7963,2499),(29,1113480254395269485580028597558282055434660812637486078915017942092892781849024556964998751211158297645170394276819780234286098849021676264362890591241653976883384939873604171847670879046518734086816869585629557667552209226263839692326729621040896829856744096521204786376890977328862162153651697255042864508688092939453207537876284746616328707140474067920123208488235628074396359138052059296827977188101)],
      .solve (.binary 3) [(7963,4958),(997,384310814510180659098634)],
      .solve (.binary 0) [(7963,5169),(2659,16454205902)],
      .solve (.binary 1) [(7963,2083),(3989,7731640)],
      .solve (.binary 0) [(7963,2425),(101,128209193034468334422632033915029194627380442522548861419446183206152617444209563453595440979713637757816402087725610346284033996386513413279458258768721988059)],
      .solve (.binary 2) [(7963,1295),(19,1103447474685011254561512240814959065144844899591542409918866048369938416205159432639074759492213084373635700209984858360140708274392551399655589232883766655371558648139769535758732020052809958996256936274558801411424270315554669526347408691363055395901628132620172987337114177033546986423908540775051948695940079924521786487115483530506672862967056776481493907109859156098919731101860104293218849443463145856395621252597370346302239822907277466112906123101917686332729079184411011412414262544208670408307721315314444539462444916920543487)],
      .solve (.binary 0) [(7963,3383),(347,2957812194612193139875796996472770829848359503558262100194)],
      .solve (.binary 1) [(7963,6882),(307,7486961704438294228574620974614742679430924968123766493008867171)]] (by decide +kernel)
  have b7983 : Scope 7983 7991 :=
    certify 7983 [
      .solve (.binary 0) [(7963,7789),(887,95910684600149520403841969)],
      .solve (.binary 4) [(7963,3172),(499,6598676579853528110580807248664566647967652)],
      .solve (.binary 0) [(7963,3163),(1597,3256321637247371)],
      .solve (.binary 1) [(7963,830),(1597,1661328980602546)],
      .solve (.binary 0) [(7963,4889),(163,1818293337022520042900242337304472385644522977351870354546573613280640877127632713752512488354182150145492769)],
      .solve (.binary 2) [(7963,7458),(1997,10740519807330)],
      .solve (.binary 0) [(7963,4566),(2663,1663644043)],
      .solve (.binary 1) [(7963,4143),(47,172882289349477952091497025109941794194815159188177613334395640324409439975709960683490427876542020586055851137897135347798077164338549749211567157834322885647894756895328604498181664276679398504077250872544322826273623549889671486952202337849306399909150148370897219894603140237576218)]] (by decide +kernel)
  have b7991 : Scope 7991 7999 :=
    certify 7991 [
      .solve (.binary 0) [(7963,3905),(131,861146652823155568842692774765302314861088510929244757293007888108701962479016882365151944126638308545627502119381066066450660803)],
      .solve (.binary 3) [(7963,4689),(37,524412669172214085258502308174911962878813999064474283301248987921031869534657334064610124500362651952332990662198952510506744864806502970441259039774123142557635376341675549915981596068378592854755485006641996433138215368025477816242074936915633917869921113966671248886409678611427623022928934453086446904171152964273687550759545015577527)],
      .power 7993 0,
      .solve (.binary 1) [(7993,666)],
      .solve (.binary 0) [(7993,451),(41,182087211585708106497748724074176826658392285791247667616222462272676750966707087839581480098045414857261895145585136969742251786602321638421174946395853675946521279204232832972147061474440419651788087028335052196724012467107004882778993111047794090949240155769149659364003411705063450032170078807817162671510326457)],
      .solve (.binary 2) [(7993,1424)],
      .solve (.binary 0) [(7993,5150),(727,6035497083597645461857826917320)],
      .solve (.binary 1) [(7993,3874),(43,5662070995204085856354964018194933014514271690984252173003615262420089917813986786343556825949063902024171060103585411448786168630697944139950038935362841945164622907551585467029695161449222410917743095033707195331885213939507952970176124315160315019699158952887425797269582444410034339970587498095776501)]] (by decide +kernel)
  have b7999 : Scope 7999 8001 :=
    certify 7999 [
      .solve (.binary 0) [(7993,7660),(421,28783782590377333107312597530785061685892415220298)],
      .solve (.binary 6) [(7993,6550)]] (by decide +kernel)
  exact (append (append (append (append (append b7751 b7759) (append b7767 b7775)) (append (append b7783 b7791) (append b7799 b7807))) (append (append (append b7815 b7823) (append b7831 b7839)) (append (append b7847 b7855) (append b7863 b7871)))) (append (append (append (append b7879 b7887) (append b7895 b7903)) (append (append b7911 b7919) (append b7927 b7935))) (append (append (append b7943 b7951) (append b7959 b7967)) (append (append b7975 b7983) (append b7991 b7999)))))

theorem degree_band : Scope 6001 8001 :=
  (append (append (append block6001 block6251) (append block6501 block6751)) (append (append block7001 block7251) (append block7501 block7751)))

end SunCluster8000

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R1_H3_R1.H3 := by
  intro n hl hu _
  exact SunCluster8000.degree_band n hl (by omega)
