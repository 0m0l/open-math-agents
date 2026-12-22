import OMAReductions.R_oeis_a002893_R1_H2_R1_H3_R1

-- Credit: @damred
/-!
# Sun's Barrucand polynomial: all degrees 4001 to 6000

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
namespace SunCluster6000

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
end SunCluster6000

namespace SunCluster6000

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

end SunCluster6000

namespace SunCluster6000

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

end SunCluster6000

namespace SunCluster6000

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

end SunCluster6000

namespace SunCluster6000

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

end SunCluster6000

namespace SunCluster6000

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

end SunCluster6000

/- One-step Babbage congruence: from the family block of
reductions/oeis-a002893.R1.H2.R1.H2.R1.lean (see also
reductions/oeis-a002893.R3.lean, @teamwong111), namespace changed. -/

namespace SunCluster6000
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
end SunCluster6000

namespace SunCluster6000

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

end SunCluster6000

namespace SunCluster6000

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

end SunCluster6000

namespace SunCluster6000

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

end SunCluster6000

namespace SunCluster6000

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

end SunCluster6000

namespace SunCluster6000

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

end SunCluster6000

/- Binary lower bound and reciprocal transfer: from
reductions/oeis-a002893.R3.lean (@teamwong111), namespace changed.
This source also credits the mathematics.distributed.systems project,
OeisA002893.lean, Copyright (c) 2026, released under the Apache 2.0 license:
https://mathematics.distributed.systems/proofs/open-arithmetic-galois-domb/OeisA002893.lean -/

namespace SunCluster6000.Binary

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

end SunCluster6000.Binary
open Polynomial Finset

namespace SunCluster6000.Binary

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

end SunCluster6000.Binary

open Polynomial Finset
namespace SunCluster6000.Binary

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

end SunCluster6000.Binary
open Polynomial Finset OMA.S_oeis_a002893

namespace SunCluster6000

lemma g_natDegree (n : ℕ) : (g n).natDegree = n := by
  have hc (i : ℕ) : (g n).coeff i =
      if i ≤ n then (((n.choose i)^2 * (2*i).choose i : ℕ) : ℚ) else 0 := by
    simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Finset.mem_range]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by simp [hc, hi.not_ge])
  · simpa [hc] using (Nat.choose_pos (show n ≤ 2*n by omega)).ne'

end SunCluster6000

namespace SunCluster6000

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

end SunCluster6000

namespace SunCluster6000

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

end SunCluster6000

namespace SunCluster6000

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

end SunCluster6000

namespace SunCluster6000

/- A solve ticket lists its final test and the pairs (p, U) in order.
U is packed in base p as described at unpack; when a=1 the scalar is
given before including the tail denominators. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block4001 : Scope 4001 4251 := by
  have b4001 : Scope 4001 4009 :=
    certify 4001 [
      .power 4001 0,
      .solve (.binary 1) [(4001,1667)],
      .power 4003 0,
      .solve (.binary 2) [(4003,2335)],
      .solve (.binary 0) [(4003,3678),(89,3976265002719580673737045958478826020082583486501172682393410731271844420569492041421021)],
      .solve (.binary 1) [(4003,770),(2003,2470019)],
      .power 4007 0,
      .solve (.binary 3) [(4007,3673)]] (by decide +kernel)
  have b4009 : Scope 4009 4017 :=
    certify 4009 [
      .solve (.binary 0) [(4007,767),(211,7233782950016504627154292870702711079051062)],
      .solve (.binary 1) [(4007,1899),(401,46704880674012602867010604)],
      .solve (.binary 0) [(4007,625),(191,654160331573923703837638945305399579110807757822)],
      .solve (.binary 2) [(4007,2021),(59,1933535234222592000463461396109789883666943243145024542488715859726364843338482351550299187850856091022655593355742315169)],
      .power 4013 0,
      .solve (.binary 1) [(4013,1672)],
      .solve (.binary 0) [(4013,1870),(73,2248165124256807352148721532246345779251004451363350817489678735352957320486470313984587788210900298781)],
      .solve (.binary 4) [(4013,1557)]] (by decide +kernel)
  have b4017 : Scope 4017 4025 :=
    certify 4017 [
      .solve (.binary 0) [(4013,2622),(103,2376203915388623349185714712400855763132868390954687365631741566569656078666504)],
      .solve (.binary 1) [(4013,2789),(41,85113776517354409801803209133694275034491310074719261458066499292126782917122437365057214318625081478800198696297719197606126262295056684497109233333305077070)],
      .power 4019 0,
      .solve (.binary 2) [(4019,3684)],
      .power 4021 0,
      .solve (.binary 1) [(4021,335)],
      .solve (.binary 0) [(4021,3437),(149,22445891840800289206397596825640223046801934268320152766863)],
      .solve (.binary 3) [(4021,1968)]] (by decide +kernel)
  have b4025 : Scope 4025 4033 :=
    certify 4025 [
      .solve (.binary 0) [(4021,2634),(23,11340056160517499087650767276950308980521896032394676992876682524583094513982157207522619215917452407781198720935998569236475786711722419454335576483085621528695838820513273066996479444088470845016663802416633064854088943986458413342336786)],
      .solve (.binary 1) [(4021,3650),(61,3733605096380105249853970127832684490031094416778084074065551429819450349861708595625186218715120241899538113988802880)],
      .power 4027 0,
      .solve (.binary 2) [(4027,2349)],
      .solve (.binary 0) [(4027,1049),(79,989231453814596796618781515862415426372183643246679552657603742657608314397173160945243969134609)],
      .solve (.binary 1) [(4027,1086),(31,61183980722210967545731895882049058221724127805346913838713317953071666308856215738002449127150496602090896654394898495032267681919626367550085165973683596317902225642698205516058576665869303819)],
      .solve (.binary 0) [(4027,429),(139,98686999995739855422797462961975283980732520869769315931535603)],
      .solve (.binary 6) [(4027,780)]] (by decide +kernel)
  have b4033 : Scope 4033 4041 :=
    certify 4033 [
      .solve (.binary 0) [(4027,1844),(109,559825511375287519873891349824020835435977875134643869935327801932223910470)],
      .solve (.binary 1) [(4027,441),(2017,4043635)],
      .solve (.binary 0) [(4027,198),(269,379543149070082868552924684779373956)],
      .solve (.binary 2) [(4027,587),(1009,904870582203)],
      .solve (.binary 0) [(4027,2467),(367,3654578666734828119157111316)],
      .solve (.binary 1) [(4027,521),(673,11246057286015615)],
      .solve (.binary 0) [(4027,2475),(577,5090483409717091414)],
      .solve (.binary 3) [(4027,513),(101,66717541975691991587081640742213088660393406185945743045520823088742763253814717)]] (by decide +kernel)
  have b4041 : Scope 4041 4049 :=
    certify 4041 [
      .solve (.binary 0) [(4027,3518),(449,13718706838730193934481)],
      .solve (.binary 1) [(4027,3386),(47,282187140862075772575541285155386280100396192395327576025905142014284454598924911380976050992543753019734445365548215052590639957685177257007967)],
      .solve (.binary 0) [(4027,3735),(311,104539179157182794953556259231283)],
      .solve (.binary 2) [(4027,1981),(337,1940546632861487876344120077998)],
      .solve (.binary 0) [(4027,2778),(809,35717821532993)],
      .solve (.binary 1) [(4027,3858),(809,313261761216682)],
      .solve (.binary 0) [(4027,2515),(71,842830092616100531115551153982207846322543852961650941550369530756686182792741159422247467863944949391965)],
      .solve (.binary 4) [(4027,621),(23,441361826614964868338412718351330112024214744485935812399240578392316046540237028159122730946087916596503731454853258299176201839771178329045667653058146631140117863288237748922733130543649320772394963340481400959488865666522302806514437969)]] (by decide +kernel)
  have b4049 : Scope 4049 4057 :=
    certify 4049 [
      .power 4049 0,
      .solve (.binary 1) [(4049,1687)],
      .power 4051 0,
      .solve (.binary 2) [(4051,2363)],
      .solve (.binary 0) [(4051,3078),(193,890171396648307079111373441601779168288400859028)],
      .solve (.binary 1) [(4051,2463),(2027,3575208)],
      .solve (.binary 0) [(4051,3628),(811,329696406141799)],
      .solve (.binary 3) [(4051,3525)]] (by decide +kernel)
  have b4057 : Scope 4057 4065 :=
    certify 4057 [
      .power 4057 0,
      .solve (.binary 1) [(4057,338)],
      .solve (.binary 0) [(4057,334),(41,3712331360300675703368119958773063650226529324916672604376353760205171787610846224658327568418381845386336156959970255915152427175745116476173527119571193311069)],
      .solve (.binary 2) [(4057,923)],
      .solve (.binary 0) [(4057,14),(131,273985443011296490258109893807785916400532598000112946612977254466)],
      .solve (.binary 1) [(4057,1168),(677,67477327311325384)],
      .solve (.binary 0) [(4057,130),(239,9526692241260994536819774835364796063602)],
      .solve (.binary 5) [(4057,1364)]] (by decide +kernel)
  have b4065 : Scope 4065 4073 :=
    certify 4065 [
      .solve (.binary 0) [(4057,1977),(271,1496355887430492780510717261787080913)],
      .solve (.binary 1) [(4057,453),(107,6733658804344950064565914025024615342036077521712940393490547686214026245632)],
      .solve (.binary 0) [(4057,3604),(83,5352199470984676851390590988901457296846403063280496257653496039182857666314661415003336140163)],
      .solve (.binary 2) [(4057,1843),(113,57899092857227462419800832351350173319625842884653818250671275901189897251)],
      .solve (.binary 0) [(4057,2942),(313,31839514401977350063685232768556)],
      .solve (.binary 1) [(4057,972),(37,13743834155403531125797125035263524447926520403167381059670402719781658586934327360877961622711596264053454150085875013124290450648889475930320840241497601436123170777391825)],
      .solve (.binary 0) [(4057,3275),(59,128952124536047573355326851705111781627262243647161970964526625079157942153365890416749563140274354162532251927909806272568)],
      .solve (.binary 3) [(4057,2135),(509,2611995600901802350444)]] (by decide +kernel)
  have b4073 : Scope 4073 4081 :=
    certify 4073 [
      .power 4073 0,
      .solve (.binary 1) [(4073,1697)],
      .solve (.binary 0) [(4073,1511),(163,17602196068000145925185540036356755535795140588061436878)],
      .solve (.binary 2) [(4073,1750)],
      .solve (.binary 0) [(4073,3691),(151,44623510459964902554090337270417267420409518441701986092251)],
      .solve (.binary 1) [(4073,3108),(2039,2489000)],
      .power 4079 0,
      .solve (.binary 4) [(4079,3739)]] (by decide +kernel)
  have b4081 : Scope 4081 4089 :=
    certify 4081 [
      .solve (.binary 0) [(4079,2793),(53,1250093047677663563231254647539330284464578708605279164336490580731242370956506836467451068053395098896161865765415146743380206022301)],
      .solve (.binary 1) [(4079,1180),(157,218839086013433773617423395425344481215546935195230071696)],
      .solve (.binary 0) [(4079,2841),(1361,2071371310)],
      .solve (.binary 2) [(4079,2082),(1021,105633617038)],
      .solve (.binary 0) [(4079,857),(43,128190067121335102068969994406748461946320557732311608697049663681308650562709519651325251013970478331095723297260134083137857979487323607779002096184736591)],
      .solve (.binary 1) [(4079,3537),(227,229259058626683670407267838409915171868399)],
      .solve (.binary 0) [(4079,1815),(67,1540768717979854434967857958674491250942734880441708370320695833643627906807619786371176137148395406608101911140)],
      .solve (.binary 3) [(4079,2519),(67,783164396835309969989704147991752801262782383543654726241666322969891339051821430375156444821270166245729894686)]] (by decide +kernel)
  have b4089 : Scope 4089 4097 :=
    certify 4089 [
      .solve (.binary 0) [(4079,3640),(47,11999672228087317376664684150975418502835760407697989774956749799923806719961805235211237451006265686441999527555743075209586194554530581236084416)],
      .solve (.binary 1) [(4079,12),(409,28557200976395354555468095)],
      .power 4091 0,
      .solve (.binary 2) [(4091,3750)],
      .power 4093 0,
      .solve (.binary 1) [(4093,341)],
      .solve (.one 97) [(4093,2110),(89,39427104608424335293827020553864803995363672043272752001709926059637658441435815165581757)],
      .power 2 11] (by decide +kernel)
  have b4097 : Scope 4097 4105 :=
    certify 4097 [
      .solve (.binary 0) [(4093,3912),(241,2549041582221601051555380587460355793264)],
      .solve (.binary 1) [(4093,2294),(683,36315619695005937)],
      .power 4099 0,
      .solve (.binary 2) [(4099,2391)],
      .solve (.binary 0) [(4099,363),(1367,1683494315)],
      .solve (.binary 1) [(4099,959),(293,14690499124061730120239450152572933)],
      .solve (.binary 0) [(4099,2893),(373,1691591807546156634700774874)],
      .solve (.binary 3) [(4099,1358)]] (by decide +kernel)
  have b4105 : Scope 4105 4113 :=
    certify 4105 [
      .solve (.binary 0) [(4099,3723),(821,79780966130862)],
      .solve (.binary 1) [(4099,3079),(2053,2241738)],
      .solve (.binary 0) [(4099,1236),(37,27994)],
      .solve (.binary 2) [(4099,2736),(79,282539722154892146603490093042095307307874526031441843206486016736033989589304106884461862686864213)],
      .solve (.binary 0) [(4099,293),(587,7855354263284311846)],
      .solve (.binary 1) [(4099,1015),(137,9319957140584253393445939302498272481574396282966351688003185600)],
      .power 4111 0,
      .solve (.binary 4) [(4111,2398)]] (by decide +kernel)
  have b4113 : Scope 4113 4121 :=
    certify 4113 [
      .solve (.binary 0) [(4111,3919),(457,774420204388795623485343)],
      .solve (.binary 1) [(4111,4019),(17,690589622364576017898239390517410333929826050483430921240219553594707493387416149532222007474407698518312778110327815251664350950728939442410526745209935887866742783625964226384368943759468552418773061208796903344901442177919249661916527818058326327762080787273283061706064045286084399520547110086)],
      .solve (.binary 0) [(4111,3574),(823,237459934943234)],
      .solve (.binary 2) [(4111,2842),(823,108429161151378)],
      .solve (.binary 0) [(4111,840),(179,1723359629057484508333178491108429814529778520465637)],
      .solve (.binary 1) [(4111,2802),(71,93085901340044880880984205228701622138284519883037153890069492161569770641251835047136062754747611174870294)],
      .solve (.binary 0) [(4111,1309),(1373,2526091249)],
      .solve (.binary 3) [(4111,848),(103,100863927757458135218346812963808328907498980085656745358059731837203047888255728)]] (by decide +kernel)
  have b4121 : Scope 4121 4129 :=
    certify 4121 [
      .solve (.binary 0) [(4111,2830),(317,122309154515486528313920087827570)],
      .solve (.binary 1) [(4111,1037),(229,2483641884921373300643843731168287327435424)],
      .solve (.binary 0) [(4111,416),(31,1298877839575360492764090347082309240985819690198464818730274193011759715041456400249602561623103889319617805423474364728346287379219183007685957700408840047341299529376777152843228927586406496465051)],
      .solve (.binary 2) [(4111,1498),(1031,539096366146)],
      .solve (.binary 0) [(4111,3586),(1031,579289987739),(11,3025967429952587963743813280554614742732392208932445879423751450954135190029030477860031537128951725124111609652290728727797939781095830399201391992410319685063294937266737155218470150766350987773332347434504311751167189078553177114713964026571956001088745921033428185630886908211303909262421760678160279460144618900801270531822279467105628513464413108854158422237685399109341404638201651107)],
      .solve (.binary 1) [(4111,1724),(2063,4123624)],
      .power 4127 0,
      .solve (.binary 5) [(4127,3783)]] (by decide +kernel)
  have b4129 : Scope 4129 4137 :=
    certify 4129 [
      .power 4129 0,
      .solve (.binary 1) [(4129,344)],
      .solve (.binary 0) [(4129,397),(17,58700117900988961521300676914154842412252098272807353884892958577094444898130342490099505829202949269297236766609575756847798047689589468318594289914821985178965753590698366764589857455474752676470904534443576202776452943982203409031494176300812193891541899732562219982261695335379976042784434302859)],
      .solve (.binary 2) [(4129,397)],
      .power 4133 0,
      .solve (.binary 1) [(4133,1722)],
      .solve (.binary 0) [(4133,469),(827,48375500996180)],
      .solve (.binary 3) [(4133,1831)]] (by decide +kernel)
  have b4137 : Scope 4137 4145 :=
    certify 4137 [
      .solve (.binary 0) [(4133,1277),(197,593947473501146787076050704447893230455723945589)],
      .solve (.binary 1) [(4133,3442),(2069,2220090)],
      .power 4139 0,
      .solve (.binary 2) [(4139,3794)],
      .solve (.binary 0) [(4139,2226),(101,12445801569121144947578209526795835952657918595601719763797792621545637518405069061)],
      .solve (.binary 1) [(4139,325),(109,90561702168538993719450866519322674749039404377811882133087236295610874346064)],
      .solve (.binary 0) [(4139,465),(1381,1002568564)],
      .solve (.binary 4) [(4139,3889)]] (by decide +kernel)
  have b4145 : Scope 4145 4153 :=
    certify 4145 [
      .solve (.binary 0) [(4139,2876),(829,228605295537254)],
      .solve (.binary 1) [(4139,2075),(691,48258576319769557)],
      .solve (.binary 0) [(4139,3803),(29,36610502397335148345041566152562468789075070202175631173635997755031042353892760400976351548777589852620504211692488996314005656684427803803680641448801526288648447053439754746612587811037000782869959275151393)],
      .solve (.binary 2) [(4139,3355),(61,15154482365746164390539453612570792580676776702186229280327493171985169430572266842774018352269903119315796429343333208883)],
      .solve (.binary 0) [(4139,542),(461,121705756016220140881644)],
      .solve (.binary 1) [(4139,1212),(83,75844582747368209446175703916995055764293593138859947858400607161832474905447512953882850851668)],
      .solve (.binary 0) [(4139,1834),(593,8416176554209229592)],
      .solve (.binary 3) [(4139,839),(173,273710777008729504824713547789381754216797285030598079)]] (by decide +kernel)
  have b4153 : Scope 4153 4161 :=
    certify 4153 [
      .power 4153 0,
      .solve (.binary 1) [(4153,346)],
      .solve (.binary 0) [(4153,2569),(277,2804708587876898299713394821371051375)],
      .solve (.binary 2) [(4153,3065)],
      .power 4157 0,
      .solve (.binary 1) [(4157,1732)],
      .power 4159 0,
      .solve (.binary 6) [(4159,2426)]] (by decide +kernel)
  have b4161 : Scope 4161 4169 :=
    certify 4161 [
      .solve (.binary 0) [(4159,1855),(73,7099538931653052669392910841683423183668573189520406708111397652025941119233745826148548420313053643228862)],
      .solve (.binary 1) [(4159,106),(2081,632004)],
      .solve (.binary 0) [(4159,3853),(181,3758123696358526745878955542416866215493464636748956)],
      .solve (.binary 2) [(4159,1966),(347,2043659578872524140406560353306)],
      .solve (.binary 0) [(4159,1240),(17,25446501110078714819483843442286124185711309391088614408194264937491974961208253684877787761091604889027077300046157606124017141167140208637983768031883902008484484913735061391866058810899669403459342097845401993903783190118958118018804760556283724319172336029839491738066203489438310461967922151122632)],
      .solve (.binary 1) [(4159,904),(2083,3097899)],
      .solve (.binary 0) [(4159,1868),(463,50774453985913459620712)],
      .solve (.binary 3) [(4159,1031),(521,3714845216885482169697)]] (by decide +kernel)
  have b4169 : Scope 4169 4177 :=
    certify 4169 [
      .solve (.binary 0) [(4159,3475),(379,22226750407635729708324513584)],
      .solve (.binary 1) [(4159,1886),(139,11574530201194378429730824732880324543359593147880896287428923076)],
      .solve (.binary 0) [(4159,1742),(97,19641001837671889559636437829701396081581629540935451091816368073663644763191752607512)],
      .solve (.binary 2) [(4159,1925),(149,3491945582534720589230773820867372270691805476849876845683734)],
      .solve (.binary 0) [(4159,621),(107,5698182423280728159483469249049339276249386892307818062481911760231388048722144)],
      .solve (.binary 1) [(4159,1751),(2087,3573136)],
      .solve (.binary 0) [(4159,1827),(167,32584848493680404151561110793025721956282498753923780000)],
      .solve (.binary 4) [(4159,1485),(29,1459843783093739040068539577065515629911590369915750497779716217467930170023133174980722438637145910522881923375415545470810027087084565271131255068062516127472600545852290948382460807614285655751927065357578822)]] (by decide +kernel)
  have b4177 : Scope 4177 4185 :=
    certify 4177 [
      .power 4177 0,
      .solve (.binary 1) [(4177,348)],
      .solve (.binary 0) [(4177,101),(199,1663830841567576131960725151717710614046685790473)],
      .solve (.binary 2) [(4177,3089)],
      .solve (.binary 0) [(4177,2839),(113,2702479680701565072788394450976582391382428186510375522362023019699604773017)],
      .solve (.binary 1) [(4177,901),(17,115357471699023507181618255700649027440665951247804189479439319756580377635213868013278625723976715286725052051620440609245522605611359271215120662966952774359105100430784283333025575011387096210464992798151706454388472374210406076380221445194821895291050130840133118022752803495921733993091074922212417)],
      .solve (.binary 0) [(4177,2069),(89,28189825042621659353713832517518092664742348263457664190018772184225461387310147455195893014)],
      .solve (.binary 3) [(4177,2708)]] (by decide +kernel)
  have b4185 : Scope 4185 4193 :=
    certify 4185 [
      .solve (.binary 0) [(4177,2530),(31,849192883503387005593850501626981584656083641700505856986231975284825258679930100339377778267484426717422938632172713561152919640611901771530549606492623300580246087895510301229761083099787972537281795)],
      .solve (.binary 1) [(4177,2179),(23,65337272361942336341963687401520111959167862341395389112600047678109027022237401580705007934252371650257164761807816069953207412315456596177084498812234545450137443310581281951205851694652225163561795674203213495198661667100660631871475506234584147)],
      .solve (.binary 0) [(4177,58),(79,7598515080931567517166201189621309241179155818405498455636065384695756336391753429727109364578111746)],
      .solve (.binary 2) [(4177,3426),(349,2160902633743156112089462434121)],
      .solve (.binary 0) [(4177,3831),(59,292908569196764721119260251099286675103162989664157869397245851729441134913288614526167375103413054746640831236110899387030)],
      .solve (.binary 1) [(4177,1229),(419,126943670832848510819587104)],
      .solve (.binary 0) [(4177,3032),(127,2488269467867504745886652520739087433278324767386118837896292601626409)],
      .solve (.binary 5) [(4177,233)]] (by decide +kernel)
  have b4193 : Scope 4193 4201 :=
    certify 4193 [
      .solve (.binary 0) [(4177,3386),(599,9945519414521723573)],
      .solve (.binary 1) [(4177,1661),(233,1370012566359902595233985198227270656185327)],
      .solve (.binary 0) [(4177,1154),(839,399548432238190)],
      .solve (.binary 2) [(4177,37),(1049,1043503121511)],
      .solve (.binary 0) [(4177,3976),(1399,1329535593)],
      .solve (.binary 1) [(4177,3913),(2099,2736429)],
      .solve (.one 409) [(4177,1708),(2099,344451)],
      .solve (.binary 3) [(4177,1456),(2099,4264075)]] (by decide +kernel)
  have b4201 : Scope 4201 4209 :=
    certify 4201 [
      .power 4201 0,
      .solve (.binary 1) [(4201,350)],
      .solve (.binary 0) [(4201,1537),(467,210724115740996388642837)],
      .solve (.binary 2) [(4201,2989)],
      .solve (.binary 0) [(4201,1605),(29,7910015)],
      .solve (.binary 1) [(4201,3658),(701,75407521304229855)],
      .solve (.binary 0) [(4201,1618),(601,26214631437403394000)],
      .solve (.binary 4) [(4201,3190)]] (by decide +kernel)
  have b4209 : Scope 4209 4217 :=
    certify 4209 [
      .solve (.binary 0) [(4201,3696),(61,470870905577247919538813532001131774195612919084769800951403868846659639268450852413396924655689947916570386122041569617156)],
      .solve (.binary 1) [(4201,4097),(421,57478671019162160297607460)],
      .power 4211 0,
      .solve (.binary 2) [(4211,3860)],
      .solve (.binary 0) [(4211,3520),(383,23831848382955386073010536826)],
      .solve (.binary 1) [(4211,2596),(43,4727992700266577984653419598654448738023532747946156219223904540198239814690927866781627604166508589386190641630013840518055664262394405887425756967768589886948)],
      .solve (.binary 0) [(4211,487),(281,2343306824880069068804934380958453112)],
      .solve (.binary 3) [(4211,3192)]] (by decide +kernel)
  have b4217 : Scope 4217 4225 :=
    certify 4217 [
      .power 4217 0,
      .solve (.binary 1) [(4217,1757)],
      .power 4219 0,
      .solve (.binary 2) [(4219,2461)],
      .solve (.binary 0) [(4219,511),(67,10045408506564418096971751832520887256057098799439817985512796970079795293150374580844023975453835113035139631314809)],
      .solve (.binary 1) [(4219,4043),(2111,3542151)],
      .solve (.binary 0) [(4219,2757),(103,23806978981258636322736479257422927308651406809898617946186697231078944342686281077)],
      .solve (.binary 7) [(4219,2255)]] (by decide +kernel)
  have b4225 : Scope 4225 4233 :=
    certify 4225 [
      .solve (.binary 0) [(4219,1762),(13,1085602817920080303028909634)],
      .solve (.binary 1) [(4219,128),(2113,1777785)],
      .solve (.binary 0) [(4219,2612),(1409,717542004)],
      .solve (.binary 2) [(4219,3822),(151,659890527518364823626653069472525925501842537512901979331680)],
      .power 4229 0,
      .solve (.binary 1) [(4229,1762)],
      .power 4231 0,
      .solve (.binary 3) [(4231,2468)]] (by decide +kernel)
  have b4233 : Scope 4233 4241 :=
    certify 4233 [
      .solve (.binary 0) [(4231,4218),(83,2697900157727811950400479609161934985925251213930649863042064891891663497323646336633965254376287)],
      .solve (.binary 1) [(4231,2429),(73,583049634762006950473892802873251128958582769677215258197071823682516200581466901082506894886189799045805272)],
      .solve (.binary 0) [(4231,1908),(11,2136714206631632014957480458304291885)],
      .solve (.binary 2) [(4231,2265),(353,1550268369744293443314802039570)],
      .solve (.binary 0) [(4231,665),(223,66450142394258820169102165363263701028984321)],
      .solve (.binary 1) [(4231,3102),(163,1088462054893033023738232561797527017993762946579483381301)],
      .solve (.binary 0) [(4231,26),(157,160319273022661546678263461039276483960764006804882418680597)],
      .solve (.binary 4) [(4231,785)]] (by decide +kernel)
  have b4241 : Scope 4241 4249 :=
    certify 4241 [
      .power 4241 0,
      .solve (.binary 1) [(4241,1767)],
      .power 4243 0,
      .solve (.binary 2) [(4243,2475)],
      .solve (.binary 0) [(4243,2140),(283,4424726545459814966562774600598726884)],
      .solve (.binary 1) [(4243,3966),(193,142177146651802360486364446380946843112698580611764)],
      .solve (.binary 0) [(4243,25),(137,698606321154561614239991167537174352639025407642676240455187811105)],
      .solve (.binary 3) [(4243,526)]] (by decide +kernel)
  have b4249 : Scope 4249 4251 :=
    certify 4249 [
      .solve (.binary 0) [(4243,3533),(607,22148087813969051698)],
      .solve (.binary 1) [(4243,1160),(607,14847427161669784818)]] (by decide +kernel)
  exact (append (append (append (append (append b4001 b4009) (append b4017 b4025)) (append (append b4033 b4041) (append b4049 b4057))) (append (append (append b4065 b4073) (append b4081 b4089)) (append (append b4097 b4105) (append b4113 b4121)))) (append (append (append (append b4129 b4137) (append b4145 b4153)) (append (append b4161 b4169) (append b4177 b4185))) (append (append (append b4193 b4201) (append b4209 b4217)) (append (append b4225 b4233) (append b4241 b4249)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block4251 : Scope 4251 4501 := by
  have b4251 : Scope 4251 4259 :=
    certify 4251 [
      .solve (.binary 0) [(4243,3600),(109,22506473611177059387248583261879476961610503449399868954726981989651524375003585)],
      .solve (.binary 2) [(4243,2854),(1063,1186414435767)],
      .power 4253 0,
      .solve (.binary 1) [(4253,1772)],
      .solve (.binary 0) [(4253,351),(37,781229267319342290017178553696283593758423465891371188878122278690312569461565910115233318497677395722753716671256143096707266788435432221967014436687241294112264801719735102770257)],
      .solve (.binary 5) [(4253,726)],
      .solve (.binary 0) [(4253,2347),(43,484965395221711239483686983504116841730781624550910753704761683844715107593789651393555678708963872528812067772490940639349079676787053806313062196484451727058780)],
      .solve (.binary 1) [(4253,2900),(2129,2018770)]] (by decide +kernel)
  have b4259 : Scope 4259 4267 :=
    certify 4259 [
      .power 4259 0,
      .solve (.binary 2) [(4259,3904)],
      .power 4261 0,
      .solve (.binary 1) [(4261,355)],
      .solve (.binary 0) [(4261,2937),(29,42077608212395601711455803955176351853630852082577240314041907306881432637809292565275020507022154711207783159486167425353854394601510824655390790759018949130225900424967783975760042289569206330457046380137747333879)],
      .solve (.binary 3) [(4261,1076)],
      .solve (.binary 0) [(4261,3503),(853,83191008571245)],
      .solve (.binary 1) [(4261,628),(79,1425671392059785355408308482347058665389237212983017936044083737402362900521730314422485565843782034709)]] (by decide +kernel)
  have b4267 : Scope 4267 4275 :=
    certify 4267 [
      .solve (.binary 0) [(4261,2774),(251,23422907353919994471604700861820864002607)],
      .solve (.binary 2) [(4261,406),(97,1201312499511058895875447212325187257659808403366196882920178436083912270710633726892585)],
      .solve (.binary 0) [(4261,2413),(1423,802258995)],
      .solve (.binary 1) [(4261,4067),(61,71336328597543812167481385995895548099387820948976092130935028694509549811265109214589865282882841055286847371113377311828463)],
      .power 4271 0,
      .solve (.binary 4) [(4271,3915)],
      .power 4273 0,
      .solve (.binary 1) [(4273,356)]] (by decide +kernel)
  have b4275 : Scope 4275 4283 :=
    certify 4275 [
      .solve (.one 101) [(4273,1308),(2137,2425774)],
      .solve (.binary 2) [(4273,2691)],
      .solve (.binary 0) [(4273,262),(47,129436423592645508191735847891652882906897406637457983634331798982027239471280461611214592230544705202441150925095066522242850485944554089582392030983549)],
      .solve (.binary 1) [(4273,3751),(31,60743989574847078385745456603293046971463662830001142189459093656081318448347768402721960171829677477488677872107697589300772406216083228789739555427048964129393655258568029811696286021692641661637096499696)],
      .solve (.binary 0) [(4273,1284),(389,22509969743050351416418102653)],
      .solve (.binary 3) [(4273,2685)],
      .solve (.binary 0) [(4273,1574),(1427,2704238935)],
      .solve (.binary 1) [(4273,1776),(2141,3009525)]] (by decide +kernel)
  have b4283 : Scope 4283 4291 :=
    certify 4283 [
      .power 4283 0,
      .solve (.binary 2) [(4283,3926)],
      .solve (.binary 0) [(4283,2592),(857,153056266166964)],
      .solve (.binary 1) [(4283,2774),(2143,3673655)],
      .solve (.binary 0) [(4283,1366),(1429,1985339673)],
      .solve (.binary 6) [(4283,3788)],
      .power 4289 0,
      .solve (.binary 1) [(4289,1787)]] (by decide +kernel)
  have b4291 : Scope 4291 4299 :=
    certify 4291 [
      .solve (.binary 0) [(4289,891),(613,28030315156586737095)],
      .solve (.binary 2) [(4289,290)],
      .solve (.binary 0) [(4289,2123),(53,25379303137785825421134680133954534761788069726589921043310826959252620167485988263590305070798105641006408656014846034178916378920046986275)],
      .solve (.binary 1) [(4289,2638),(113,168548362191190333335325474398382355985277137044012373922914401185356206584417)],
      .solve (.binary 0) [(4289,1924),(859,278365576685091)],
      .solve (.binary 3) [(4289,22)],
      .power 4297 0,
      .solve (.binary 1) [(4297,358)]] (by decide +kernel)
  have b4299 : Scope 4299 4307 :=
    certify 4299 [
      .solve (.binary 0) [(4297,4189),(1433,1211840497)],
      .solve (.binary 2) [(4297,2252)],
      .solve (.binary 0) [(4297,923),(23,87300907285083145432473297749271029753703554496957522313138413274302518722610483801165529479775400189333468741734274595576316916604336797260033134220444469936907229346477644921895042623334984836708619648744031333432157300115834812049349204786209603051743)],
      .solve (.binary 1) [(4297,3494),(239,781951652505757101945881468428797370035462)],
      .solve (.binary 0) [(4297,2039),(331,543158099054418642335076971937351)],
      .solve (.binary 4) [(4297,2999)],
      .solve (.binary 0) [(4297,740),(41,21457689288215905224791404468198987656056099051001259721266615098984469262871907980389818985711438983171483051921074492701847612936267208830722310520648499274257022141430)],
      .solve (.binary 1) [(4297,1721),(2153,946011)]] (by decide +kernel)
  have b4307 : Scope 4307 4315 :=
    certify 4307 [
      .solve (.binary 0) [(4297,1137),(73,63843935006439761076891261914620998620963834679336362376595473250520343940656506006558287916538635873321770736)],
      .solve (.binary 2) [(4297,782),(359,4520031039271775625240638059227)],
      .solve (.binary 0) [(4297,2686),(139,231002694264015473890922147013917716817448726180611658871374024469)],
      .solve (.binary 1) [(4297,2263),(431,115317951651236672609358688)],
      .solve (.binary 0) [(4297,1156),(479,334120584417593103018249)],
      .solve (.binary 3) [(4297,2156),(479,568769044343504066383794)],
      .solve (.binary 0) [(4297,1994),(227,423904412412512712464921070090660522717974420)],
      .solve (.binary 1) [(4297,714),(719,62560141788623182)]] (by decide +kernel)
  have b4315 : Scope 4315 4323 :=
    certify 4315 [
      .solve (.binary 0) [(4297,1245),(863,69161827149977)],
      .solve (.binary 2) [(4297,740),(83,4627798070555773430505820693229664512035094644784026734168541633800327542218320317895978299993512040)],
      .solve (.binary 0) [(4297,1271),(1439,2453620790)],
      .solve (.binary 1) [(4297,3226),(127,39849321770965384440502174395259689764031164842696726135700979773943357)],
      .solve (.binary 0) [(4297,3720),(617,15418379037992198994)],
      .solve (.binary 5) [(4297,1434)],
      .solve (.binary 0) [(4297,1397),(149,480804591210817049079629272748736011153796558296975816308900705)],
      .solve (.binary 1) [(4297,3216),(2161,789540)]] (by decide +kernel)
  have b4323 : Scope 4323 4331 :=
    certify 4323 [
      .solve (.binary 0) [(4297,3901),(131,4051593783995647693475028567258271911833063339251077273645164060747254)],
      .solve (.binary 2) [(4297,3310),(47,6662893995411894969298402455756036443786710337123199742524029279274578223003047377664801016949836479754385662405074791531422078860315788730380884317619682)],
      .solve (.binary 0) [(4297,1476),(173,3614943306039605250827239670051973096981946946270322064)],
      .solve (.binary 1) [(4297,2727),(103,430309596007017113271123277869301372821288304269771785356996150808990870085788116417)],
      .power 4327 0,
      .solve (.binary 3) [(4327,2524)],
      .solve (.binary 0) [(4327,2371),(37,857860916182342395825534046987917560129849656273119741064841482986489557365922886100496981190575104245483578585495892283919677181104536339648633720872502640862507706341215445318656740)],
      .solve (.binary 1) [(4327,3724),(433,176736776861020550566355354)]] (by decide +kernel)
  have b4331 : Scope 4331 4339 :=
    certify 4331 [
      .solve (.binary 0) [(4327,4005),(71,1189873858375600120035497781343208081469126420954775936354960187186408963757098164614006487640531276418717617545)],
      .solve (.binary 2) [(4327,2612),(19,1747598623199386)],
      .solve (.binary 0) [(4327,4194),(619,10389161974387722700)],
      .solve (.binary 1) [(4327,2854),(197,120869931450910895141774648700358846736587504196324)],
      .solve (.binary 0) [(4327,796),(17,1852156093493868122)],
      .solve (.binary 4) [(4327,675)],
      .power 4337 0,
      .solve (.binary 1) [(4337,1807)]] (by decide +kernel)
  have b4339 : Scope 4339 4347 :=
    certify 4339 [
      .power 4339 0,
      .solve (.binary 2) [(4339,2531)],
      .solve (.binary 0) [(4339,36),(1447,2109808787)],
      .solve (.binary 1) [(4339,1057),(167,3604566889024990646817556167924785749641961963758465196033)],
      .solve (.binary 0) [(4339,3011),(101,101307038366169545714386669874741970756973322444161986799164557576682748005034427540342)],
      .solve (.binary 3) [(4339,3443)],
      .solve (.binary 0) [(4339,1653),(79,142266997860281738623902783290486437140419751377465412841286334006996504769932588109834793309245898206197)],
      .solve (.binary 1) [(4339,3968),(53,881258171769232017845643828551950394473426979061323256090863274276106324069858165919078889847862287191376311578300778754843981108145366276499)]] (by decide +kernel)
  have b4347 : Scope 4347 4355 :=
    certify 4347 [
      .solve (.binary 0) [(4339,1742),(23,206446880167845421861478338045457935497152431798500407338053870596793932472208688925514379328703004993990958014696380072372343155398600956587989328879571482402286540046024575281704215429963263904782108421791442922985168131521106736241227755376188263252780411)],
      .solve (.binary 2) [(4339,2163),(1087,26417776054)],
      .power 4349 0,
      .solve (.binary 1) [(4349,1812)],
      .solve (.binary 0) [(4349,3343),(229,610116712925242664205543709768561389092936035)],
      .solve (.binary 8) [(4349,3782)],
      .solve (.binary 0) [(4349,3398),(1451,320207255)],
      .solve (.binary 1) [(4349,3120),(311,40775561293806876000258609357545168)]] (by decide +kernel)
  have b4355 : Scope 4355 4363 :=
    certify 4355 [
      .solve (.binary 0) [(4349,4148),(67,45093838785967672837306193976186262892440316510685342931866957532619700126571691628697244998939177445816652002380099846)],
      .solve (.binary 2) [(4349,2779),(11,6224341384629488144288904337868606929)],
      .power 4357 0,
      .solve (.binary 1) [(4357,363)],
      .solve (.binary 0) [(4357,2003),(1453,714194713)],
      .solve (.binary 3) [(4357,3008)],
      .solve (.binary 0) [(4357,3862),(89,85594952461035014922558889710124146941936841914034940804011585213493911488811306380961488381959)],
      .solve (.binary 1) [(4357,664),(727,100089380500165356)]] (by decide +kernel)
  have b4363 : Scope 4363 4371 :=
    certify 4363 [
      .power 4363 0,
      .solve (.binary 2) [(4363,2545)],
      .solve (.binary 0) [(4363,3303),(97,21254392746407516642738759733682664286420998467432182680512099676143072767882495827809967)],
      .solve (.binary 1) [(4363,1077),(59,38722851064324946168289957333827370711380509759247546440077695438870826806903954911033885335752290139815039881775031647431497051652)],
      .solve (.binary 0) [(4363,2080),(397,3408311848986484412452882330)],
      .solve (.binary 4) [(4363,399)],
      .solve (.binary 0) [(4363,2394),(257,1554056651363363919985583857123138229253)],
      .solve (.binary 1) [(4363,1146),(23,5234038992849171315130441078858343823485390956676459579564758209560912845149847468430556402220503229120651169418392932045547750354057438231176861080087455297774169145652697353631797884726432144092459632523265428033145197935241323925850787754424681193949823396)]] (by decide +kernel)
  have b4371 : Scope 4371 4379 :=
    certify 4371 [
      .solve (.binary 0) [(4363,3093),(47,265501841165000075624434167421756843506774769574336046422671246497149663496871488326414956711572780114665333431285218751921595116138698179881908674072826208)],
      .solve (.binary 2) [(4363,666),(1093,69208671364)],
      .power 4373 0,
      .solve (.binary 1) [(4373,1822)],
      .solve (.binary 0) [(4373,3018),(5,62520)],
      .solve (.binary 3) [(4373,2737)],
      .solve (.binary 0) [(4373,1256),(1459,1949502033)],
      .solve (.binary 1) [(4373,2648),(199,247686080797617038773796035721712433175964269606584)]] (by decide +kernel)
  have b4379 : Scope 4379 4387 :=
    certify 4379 [
      .solve (.binary 0) [(4373,4059),(151,682651578045181546438174119465275419531413987506370875601630153)],
      .solve (.binary 2) [(4373,1251),(73,1121998042983543208554996436240283846135086475977687656997078193592052035057795857866083371762003092558444156668)],
      .solve (.binary 0) [(4373,4069),(337,87456230143631632537252634064011)],
      .solve (.binary 1) [(4373,3575),(313,74394455111919512323997990763801318)],
      .solve (.binary 0) [(4373,3159),(487,748676622708206514405032)],
      .solve (.binary 5) [(4373,2327)],
      .solve (.binary 0) [(4373,2361),(877,60934729401406)],
      .solve (.binary 1) [(4373,2570),(43,21235242351723189285892187133836469013141790233452671255365510633500415617977967837880765046940827677484595803637234495426594644663801220716448327210659572905197892333)]] (by decide +kernel)
  have b4387 : Scope 4387 4395 :=
    certify 4387 [
      .solve (.binary 0) [(4373,4319),(107,121854431878142047436405911332042868222017312101357431083299869579811038802241277937)],
      .solve (.binary 2) [(4373,196),(1097,698140768545)],
      .solve (.binary 0) [(4373,906),(19,19472399820517642978029834780857838673570420995339775722055228497769492308590675938097351430118047873416828604018198522549150093331769335969639707506329539912468562740306578662605209924757313038611597476038999498192037867755725317055935213287984998428941998734705211482431263252286738954521205621)],
      .solve (.binary 1) [(4373,2556),(439,70470587122877824683595970)],
      .power 4391 0,
      .solve (.binary 3) [(4391,4025)],
      .solve (.binary 0) [(4391,1754),(191,15970346388659712610162181954293273154122699310813048)],
      .solve (.binary 1) [(4391,4020),(13,102)]] (by decide +kernel)
  have b4395 : Scope 4395 4403 :=
    certify 4395 [
      .solve (.binary 0) [(4391,3387),(293,6177804800410416513981796552880017049)],
      .solve (.binary 2) [(4391,3221),(157,18333521223380981710939800342157726279703269722045278184843906)],
      .power 4397 0,
      .solve (.binary 1) [(4397,1832)],
      .solve (.binary 0) [(4397,2687),(83,18585834186586896519289948574339272673473876746293010642028081897807078344904266580248122422324054852)],
      .solve (.binary 4) [(4397,3939)],
      .solve (.binary 0) [(4397,377),(163,152974753407626162894796680253315070711002647786195060084619)],
      .solve (.binary 1) [(4397,18),(71,2703393406229363472720650959211768761097855228305873254295595596573348388953660124573012045546522153300573388697670)]] (by decide +kernel)
  have b4403 : Scope 4403 4411 :=
    certify 4403 [
      .solve (.binary 0) [(4397,2507),(37,2297569857074948047525757134102758044372041387161524816534990539917118224870376124230012394277674702167795235099541901945572767836888469859636404219645786096270692991664677810790378900942)],
      .solve (.binary 2) [(4397,1986),(367,4273357050556639996654228182149)],
      .solve (.binary 0) [(4397,2003),(881,235180998789010)],
      .solve (.binary 1) [(4397,997),(2203,2033007)],
      .solve (.binary 0) [(4397,459),(113,75768430823445164207771943411910701427418391484433957710392100352542661887519819)],
      .solve (.binary 3) [(4397,2724),(19,172655278408589767738531235800186022440277368749681822516041436120328921463843705359236704262632773186972223086978171059999879473051857562063005432067519110264537058379424898401830556432998720584855432186589980122604331501031824090904004408102322875297527160303378878546221200517828930784831063064)],
      .power 4409 0,
      .solve (.binary 1) [(4409,1837)]] (by decide +kernel)
  have b4411 : Scope 4411 4419 :=
    certify 4411 [
      .solve (.binary 0) [(4409,3125),(401,23266630002581921755327946717)],
      .solve (.binary 2) [(4409,469)],
      .solve (.binary 0) [(4409,115),(1471,91299208)],
      .solve (.binary 1) [(4409,4010),(2207,356526)],
      .solve (.binary 0) [(4409,642),(883,390556678834138)],
      .solve (.binary 6) [(4409,1905)],
      .solve (.binary 0) [(4409,2774),(631,19779549836401462199)],
      .solve (.binary 1) [(4409,2362),(47,996)]] (by decide +kernel)
  have b4419 : Scope 4419 4427 :=
    certify 4419 [
      .solve (.binary 0) [(4409,2049),(491,728735046635770779962280)],
      .solve (.binary 2) [(4409,4070),(17,9711820181034590648854093730671802580496627730391790155565366392992654665215440600260955600062339687063964400933458985515429893395401085781283603289857189288384221865426732553925774554798459378279526571068981867253594860562331349387863160345969724997658339776466077103682803750024347124749881803997312730464227173350222)],
      .power 4421 0,
      .solve (.binary 1) [(4421,1842)],
      .power 4423 0,
      .solve (.binary 3) [(4423,2580)],
      .solve (.binary 0) [(4423,504),(59,4816458144008770285157207542620514075002676235640848167628371702555421736409198253326913474509623147837177074551421719897494932151706)],
      .solve (.binary 1) [(4423,1651),(2213,728190)]] (by decide +kernel)
  have b4427 : Scope 4427 4435 :=
    certify 4427 [
      .solve (.binary 0) [(4423,1911),(233,556091435545181236328108009641233952764952281)],
      .solve (.binary 2) [(4423,3920),(41,702467554622174348721678033616204324551958896612447508567357780847420045353713517612531755102419016093454198529299298702063523128387109497291698566366881902696687321712902481)],
      .solve (.binary 0) [(4423,3839),(103,344282959156554092229347502289583607225672586137344211690007860113948575871291156415120)],
      .solve (.binary 1) [(4423,2637),(443,106956757570310471913146024)],
      .solve (.binary 0) [(4423,799),(211,4781383809242976024160504585212075397604980564271)],
      .solve (.binary 4) [(4423,4113)],
      .solve (.binary 0) [(4423,2920),(31,178026029797718254392061443506986095926414770571193893274804060277680763473610326542429252225949118876129942708583156250477535684265960596965637555564092482737224264482804453850102666734967131351418151253948552470)],
      .solve (.binary 1) [(4423,447),(739,21079682191765311)]] (by decide +kernel)
  have b4435 : Scope 4435 4443 :=
    certify 4435 [
      .solve (.binary 0) [(4423,4079),(887,437958071349839)],
      .solve (.binary 2) [(4423,1912),(1109,931076658511)],
      .solve (.binary 0) [(4423,1641),(29,1539385809443903763763620799365629995600630767599747983361080376329260162042624446607747917599461299365761164711569477058095080906714041526207393815995600952546810006750871539459164414345536509197417095120148991090636894624)],
      .solve (.binary 1) [(4423,764),(317,95741777465898106219628718873805634)],
      .solve (.binary 0) [(4423,2076),(193,17452845088381976527948158808480915568368747883979485)],
      .solve (.binary 3) [(4423,1203),(193,6770649878323778758868204453867970490187959662482071)],
      .power 4441 0,
      .solve (.binary 1) [(4441,370)]] (by decide +kernel)
  have b4443 : Scope 4443 4451 :=
    certify 4443 [
      .solve (.binary 0) [(4441,3623),(1481,2449010452)],
      .solve (.binary 2) [(4441,698)],
      .solve (.binary 0) [(4441,3918),(127,39717487676468333374410918368188445068298370848200186965951013354062252621)],
      .solve (.binary 1) [(4441,3650),(127,32642350193752602995874002147429273216864411448232956988242227498294325986)],
      .power 4447 0,
      .solve (.binary 5) [(4447,2594)],
      .solve (.binary 0) [(4447,1719),(1483,1328451830)],
      .solve (.binary 1) [(4447,3803),(89,4305798259907303924165442000699071430131731780472533751739831562624184674021106661081663179789042)]] (by decide +kernel)
  have b4451 : Scope 4451 4459 :=
    certify 4451 [
      .power 4451 0,
      .solve (.binary 2) [(4451,4080)],
      .solve (.binary 0) [(4451,714),(73,277219824158703137375280657938753208752761365136668828541007891310677242727239283399133773963638278834133480990162)],
      .solve (.binary 1) [(4451,3796),(131,536834325618091287285090601890947859709494142420904520312946406012359227)],
      .solve (.binary 0) [(4451,29),(11,52801497481534668802166379686786018115085788400151112146368408693268596802972854692124686721663057058879677300820914834130270900356980706984332702570790347393706117279617296617485456064030556065325969674652351809840038590748217446775776516472772134729179870337420538802700935427926693628869518995884974602838387771479105036754341847269878103452101305554020723517441276216519550666096849215603706982000476708298076005041814)],
      .solve (.binary 3) [(4451,2905)],
      .power 4457 0,
      .solve (.binary 1) [(4457,1857)]] (by decide +kernel)
  have b4459 : Scope 4459 4467 :=
    certify 4459 [
      .solve (.binary 0) [(4457,98),(13,7512686061491870263159810550876173167670211049253922441181404832382569222320335036408225140443378752796292403260651732326562884486437552072095538549179866584591693349880312891061124398267899846152567109147886674980133616827111331599407796624361178414596899076006648859252341731466730734881263499226918983013816233322410236027406998234070309245629309482932439181976863536807542787971)],
      .solve (.binary 2) [(4457,2665)],
      .solve (.binary 0) [(4457,597),(1487,869668694)],
      .solve (.binary 1) [(4457,334),(97,24382091874943691756742677799748971673406606239514081322498065865650468170326166387173454145)],
      .power 4463 0,
      .solve (.binary 4) [(4463,4091)],
      .solve (.binary 0) [(4463,3980),(47,406034008015489731037644283270149831211740448965906047281864088117302136309272738036641082998601854631296373832542542644020613207067404237995761001073473249998)],
      .solve (.binary 1) [(4463,3688),(11,522735870745433844898258366407162149659474224846643669342694806157236225600023775371979880033372207213689701126740783962907147272950643648862071643358854053996541482460890094993626671371382179552593977891213784163127463081410037043551105421082394087667645203079442435567798734501304758305490666019073715489149807023337428972490107624361025994577996873610410976605038015646363269763313346021953649511880438686040944076773126)]] (by decide +kernel)
  have b4467 : Scope 4467 4475 :=
    certify 4467 [
      .solve (.binary 0) [(4463,3240),(1489,2249089268)],
      .solve (.binary 2) [(4463,3771),(1117,525845182893)],
      .solve (.binary 0) [(4463,1785),(109,291270967232315825462348999884916032662455253827001948978222704728424967859211479099)],
      .solve (.binary 1) [(4463,9),(149,9241569230509439764956559216704388115016958223839348836270189130)],
      .solve (.binary 0) [(4463,1707),(263,89635789238077244268372462263582965456087)],
      .solve (.binary 3) [(4463,319),(43,73492912126911126812673267060041227221352652254644645972660640672382530299056730806565862512758801702650314325668735160743045724789714270840855599821364421091477877678669)],
      .solve (.binary 0) [(4463,1126),(71,395878171924712413536530324839573387953267174995038032464418433729638713712475028754706191750083840612052120482802012)],
      .solve (.binary 1) [(4463,1816),(2237,3442549)]] (by decide +kernel)
  have b4475 : Scope 4475 4483 :=
    certify 4475 [
      .solve (.binary 0) [(4463,573),(179,127438428858712456891033525309570092283378572423769157080)],
      .solve (.binary 2) [(4463,1615),(373,4187108946630865530506025806575)],
      .solve (.binary 0) [(4463,1977),(37,275921156034941691380503493975442243509411221641907282915217492925995611397439769428052297886667473287327526841291519081729822729743998298424781507833660566058445705266999464171753753700703)],
      .solve (.binary 1) [(4463,3372),(2239,1032716)],
      .solve (.binary 0) [(4463,2384),(1493,1676011051)],
      .solve (.binary 7) [(4463,2369)],
      .power 4481 0,
      .solve (.binary 1) [(4481,1867)]] (by decide +kernel)
  have b4483 : Scope 4483 4491 :=
    certify 4483 [
      .power 4483 0,
      .solve (.binary 2) [(4483,2615)],
      .solve (.binary 0) [(4483,2655),(23,30937027407675845968221268100925357654466575745126471649138881727569885949146156078626941829191263866681799496829114584601719215244916187213248176492202579559520845816304103048385091634199268671361101367873149292914760264104392877872886056801860673831538210722865515)],
      .solve (.binary 1) [(4483,3890),(2243,2574390)],
      .solve (.binary 0) [(4483,322),(641,17892606483109688196)],
      .solve (.binary 3) [(4483,2928)],
      .power 67 1,
      .solve (.binary 1) [(4483,782),(449,66171205369901721352551580)]] (by decide +kernel)
  have b4491 : Scope 4491 4499 :=
    certify 4491 [
      .solve (.binary 0) [(4481,4002),(499,1513046217049714461497354)],
      .solve (.binary 2) [(4483,3509),(1123,1377188722865)],
      .power 4493 0,
      .solve (.binary 1) [(4493,1872)],
      .solve (.binary 0) [(4493,78),(31,114054890179400256701720998578928215170329120381139823567786771582570046281510780991550939815271952850498164227578814830692733286166902139631754800486728339459435258110330253703270071673339049055770392854939534363413)],
      .solve (.binary 4) [(4493,690)],
      .solve (.binary 0) [(4493,4447),(1499,874586726)],
      .solve (.binary 1) [(4493,581),(173,130717106155723636311830975347434108427478294447945387579)]] (by decide +kernel)
  have b4499 : Scope 4499 4501 :=
    certify 4499 [
      .solve (.binary 0) [(4493,1839),(409,5930356680521816476708797089)],
      .solve (.binary 2) [(4493,4124),(409,41058303360817694475801281738)]] (by decide +kernel)
  exact (append (append (append (append (append b4251 b4259) (append b4267 b4275)) (append (append b4283 b4291) (append b4299 b4307))) (append (append (append b4315 b4323) (append b4331 b4339)) (append (append b4347 b4355) (append b4363 b4371)))) (append (append (append (append b4379 b4387) (append b4395 b4403)) (append (append b4411 b4419) (append b4427 b4435))) (append (append (append b4443 b4451) (append b4459 b4467)) (append (append b4475 b4483) (append b4491 b4499)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block4501 : Scope 4501 4751 := by
  have b4501 : Scope 4501 4509 :=
    certify 4501 [
      .solve (.binary 0) [(4493,1548),(643,6679696909585273233)],
      .solve (.binary 1) [(4493,3027),(2251,764607)],
      .solve (.binary 0) [(4493,1920),(79,92488368088126909453310132345355412558011540785284009337745156389420358667229868813961458801937695550666217)],
      .solve (.binary 3) [(4493,844),(563,1480590752666700224155)],
      .solve (.binary 0) [(4493,1491),(53,193344168529341400661704844676055329559671454266084674133397455479399393478951369050954931724266532795065881574237175720694871292150978486934876389)],
      .solve (.binary 1) [(4493,2446),(751,135429389738302376)],
      .power 4507 0,
      .solve (.binary 2) [(4507,2629)]] (by decide +kernel)
  have b4509 : Scope 4509 4517 :=
    certify 4509 [
      .solve (.binary 0) [(4507,1885),(167,108669307801504808508767722909645829632725444346463589056653)],
      .solve (.binary 1) [(4507,1787),(41,372899355573203993343974851570495675295367198695530167038193597128671792358810613522076856418014360174268202479810866060758963301687414936479358626610883111330610616137555661418)],
      .solve (.binary 0) [(4507,4046),(347,118652811642842580171698909769084)],
      .solve (.binary 5) [(4507,835)],
      .power 4513 0,
      .solve (.binary 1) [(4513,376)],
      .solve (.binary 0) [(4513,1246),(43,2521439605556332761177654369838006098044184104002136183661141020833069378599895866869686410779926687712605658309212108024855559762479835455368686121702651994211273417259738)],
      .solve (.binary 2) [(4513,3263)]] (by decide +kernel)
  have b4517 : Scope 4517 4525 :=
    certify 4517 [
      .power 4517 0,
      .solve (.binary 1) [(4517,1882)],
      .power 4519 0,
      .solve (.binary 3) [(4519,2636)],
      .solve (.binary 0) [(4519,3130),(137,23110401248625837600087586377369356793410703193129722612468594803858333)],
      .solve (.binary 1) [(4519,3410),(137,11999783735033185052173216437928159773293304023820096788793260522405961)],
      .power 4523 0,
      .solve (.binary 2) [(4523,4146)]] (by decide +kernel)
  have b4525 : Scope 4525 4533 :=
    certify 4525 [
      .solve (.binary 0) [(4523,664),(181,244401485256057850250907029303851786753412595685018066499)],
      .solve (.binary 1) [(4523,1729),(73,459932890081484750645352000671113278157990446703135574733833252165335279757097524260628456976674621362105883345275)],
      .solve (.binary 0) [(4523,2533),(503,1081576481184098299232806)],
      .solve (.binary 4) [(4523,1342)],
      .solve (.binary 0) [(4523,3596),(647,25152495516180453161)],
      .solve (.binary 1) [(4523,2089),(151,51296120619114477268712841277078178958510379708691739872018172406)],
      .solve (.binary 0) [(4523,3038),(197,52381242891264100267058287420021262717469439431022082)],
      .solve (.binary 2) [(4523,3660),(103,15573402140129228853853251296537453721540985413692318472638391716804904153256501706571797)]] (by decide +kernel)
  have b4533 : Scope 4533 4541 :=
    certify 4533 [
      .solve (.binary 0) [(4523,886),(1511,1655370410)],
      .solve (.binary 1) [(4523,3845),(2267,4795168)],
      .solve (.binary 0) [(4523,1758),(907,185067212537312)],
      .solve (.binary 3) [(4523,4414),(907,321858050406902)],
      .solve (.binary 0) [(4523,4410),(349,508621498370136429642327792456790)],
      .solve (.binary 1) [(4523,3800),(2269,31337)],
      .solve (.binary 0) [(4523,3265),(89,1798167596370584680505087467369406509527736673574719520066151972787747672489226622404193881442464451)],
      .solve (.binary 2) [(4523,286),(227,18287431928262774249852077615299521155988177165)]] (by decide +kernel)
  have b4541 : Scope 4541 4549 :=
    certify 4541 [
      .solve (.binary 0) [(4523,3077),(239,476508819140776298013434356939056166652715011)],
      .solve (.binary 1) [(4523,4352),(757,26100832160662125)],
      .solve (.binary 0) [(4523,3715),(59,3130673729989268636821099252074491407094167912058815253549884971255395405462801650909260496683787255873016925047505924494816218281373650)],
      .solve (.binary 6) [(4523,3660)],
      .solve (.binary 0) [(4523,1351),(101,622378434565076178890960891585678640293516282812490317587671872670788238855056746544683975)],
      .solve (.binary 1) [(4523,23),(2273,2958529)],
      .power 4547 0,
      .solve (.binary 2) [(4547,4168)]] (by decide +kernel)
  have b4549 : Scope 4549 4557 :=
    certify 4549 [
      .power 4549 0,
      .solve (.binary 1) [(4549,379)],
      .solve (.binary 0) [(4549,1939),(41,20385164771324287265539658261513695781391251129300122762097872634205519258401299055436381434893941745807890700523930735922424958852672402592376982730804596075128214121509598946304)],
      .solve (.binary 3) [(4549,4230)],
      .solve (.binary 0) [(4549,2411),(157,3851001818008528825706209167267756691526373180592444602502250941)],
      .solve (.binary 1) [(4549,1691),(23,400708988137421430940809877923887686441620664063378473922847795695538202475196023780338608124154369247075361471983787165266778091111272936775140886299272875210019807538071644157745337143273914554182969767025934871598719785337173978162780380822169033783455191440701003273)],
      .solve (.binary 0) [(4549,290),(911,611338652959161)],
      .solve (.binary 2) [(4549,1295),(67,444674040484721153625138453077367507748164816875516583482524231647789623301696692669005284740021946930993381577300104555461)]] (by decide +kernel)
  have b4557 : Scope 4557 4565 :=
    certify 4557 [
      .solve (.binary 0) [(4549,3684),(31,1589297856673486693133985285875067161067999245403103092324753354557753083533436938192884059623716886484974440164115080254589934286974511454191668096335640683683775914951430703981363610961868811546658031949893783840007090)],
      .solve (.binary 1) [(4549,767),(53,4391674685145995680614557730378818039897419134434841109011412089596225155502314370159925035942833382492479607814902977575683031437222202787098145618)],
      .solve (.binary 0) [(4549,450),(97,223349965106930108088601674973727358814373647603689701787842729263773149264060817884340539956)],
      .solve (.binary 4) [(4549,4370)],
      .power 4561 0,
      .solve (.binary 1) [(4561,380)],
      .solve (.binary 0) [(4561,1415),(13,733866641546151053392943073854)],
      .solve (.binary 2) [(4561,2500)]] (by decide +kernel)
  have b4565 : Scope 4565 4573 :=
    certify 4565 [
      .solve (.binary 0) [(4561,265),(83,3158266022214462542993807312596329521744556541098797286373284560963482162647349926459056794036628236334798)],
      .solve (.binary 1) [(4561,530),(761,75289351515702481)],
      .power 4567 0,
      .solve (.binary 3) [(4567,2664)],
      .solve (.binary 0) [(4567,517),(1523,1631750254)],
      .solve (.binary 1) [(4567,1080),(457,362786705886208808810534318)],
      .solve (.binary 0) [(4567,4320),(653,42719177941057336115)],
      .solve (.binary 2) [(4567,4074),(127,820156893255205942366389270281579666585848209544759012324047867763913092118)]] (by decide +kernel)
  have b4573 : Scope 4573 4581 :=
    certify 4573 [
      .solve (.binary 0) [(4567,3619),(269,2349255406698728130119576861568556024950)],
      .solve (.binary 1) [(4567,510),(2287,4396943)],
      .solve (.binary 0) [(4567,1583),(61,65085404100176122150732921127357109817774862091971701310411093849557076092042157405215098793616646586275947492965657914214232251569802)],
      .solve (.binary 5) [(4567,2115)],
      .solve (.binary 0) [(4567,2993),(199,4532767915131218273674635280116600567388800702989208)],
      .solve (.binary 1) [(4567,3268),(109,16826656859355062494751947217042287948448256574627168676606730005597554157044084722713)],
      .solve (.binary 0) [(4567,1450),(241,183195023283512355143692925599462722798223792)],
      .solve (.binary 2) [(4567,2368),(229,50169652226194907509571025036864582014699421423)]] (by decide +kernel)
  have b4581 : Scope 4581 4589 :=
    certify 4581 [
      .solve (.binary 0) [(4567,1101),(509,1287117751841441213509473)],
      .solve (.binary 1) [(4567,131),(79,21919743236886077540434501365849226439296778371259708460684795343415766624965023788632710371493397068013258671)],
      .power 4583 0,
      .solve (.binary 3) [(4583,4201)],
      .solve (.binary 0) [(4583,994),(131,94461892728926632616406203089625302604805620811846349827519743556616404171)],
      .solve (.binary 1) [(4583,3269),(2293,1783530)],
      .solve (.binary 0) [(4583,2662),(139,41959210059876945499216106492330775691613578005645562312765059301337498)],
      .solve (.binary 2) [(4583,2180),(37,140414446516621432715889448146394085850750111455440648591780477869744590444323685833872055257306554029964980018110879954903154505029589731588027437431044258894820701323666662175821238829904564808)]] (by decide +kernel)
  have b4589 : Scope 4589 4597 :=
    certify 4589 [
      .solve (.binary 0) [(4583,2313),(353,445512158151580990510609434892985)],
      .solve (.binary 1) [(4583,598),(353,370715570337368072514201448889620)],
      .power 4591 0,
      .solve (.binary 4) [(4591,2678)],
      .solve (.binary 0) [(4591,1944),(1531,1123911725)],
      .solve (.binary 1) [(4591,3617),(2297,5062235)],
      .solve (.binary 0) [(4591,2919),(919,203618866300767)],
      .solve (.binary 2) [(4591,970),(383,3657362509571453775404367408910)]] (by decide +kernel)
  have b4597 : Scope 4597 4605 :=
    certify 4597 [
      .power 4597 0,
      .solve (.binary 1) [(4597,383)],
      .solve (.binary 0) [(4597,1625),(73,1175128534158193537898874361714694425693665591323622568447800974639773556024914646852497357940618402511926372454243077)],
      .solve (.binary 3) [(4597,238)],
      .solve (.binary 0) [(4597,1190),(107,452311265347767633887940052412391240190692584036270076898652084874969839301750707134224)],
      .solve (.binary 1) [(4597,956),(59,1289672979791175998456606728168253035692635707823015496295528735340874225792139408385753751388842652122278131024901294100495852704720610596)],
      .power 4603 0,
      .solve (.binary 2) [(4603,2685)]] (by decide +kernel)
  have b4605 : Scope 4605 4613 :=
    certify 4605 [
      .solve (.binary 0) [(4603,1660),(307,14441509843831065618575790444990162374)],
      .solve (.binary 1) [(4603,4018),(47,58529561642687354068495067792335345487790926909280413956541578308575403806974960945822189864785861341600628770169783045549915197072979329384918478983724321013919876)],
      .solve (.binary 0) [(4603,4318),(271,191578364482653469683605409279100463111839)],
      .solve (.binary 9) [(4603,291)],
      .solve (.binary 0) [(4603,519),(419,6288970147609998628063785873)],
      .solve (.binary 1) [(4603,1738),(461,125855942609964384462413521)],
      .solve (.binary 0) [(4603,3601),(53,135775942348604642214760365910343060270128115781519033724072882983884614339510443281592152280884669298468956601474529140487483296604813351857395820874)],
      .solve (.binary 2) [(4603,3487),(1153,1556713975718)]] (by decide +kernel)
  have b4613 : Scope 4613 4621 :=
    certify 4613 [
      .solve (.binary 0) [(4603,643),(659,39154348815452498523)],
      .solve (.binary 1) [(4603,1452),(769,112188079268062768)],
      .solve (.binary 0) [(4603,4262),(71,2056095254511035133505456924107692159238250733063622368376245598849901341159529718097877680297706821760172204571464690078)],
      .solve (.binary 3) [(4603,1769),(577,6416260043894676802741)],
      .solve (.one 47) [(4603,283),(577,4550975842036166294368)],
      .solve (.binary 1) [(4603,1415),(2309,1289227)],
      .solve (.binary 0) [(4603,1975),(149,22654656746069200072838886303583610701442212694272401672459156421682)],
      .solve (.binary 2) [(4603,226),(149,19081406589163156720871190718599303879795459258917230978957583811861)]] (by decide +kernel)
  have b4621 : Scope 4621 4629 :=
    certify 4621 [
      .power 4621 0,
      .solve (.binary 1) [(4621,385)],
      .solve (.binary 0) [(4621,3683),(67,5780762526301374997126799890005777600726142619381715585272815011421265102922057004697068701620285310102913960504901359221883)],
      .solve (.binary 4) [(4621,107)],
      .solve (.binary 0) [(4621,223),(37,10525892566359156869341594564715291932887470476137265771165005829146789310499039375502332827990476541309030805627652662261603252088524967713305217763544697701604924743669796541867844475660076767870)],
      .solve (.binary 1) [(4621,1317),(257,23163714493939974842788078739144814379569340)],
      .solve (.binary 0) [(4621,2462),(661,31968034777995084689)],
      .solve (.binary 2) [(4621,1898),(89,97071572046692697469894524395892498077777257924526702817889469196943707467177270894688715958822693724)]] (by decide +kernel)
  have b4629 : Scope 4629 4637 :=
    certify 4629 [
      .solve (.binary 0) [(4621,2753),(1543,1072185007)],
      .solve (.binary 1) [(4621,4216),(463,233961583084566724919116473)],
      .solve (.binary 0) [(4621,118),(421,608394518818600208857485504)],
      .solve (.binary 3) [(4621,2024),(193,4778298150566632753018039180345718869573516522750822361)],
      .solve (.binary 0) [(4621,1397),(113,618106177830049497663002573351786476629882430633949323975549740762352853229370496103)],
      .solve (.binary 1) [(4621,2539),(331,127774156558348370381434689473511952)],
      .solve (.binary 0) [(4621,1895),(103,2837537300954565158874399782273184927092461489371353115361802137595928273517077476441288055)],
      .solve (.binary 2) [(4621,2566),(61,1156849254180618962812813996171578048087976918315799171517100741979021002487692019067330615037778392016636758337903436253829839401696525)]] (by decide +kernel)
  have b4637 : Scope 4637 4645 :=
    certify 4637 [
      .power 4637 0,
      .solve (.binary 1) [(4637,1932)],
      .power 4639 0,
      .solve (.binary 5) [(4639,2706)],
      .solve (.binary 0) [(4639,3353),(17,384765923298431067247988286818123379531197794718713646514000460551057634520635427241147376913744457383295135499901870279686681633415558149970154569023274824392729864555131278385161454855475780560126336577887142601621085265135141764855819435306470657871403609454577829062455826256071618435437126216587039861918050404454485012190548792129)],
      .solve (.binary 1) [(4639,419),(211,1259606650942910296451142571999280886573046176093082)],
      .power 4643 0,
      .solve (.binary 2) [(4643,4256)]] (by decide +kernel)
  have b4645 : Scope 4645 4653 :=
    certify 4645 [
      .solve (.binary 0) [(4643,4413),(929,322034380740659)],
      .solve (.binary 1) [(4643,3973),(101,136913870159640009982468447299917543606965897970056367660548526737760771420537450742663025581)],
      .solve (.binary 0) [(4643,2310),(1549,2683959161)],
      .solve (.binary 3) [(4643,4508)],
      .power 4649 0,
      .solve (.binary 1) [(4649,1937)],
      .power 4651 0,
      .solve (.binary 2) [(4651,2713)]] (by decide +kernel)
  have b4653 : Scope 4653 4661 :=
    certify 4653 [
      .solve (.binary 0) [(4651,3239),(47,112573440024378695583922258273894640151390639445251704972067469666781127968510132781375040011102381239570207996234023526619126943256491841788410364592495776908275086)],
      .solve (.binary 1) [(4651,1470),(179,3301681768618957342706853736401750880693853442103608312866)],
      .solve (.one 241) [(4651,683),(179,15354737608476200057616593953537776850114672363350067023752)],
      .solve (.binary 4) [(4651,1690)],
      .power 4657 0,
      .solve (.binary 1) [(4657,388)],
      .solve (.binary 0) [(4657,1169),(1553,3593683328)],
      .solve (.binary 2) [(4657,3197)]] (by decide +kernel)
  have b4661 : Scope 4661 4669 :=
    certify 4661 [
      .solve (.binary 0) [(4657,1033),(79,2424323601999600175972055851062924437445651710164360312903289532990900965940701693339252061599134372833141098897)],
      .solve (.binary 1) [(4657,3121),(37,261848996356541518912885855941045135898596494315667526995795824341968314815223133654490493535033623952359018834852933760942486557437275844244884701680136747181474140014202207400997699952917361805453)],
      .power 4663 0,
      .solve (.binary 3) [(4663,2720)],
      .solve (.binary 0) [(4663,602),(311,1448431276037684911110725616076990708)],
      .solve (.binary 1) [(4663,3208),(2333,110830)],
      .solve (.binary 0) [(4663,2740),(359,1377112073377187328332063827363387)],
      .solve (.binary 2) [(4663,783),(389,8418136847511725736501280812113)]] (by decide +kernel)
  have b4669 : Scope 4669 4677 :=
    certify 4669 [
      .solve (.binary 0) [(4663,650),(23,1523934243166871753570887943850971368681349996967263901123107840142612118337452484863202518424941336899431986575154667971418905169698020202849564940777007113989405730536689524936878075131914879508595480335932242492723053777015144071141805636678880509162067958517579757185525874)],
      .solve (.binary 1) [(4663,3029),(467,158784090356894673106736614)],
      .solve (.binary 0) [(4663,1095),(173,1179421242741509381109663777280592743672669547112876204319702)],
      .solve (.binary 6) [(4663,2350)],
      .power 4673 0,
      .solve (.binary 1) [(4673,1947)],
      .solve (.binary 0) [(4673,3868),(17,152896358770714045347469816296756992882464613821919780774308464544311003692835580716328595571424029381319154980653598614546779242128783230799041440867301966189782038877901955076706255639279153858487781149528202076281858824106395183240257440090289352788465828332786606938850767007901768906879160605869153572362830646769540186199603735439432)],
      .solve (.binary 2) [(4673,510)]] (by decide +kernel)
  have b4677 : Scope 4677 4685 :=
    certify 4677 [
      .solve (.binary 0) [(4673,505),(1559,3439536617)],
      .solve (.binary 1) [(4673,556),(2339,3393715)],
      .power 4679 0,
      .solve (.binary 3) [(4679,4289)],
      .solve (.binary 0) [(4679,1707),(151,24629655641985408134280897665004804083200969989153643961802440674304)],
      .solve (.binary 1) [(4679,2816),(2341,1884050)],
      .solve (.binary 0) [(4679,1919),(223,6679736655362574868350622115865395588451766175095)],
      .solve (.binary 2) [(4679,260),(1171,1163901045458)]] (by decide +kernel)
  have b4685 : Scope 4685 4693 :=
    certify 4685 [
      .solve (.binary 0) [(4679,1214),(937,538659470968610)],
      .solve (.binary 1) [(4679,2606),(71,19321248053419874269264514330953166025782973800406686667127111216217303642341053962088109269038055916090347561045354647668)],
      .solve (.binary 0) [(4679,2494),(109,1019560593737436207553577098407299648537700092090018318092968900595418325095772229448832)],
      .solve (.binary 4) [(4679,3273)],
      .solve (.binary 0) [(4679,183),(521,1291586359470790599064141)],
      .solve (.binary 1) [(4679,1417),(67,2417915095135671272836690338608185823380646191760621422686225509584856076702975766387716235773869336437276512326569318520404700)],
      .power 4691 0,
      .solve (.binary 2) [(4691,4300)]] (by decide +kernel)
  have b4693 : Scope 4693 4701 :=
    certify 4693 [
      .solve (.binary 0) [(4691,3137),(19,4426808043164790)],
      .solve (.binary 1) [(4691,2282),(2347,1322106)],
      .solve (.binary 0) [(4691,2761),(313,18492362187970238791715875480846374439)],
      .solve (.binary 3) [(4691,2821)],
      .solve (.binary 0) [(4691,3386),(61,19867081001610507046015771589116816737511446071322750001242953508406825324140233694117874442783844626810979998982272008589980653778409598)],
      .solve (.binary 1) [(4691,2586),(29,307253817449280804645051032687430058848127504191616044617616433902442806791854802414528038448007453026306988325814979831415157353038851865833523389898316051457478164247772981622320107266161260257108730987260840104975737442790747123488954)],
      .solve (.binary 0) [(4691,637),(127,62981037614748191336021931118085461841396996011681947756815584288564795081045)],
      .solve (.binary 2) [(4691,1532),(47,32768195302284047680102643629389752287034140533291732316876091573700409102272912284548703390581795729072915220318271198938846302476705843574022763319868606064470728420)]] (by decide +kernel)
  have b4701 : Scope 4701 4709 :=
    certify 4701 [
      .solve (.binary 0) [(4691,595),(1567,1528730099)],
      .solve (.binary 1) [(4691,2048),(2351,1378029)],
      .power 4703 0,
      .solve (.binary 5) [(4703,4311)],
      .solve (.binary 0) [(4703,3520),(941,512412449440668)],
      .solve (.binary 1) [(4703,3151),(181,46273918454205001630566392910396523612251289746275342133197)],
      .solve (.binary 0) [(4703,482),(523,1277212747821955019988629)],
      .solve (.binary 2) [(4703,113),(107,97034239571488073317852022065828519240477225434537491188603904513390837818124697393591116)]] (by decide +kernel)
  have b4709 : Scope 4709 4717 :=
    certify 4709 [
      .solve (.binary 0) [(4703,3221),(277,69223532735988194606171708122467495253901)],
      .solve (.binary 1) [(4703,3061),(157,117584080009604093789438163305214252782487301834181273932452779089)],
      .solve (.binary 0) [(4703,4555),(673,61401900375128004081)],
      .solve (.binary 3) [(4703,4663),(31,43931274242585289286395373380405602382199568681897233812153884040493439379453852949579112119900297195799337609668045140724741683085765460348997377651617993991818049861089472061030161611796699090873474747176184881587692005784029)],
      .solve (.binary 0) [(4703,1902),(1571,1223672693)],
      .solve (.binary 1) [(4703,1368),(2357,4670411)],
      .solve (.binary 0) [(4703,337),(41,43202702692036507197152754336455520867446583911746559446240811989720128333735721077570745792975366363813011341572387295258868314986605269139145014168889263952661286292905523900111296016)],
      .solve (.binary 2) [(4703,4068),(131,11171906636860675786383934766981685185516982259509865636952844434840430090228)]] (by decide +kernel)
  have b4717 : Scope 4717 4725 :=
    certify 4717 [
      .solve (.binary 0) [(4703,1730),(89,3268950777572406998999885906533344665018326901259354506199506363488138551265840642744209110682707548308)],
      .solve (.binary 1) [(4703,3963),(337,160298920905437705002255110789372965)],
      .solve (.binary 0) [(4703,2069),(337,89778111749839700182400443267151884),(13,159124160132151947753588118196571808128353314309686825820377001951796528501300672825263318088829171466416380293170655601586053658829916950007352484948915611206746720574245133922731453051666969153999019259695850929947468326559215315127566893941838832533128985468530916927476740534343132742127879058070411143078533047987637062924578038684723630504090394251621713536994008359969747636794875032463275818380095)],
      .solve (.binary 4) [(4703,1111),(59,4280322428478789249161328930218807592774496254302368455809838060174634082813920858949434731925014600384464408748802517443672069628581124145031)],
      .power 4721 0,
      .solve (.binary 1) [(4721,1967)],
      .power 4723 0,
      .solve (.binary 2) [(4723,2755)]] (by decide +kernel)
  have b4725 : Scope 4725 4733 :=
    certify 4725 [
      .solve (.one 181) [(4723,2217),(1181,1694117516841)],
      .solve (.binary 1) [(4723,3656),(139,1825964531832073440197609323693827703465433284122213994620971539328578940)],
      .solve (.binary 0) [(4723,1079),(163,5990392776662785456746366369656966151690511215913489112382579044)],
      .solve (.binary 3) [(4723,3333)],
      .power 4729 0,
      .solve (.binary 1) [(4729,394)],
      .solve (.binary 0) [(4729,1097),(83,18229084687516173141059851213195020554035163724029885898205228883987369213107659578887690424235295819686125331)],
      .solve (.binary 2) [(4729,4476)]] (by decide +kernel)
  have b4733 : Scope 4733 4741 :=
    certify 4733 [
      .power 4733 0,
      .solve (.binary 1) [(4733,1972)],
      .solve (.binary 0) [(4733,2326),(947,542835838838332)],
      .solve (.binary 7) [(4733,3593)],
      .solve (.binary 0) [(4733,1341),(1579,1727912852)],
      .solve (.binary 1) [(4733,3187),(103,224472657600258842134243699789168729831488450202392208801123310478820096051104951226769930137)],
      .solve (.binary 0) [(4733,668),(677,20650952418397274062)],
      .solve (.binary 2) [(4733,3816),(79,684005587707030049649258615121325109121814824550283557137063184598976513880091517472288144773616751535789396728680)]] (by decide +kernel)
  have b4741 : Scope 4741 4749 :=
    certify 4741 [
      .solve (.binary 0) [(4733,2898),(431,23096317186347970894275209698)],
      .solve (.binary 1) [(4733,3030),(2371,3814311)],
      .solve (.binary 0) [(4733,3866),(31,875487536691521122189309991953345676771331014033452873568851438405362045360442859203021326183001405677536624094244817329344613331536237923903286329769364121369205398125136251163983962247328209601058561578140153941754649688516885)],
      .solve (.binary 3) [(4733,750),(593,3950591217556176716625)],
      .solve (.binary 0) [(4733,2705),(73,10377459359848079288024568156214319499492844237070992873993632617904491503247112791951158247026807228488970152732294481498)],
      .solve (.binary 1) [(4733,869),(113,36931861122862811140392484426115862339972981995007499454614989754396011960794541460569)],
      .solve (.binary 0) [(4733,1246),(101,10892766784972563589339350062657791039434718801149075831339229215888942559138662444650585135184)],
      .solve (.binary 2) [(4733,676),(1187,1860266799862)]] (by decide +kernel)
  have b4749 : Scope 4749 4751 :=
    certify 4749 [
      .solve (.binary 0) [(4733,182),(1583,3274965475)],
      .solve (.binary 1) [(4733,2728),(19,5136610473038462314180018262256372842129531969643472340208150383251771536971163951620904622739056219514145400917945156776770817291094135605926740934663364272990213820977387629007327409996247912874414648647217627262004375207207240335866459433239806498270569790011677096391092106540107288280717415727103314110753196910592)]] (by decide +kernel)
  exact (append (append (append (append (append b4501 b4509) (append b4517 b4525)) (append (append b4533 b4541) (append b4549 b4557))) (append (append (append b4565 b4573) (append b4581 b4589)) (append (append b4597 b4605) (append b4613 b4621)))) (append (append (append (append b4629 b4637) (append b4645 b4653)) (append (append b4661 b4669) (append b4677 b4685))) (append (append (append b4693 b4701) (append b4709 b4717)) (append (append b4725 b4733) (append b4741 b4749)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block4751 : Scope 4751 5001 := by
  have b4751 : Scope 4751 4759 :=
    certify 4751 [
      .power 4751 0,
      .solve (.binary 4) [(4751,4355)],
      .solve (.binary 0) [(4751,4517),(97,17114970273908754391573133125294661869203074980802330657783742728369153772427601042527268726933113)],
      .solve (.binary 1) [(4751,609),(2377,5292105)],
      .solve (.binary 0) [(4751,4327),(317,5510440738529540449142271973182943031)],
      .solve (.binary 2) [(4751,4482),(41,7675680178285152778642552911298095115739086903557446450521221545686924907560681420935067004857975617123194213689364148447709992304480716047932757571874128164489948757517981663644629183954)],
      .solve (.binary 0) [(4751,1806),(71,304846358176180238470617892777261063962353586628638834081106325782987133314290410255578185189494906388182208075524867180347)],
      .solve (.binary 1) [(4751,2661),(61,15875283078681700377086889077073547225929658701961846846828815064174727063346827978722176888738167682847288026963083518475633835768151217665)]] (by decide +kernel)
  have b4759 : Scope 4759 4767 :=
    certify 4759 [
      .power 4759 0,
      .solve (.binary 3) [(4759,2776)],
      .solve (.binary 0) [(4759,345),(23,805139164980)],
      .solve (.binary 1) [(4759,1879),(2381,4939233)],
      .solve (.binary 0) [(4759,4115),(433,51553105173984482459386426229)],
      .solve (.binary 2) [(4759,1664),(397,6256009735690357374177189872505)],
      .solve (.binary 0) [(4759,3461),(953,372759698210963)],
      .solve (.binary 1) [(4759,1657),(2383,2654922)]] (by decide +kernel)
  have b4767 : Scope 4767 4775 :=
    certify 4767 [
      .solve (.binary 0) [(4759,2267),(227,6427385500665252314132548916097719681225515638548)],
      .solve (.binary 5) [(4759,1781)],
      .solve (.binary 0) [(4759,1205),(251,3832273977658754700976715860996198520901544035)],
      .solve (.binary 1) [(4759,4430),(53,115508085537323667721984768114820987255086017706023254555017080411742966537360368940736565487513699343722904117624271997137678827684712628096515819465642252)],
      .solve (.binary 0) [(4759,3156),(367,1883982917749262857455864532126850)],
      .solve (.binary 2) [(4759,1461),(1193,819783751435)],
      .solve (.binary 0) [(4759,106),(43,11527666411863595447327552076360317205509877004499186893422135115994384720326037089522632873345048489211923711698811443011804499520759644972769193955054506985254744502319517378770511)],
      .solve (.binary 1) [(4759,4694),(31,4523352272906192464640283320457943017232339132236370277775573945539594680934143353928972173850699900730462130305353318035041462199174396746243621712161314517852069943327632452786002877895067644189958690005579929938071192799579955)]] (by decide +kernel)
  have b4775 : Scope 4775 4783 :=
    certify 4775 [
      .solve (.binary 0) [(4759,4436),(191,496449486012499871112851089235198716968450698027283193830)],
      .solve (.binary 3) [(4759,921),(199,4826449490223686605882058715303282972257204240025492079)],
      .solve (.binary 0) [(4759,2586),(281,343957734082012820931884279307873636314378)],
      .solve (.binary 1) [(4759,3946),(2389,2989435)],
      .solve (.binary 0) [(4759,1936),(59,258986395266363673515917170535219139745985339204489439410282738333365386598589907073685313152764303289980773153447991423024788244013949628858920)],
      .solve (.binary 2) [(4759,3212),(239,164141156621058808821133780625505511374013635726)],
      .solve (.binary 0) [(4759,3513),(683,32047249786527466956)],
      .solve (.binary 1) [(4759,3042),(797,185576445340180307)]] (by decide +kernel)
  have b4783 : Scope 4783 4791 :=
    certify 4783 [
      .power 4783 0,
      .solve (.binary 4) [(4783,2790)],
      .solve (.binary 0) [(4783,2027),(29,4087171933398090790311610329617499217166188464343689627483220019312180867230767769248963848893532831245934109286995538996086997398012466894907702727824583264971380867024953899974811659420452988547184851757958933379229629819579577894070584505)],
      .solve (.binary 1) [(4783,360),(2393,555104)],
      .power 4787 0,
      .solve (.binary 2) [(4787,4388)],
      .power 4789 0,
      .solve (.binary 1) [(4789,399)]] (by decide +kernel)
  have b4791 : Scope 4791 4799 :=
    certify 4791 [
      .solve (.binary 0) [(4789,2423),(1597,3589752162)],
      .solve (.binary 3) [(4789,2103)],
      .power 4793 0,
      .solve (.binary 1) [(4793,1997)],
      .solve (.binary 0) [(4793,3611),(137,185210893900682961132335097438705903641461525168653866964582384190030071226)],
      .solve (.binary 2) [(4793,61)],
      .solve (.binary 0) [(4793,3867),(41,72623743225313368597925597075691968614334561369447893073480228244664662315053926307082654982111240310881769635012647788273805315376937167359278264470990918364472709431715637580683813095215)],
      .solve (.binary 1) [(4793,567),(2399,1953582)]] (by decide +kernel)
  have b4799 : Scope 4799 4807 :=
    certify 4799 [
      .power 4799 0,
      .solve (.binary 6) [(4799,4399)],
      .power 4801 0,
      .solve (.binary 1) [(4801,400)],
      .solve (.binary 0) [(4801,3540),(1601,204855173)],
      .solve (.binary 2) [(4801,3728)],
      .solve (.binary 0) [(4801,4059),(31,22253311)],
      .solve (.binary 1) [(4801,1093),(89,436404928805916332353789763389106177357269424582484326131866982274942131540354915607294953968091999498160)]] (by decide +kernel)
  have b4807 : Scope 4807 4815 :=
    certify 4807 [
      .solve (.binary 0) [(4801,3571),(23,175799638085786946278939778382853207030992361969515009217653995250706805578861329238208170567407823750153609692538541953291652285270363453249694165164782507981361850585377724259616118446491853422755721915231110092507710629410572253483979147903321761498569116859760052300669180468365906)],
      .solve (.binary 3) [(4801,609)],
      .solve (.binary 0) [(4801,1662),(229,11594250553572488806236195926699375195952983815687)],
      .solve (.binary 1) [(4801,1307),(37,297970746119728666179916373634905488258622961265163168693554641415696700970909137018311189142124471265750008111025346794129211696752227394579926972957454676100219032553758502921898082801486656605288875768)],
      .solve (.binary 0) [(4801,3606),(283,169621460822766281048288021967865547437051)],
      .solve (.binary 2) [(4801,2846),(401,12641230161993951266870581467897)],
      .power 4813 0,
      .solve (.binary 1) [(4813,401)]] (by decide +kernel)
  have b4815 : Scope 4815 4823 :=
    certify 4815 [
      .solve (.binary 0) [(4813,4030),(107,9492512240083529242182163217573367588102389348482319217605908488603602142643227347003853774)],
      .solve (.binary 4) [(4813,3485)],
      .power 4817 0,
      .solve (.binary 1) [(4817,2007)],
      .solve (.binary 0) [(4817,3262),(79,33142350743031296005672077431345272620646829497371833474392338401484668428343406804931280003753320066045533777130774)],
      .solve (.binary 2) [(4817,3912)],
      .solve (.binary 0) [(4817,2142),(1607,2763819074)],
      .solve (.binary 1) [(4817,719),(2411,4524069)]] (by decide +kernel)
  have b4823 : Scope 4823 4831 :=
    certify 4823 [
      .solve (.binary 0) [(4817,2625),(53,7499362453510739126297421464616688131645245993392085840470637397161622212681020896700539760937328866372219196658266233696345865124689068899819471706834367312)],
      .solve (.binary 3) [(4817,958)],
      .solve (.binary 0) [(4817,4639),(193,261635759105075414533076420344637281250975203734595916585)],
      .solve (.binary 1) [(4817,718),(127,18197600420784297824124222115310991189134031188407293621147813536444936588354539)],
      .solve (.binary 0) [(4817,1014),(1609,714191185)],
      .solve (.binary 2) [(4817,1824),(71,443703874325430337093984342937303478597205645337983823005015478045137942522620476291980214956329753768964373125489956341239528)],
      .solve (.binary 0) [(4817,3387),(439,31858875879358581043034739941)],
      .solve (.binary 1) [(4817,3663),(23,779403545676471740369720133345820148133454401450917362775246198695605607019712404081007969868919877760085825710953100310073622248208422028105572258576376793613596069517246860747845114531741565774732225711077125202515916434861657689802681190367327970735569701230492944531187320283195603)]] (by decide +kernel)
  have b4831 : Scope 4831 4839 :=
    certify 4831 [
      .power 4831 0,
      .solve (.binary 5) [(4831,2818)],
      .solve (.binary 0) [(4831,1631),(179,6432107644910892040793186767215040326125266380621441094102054)],
      .solve (.binary 1) [(4831,3003),(2417,4871867)],
      .solve (.binary 0) [(4831,3627),(967,820237341963247)],
      .solve (.binary 2) [(4831,4640),(31,42020434831207559265676286029534902999338907626200163337443554730747720183517246932493064288373074150611515534939721065855991201800743576724920936295466732082829733188494427421806601381581196478550691988110590151790828268978368024924)],
      .solve (.binary 0) [(4831,1183),(691,47333845110304153676)],
      .solve (.binary 1) [(4831,4479),(59,8646350241113921897802559809258908611301452485355991870475285322577950223022484184641208340365944014887748083845246926357543841916455990960862744)]] (by decide +kernel)
  have b4839 : Scope 4839 4847 :=
    certify 4839 [
      .solve (.binary 0) [(4831,415),(1613,3170713668)],
      .solve (.binary 3) [(4831,3015),(11,411797873870673894112199922707395190058005)],
      .solve (.binary 0) [(4831,3096),(103,16913307086477347025932553744859877489066325490877960847826422047737495588920220221828089527568)],
      .solve (.binary 1) [(4831,1642),(269,53016561455747918445834895390254686955246050)],
      .solve (.binary 0) [(4831,182),(167,21719017200048910199249616335613840342388490130719974801305343822)],
      .solve (.binary 2) [(4831,4531),(173,239731965286060596387755271805458187000587459914633612586244147)],
      .solve (.binary 0) [(4831,1304),(19,19078134083520095246518221058123576321209016517647726012034271213330121813798469154750401217987342619815724617887434473232114680578789952876603441155229400985346830305752729562796036115813879200564797017709752881865077322235667850719305058760644707974552917046680995288161594540703659486893280211706091944086332419191015322393)],
      .solve (.binary 1) [(4831,3458),(2423,4518676)]] (by decide +kernel)
  have b4847 : Scope 4847 4855 :=
    certify 4847 [
      .solve (.binary 0) [(4831,388),(131,1148223610138185273315698347196912194362088295857319923721087435736392216274811)],
      .solve (.binary 4) [(4831,1741),(101,881554979213103741162967821744064459067253450383311609405939739723438881232469333791251841019000)],
      .solve (.binary 0) [(4831,3388),(373,121402629006791393796604422194494)],
      .solve (.binary 1) [(4831,4116),(97,1978498352837519239219256617783377691135329445800628720049819288196064903587868917457903541106158390)],
      .solve (.binary 0) [(4831,1896),(97,1006711188492809877395449863225339993054774438526356975315054159756517933697316761755686081885016175),(11,816115213844721738666241822309201853189100521108706221178120027043332595708471760809103277838255332243467720169616793096007770334039189739063037827545988970407481656646319959737948820098848806394411481253755218977591348395364849499626824056788655681823506930836318284214838737662254437579509120068382603874405770563202432810549280393547491679427828779747847274437762575087263855030391067274807829220747831967989838619552125467578378536352685820991742860770004)],
      .solve (.binary 2) [(4831,2424),(1213,1848898863975)],
      .solve (.binary 0) [(4831,3026),(211,209019798098673137951895954160463791281275831171991522)],
      .solve (.binary 1) [(4831,3892),(809,122539606151329863)]] (by decide +kernel)
  have b4855 : Scope 4855 4863 :=
    certify 4855 [
      .solve (.binary 0) [(4831,1999),(971,850846726860327)],
      .solve (.binary 3) [(4831,493),(607,7919641616285407912037)],
      .solve (.binary 0) [(4831,356),(1619,2347787890)],
      .solve (.binary 1) [(4831,2269),(347,276644337701742407957435671071294119)],
      .solve (.binary 0) [(4831,193),(113,7465152044525248367312694713601439249907082809346279215765029010918138271647395195629212)],
      .solve (.binary 2) [(4831,265),(113,14532123420141155981049841670076726250498113864082600433278638201980505328891668403689003)],
      .power 4861 0,
      .solve (.binary 1) [(4861,405)]] (by decide +kernel)
  have b4863 : Scope 4863 4871 :=
    certify 4863 [
      .solve (.binary 0) [(4861,3522),(1621,2274465940)],
      .solve (.binary 8) [(4861,2228)],
      .solve (.binary 0) [(4861,905),(139,226672251146064529124769742061898228737334098675150255239108055061372721171)],
      .solve (.binary 1) [(4861,3428),(811,255477929056779439)],
      .solve (.binary 0) [(4861,918),(157,98492409778161019101849863456657946754410744520055662177958080022984)],
      .solve (.binary 2) [(4861,3024),(1217,2181176273191)],
      .solve (.binary 0) [(4861,682),(541,2410723605089349304087202)],
      .solve (.binary 1) [(4861,4726),(487,624049869687420950348376853)]] (by decide +kernel)
  have b4871 : Scope 4871 4879 :=
    certify 4871 [
      .power 4871 0,
      .solve (.binary 3) [(4871,4465)],
      .solve (.binary 0) [(4871,1696),(443,9904343821492681820193964853)],
      .solve (.binary 1) [(4871,3391),(2437,4295479)],
      .solve (.binary 0) [(4871,204),(13,1235766405832508166385864426581130805086581633502764196215425807773282060442188421805105538379647188122614359523362942400076047721701671357269787598526034277600751424278022643809390106782967746869932295164978748838523052689019273118177111841530479518297218016521320792535896678364745295442873818770487806067497096603973998274266232762563839147158675826510037977450641435746158698578573296325000901421141085833434857628)],
      .solve (.binary 2) [(4871,3935),(23,478965736712284290958975119466376583945855696186258586168773614389075661483472167323467130902310730608673392846286682687973032889176640709791354520520494317213552600092869896124695000058710956775556687560178082775048067153109217233790164660303292800211455619172567305624712040181523871310)],
      .power 4877 0,
      .solve (.binary 1) [(4877,2032)]] (by decide +kernel)
  have b4879 : Scope 4879 4887 :=
    certify 4879 [
      .solve (.binary 0) [(4877,4774),(41,183120768542627658919669179770164923873714039178277233783589265023502857533168655843898730024080234116349126968254165185402277309878363448799133467155204144419042497067438878418667006656591291)],
      .solve (.binary 4) [(4877,3271)],
      .solve (.binary 0) [(4877,3494),(1627,2026779509)],
      .solve (.binary 1) [(4877,2286),(2441,5837685)],
      .solve (.binary 0) [(4877,2205),(257,5408919164909818484578892326758227436623098296)],
      .solve (.binary 2) [(4877,2057),(37,951702107611889898562844833279825947331745034562553112873868767151999896944974901979891027271749868528098435256005579091536740623216638104940213730473731324490591829551558708509470287163463233498502281334967)],
      .solve (.binary 0) [(4877,1784),(977,342245412360642)],
      .solve (.binary 1) [(4877,3347),(349,390279795690364441905517012436202159)]] (by decide +kernel)
  have b4887 : Scope 4887 4895 :=
    certify 4887 [
      .solve (.binary 0) [(4877,461),(181,4868758401833073617050245150453171344332183852043542046477337)],
      .solve (.binary 3) [(4877,2334),(47,305132543776918472556796820176569004788238541460752570973749940979800968977133980656011773288637941753552753414652246403791600622995061491910638588128644805044382339668487234)],
      .power 4889 0,
      .solve (.binary 1) [(4889,2037)],
      .solve (.binary 0) [(4889,84),(73,1906947618228634983651135300154003745268874722046597274944232603911764768859938968590449708941437394161081424434181480282011)],
      .solve (.binary 2) [(4889,1139)],
      .solve (.binary 0) [(4889,227),(233,49566485964901045718004406122992907307895588286457)],
      .solve (.binary 1) [(4889,4421),(2447,2859338)]] (by decide +kernel)
  have b4895 : Scope 4895 4903 :=
    certify 4895 [
      .solve (.binary 0) [(4889,586),(89,73981026026145816334514690779731047276789041710525983765595810331308873703880882950507461959845158238882320)],
      .solve (.binary 5) [(4889,2079)],
      .solve (.binary 0) [(4889,4197),(83,131656623980635961128540088314510039185569589430146069348087961118901997631090324018555232636330058174257124786215)],
      .solve (.binary 1) [(4889,965),(79,2049061858982195779133291048146651202893899262114242608439290197484516480906036666540421697924394693386250165336842654)],
      .solve (.binary 0) [(4889,3807),(71,49943740975899048919237505918430623261612293981336471784588930818380669181252155930979387710865488557756334092321689605804432654)],
      .solve (.binary 2) [(4889,1248),(71,52651902253507956911038854018286064459575930722402619001098658692778319069074315952276576098014206834554219470290652473779192080)],
      .solve (.binary 0) [(4889,3819),(29,4336168562636948402549446267062258231448627342338810478495456824617831668805442208533837895469172764778962498240351639708619388141114390118720677775091747700267621899510077490374623884153457673755983572532234650191425562934532039696969670356183315)],
      .solve (.binary 1) [(4889,2916),(43,1565738884408934041759378104541383173390157276272869326918513575162034746435074232847489409905190353920470530137985829334270963583837561657957259103939422440548037700083364567673316380995)]] (by decide +kernel)
  have b4903 : Scope 4903 4911 :=
    certify 4903 [
      .power 4903 0,
      .solve (.binary 3) [(4903,2860)],
      .solve (.binary 0) [(4903,2694),(109,13776444677886134174907201768722722787561846791885701665307944121811090401161419765240824460)],
      .solve (.binary 1) [(4903,703),(223,804743595991996543170515394151535108307556871916762)],
      .solve (.binary 0) [(4903,2488),(701,72267677780784049739)],
      .solve (.binary 2) [(4903,3902),(409,7485340453644779751106701618020)],
      .power 4909 0,
      .solve (.binary 1) [(4909,409)]] (by decide +kernel)
  have b4911 : Scope 4911 4919 :=
    certify 4911 [
      .solve (.binary 0) [(4909,1086),(1637,1433500858)],
      .solve (.binary 4) [(4909,3835)],
      .power 17 2,
      .solve (.binary 1) [(4909,4711),(13,8963992704564638770564181825053123671674715923440416749031249026725935228516574140355090109904799558381661890212250845806783955218600071146603381989973116193532860515248829324063697269480549278850095486315369308270510883725959375269666783166745581213411864844940036467183337883354073257612294747331642817151963125134201178047066068832450467033496885328588647533542227349115869509013572737281850835381409833)],
      .solve (.binary 0) [(4909,1697),(983,325689767325911)],
      .solve (.binary 2) [(4909,2519),(1229,1970520403596)],
      .solve (.binary 0) [(4909,819),(149,341381418367067710047531110681555421242016563230324364004071079179932897)],
      .solve (.binary 1) [(4909,2898),(2459,1861862)]] (by decide +kernel)
  have b4919 : Scope 4919 4927 :=
    certify 4919 [
      .power 4919 0,
      .solve (.binary 3) [(4919,4509)],
      .solve (.binary 0) [(4919,659),(37,21127441787613519246458994709427354984561353603469266406080749601553334399762440190845536314626452728158992480380730459068896163616160448104127101149513870658409029673235154054582834133962255103480902342120353)],
      .solve (.binary 1) [(4919,4142),(107,1444982770699405582996906367857112154074948054282908690295770976013933831363026936917201836849)],
      .solve (.binary 0) [(4919,280),(547,4290072163580971480496586)],
      .solve (.binary 2) [(4919,3972),(1231,388877342601)],
      .solve (.binary 0) [(4919,913),(197,238169867303188706442324076959281005154336746576871178973)],
      .solve (.binary 1) [(4919,898),(821,23951607069292653)]] (by decide +kernel)
  have b4927 : Scope 4927 4935 :=
    certify 4927 [
      .solve (.binary 0) [(4919,4117),(379,2602719672976930002341836188744942)],
      .solve (.binary 6) [(4919,1901)],
      .solve (.binary 0) [(4919,3709),(53,10317898350324081406889914258305946229972537585331984518343177780791110836150271393369825059603638385649536873687114011350092215498495108093160275694083477703360)],
      .solve (.binary 1) [(4919,1739),(31,528069609306553298314629996459940019820669288319782999453791916519112627817716848300175018131356823702663074482065350828709846982809286270713584895295247740121375405280145986710191673729351739983205919679039762142966609586332548091972734)],
      .power 4931 0,
      .solve (.binary 2) [(4931,4520)],
      .power 4933 0,
      .solve (.binary 1) [(4933,411)]] (by decide +kernel)
  have b4935 : Scope 4935 4943 :=
    certify 4935 [
      .solve (.binary 0) [(4933,3415),(47,34851116957483661674097344524518642333659393552008804671054391284911622907797734367049891446352391554697877884959703193320442953888384987514917613873419551363293475067034642949)],
      .solve (.binary 3) [(4933,667)],
      .power 4937 0,
      .solve (.binary 1) [(4937,2057)],
      .solve (.binary 0) [(4937,207),(449,96725250053070347111659376083)],
      .solve (.binary 2) [(4937,2282)],
      .solve (.binary 0) [(4937,2697),(61,686264669337029773619825454324824950399735201252176360113710498335079473783075924442833327439986055457813617168277866325378676691289146166141156)],
      .solve (.binary 1) [(4937,1429),(353,154034090414920669611277014390479978)]] (by decide +kernel)
  have b4943 : Scope 4943 4951 :=
    certify 4943 [
      .power 4943 0,
      .solve (.binary 4) [(4943,4531)],
      .solve (.binary 0) [(4943,4487),(43,1642116390962677534179389690869661394026352251389118644152271423565628464834969465877157161068534628584196941970690981768213684288911168798427961033358690619788219470520400192969593816885)],
      .solve (.binary 1) [(4943,2726),(2473,5125686)],
      .solve (.binary 0) [(4943,2626),(97,165729817624902127747107260859158691390822619253326028538161767265656160459346316974259940319936272630)],
      .solve (.binary 2) [(4943,3451),(1237,873677090530)],
      .solve (.binary 0) [(4943,3321),(101,97686282793024163050271952395496508491443668223832429171595871155066741142271465452272622335428645)],
      .solve (.binary 1) [(4943,67),(101,9225698915631608263490141106472197099155210625307886120428322180637086203104321605680565680769049)]] (by decide +kernel)
  have b4951 : Scope 4951 4959 :=
    certify 4951 [
      .power 4951 0,
      .solve (.binary 3) [(4951,2888)],
      .solve (.binary 0) [(4951,1043),(127,868462792612835109994654931007728697133278879008701239550864627107766955919073970)],
      .solve (.binary 1) [(4951,1990),(2477,4067552)],
      .solve (.binary 0) [(4951,2869),(991,117804745403725)],
      .solve (.binary 2) [(4951,3755),(7,9150308166182380013064675827439338858827137630342355261064629398938928775383154622844191253667536967520922943186204004096677474493477967730788237368754693489145161377769594914298488027639106111884634311732514655219488255067942714109342821086345880630927348438775151871290961164453352069005815962623234679076963869189704454536844606947659520509900269568291722362214568209624431307722064544050994061435969267861862999915193977242619746674996825137858737666505663157935654782493587096825913342950316134835731605997856807558959676760781280017768626446062254023676558155522731954326269917424947244140435)],
      .power 4957 0,
      .solve (.binary 1) [(4957,413)]] (by decide +kernel)
  have b4959 : Scope 4959 4967 :=
    certify 4959 [
      .solve (.binary 0) [(4957,3454),(29,6888244660002229947180526751689024714467729445022917720359848152929372840264692697907334494256264823881118002036738784264884537352397671067676446687419195378818753852946031176218403675410052874790734162016134015231140276239889947670186468515796620262)],
      .solve (.binary 5) [(4957,2125)],
      .solve (.binary 0) [(4957,60),(41,273623121706806306350190125256417742631999544652526055359448806430617074982695939194075987713640717124618770783054662184771428735839823336839667544766013925712672139516141254310973749008412681611)],
      .solve (.binary 1) [(4957,2341),(827,261066351148041999)],
      .solve (.binary 0) [(4957,4326),(709,49389013347662730031)],
      .solve (.binary 2) [(4957,3386),(73,1879296877764319776388193838301770690962476038576921614447125835442316786053279546497007618398346565278589677543881947635659446)],
      .solve (.binary 0) [(4957,2513),(331,14438740319461795654188047045273266662)],
      .solve (.binary 1) [(4957,2474),(191,190599763350446379576640896903937093235724103335044139447665)]] (by decide +kernel)
  have b4967 : Scope 4967 4975 :=
    certify 4967 [
      .power 4967 0,
      .solve (.binary 3) [(4967,4553)],
      .power 4969 0,
      .solve (.binary 1) [(4969,414)],
      .solve (.binary 0) [(4969,3636),(1657,2011901458)],
      .solve (.binary 2) [(4969,3051)],
      .power 4973 0,
      .solve (.binary 1) [(4973,2072)]] (by decide +kernel)
  have b4975 : Scope 4975 4983 :=
    certify 4975 [
      .solve (.binary 0) [(4973,1174),(199,927149621610548812757795360527129839197937251971340492733)],
      .solve (.binary 4) [(4973,378)],
      .solve (.binary 0) [(4973,3753),(79,265296592353222625737229710428098368241346229275252737024044577939676285102240353046342913372117387798970706708561425587)],
      .solve (.binary 1) [(4973,1068),(131,161912899036005197648223844454826220757431512281561643926812071189080504200633000)],
      .solve (.binary 0) [(4973,1850),(383,1750350314452791799414169547379818)],
      .solve (.binary 2) [(4973,2373),(83,11431845934564759455530465514570686862603851947954924518226187465121415580178770222992502424919453629443880375541098)],
      .solve (.binary 0) [(4973,4514),(293,449394286766148578713879903674441527186641)],
      .solve (.binary 1) [(4973,2518),(53,227853588569656797735485506928534566634266110442320266068946726650708151706213929050304425416031635375706128413668382447996594669181589574095607754184702630077475)]] (by decide +kernel)
  have b4983 : Scope 4983 4991 :=
    certify 4983 [
      .solve (.binary 0) [(4973,3234),(151,510740071542803137893792994610252394014974870911141830254258867791922466)],
      .solve (.binary 3) [(4973,3112),(89,9711859191582292039311979548150821750251975554374949885538903224622426936626885467486855830246664137413699918)],
      .solve (.binary 0) [(4973,2411),(997,953088737272628)],
      .solve (.binary 1) [(4973,910),(277,32272913890950747031051409492606733151756265)],
      .power 4987 0,
      .solve (.binary 2) [(4987,2909)],
      .solve (.binary 0) [(4987,1975),(1663,377932385)],
      .solve (.binary 1) [(4987,2112),(499,416139356163906654805370628)]] (by decide +kernel)
  have b4991 : Scope 4991 4999 :=
    certify 4991 [
      .solve (.binary 0) [(4987,934),(31,195768012732443085932840706825081394001769983402656563500059856057067356445557999261742518579901445750906248626658825236066880021410812696717346315244233451795484426142660603799856671708487003797285869684919569611960517508878537488531625184)],
      .solve (.binary 7) [(4987,367)],
      .power 4993 0,
      .solve (.binary 1) [(4993,416)],
      .solve (.binary 0) [(4993,2686),(37,2754615719483824233761729573562133644614101942865603090556868382009648783973181591588917578139385903646848614909079592757247873637474388201495784724316075058137925946100622746763732031953326737424061444874714705)],
      .solve (.binary 2) [(4993,1136)],
      .solve (.binary 0) [(4993,2313),(263,6592581552359121708243073022007404588367820277)],
      .solve (.binary 1) [(4993,482),(17,16011295345183953866196757164988802851554777527903583978352805487116819020644998865310078073566064378068370928933129633442894603970782809697510523525428225508853375186503315078940330707891327960869589666327894097121454110222686638360368762335110220331063999784265406465667332906381771151586895551561878362750096402062013539247391686491152812940138215947027665386)]] (by decide +kernel)
  have b4999 : Scope 4999 5001 :=
    certify 4999 [
      .power 4999 0,
      .solve (.binary 3) [(4999,2916)]] (by decide +kernel)
  exact (append (append (append (append (append b4751 b4759) (append b4767 b4775)) (append (append b4783 b4791) (append b4799 b4807))) (append (append (append b4815 b4823) (append b4831 b4839)) (append (append b4847 b4855) (append b4863 b4871)))) (append (append (append (append b4879 b4887) (append b4895 b4903)) (append (append b4911 b4919) (append b4927 b4935))) (append (append (append b4943 b4951) (append b4959 b4967)) (append (append b4975 b4983) (append b4991 b4999)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block5001 : Scope 5001 5251 := by
  have b5001 : Scope 5001 5009 :=
    certify 5001 [
      .solve (.binary 0) [(4999,2521),(1667,3235120169)],
      .solve (.binary 1) [(4999,1603),(61,55315531042561350537734004646942488330694169902370990804325767356969640629329239223024249610618065965714787724836153678605210219245003615849002956)],
      .power 5003 0,
      .solve (.binary 2) [(5003,4586)],
      .solve (.binary 0) [(5003,1728),(13,511462663478648530528148536047145640746752056928879489851755776663414003651877155139533166530848901307416090313366039025813928635647735107875088560243818684852905285746816160014377998664774453774114891016475237252992506371437255203686061360730442359018982714563798195808878409332934779639535876257118173330096605660109211767165127897332402973762366410676647211451246873802578777323310600829814295901083883879895378266245987210182)],
      .solve (.binary 1) [(5003,3837),(2503,191486)],
      .solve (.binary 0) [(5003,1143),(1669,400193844)],
      .solve (.binary 4) [(5003,1027)]] (by decide +kernel)
  have b5009 : Scope 5009 5017 :=
    certify 5009 [
      .power 5009 0,
      .solve (.binary 1) [(5009,2087)],
      .power 5011 0,
      .solve (.binary 2) [(5011,2923)],
      .solve (.binary 0) [(5011,1804),(557,4191323209159381269228917)],
      .solve (.binary 1) [(5011,1189),(109,1799994922257745800403141111302264827786496354817962299065913676090212423470628070938206387454)],
      .solve (.binary 0) [(5011,3231),(17,809730237982391162781249834640273237079935678221615345430319028826760754392257865438224746101347488998591581169324871984658837669855260154055756314247095637935321794776396852572029557194816218368945637741083199792338071781899643866731315805701562764336247805581221748841475771250516281473121966053895709137698463730620593746966164379486269604810540406119742216249)],
      .solve (.binary 3) [(5011,2883)]] (by decide +kernel)
  have b5017 : Scope 5017 5025 :=
    certify 5017 [
      .solve (.binary 0) [(5011,3471),(173,2961367119089761314676591594100454521305881650060268926332563007)],
      .solve (.binary 1) [(5011,3520),(193,101544666180125101210724224984027622537978772453644248073975)],
      .solve (.binary 0) [(5011,4409),(239,10643217264846026005060373848747062814751954706456)],
      .solve (.binary 2) [(5011,903),(251,170748896765846029301594291025728552368379383361)],
      .power 5021 0,
      .solve (.binary 1) [(5021,2092)],
      .power 5023 0,
      .solve (.binary 5) [(5023,2930)]] (by decide +kernel)
  have b5025 : Scope 5025 5033 :=
    certify 5025 [
      .solve (.binary 0) [(5023,1386),(67,48423902304034788411367987515298829306487045363875583366242319463923980833546765257041787668196775215106728017688470218927225395383431510)],
      .solve (.binary 1) [(5023,604),(359,419705382105563243433023645150656493)],
      .solve (.binary 0) [(5023,215),(457,58319213497392365399982274306)],
      .solve (.binary 2) [(5023,1288),(419,22583877393995171778932549475078)],
      .solve (.binary 0) [(5023,4589),(107,179993574905424573385872216147761561596533430834309469545457664749796582183780838093109038531280)],
      .solve (.binary 1) [(5023,1083),(503,755799034026931874940315435)],
      .solve (.binary 0) [(5023,4048),(43,121450928275575238223754670280556149325186683742243590449670157516795582137322400723797336007470512825303319323721948193631996827463182808975100494976785714513605258246801831860439581112868851)],
      .solve (.binary 3) [(5023,1393),(37,1834574065558293054708390809854730444136684623262718704646830314552883402435288947756998001258823599784443507816386947864429949790376381594001072444482034945570388215505496021666945969255793142110208003893011181620)]] (by decide +kernel)
  have b5033 : Scope 5033 5041 :=
    certify 5033 [
      .solve (.binary 0) [(5023,4084),(719,28802274220745082683)],
      .solve (.binary 1) [(5023,2882),(839,307688608953603576)],
      .solve (.binary 0) [(5023,1567),(53,8453368135934267195986511837318968889289452145066575137814337312435792475231134332758840870126691696881478263363679114794026753504321526948834483324374006086466573)],
      .solve (.binary 2) [(5023,241),(1259,2015911207482)],
      .solve (.binary 0) [(5023,497),(73,30486371572621187483630700043562057875613500181358950634364315196226469436140515096130335745002851565590265196051735062898296848)],
      .solve (.binary 1) [(5023,4308),(229,5201452250662598320741414818598075125856953341074435)],
      .power 5039 0,
      .solve (.binary 4) [(5039,4619)]] (by decide +kernel)
  have b5041 : Scope 5041 5049 :=
    certify 5041 [
      .power 71 1,
      .solve (.binary 1) [(5039,17),(2521,5472778)],
      .solve (.binary 0) [(5039,2080),(41,31380)],
      .solve (.binary 2) [(5039,999),(97,1269140674773365887438514701803222768326112681854681809573977659998120022468428220705859492039880700069)],
      .solve (.binary 0) [(5039,3917),(1009,948278254526398)],
      .solve (.binary 1) [(5039,896),(29,272535523)],
      .solve (.binary 0) [(5039,3686),(103,185245840836657389653722549692745557780220367782660439757944268352338056804097299900465201027139235)],
      .solve (.binary 3) [(5039,4624),(631,2716500915806871449696)]] (by decide +kernel)
  have b5049 : Scope 5049 5057 :=
    certify 5049 [
      .solve (.binary 0) [(5039,3584),(17,58263629145443146992104144370287954483688061926068338927537535593640243776608780539038424648863639721082067305697936554685722186512039844388603988003961131993936352185551672972921156335119121729084551303157826115934911221652525818548073419408105364470033811305805135490588067290233254009067819923459042262377927063254517550587348593706797164053152662143773264362725)],
      .solve (.binary 1) [(5039,281),(101,4955145049478057049981374343291384507645891678457442028858333290131326718382227487258038306050214391)],
      .power 5051 0,
      .solve (.binary 2) [(5051,4630)],
      .solve (.binary 0) [(5051,1336),(163,68026460927171810953232792242987570765639049113119659118574548659781)],
      .solve (.binary 1) [(5051,541),(19,672848013429448578)],
      .solve (.binary 0) [(5051,4560),(337,8167181610725234072392141232450029889)],
      .solve (.binary 6) [(5051,3527)]] (by decide +kernel)
  have b5057 : Scope 5057 5065 :=
    certify 5057 [
      .solve (.binary 0) [(5051,236),(389,2787531121764056773475606396231000)],
      .solve (.binary 1) [(5051,918),(281,72519998598124662266850781215789050014787786)],
      .power 5059 0,
      .solve (.binary 2) [(5059,2951)],
      .solve (.binary 0) [(5059,1582),(241,81184821380249638321354452814015266295580267482104)],
      .solve (.binary 1) [(5059,4050),(2531,2516272)],
      .solve (.binary 0) [(5059,2181),(83,334885839730191188756127754485658944559107255854592307588057225356229997765350579599541166760296763088128699732488282)],
      .solve (.binary 3) [(5059,3967)]] (by decide +kernel)
  have b5065 : Scope 5065 5073 :=
    certify 5065 [
      .solve (.binary 0) [(5059,1297),(1013,631290633729921)],
      .solve (.binary 1) [(5059,2557),(149,66311994617402326544003266053726766574880117176247798655628995049640683918)],
      .solve (.binary 0) [(5059,2761),(563,5312736127311081511254182)],
      .solve (.binary 2) [(5059,2723),(181,1638733934670533837856775482205469494802249941896986920978168118)],
      .solve (.binary 0) [(5059,4677),(137,1578865658317287833854592364438759389116177385054852148621563000301942188399582)],
      .solve (.binary 1) [(5059,5057),(13,540951448149705159036377091192746)],
      .solve (.binary 0) [(5059,497),(461,190585160509134722515551075167)],
      .solve (.binary 4) [(5059,1264)]] (by decide +kernel)
  have b5073 : Scope 5073 5081 :=
    certify 5073 [
      .solve (.binary 0) [(5059,2048),(89,293001853576550505592800818601811094039968368159313641770086614185456098084271078335120065071491725532548318829)],
      .solve (.binary 1) [(5059,55),(59,1740052334263554557045481770406961515123852074965965907352264729700233628004789892833572099342681338598077169700538845713299239892269346376931923977634)],
      .solve (.binary 0) [(5059,582),(29,6304843562950754019914812788202073772597354501062738027165465787037223134275402864873554835058136308369792818233368879871539332811986775632428696266330818579974262012380434438940791422328790387516477319590746629607489209950903582141183016109542861699979572)],
      .solve (.binary 2) [(5059,4268),(47,1385294134957818614319009265901086377272437995076846713244382959971398049922758543739957251655216080039536395501024425491103842423364009356574496194485673941196713580778590906505840)],
      .power 5077 0,
      .solve (.binary 1) [(5077,423)],
      .solve (.binary 0) [(5077,1430),(1693,106476869)],
      .solve (.binary 3) [(5077,1995)]] (by decide +kernel)
  have b5081 : Scope 5081 5089 :=
    certify 5081 [
      .power 5081 0,
      .solve (.binary 1) [(5081,2117)],
      .solve (.binary 0) [(5081,569),(23,1521514520849171403654144103946420492732011029357718773513849118768408064469434620732559216855657789529284210748855849513561570912125541534556776462269095870027848133809381176568105543495962262505044135086732621453859604913078295653200078513349913655811195002664303834330991699763673903265408134099386)],
      .solve (.binary 2) [(5081,819)],
      .solve (.binary 0) [(5081,4974),(113,111843346012644251854107477810244174238202585119594286069288689147934051719077238431529867625)],
      .solve (.binary 1) [(5081,466),(2543,4884788)],
      .power 5087 0,
      .solve (.binary 5) [(5087,4663)]] (by decide +kernel)
  have b5089 : Scope 5089 5097 :=
    certify 5089 [
      .solve (.binary 0) [(5087,3718),(727,33489206708269216163)],
      .solve (.binary 1) [(5087,537),(509,847532830757113606832246239)],
      .solve (.binary 0) [(5087,1622),(1697,1991048011)],
      .solve (.binary 2) [(5087,819),(67,3263631245483401330103936292272927356323217934106529325993487249671642234218659765196129789472886286352266238022473547752857245458794965960)],
      .solve (.binary 0) [(5087,3467),(463,109674569890183790119078530140)],
      .solve (.binary 1) [(5087,3433),(283,17582636668371989145897232862224707330008340)],
      .solve (.binary 0) [(5087,1516),(1019,18732521277238)],
      .solve (.binary 3) [(5087,3998),(1019,741489641758798)]] (by decide +kernel)
  have b5097 : Scope 5097 5105 :=
    certify 5097 [
      .solve (.binary 0) [(5087,608),(1699,1221603224)],
      .solve (.binary 1) [(5087,168),(2549,2457463)],
      .power 5099 0,
      .solve (.binary 2) [(5099,4674)],
      .power 5101 0,
      .solve (.binary 1) [(5101,425)],
      .solve (.binary 0) [(5101,1495),(7,6814496626794480688158354829991853082527977808366727792816557406777849387438289943141381317897743120161730876191992741356721018419167186672586681307819987879298947848126446763972710341517452161856082009350488692864356506447398074732157883005131359518976699744396424386882472810237766983835227326247924626725097650970918204857670851848415707912728589064590966801611240240774053205420448386230891437254707215665387204205930160099270256675958688737365011992140830885772537658823306506199260258976488635763065861486897912281254604952088788470893187426386398388484852941101417564524761754812754139313065065312925202172964)],
      .solve (.binary 4) [(5101,3243)]] (by decide +kernel)
  have b5105 : Scope 5105 5113 :=
    certify 5105 [
      .solve (.binary 0) [(5101,4095),(1021,690404209005311)],
      .solve (.binary 1) [(5101,2396),(37,976706848340519283323619565012232398134317943929768144179946335018160774593045524036044253953848538358231460558988933700199252246220668973502816538039688186164112150633033867175661076507166362801499611366088824855668)],
      .power 5107 0,
      .solve (.binary 2) [(5107,2979)],
      .solve (.binary 0) [(5107,2238),(131,5850428461187085372064291395594322600507180836239485318454178999221962091171265510)],
      .solve (.binary 1) [(5107,4044),(73,15949453394409651251852794572790216611925129511547624340211597340465861121681505469277293061383934427823448305284533599005795539417)],
      .solve (.binary 0) [(5107,4711),(269,8781222416297486484891100550195675575521417274)],
      .solve (.binary 3) [(5107,1977)]] (by decide +kernel)
  have b5113 : Scope 5113 5121 :=
    certify 5113 [
      .power 5113 0,
      .solve (.binary 1) [(5113,426)],
      .solve (.binary 0) [(5113,362),(31,311936244594203014956907095394843925465858665754097997686523672957358230967623279158544985144573368669725583071461296696606190642252527920194710631452693068405290046088156059869931013068887675929485479001152326980029537020039059158075860424939629)],
      .solve (.binary 2) [(5113,4685)],
      .solve (.binary 0) [(5113,4577),(43,134737659828923166226939442858818557092451807974382392590705049785695561145745444374193550250826239202459177513885178830975293034898954926453071223468404220005430035383355519901651146135759339502)],
      .solve (.binary 1) [(5113,85),(853,80264455820370145)],
      .power 5119 0,
      .solve (.binary 10) [(5119,2986)]] (by decide +kernel)
  have b5121 : Scope 5121 5129 :=
    certify 5121 [
      .solve (.binary 0) [(5119,1063),(569,194054798836640972025010)],
      .solve (.binary 1) [(5119,2269),(197,423257514062720762665842290701447724745882575809722924573743)],
      .solve (.binary 0) [(5119,3957),(109,508043708184639718043741805011763881153221182829004407536721689669194678788986117204373473681338)],
      .solve (.binary 2) [(5119,45),(61,112997820090604064298202443293949011878044713136766966058817533441883974651782665060160119545458498582843751655086282512813949442111218161868106552710)],
      .solve (.binary 0) [(5119,33),(41,155581628162027078879681992387940777125747848137171330404034991718917330519338458677419126741607053390291740949439354176358182960062243866789964976063896968403112138720580062631556173250870086859796638)],
      .solve (.binary 1) [(5119,3050),(233,7822302688398419276671270106045451578152966665671470)],
      .solve (.binary 0) [(5119,824),(1709,1388076866)],
      .solve (.binary 3) [(5119,2165),(641,621672018957860748852)]] (by decide +kernel)
  have b5129 : Scope 5129 5137 :=
    certify 5129 [
      .solve (.binary 0) [(5119,4909),(223,892661948234648189298117342153170984980652046632239423)],
      .solve (.binary 1) [(5119,5030),(223,890166444640630462166916207020984493972116693768584106)],
      .solve (.binary 0) [(5119,737),(733,31758128554891634015)],
      .solve (.binary 2) [(5119,527),(1283,1723852585523)],
      .solve (.binary 0) [(5119,1311),(59,8235870324134382101453431506557320963983804015297479955456758579165826297722499957678363443725689633601389378542828276913985368940664879052232209762145747)],
      .solve (.binary 1) [(5119,183),(151,31421780222838327894705766190402619423034304114366463684205438569415220725)],
      .solve (.binary 0) [(5119,1010),(79,1234771278755327896914342837328771598517739660005525295330649585579289777672294591330378912937102184265088578845700051517592)],
      .solve (.binary 4) [(5119,930),(107,903683719821315408903646106074804860287142036427648095966381425362059469941742790940034160330717)]] (by decide +kernel)
  have b5137 : Scope 5137 5145 :=
    certify 5137 [
      .solve (.binary 0) [(5119,3133),(467,107647280736594320835956537270)],
      .solve (.binary 1) [(5119,454),(367,675316094608281039633112085441465186)],
      .solve (.binary 0) [(5119,5025),(571,5740400438310784106694211)],
      .solve (.binary 2) [(5119,352),(257,1048963486986118925963374191597903508055013823245)],
      .solve (.binary 0) [(5119,840),(97,656568677495826887049898324530317603132753975736104452622323642693576501788313316454957930897458402663188)],
      .solve (.binary 1) [(5119,3870),(857,229793118348685193)],
      .solve (.binary 0) [(5119,3841),(139,11180397099129996673808722554260810171107236656458231987187236583657349624850048)],
      .solve (.binary 3) [(5119,2743),(643,24957563982540747560697)]] (by decide +kernel)
  have b5145 : Scope 5145 5153 :=
    certify 5145 [
      .solve (.one 233) [(5119,3026),(643,7555758151033825468414)],
      .solve (.binary 1) [(5119,721),(83,2316293724800489055563216968525807699860215326693416642718688908408139021450723021812682955569348703495785577132754332)],
      .power 5147 0,
      .solve (.binary 2) [(5147,4718)],
      .solve (.binary 0) [(5147,1247),(271,8574948199825985169378529223295866820483289840)],
      .solve (.binary 1) [(5147,840),(103,37665195995071952755491046159605541235873325722724103694884339802696555585337242183498263436011805697)],
      .solve (.binary 0) [(5147,809),(101,1253380330601890533039852581240448657706472920098737112894425678135657429010021970107214405593977753765)],
      .solve (.binary 5) [(5147,324)]] (by decide +kernel)
  have b5153 : Scope 5153 5161 :=
    certify 5153 [
      .power 5153 0,
      .solve (.binary 1) [(5153,2147)],
      .solve (.binary 0) [(5153,1665),(1031,520768205235826)],
      .solve (.binary 2) [(5153,3723)],
      .solve (.binary 0) [(5153,3123),(191,19705582337522279459068712208859239600988661682320502479782904)],
      .solve (.binary 1) [(5153,2126),(2579,1341747)],
      .solve (.binary 0) [(5153,2838),(67,208824275795553711019657335041691832814255946555319722766745847164169327781720446878138407877464291022756493193039566350435766163336141939507)],
      .solve (.binary 3) [(5153,3128)]] (by decide +kernel)
  have b5161 : Scope 5161 5169 :=
    certify 5161 [
      .solve (.binary 0) [(5153,4192),(397,3984248555956321306642994410944649)],
      .solve (.binary 1) [(5153,1764),(89,46938896942963390995966686178684400817075910409539919342278143847509006508690720007386816894980331029003618302692)],
      .solve (.binary 0) [(5153,1754),(1721,3639466727)],
      .solve (.binary 2) [(5153,3383),(1291,1297548064663)],
      .solve (.binary 0) [(5153,694),(1033,489987384604244)],
      .solve (.binary 1) [(5153,4451),(41,7922876549281409274463805703270741695752098751348982446787297078313936901408124433003333161702614237813517168624360774483922695582990700990473291433994297453157911525842657717609138697998175867385262394)],
      .power 5167 0,
      .solve (.binary 4) [(5167,3014)]] (by decide +kernel)
  have b5169 : Scope 5169 5177 :=
    certify 5169 [
      .solve (.binary 0) [(5167,2591),(1723,590366597)],
      .solve (.binary 1) [(5167,688),(47,4529196653362588541596317063285821953505567444507905193612322308612394450165513044705953693598506510200875951856467379682790034302567429878430920404951157537045019285635688518464465879)],
      .power 5171 0,
      .solve (.binary 2) [(5171,4740)],
      .solve (.binary 0) [(5171,3838),(739,23096147488901068594)],
      .solve (.binary 1) [(5171,103),(199,55724331391768596068329800577294343042616191130291008908905)],
      .solve (.binary 0) [(5171,4258),(23,2022035932536912411129105669510160270959545122393780931957918651599678677456102868731760578385176873268149718678909306983880349174588397552051372914031358105221924553484595796727007174879010069505748619575583424517787597136019191298898911920386501517961538550193408668818540500302562568225615136231781582304)],
      .solve (.binary 3) [(5171,3599)]] (by decide +kernel)
  have b5177 : Scope 5177 5185 :=
    certify 5177 [
      .solve (.binary 0) [(5171,4433),(167,278721044243817695034634761135341689715761643930820026766587344021521)],
      .solve (.binary 1) [(5171,378),(863,332702277574970646)],
      .power 5179 0,
      .solve (.binary 2) [(5179,3021)],
      .solve (.binary 0) [(5179,811),(157,2374653239189760555975296772371303655572214538941182551293950586076537353)],
      .solve (.binary 1) [(5179,4501),(2591,3460657)],
      .solve (.binary 0) [(5179,1126),(73,1814157594233897773786326005942254638347111824208823968557556338320502816619799658915260530170765480820911410976248036055744776264365)],
      .solve (.binary 6) [(5179,1257)]] (by decide +kernel)
  have b5185 : Scope 5185 5193 :=
    certify 5185 [
      .solve (.binary 0) [(5179,498),(61,54732490813782035397948024648095944618322432177413139388087411732200764798270353943720662566846446659784583686077957053777646307044713881169690015107810)],
      .solve (.binary 1) [(5179,281),(2593,2066433)],
      .solve (.binary 0) [(5179,4452),(19,9270592570144345070022097542167387900885753152570487973449984436876215832424753682724398058432882976054020051122175779473467265765742248336280846171202818883730501240941475107732571815375740349274519053476570026992029354706813085626672953622848175470217022537095756950296104594527691979274782778291463238303808176797611199025049365852789379053127556)],
      .solve (.binary 2) [(5179,2295),(1297,646957553675)],
      .power 5189 0,
      .solve (.binary 1) [(5189,2162)],
      .solve (.binary 0) [(5189,4673),(179,28228921492252111047928053347359432315385332021048962845794512877)],
      .solve (.binary 3) [(5189,5088)]] (by decide +kernel)
  have b5193 : Scope 5193 5201 :=
    certify 5193 [
      .solve (.binary 0) [(5189,4771),(577,1076208336229623099126373)],
      .solve (.binary 1) [(5189,1218),(53,1078724646834416483431614790859424011788817177433473266982884932620406457072242633759128753944782093180246631493571303368321202389081618052317830728181379009646878968215)],
      .solve (.binary 0) [(5189,2410),(1039,274904923032862)],
      .solve (.binary 2) [(5189,2048),(433,33331544493056153747837557501590)],
      .power 5197 0,
      .solve (.binary 1) [(5197,433)],
      .solve (.binary 0) [(5197,3811),(1733,948817908)],
      .solve (.binary 4) [(5197,3521)]] (by decide +kernel)
  have b5201 : Scope 5201 5209 :=
    certify 5201 [
      .solve (.binary 0) [(5197,3395),(743,30412149866252867480)],
      .solve (.binary 1) [(5197,2502),(17,3308961047545347056715)],
      .solve (.binary 0) [(5197,4035),(11,219057412172034761101816462305771734614625210)],
      .solve (.binary 2) [(5197,4166),(1301,1287208731614)],
      .solve (.binary 0) [(5197,427),(347,23854171845823852751851087425448670706)],
      .solve (.binary 1) [(5197,4970),(137,947207603847515321409085074485202668433488168982634296865547446993247592301187680)],
      .solve (.binary 0) [(5197,2138),(127,157885117000396355070980918324185214108843990318872189045299893490824825196010031664441)],
      .solve (.binary 3) [(5197,2450),(31,14062977461630782872805734051522903798113416613255801366961451509665391087460308581217411592141400909764958225708820639810732540712872184036865727462683256432165082314222502623926197887705468032176254664409720259400165244399421965255433351280868100181)]] (by decide +kernel)
  have b5209 : Scope 5209 5217 :=
    certify 5209 [
      .power 5209 0,
      .solve (.binary 1) [(5209,434)],
      .solve (.binary 0) [(5209,4103),(193,48804204994299994671459131325543420052859862370065312064838947)],
      .solve (.binary 2) [(5209,1609)],
      .solve (.binary 0) [(5209,2499),(401,6177735797383198461617898185225851)],
      .solve (.binary 1) [(5209,2039),(79,75377173971291152979816474115115466218605652881242908782639524487137178808945526112010209444627596158138731972095951217358882)],
      .solve (.binary 0) [(5209,3532),(149,116572773016221010160073560223812062748967654286020098850502047886668382465)],
      .solve (.binary 5) [(5209,2303)]] (by decide +kernel)
  have b5217 : Scope 5217 5225 :=
    certify 5217 [
      .solve (.binary 0) [(5209,538),(47,221122331338939200741513067100696370169229679149669371542445553304992386246865716114428341977053727134283261062792350052660245078486894914354196186400458840872459630815407448704468428338)],
      .solve (.binary 1) [(5209,2141),(2609,2759735)],
      .solve (.binary 0) [(5209,4378),(307,990388723869106563033995765502365756459256)],
      .solve (.binary 2) [(5209,4203),(29,164631663294851908957400745271624520969152507271757017980101145273419885073600997319038273937722528912757436310569960574142188262008511651401630171382290485193592942207870396816950770100644012006124537023955476747939869747590099485311085898886167639601213348419573)],
      .solve (.binary 0) [(5209,417),(227,242329887178347552629633960904832993433522175355237326)],
      .solve (.binary 1) [(5209,4685),(373,600768908947771767075410527707379678)],
      .solve (.binary 0) [(5209,3553),(1741,4828653975)],
      .solve (.binary 3) [(5209,1019),(653,1418380363682275909101)]] (by decide +kernel)
  have b5225 : Scope 5225 5233 :=
    certify 5225 [
      .solve (.binary 0) [(5209,4130),(653,22583948833817303369209),(11,333597472840839317391315950277648529883270466518099526356125122770250306141860479288197166346264051689173706901968005709100086199322336899800657060729497935813137814624103347674261338401402844039086776340545230137811200658512513761879240087925760542234273385022439883445958146842092555249647411129227270587517243108789934931103395155247064256062779045185084688027112050205388297429076762503052623980293204644932945232032971473014955860976901827878425909881979400316029750935113619628932665687702)],
      .solve (.binary 1) [(5209,1423),(67,263176227945692284534939545612824271129682439600515833218025086811456380354643142263021595898745052283454844643625393483776287749006911316501)],
      .power 5227 0,
      .solve (.binary 2) [(5227,3049)],
      .solve (.binary 0) [(5227,4890),(83,4133426151906472719652560680334303840396388002510489838749636001460106566917283168830468515563026202623052136801870683156)],
      .solve (.binary 1) [(5227,3757),(523,824890501735780727236731969)],
      .power 5231 0,
      .solve (.binary 4) [(5231,4795)]] (by decide +kernel)
  have b5233 : Scope 5233 5241 :=
    certify 5233 [
      .power 5233 0,
      .solve (.binary 1) [(5233,436)],
      .solve (.binary 0) [(5233,309),(349,105697130418316700782856156141478475090)],
      .solve (.binary 2) [(5233,5134)],
      .power 5237 0,
      .solve (.binary 1) [(5237,2182)],
      .solve (.binary 0) [(5237,1950),(31,251278653509486173767373315434965736007698917159823884923460368906044864040701048546962543701929769390700345154376975420331411832424964504484898124164433921228976837988076835177672930450274008228581160824696256989473245691001224768625834440609566936493)],
      .solve (.binary 3) [(5237,170)]] (by decide +kernel)
  have b5241 : Scope 5241 5249 :=
    certify 5241 [
      .solve (.binary 0) [(5237,1956),(1747,3476418998)],
      .solve (.binary 1) [(5237,2142),(2621,2382892)],
      .solve (.binary 0) [(5237,703),(107,490906510638903875008225274179750059806998592186973709710109293451261797486713865877403043911195728)],
      .solve (.binary 2) [(5237,479),(23,6474239786425658813139083352182336702995545735014852149754606475477306779446662899146451245059417361624144039930152776080243944695526053618999195340927324437776079112881458427104804498649572980984861549588016421270663995126395642955790628807790989704174338207858628670503381838494103919090997257784721508175491)],
      .solve (.binary 0) [(5237,3273),(1049,1134321400549850)],
      .solve (.binary 1) [(5237,5149),(61,469850145855230015910933574190887956507919614611152702095959873252735535988339010986655713655616906226556063461614505264915291349666769796275699112183384)],
      .solve (.binary 0) [(5237,4907),(53,114344812564448147243751167831097970163936925329813447774401469601539823653539726318586986153993511797316949072964943531466932950378545412068136811328940774383922641846656)],
      .solve (.binary 7) [(5237,4801)]] (by decide +kernel)
  have b5249 : Scope 5249 5251 :=
    certify 5249 [
      .solve (.binary 0) [(5237,4199),(181,228556333235903012559832708706742571831735310464360309080467315687)],
      .solve (.binary 1) [(5237,4539),(181,23534637085572622468717367781888145825611969300311378902972912870)]] (by decide +kernel)
  exact (append (append (append (append (append b5001 b5009) (append b5017 b5025)) (append (append b5033 b5041) (append b5049 b5057))) (append (append (append b5065 b5073) (append b5081 b5089)) (append (append b5097 b5105) (append b5113 b5121)))) (append (append (append (append b5129 b5137) (append b5145 b5153)) (append (append b5161 b5169) (append b5177 b5185))) (append (append (append b5193 b5201) (append b5209 b5217)) (append (append b5225 b5233) (append b5241 b5249)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block5251 : Scope 5251 5501 := by
  have b5251 : Scope 5251 5259 :=
    certify 5251 [
      .solve (.binary 0) [(5237,4705),(89,6614472894212591181181638857574300828570065904673684057164132785561666982528478064887708441832629063087355895028734)],
      .solve (.binary 2) [(5237,2953),(101,131232839638177430262060706714693974225792683686441309251595303194282353976709797180162288151102718260287)],
      .solve (.binary 0) [(5237,1382),(103,1015145845296502779328908276362488346011100869751345359884214449505303504358653424839492752134734848750)],
      .solve (.binary 1) [(5237,3182),(71,29229602418436683893085695702480803313477552723337195920911469460867228091818132967814175641184937531788541157841733390456376371935256178)],
      .solve (.binary 0) [(5237,3375),(1051,37367483817458)],
      .solve (.binary 3) [(5237,3068),(73,142316601720796517895834768466156572823170444000620578787142031554916000067065839695598562653045384960735876210337566612240367518139024)],
      .solve (.binary 0) [(5237,1189),(751,62502904217332998292)],
      .solve (.binary 1) [(5237,3601),(239,4429966183712300006042507529878211573351541599564884)]] (by decide +kernel)
  have b5259 : Scope 5259 5267 :=
    certify 5259 [
      .solve (.binary 0) [(5237,1071),(1753,1086385042)],
      .solve (.binary 2) [(5237,374),(263,1130967047399483270992191823518551334970660705876)],
      .power 5261 0,
      .solve (.binary 1) [(5261,2192)],
      .solve (.binary 0) [(5261,2157),(277,21500887945986881146849924371978554033924696222)],
      .solve (.binary 4) [(5261,4227)],
      .solve (.one 149) [(5261,3657),(47,11723430728889353454451054988450914104807296103010241193970892966073478295229280756511249629237415645778513665728480621296322263231471628288540624576761841306786623049648443693656619735139)],
      .solve (.binary 1) [(5261,3361),(2633,6006270)]] (by decide +kernel)
  have b5267 : Scope 5267 5275 :=
    certify 5267 [
      .solve (.binary 0) [(5261,4803),(229,1635116374754498227802273396308757232320364117914775587)],
      .solve (.binary 2) [(5261,1034),(439,46632164001904388503534061195974)],
      .solve (.binary 0) [(5261,5095),(479,183843845422734825211213197959)],
      .solve (.binary 1) [(5261,4545),(17,1129975547725138656799693651068832081795739223830365873254822889131601738894982181347706457677608210196419392198536080196005994901441750651869417951223350871521704518256889542220962773612020996227743130014341283629194456955609555129453985500188823100695482136624296343655966900328212442457973145186681789827979680309670729638750677283427740792260643831408135803188132581729097080030)],
      .solve (.binary 0) [(5261,4791),(251,16746533751667121649653638416013428083894740441757)],
      .solve (.binary 3) [(5261,3734),(659,19534435883993605423737)],
      .power 5273 0,
      .solve (.binary 1) [(5273,2197)]] (by decide +kernel)
  have b5275 : Scope 5275 5283 :=
    certify 5275 [
      .solve (.binary 0) [(5273,1682),(211,12694833812427913997924324436643318928905517430916297135398)],
      .solve (.binary 2) [(5273,1358)],
      .solve (.binary 0) [(5273,3944),(1759,1350507434)],
      .solve (.binary 1) [(5273,2916),(29,18673527383942565764031569471054513482326632451585145237371523912616986590969288178332642040459373674995842983538908318063361944386040423045171941226268381703996951475232659668606799883963252570183877836794789560318852134987009985930178436283914377484851589237759841)],
      .power 5279 0,
      .solve (.binary 5) [(5279,4839)],
      .power 5281 0,
      .solve (.binary 1) [(5281,440)]] (by decide +kernel)
  have b5283 : Scope 5283 5291 :=
    certify 5283 [
      .solve (.binary 0) [(5281,979),(587,1301200463219808256815134)],
      .solve (.binary 2) [(5281,4566)],
      .solve (.binary 0) [(5281,4129),(151,16568792673266159391466726485965558776369496554903303790667204168053996904607)],
      .solve (.binary 1) [(5281,2566),(881,378981104279543766)],
      .solve (.binary 0) [(5281,5218),(311,1636925490291238459301615501300532133920982)],
      .solve (.binary 3) [(5281,365)],
      .solve (.binary 0) [(5281,435),(43,537414787187579407876260665318302850919461312655876436404950683645049801205279835956037770389842784503541196512365614672800512294090531136376961118529740229992114646534617700880106859072006619117154854)],
      .solve (.binary 1) [(5281,789),(23,20127774673124)]] (by decide +kernel)
  have b5291 : Scope 5291 5299 :=
    certify 5291 [
      .solve (.binary 0) [(5281,1499),(37,67728717692929468064503500153914689270629313488501516135275059492844920019735570284145649618531036633628589623996296630178334612349150553661091306845732142395681758416824580098822043207593329515886419566688266764327699846521)],
      .solve (.binary 2) [(5281,65),(37,35865761645381371813955160096192472595324304267480656947430629971609698010323309193849490202521716494775432252551255184575038308011549361779331251506975632185717182266692715669013091795993241424020989642429222483356950253782)],
      .solve (.binary 0) [(5281,4491),(79,875705403490000159618456096337370857539683320237968531795001894567966177481654984170310606961704459607846249670257197915339119)],
      .solve (.binary 1) [(5281,5034),(2647,1931129)],
      .solve (.binary 0) [(5281,4374),(353,49680089306094632938125186452645715302)],
      .solve (.binary 4) [(5281,4334)],
      .power 5297 0,
      .solve (.binary 1) [(5297,2207)]] (by decide +kernel)
  have b5299 : Scope 5299 5307 :=
    certify 5299 [
      .solve (.binary 0) [(5297,4135),(757,126256341730580362784)],
      .solve (.binary 2) [(5297,4109)],
      .solve (.binary 0) [(5297,267),(31,984115173599565607748335021637178946263133107982790905250765187784943914887768379804643950916391870231802966682862994228531381481838414890798438805113283516348226675017473030771214704073042293318941103032491938177947500916898232350899100092188998561663162)],
      .solve (.binary 1) [(5297,2926),(241,13387556564645617045662502737693478981589432296902472)],
      .power 5303 0,
      .solve (.binary 3) [(5303,4861)],
      .solve (.binary 0) [(5303,3894),(1061,863986978471157)],
      .solve (.binary 1) [(5303,2771),(379,786577884229808727750150140874518493)]] (by decide +kernel)
  have b5307 : Scope 5307 5315 :=
    certify 5307 [
      .solve (.binary 0) [(5303,4664),(61,64175057374061320981180500765964336526022534472648206414411865532842202559032096425882405196281905430164587911645995226385844527219785984889911192742806916)],
      .solve (.binary 2) [(5303,71),(1327,376583751004)],
      .power 5309 0,
      .solve (.binary 1) [(5309,2212)],
      .solve (.binary 0) [(5309,2137),(113,2479144589022343498532310698293260709319579851724934207579051282376770737787030768809931577787633)],
      .solve (.binary 6) [(5309,1745)],
      .solve (.binary 0) [(5309,3679),(23,267825056636897063578189052184318605126552856494122212442708967148557564569274484457623491327541014503283729223225704924207189587296817016822201087011002822133040206569154385168560542362545576022514751546312030837880835613931146436328262210070107173130241460749730034085731337770748033087337741353214530088917303500)],
      .solve (.binary 1) [(5309,4827),(2657,6263530)]] (by decide +kernel)
  have b5315 : Scope 5315 5323 :=
    certify 5315 [
      .solve (.binary 0) [(5309,1852),(1063,780428056128511)],
      .solve (.binary 2) [(5309,527),(443,16320503580761211537320648930438)],
      .solve (.binary 0) [(5309,3309),(409,7021964920189757427023691281034263)],
      .solve (.binary 1) [(5309,4994),(2659,5714410)],
      .solve (.binary 0) [(5309,1066),(197,649475982699865862042206500357619428625467106524371634376987)],
      .solve (.binary 3) [(5309,169),(197,33483741105428019301150465504885042811762873843988738596507909)],
      .solve (.binary 0) [(5309,3146),(313,828490405591809611243107353995979162487681)],
      .solve (.binary 1) [(5309,3432),(887,17286581904058360)]] (by decide +kernel)
  have b5323 : Scope 5323 5331 :=
    certify 5323 [
      .power 5323 0,
      .solve (.binary 2) [(5323,3105)],
      .solve (.binary 0) [(5323,4244),(71,5976197877965789628704657098446405928341141277154600484601289497189574849857567950833035344214673719462288534521657761764668510594573515028)],
      .solve (.binary 1) [(5323,3531),(2663,1534985)],
      .solve (.binary 0) [(5323,1516),(761,105303035367867028228)],
      .solve (.binary 4) [(5323,5256)],
      .power 73 1,
      .solve (.binary 1) [(5323,597),(41,60636848371398776066917438363613761222253626928013405762931718631108787328049848021520207277484913353758311561045232286785714865293015553583391693894476572860130713440673471834882898132029828773682964147583042)]] (by decide +kernel)
  have b5331 : Scope 5331 5339 :=
    certify 5331 [
      .solve (.binary 0) [(5323,80),(1777,3554808519)],
      .solve (.binary 2) [(5323,3598),(43,18156942452837504280390806646838534407160901193025604520755986766788753166500008539649907374296380266477061180669527361214606694805717888322311579908634695444042949576023202481336228693874201285637070578)],
      .power 5333 0,
      .solve (.binary 1) [(5333,2222)],
      .solve (.binary 0) [(5333,1504),(97,772206835620062315761086103342408642695911723030615091890999934915143229668151860778212075276497270744644206)],
      .solve (.binary 3) [(5333,2449)],
      .solve (.binary 0) [(5333,3055),(593,2189916058777791700165895)],
      .solve (.binary 1) [(5333,933),(157,338323847059734514336706874918570534694975474462650359368855874078121202128)]] (by decide +kernel)
  have b5339 : Scope 5339 5347 :=
    certify 5339 [
      .solve (.binary 0) [(5333,3744),(281,11457001823672262346465877838795050545317384927)],
      .solve (.binary 2) [(5333,425),(89,588688087584920615125165858322878361937370350776428164698848010550524240806634069060893342744763922591166083257608855)],
      .solve (.binary 0) [(5333,2260),(109,2522336546018600870133781827204388669415935329687256334736505284301409952034434023015960751932204916)],
      .solve (.binary 1) [(5333,915),(2671,5760171)],
      .solve (.binary 0) [(5333,2148),(137,182178196444074582744974959496589836910367321395702022649224535289252654296097433495)],
      .solve (.binary 5) [(5333,147)],
      .solve (.binary 0) [(5333,21),(1069,548524624426546)],
      .solve (.binary 1) [(5333,1760),(1069,475413774156594)]] (by decide +kernel)
  have b5347 : Scope 5347 5355 :=
    certify 5347 [
      .power 5347 0,
      .solve (.binary 2) [(5347,3119)],
      .solve (.binary 0) [(5347,323),(1783,5333424627)],
      .solve (.binary 1) [(5347,1460),(107,212868934898282588750061776654490980689762038566207586706148890201116129278693059410889662417663286887)],
      .power 5351 0,
      .solve (.binary 3) [(5351,4905)],
      .solve (.binary 0) [(5351,4368),(101,5200843359699569726485069978042144151945035827120842264315211890097697472662984587170126896328462951973245)],
      .solve (.binary 1) [(5351,4389),(2677,4243041)]] (by decide +kernel)
  have b5355 : Scope 5355 5363 :=
    certify 5355 [
      .solve (.binary 0) [(5351,2516),(17,2630517923351045531139357806131328806731301707109185401180131179872115319809227050935470343927112769946992297952048242734650885667935357379334008345848141052473640501461916739638572880269557386966971177116141036735513602218954850727977902833103978982323742388921919882267661590866609814040491995329322041025928769508749830623439943495967681649390568224013819547845776091149591756307995748)],
      .solve (.binary 2) [(5351,3277),(103,349995071499035798109340400696767083241004901611662748885635360121549496937976053130865806599771288144099)],
      .solve (.binary 0) [(5351,1654),(487,258695735423470605188954468148)],
      .solve (.binary 1) [(5351,1860),(47,4845200133168718857184830270897546574890463128588116545848293140748454397149202984388375194830795658269268425966017421397724093595066160013057512398826329171582706524628499420965514254690316)],
      .solve (.binary 0) [(5351,539),(233,1261012669468834747584074086650121332595949810027798291)],
      .solve (.binary 4) [(5351,622)],
      .solve (.binary 0) [(5351,980),(1787,1179271803)],
      .solve (.binary 1) [(5351,5159),(383,1227324232698736623547065068949276607)]] (by decide +kernel)
  have b5363 : Scope 5363 5371 :=
    certify 5363 [
      .solve (.binary 0) [(5351,2218),(173,1508173917528267716438099256650383629225337144601187141032116797796266)],
      .solve (.binary 2) [(5351,5283),(149,128752607684671904714707341237995557684017039122401847534776787864678333978976)],
      .solve (.binary 0) [(5351,1398),(37,86097713484361838795983494649129243033009375854363088342551238631413270501492941300011842297336667144872313775595946354815691264456148482518253294527779519682007030007493557953074743384916823094811696901911121918492358582315282)],
      .solve (.binary 1) [(5351,836),(2683,6715415)],
      .solve (.binary 0) [(5351,2573),(1789,555464663)],
      .solve (.binary 3) [(5351,3276),(61,6049685387315762294188790760837034766380913482046573393635995679392124186147307047060923904767737476550240614712033963208256801382038461181567075126053978326)],
      .solve (.binary 0) [(5351,4441),(59,26186922996058764199858049908083266310956989699989718422151876736734549412957082405672347280836392353018751530925190780101429813393108416737171209738386817843944)],
      .solve (.binary 1) [(5351,3731),(179,21337958662902611517414996029295917441029229570234275456977132965781)]] (by decide +kernel)
  have b5371 : Scope 5371 5379 :=
    certify 5371 [
      .solve (.binary 0) [(5351,3470),(131,211274781923308288637663158956928986550678579229224235900121740424492587822375527967714)],
      .solve (.binary 2) [(5351,3788),(79,705643414132242128620551922428653437005476819447755035451195726675899567401617097824741295531316900338437703521172641374751669342)],
      .solve (.binary 0) [(5351,3667),(199,108410855114614817373155103331328283184637025300703569445723853)],
      .solve (.binary 1) [(5351,3436),(2687,6001654)],
      .solve (.binary 0) [(5351,3801),(43,851725664151286564425605111567613360474209301022786568357905636441671108421127154250936241039224098130916239219133142653680010721373313618261065996851303886515504747652364519016729195245175870087560830709)],
      .solve (.binary 8) [(5351,1535)],
      .solve (.binary 0) [(5351,3912),(283,26027602025315931928005253400048193024574217843)],
      .solve (.binary 1) [(5351,5245),(2689,5013610)]] (by decide +kernel)
  have b5379 : Scope 5379 5387 :=
    certify 5379 [
      .solve (.binary 0) [(5351,4740),(163,867943931018029306293979992150600847884371104323819026088057361394993421)],
      .solve (.binary 2) [(5351,5236),(269,3377596256957863288484313338804515624590515792512)],
      .power 5381 0,
      .solve (.binary 1) [(5381,2242)],
      .solve (.binary 0) [(5381,3605),(769,108952758924427105422)],
      .solve (.binary 3) [(5381,1696)],
      .solve (.binary 0) [(5381,4305),(359,37910004756070499683572126494591952526)],
      .solve (.binary 1) [(5381,3101),(2693,2231265)]] (by decide +kernel)
  have b5387 : Scope 5387 5395 :=
    certify 5387 [
      .power 5387 0,
      .solve (.binary 2) [(5387,4938)],
      .solve (.binary 0) [(5387,3579),(317,3274444483953358379715654222014008290668550)],
      .solve (.binary 1) [(5387,3179),(11,420509507684992837296363265868093064489282944889009192843338536030328752247306863236297653881600415773130163736935715448384609400200971798537750626771753213534396247304143111175330913496068129463696534003223775351942464354974165673814424580123660280449831519394810788134197625400494372990502544438307720771347777063786023412120630689554546345788135625221207597072011273618813517650845417940504374146055059996982864097682147106408595669223752740681584466313517420761076184885674206750229387932352695550436332160)],
      .solve (.binary 0) [(5387,793),(599,2955741061263790972953309)],
      .solve (.binary 4) [(5387,587)],
      .power 5393 0,
      .solve (.binary 1) [(5393,2247)]] (by decide +kernel)
  have b5395 : Scope 5395 5403 :=
    certify 5395 [
      .solve (.binary 0) [(5393,5367),(83,18541972960314961298586551970954524101900914187293331310478778637880414747938035083996072845192513436562356310455628450034269)],
      .solve (.binary 2) [(5393,4008)],
      .solve (.binary 0) [(5393,3786),(257,292645939380741060925424153517838718863996229417283)],
      .solve (.binary 1) [(5393,1759),(2699,3940660)],
      .power 5399 0,
      .solve (.binary 3) [(5399,4949)],
      .solve (.binary 0) [(5399,4019),(491,1961025928607663121912783957)],
      .solve (.binary 1) [(5399,1420),(73,463469826459520615696441016262090674573412680937354317106859930428730394329932397070523156038094219394111225529546206830686308362728608671)]] (by decide +kernel)
  have b5403 : Scope 5403 5411 :=
    certify 5403 [
      .solve (.binary 0) [(5399,910),(1801,1907852096)],
      .solve (.binary 2) [(5399,3106),(193,5635280547401416692353638732399299072706996275753538903037897004)],
      .solve (.binary 0) [(5399,404),(47,373084837874075271344331197782197232983439903930236073072679967390271382371938810758201915057138578093407632964915545286772350018159710930134656998635373353899874255175017620763424406172815637)],
      .solve (.binary 1) [(5399,1518),(53,17023312660157346817207942613190371778304844918682620138656885850052312616059104327761368021382668288502919422437344971711169932870605710978318195621709505943311525487324196381)],
      .power 5407 0,
      .solve (.binary 5) [(5407,3154)],
      .solve (.binary 0) [(5407,300),(601,4918165507830327987970404)],
      .solve (.binary 1) [(5407,2063),(541,539274835654931178044168002)]] (by decide +kernel)
  have b5411 : Scope 5411 5419 :=
    certify 5411 [
      .solve (.binary 0) [(5407,3799),(773,153873129346117016964)],
      .solve (.binary 2) [(5407,4003),(11,189758286905076947478511991584974189563027782879521613454830206563573479914325991574890569413748989449818900309672544025710449589640873130073417588690180628278372378033517987792540970451327777711590278573898132258398993703408649937053666019629955745891299554990394104083237484819713225981022735964170044832283387233843303818703290853941529166234029701174801974140062836724267355236868053844040264004274101267765060473002703148557301209433764297838665908297786221799665982035867455048226787288707585127340752780566)],
      .power 5413 0,
      .solve (.binary 1) [(5413,451)],
      .solve (.binary 0) [(5413,2351),(19,9588080500219871169)],
      .solve (.binary 3) [(5413,1023)],
      .power 5417 0,
      .solve (.binary 1) [(5417,2257)]] (by decide +kernel)
  have b5419 : Scope 5419 5427 :=
    certify 5419 [
      .power 5419 0,
      .solve (.binary 2) [(5419,3161)],
      .solve (.binary 0) [(5419,1562),(139,152536776575463895629283131352474837140414847443561272218747999962785045799852695344)],
      .solve (.binary 1) [(5419,884),(2711,4407776)],
      .solve (.binary 0) [(5419,38),(29,170451053983036154638218474413482520652384406442071741822169413443655113664275029265711952600871566213361007924180343310870432772126982546448392537097767006066507151639063533576702813037318949858615356563302036076524600376215383428730004583169771861630419998926644585890844)],
      .solve (.binary 4) [(5419,2683)],
      .solve (.binary 0) [(5419,1281),(31,502405901619656240351532503921939253844217784743220705138929913801626033787328975471270407419630990968282713491550993588891319686156098817504129981653485795163525937485754054739134822974231712914629099369159765784673698207181992449779078931517181691572565356534)],
      .solve (.binary 1) [(5419,2009),(2713,215133)]] (by decide +kernel)
  have b5427 : Scope 5427 5435 :=
    certify 5427 [
      .solve (.binary 0) [(5419,4604),(67,4451328203582721678255633940214338067006228580561434793134197343990246424501031350785723725495527316658148167090881596939246261394044199309529162823)],
      .solve (.binary 2) [(5419,3961),(59,6320414822729846878390220438053892071778515642620421699236039724145179887722549641575622888576189244208155944406077797014380359582487553336027019688480649034078952)],
      .solve (.binary 0) [(5419,2842),(89,12868515037382650639402748411758655957371852559910665516842111957110833758604587097614862044180264651398719652457065421)],
      .solve (.binary 1) [(5419,2390),(181,11695396560457345431087326901041309676065774339385220273133047504329)],
      .power 5431 0,
      .solve (.binary 3) [(5431,3168)],
      .solve (.binary 0) [(5431,5180),(1811,1213595058)],
      .solve (.binary 1) [(5431,5054),(19,167081175444687131759121223419670661314880907479901593823601949867927880020000465619085692520269379342973882340257759073817582370887004173754594908558158689583049073619805329484306619101667023646381137828539256216052416856897811512821689997978908699680942802075034142952883533472997933884056060175564161983874687904501759112433405882555057847571902012151235664014978)]] (by decide +kernel)
  have b5435 : Scope 5435 5443 :=
    certify 5435 [
      .solve (.binary 0) [(5431,1268),(1087,1374293269508812)],
      .solve (.binary 2) [(5431,669),(151,2317495067275965905299876739730040383238387203341649380597751117241383275220075)],
      .power 5437 0,
      .solve (.binary 1) [(5437,453)],
      .solve (.binary 0) [(5437,1117),(37,126934521280098384797216875235027739608350210108499642327874729898951053617374184190739175251627591789142073548696261128062471285229337359819758574640078821144761192873222073045691981471718131309585765312749629255334866686687734961)],
      .solve (.binary 6) [(5437,3416)],
      .power 5441 0,
      .solve (.binary 1) [(5441,2267)]] (by decide +kernel)
  have b5443 : Scope 5443 5451 :=
    certify 5443 [
      .power 5443 0,
      .solve (.binary 2) [(5443,3175)],
      .solve (.binary 0) [(5443,4477),(11,13252815215659083443159705102015918659497237514)],
      .solve (.binary 1) [(5443,432),(389,282135642089883038448610896294709718)],
      .solve (.binary 0) [(5443,4464),(419,3362694578841552898404135062983629)],
      .solve (.binary 3) [(5443,1890)],
      .power 5449 0,
      .solve (.binary 1) [(5449,454)]] (by decide +kernel)
  have b5451 : Scope 5451 5459 :=
    certify 5451 [
      .solve (.binary 0) [(5449,3502),(79,50280552293266037164844817374622090001527505134767486248621092217296720139131454397157338268180744272262528338702832280256548014882)],
      .solve (.binary 2) [(5449,847)],
      .solve (.binary 0) [(5449,2903),(41,29299051638861115971634474949749521633897760884817755129941077106734834407646691221600772043921983298834658784446376318204773458248054129102948036515494103694250959943929761803393848557873553112789910801991393988227)],
      .solve (.binary 1) [(5449,3894),(101,1508074583405620686769059526572074861038337805161051233998473980956218561781281424560687907897185168901731310)],
      .solve (.binary 0) [(5449,5247),(1091,1541480367764002)],
      .solve (.binary 4) [(5449,3853)],
      .solve (.binary 0) [(5449,2435),(107,15972648398626647988949257018661227675490310969955039036573915182089358053333189208384754124076418073129)],
      .solve (.binary 1) [(5449,2561),(2729,5628894)]] (by decide +kernel)
  have b5459 : Scope 5459 5467 :=
    certify 5459 [
      .solve (.binary 0) [(5449,3354),(103,7445403644572209002696709859144895954494078191760320952949674028908161884791727792275781804632455509456516)],
      .solve (.binary 2) [(5449,357),(103,4169542873688234676351978204391513748812194885308631211909345449429463925116368230241924975178022835270740)],
      .solve (.binary 0) [(5449,3932),(127,1757987650052970674536683743355764123608807110819322951622962737641337180883704036100536771)],
      .solve (.binary 1) [(5449,1263),(2731,1405997)],
      .solve (.binary 0) [(5449,4163),(607,419293136024333103484685)],
      .solve (.binary 3) [(5449,1900),(683,8950248050996451233259)],
      .solve (.binary 0) [(5449,2130),(1093,437625555404027)],
      .solve (.binary 1) [(5449,4252),(911,547956257903427122)]] (by decide +kernel)
  have b5467 : Scope 5467 5475 :=
    certify 5467 [
      .solve (.binary 0) [(5449,2921),(71,20561099270307961202355398220942821500466706035194916527045967148912140775088624154301591673352444620788966250585841463274200755248772067857181)],
      .solve (.binary 2) [(5449,3337),(1367,2242298409159)],
      .solve (.binary 0) [(5449,3283),(1823,5849651801)],
      .solve (.binary 1) [(5449,3201),(547,2185029975251078353428415360)],
      .power 5471 0,
      .solve (.binary 5) [(5471,5015)],
      .solve (.binary 0) [(5471,4581),(421,12563038944376451507607393341713472)],
      .solve (.binary 1) [(5471,1174),(23,1160093795059488813506227124437246551556819245908019731292526990019788636922642517562158157585738456674466384380505894464545932205004016492628696843575037154494506089894769491747842320992819436832133065759690252330305017977516298640391644228343840781024648038624191138798831721900194356822194912552128394939007167615493295813)]] (by decide +kernel)
  have b5475 : Scope 5475 5483 :=
    certify 5475 [
      .solve (.binary 0) [(5471,5140),(73,6151508605735455444698217124933203498883477401532157299781959076599512506560920906572398252869250548321839902483067836116381910996216082852)],
      .solve (.binary 2) [(5471,4092),(37,465766)],
      .power 5477 0,
      .solve (.binary 1) [(5477,2282)],
      .power 5479 0,
      .solve (.binary 3) [(5479,3196)],
      .solve (.binary 0) [(5479,3623),(29,1970875620390455540727555595506157024461563388273394791179255127495634702174421274559560619402858462552460776041510117066393626829381957746394080804520490456782493396831086428217476013628899105463922821049538695375977415443757904476447349746365589077678454522349679175700739344)],
      .solve (.binary 1) [(5479,4085),(2741,1127064)]] (by decide +kernel)
  have b5483 : Scope 5483 5491 :=
    certify 5483 [
      .power 5483 0,
      .solve (.binary 2) [(5483,5026)],
      .solve (.binary 0) [(5483,4201),(1097,858829634319229)],
      .solve (.binary 1) [(5483,148),(211,1053809476666289866591378668665444338394317579849849640722072)],
      .solve (.binary 0) [(5483,490),(59,364617700309301282963050699927668345916170537990477124058093066969123348113885447639510408200007301400945146541911315197680197912039931378543075314100314055921299457)],
      .solve (.binary 4) [(5483,2006)],
      .solve (.binary 0) [(5483,4024),(499,403434207603463546313425523830)],
      .solve (.binary 1) [(5483,3924),(61,45988886583183606362901022675581768898433712628195689672536341186194157468667404939790417175385498287246413310578411949095404970862264057468243586190174160546934)]] (by decide +kernel)
  have b5491 : Scope 5491 5499 :=
    certify 5491 [
      .solve (.binary 0) [(5483,4733),(19,3247027716729475604084797722348671577767262271522407303517846993149437798874945426738691782525064991558743310017783526346430065294737862249713708580483583635929685861587176329566640442062147124142782463653565723023440658427635375745101225293132853337090409434387228549435686770148655176581382700558909619786488141123041456652373047513363009347831373103679196066929598980)],
      .solve (.binary 2) [(5483,1793),(1373,634089012698)],
      .solve (.binary 0) [(5483,1604),(1831,4951650580)],
      .solve (.binary 1) [(5483,2577),(67,153168383428830908454617726548800407710896696757515374830371215151283418989868551742664896998758616485726810551047566624906468022101016824665407260259)],
      .solve (.binary 0) [(5483,2270),(157,15242976075514163153315521479828982274009227055012152740113205888018346754542)],
      .solve (.binary 3) [(5483,4827),(229,430966136506872142352347899350390535329040249055182628209)],
      .solve (.binary 0) [(5483,5284),(239,4100861770475132734537286235739588513400302742885421028)],
      .solve (.binary 1) [(5483,3235),(2749,2887475)]] (by decide +kernel)
  have b5499 : Scope 5499 5501 :=
    certify 5499 [
      .solve (.binary 0) [(5483,3701),(47,2086999122009739967434675722877454128030936430904270401046977368652341760041908619625941025159229253280386110233803465330227645862724732675950630996166080676360770089869221218760795527146882116851)],
      .solve (.binary 2) [(5483,2920),(47,4168726788640743105266049562389617041613336931161379889533843440792259057401413220251179725462083493489018690785284363140651951581485645371894592586381048038443220971625939088297740343599127939412)]] (by decide +kernel)
  exact (append (append (append (append (append b5251 b5259) (append b5267 b5275)) (append (append b5283 b5291) (append b5299 b5307))) (append (append (append b5315 b5323) (append b5331 b5339)) (append (append b5347 b5355) (append b5363 b5371)))) (append (append (append (append b5379 b5387) (append b5395 b5403)) (append (append b5411 b5419) (append b5427 b5435))) (append (append (append b5443 b5451) (append b5459 b5467)) (append (append b5475 b5483) (append b5491 b5499)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block5501 : Scope 5501 5751 := by
  have b5501 : Scope 5501 5509 :=
    certify 5501 [
      .power 5501 0,
      .solve (.binary 1) [(5501,2292)],
      .power 5503 0,
      .solve (.binary 7) [(5503,3210)],
      .solve (.binary 0) [(5503,141),(367,175343417131181825566970025798005794027)],
      .solve (.binary 1) [(5503,4587),(2753,1131641)],
      .power 5507 0,
      .solve (.binary 2) [(5507,5048)]] (by decide +kernel)
  have b5509 : Scope 5509 5517 :=
    certify 5509 [
      .solve (.binary 0) [(5507,5369),(787,77660148247983248457)],
      .solve (.binary 1) [(5507,4637),(29,12445870965146598732735724244387111845284795392395409766091542569519106040376175769645315105126848935038512351311248169477814352272634089201891165557459443352553723698114591418894581445826997071706016998231863402632856557133998722410427983886130533090353722259359355928786812857)],
      .solve (.binary 0) [(5507,1517),(167,1267611642756732430565814725646336712685265265629764576192836871903860372)],
      .solve (.binary 3) [(5507,3162)],
      .solve (.binary 0) [(5507,440),(149,82070110408624768161846587260138220344623237234336780974393733881001888488135081)],
      .solve (.binary 1) [(5507,2420),(919,455337954030436758)],
      .solve (.binary 0) [(5507,3203),(1103,1562967278327976)],
      .solve (.binary 2) [(5507,362),(197,6298262825334246834816005419446677484296062351668568503282946175)]] (by decide +kernel)
  have b5517 : Scope 5517 5525 :=
    certify 5517 [
      .solve (.binary 0) [(5507,4216),(613,8150354526237253666526420)],
      .solve (.binary 1) [(5507,2860),(89,1472525792134786166023085925402665348633247303630738204684684834577054481820093290411763086462540317207914680809631844981)],
      .power 5519 0,
      .solve (.binary 4) [(5519,5059)],
      .power 5521 0,
      .solve (.binary 1) [(5521,460)],
      .solve (.binary 0) [(5521,4119),(263,488712355386464597703463705991304433473549420297712)],
      .solve (.binary 2) [(5521,591)]] (by decide +kernel)
  have b5525 : Scope 5525 5533 :=
    certify 5525 [
      .solve (.binary 0) [(5521,2599),(17,707904956561161999346489078453272320398978748167295659209486369732719046555598602743859692949970238402717361728980152382382626628149698247004435049958562565997487463371282219221101412259843056615113677940157749832672061246890953552684857750210908893360790370498634895883056081988171055744561346533431268543893421588980324348756724267704136865878280573571484938194379824094303828837234001525820057036)],
      .solve (.binary 1) [(5521,2271),(307,70721323722389904673812806053457288124163801)],
      .power 5527 0,
      .solve (.binary 3) [(5527,3224)],
      .solve (.binary 0) [(5527,2603),(97,158028847030590781675303815903958033288185041523411822964462040728082272312332719978192053537432527221821414859893)],
      .solve (.binary 1) [(5527,3436),(79,3454055331450449509584991802256647921844063396214462098813764895372888682284010331851839840099477621627988836191726130426237138898935)],
      .power 5531 0,
      .solve (.binary 2) [(5531,5070)]] (by decide +kernel)
  have b5533 : Scope 5533 5541 :=
    certify 5533 [
      .solve (.binary 0) [(5531,2429),(503,110873139850189519763088229867)],
      .solve (.binary 1) [(5531,838),(2767,3785188)],
      .solve (.binary 0) [(5531,4705),(41,30457849572053135558639366362386884996386779057933264635855781662217025678162264259085823700920413461274171665861341566160403297052874802966159195035657926789646358749061410069498839018848579970409353529608411746514400)],
      .solve (.binary 5) [(5531,3092)],
      .solve (.binary 0) [(5531,1640),(113,38451856745428730752685940273109633554869633473957211629359558635782004065356998533661610926593544915)],
      .solve (.binary 1) [(5531,3810),(71,1858888657513855963714934594142388450675190308811880703827171613024983547113362080368811198315933439534462803392209936477052208031878621353608614)],
      .solve (.binary 0) [(5531,4551),(191,671772752045991798851111763407351378288207462358214531896287189972)],
      .solve (.binary 2) [(5531,2607),(277,3384115501478047109000609837372134502527465417613)]] (by decide +kernel)
  have b5541 : Scope 5541 5549 :=
    certify 5541 [
      .solve (.binary 0) [(5531,1434),(1847,4238349874)],
      .solve (.binary 1) [(5531,1294),(163,1130030253155634937951075499270022896540343824537514284115920692775013607735)],
      .solve (.binary 0) [(5531,213),(241,4334535556150873851421496657079482100255434788110901754)],
      .solve (.binary 3) [(5531,4068),(241,898801046208305572038421836203561009762233490297626111)],
      .solve (.binary 0) [(5531,2820),(1109,338403555665473)],
      .solve (.binary 1) [(5531,4967),(59,8800545402630182179677394544415544107132783266758520364586526208197168823521392873041526779979105986128078587501036575969120632043228763815665652534567926921151951198)],
      .solve (.binary 0) [(5531,4448),(43,47692)],
      .solve (.binary 2) [(5531,2575),(73,3852234796669773670228173243256971662324777091401942532614826961742581020290126284705532875764265125907654112630989104029347135208719451076368)]] (by decide +kernel)
  have b5549 : Scope 5549 5557 :=
    certify 5549 [
      .solve (.binary 0) [(5531,838),(179,5545877542934578640574731128429609862929619022742870948044990726684499)],
      .solve (.binary 1) [(5531,1671),(37,13653621113978582690437778027857757827439191345613171497693570605293170937425033462095869628978691227422193802384734394646538182665755973999295761422962027129447040104426910063324024848346644528158240674494397690231768401832445147832273)],
      .solve (.binary 0) [(5531,2133),(61,289593181956127335961137430767670149309593761509078826851234881122376611878904604898455133362183418130781956647149486804364961159217824762573088735028786773757827)],
      .solve (.binary 4) [(5531,2752),(347,42176471701440712008295463440215150083021)],
      .solve (.binary 0) [(5531,4323),(617,4929360813599447026099244)],
      .solve (.binary 1) [(5531,5),(2777,4625897)],
      .solve (.binary 0) [(5531,4103),(101,145469889853139025412568294337507506741181838880191554544337241758165962893751163141739631246167575358556589461)],
      .solve (.binary 2) [(5531,2265),(463,16298835728841633167485887342055)]] (by decide +kernel)
  have b5557 : Scope 5557 5565 :=
    certify 5557 [
      .power 5557 0,
      .solve (.binary 1) [(5557,463)],
      .solve (.binary 0) [(5557,4508),(109,31957140554741958675024255572350486648592924158040020259458129429547136512801500036972499901406477359557)],
      .solve (.binary 3) [(5557,2057)],
      .solve (.binary 0) [(5557,3973),(83,273719253693449503684205906845512249724275852450373065853688441033338294154786390550841417308508168907591775140095876678899205429)],
      .solve (.binary 1) [(5557,1506),(103,239521145499845396401237320639501791324318569258316931335358484601429635682815493781102996155978386024742206)],
      .power 5563 0,
      .solve (.binary 2) [(5563,3245)]] (by decide +kernel)
  have b5565 : Scope 5565 5573 :=
    certify 5565 [
      .solve (.binary 0) [(5563,570),(53,9292725635989566181053378532221124257207525499139403886490674546880708239905074389584482890040770525491859702984882599812965491633268097826500825592840241250252876810399747652383919)],
      .solve (.binary 1) [(5563,863),(23,333711023927164914216799084601187740911354526308385185973911508625558986250537639180166665851742464763200457621356867331445385395341107744008835106727435647943407571332866366417465942183613540087484283341183260554403881395989575570414499440964420368548170227421769017974568604339098835029577566401111223938808553214883683425480640)],
      .solve (.binary 0) [(5563,5236),(293,62189956179599775012372471716918523025848912764)],
      .solve (.binary 6) [(5563,4702)],
      .power 5569 0,
      .solve (.binary 1) [(5569,464)],
      .solve (.binary 0) [(5569,391),(619,3859466082138048791005399)],
      .solve (.binary 2) [(5569,1179)]] (by decide +kernel)
  have b5573 : Scope 5573 5581 :=
    certify 5573 [
      .power 5573 0,
      .solve (.binary 1) [(5573,2322)],
      .solve (.binary 0) [(5573,1556),(223,3488825153089091832765146700682928934806392430429940602221)],
      .solve (.binary 3) [(5573,170)],
      .solve (.binary 0) [(5573,1835),(13,4085420365754610076524173293462380891)],
      .solve (.binary 1) [(5573,1391),(2789,2366121)],
      .solve (.binary 0) [(5573,2867),(797,19618048325826133916)],
      .solve (.binary 2) [(5573,679),(31,26968975643335906600014592686157030216500045838086678734542850412005152324977937872373853206389882775759922817696574368926319295794926470558943742830792283347568608951367842595245152488254554527193541298371402317811594941942362949887816098521675260837425369469994980978)]] (by decide +kernel)
  have b5581 : Scope 5581 5589 :=
    certify 5581 [
      .power 5581 0,
      .solve (.binary 1) [(5581,465)],
      .solve (.binary 0) [(5581,890),(1861,3772900633)],
      .solve (.binary 4) [(5581,83)],
      .solve (.binary 0) [(5581,2452),(1117,1405834537676234)],
      .solve (.binary 1) [(5581,2352),(1117,531793092877048)],
      .solve (.binary 0) [(5581,3821),(151,396776775481313406973366553477707937177967043695553084334658352271008093907286635)],
      .solve (.binary 2) [(5581,4226),(127,170509285947539925889760451953762565002143455845627957858267984141045595446984485737882213805)]] (by decide +kernel)
  have b5589 : Scope 5589 5597 :=
    certify 5589 [
      .solve (.one 41) [(5581,4594),(127,289547811785655487546575673319851935495884383430607770010661091999190530859848228385702254922)],
      .solve (.binary 1) [(5581,5357),(43,208684772916702590471712327973683369995041758153897148820244884629220503685082935942224177711562281222797579636082474832631180089625107409594949908533331209354884090751617982062830006193394770960292937963886471928)],
      .power 5591 0,
      .solve (.binary 3) [(5591,5125)],
      .solve (.binary 0) [(5591,198),(47,4264160481789204513415832039223563388052662210596616346936974549603170412682552401577316281355468454877086228772960095990260138006220636389496239898685577456036816307927139652114252203460538815795461)],
      .solve (.binary 1) [(5591,2805),(2797,7818468)],
      .solve (.binary 0) [(5591,847),(373,139008667147028828367995685867678717971)],
      .solve (.binary 2) [(5591,1303),(1399,1340968369543)]] (by decide +kernel)
  have b5597 : Scope 5597 5605 :=
    certify 5597 [
      .solve (.binary 0) [(5591,1281),(193,1831853904019627804077193593960212458133962334131535661132568195775)],
      .solve (.binary 1) [(5591,2555),(311,688672921095881085045825581618299481735882357)],
      .solve (.binary 0) [(5591,4825),(509,216514250207920267247719157889)],
      .solve (.binary 5) [(5591,1222)],
      .solve (.binary 0) [(5591,3139),(1867,556614014)],
      .solve (.binary 1) [(5591,1109),(2801,6446197)],
      .solve (.binary 0) [(5591,7),(431,2722683392539558448506662283076842)],
      .solve (.binary 2) [(5591,1251),(467,15954202495790798150784083339657)]] (by decide +kernel)
  have b5605 : Scope 5605 5613 :=
    certify 5605 [
      .solve (.binary 0) [(5591,3006),(59,778848268113836714571170896116339027026645660196843953202228906200849648863078207178785826939675198964909416248734962638601203445788268362513435207389188975233803142391)],
      .solve (.binary 1) [(5591,352),(2803,4828853)],
      .solve (.binary 0) [(5591,833),(89,276671234944435934082782033317323010876786395828859200450109313608944648534242257644118787695102815610825080197480104074623)],
      .solve (.binary 3) [(5591,2314),(701,51640240757995077714365)],
      .solve (.binary 0) [(5591,924),(79,191009259829209857880050046664792630077976705810659754064400079697865262293948067258145834167553550542828253171359460527007557936572191)],
      .solve (.binary 1) [(5591,1872),(79,101769192306698081894079006329631467273906960627240724162822098963707808141196352289106373284915537080456604006389889259300979353963415)],
      .solve (.binary 0) [(5591,3901),(181,6329593308615944141953595159283348722240162083564953796949016303029092)],
      .solve (.binary 2) [(5591,1865),(61,82410392359074363572599190368565122096286863616226441631766514721924790246291041470832815831065798606962000293567193822823704958884738632230640617632922349313411043)]] (by decide +kernel)
  have b5613 : Scope 5613 5621 :=
    certify 5613 [
      .solve (.binary 0) [(5591,3512),(1871,1341697055)],
      .solve (.binary 1) [(5591,3980),(401,392536377455845355801644047194316194)],
      .solve (.binary 0) [(5591,4562),(1123,1228075800478283)],
      .solve (.binary 4) [(5591,1672),(1123,711062950959916)],
      .solve (.binary 0) [(5591,4566),(137,3603477436496735829846468338629438413390063948643982848266092922202559165616363953001396)],
      .solve (.binary 1) [(5591,1744),(53,2635)],
      .solve (.binary 0) [(5591,4688),(1873,4397150317)],
      .solve (.binary 2) [(5591,3938),(281,7302124235385489334873254436295173278064103041168)]] (by decide +kernel)
  have b5621 : Scope 5621 5629 :=
    certify 5621 [
      .solve (.binary 0) [(5591,5200),(73,20626914227873607532731074154614634508983875033940973709606890373702185225724049031240616455311944272679217683148352385720670343536657868042904)],
      .solve (.binary 1) [(5591,2234),(937,421112738662561185)],
      .power 5623 0,
      .solve (.binary 3) [(5623,3280)],
      .solve (.binary 0) [(5623,4346),(5,1615646)],
      .solve (.binary 1) [(5623,111),(97,4757213222679508702527222851218285787231719768051250560212357351753400402732441319805781377203705277166983935971566)],
      .solve (.binary 0) [(5623,1764),(331,3045741672940211654300508923861442101819409)],
      .solve (.binary 2) [(5623,2652),(67,607794065485340760040656442588447179733631213988245886451364552666402922842131836039995434807164502211334197205335198943448994702247403272650462300470569)]] (by decide +kernel)
  have b5629 : Scope 5629 5637 :=
    certify 5629 [
      .solve (.binary 0) [(5623,1050),(433,18658855037404542372040080872688576)],
      .solve (.binary 1) [(5623,3360),(563,2490877354141785565564414857)],
      .solve (.binary 0) [(5623,96),(1877,1490689643)],
      .solve (.binary 9) [(5623,214)],
      .solve (.binary 0) [(5623,4164),(131,9781177838976197876741255938380721352941439354023960560486104204556448050688239664319309189)],
      .solve (.binary 1) [(5623,860),(313,270105088817301910264955397630081165216260998)],
      .solve (.binary 0) [(5623,3391),(23,4018044854216289209882529008630385026922861656646193491310947109398834612386653622869241574671694117341529206405408095457417683527580571218113309146433331986125163208190300886088462838269174839387086889618887168063058279981528277690489745353917163487032436480471680440868839978927980696849076398173569482603812196006085827110245890254)],
      .solve (.binary 2) [(5623,1126),(1409,3067657458558)]] (by decide +kernel)
  have b5637 : Scope 5637 5645 :=
    certify 5637 [
      .solve (.binary 0) [(5623,3562),(1879,449547842)],
      .solve (.binary 1) [(5623,1603),(2819,6510445)],
      .power 5639 0,
      .solve (.binary 3) [(5639,5169)],
      .power 5641 0,
      .solve (.binary 1) [(5641,470)],
      .solve (.binary 0) [(5641,2822),(11,1257044305893449581203773704335883866054306030552098762623034130610398478378403702104528854075225042581346517863554851233936024616161879409673181454777073375888031469482507514196279828165629054855112964131944800491400826515910467274902591638646248143296176757285657751303041124250294001316322653360458910212556192330716549669627393295833181920636215989218313069542895984499176217183474541614713045430451905055619034858322625443439861199317945140426696999375906722780023346261921968375394749099751212563031838024920540694591933921590578)],
      .solve (.binary 2) [(5641,4993)]] (by decide +kernel)
  have b5645 : Scope 5645 5653 :=
    certify 5645 [
      .solve (.binary 0) [(5641,3197),(1129,868928374911960)],
      .solve (.binary 1) [(5641,5230),(941,249846039159230151)],
      .power 5647 0,
      .solve (.binary 4) [(5647,3294)],
      .solve (.binary 0) [(5647,2502),(269,853815538350158840421825053146344308621560122654020)],
      .solve (.binary 1) [(5647,3090),(113,1633977413092621861732571448588585978268489511484147622172168871467596225680234597757828947176847547417)],
      .power 5651 0,
      .solve (.binary 2) [(5651,5180)]] (by decide +kernel)
  have b5653 : Scope 5653 5661 :=
    certify 5653 [
      .power 5653 0,
      .solve (.binary 1) [(5653,471)],
      .solve (.binary 0) [(5653,3027),(29,202895111672670760037219257498562466684914573846520954303237670143191019207416328277298161475529867980259127520450455215463614707939497675105283556811756304707248090089988542022030180655768532200104568099209332828897443153170621186662535208570963020739479146855165350899989796855803224)],
      .solve (.binary 3) [(5653,5022)],
      .power 5657 0,
      .solve (.binary 1) [(5657,2357)],
      .power 5659 0,
      .solve (.binary 2) [(5659,3301)]] (by decide +kernel)
  have b5661 : Scope 5661 5669 :=
    certify 5661 [
      .solve (.binary 0) [(5659,2958),(37,8881494348900604695820359546512000679142456163166655152388410253935345375155713539401164867290746444172342865220547101345120611372932479131549488696205042523615209267680501077339696155066357089602637882661396369129128065618899001196369509)],
      .solve (.binary 1) [(5659,3225),(37,518015412390478757661535330592580696782356398852870010112819069660053816638342944170029568231593278225789803916599624789099960770637222387743466425154648110193239338985516593530135497636057447141446574141125934374593644922191418589197874227)],
      .solve (.binary 0) [(5659,5484),(809,210657440471924257872)],
      .solve (.binary 5) [(5659,3931)],
      .solve (.binary 0) [(5659,5112),(103,409532363255493267780045439012281195428416321469142601667962619033992027164159776464564103314052654149489306162)],
      .solve (.binary 1) [(5659,2289),(2833,2933541)],
      .solve (.binary 0) [(5659,1130),(1889,610956169)],
      .solve (.binary 2) [(5659,2839),(109,4221640793255983842786104991984661340091453865005282612129224155674143414004673638867715114415599694794989)]] (by decide +kernel)
  have b5669 : Scope 5669 5677 :=
    certify 5669 [
      .power 5669 0,
      .solve (.binary 1) [(5669,2362)],
      .solve (.binary 0) [(5669,310),(107,189342698237449594288166180719835442319318853164541565076065582148170876578855331645362621149849402816095320)],
      .solve (.binary 3) [(5669,4756)],
      .solve (.binary 0) [(5669,3326),(61,7297000119956047949029348058873983017761657853758544619816543516917834605465528981471514196892262788861704422603461861971079109183314550434969086939798428438218088562)],
      .solve (.binary 1) [(5669,2013),(2837,2044684)],
      .solve (.binary 0) [(5669,1010),(227,9097186065063620418261290098315780734624490173020489046541)],
      .solve (.binary 2) [(5669,1948),(43,157880464950131344821373961728490153569748842131330887939956267466236775042557948758360391862100933266079024413951880653923440855977307780127912637341681360996122423831431261788681253937236351450036330733918164264843)]] (by decide +kernel)
  have b5677 : Scope 5677 5685 :=
    certify 5677 [
      .solve (.binary 0) [(5669,2570),(811,225014757861874863379)],
      .solve (.binary 1) [(5669,2959),(167,102721320598066523994104578359877732319047098844785842900354046654728195996)],
      .solve (.binary 0) [(5669,1878),(631,1047063322226694360079016)],
      .solve (.binary 4) [(5669,1990)],
      .solve (.binary 0) [(5669,2721),(23,2028929500574710983423613896409867386775789614967488743632510598352964034530023467144677991202331223722739044935937668540241288736636387971723805615390807535673830725597609100860685010417461601574805765200261130436300558743155373030551754194908290559371441090098063744095020416864384684289807304523075686108286810251153493693672423978744)],
      .solve (.binary 1) [(5669,1482),(947,321466268691226723)],
      .power 5683 0,
      .solve (.binary 2) [(5683,3315)]] (by decide +kernel)
  have b5685 : Scope 5685 5693 :=
    certify 5685 [
      .solve (.binary 0) [(5683,2774),(379,397572334779441093239750607466279831619)],
      .solve (.binary 1) [(5683,3123),(2843,6780654)],
      .solve (.binary 0) [(5683,3529),(47,17490716975433356676468016203762139148583547652291833372343845315333709619819317137124397991545896233718501422693267003597539002667408772365333227293811989808887794393818418374125693726125045215263781870)],
      .solve (.binary 3) [(5683,2342)],
      .power 5689 0,
      .solve (.binary 1) [(5689,474)],
      .solve (.binary 0) [(5689,1527),(271,6831448002557638665178086585493433982728512255509)],
      .solve (.binary 2) [(5689,4711)]] (by decide +kernel)
  have b5693 : Scope 5693 5701 :=
    certify 5693 [
      .power 5693 0,
      .solve (.binary 1) [(5693,2372)],
      .solve (.binary 0) [(5693,5218),(67,151148808539532165923946738855912831727767004363594389282268323574462003166445503124385255780872722470039650982113009480600711116050735987874343401240892856)],
      .solve (.binary 6) [(5693,2918)],
      .solve (.binary 0) [(5693,2906),(211,57217382083689755203226853520048695937902254843195992911528246)],
      .solve (.binary 1) [(5693,4795),(37,16499426036685070985466406818912887223658762613396665633222811183964470618469808867890160818042881767669675677446419575311806805668837017448644184963990427848954515819099654580524895274887756015333897123678248646566096599076456938021869828812)],
      .solve (.binary 0) [(5693,4197),(139,7000022342481214044954888146130071697971597460765451793123488109592312328870538526872944)],
      .solve (.binary 2) [(5693,381),(139,6179784002497376271337498583248564655473148549750450798119133414533871150083040980639889)]] (by decide +kernel)
  have b5701 : Scope 5701 5709 :=
    certify 5701 [
      .power 5701 0,
      .solve (.binary 1) [(5701,475)],
      .solve (.binary 0) [(5701,3970),(1901,5241267870)],
      .solve (.binary 3) [(5701,5650)],
      .solve (.binary 0) [(5701,5018),(163,214948517331088229696356831545089797067279265272084889852578907533335901491557)],
      .solve (.binary 1) [(5701,373),(317,819593515096522801385623412496538717501686194)],
      .solve (.binary 0) [(5701,832),(439,6806786920803990916374220372137702)],
      .solve (.binary 2) [(5701,3725),(1427,794299420267)]] (by decide +kernel)
  have b5709 : Scope 5709 5717 :=
    certify 5709 [
      .solve (.binary 0) [(5701,3729),(173,59666048612357548867365796417047659629695277015468730186857491407367089808)],
      .solve (.binary 1) [(5701,4706),(571,3156423772096826701939896657)],
      .power 5711 0,
      .solve (.binary 4) [(5711,5235)],
      .solve (.binary 0) [(5711,5525),(197,737048501236835417664411426338092756265706735857154020001754851011)],
      .solve (.binary 1) [(5711,146),(2857,6326472)],
      .solve (.binary 0) [(5711,2974),(127,38505815902590790950526812154957383752584609185991938819937116419250991274102174929970016577996)],
      .solve (.binary 2) [(5711,1614),(1429,1775615611770)]] (by decide +kernel)
  have b5717 : Scope 5717 5725 :=
    certify 5717 [
      .power 5717 0,
      .solve (.binary 1) [(5717,2382)],
      .solve (.binary 0) [(5717,599),(43,16479293936822420142815896088029044151746460532842057709747805902469506683010465284122116258924601586285529121108143319181839576063027788725053062713169526396071214682745993779018589806018121253504015685547581374459918)],
      .solve (.binary 3) [(5717,4391)],
      .solve (.binary 0) [(5717,2311),(1907,1165111536)],
      .solve (.binary 1) [(5717,922),(2861,3028275)],
      .solve (.binary 0) [(5717,900),(97,307633121733274896093255824458058839805239520579506646497086743073853532279170536805341800314813725443214484597141522)],
      .solve (.binary 2) [(5717,3393),(53,1311095876100074272720442228554322615115364214700450352256367082092461837514555970752475449574026637329959021518833608428049325968083264755062307513046404657620459071490078866804159584241)]] (by decide +kernel)
  have b5725 : Scope 5725 5733 :=
    certify 5725 [
      .solve (.binary 0) [(5717,4894),(229,68060435908716964939227403671641596861041803202153291187590)],
      .solve (.binary 1) [(5717,1447),(409,3648178892048466682080070148919045448)],
      .solve (.binary 0) [(5717,510),(83,754260775477669452352197796903493555340214539012242510170221159711360193029848425307398661997054918979683856326851806141818054144418)],
      .solve (.binary 5) [(5717,416)],
      .solve (.binary 0) [(5717,2151),(337,8366906536954521764741308476368926751198477)],
      .solve (.binary 1) [(5717,2407),(191,49152630854528575772601170990380037982627874885066949074642592561457)],
      .solve (.binary 0) [(5717,2127),(521,147578170107005690477223609778)],
      .solve (.binary 2) [(5717,2247),(1433,263952317337)]] (by decide +kernel)
  have b5733 : Scope 5733 5741 :=
    certify 5733 [
      .solve (.one 281) [(5717,2851),(1433,2901926548058)],
      .solve (.binary 1) [(5717,2444),(61,97705651054227491078115920781215758462032162939984350138785297504596922129036757478634069299497451115486984313308541912496361152951968655596086735972432172640314502920)],
      .solve (.binary 0) [(5717,714),(37,229902921878996502244271630624239556444784034404974837613051038064889400784323673904183099020892111638926480910770708201990630746641790806215198359800958948645709481226966561782009934229574189271714249998467926489961215508409067838603232380274)],
      .solve (.binary 3) [(5717,2036),(239,673561994800109492723849839625491934303830982936351841865)],
      .power 5737 0,
      .solve (.binary 1) [(5737,478)],
      .solve (.binary 0) [(5737,3623),(1913,889002721)],
      .solve (.binary 2) [(5737,4151)]] (by decide +kernel)
  have b5741 : Scope 5741 5749 :=
    certify 5741 [
      .power 5741 0,
      .solve (.binary 1) [(5741,2392)],
      .power 5743 0,
      .solve (.binary 4) [(5743,3350)],
      .solve (.binary 0) [(5743,4765),(383,343360360959319128239638849782814555651)],
      .solve (.binary 1) [(5743,4869),(17,22922211234624180489940772691582859477056308974517331298559909744562381401877293092414321090584726461887597922103397565946471626511972214289328956880816281763129411981254005060218387552469965753789966132815279739404285538592900180522979526957248171496338270129367286275026633151603572443802796171614445067804485712704688296790779077248695064366011621013296451757381242915401210275381847069118586171067960066777889646)],
      .solve (.one 127) [(5743,485),(13,1637319284394400665249151849369466466097076755972597819815170269948026068209389677923541417639940754994469468593792558959050130369732071154561991897887488541298875822749282294814899051595992798501112849509187837793352162414664235094441212191482893477951647175973378855718481477597527602917798989196480404880974091973141563759274243141607485632304774980625912568043425700793307407369416447069378878159926777739960981534348117516035525291314929968670847902655673789193841057573618433643330318201)],
      .solve (.binary 2) [(5743,202),(479,72655591916098561157556011307004)]] (by decide +kernel)
  have b5749 : Scope 5749 5751 :=
    certify 5749 [
      .power 5749 0,
      .solve (.binary 1) [(5749,479)]] (by decide +kernel)
  exact (append (append (append (append (append b5501 b5509) (append b5517 b5525)) (append (append b5533 b5541) (append b5549 b5557))) (append (append (append b5565 b5573) (append b5581 b5589)) (append (append b5597 b5605) (append b5613 b5621)))) (append (append (append (append b5629 b5637) (append b5645 b5653)) (append (append b5661 b5669) (append b5677 b5685))) (append (append (append b5693 b5701) (append b5709 b5717)) (append (append b5725 b5733) (append b5741 b5749)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem block5751 : Scope 5751 6001 := by
  have b5751 : Scope 5751 5759 :=
    certify 5751 [
      .solve (.binary 0) [(5749,1191),(71,476241804506270990214546825946663996134558207577714880287272585367811500947342617888469626736229616287248996604635605161417037894390866493692421862550)],
      .solve (.binary 3) [(5749,3159)],
      .solve (.binary 0) [(5749,5373),(523,767639720201708796892108064263)],
      .solve (.binary 1) [(5749,1756),(137,43487559429444533176741160290627256910596101430745091167683917918073701446799906305801582)],
      .solve (.binary 0) [(5749,2903),(1151,331862165036311)],
      .solve (.binary 2) [(5749,4780),(1439,1741318663406)],
      .solve (.binary 0) [(5749,1712),(101,611033436722433563992691994384291592300392596082780122394108311195775612638368383559713372847856077704415898230519)],
      .solve (.binary 1) [(5749,3827),(2879,2000352)]] (by decide +kernel)
  have b5759 : Scope 5759 5767 :=
    certify 5759 [
      .solve (.binary 0) [(5749,1770),(443,14180723509567317036709474346798354)],
      .solve (.binary 7) [(5749,4829)],
      .solve (.binary 0) [(5749,4168),(823,222928061269586809880)],
      .solve (.binary 1) [(5749,2649),(67,1258463316768429553174499071337720765214041446440369766307429035594699355951837090280710874586983304604624187652193670951567909408617654770679480044772167922)],
      .solve (.binary 0) [(5749,3805),(113,252487280112824588643888563934674189843669284043991425094418246042847775915602721691784920227777642976809)],
      .solve (.binary 2) [(5749,4494),(131,616766334011410479679985660435509758019043431341459010464186611580254706920693141512892467071)],
      .solve (.binary 0) [(5749,5649),(1153,745739764038951)],
      .solve (.binary 1) [(5749,3441),(31,207794690)]] (by decide +kernel)
  have b5767 : Scope 5767 5775 :=
    certify 5767 [
      .solve (.binary 0) [(5749,5270),(79,3065371175813396716361294591747067782528535311051127921726653197376126091222229756033334008226402838549904856244094427515314469479233230611)],
      .solve (.binary 3) [(5749,2874),(103,16771090354760114928471428310148008987111069746624677437140354197358216715818064848567510912440024074175614684011)],
      .solve (.binary 0) [(5749,904),(641,14110060235532881463946639)],
      .solve (.binary 1) [(5749,5174),(577,1812738714993916607969294644)],
      .solve (.binary 0) [(5749,1686),(199,1506688630343142264446676591726528775535474543607964461154880840115)],
      .solve (.binary 2) [(5749,4536),(37,20931790169234583556857695149520741590562594390594789406763945016519944155673547918465544754626468556961589696927561048082841318109990563658458564851021272762180441908917855431440066005595422266720544884909386673695184628484726891063377730638092)],
      .solve (.binary 0) [(5749,882),(251,10724487788840695852672417661360818559547378723593583448)],
      .solve (.binary 1) [(5749,4366),(2887,6945762)]] (by decide +kernel)
  have b5775 : Scope 5775 5783 :=
    certify 5775 [
      .solve (.binary 0) [(5749,4138),(2887,3278071),(11,3917717744056860342846017178954550835662973364921596760362202392168291642259403544870585928325891827500105043099867219866875915472290232118506999205557759196653798310538188469698315784304316729279828566247896397744793410126368263715972903464599926666877196097398576418322443761698850823893691246985472878349992150481169580755349621053049512621816017608028669370223251979664386981932969571248207496091828496939220600368577527638587852038234984473886031025584928806760080010534106942159060347732654567878563022759291534359414753188831712873004269535)],
      .solve (.binary 4) [(5749,2451),(2887,5242894)],
      .solve (.binary 0) [(5749,5623),(109,427880998723924533387421018235417785259579119155258734597592652407538073850322416583238608261863502700338978)],
      .solve (.binary 1) [(5749,4018),(107,29064378882908154376912807906005024137639049465692617770187899344037670073160959852276018316741494246707394968)],
      .power 5779 0,
      .solve (.binary 2) [(5779,3371)],
      .solve (.binary 0) [(5779,5610),(47,21795224610239312801969764345576891619683006246122193872028413441606294896920760970121074670088022638968649511386090954223608516778483809373561399869482992242557236317858891808694368821237101177958970139790)],
      .solve (.binary 1) [(5779,5114),(59,112563795951143688643695373011886863764171737738025503204356062543575653869040361582541756438557327066063072968351370551372689906437775454325449674104847679316986600513805002)]] (by decide +kernel)
  have b5783 : Scope 5783 5791 :=
    certify 5783 [
      .power 5783 0,
      .solve (.binary 3) [(5783,5301)],
      .solve (.binary 0) [(5783,3130),(89,1499456161891231654752963911409721178695548411192011769504055763014246361752344404207753180163435202800556045573805734970502544)],
      .solve (.binary 1) [(5783,3923),(263,3365028963404171017661590737930598701538227797774771)],
      .solve (.binary 0) [(5783,1065),(643,8146460760151725329660777)],
      .solve (.binary 2) [(5783,377),(1447,3224541458686)],
      .solve (.binary 0) [(5783,3938),(827,249649113621268589924)],
      .solve (.binary 1) [(5783,5757),(193,293946644050364532243484971491040653275777755215205792113510156337222)]] (by decide +kernel)
  have b5791 : Scope 5791 5799 :=
    certify 5791 [
      .power 5791 0,
      .solve (.binary 5) [(5791,3378)],
      .solve (.binary 0) [(5791,2136),(1931,1620649470)],
      .solve (.binary 1) [(5791,3023),(2897,6575267)],
      .solve (.binary 0) [(5791,3129),(61,37084508728675313283611235080885683928891282487953832925770575841148489495088733410803366734310171420650356554661567559881618742541229833770512608951513209332021671553518)],
      .solve (.binary 2) [(5791,5786),(23,11815182694164305940272022478642116794476323501200921175316588975857093763052480132787594112509557288909238516745216425035175365363499327493210619618964414912936781307569245706368935495086849992223997835638763394142410044961281653555396177322321525320959113034893630616439210109314727663928297928815361344753283881000009829835611293629005471972)],
      .solve (.binary 0) [(5791,3449),(31,593589615875246629029937581914390786492213049818840107785796653894874014458875773923978285572494621579873305145204807152471053874069071706030387108332987747007605911855371467290102090733822533185086674439479426309656973798811992203130980783677473915838452185266571796639332662247)],
      .solve (.binary 1) [(5791,841),(223,731046348321207571173185327658951462748610182101661706742615)]] (by decide +kernel)
  have b5799 : Scope 5799 5807 :=
    certify 5799 [
      .solve (.binary 0) [(5791,5313),(1933,4455522391)],
      .solve (.binary 3) [(5791,4723),(29,24969671199634419570488787225771747491079968098947638890007194284517474244609487350120483525785496098399470499733897207834570920548520314761269188196257968571170819183981037841715972802608514556378555064706887486815655660710639419280080111833656088381564549880551743301144380029291044175703330)],
      .power 5801 0,
      .solve (.binary 1) [(5801,2417)],
      .solve (.binary 0) [(5801,2405),(829,8741756459687124483)],
      .solve (.binary 2) [(5801,238)],
      .solve (.binary 0) [(5801,5341),(43,2872224738550011675473948991077808288617411681598639359646065200549899447517266140899296719760826727229129592118354325516498693779383007157909733527540970196622843602022568019687198081026784503743566330506100203569477400)],
      .solve (.binary 1) [(5801,2152),(2903,4572505)]] (by decide +kernel)
  have b5807 : Scope 5807 5815 :=
    certify 5807 [
      .power 5807 0,
      .solve (.binary 4) [(5807,5323)],
      .solve (.binary 0) [(5807,505),(157,1750794210543465278342349120810749250675360509046116467776576070442268478534046807)],
      .solve (.binary 1) [(5807,268),(83,39127277727904102840770260714368728183273629211260080019788316024611384317926819446185772658012011255454651433647051409199207542977072)],
      .solve (.binary 0) [(5807,461),(149,1377377755092983896769416396051397305762923179162327042139084392870126719644564624177)],
      .solve (.binary 2) [(5807,4498),(1453,3746163537005)],
      .power 5813 0,
      .solve (.binary 1) [(5813,2422)]] (by decide +kernel)
  have b5815 : Scope 5815 5823 :=
    certify 5815 [
      .solve (.binary 0) [(5813,2650),(1163,1000493209075190)],
      .solve (.binary 3) [(5813,4023)],
      .solve (.binary 0) [(5813,5682),(277,1455235664824945447429824046821347101058602857271448)],
      .solve (.binary 1) [(5813,4345),(2909,7712619)],
      .solve (.binary 0) [(5813,3509),(23,535495512935732)],
      .solve (.binary 2) [(5813,3312),(97,84547836289695050609587882746421824025219069003698183088468570726457078087357146698663835830400370950510871233233750795)],
      .power 5821 0,
      .solve (.binary 1) [(5821,485)]] (by decide +kernel)
  have b5823 : Scope 5823 5831 :=
    certify 5823 [
      .solve (.binary 0) [(5821,3188),(647,16057486782528072014228446)],
      .solve (.binary 6) [(5821,1822)],
      .solve (.binary 0) [(5821,3016),(233,58188712005320456682885221484612231026943362845978551204600)],
      .solve (.binary 1) [(5821,1816),(971,669541591436510638)],
      .power 5827 0,
      .solve (.binary 2) [(5827,3399)],
      .solve (.binary 0) [(5827,3528),(67,380090071751106030959469934591844162761112228087778002355292857305341178071182750430130506414447880347036079240753023360424100171688440092616495364765226544502)],
      .solve (.binary 1) [(5827,2929),(53,416900605565354522122920601175866422754690154157959989770214302579222617403672606784977072550586332405058276690071380097676652423116788137530072034846085861136899538422920182714112606103678)]] (by decide +kernel)
  have b5831 : Scope 5831 5839 :=
    certify 5831 [
      .solve (.binary 0) [(5827,3106),(17,23604486183684365211602830053187735316988529840039036389366099786930851159636851774052119670684764653690224791232964145894594119660143733679145176928529330604306665274089782711771495068291740766238072874553201677077658990978351384946935491060759243928030103787370593457032587186655065952131213190602194787211779149404263977928294537791111818425291240456090698640721975602857146586787073735601177266449580525718804619463404)],
      .solve (.binary 3) [(5827,5683)],
      .solve (.binary 0) [(5827,4714),(307,134804244864102021005433159335842254834206145892)],
      .solve (.binary 1) [(5827,94),(2917,7705058)],
      .solve (.binary 0) [(5827,1495),(389,43669690925764248118443879617520704096)],
      .solve (.binary 2) [(5827,2164),(1459,2967304333084)],
      .solve (.binary 0) [(5827,2485),(449,10278618739550780740719584443808444)],
      .solve (.binary 1) [(5827,5251),(139,728944726343282303491202452919309049586341260896600273630910636731105751103841244887571190)]] (by decide +kernel)
  have b5839 : Scope 5839 5847 :=
    certify 5839 [
      .power 5839 0,
      .solve (.binary 4) [(5839,3406)],
      .solve (.binary 0) [(5839,2139),(59,6641263961117477626262580146517945218073977933641370782605448752283254679594772969682043297038285022126988491748674321989627084592872195533148845508688985861443852997483831624)],
      .solve (.binary 1) [(5839,5591),(127,3793417500537428640556431963605681894008529303414746545055579600262292683325344424924958845846666)],
      .power 5843 0,
      .solve (.binary 2) [(5843,5356)],
      .solve (.binary 0) [(5843,825),(167,412327384777570852029212947975184178796930712577226428591263262840237612975526)],
      .solve (.binary 1) [(5843,3066),(167,274652752216166688378044417899306487456374185657312083562960684982892669260663)]] (by decide +kernel)
  have b5847 : Scope 5847 5855 :=
    certify 5847 [
      .solve (.binary 0) [(5843,1164),(1949,1003799030)],
      .solve (.binary 3) [(5843,2105)],
      .power 5849 0,
      .solve (.binary 1) [(5849,2437)],
      .power 5851 0,
      .solve (.binary 2) [(5851,3413)],
      .solve (.binary 0) [(5851,2675),(1951,2224225485)],
      .solve (.binary 1) [(5851,407),(2927,6414028)]] (by decide +kernel)
  have b5855 : Scope 5855 5863 :=
    certify 5855 [
      .solve (.binary 0) [(5851,211),(1171,1041811308616503)],
      .solve (.binary 5) [(5851,3610)],
      .power 5857 0,
      .solve (.binary 1) [(5857,488)],
      .solve (.binary 0) [(5857,4138),(31,32078572157924786577159543489290202086683346941546176794288871510526984677453314110141563216532143396552438122013297445253801110003811156585366136449441284327016098749853489356246717082538712744150092399312103112769125820075700564661379232171638752453686999311401985998696914523747)],
      .solve (.binary 2) [(5857,3666)],
      .power 5861 0,
      .solve (.binary 1) [(5861,2442)]] (by decide +kernel)
  have b5863 : Scope 5863 5871 :=
    certify 5863 [
      .solve (.binary 0) [(5861,123),(11,193129308680652537203442279407176223583362973006224200191860384602254208454048243488534727019029543361699872945477977402543049725569561924638978273836213313276980661444162922159991339865625366547571947062821295867275672588547464917092426413384476123291754616663457128021855921146775438692192821058114694428008597807424780365721400398915550948807241006373151563432468254163644096124367512561808267078814743235375306285019661443006118715189698348300649989017936856166072680284317789454047823380292181475829141146166833170979144172884234290199209750196600761)],
      .solve (.binary 3) [(5861,3514)],
      .solve (.binary 0) [(5861,480),(23,91121798195998759358189155383212090928620098528678878215964125281281622473606261322567502363618746469715919987186996185811604249025070354914749990682404202648523671420516384987514619394162921524816148551314765581506980655425873313148290368855722103263199175023713898673508246207413612539786839005094609139268410356516019462759796241819360595675403)],
      .solve (.binary 1) [(5861,737),(419,3185296771149616324710577751417711470)],
      .power 5867 0,
      .solve (.binary 2) [(5867,5378)],
      .power 5869 0,
      .solve (.binary 1) [(5869,489)]] (by decide +kernel)
  have b5871 : Scope 5871 5879 :=
    certify 5871 [
      .solve (.binary 0) [(5869,854),(103,3036075568657349796455577931397416511779634346355742655021190586758914403333695125096774339111672558050802898163029)],
      .solve (.binary 4) [(5869,889)],
      .solve (.binary 0) [(5869,329),(839,18580635302147936210)],
      .solve (.binary 1) [(5869,5105),(89,431151317934571071189736853911502905074146248650570219326901023773275550059460798327921575355479986598935724828272448956660327848)],
      .solve (.binary 0) [(5869,4027),(47,83160670190503469363102850914580528018026227122272318119105125798053398964435667168382056673081553441799324885108998224786732945196290125242607095347130931849852869719033100008217121140943108148080822653777512)],
      .solve (.binary 2) [(5869,1395),(113,28389768093218198882581908009576739950263620175278739269979289802895241676004301735508786980356001702331560)],
      .solve (.binary 0) [(5869,1877),(653,15294028231623247774708103)],
      .solve (.binary 1) [(5869,1508),(2939,5241446)]] (by decide +kernel)
  have b5879 : Scope 5879 5887 :=
    certify 5879 [
      .power 5879 0,
      .solve (.binary 3) [(5879,5389)],
      .power 5881 0,
      .solve (.binary 1) [(5881,490)],
      .solve (.binary 0) [(5881,5263),(53,211036280998918630994342179961550719521117944846664268942378965472155921039541630933284585493426774260632849515833030399573360972176032834775068881722149953480707987864501083447378585963777342)],
      .solve (.binary 2) [(5881,1905)],
      .solve (.binary 0) [(5881,1934),(107,1158683165229316947773522050009558471830912866346577181588479777594282056104892152851235907476149527915304648934)],
      .solve (.binary 1) [(5881,4437),(109,17010421040285462670581486858682545044677662286515673099464596155141681625041572189663859744127976721695990637)]] (by decide +kernel)
  have b5887 : Scope 5887 5895 :=
    certify 5887 [
      .solve (.binary 0) [(5881,3179),(29,12130436516)],
      .solve (.binary 8) [(5881,997)],
      .solve (.binary 0) [(5881,4272),(151,2480285934037866066392429033239777460976965013675839217425895381699281433889130646479)],
      .solve (.binary 1) [(5881,3668),(31,17472681336797806554639356434638789294639848754969988619654897700788574459321760268345940996686690377045180447131493205419357749014087660542555272503508476467557728459551981225379095578742883635406613254814065251072537349665929992268238707710591206271188413735616414914989935961488689)],
      .solve (.binary 0) [(5881,2986),(137,75307995344341390355150401840185439885436844965144982776247780436187926406539851087246437002)],
      .solve (.binary 2) [(5881,4959),(491,136385199726253259414832665537700)],
      .solve (.binary 0) [(5881,5630),(83,15155298906608189166991680983365487382987985714494737660281377437505343211740598521535788804165597064292069882798954104534389303593523500)],
      .solve (.binary 1) [(5881,5842),(421,707549910233032669751082720017494482)]] (by decide +kernel)
  have b5895 : Scope 5895 5903 :=
    certify 5895 [
      .solve (.binary 0) [(5881,3127),(131,114106780941618987288017815458934411825003058658983867173913444362575818251317322981057076480348)],
      .solve (.binary 3) [(5881,2198),(67,10292260520603100575793710452628246466772941239099307013288137682877389671868305481559277885485644667965008256061367371566845009206203718859205137915317154906179)],
      .power 5897 0,
      .solve (.binary 1) [(5897,2457)],
      .solve (.binary 0) [(5897,5654),(347,10731162723906626059853397746661560356835775)],
      .solve (.binary 2) [(5897,857)],
      .solve (.binary 0) [(5897,2968),(281,2516627837357259715502008858757891525746897701447643)],
      .solve (.binary 1) [(5897,5207),(227,3078255297605561236491354606494915348960035464582120365319388)]] (by decide +kernel)
  have b5903 : Scope 5903 5911 :=
    certify 5903 [
      .power 5903 0,
      .solve (.binary 4) [(5903,5411)],
      .solve (.binary 0) [(5903,3707),(1181,2054287360720055)],
      .solve (.binary 1) [(5903,4809),(2953,1737250)],
      .solve (.binary 0) [(5903,3781),(179,101435375628720283802388967055488868899500860861994035172970058196861628169)],
      .solve (.binary 2) [(5903,863),(211,86872995529061026690796960852607430378266929165777796957937072573)],
      .solve (.binary 0) [(5903,2851),(311,110240314405767403632091918517322560827860024495)],
      .solve (.binary 1) [(5903,192),(197,424786989546291530512353230815276594387934950108609171815222727020423)]] (by decide +kernel)
  have b5911 : Scope 5911 5919 :=
    certify 5911 [
      .solve (.binary 0) [(5903,1409),(257,15057282868083923798196185338788242938597775879545962856)],
      .solve (.binary 3) [(5903,905),(739,75309706240449459595482)],
      .solve (.binary 0) [(5903,4330),(73,5957105250352488900775287233677904704450910748096661575047091412175209796495525213306822672918059952289307146579438313247216220970580580945423175388472)],
      .solve (.binary 1) [(5903,2806),(2957,4901661)],
      .solve (.binary 0) [(5903,3518),(13,299383244333339731732923344094325905171)],
      .solve (.binary 2) [(5903,5461),(29,12509573261155280924166462962351574718564417220600458563449021145005466361583506531988948645831528360406066128678496429733561043808206114791462663809209539453684405194093857303633421352115902237564934345407712210949733259229713783807117216908931623908264774838743426905890049851933536052342663290661)],
      .solve (.binary 0) [(5903,2258),(97,13346953528790879459956682984349679554512930250626638145843008107353844828572945145251105774563104426933113875733051292938)],
      .solve (.binary 1) [(5903,2100),(269,246793116334695128465467977431458540913865065051776422)]] (by decide +kernel)
  have b5919 : Scope 5919 5927 :=
    certify 5919 [
      .solve (.binary 0) [(5903,4969),(1973,1100378337)],
      .solve (.binary 5) [(5903,3511)],
      .solve (.binary 0) [(5903,1786),(191,29889620361284949952289676998220180955788819332993767305723400080660073)],
      .solve (.binary 1) [(5903,1114),(47,3908551498953636617723996962220126967639961484993222850542089326216423653435598109400542240426989187228243123620981421586855977943985872090704584121367279588922306935961506505805860687654526060470698345909812531)],
      .power 5923 0,
      .solve (.binary 2) [(5923,3455)],
      .solve (.binary 0) [(5923,5177),(79,4782745377062852226702709886773362507690147219067522339874010651125636777780118675903921854201322797086233035145044998272931137963057872698228)],
      .solve (.binary 1) [(5923,690),(2963,4152354)]] (by decide +kernel)
  have b5927 : Scope 5927 5935 :=
    certify 5927 [
      .power 5927 0,
      .solve (.binary 3) [(5927,5433)],
      .solve (.binary 0) [(5927,2535),(11,541569667374967817981183360400837659016599521670412)],
      .solve (.binary 1) [(5927,1876),(593,5242317615441306284508600350)],
      .solve (.binary 0) [(5927,2618),(659,4520670030765123101226336)],
      .solve (.binary 2) [(5927,4258),(1483,4196839375475)],
      .solve (.binary 0) [(5927,1927),(349,3284262303875616094098216929867100178782082)],
      .solve (.binary 1) [(5927,3365),(43,2104894906041296137035651269446398010096415991652834208248603649225154607064810084842153871133075156952320713826145045173732234496146689901618231316808901176053421557149461917668225343818542474942858725685365977075081997768379)]] (by decide +kernel)
  have b5935 : Scope 5935 5943 :=
    certify 5935 [
      .solve (.binary 0) [(5927,1023),(1187,1105868678437150)],
      .solve (.binary 4) [(5927,1811)],
      .solve (.binary 0) [(5927,2844),(1979,7165354221)],
      .solve (.binary 1) [(5927,2938),(2969,3445799)],
      .power 5939 0,
      .solve (.binary 2) [(5939,5444)],
      .solve (.binary 0) [(5939,5325),(457,10522554507446691359010064784715007)],
      .solve (.binary 1) [(5939,5706),(2971,8611522)]] (by decide +kernel)
  have b5943 : Scope 5943 5951 :=
    certify 5943 [
      .solve (.binary 0) [(5939,4195),(283,1123065889528619737757071211167241704571350896410578)],
      .solve (.binary 3) [(5939,3136)],
      .solve (.binary 0) [(5939,1948),(41,69677617008057523482482491051564360271131742566099886977867325704879483592903060398471462570686365658463162366305356767038174042930740675312783538325531308246159353177449805729811224830227577652640712162964065879338645043453470425223)],
      .solve (.binary 1) [(5939,275),(991,575099399064374589)],
      .solve (.binary 0) [(5939,4853),(313,236652083472302688877413578298922390638804102415)],
      .solve (.binary 2) [(5939,4924),(1487,3718731985644)],
      .solve (.binary 0) [(5939,5625),(661,4214163785320689399975744)],
      .solve (.binary 1) [(5939,3756),(17,8028618607143971353817997150848580324210462047856060148352630627255287987474661145259759276371434056315648024332034353220746582075830108061892269744310971120404195873416839580626698488370761815537559299774792433524409144113774776830213456350231937137615686241129724681659820970941265227967304980550672471768699334228934400931415591893865755268286746286517560312346220206146323756872529902370906755576958904387795980144141682861615)]] (by decide +kernel)
  have b5951 : Scope 5951 5959 :=
    certify 5951 [
      .solve (.binary 0) [(5939,5506),(541,618097988150977406144280550123)],
      .solve (.binary 6) [(5939,995)],
      .power 5953 0,
      .solve (.binary 1) [(5953,496)],
      .solve (.binary 0) [(5953,42),(397,465630780982680590053803020846053881853)],
      .solve (.binary 2) [(5953,5375)],
      .solve (.binary 0) [(5953,3196),(37,866511974100375956739700585159333889114800318327620979023868033582406106879504374728695424903366031149119370938389186824289296914828577160783604305392522926618449087088463119587758210871296381387074666674793154711351907300937987391946122947055141957019)],
      .solve (.binary 1) [(5953,275),(331,1486411857614866207238571526517671778662708712)]] (by decide +kernel)
  have b5959 : Scope 5959 5967 :=
    certify 5959 [
      .solve (.binary 0) [(5953,3473),(101,1602810536915676156239306412387495913290092009689088737059541677081161069071733358889995863348387255997732321769060859)],
      .solve (.binary 3) [(5953,1317)],
      .solve (.binary 0) [(5953,4118),(1987,459075967)],
      .solve (.binary 1) [(5953,69),(271,100676684225159193158573015713140071528419514152523021)],
      .solve (.binary 0) [(5953,2782),(89,31063425906428858605241517141338280732246821382260809119273493617732538786814579516819589902746375751024466265400742273179344999181)],
      .solve (.binary 2) [(5953,3139),(71,50056296361925830583767589704252604943274066365721885262607427466111852158525313550627164430997428618612225519661162366580673214491156113980494568083879643)],
      .solve (.binary 0) [(5953,5028),(1193,313185526462298)],
      .solve (.binary 1) [(5953,2369),(157,237588060315212558826698367143106617526070494771803854035140262953365190156786103717)]] (by decide +kernel)
  have b5967 : Scope 5967 5975 :=
    certify 5967 [
      .solve (.binary 0) [(5953,4961),(17,90862504512462869751987623471088836346485905260260270020023558134541477153214182362971576719793453881812188919588863839745877157844175614839858430621911039029200312035264619098159167407802230666604758426038207574415993278493691383282344318876951658107938674670710613699650724911093141616990051733949359966511104024731754924181109571395948199442900477354608247000985174997279880364398465074529698640950857774101403193437242899778346)],
      .solve (.binary 4) [(5953,897)],
      .solve (.binary 0) [(5953,3417),(127,414445715326456069143498426066523957142153480966973101765094182208115035989456567283217337595260042)],
      .solve (.binary 1) [(5953,1811),(199,376700447861061253897091665055119618256591131611139174103260258730825)],
      .solve (.binary 0) [(5953,4818),(853,285874996516973017371)],
      .solve (.binary 2) [(5953,4),(1493,3008435424317)],
      .solve (.binary 0) [(5953,5600),(181,184065454815803123304312398622427435712340501911059699962573295579270543297)],
      .solve (.binary 1) [(5953,1214),(103,107833028817734245892647844362730990425677152379858921051028756551874540023725115046795808853098442281413103875700503)]] (by decide +kernel)
  have b5975 : Scope 5975 5983 :=
    certify 5975 [
      .solve (.binary 0) [(5953,1202),(239,263836394051390844826819122746344002349395707908072387266438)],
      .solve (.binary 3) [(5953,1612),(83,754733885549087820516185712971601271672801688581837935481835095609395451765071104406959906007299259759386754248741208181538938300002744731)],
      .solve (.binary 0) [(5953,1372),(139,61427617659659226681047378214006809938963173262444649624410416943813449733634390210683953231)],
      .solve (.binary 1) [(5953,2879),(61,8116854403694164385548238490770186145774522248798735960836189632671910255956082591985770308720120099765633726626838775942983892586241616197945928548866780638448305878038338240)],
      .solve (.binary 0) [(5953,1528),(1993,7064095562)],
      .solve (.binary 2) [(5953,4385),(1993,2339012390)],
      .power 5981 0,
      .solve (.binary 1) [(5981,2492)]] (by decide +kernel)
  have b5983 : Scope 5983 5991 :=
    certify 5983 [
      .solve (.binary 0) [(5981,2778),(193,38699800156773186639493897831144076600590868524990075540053092606236898)],
      .solve (.binary 5) [(5981,3783)],
      .solve (.two 43 [34,28,15,15,4,25,17,8,36,21,20,40,21,40,33,6,4,12,19,26,5,12,15,21,25,35,20,29,14,29,21,0,5,39,2,5,23,22,35,31,20,28,15,26,19,4,6,34,5,17,40,5,19,1,4,20,9,20,15,23,23,16,35,27,23,17,10,27,26,28,3,29,23,26,22,7,16,41,9,1,1,38,25,26,42,33,40,7,37,38,14,8,19,1,27,7,9,9,26,36,20,38,4,38,36,34,35,14,5,26,14,3,11,11,21,31,1,20,37,36,21,39,35,12,13,12,18,40,41,2,11,31,22,19,32,21,23,8,32] [2,21,10,21,23,1,33,40]) [(5981,148),(193,34222511879760702420308759832806046097312512648635098424022279939028717)],
      .solve (.binary 1) [(5981,2303),(73,364894064504399881807656457688609666393796154769860689022341932926495143092549803306691787401378186591943265340910436498716529826869946418340836907561786)],
      .power 5987 0,
      .solve (.binary 2) [(5987,5488)],
      .solve (.binary 0) [(5987,1485),(113,5972258219159444895342734279798956037349235658704652634832469231477602354534440207243116741536666754267533769)],
      .solve (.binary 1) [(5987,3050),(599,4415203470523538989513197279)]] (by decide +kernel)
  have b5991 : Scope 5991 5999 :=
    certify 5991 [
      .solve (.binary 0) [(5987,4668),(1997,29687075)],
      .solve (.binary 3) [(5987,1152)],
      .solve (.binary 0) [(5987,454),(461,26788971604390869219034887532892715)],
      .solve (.binary 1) [(5987,3450),(461,20634391164771425470089100480408023)],
      .solve (.binary 0) [(5987,1925),(109,8628733498331736541829683750266169611077465022818475011675800665091694838462638503054402041882370930513898552400)],
      .solve (.binary 2) [(5987,1160),(1499,4133829061592)],
      .solve (.binary 0) [(5987,638),(1999,6975081841)],
      .solve (.binary 1) [(5987,860),(2999,7982913)]] (by decide +kernel)
  have b5999 : Scope 5999 6001 :=
    certify 5999 [
      .solve (.binary 0) [(5987,5525),(857,269696331149540942678)],
      .solve (.binary 4) [(5987,4041)]] (by decide +kernel)
  exact (append (append (append (append (append b5751 b5759) (append b5767 b5775)) (append (append b5783 b5791) (append b5799 b5807))) (append (append (append b5815 b5823) (append b5831 b5839)) (append (append b5847 b5855) (append b5863 b5871)))) (append (append (append (append b5879 b5887) (append b5895 b5903)) (append (append b5911 b5919) (append b5927 b5935))) (append (append (append b5943 b5951) (append b5959 b5967)) (append (append b5975 b5983) (append b5991 b5999)))))

theorem degree_band : Scope 4001 6001 :=
  (append (append (append block4001 block4251) (append block4501 block4751)) (append (append block5001 block5251) (append block5501 block5751)))

end SunCluster6000

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R1_H3_R1.H2 := by
  intro n hl hu _
  exact SunCluster6000.degree_band n hl (by omega)
