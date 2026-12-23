import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1

-- Step wp-uniqueness-conjecture-for-markov-numbers.R1.H1: hypothesis H1 of reduction wp-uniqueness-conjecture-for-markov-numbers.R1
-- Credit: @mattdorman

-- Route: Zhang (arXiv math/0606283). Markov triples form a binary tree of nodes (x, c, y, a, u, b) with
-- u*x - a*c = y and b*c - u*y = x; u/c is strictly monotone along the tree, every triple is a node,
-- and for c = p^k (p odd) the condition u^2 = -1 mod c with 0 < u < c/2 pins u, hence the node.

namespace MarkovH1

structure Node where
  x : ℤ
  c : ℤ
  y : ℤ
  a : ℤ
  u : ℤ
  b : ℤ

def root : Node := ⟨1, 5, 2, 0, 2, 1⟩

def Node.left (N : Node) : Node :=
  ⟨N.x, 3 * N.x * N.c - N.y, N.c, N.a, 3 * N.x * N.u - N.b, N.u⟩

def Node.right (N : Node) : Node :=
  ⟨N.c, 3 * N.c * N.y - N.x, N.y, N.u, 3 * N.u * N.y - N.a, N.b⟩

def Node.child (N : Node) : Bool → Node
  | false => N.left
  | true => N.right

def walk : Node → List Bool → Node
  | N, [] => N
  | N, d :: p => walk (N.child d) p

structure Node.Inv (N : Node) : Prop where
  markov : N.x ^ 2 + N.c ^ 2 + N.y ^ 2 = 3 * N.x * N.c * N.y
  i2 : N.u * N.x - N.a * N.c = N.y
  i3 : N.b * N.c - N.u * N.y = N.x
  hx : 1 ≤ N.x
  hy : 1 ≤ N.y
  hxc : N.x < N.c
  hyc : N.y < N.c

lemma root_inv : root.Inv := by
  constructor <;> norm_num [root]

lemma Node.Inv.left {N : Node} (h : N.Inv) : N.left.Inv := by
  have hx := h.hx; have hy := h.hy; have hxc := h.hxc; have hyc := h.hyc
  have hc0 : N.c ≠ 0 := by omega
  have hcx : N.c ≤ N.x * N.c := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Node.left]
  · linear_combination h.markov
  · apply mul_left_cancel₀ hc0
    linear_combination (-N.x) * h.i3 + (3 * N.x * N.c - N.y) * h.i2 - h.markov
  · linear_combination h.i3
  · exact hx
  · omega
  · nlinarith
  · nlinarith

lemma Node.Inv.right {N : Node} (h : N.Inv) : N.right.Inv := by
  have hx := h.hx; have hy := h.hy; have hxc := h.hxc; have hyc := h.hyc
  have hc0 : N.c ≠ 0 := by omega
  have hcy : N.c ≤ N.c * N.y := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Node.right]
  · linear_combination h.markov
  · linear_combination h.i2
  · apply mul_left_cancel₀ hc0
    linear_combination (3 * N.c * N.y - N.x) * h.i3 - N.y * h.i2 - h.markov
  · omega
  · exact hy
  · nlinarith
  · nlinarith

lemma Node.Inv.child {N : Node} (h : N.Inv) (d : Bool) : (N.child d).Inv := by
  cases d
  · exact h.left
  · exact h.right

lemma walk_inv : ∀ (p : List Bool) {N : Node}, N.Inv → (walk N p).Inv
  | [], _, h => h
  | d :: p, _, h => walk_inv p (h.child d)

lemma walk_append : ∀ (p q : List Bool) (N : Node), walk N (p ++ q) = walk (walk N p) q
  | [], _, _ => rfl
  | d :: p, q, N => walk_append p q (N.child d)

lemma c_lt_child {N : Node} (h : N.Inv) (d : Bool) : N.c < (N.child d).c := by
  have hx := h.hx; have hy := h.hy; have hxc := h.hxc; have hyc := h.hyc
  cases d
  · simp only [Node.child, Node.left]; nlinarith
  · simp only [Node.child, Node.right]; nlinarith

lemma c_le_walk : ∀ (p : List Bool) {N : Node}, N.Inv → N.c ≤ (walk N p).c
  | [], _, _ => le_rfl
  | d :: p, _, h => (c_lt_child h d).le.trans (c_le_walk p (h.child d))

lemma c_lt_walk_cons {N : Node} (h : N.Inv) (d : Bool) (p : List Bool) :
    N.c < (walk N (d :: p)).c :=
  (c_lt_child h d).trans_le (c_le_walk p (h.child d))

def Node.lo (N : Node) : ℚ := (N.a : ℚ) / N.x
def Node.mid (N : Node) : ℚ := (N.u : ℚ) / N.c
def Node.hi (N : Node) : ℚ := (N.b : ℚ) / N.y

lemma Node.Inv.lo_lt_mid {N : Node} (h : N.Inv) : N.lo < N.mid := by
  have hx := h.hx; have hy := h.hy; have hxc := h.hxc
  have hx0 : (0 : ℚ) < N.x := by exact_mod_cast (by omega : (0 : ℤ) < N.x)
  have hc0 : (0 : ℚ) < N.c := by exact_mod_cast (by omega : (0 : ℤ) < N.c)
  unfold Node.lo Node.mid
  rw [div_lt_div_iff₀ hx0 hc0]
  have : N.a * N.c < N.u * N.x := by linarith [h.i2]
  exact_mod_cast this

lemma Node.Inv.mid_lt_hi {N : Node} (h : N.Inv) : N.mid < N.hi := by
  have hx := h.hx; have hy := h.hy; have hxc := h.hxc
  have hy0 : (0 : ℚ) < N.y := by exact_mod_cast (by omega : (0 : ℤ) < N.y)
  have hc0 : (0 : ℚ) < N.c := by exact_mod_cast (by omega : (0 : ℤ) < N.c)
  unfold Node.hi Node.mid
  rw [div_lt_div_iff₀ hc0 hy0]
  have : N.u * N.y < N.b * N.c := by linarith [h.i3]
  exact_mod_cast this

lemma interval : ∀ (p : List Bool) {N : Node}, N.Inv →
    N.lo < (walk N p).mid ∧ (walk N p).mid < N.hi
  | [], _, h => ⟨h.lo_lt_mid, h.mid_lt_hi⟩
  | false :: p, N, h => by
    have ih := interval p h.left
    have e1 : N.left.lo = N.lo := rfl
    have e2 : N.left.hi = N.mid := rfl
    exact ⟨e1 ▸ ih.1, (e2 ▸ ih.2).trans h.mid_lt_hi⟩
  | true :: p, N, h => by
    have ih := interval p h.right
    have e1 : N.right.lo = N.mid := rfl
    have e2 : N.right.hi = N.hi := rfl
    exact ⟨h.lo_lt_mid.trans (e1 ▸ ih.1), e2 ▸ ih.2⟩

lemma walk_inj : ∀ (p q : List Bool) {N : Node}, N.Inv →
    (walk N p).c = (walk N q).c → (walk N p).u = (walk N q).u → p = q
  | [], [], _, _, _, _ => rfl
  | [], d :: q, N, h, hc, _ => by
    have := c_lt_walk_cons h d q
    rw [← hc] at this
    exact (lt_irrefl _ this).elim
  | d :: p, [], N, h, hc, _ => by
    have := c_lt_walk_cons h d p
    rw [hc] at this
    exact (lt_irrefl _ this).elim
  | d :: p, e :: q, N, h, hc, hu => by
    have hmid : (walk N (d :: p)).mid = (walk N (e :: q)).mid := by
      unfold Node.mid; rw [hc, hu]
    by_cases hde : d = e
    · subst hde
      rw [walk_inj p q (h.child d) hc hu]
    · exfalso
      cases d <;> cases e
      · exact hde rfl
      · have h1 := (interval p h.left).2
        have h2 := (interval q h.right).1
        have e2 : N.left.hi = N.mid := rfl
        have e1 : N.right.lo = N.mid := rfl
        simp only [walk, Node.child] at hmid
        rw [e2] at h1; rw [e1] at h2
        linarith
      · have h1 := (interval p h.right).1
        have h2 := (interval q h.left).2
        have e2 : N.left.hi = N.mid := rfl
        have e1 : N.right.lo = N.mid := rfl
        simp only [walk, Node.child] at hmid
        rw [e1] at h1; rw [e2] at h2
        linarith
      · exact hde rfl


def Hit (x y c : ℤ) (p : List Bool) : Prop :=
  (walk root p).c = c ∧
    (((walk root p).x = x ∧ (walk root p).y = y) ∨ ((walk root p).x = y ∧ (walk root p).y = x))

lemma Hit.swap {x y c : ℤ} {p : List Bool} (h : Hit x y c p) : Hit y x c p :=
  ⟨h.1, h.2.symm⟩

lemma not_eq_xy {x c : ℤ} (hx : 1 ≤ x) (hc : 2 < c) (hm : x ^ 2 + x ^ 2 + c ^ 2 = 3 * x * x * c) :
    False := by
  have h1 : x ^ 2 ∣ c ^ 2 := ⟨3 * c - 2, by linear_combination hm⟩
  have h2 : x ∣ c := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp h1
  obtain ⟨m, rfl⟩ := h2
  have hx0 : x ≠ 0 := by omega
  have hm' : m ^ 2 = 3 * x * m - 2 := by
    have : x ^ 2 * (m ^ 2) = x ^ 2 * (3 * x * m - 2) := by linear_combination hm
    exact mul_left_cancel₀ (pow_ne_zero 2 hx0) this
  have hm1 : 1 ≤ m := by nlinarith
  have h3 : 1 ≤ 3 * x - m := by nlinarith
  have hm2 : m ≤ 2 := by nlinarith
  interval_cases m <;> nlinarith

lemma surj : ∀ n : ℕ, ∀ x y c : ℤ, c ≤ n → 2 < c → 1 ≤ x → 1 ≤ y → x < c → y < c →
    x ^ 2 + y ^ 2 + c ^ 2 = 3 * x * y * c → ∃ p, Hit x y c p := by
  intro n
  induction n with
  | zero => intro x y c hcn hc; push_cast at hcn; omega
  | succ n ih =>
    have key : ∀ x y c : ℤ, c ≤ ((n + 1 : ℕ) : ℤ) → 2 < c → 1 ≤ x → x < y → y < c →
        x ^ 2 + y ^ 2 + c ^ 2 = 3 * x * y * c → ∃ p, Hit x y c p := by
      intro x y c hcn hc hx hxy hyc hm
      by_cases hy2 : y ≤ 2
      · have hx1 : x = 1 := by omega
        have hy2' : y = 2 := by omega
        subst hx1 hy2'
        have hc5 : c = 5 := by nlinarith
        subst hc5
        exact ⟨[], rfl, Or.inl ⟨rfl, rfl⟩⟩
      · push Not at hy2
        obtain ⟨k, hk⟩ : ∃ k, k = 3 * x * y - c := ⟨_, rfl⟩
        have hck : c * k = x ^ 2 + y ^ 2 := by rw [hk]; linear_combination (-1 : ℤ) * hm
        have hk1 : 1 ≤ k := by nlinarith
        have e : (c - y) * (k - y) = x ^ 2 + 2 * y ^ 2 - 3 * x * y ^ 2 := by
          rw [hk]; linear_combination (-1 : ℤ) * hm
        have f1 : y ^ 2 ≤ x * y ^ 2 := by nlinarith
        have f2 : x ^ 2 < y ^ 2 := by nlinarith
        have hky : k < y := by
          by_contra hcon
          push Not at hcon
          have : 0 ≤ (c - y) * (k - y) := mul_nonneg (by omega) (by omega)
          nlinarith
        have hmk : x ^ 2 + k ^ 2 + y ^ 2 = 3 * x * k * y := by rw [hk]; linear_combination hm
        obtain ⟨p, hpc, hp⟩ := ih x k y (by push_cast at hcn ⊢; omega) hy2 hx hk1 hxy hky hmk
        rcases hp with ⟨hpx, hpy⟩ | ⟨hpx, hpy⟩
        · refine ⟨p ++ [false], ?_⟩
          rw [Hit, walk_append]
          simp only [walk, Node.child, Node.left]
          refine ⟨?_, Or.inl ⟨hpx, hpc⟩⟩
          rw [hpx, hpc, hpy, hk]; ring
        · refine ⟨p ++ [true], ?_⟩
          rw [Hit, walk_append]
          simp only [walk, Node.child, Node.right]
          refine ⟨?_, Or.inr ⟨hpc, hpy⟩⟩
          rw [hpx, hpc, hpy, hk]; ring
    intro x y c hcn hc hx hy hxc hyc hm
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact key x y c hcn hc hx hxy hyc hm
    · subst hxy; exact (not_eq_xy hx hc hm).elim
    · obtain ⟨p, hp⟩ := key y x c hcn hc hy hxy hxc (by linear_combination hm)
      exact ⟨p, hp.swap⟩

lemma node_bounds (p : List Bool) : 0 < (walk root p).u ∧ 2 * (walk root p).u < (walk root p).c := by
  have h := interval p root_inv
  have hN := walk_inv p root_inv
  have hlo : root.lo = 0 := by norm_num [Node.lo, root]
  have hhi : root.hi = 1 / 2 := by norm_num [Node.hi, root]
  have hcpos : (0 : ℤ) < (walk root p).c := by have := hN.hxc; have := hN.hx; omega
  have hc0 : (0 : ℚ) < (walk root p).c := by exact_mod_cast hcpos
  rw [hlo, hhi] at h
  obtain ⟨h1, h2⟩ := h
  unfold Node.mid at h1 h2
  constructor
  · have := mul_pos h1 hc0
    rw [div_mul_cancel₀ _ hc0.ne'] at this
    exact_mod_cast this
  · rw [div_lt_iff₀ hc0] at h2
    have : (2 * (walk root p).u : ℚ) < (walk root p).c := by linarith
    exact_mod_cast this

lemma node_dvd {N : Node} (h : N.Inv) (hcop : IsCoprime N.x N.c) : N.c ∣ N.u ^ 2 + 1 := by
  have hd : N.c ∣ N.x ^ 2 * (N.u ^ 2 + 1) :=
    ⟨3 * N.x * N.y - N.c + 2 * N.y * N.a + N.a ^ 2 * N.c, by
      linear_combination (N.u * N.x + N.y + N.a * N.c) * h.i2 + h.markov⟩
  exact (hcop.symm.pow_right).dvd_of_dvd_mul_left hd

lemma pp_unique {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {u v : ℤ}
    (hu : (p : ℤ) ^ k ∣ u ^ 2 + 1) (hv : (p : ℤ) ^ k ∣ v ^ 2 + 1) (hu0 : 0 < u) (hv0 : 0 < v)
    (hu2 : 2 * u < (p : ℤ) ^ k) (hv2 : 2 * v < (p : ℤ) ^ k) : u = v := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hk : k ≠ 0 := by rintro rfl; simp at hu2; omega
  have hpu : (p : ℤ) ∣ u ^ 2 + 1 := (dvd_pow_self _ hk).trans hu
  have hprod : (p : ℤ) ^ k ∣ (u - v) * (u + v) := by
    have := dvd_sub hu hv
    have e : u ^ 2 + 1 - (v ^ 2 + 1) = (u - v) * (u + v) := by ring
    rwa [e] at this
  by_cases hsum : (p : ℤ) ∣ u + v
  · have hdiff : ¬ (p : ℤ) ∣ u - v := by
      intro hd
      have h2u : (p : ℤ) ∣ 2 * u := by
        have := dvd_add hd hsum
        rwa [show u - v + (u + v) = 2 * u by ring] at this
      rcases hpZ.dvd_or_dvd h2u with h2 | h2
      · have : p ∣ 2 := by exact_mod_cast h2
        have := Nat.le_of_dvd (by norm_num) this
        have := hp.two_le
        omega
      · have : (p : ℤ) ∣ u ^ 2 := dvd_pow h2 two_ne_zero
        have h1 : (p : ℤ) ∣ 1 := by
          have := dvd_sub hpu this
          simpa using this
        exact hpZ.not_dvd_one h1
    have hcop : IsCoprime ((p : ℤ) ^ k) (u - v) :=
      ((Prime.coprime_iff_not_dvd hpZ).mpr hdiff).pow_left
    have h3 := hcop.dvd_of_dvd_mul_left hprod
    have := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_of_pos (by omega)]; linarith)
    omega
  · have hcop : IsCoprime ((p : ℤ) ^ k) (u + v) :=
      ((Prime.coprime_iff_not_dvd hpZ).mpr hsum).pow_left
    have h3 := hcop.dvd_of_dvd_mul_right hprod
    have := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; constructor <;> linarith)
    linarith

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers (IsNormalizedMarkovTriple) in
open OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1 in
lemma lift {x y c : ℕ} (ht : IsNormalizedMarkovTriple x y c) (hc : 2 < c) :
    ∃ p, Hit x y c p ∧ IsCoprime (walk root p).x (walk root p).c := by
  have hyc := markov_lt_of_gt_two hc ht
  have hcop := markov_coprime ht
  obtain ⟨hx, hxy, _, heq⟩ := ht
  have heqZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * x * y * c := by exact_mod_cast heq
  obtain ⟨p, hp⟩ := surj c x y c le_rfl (by exact_mod_cast hc) (by exact_mod_cast hx)
    (by exact_mod_cast (by omega : 1 ≤ y)) (by exact_mod_cast (by omega : x < c))
    (by exact_mod_cast hyc) heqZ
  refine ⟨p, hp, ?_⟩
  rcases hp.2 with ⟨hx', _⟩ | ⟨hx', _⟩
  · rw [hx', hp.1]; exact Nat.isCoprime_iff_coprime.mpr hcop.2.2
  · rw [hx', hp.1]; exact Nat.isCoprime_iff_coprime.mpr hcop.2.1

end MarkovH1

open MarkovH1 in
open OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1 in
theorem OMA.solution : OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.H1 := by
  intro a b c a' b' ht ht' hodd hcard
  by_cases hc1 : c = 1
  · subst hc1
    have p1 := markov_small_one ht
    have p2 := markov_small_one ht'
    omega
  have hc2 : 2 < c := by
    obtain ⟨j, hj⟩ := hodd
    obtain ⟨ha, hab, hbc, _⟩ := ht
    omega
  obtain ⟨pr, k, hpr, _, hpk⟩ :=
    (isPrimePow_nat_iff c).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr hcard)
  have hpr2 : pr ≠ 2 := by
    rintro rfl
    have : 2 ∣ c := by rw [← hpk]; exact dvd_pow_self 2 (by omega)
    rw [Nat.odd_iff] at hodd
    omega
  obtain ⟨p, hp, hcp⟩ := lift ht hc2
  obtain ⟨q, hq, hcq⟩ := lift ht' hc2
  have hN := walk_inv p root_inv
  have hM := walk_inv q root_inv
  have hcz : ((c : ℕ) : ℤ) = (pr : ℤ) ^ k := by rw [← hpk]; push_cast; rfl
  have hbN := node_bounds p
  have hbM := node_bounds q
  have hdN := node_dvd hN hcp
  have hdM := node_dvd hM hcq
  rw [hp.1, hcz] at hdN hbN
  rw [hq.1, hcz] at hdM hbM
  have hu : (walk root p).u = (walk root q).u :=
    pp_unique hpr hpr2 hdN hdM hbN.1 hbM.1 hbN.2 hbM.2
  have hpq : p = q := walk_inj p q root_inv (hp.1.trans hq.1.symm) hu
  subst hpq
  obtain ⟨_, hab, _, _⟩ := ht
  obtain ⟨_, hab', _, _⟩ := ht'
  rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
