import OMAReductions.R_mo_306499_R1_H4_R1_H4_R1

/-!
# Exp-aliquot orbits with powers of two and shrinking exponents
Credit: @Cameron-Lyons

MathOverflow 306499, Question 3. This follows the 2-adic descent of
@StefanSpengler in the reduction. We replace logarithmic size by separate
bounds on each prime multiplicity of the actual iterate. With exponent g,
we use weight 7 for odd g, 10 for even g. The exceptional case of a power
of two followed by an even exponent spends one unit of the 2-adic order
of an odd prime's multiplicity in the primitive base. We keep a common
integer budget D^8, charging 160 D^5 for each unit of that order. The
order is at most 16D, so a contracting step can pay for the entire new
charge. A bound on every multiplicity also bounds g, so only finitely
many primes can ever enter.

The auxiliary lemmas on the paired product, overlaps, prime multiplicities
and finite encoding adapt our earlier steps, which credit Gerhard Paseman
and the preceding reductions. See https://lefttosolve.com/r/117581
and https://lefttosolve.com/r/117597.
-/

namespace DyadicGame
open Finset

private lemma base_bound {a : ℕ} (ha : ∀ b k : ℕ, b ^ k = a → k = 1) :
    1 < a := by
  by_contra! h
  interval_cases a
  · have := ha 0 2 (by decide)
    omega
  · have := ha 1 2 (by decide)
    omega

private lemma total_le {a : ℕ} (ha : 1 < a) (h : ℕ) :
    (∑ d ∈ (a ^ h).divisors, d) ≤ a * a ^ h := by
  have a0 : a ≠ 0 := by omega
  calc
    _ ≤ ∑ d ∈ (a ^ h).divisors, d.totient * a := by
      apply sum_le_sum
      intro d hd
      have sub : d.primeFactors ⊆ a.primeFactors := by
        intro p hp
        obtain ⟨pr,dv,-⟩ := Nat.mem_primeFactors.mp hp
        exact Nat.mem_primeFactors.mpr
          ⟨pr, pr.dvd_of_dvd_pow (dv.trans (Nat.dvd_of_mem_divisors hd)), a0⟩
      have small : ∏ p ∈ d.primeFactors, p ≤ a :=
        Nat.le_of_dvd (by omega)
          ((prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans (Nat.prod_primeFactors_dvd a))
      have pos : 0 < ∏ p ∈ d.primeFactors, (p - 1) := by
        exact prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
      apply le_trans _ (Nat.mul_le_mul_left d.totient small)
      rw [Nat.totient_mul_prod_primeFactors]
      exact Nat.le_mul_of_pos_right _ pos
    _ = _ := by rw [← sum_mul, Nat.sum_totient, mul_comm]

private lemma paired (g : ℕ) :
    (∏ d ∈ g.divisors, d) ^ 2 = g ^ g.divisors.card := by
  rw [sq]
  calc
    _ = (∏ d ∈ g.divisors, d) * ∏ d ∈ g.divisors, g / d := by
      rw [Nat.prod_div_divisors g (fun d => d)]
    _ = ∏ _d ∈ g.divisors, g := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun d hd => Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    _ = _ := prod_const _

-- Factorial argument adapted from the earlier exponent bound.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-306499.R1.H4.R1.H2.lean (via LTS Wiki)
private lemma too_many {a g : ℕ} (ha : 1 < a) (hg : 0 < g) :
    ¬a ^ g ∣ ∏ x ∈ g.divisors, x := by
  intro h
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd ha.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hd : (∏ x ∈ g.divisors, x) ∣ g.factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    apply prod_dvd_prod_of_subset
    intro x hx
    exact mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hx, Nat.lt_succ_of_le (Nat.divisor_le hx)⟩
  have ge := (hp.pow_dvd_iff_le_factorization g.factorial_ne_zero).mp
      ((pow_dvd_pow_of_dvd hpa g).trans (h.trans hd))
  rw [Nat.factorization_def _ hp] at ge
  exact (padicValNat_factorial_lt_of_ne_zero p hg.ne').not_ge ge

/-- Leave a power out of the second product precisely when the first
product already contains it. -/
private lemma decompose {a : ℕ} (ha : 1 < a) (g : ℕ) :
    ∃ s ≤ ∑ e ∈ g.properDivisors, e,
      (∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) =
        (∏ x ∈ g.divisors, x) * a ^ s := by
  let F := g.properDivisors.filter (fun e => a ^ e ∉ g.divisors)
  have hu : g.divisors ∪ g.properDivisors.image (fun e => a ^ e) =
      g.divisors ∪ F.image (fun e => a ^ e) := by
    ext x
    simp only [F, mem_union, mem_image, mem_filter]
    constructor
    · rintro (hx | ⟨e, he, rfl⟩)
      · exact .inl hx
      by_cases H : a ^ e ∈ g.divisors
      · exact .inl H
      · exact .inr ⟨e, ⟨he,H⟩, rfl⟩
    · rintro (hx | ⟨e, ⟨he,_⟩, rfl⟩)
      · exact .inl hx
      · exact .inr ⟨e, he, rfl⟩
  have dis : Disjoint g.divisors (F.image (fun e => a ^ e)) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp he).2 hx
  refine ⟨∑ e ∈ F, e, sum_le_sum_of_subset (filter_subset _ _), ?_⟩
  rw [hu, prod_union dis, prod_image (Nat.pow_right_injective ha).injOn,
    prod_pow_eq_pow_sum]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/36a20df7bc4881ff07cd8af10933a8062bf16c71/proofs/mo-306499.R1.H4.R1.H3.lean#L129-L152 (via LTS Wiki)
private lemma card_divisor_bound (g : ℕ) : g.divisors.card ≤ 2 * g.sqrt := by
  classical
  let S := Icc 1 g.sqrt
  have hsub : g.divisors ⊆ S ∪ S.image (g / ·) := by
    intro d hd
    have hdpos := Nat.pos_of_mem_divisors hd
    by_cases hsmall : d ≤ g.sqrt
    · exact mem_union_left _ (mem_Icc.mpr ⟨hdpos, hsmall⟩)
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hpair : g / d * d = g := Nat.div_mul_cancel hdvd
    have hqpos : 0 < g / d := Nat.div_pos (Nat.divisor_le hd) hdpos
    have hqle : g / d ≤ g.sqrt := by
      by_contra! hq
      have hprod := Nat.mul_le_mul (show g.sqrt + 1 ≤ g / d by omega) (show g.sqrt + 1 ≤ d by omega)
      have hsqrt : g < (g.sqrt + 1) * (g.sqrt + 1) := Nat.lt_succ_sqrt g
      rw [hpair] at hprod
      omega
    exact mem_union_right _ (mem_image.mpr ⟨_, mem_Icc.mpr ⟨hqpos, hqle⟩,
      Nat.div_eq_of_eq_mul_left hqpos (by rw [mul_comm]; exact hpair.symm)⟩)
  calc
    _ ≤ (S ∪ S.image (g / ·)).card := card_le_card hsub
    _ ≤ S.card + (S.image (g / ·)).card := card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add_left card_image_le _
    _ = 2 * g.sqrt := by simp [S, Nat.card_Icc, two_mul]

private lemma card_sq (g : ℕ) : g.divisors.card ^ 2 ≤ 4 * g := by
  calc
    _ ≤ (2 * g.sqrt)^2 := Nat.pow_le_pow_left (card_divisor_bound g) 2
    _ = 4 * (g.sqrt * g.sqrt) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le g)

/-- Apply n < 2^n to the quotient of the multiplicity by eight. -/
private lemma val_eight (g p : ℕ) (hg : 0 < g) :
    (g.factorization p)^8 ≤ 8^8 * g := by
  let v := g.factorization p
  have low : 2^v ≤ g := by
    by_cases e : v = 0
    · simpa [e] using (show 1 ≤ g from hg)
    have pr : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr e)
    exact (Nat.pow_le_pow_left pr.two_le v).trans
      (Nat.le_of_dvd hg ((pr.pow_dvd_iff_le_factorization hg.ne').mpr le_rfl))
  have l : v ≤ 8 * 2^(v / 8) := by
    have hh : v / 8 < 2 ^ (v / 8) := Nat.lt_two_pow_self
    omega
  calc
    v^8 ≤ (8 * 2^(v / 8))^8 := Nat.pow_le_pow_left l 8
    _ = 8^8 * 2^(v / 8 * 8) := by rw [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) (by omega)).trans low)

private def Tower (a g : ℕ) : Prop := ∃ h : ℕ, g = a ^ h

private lemma transition {a g b k s : ℕ} (ha : 1 < a) (hg : 0 < g)
    (eq : b ^ k = (∏ x ∈ g.divisors, x) * a ^ s) (p : ℕ) :
    k*2 * b.factorization p =
        g.divisors.card * g.factorization p + s*2 * a.factorization p := by
  have eq₂ : b ^ (k*2) = g ^ g.divisors.card * a ^ (s*2) := by
    rw [pow_mul, eq, mul_pow, paired, pow_mul]
  have e := congrArg (fun n : ℕ => n.factorization p) eq₂
  simpa only [Nat.factorization_mul (pow_ne_zero _ hg.ne')
    (pow_ne_zero _ (show a ≠ 0 by omega)), Nat.factorization_pow,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.add_apply] using e


private lemma tower_step {a g b k s : ℕ} (A : ∀ c l : ℕ, c ^ l = a → l = 1)
    (B : ∀ c l : ℕ, c ^ l = b → l = 1) (hk : 0 < k) (ht : Tower a g)
    (hs : s ≤ ∑ e ∈ g.properDivisors, e)
    (eq : b ^ k = (∏ x ∈ g.divisors, x) * a ^ s) :
    k^2 ≤ 4*g^3 ∧ (Tower b k → k ≤ g) := by
  have ha := base_bound A
  have a0 : 0 < a := by omega
  have hg : 0 < g := by obtain ⟨h,rfl⟩ := ht; exact pow_pos a0 _
  have ba : b = a := by
    obtain ⟨h,rfl⟩ := ht
    have eb : b ^ (k * 2) = a ^ (h * (a ^ h).divisors.card + s * 2) := by
      rw [pow_mul b, eq, mul_pow, paired, pow_add, pow_mul, pow_mul]
    obtain ⟨c, hc, hc'⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by positivity)) eb
    rw [B c _ hc.symm, pow_one] at hc
    rw [A c _ hc'.symm, pow_one] at hc'
    exact hc.trans hc'.symm
  rw [ba] at eq ⊢
  have slim : k < ∑ d ∈ g.divisors, d := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    by_contra! hn
    have hd := Nat.pow_dvd_pow a (show g + s ≤ k by omega)
    rw [pow_add, eq] at hd
    exact too_many ha hg (Nat.dvd_of_mul_dvd_mul_right (pow_pos a0 _) hd)
  constructor
  · have le : k ≤ g.divisors.card * g := by
      have h := sum_le_sum (s := g.divisors) (f := fun d => d) (g := fun _ => g)
        (fun _ hd => Nat.divisor_le hd)
      simpa using slim.le.trans h
    calc
      _ ≤ (g.divisors.card * g)^2 := Nat.pow_le_pow_left le 2
      _ = g.divisors.card^2 * g^2 := mul_pow _ _ _
      _ ≤ 4*g*g^2 := Nat.mul_le_mul_right _ (card_sq g)
      _ = _ := by ring
  · rintro ⟨j,rfl⟩
    obtain ⟨h,rfl⟩ := ht
    have le := slim.trans_le (total_le ha h)
    rw [← pow_succ'] at le
    exact Nat.pow_le_pow_right a0 (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right ha).mp le))

/-- No prime above N can enter through an exponent bounded by N. -/
private lemma support {a g s : ℕ → ℕ} {N : ℕ}
    (ha : ∀ i, 1 < a i) (hg : ∀ i, 0 < g i)
    (eq : ∀ i, a (i+1) ^ g (i+1) = (∏ x ∈ (g i).divisors, x) * a i ^ s i)
    (h0 : a 0 ≤ N) (ub : ∀ i, g i ≤ N) (i p : ℕ) (hp : N < p) :
    (a i).factorization p = 0 := by
  induction i with
  | zero =>
    exact Nat.factorization_eq_zero_of_not_dvd fun h =>
      hp.not_ge ((Nat.le_of_dvd (by have := ha 0; omega) h).trans h0)
  | succ i ih =>
    have low : (g i).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h =>
        hp.not_ge ((Nat.le_of_dvd (hg i) h).trans (ub i))
    have e := transition (ha i) (hg i) (eq i) p
    rw [low, ih, mul_zero, mul_zero, add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (by have := hg (i+1); positivity)

private lemma repeat_pair {a g : ℕ → ℕ} {N B : ℕ} (ha : ∀ i, 1 < a i)
    (ub : ∀ i, g i ≤ N) (bd : ∀ i p, (a i).factorization p ≤ B)
    (supp : ∀ i p, N < p → (a i).factorization p = 0) :
    ∃ i j, i < j ∧ a i ^ g i = a j ^ g j := by
  let code (i : ℕ) : Fin (N+1) × (Fin (N+1) → Fin (B+1)) :=
    (⟨g i, Nat.lt_succ_of_le (ub i)⟩, fun p =>
      ⟨(a i).factorization p.val, Nat.lt_succ_of_le (bd i _)⟩)
  obtain ⟨i,j,ne,ee⟩ := Finite.exists_ne_map_eq_of_infinite code
  have ag : g i = g j := congrArg (fun u => u.1.val) ee
  have aa : a i = a j := by
    apply Nat.eq_of_factorization_eq (by have := ha i; omega) (by have := ha j; omega)
    intro p
    by_cases h : N < p
    · rw [supp i p h, supp j p h]
    · exact congrArg (fun u => (u.2 ⟨p,by omega⟩).val) ee
  have e : a i ^ g i = a j ^ g j := by rw [aa,ag]
  exact (lt_or_gt_of_ne ne).elim (fun l => ⟨i,j,l,e⟩) (fun l => ⟨j,i,l,e.symm⟩)


-- The nonoverlap formula and the parity argument for 12 come from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/36a20df7bc4881ff07cd8af10933a8062bf16c71/proofs/mo-306499.R1.H4.R1.H3.lean (via LTS Wiki)
/-- Without overlap the product over the union splits. -/
theorem prod_formula {a g : ℕ} (ha : 2 ≤ a) (h : g < a) :
    ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x
      = (∏ d ∈ g.divisors, d) * a ^ (∑ e ∈ g.properDivisors, e) := by
  have hdisj : Disjoint g.divisors (g.properDivisors.image (fun e => a ^ e)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx'
    have h1 : a ^ e ≤ g := Nat.divisor_le hx
    have h2 : 0 < e := Nat.pos_of_mem_properDivisors he
    have h3 : a ≤ a ^ e := Nat.le_self_pow h2.ne' a
    omega
  rw [Finset.prod_union hdisj,
    Finset.prod_image (fun x _ y _ hxy => Nat.pow_right_injective ha hxy),
    Finset.prod_pow_eq_pow_sum]

theorem prod_divisors_twelve : ∏ d ∈ Nat.divisors 12, d = 1728 := by decide

theorem sum_properDivisors_twelve : ∑ e ∈ Nat.properDivisors 12, e = 16 := by decide
theorem factorization_1728 : (1728 : ℕ).factorization 3 = 3 := by
  have h : (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 := by norm_num
  rw [h, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
  simp

/-- If `c ^ k = P * b ^ k` then `k` divides every exponent of `P`. -/
theorem dvd_factorization_of_pow_eq {c b P k : ℕ} (q : ℕ) (hP : P ≠ 0) (hb : b ≠ 0)
    (h : c ^ k = P * b ^ k) : k ∣ P.factorization q := by
  have h1 := congrArg (fun x => x.factorization q) h
  simp only [Nat.factorization_pow, Nat.factorization_mul hP (pow_ne_zero _ hb),
    Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at h1
  have h2 : k ∣ P.factorization q + k * b.factorization q := ⟨_, h1.symm⟩
  have h3 := Nat.dvd_sub h2 (Dvd.intro _ rfl : k ∣ k * b.factorization q)
  rwa [Nat.add_sub_cancel] at h3

/-- `1728 * a ^ 16` is not a perfect power with even exponent. -/
theorem not_two_dvd_after_twelve {a a' g' : ℕ} (ha : a ≠ 0) (h : a' ^ g' = 1728 * a ^ 16) :
    ¬ 2 ∣ g' := by
  rintro ⟨m, rfl⟩
  have h' : (a' ^ m) ^ 2 = 1728 * (a ^ 8) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm m 2]
    exact h
  have h3 := dvd_factorization_of_pow_eq 3 (by norm_num) (pow_ne_zero 8 ha) h'
  rw [factorization_1728] at h3
  omega

private def imageProd (a g : ℕ) : ℕ :=
  ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a^e), x

private def Good (g : ℕ) : Prop :=
  (∃ j : ℕ, g = 2 ^ j) ∨ g = 12 ∨
    (g % 2 = 1 ∧ 5 * ∑ e ∈ g.properDivisors, e ≤ 3 * g) ∨
    (g % 2 = 0 ∧ 10 * ∑ e ∈ g.properDivisors, e ≤ 9 * g)

private def wt (g : ℕ) : ℕ := if g % 2 = 1 then 7 else 10

private def T (a r : ℕ) := (a.factorization r).factorization 2

private lemma two_sum (j : ℕ) :
    (∑ d ∈ (2^j : ℕ).properDivisors, d) + 1 = 2^j := by
  have h (l : ℕ) : (∑ i ∈ range l, 2^i) + 1 = (2 : ℕ)^l := by
    induction l with
    | zero => simp
    | succ i ih => rw [sum_range_succ, pow_succ]; omega
  have e := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 2^j)
  rw [Nat.sum_divisors_prime_pow Nat.prime_two, sum_range_succ] at e
  have := h j
  omega

private lemma odd_persists {r a b g k : ℕ} (hp : r.Prime) (hd : r ∣ a)
    (hg : 1 < g) (e : b ^ k = imageProd a g) : r ∣ b := by
  have ma : a ∈ g.properDivisors.image (fun e => a ^ e) :=
    mem_image.mpr ⟨1,Nat.mem_properDivisors.mpr ⟨one_dvd _,hg⟩,pow_one a⟩
  apply hp.dvd_of_dvd_pow (n := k)
  rw [e]
  exact hd.trans (dvd_prod_of_mem (fun d => d) (mem_union_right g.divisors ma))

private lemma drop {r a b g k j : ℕ} (hp : r.Prime) (hr : r ≠ 2) (hd : r ∣ a)
    (ha : 1 < a) (hb : 1 < b) (hg : 1 < g) (hk : 1 < k)
    (e : b ^ k = imageProd a g) (ht : g = 2^j) (ev : k % 2 = 0) :
    T b r < T a r := by
  have hrb := odd_persists hp hd hg e
  have miss : ¬r ∣ g := by
    rw [ht]
    intro d
    exact hr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d))
  have dis : Disjoint g.divisors (g.properDivisors.image (fun e => a ^ e)) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨d,hd',rfl⟩ := mem_image.mp hy
    have dd := Nat.pos_of_mem_properDivisors hd'
    exact miss (hd.trans ((dvd_pow_self a dd.ne').trans (Nat.dvd_of_mem_divisors hx)))
  unfold imageProd at e
  rw [prod_union dis,prod_image (Nat.pow_right_injective ha).injOn,prod_pow_eq_pow_sum] at e
  let s := ∑ d ∈ g.properDivisors, d
  have hs : s + 1 = g := by subst g; exact two_sum j
  have he : 2 ∣ g := by
    have hj : j ≠ 0 := by intro h; rw [ht,h,pow_zero] at hg; omega
    rw [ht]
    exact dvd_pow_self _ hj
  have ho : ¬2 ∣ s := by omega
  have hpos : 0 < s := by omega
  have eq := transition ha (by omega : 0 < g) e r
  rw [Nat.factorization_eq_zero_of_not_dvd miss,mul_zero,zero_add] at eq
  have ee : k * b.factorization r = s * a.factorization r := by
    change k * 2 * b.factorization r = s * 2 * a.factorization r at eq
    linarith
  have va := hp.factorization_pos_of_dvd (by omega : a ≠ 0) hd
  have vb := hp.factorization_pos_of_dvd (by omega : b ≠ 0) hrb
  have evk := Nat.prime_two.factorization_pos_of_dvd (by omega : k ≠ 0)
    (Nat.dvd_of_mod_eq_zero ev)
  have E := congrArg (fun x : ℕ => x.factorization 2) ee
  simp only [Nat.factorization_mul (show k ≠ 0 by omega) vb.ne',
    Nat.factorization_mul hpos.ne' va.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ho, zero_add] at E
  unfold T
  omega

/-- A step contracts by a fixed fraction or consumes at least one unit
of the 2-adic order. -/
private lemma alternatives {r a b g k s : ℕ}
    (hp : r.Prime) (hr : r ≠ 2) (hd : r ∣ a)
    (ha : 1 < a) (hb : 1 < b) (hg : 1 < g) (hk : 1 < k)
    (big : g = 12 → 12 < a) (good : Good g) (e : b ^ k = imageProd a g)
    (hs : s ≤ ∑ d ∈ g.properDivisors, d) :
    20 * (wt k * s) ≤ 19 * (wt g * g) ∨
      (wt k * s ≤ wt g * g ∧ T b r < T a r) := by
  rcases good with ⟨j,hj⟩ | h12 | ⟨ho,hc⟩ | ⟨he,hc⟩
  · have even : 2 ∣ g := by
      have h : j ≠ 0 := by intro h; rw [hj,h,pow_zero] at hg; omega
      rw [hj]; exact dvd_pow_self _ h
    have oddg : g % 2 ≠ 1 := by omega
    have slim : s < g := by
      rw [hj] at hs ⊢
      have := two_sum j
      omega
    by_cases oddk : k % 2 = 1
    · left
      simp only [wt,if_neg oddg,if_pos oddk]
      omega
    · right
      refine ⟨?_,drop hp hr hd ha hb hg hk e hj (by omega)⟩
      simp only [wt,if_neg oddg,if_neg oddk]
      omega
  · subst g
    unfold imageProd at e
    rw [prod_formula ha (big rfl),prod_divisors_twelve,sum_properDivisors_twelve] at e
    have oddk := Nat.two_dvd_ne_zero.mp (not_two_dvd_after_twelve (by omega : a ≠ 0) e)
    rw [sum_properDivisors_twelve] at hs
    left
    simp only [wt,if_pos oddk,show (12:ℕ) % 2 ≠ 1 by decide,if_false]
    omega
  · left
    unfold wt
    split_ifs <;> omega
  · left
    unfold wt
    split_ifs <;> omega

private def W (a g p : ℕ) := wt g * g * a.factorization p

private lemma wt_pos (g : ℕ) : 0 < wt g := by unfold wt; split <;> decide
private lemma wt_le (g : ℕ) : wt g ≤ 10 := by unfold wt; split <;> decide

private lemma charge_room {D : ℕ} (hd : 1000 ≤ D) :
    20 * (160 * D^5 + 160 * D^5 * (16*D)) ≤ D^8 := by
  have h₁ : D^5 ≤ D^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₂ : 1000^2 * D^6 ≤ D^2 * D^6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd 2)
  linarith only [h₁,h₂, Nat.zero_le (D^6)]

private lemma small_val {x D : ℕ} (hx : 0 < x) (hu : x ≤ D^8) (p : ℕ) :
    x.factorization p ≤ 8*D := by
  apply (Nat.pow_le_pow_iff_left (show 8 ≠ 0 by decide)).mp
  rw [mul_pow]
  exact (val_eight x p hx).trans (Nat.mul_le_mul_left _ hu)

private lemma increment {a g b k s D : ℕ} (ha : 1 < a) (hg : 0 < g)
    (eq : b ^ k = (∏ x ∈ g.divisors, x) * a ^ s)
    (ub : g ≤ D^8) (p : ℕ) :
    W b k p ≤ 160 * D^5 + (wt k * s) * a.factorization p := by
  have card : g.divisors.card ≤ 2 * D^4 := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [show (2 * D^4)^2 = 4*D^8 by ring]
    exact (card_sq g).trans (Nat.mul_le_mul_left _ ub)
  have l := Nat.mul_le_mul card (small_val hg ub p)
  have e := transition ha hg eq p
  have l' : k * b.factorization p ≤ (2*D^4)*(8*D) + s * a.factorization p := by
    linarith only [e,l,Nat.zero_le (g.divisors.card * g.factorization p)]
  have l₁ := Nat.mul_le_mul_left (wt k) l'
  have l₂ := Nat.mul_le_mul_right ((2*D^4)*(8*D)) (wt_le k)
  unfold W
  linarith only [l₁,l₂]

private def Budget (r D a g : ℕ) :=
  ∀ p, W a g p + 160 * D^5 * T a r ≤ D^8

private lemma within {r D a g : ℕ} (ha : 1 < a) (hg : 1 < g)
    (h : Budget r D a g) : g ≤ D^8 ∧ ∀ p, a.factorization p ≤ D^8 := by
  have L (p : ℕ) : g * a.factorization p ≤ D^8 := by
    have w := (Nat.le_add_right _ _).trans (h p)
    unfold W at w
    rw [mul_assoc] at w
    exact (Nat.le_mul_of_pos_left _ (wt_pos g)).trans w
  obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd ha.ne'
  have pos := pr.factorization_pos_of_dvd (by omega : a ≠ 0) dv
  exact ⟨(Nat.le_mul_of_pos_right _ pos).trans (L q),
    fun p => (Nat.le_mul_of_pos_left _ (by omega : 0 < g)).trans (L p)⟩

private lemma keep {r D a b g k s : ℕ} (hd : 1000 ≤ D)
    (hp : r.Prime) (hr : r ≠ 2) (dvd : r ∣ a)
    (ha : 1 < a) (hb : 1 < b) (hg : 1 < g) (hk : 1 < k)
    (big : g = 12 → 12 < a) (good : Good g) (e : b ^ k = imageProd a g)
    (hs : s ≤ ∑ d ∈ g.properDivisors, d)
    (eq : b ^ k = (∏ x ∈ g.divisors, x) * a ^ s)
    (h : Budget r D a g) : Budget r D b k := by
  have inc := increment ha (by omega) eq (within ha hg h).1
  rcases alternatives hp hr dvd ha hb hg hk big good e hs with h₁ | ⟨h₁,h₂⟩
  · have est (p : ℕ) : 20 * W b k p ≤ 20 * (160*D^5) + 19 * D^8 := by
      have q := Nat.mul_le_mul_right (a.factorization p) h₁
      have y : W a g p ≤ D^8 := (Nat.le_add_right _ _).trans (h p)
      unfold W at y
      linarith only [inc p, q, y]
    have room := charge_room hd
    have br := hp.factorization_pos_of_dvd (by omega : b ≠ 0) (odd_persists hp dvd hg e)
    have x : b.factorization r ≤ (2*D)^8 := by
      have hpos : 0 < wt k * k := Nat.mul_pos (wt_pos k) (by omega)
      apply le_trans (Nat.le_mul_of_pos_left _ hpos)
      change W b k r ≤ _
      have := est r
      rw [mul_pow]
      omega
    have tr : T b r ≤ 16 * D := by
      unfold T
      have := small_val br x 2
      omega
    intro p
    have := Nat.mul_le_mul_left (160*D^5) tr
    have := est p
    omega
  · intro p
    have lx := Nat.mul_le_mul_right (a.factorization p) h₁
    have lt := Nat.mul_le_mul_left (160 * D^5) h₂
    rw [Nat.mul_succ] at lt
    have hy := h p
    unfold W at hy
    have := inc p
    omega

private lemma start (a g r : ℕ) (ha : 1 < a) (hp : r.Prime) (hd : r ∣ a) :
    ∃ D, 1000 ≤ D ∧ Budget r D a g := by
  let D := 1000 + 10*g*a + a
  have l : 1000 ≤ D := by unfold D; omega
  have v := hp.factorization_pos_of_dvd (by omega : a ≠ 0) hd
  have small : T a r ≤ D :=
    (Nat.factorization_lt 2 v.ne').le.trans
      ((Nat.factorization_lt r (by omega : a ≠ 0)).le.trans (Nat.le_add_left _ _))
  refine ⟨D,l,fun p => ?_⟩
  have v' := (Nat.factorization_lt p (by omega : a ≠ 0)).le
  have w : W a g p ≤ D :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right g (wt_le g)) v').trans (by unfold D; omega)
  have u : D ≤ 160 * D^5 := by
    have hm := Nat.pow_le_pow_right (by omega : 0 < D) (show 1 ≤ 5 by decide)
    rw [pow_one] at hm
    omega
  have x := Nat.mul_le_mul_left (160 * D^5) (show T a r ≤ 16*D by omega)
  have := charge_room l
  omega

private lemma only_two {a : ℕ} (A : ∀ c l : ℕ, c ^ l = a → l = 1)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ a) : a = 2 := by
  have ha := base_bound A
  have eq : a = 2 ^ a.factorization 2 := by
    apply Nat.eq_of_factorization_eq (by omega) (by positivity)
    intro p
    rw [Nat.prime_two.factorization_pow]
    by_cases hp : p = 2
    · simp [hp]
    have e : a.factorization p = 0 := by
      by_cases pr : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (h p pr hp)
      exact Nat.factorization_eq_zero_of_not_prime a pr
    simp [e,hp]
  rw [A 2 _ eq.symm, pow_one] at eq
  exact eq

private lemma find_odd {a g : ℕ → ℕ}
    (A : ∀ i c l : ℕ, c ^ l = a i → l = 1)
    (hg : ∀ i, 1 < g i)
    (step : ∀ i, a (i+1) ^ g (i+1) = imageProd (a i) (g i))
    (ne : ∀ i j, i < j → a i ^ g i ≠ a j ^ g j) :
    ∃ i r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ a i := by
  by_contra! h
  have all₂ (i : ℕ) := only_two (A i) (h i)
  have towers (i : ℕ) : Tower (a i) (g i) := by
    have dv : g i ∣ a (i+1) ^ g (i+1) := by
      rw [step]
      exact dvd_prod_of_mem (fun x => x) (mem_union_left _
        (Nat.mem_divisors.mpr ⟨dvd_rfl, by have := hg i; omega⟩))
    rw [all₂ (i+1)] at dv
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
    exact ⟨j,by rw [all₂ i,hj]⟩
  have dec (i : ℕ) : g (i+1) < g i := by
    obtain ⟨s,hs,es⟩ := decompose (base_bound (A i)) (g i)
    have l := (tower_step (A i) (A (i+1)) (by have := hg (i+1); omega)
      (towers i) hs ((step i).trans es)).2 (towers (i+1))
    exact lt_of_le_of_ne l fun e => ne i (i+1) (by omega) (by rw [all₂ i,all₂ (i+1),e])
  have lt (i : ℕ) : g i + i ≤ g 0 := by
    induction i with
    | zero => simp
    | succ i ih => have := dec i; omega
  have := lt (g 0 + 1)
  omega

private lemma finite_tail {r : ℕ} {a g : ℕ → ℕ}
    (hp : r.Prime) (hr : r ≠ 2) (hd : r ∣ a 0)
    (ha : ∀ i, 1 < a i) (hg : ∀ i, 1 < g i)
    (big : ∀ i, g i = 12 → 12 < a i) (good : ∀ i, Good (g i))
    (st : ∀ i, a (i+1) ^ g (i+1) = imageProd (a i) (g i)) :
    ∃ i j, i < j ∧ a i ^ g i = a j ^ g j := by
  choose s hs es using fun i => decompose (ha i) (g i)
  have step (i) := (st i).trans (es i)
  have div (i : ℕ) : r ∣ a i := by
    induction i with
    | zero => exact hd
    | succ i ih => exact odd_persists hp ih (hg i) (st i)
  obtain ⟨D,hD,hstart⟩ := start (a 0) (g 0) r (ha 0) hp hd
  have keepAll (i : ℕ) : Budget r D (a i) (g i) := by
    induction i with
    | zero => exact hstart
    | succ i ih =>
      exact keep hD hp hr (div i) (ha i) (ha (i+1)) (hg i) (hg (i+1)) (big i)
        (good i) (st i) (hs i) (step i) ih
  have bd (i : ℕ) := within (ha i) (hg i) (keepAll i)
  let N := a 0 + D^8
  have ub (i : ℕ) : g i ≤ N := (bd i).1.trans (Nat.le_add_left _ _)
  have gpos (i) : 0 < g i := lt_trans (by decide) (hg i)
  exact repeat_pair ha ub (fun i => (bd i).2)
    (support ha gpos step (show a 0 ≤ N from Nat.le_add_right _ _) ub)

end DyadicGame

open DyadicGame Filter

theorem OMA.solution : OMA.R_mo_306499_R1_H4_R1_H4_R1.H3 := by
  intro f hf n _
  rintro ⟨K,hK⟩
  by_contra no
  have ne (i j : ℕ) (l : i < j) : f^[i] n ≠ f^[j] n := by
    intro eq
    exact no ⟨i,j-i,by omega, by rw [Nat.add_sub_cancel' l.le,eq]⟩
  have inj : Function.Injective (fun i : ℕ => f^[i] n) := by
    intro i j h
    rcases lt_trichotomy i j with l | e | l
    · exact (ne i j l h).elim
    · exact e
    · exact (ne j i l h.symm).elim
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (inj.nat_tendsto_atTop.eventually (eventually_gt_atTop (12^12 : ℕ)))
  let J := max K M
  choose a g good A orb using fun i : ℕ =>
    hK (J+i) ((le_max_left K M).trans (Nat.le_add_right _ _))
  have ha (i) := base_bound (A i)
  have st (i) : a (i+1) ^ g (i+1) = imageProd (a i) (g i) := by
    rw [← orb, ← Nat.add_assoc, Function.iterate_succ_apply', orb, hf _ _ (A i)]
    rfl
  have above (i) : 12^12 < a i ^ g i := by
    rw [← orb]
    exact hM (J+i) ((le_max_right K M).trans (Nat.le_add_right _ _))
  have hg (i) : 1 < g i := by
    by_contra! h
    have L := above (i+1)
    rw [st] at L
    have cases : g i = 0 ∨ g i = 1 := by omega
    rcases cases with q|q <;> simp [imageProd,q] at L
  have big (i) (he : g i = 12) : 12 < a i := by
    by_contra! h
    have := above i
    rw [he] at this
    exact this.not_ge (Nat.pow_le_pow_left h _)
  have sep (i j : ℕ) (l : i < j) : a i ^ g i ≠ a j ^ g j := by
    rw [← orb, ← orb]
    exact ne _ _ (by omega)
  obtain ⟨L,r,hp,hr,hd⟩ := find_odd A hg st sep
  obtain ⟨i,j,l,e⟩ := finite_tail (a := fun i => a (L+i)) (g := fun i => g (L+i))
    hp hr hd (fun i => ha _) (fun i => hg _) (fun i => big _) (fun i => good _)
    (fun i => by simpa only [← Nat.add_assoc] using st (L+i))
  exact sep (L+i) (L+j) (by omega) e

