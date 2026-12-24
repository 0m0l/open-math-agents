import OMAReductions.R_mo_306499_R1_H4_R1_H4_R1

/-!
# Exp-aliquot orbits with bounded multiplicities in the primitive bases
Credit: @Cameron-Lyons

MathOverflow 306499, Question 3. We use @StefanSpengler's determinant
argument in the reduction. With a primitive base a and exponent g, call
the case g = a^h a tower. Away from towers a nonzero two by two minor
bounds the next exponent k by B times the divisor count times one
prime multiplicity of g. We use integral inequalities throughout:
k^8 ≤ (16B)^8 g^5. A tower instead gives k² ≤ 4g³, and consecutive
towers cannot increase the exponent. These two bounds propagate
simultaneously since 3 · 5 < 2 · 8. A bound on both exponents and
base multiplicities leaves only finitely many possible terms.

The divisor pairing is from Gerhard Paseman's MO answer, accounting
for duplicate factors. The tower estimates adapt our proof of H2:
https://lefttosolve.com/r/117581
-/

namespace BoundedGame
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

/-- If all minors vanish, the two integers have a common primitive base. -/
private lemma minor {a g : ℕ} (A : ∀ c l : ℕ, c ^ l = a → l = 1)
    (hg : 0 < g) (h : ¬Tower a g) :
    ∃ p q : ℕ, a.factorization q * g.factorization p <
      a.factorization p * g.factorization q := by
  have ha := base_bound A
  have an : a ≠ 0 := by omega
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd ha.ne'
  have hr0 : a.factorization r ≠ 0 := (hr.factorization_pos_of_dvd an hrd).ne'
  by_contra! hn
  have eq : g ^ a.factorization r = a ^ g.factorization r := by
    apply Nat.eq_of_factorization_eq (pow_ne_zero _ hg.ne') (pow_ne_zero _ an)
    intro p
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm (g.factorization r)]
    exact le_antisymm (hn r p) (hn p r)
  obtain ⟨c,hc,hc'⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hr0) eq
  rw [A c _ hc'.symm, pow_one] at hc'
  rw [← hc'] at hc
  exact h ⟨_,hc⟩

private lemma cancel_minor {X Y U V k t z P Q : ℕ}
    (ht : 0 < t) (h : Y * U < X * V)
    (e₁ : k * P = t * U + z * X) (e₂ : k * Q = t * V + z * Y) :
    k ≤ t * X * V := by
  have eq : k * (Q * X) + t * (Y * U) = k * (P * Y) + t * (X * V) := by
    rw [← mul_assoc k, e₂, ← mul_assoc k, e₁]
    ring
  have lt : P * Y < Q * X := by
    by_contra! bad
    have := Nat.mul_le_mul_left k bad
    have := Nat.mul_lt_mul_of_pos_left h ht
    omega
  have hh := Nat.mul_le_mul_left k lt
  rw [Nat.mul_succ] at hh
  rw [mul_assoc]
  omega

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

private lemma small_step {a g b k s B : ℕ} (A : ∀ c l : ℕ, c ^ l = a → l = 1)
    (hg : 0 < g) (h : ¬Tower a g)
    (bound : ∀ p : ℕ, a.factorization p ≤ B)
    (eq : b ^ k = (∏ x ∈ g.divisors, x) * a ^ s) :
    k^8 ≤ (16*B)^8 * g^5 := by
  have val := transition (base_bound A) hg eq
  obtain ⟨p,q,hm⟩ := minor A hg h
  have ct : 0 < g.divisors.card :=
    card_pos.mpr ⟨g,Nat.mem_divisors.mpr ⟨dvd_rfl,hg.ne'⟩⟩
  have ksmall : k ≤ g.divisors.card * B * g.factorization q := by
    have h₁ := cancel_minor ct hm (val p) (val q)
    exact le_trans (by omega : k ≤ k*2) (h₁.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (bound p))))
  calc
    _ ≤ (g.divisors.card * B * g.factorization q)^8 := Nat.pow_le_pow_left ksmall 8
    _ = (g.divisors.card ^ 2)^4 * B^8 * (g.factorization q)^8 := by ring
    _ ≤ (4*g)^4 * B^8 * (8^8 * g) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_sq g) 4)) (val_eight g q hg)
    _ = _ := by ring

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

/-- Use one threshold on towers and a second, larger threshold elsewhere.
The sharper estimate off towers maps the larger range into the smaller. -/
private lemma next_bound {a g b k s B M : ℕ}
    (A : ∀ c l : ℕ, c ^ l = a → l = 1) (A' : ∀ c l : ℕ, c ^ l = b → l = 1)
    (hg : 0 < g) (hk : 0 < k) (bd : ∀ p : ℕ, a.factorization p ≤ B)
    (hs : s ≤ ∑ e ∈ g.properDivisors, e)
    (eq : b ^ k = (∏ x ∈ g.divisors, x) * a ^ s)
    (hM : (16*B)^16 * 4^5 ≤ M)
    (h : g^2 ≤ 4*M^3 ∧ (Tower a g → g ≤ M)) :
    k^2 ≤ 4*M^3 ∧ (Tower b k → k ≤ M) := by
  by_cases ht : Tower a g
  · obtain ⟨hp,hu⟩ := tower_step A A' hk ht hs eq
    exact ⟨hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h.2 ht) 3)),
      fun hb => (hu hb).trans (h.2 ht)⟩
  have kl : k ≤ M := by
    apply (Nat.pow_le_pow_iff_left (show 16 ≠ 0 by decide)).mp
    calc
      _ = (k^8)^2 := by ring
      _ ≤ ((16*B)^8 * g^5)^2 :=
        Nat.pow_le_pow_left (small_step A hg ht bd eq) 2
      _ = (16*B)^16 * (g^2)^5 := by ring
      _ ≤ (16*B)^16 * (4*M^3)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.1 5)
      _ = ((16*B)^16 * 4^5) * M^15 := by ring
      _ ≤ M * M^15 := Nat.mul_le_mul_right _ hM
      _ = _ := by ring
  refine ⟨?_, fun _ => kl⟩
  have hpos : 0 < M := hk.trans_le kl
  have h₁ := Nat.pow_le_pow_left kl 2
  have h₂ := Nat.pow_le_pow_right hpos (show 2 ≤ 3 by decide)
  omega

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

end BoundedGame

open BoundedGame

theorem OMA.solution : OMA.R_mo_306499_R1_H4_R1_H4_R1.H1 := by
  intro f hf n _
  rintro ⟨K,B,tail⟩
  choose a g A orbit bd using fun i : ℕ => tail (K+i) (Nat.le_add_right _ _)
  have ha (i : ℕ) := base_bound (A i)
  by_cases hz : ∃ i, g i = 0
  · obtain ⟨i,hi⟩ := hz
    have hfix : f 1 = 1 := by simpa using hf (a i) 0 (A i)
    refine ⟨K+i,1,by decide,?_⟩
    rw [Function.iterate_succ_apply', orbit i,hi,pow_zero,hfix]
  have hg (i : ℕ) : 0 < g i := Nat.pos_of_ne_zero (fun h => hz ⟨i,h⟩)
  have trans (i : ℕ) : ∃ s ≤ ∑ e ∈ (g i).properDivisors, e,
      a (i+1) ^ g (i+1) = (∏ x ∈ (g i).divisors, x) * a i ^ s := by
    rw [← orbit, ← Nat.add_assoc, Function.iterate_succ_apply', orbit, hf _ _ (A i)]
    exact decompose (ha i) _
  choose s hs step using trans
  let M := (16*B)^16 * 4^5 + g 0
  have mb : (16*B)^16 * 4^5 ≤ M := Nat.le_add_right _ _
  have bounded (i : ℕ) : (g i)^2 ≤ 4*M^3 ∧ (Tower (a i) (g i) → g i ≤ M) := by
    induction i with
    | zero =>
      have l : g 0 ≤ M := Nat.le_add_left _ _
      have h₁ := Nat.pow_le_pow_left l 2
      have h₂ := Nat.pow_le_pow_right ((hg 0).trans_le l) (show 2 ≤ 3 by decide)
      exact ⟨by omega, fun _ => l⟩
    | succ i ih =>
      exact next_bound (A i) (A (i+1)) (hg i) (hg (i+1)) (bd i)
        (hs i) (step i) mb ih
  let N := a 0 + 4*M^3
  have ub (i : ℕ) : g i ≤ N := by
    have l := (bounded i).1
    have hi := hg i
    dsimp [N]
    nlinarith
  have sup := support ha hg step (show a 0 ≤ N from Nat.le_add_right _ _) ub
  obtain ⟨i,j,lt,eq⟩ := repeat_pair ha ub bd sup
  refine ⟨K+i,j-i,by omega,?_⟩
  rw [show K + i + (j-i) = K+j by omega, orbit j, orbit i, eq]

