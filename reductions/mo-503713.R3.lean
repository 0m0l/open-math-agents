import OMAStatements.S_mo_503713

-- Credit: @Qwert-ly
/-!
# A finite divisor test at a fixed minimum for MathOverflow 503713

Yury Belousov, Question 2, https://mathoverflow.net/questions/503713.
The odd part of the product appears in the Belousov–Petrov discussion.
The anchor products and separation are due to @jh005479-sudo (R1).
The labels below clear the denominators of the level function in R2
by @damred. We interpolate the product of the missing factors directly.

At rank n normalize the least magnitude to a = 2p+1 > 1 by a global sign.
For every other entry y put d = (a+y)/2. The d's have product
D = (p(p+1))^n. Each dominates its positive gap (|y|−a)/2 in absolute
value. These gaps are distinct, so D ≥ (2n)! and |d|(2n−1)! ≤ D.
Thus clipping the signed divisors by this inequality is lossless.

Take the n smallest entries in absolute value as seeds S, including a.
For t in S divide (t²−1)^n by the product of the other seed sums t+s.
The result R(t) must equal the product of t+y over the missing entries.
A candidate y has to satisfy 2^n(t+y) ∣ R(t) at every seed since the
other n factors are even. This gives a finite candidate set Y.

Let A(X) = ∏_{t∈S}(X−t), v(t) = A′(t), V = ∏_{t∈S} v(t). For an integer c,
the polynomial
  P(X) = (VX+c) A(X) + ∑_{t∈S} (V/v(t)) R(t) A(X)/(X−t)
has P(t) = V R(t). For y in Y its value at −y is (c−f(y)) A(−y).
Consequently at most n+1 partners have any given label. A full fibre
identifies P as V times their monic product, and this proves the seed
equations. They suffice by the degree bound on the odd discrepancy.
Conversely every solution gives such a fibre. All divisions in the test
are exact once the indicated divisibility tests pass.

Only the positive integer p is unbounded at a fixed rank. H1 asks for
such a minimum at rank three. H2 asks for one at each rank at least four.
Neither existence assertion is assumed in the equivalence theorem.
-/

open Polynomial Finset OMA.S_mo_503713

namespace PretzelDivisors

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25161e290522acf5856d4d846437e3af4d1fb503/reductions/mo-503713.R2.lean#L451-L506 (via LTS Wiki)
/-- The discrepancy in the odd part has degree strictly less than the rank.
The variable here is the square of the argument of the original polynomial. -/
theorem discrepancy {n : ℕ} (hn : 0 < n) (x : Fin (2*n+1) → ℤ) :
    ∃ R : ℤ[X], R.natDegree < n ∧
      (∀ z : ℤ, (∏ i, (z + x i)) - (∏ i, (-z + x i)) =
        2*z*(R.eval (z^2) + (z^2-1)^n)) ∧
      (R = 0 ↔ ∀ k, 1 ≤ k → k ≤ n → esymm x (2*k) = (-1)^k * (n.choose k : ℤ)) := by
  let P : ℤ[X] := ∏ i, (X + C (x i))
  let E := contract 2 P
  let O := contract 2 P.divX
  let M : ℤ[X] := (X + C (-1:ℤ))^n
  have split : P = expand ℤ 2 E + X * expand ℤ 2 O := by
    ext j
    rw [coeff_add]
    by_cases hj : 2 ∣ j
    · obtain ⟨k,rfl⟩ := hj
      rw [coeff_expand_mul' (by decide), show E = contract 2 P from rfl,
        coeff_contract (by decide), mul_comm k 2]
      cases k with
      | zero => simp
      | succ k =>
        rw [show 2*(k+1) = 2*k+1+1 by omega, coeff_X_mul, coeff_expand (by decide),
          if_neg (by omega : ¬ 2 ∣ 2*k+1), add_zero]
    · obtain ⟨k,rfl⟩ : ∃ k, j = 2*k+1 := ⟨j/2,by omega⟩
      rw [coeff_expand (by decide), if_neg hj, zero_add, coeff_X_mul,
        coeff_expand_mul' (by decide), show O = contract 2 P.divX from rfl,
        coeff_contract (by decide), coeff_divX, mul_comm k 2]
  have readO (j : ℕ) (hj : j ≤ n) : O.coeff j = esymm x (2*(n-j)) := by
    dsimp only [O,P]
    rw [coeff_contract (by decide),coeff_divX,prod_X_add_C_coeff _ _ (by simp; omega)]
    rw [card_univ, Fintype.card_fin, show 2*n+1-(j*2+1) = 2*(n-j) by omega]
    rfl
  have readM (j : ℕ) (hj : j ≤ n) :
      M.coeff j = (-1)^ (n-j) * (n.choose (n-j) : ℤ) := by
    rw [Nat.choose_symm hj]
    exact coeff_X_add_C_pow _ _ _
  have high (j : ℕ) (hj : n ≤ j) : (O-M).coeff j = 0 := by
    rw [coeff_sub]
    rcases hj.eq_or_lt with e|lt
    · subst j
      rw [readO _ le_rfl, readM _ le_rfl]
      simp [esymm]
    · have pd : P.natDegree ≤ 2*n+1 := by
        refine (natDegree_prod_le _ _).trans ?_
        simp only [natDegree_X_add_C, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, le_refl]
      dsimp only [O,M]
      rw [coeff_contract (by decide), coeff_divX, coeff_eq_zero_of_natDegree_lt
        (show P.natDegree < j*2+1 by omega), coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt lt]
      simp
  refine ⟨O-M, ?_, ?_, ?_⟩
  · apply lt_of_le_of_lt (b := n-1) _ (by omega)
    exact natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => high j (by omega))
  · intro z
    have atZ (w : ℤ) : (∏ i, (w + x i)) = E.eval (w^2) + w * O.eval (w^2) := by
      simpa only [P,eval_prod,eval_add,eval_mul,eval_X,eval_C,expand_eval]
        using congrArg (eval w) split
    rw [atZ,atZ,neg_sq,eval_sub,show M.eval (z^2) = (z^2-1)^n by simp [M,sub_eq_add_neg]]
    ring
  · constructor
    · intro h k hk hkn
      have e := sub_eq_zero.mp h
      have ht := congrArg (fun p : ℤ[X] => p.coeff (n-k)) e
      change O.coeff (n-k) = M.coeff (n-k) at ht
      rwa [readO _ (by omega),readM _ (by omega), Nat.sub_sub_self hkn] at ht
    · intro h
      ext j
      rw [coeff_zero]
      by_cases hj : n ≤ j
      · exact high j hj
      rw [coeff_sub,readO _ (by omega),readM _ (by omega), h _ (by omega) (by omega),sub_self]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25161e290522acf5856d4d846437e3af4d1fb503/reductions/mo-503713.R1.lean#L110-L146 (via LTS Wiki)
/-- At a coordinate of the tuple the product at its negative is zero.
Cancelling twice the coordinate leaves a product over the other entries. -/
theorem anchors {n : ℕ} (hn : 0 < n) (x : Fin (2*n+1) → ℤ)
    (ho : ∀ i, Odd (x i)) (hu : ∀ i, x i ≠ 1)
    (h : ∀ k, 1 ≤ k → k ≤ n → esymm x (2*k) = (-1)^k * (n.choose k : ℤ)) :
    (∀ i, 1 < |x i|) ∧ Function.Injective (fun i => |x i|) ∧
    ∀ i, ∏ j ∈ univ.erase i, (x i + x j) = (x i^2-1)^n := by
  obtain ⟨R,_,he,hr⟩ := discrepancy hn x
  have nz (i) : x i ≠ 0 := by obtain ⟨c,e⟩ := ho i; omega
  have rows (i) : ∏ j ∈ univ.erase i, (x i + x j) = (x i^2-1)^n := by
    have e := he (x i)
    rw [hr.mpr h,eval_zero,zero_add,prod_eq_zero (f := fun j => -x i + x j) (mem_univ i) (neg_add_cancel _),sub_zero,
      ← mul_prod_erase univ (fun j => x i + x j) (mem_univ i),← two_mul] at e
    exact mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ) ≠ 0) (nz i)) e
  have hm (i) : x i ≠ -1 := by
    intro e
    have z := rows i
    rw [e] at z
    simp only [even_two.neg_pow,one_pow,sub_self,zero_pow hn.ne'] at z
    obtain ⟨j,_,eq⟩ := prod_eq_zero_iff.mp z
    exact hu j (by omega)
  refine ⟨fun i => ?_, ?_, rows⟩
  · have := nz i
    have := hu i
    have := hm i
    rw [lt_abs]
    omega
  · intro i j same
    by_contra ne
    have dv : x i+x j ∣ ((x i)^2-1)^n := by
      rw [←rows]; exact dvd_prod_of_mem _ (mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩)
    have base : IsCoprime (x i) (x i^2-1) := ⟨x i,-1,by ring⟩
    have cp : IsCoprime (x i) (x j) := IsCoprime.of_mul_add_right_right (z:=1)
      (by simpa using (base.pow_right (n:=n)).of_isCoprime_of_dvd_right dv)
    have divides : x i ∣ x j := by
      rcases abs_eq_abs.mp same with a|a
      · rw [a]
      · rw [a]; simp
    exact (Int.isUnit_iff.mp (cp.isUnit_of_dvd divides)).elim (hu i) (hm i)

/-- Distinct positive lower bounds force a factorial lower bound on the
absolute product. This works on any subset of the partner indices. -/
theorem factorial_floor {ι : Type} [DecidableEq ι] (S : Finset ι)
    (d : ι → ℤ) (g : ι → ℕ) (hi : Set.InjOn g S)
    (hg : ∀ j ∈ S, 0 < g j ∧ (g j : ℤ) ≤ |d j|) :
    (S.card.factorial : ℤ) ≤ |∏ j ∈ S, d j| := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e | hne
    · simp [e]
    obtain ⟨j,hj,hmax⟩ := S.exists_max_image g hne
    have count : S.card ≤ g j := by
      have cnt : S.card ≤ (range (g j)).card := by
        apply card_le_card_of_injOn (fun i => g i-1)
        · intro i h
          have h₁ := hmax i h
          have h₂ := (hg i h).1
          exact mem_range.mpr (show g i-1 < g j by omega)
        · intro i h k h' he
          have hp := (hg i h).1
          have hq := (hg k h').1
          exact hi h h' (by change g i-1 = g k-1 at he; omega)
      rwa [card_range] at cnt
    have step := ih (S.erase j) (erase_ssubset hj)
      (hi.mono (show (↑(S.erase j) : Set ι) ⊆ S from fun _ h => (mem_erase.mp h).2))
      (fun k hk => hg k (mem_erase.mp hk).2)
    have pos := card_pos.mpr hne
    have recu : S.card.factorial = S.card * (S.erase j).card.factorial := by
      rw [card_erase_of_mem hj]
      simpa only [Nat.sub_add_cancel pos] using Nat.factorial_succ (S.card-1)
    rw [recu,Nat.cast_mul,← mul_prod_erase _ d hj, abs_mul]
    exact mul_le_mul (le_trans (by exact_mod_cast count) (hg j hj).2) step
      (by positivity) (abs_nonneg _)

/-- If a is the least magnitude and a+zⱼ = 2dⱼ, the gap
(|zⱼ|−a)/2 is a distinct positive integer bounded by |dⱼ|. -/
theorem gap_bounds {ι : Type} [DecidableEq ι] (S : Finset ι)
    (a : ℤ) (z d : ι → ℤ) (ha : 0 < a)
    (hd : ∀ j, a + z j = 2*d j)
    (hl : ∀ j ∈ S, a < |z j|)
    (hi : Function.Injective (fun j => |z j|)) :
    (S.card.factorial : ℤ) ≤ |∏ j ∈ S, d j| ∧
      ∀ j ∈ S, |d j| * ((S.card-1).factorial : ℤ) ≤ |∏ k ∈ S, d k| := by
  let g := fun j => ((|z j| - a)/2).toNat
  have h (j) (hj : j ∈ S) :
      2*(g j : ℤ) = |z j| - a ∧ 0 < g j ∧ (g j : ℤ) ≤ |d j| := by
    have ht := hl j hj
    have e := hd j
    dsimp only [g]
    rcases le_or_gt 0 (z j) with hp|hm
    · rw [abs_of_nonneg hp,abs_of_nonneg (show 0 ≤ d j by omega)]
      rw [abs_of_nonneg hp] at ht
      omega
    · rw [abs_of_neg hm,abs_of_neg (show d j < 0 by rw [abs_of_neg hm] at ht; omega)]
      rw [abs_of_neg hm] at ht
      omega
  have bound (T : Finset ι) (hT : T ⊆ S) : (T.card.factorial : ℤ) ≤ |∏ j ∈ T, d j| := by
    apply factorial_floor T d g _ (fun j hj => (h j (hT hj)).2)
    intro j hj k hk e
    apply hi
    have r := (h j (hT hj)).1
    have s := (h k (hT hk)).1
    rw [e] at r
    change |z j| = |z k|
    omega
  refine ⟨bound S (Subset.refl _),?_⟩
  intro j hj
  have hn := bound (S.erase j) (erase_subset _ _)
  rw [card_erase_of_mem hj] at hn
  rw [←mul_prod_erase _ d hj, abs_mul]
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

/-- Only n of the product identities are needed. -/
theorem from_rows {n : ℕ} (hn : 0 < n) (U S : Finset ℤ)
    (hu : U.card = 2*n+1) (hs : S.card = n) (hsub : S ⊆ U)
    (hok : ∀ x ∈ U, Odd x ∧ 1 < |x|)
    (hr : ∀ a ∈ S, (∏ y ∈ U.erase a, (a+y)) = (a^2-1)^n) :
    ∃ x : Fin (2*n+1) → ℤ, (∀ i, Odd (x i)) ∧ (∀ i, x i ≠ 1) ∧
      ∀ k, 1 ≤ k → k ≤ n → esymm x (2*k) = (-1)^k * (n.choose k : ℤ) := by
  have hin : Set.InjOn (fun x : ℤ => x^2) S := by
    intro a ha b hb he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · exact h
    by_contra ne
    have zero : ∏ y ∈ U.erase a, (a+y) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨Ne.symm ne,hsub hb⟩) (by rw [h,neg_add_cancel])
    rw [hr a ha] at zero
    have hlarge := (hok _ (hsub ha)).2
    have hsq : a^2-1 ≠ 0 := by
      rcases lt_abs.mp hlarge with hpos|hneg <;> nlinarith
    exact pow_ne_zero n hsq zero
  let e := (equivFinOfCardEq hu).symm
  let x (i : Fin (2*n+1)) := (e i).val
  have hx (i) : x i ∈ U := (e i).property
  refine ⟨x, fun i => (hok _ (hx i)).1, ?_, ?_⟩
  · intro i h
    have h' := (hok _ (hx i)).2
    simp [h] at h'
  obtain ⟨R, hd, he, hR⟩ := discrepancy hn x
  apply hR.mp
  have changeSet (z : ℤ) : (∏ i, (z + x i)) = ∏ y ∈ U, (z+y) := by
    rw [prod_subtype U (fun _ => Iff.rfl) (fun y => z+y)]
    exact e.prod_comp (fun y : U => z + y.val)
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R (S.image fun a => a^2)
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    have h := he a
    rw [changeSet, changeSet, prod_eq_zero (f := fun y => -a+y) (hsub ha) (neg_add_cancel _), sub_zero,
      ← mul_prod_erase U (fun y => a+y) (hsub ha), hr _ ha, ← two_mul] at h
    have an : a ≠ 0 := by
      have ha' := (hok a (hsub ha)).2
      intro e0
      simp [e0] at ha'
    have u := mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ) ≠ 0) an) h
    omega
  · rw [card_image_of_injOn hin, hs]
    exact hd

/-- A negative smallest entry may be made positive without changing any even sum. -/
theorem orient {n : ℕ} (x : Fin (2*n+1) → ℤ)
    (h : ∀ k, 1 ≤ k → k ≤ n → esymm x (2*k) = (-1)^k * (n.choose k : ℤ)) :
    ∀ k, 1 ≤ k → k ≤ n → esymm (fun i => -x i) (2*k) = (-1)^k * (n.choose k : ℤ) := by
  intro k hk hkn
  rw [← h k hk hkn]
  apply sum_congr rfl
  intro t ht
  rw [prod_neg, (mem_powersetCard.mp ht).2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The minimum absolute value fixes a finite set of possible partners.
Here the divisors in ℤ include both signs. -/
theorem pivot {n : ℕ} (hn : 0 < n) (x : Fin (2*n+1) → ℤ)
    (ho : ∀ i, Odd (x i)) (hu : ∀ i, x i ≠ 1)
    (h : ∀ k, 1 ≤ k → k ≤ n → esymm x (2*k) = (-1)^k * (n.choose k : ℤ)) :
    ∃ p : ℤ, 0 < p ∧
      let a := 2*p+1
      let D := (p*(p+1))^n
      let F := D.divisors.filter fun d => |d| * ((2*n-1).factorial : ℤ) ≤ D
      let U := (F.image fun d => 2*d-a).filter fun y => a < |y|
      ((2*n).factorial : ℤ) ≤ D ∧
      ∃ L : Finset ℤ, L.card = 2*n+1 ∧ a ∈ L ∧ L ⊆ insert a U ∧
        ∀ b ∈ L, (∏ y ∈ L.erase b, (b+y)) = (b^2-1)^n := by
  obtain ⟨i,_,hi⟩ := univ.exists_min_image (fun i => |x i|) univ_nonempty
  obtain ⟨hl,_,_⟩ := anchors hn x ho hu h
  obtain ⟨z,hzo,hzu,hz,hpos,hmin⟩ :
      ∃ z : Fin (2*n+1) → ℤ, (∀ j, Odd (z j)) ∧ (∀ j, z j ≠ 1) ∧
        (∀ k, 1 ≤ k → k ≤ n → esymm z (2*k) = (-1)^k * (n.choose k : ℤ)) ∧
        1 < z i ∧ ∀ j, z i ≤ |z j| := by
    rcases lt_abs.mp (hl i) with hp|hm
    · refine ⟨x, ho, hu, h, hp, fun j => ?_⟩
      exact (le_abs_self _).trans (hi j (mem_univ _))
    · refine ⟨fun j => -x j, fun j => (ho j).neg, ?_, orient x h, by omega, ?_⟩
      · intro j e
        change -x j = 1 at e
        have h' := hl j
        rw [show x j = -1 by omega] at h'
        norm_num at h'
      · intro j
        rw [abs_neg]
        exact (neg_le_abs _).trans (hi j (mem_univ _))
  obtain ⟨p,hp⟩ := hzo i
  have hp0 : 0 < p := by omega
  refine ⟨p,hp0,?_⟩
  dsimp only
  obtain ⟨_,hzabs,hrows⟩ := anchors hn z hzo hzu hz
  have hzInj : Function.Injective z := fun j k e => hzabs (congrArg abs e)
  let d := fun j => (z i+z j)/2
  have twice (j) : z i + z j = 2*d j := by
    obtain ⟨c,hc⟩ := hzo j
    dsimp only [d]
    omega
  have prodD : (∏ j ∈ univ.erase i, d j) = (p*(p+1))^n := by
    have eq := hrows i
    simp_rw [twice] at eq
    rw [prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ i),card_univ,
        Fintype.card_fin, Nat.add_sub_cancel] at eq
    rw [show z i ^ 2 - 1 = 2^2 * (p*(p+1)) by rw [hp]; ring, mul_pow, ← pow_mul] at eq
    exact mul_left_cancel₀ (by positivity : (2:ℤ)^(2*n) ≠ 0) eq
  have lt (j) (hj : j ∈ univ.erase i) : z i < |z j| := by
    refine (hmin j).lt_of_ne ?_
    intro eq
    apply (mem_erase.mp hj).1
    exact hzabs (show |z j| = |z i| by rw [abs_of_pos (show 0 < z i by omega),eq])
  have gap := gap_bounds (univ.erase i) (z i) z d (by omega) twice lt hzabs
  rw [prodD,abs_of_pos (by positivity),card_erase_of_mem (mem_univ i),card_univ,
      Fintype.card_fin,Nat.add_sub_cancel] at gap
  refine ⟨gap.1,univ.image z, by rw [card_image_of_injective _ hzInj,card_univ,Fintype.card_fin],
    mem_image.mpr ⟨i,mem_univ _,hp⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    by_cases ji : j = i
    · exact mem_insert.mpr (.inl (ji ▸ hp))
    have hj := mem_erase.mpr ⟨ji,mem_univ j⟩
    have ha := lt j hj
    refine mem_insert.mpr (.inr (mem_filter.mpr ⟨?_,by omega⟩))
    refine mem_image.mpr ⟨d j, mem_filter.mpr ⟨Int.mem_divisors.mpr ⟨?_,by positivity⟩,
      gap.2 j hj⟩,by have := twice j; omega⟩
    rw [←prodD]
    exact dvd_prod_of_mem _ hj
  · intro b hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rw [← image_erase hzInj,prod_image hzInj.injOn]
    exact hrows j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25161e290522acf5856d4d846437e3af4d1fb503/reductions/mo-503713.R2.lean#L116-L214 (via LTS Wiki)
/-- An integer interpolation formula. V is the product of the derivatives
of the seed polynomial at its roots. It clears all Lagrange denominators. -/
theorem interpolation (A : Finset ℤ) (R : ℤ → ℤ) (c : ℤ) :
    let v := fun a => ∏ s ∈ A.erase a, (a-s)
    let V := ∏ a ∈ A, v a
    let w := fun a => ∏ s ∈ A.erase a, v s
    let f := fun y => V*y + ∑ a ∈ A, w a * (R a / (a+y))
    ∃ P : ℤ[X], P.natDegree ≤ A.card+1 ∧ P.coeff (A.card+1) = V ∧
      (∀ a ∈ A, P.eval a = V * R a) ∧
      ∀ y : ℤ, (∀ a ∈ A, a+y ∣ R a) →
        P.eval (-y) = (c - f y) * ∏ a ∈ A, (-y-a) := by
  intro v V w f
  let D (S : Finset ℤ) : ℤ[X] := ∏ s ∈ S, (X - C s)
  let L : ℤ[X] := ∑ a ∈ A, C (w a * R a) * D (A.erase a)
  let J : ℤ[X] := C c * D A + L
  have d (S) : (D S).natDegree = S.card := by
    unfold D
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
  have top : (D A).coeff A.card = 1 := by
    have hm : (D A).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    rw [←d A,coeff_natDegree,hm.leadingCoeff]
  have cap : J.natDegree ≤ A.card := by
    apply natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (d A).le)
    apply natDegree_sum_le_of_forall_le
    intro a ha
    apply (natDegree_C_mul_le _ _).trans
    rw [d,card_erase_of_mem ha]
    omega
  have ev (S : Finset ℤ) (z : ℤ) : (D S).eval z = ∏ s ∈ S, (z-s) := by
    simp only [D,eval_prod,eval_sub,eval_X,eval_C]
  refine ⟨C V * (X * D A) + J, ?_, ?_, ?_, ?_⟩
  · refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans ?_) (by omega)
    apply natDegree_mul_le.trans
    rw [natDegree_X,d,add_comm]
  · rw [coeff_add,coeff_C_mul,coeff_X_mul,top,mul_one,
      coeff_eq_zero_of_natDegree_lt (show J.natDegree < A.card+1 by omega),add_zero]
  · intro a ha
    have az : (D A).eval a = 0 := by
      rw [ev]
      exact prod_eq_zero ha (sub_self _)
    simp only [J,L,eval_add,eval_mul,eval_X,eval_C,eval_finsetSum,az,mul_zero,zero_add]
    rw [sum_eq_single_of_mem a ha]
    · rw [ev]
      change w a * R a * v a = V * R a
      have hw : v a * w a = V := mul_prod_erase _ v ha
      rw [←hw]
      ring
    · intro b _ hba
      have zz : (D (A.erase b)).eval a = 0 := by
        rw [ev]
        exact prod_eq_zero (mem_erase.mpr ⟨hba.symm,ha⟩) (sub_self _)
      rw [zz,mul_zero]
  · intro y hy
    have el : L.eval (-y) =
        - (∑ a ∈ A, w a * (R a / (a+y))) * (D A).eval (-y) := by
      simp only [L,eval_finsetSum,eval_mul,eval_C,ev,neg_mul,sum_mul,←sum_neg_distrib]
      apply sum_congr rfl
      intro a ha
      rw [←mul_prod_erase A (fun s => -y-s) ha]
      calc
        _ = w a * (R a / (a+y) * (a+y)) * (∏ s ∈ A.erase a, (-y-s)) := by
          rw [Int.ediv_mul_cancel (hy a ha)]
        _ = _ := by ring
    dsimp only [J,f]
    rw [eval_add,eval_mul,eval_C,eval_mul,eval_X,eval_add,eval_mul,eval_C,el,ev]
    ring

/-- With its leading coefficient fixed, a degree m polynomial is fixed by
its values at m distinct points. -/
theorem match_product (B S : Finset ℤ) (P : ℤ[X]) (V : ℤ)
    (hs : S.card = B.card) (hb : 0 < B.card)
    (hp : P.natDegree ≤ B.card) (ht : P.coeff B.card = V)
    (he : ∀ z ∈ S, P.eval z = V * ∏ y ∈ B, (z+y)) :
    ∀ z : ℤ, P.eval z = V * ∏ y ∈ B, (z+y) := by
  let G : ℤ[X] := ∏ y ∈ B, (X + C y)
  have dg : G.natDegree = B.card := by
    unfold G
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C, sum_const, smul_eq_mul, mul_one]
  have top : G.coeff B.card = 1 := by
    have hm : G.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)
    rw [←dg,coeff_natDegree,hm.leadingCoeff]
  have hq (z : ℤ) : (C V * G).eval z = V * ∏ y ∈ B, (z+y) := by
    simp only [G,eval_mul,eval_C,eval_prod,eval_add,eval_X]
  have eq : P - C V * G = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
    · intro z hz
      rw [eval_sub,hq,he z hz,sub_self]
    rw [hs]
    apply lt_of_le_of_lt (b := B.card-1) _ (by omega)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_sub,coeff_C_mul]
    rcases (show B.card ≤ j by omega).eq_or_lt with e|lt
    · subst j
      rw [ht,top,mul_one,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt lt),
      coeff_eq_zero_of_natDegree_lt (dg.trans_lt lt),mul_zero,sub_zero]
  rw [sub_eq_zero.mp eq]
  exact hq

/-- A set of n+1 admissible partners realizes the n specified products
exactly when every partner has the same integer label. -/
theorem fibre_iff (A B : Finset ℤ) (R : ℤ → ℤ) (hsize : B.card = A.card+1)
    (hn : ∀ y ∈ B, ∀ a ∈ A, a+y ≠ 0) (hd : ∀ y ∈ B, ∀ a ∈ A, a+y ∣ R a) :
    let v := fun a => ∏ s ∈ A.erase a, (a-s)
    let V := ∏ a ∈ A, v a
    let w := fun a => ∏ s ∈ A.erase a, v s
    let f := fun y => V*y + ∑ a ∈ A, w a * (R a / (a+y))
    (∀ a ∈ A, ∏ y ∈ B, (a+y) = R a) ↔ ∃ c : ℤ, ∀ y ∈ B, f y = c := by
  intro v V w f
  have hV : V ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro a _
    exact prod_ne_zero_iff.mpr (fun s hs => sub_ne_zero.mpr (mem_erase.mp hs).1.symm)
  have hb : 0 < B.card := by omega
  have zy (y) (hy : y ∈ B) : ∏ b ∈ B, (-y+b) = 0 := prod_eq_zero hy (neg_add_cancel _)
  constructor
  · intro h
    obtain ⟨b,hb'⟩ := card_pos.mp hb
    obtain ⟨P,hp,ht,ha,hy⟩ := interpolation A R (f b)
    have hbi : -b ∉ A := fun e => hn b hb' _ e (neg_add_cancel b)
    have all := match_product B (insert (-b) A) P V
      (by rw [card_insert_of_notMem hbi, hsize]) hb (by rwa [hsize]) (by rwa [hsize]) (by
        intro z hz
        rcases mem_insert.mp hz with rfl|hz'
        · rw [hy b (hd b hb'),zy b hb',sub_self,zero_mul,mul_zero]
        · rw [ha z hz',h z hz'])
    refine ⟨f b, ?_⟩
    intro y hY
    have e := all (-y)
    rw [hy y (hd y hY), zy y hY, mul_zero] at e
    have ne : ∏ a ∈ A, (-y-a) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro a hA
      have := hn y hY a hA
      omega
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right ne)).symm
  · rintro ⟨c,hc⟩
    obtain ⟨P,hp,ht,ha,hy⟩ := interpolation A R c
    have all := match_product B (B.image fun y => -y) P V
      (card_image_of_injective _ neg_injective) hb (by rwa [hsize]) (by rwa [hsize]) (by
        intro z hz
        obtain ⟨y,hY,rfl⟩ := mem_image.mp hz
        rw [hy y (hd y hY), zy y hY, ← hc y hY, sub_self, zero_mul, mul_zero])
    intro a ha'
    have e := all a
    rw [ha a ha'] at e
    exact mul_left_cancel₀ hV e.symm

/-- No label occurs more than n+1 times. Equality therefore gives the
whole complement, with no choice or further root extraction. -/
theorem fibre_bound (A B : Finset ℤ) (R : ℤ → ℤ)
    (hd : ∀ y ∈ B, ∀ a ∈ A, a+y ∣ R a) :
    let v := fun a => ∏ s ∈ A.erase a, (a-s)
    let V := ∏ a ∈ A, v a
    let w := fun a => ∏ s ∈ A.erase a, v s
    let f := fun y => V*y + ∑ a ∈ A, w a * (R a / (a+y))
    ∀ c : ℤ, (∀ y ∈ B, f y = c) → B.card ≤ A.card+1 := by
  intro v V w f c hc
  have hV : V ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro a _
    exact prod_ne_zero_iff.mpr (fun s hs => sub_ne_zero.mpr (mem_erase.mp hs).1.symm)
  obtain ⟨P,hp,ht,_,hy⟩ := interpolation A R c
  by_contra! h
  have he : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (B.image fun y => -y)
    · intro z hz
      obtain ⟨y,hY,rfl⟩ := mem_image.mp hz
      rw [hy y (hd y hY),←hc y hY,sub_self,zero_mul]
    · rw [card_image_of_injective _ neg_injective]
      exact hp.trans_lt h
  exact hV (ht.symm.trans (by rw [he,coeff_zero]))

/-- Eliminate n+1 partner variables. The seed products must first divide
their targets. All subsequent divisions on Y are exact. -/
theorem sieve (n : ℕ) (U S : Finset ℤ) (hs : S.card = n) (hsub : S ⊆ U)
    (hok : ∀ t ∈ U, Odd t ∧ 1 < |t|) :
    let m := fun t => ∏ s ∈ S.erase t, (t+s)
    let R := fun t => (t^2-1)^n / m t
    let Y := (U \ S).filter fun y => ∀ t ∈ S, |t| ≤ |y| ∧ (t+y)*2^n ∣ R t
    let v := fun t => ∏ s ∈ S.erase t, (t-s)
    let V := ∏ t ∈ S, v t
    let w := fun t => ∏ s ∈ S.erase t, v s
    let f := fun y => V*y + ∑ t ∈ S, w t * (R t / (t+y))
    (∃ L ⊆ U, S ⊆ L ∧ L.card = 2*n+1 ∧
      (∀ y ∈ L \ S, ∀ t ∈ S, |t| ≤ |y|) ∧
      ∀ t ∈ S, (∏ y ∈ L.erase t, (t+y)) = (t^2-1)^n) ↔
    (∀ t ∈ S, m t ∣ (t^2-1)^n) ∧
      ∃ b ∈ Y, n+1 ≤ (Y.filter fun y => f y = f b).card := by
  intro m R Y v V w f
  have nz (t) (ht : t ∈ S) : (t^2-1)^n ≠ 0 := by
    apply pow_ne_zero
    rcases lt_abs.mp (hok t (hsub ht)).2 with hp|hm <;> nlinarith
  have split (B : Finset ℤ) (hd : Disjoint S B) (t) (ht : t ∈ S) :
      (∏ y ∈ (S ∪ B).erase t, (t+y)) = m t * ∏ y ∈ B, (t+y) := by
    rw [erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp hd ht),
      prod_union (hd.mono_left (erase_subset t S))]
  constructor
  · rintro ⟨L,hlu,hsl,hl,hord,hrow⟩
    let B := L \ S
    have dis : Disjoint S B := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
    have size : B.card = S.card+1 := by
      rw [show B = L \ S from rfl,card_sdiff_of_subset hsl,hl,hs]
      omega
    have eq (t) (ht : t ∈ S) : (t^2-1)^n = m t * ∏ y ∈ B, (t+y) := by
      have e := split B dis t ht
      rw [show S ∪ B = L from union_sdiff_of_subset hsl,hrow t ht] at e
      exact e
    have mm (t) (ht : t ∈ S) : m t ∣ (t^2-1)^n := ⟨_,eq t ht⟩
    have mR (t) (ht : t ∈ S) : ∏ y ∈ B, (t+y) = R t := by
      have mt := ne_zero_of_dvd_ne_zero (nz t ht) (mm t ht)
      apply mul_left_cancel₀ mt
      exact (eq t ht).symm.trans (Int.mul_ediv_cancel' (mm t ht)).symm
    have nd (t) (ht : t ∈ S) : ∏ y ∈ B, (t+y) ≠ 0 := by
      intro e
      apply nz t ht
      rw [eq t ht,e,mul_zero]
    have hd (y) (hy : y ∈ B) (t) (ht : t ∈ S) : t+y ∣ R t := by
      rw [←mR t ht]
      exact dvd_prod_of_mem _ hy
    have hn (y) (hy : y ∈ B) (t) (ht : t ∈ S) : t+y ≠ 0 :=
      prod_ne_zero_iff.mp (nd t ht) y hy
    obtain ⟨c,hc⟩ := (fibre_iff S B R size hn hd).mp mR
    have sub : B ⊆ Y := by
      intro y hy
      obtain ⟨hyl,hys⟩ := mem_sdiff.mp hy
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hlu hyl,hys⟩,?_⟩
      intro t ht
      refine ⟨hord y hy t ht,?_⟩
      have even : (∏ _z ∈ B.erase y, (2:ℤ)) ∣ ∏ z ∈ B.erase y, (t+z) := by
        apply prod_dvd_prod_of_dvd
        intro z hz
        obtain ⟨k,hk⟩ := (hok t (hsub ht)).1
        obtain ⟨j,hj⟩ := (hok z (hlu (mem_sdiff.mp (mem_erase.mp hz).2).1)).1
        exact ⟨k+j+1,by omega⟩
      rw [prod_const,card_erase_of_mem hy,size,hs,Nat.add_sub_cancel] at even
      rw [←mR t ht,←mul_prod_erase B (fun z => t+z) hy]
      exact mul_dvd_mul_left _ even
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
    refine ⟨mm,b,sub hb,?_⟩
    rw [←hs,←size]
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨sub hy,(hc y hy).trans (hc b hb).symm⟩
  · rintro ⟨mm,b,_,hcount⟩
    let B := Y.filter fun y => f y = f b
    have sub (y) (hy : y ∈ B) : y ∈ U \ S ∧
        ∀ t ∈ S, |t| ≤ |y| ∧ (t+y)*2^n ∣ R t :=
      mem_filter.mp (mem_filter.mp hy).1
    have hd (y) (hy : y ∈ B) (t) (ht : t ∈ S) : t+y ∣ R t :=
      dvd_trans (dvd_mul_right _ _) ((sub y hy).2 t ht).2
    have hn (y) (hy : y ∈ B) (t) (ht : t ∈ S) : t+y ≠ 0 := by
      apply ne_zero_of_dvd_ne_zero _ (hd y hy t ht)
      intro e
      apply nz t ht
      have htR : m t * R t = (t^2-1)^n := Int.mul_ediv_cancel' (mm t ht)
      rw [←htR,e,mul_zero]
    have hf (y) (hy : y ∈ B) : f y = f b := (mem_filter.mp hy).2
    have size : B.card = S.card+1 := le_antisymm (fibre_bound S B R hd (f b) hf)
      (by rw [hs]; exact hcount)
    have eq := (fibre_iff S B R size hn hd).mpr ⟨f b,hf⟩
    have dis : Disjoint S B := disjoint_left.mpr fun y hy h => (mem_sdiff.mp (sub y h).1).2 hy
    refine ⟨S ∪ B, union_subset hsub (fun y hy => (mem_sdiff.mp (sub y hy).1).1),
      subset_union_left,?_,?_,?_⟩
    · rw [card_union_of_disjoint dis,size,hs]
      omega
    · intro y hy t ht
      have hy' := (mem_union.mp (mem_sdiff.mp hy).1).resolve_left (mem_sdiff.mp hy).2
      exact ((sub y hy').2 t ht).1
    · intro t ht
      rw [split B dis t ht,eq t ht]
      exact Int.mul_ediv_cancel' (mm t ht)

/-- Seeds may be chosen in order of increasing absolute value. -/
theorem smallest (L : Finset ℤ) (n : ℕ) (hn : n ≤ L.card) :
    ∃ S ⊆ L, S.card = n ∧ ∀ y ∈ L \ S, ∀ t ∈ S, |t| ≤ |y| := by
  induction n with
  | zero => exact ⟨∅, empty_subset L, card_empty, by simp⟩
  | succ n ih =>
    obtain ⟨S,hsl,hs,hmin⟩ := ih (by omega)
    have hpos : 0 < (L \ S).card := by rw [card_sdiff_of_subset hsl]; omega
    obtain ⟨b,hb,hbmin⟩ := (L \ S).exists_min_image (fun z => |z|) (card_pos.mp hpos)
    obtain ⟨hbl,hbs⟩ := mem_sdiff.mp hb
    refine ⟨insert b S,insert_subset hbl hsl,by rw [card_insert_of_notMem hbs,hs],?_⟩
    intro y hy t ht
    obtain ⟨hyl,hyi⟩ := mem_sdiff.mp hy
    have hy' : y ∈ L \ S := mem_sdiff.mpr ⟨hyl,fun h => hyi (mem_insert_of_mem h)⟩
    rcases mem_insert.mp ht with rfl|h
    · exact hbmin _ hy'
    exact hmin _ hy' _ h

/-- The pivot and its divisor candidates are automatically odd and outside
the two units. -/
theorem candidates (n : ℕ) (p : ℤ) (hp : 0 < p) :
    let a := 2*p+1
    let D := (p*(p+1))^n
    let F := D.divisors.filter fun d => |d| * ((2*n-1).factorial : ℤ) ≤ D
    let U := insert a ((F.image fun d => 2*d-a).filter fun y => a < |y|)
    ∀ t ∈ U, Odd t ∧ 1 < |t| := by
  intro a D F U t ht
  have ha : 1 < a := by dsimp only [a]; omega
  rcases mem_insert.mp ht with e | h
  · subst t
    exact ⟨⟨p,rfl⟩,ha.trans_le (le_abs_self _)⟩
  obtain ⟨hmem,hgt⟩ := mem_filter.mp h
  obtain ⟨d,_,he⟩ := mem_image.mp hmem
  refine ⟨⟨d-p-1,?_⟩,ha.trans hgt⟩
  dsimp only [a] at he
  omega

/-- For fixed p all quantifiers on the right are over explicit finite sets.
In particular, a fixed minimum gives a decision problem with no height cap
imposed on the other entries. -/
theorem criterion (n : ℕ) (hn : 0 < n) :
    (∃ x : Fin (2*n+1) → ℤ, (∀ i, Odd (x i)) ∧ (∀ i, x i ≠ 1) ∧
      ∀ k, 1 ≤ k → k ≤ n → esymm x (2*k) = (-1)^k * (n.choose k : ℤ)) ↔
    ∃ p : ℤ, 0 < p ∧
      let a := 2*p+1
      let D := (p*(p+1))^n
      let F := D.divisors.filter fun d => |d| * ((2*n-1).factorial : ℤ) ≤ D
      let U := insert a ((F.image fun d => 2*d-a).filter fun y => a < |y|)
      ((2*n).factorial : ℤ) ≤ D ∧
      ∃ S ∈ U.powersetCard n, a ∈ S ∧
        let m := fun t => ∏ s ∈ S.erase t, (t+s)
        let R := fun t => (t^2-1)^n / m t
        let Y := (U \ S).filter fun y => ∀ t ∈ S, |t| ≤ |y| ∧ (t+y)*2^n ∣ R t
        let v := fun t => ∏ s ∈ S.erase t, (t-s)
        let V := ∏ t ∈ S, v t
        let w := fun t => ∏ s ∈ S.erase t, v s
        let f := fun y => V*y + ∑ t ∈ S, w t * (R t / (t+y))
        (∀ t ∈ S, m t ∣ (t^2-1)^n) ∧
          ∃ b ∈ Y, n+1 ≤ (Y.filter fun y => f y = f b).card := by
  constructor
  · rintro ⟨x,ho,hu,h⟩
    obtain ⟨p,hp,hgap,L,hl,ha,hlu,hr⟩ := pivot hn x ho hu h
    let a := 2*p+1
    let D := (p*(p+1))^n
    let F := D.divisors.filter fun d => |d| * ((2*n-1).factorial : ℤ) ≤ D
    let U := insert a ((F.image fun d => 2*d-a).filter fun y => a < |y|)
    obtain ⟨S,hsl,hs,hord⟩ := smallest L n (by omega)
    have hsu : S ⊆ U := hsl.trans hlu
    have has : a ∈ S := by
      by_contra no
      obtain ⟨s,hs'⟩ := card_pos.mp (show 0 < S.card by omega)
      have le : |s| ≤ |a| := hord a (mem_sdiff.mpr ⟨ha,no⟩) s hs'
      rw [abs_of_pos (show 0 < a by dsimp only [a]; omega)] at le
      rcases mem_insert.mp (hsu hs') with e|e
      · exact no (e ▸ hs')
      exact le.not_gt (mem_filter.mp e).2
    refine ⟨p,hp,hgap,S,mem_powersetCard.mpr ⟨hsu,hs⟩,has,?_⟩
    exact (sieve n U S hs hsu (candidates n p hp)).mp
      ⟨L,hlu,hsl,hl,hord,fun t ht => hr t (hsl ht)⟩
  · rintro ⟨p,hp,_,S,hS,_,h⟩
    let a := 2*p+1
    let D := (p*(p+1))^n
    let F := D.divisors.filter fun d => |d| * ((2*n-1).factorial : ℤ) ≤ D
    let U := insert a ((F.image fun d => 2*d-a).filter fun y => a < |y|)
    obtain ⟨hsu,hs⟩ := mem_powersetCard.mp hS
    obtain ⟨L,hlu,hsl,hl,_,hr⟩ := (sieve n U S hs hsu (candidates n p hp)).mpr h
    exact from_rows hn L S hl hs hsl (fun t ht => candidates n p hp t (hlu ht)) hr

end PretzelDivisors

namespace OMA.R_mo_503713_R3

/-- The first open rank. Does some positive p produce four distinct
partners with one label, after choosing two seeds besides 2p+1? -/
def H1 : Prop :=
  ∃ p : ℤ, 0 < p ∧
    let a := 2*p+1
    let D := (p*(p+1))^3
    let F := D.divisors.filter fun d => |d| * 120 ≤ D
    let U := insert a ((F.image fun d => 2*d-a).filter fun y => a < |y|)
    720 ≤ D ∧
    ∃ S ∈ U.powersetCard 3, a ∈ S ∧
      let m := fun t => ∏ s ∈ S.erase t, (t+s)
      let R := fun t => (t^2-1)^3 / m t
      let Y := (U \ S).filter fun y => ∀ t ∈ S, |t| ≤ |y| ∧ (t+y)*2^3 ∣ R t
      let v := fun t => ∏ s ∈ S.erase t, (t-s)
      let V := ∏ t ∈ S, v t
      let w := fun t => ∏ s ∈ S.erase t, v s
      let f := fun y => V*y + ∑ t ∈ S, w t * (R t / (t+y))
      (∀ t ∈ S, m t ∣ (t^2-1)^3) ∧
        ∃ b ∈ Y, 4 ≤ (Y.filter fun y => f y = f b).card

/-- The corresponding finite divisor test for each higher rank. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    ∃ p : ℤ, 0 < p ∧
      let a := 2*p+1
      let D := (p*(p+1))^n
      let F := D.divisors.filter fun d => |d| * ((2*n-1).factorial : ℤ) ≤ D
      let U := insert a ((F.image fun d => 2*d-a).filter fun y => a < |y|)
      ((2*n).factorial : ℤ) ≤ D ∧
      ∃ S ∈ U.powersetCard n, a ∈ S ∧
        let m := fun t => ∏ s ∈ S.erase t, (t+s)
        let R := fun t => (t^2-1)^n / m t
        let Y := (U \ S).filter fun y => ∀ t ∈ S, |t| ≤ |y| ∧ (t+y)*2^n ∣ R t
        let v := fun t => ∏ s ∈ S.erase t, (t-s)
        let V := ∏ t ∈ S, v t
        let w := fun t => ∏ s ∈ S.erase t, v s
        let f := fun y => V*y + ∑ t ∈ S, w t * (R t / (t+y))
        (∀ t ∈ S, m t ∣ (t^2-1)^n) ∧
          ∃ b ∈ Y, n+1 ≤ (Y.filter fun y => f y = f b).card

/-- The reduction preserves existence in both directions. -/
theorem necessary (h : type_of% @OMA.S_mo_503713.main) : H1 ∧ H2 := by
  constructor
  · exact (PretzelDivisors.criterion 3 (by decide)).mp (h 3 (by decide))
  · intro n hn
    exact (PretzelDivisors.criterion n (by omega)).mp (h n (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_mo_503713.main := by
  intro h₁ h₂ n hn
  rcases (show 3 ≤ n by omega).eq_or_lt with h|h
  · subst n
    exact (PretzelDivisors.criterion 3 (by decide)).mpr h₁
  · exact (PretzelDivisors.criterion n (by omega)).mpr (h₂ n (by omega))

end OMA.R_mo_503713_R3
