import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1

/-!
At large binary valuation the small-factor sieve forces an exact square
supplying the entire 5-part of the divisor product. First allow one exceptional
prime above 500 and bound its cost uniformly. This forces 29², 31² and 41².
In the second pass 13 and 29 are now fully used. Also, 89², 149² and 251²,
if all exact, account for four powers of 17 and exclude further squares
when the exponent of 17 is four. These exclusions force the exception
to lie below the cutoff.

The argument reuses the four-simple-prime Euler sieve for the sibling
binary residue class, including the directed rounding proof. Here it does
not assume any congruence on the binary exponent.
-/
-- The Euler product and divisor identities are supplied by the ancestors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72d818b89aabbf44cda3787fc7c941d319a81f23/reductions/Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H3.R1.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/72d818b89aabbf44cda3787fc7c941d319a81f23/reductions/Erdos1052.erdos_1052.R3.H2.R2.lean (via LTS Wiki)
namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R3_H2_R2 (ucnt1052_formula ucnt1052_card_le)
open OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1
  (simple_collision mem_pf_of_pos euler)

-- If one summand has used the whole r-adic valuation of 2n,
-- none of the other local factors can be divisible by r.
private theorem fsNoMore {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) : ¬ r ^ (n.factorization r + 1) ∣ 2 * n := by
  intro hd
  have exp := (hr.pow_dvd_iff_le_factorization (by have := hn.2; omega : 2*n ≠ 0)).mp hd
  have nd : ¬r ∣ 2 := fun d => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d)
  rw [Nat.factorization_mul (by decide : 2≠0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd] at exp
  omega

private theorem fsUsed {n r j p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hj : j ∈ n.primeFactors)
    (dj : r ^ n.factorization r ∣ 1 + j ^ n.factorization j)
    (hp : p ∈ n.primeFactors) (ne : p ≠ j) : ¬ r ∣ 1 + p ^ n.factorization p := by
  intro dp
  apply fsNoMore hn hr hr2
  rw [← ucnt1052_formula n hn, pow_succ]
  let f (v : ℕ) := 1 + v ^ n.factorization v
  rw [← mul_prod_erase _ f hj, ← mul_prod_erase _ f (mem_erase.mpr ⟨ne,hp⟩)]
  exact mul_dvd_mul dj (dvd_mul_of_dvd_left dp _)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 30000 in
theorem smallFiveSupplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 28 ≤ n.factorization 2)
    (hs : ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)) =
      ({3,5,7,13}:Finset ℕ)) :
    ∃ p ∈ n.primeFactors, 13 < p ∧ p ≤ 500 ∧ n.factorization p = 2 ∧ 5 ∣ 1+p^2 ∧
      (p = 17 → n.factorization 19 ≠ 2 → n.factorization 29 = 2 ∧ n.factorization 31 = 2) ∧
      (23 ≤ p → n.factorization 19 = 2) ∧
      (37 ≤ p → n.factorization 29 = 2 ∧ n.factorization 31 = 2) ∧
      (67 ≤ p → n.factorization 41 = 2) := by
  let fsS : Finset ℕ := {3,5,7,13}

  let fsCore (n : ℕ) : Prop :=
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)) = fsS

  let fsTail (n : ℕ) : Finset ℕ := (n.primeFactors.erase 2) \ fsS

  let fsMass (p e : ℕ) : ℚ := 1 + 1 / (p : ℚ) ^ e

  let fsSimpleMass : ℚ := ∏ p ∈ fsS, fsMass p 1

  let fsSquareMass : ℚ := ∏ p ∈ fsS, fsMass p 2

  have fsCoreEntry {n p : ℕ} (h : fsCore n) (hp : p ∈ fsS) :
      p ∈ n.primeFactors.erase 2 ∧ n.factorization p = 1 := by
    unfold fsCore at h
    rw [← h] at hp
    exact mem_filter.mp hp

  have fsTailEntry {n p : ℕ} (h : fsCore n) (hp : p ∈ fsTail n) :
      p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p := by
    obtain ⟨ho, ns⟩ := mem_sdiff.mp hp
    obtain ⟨ne, mem⟩ := mem_erase.mp ho
    have nz := Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support by
      rwa [Nat.support_factorization])
    have no : n.factorization p ≠ 1 := by
      intro eq
      apply ns
      unfold fsCore at h
      rw [← h]
      exact mem_filter.mpr ⟨ho,eq⟩
    exact ⟨Nat.prime_of_mem_primeFactors mem, ne, by omega⟩

  have fsMassPos (p e : ℕ) : 0 < fsMass p e := by
    unfold fsMass
    positivity

  have fsMassLe {p e b : ℕ} (hp : p.Prime) (hb : b ≤ e) :
      fsMass p e ≤ fsMass p b := by
    unfold fsMass
    have h : (1:ℚ) ≤ p := by exact_mod_cast hp.one_le
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity : (0:ℚ) < (p:ℚ)^b)
      (pow_le_pow_right₀ h hb)) 1

  -- The four simple odd primes contribute 128/65. Every other odd
  -- prime enters with exponent at least two, if it enters at all.
  have fsBalance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (h : fsCore n) (ha : 0 < n.factorization 2) :
      fsMass 2 (n.factorization 2) * fsSimpleMass *
        (∏ p ∈ fsTail n, fsMass p (n.factorization p)) = 2 := by
    let f (p : ℕ) := fsMass p (n.factorization p)
    have full : (∏ p ∈ n.primeFactors, f p) = 2 := by
      have num : (∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p)) = 2*(n:ℚ) := by
        exact_mod_cast ucnt1052_formula n hn
      have den : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) = n := by
        exact_mod_cast (show ∏ p ∈ n.primeFactors, p^n.factorization p=n from
          Nat.prod_factorization_pow_eq_self hn.2.ne')
      have hq : (n:ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
      calc
        _ = ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
          refine prod_congr rfl fun p hp => ?_
          have h' : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
          unfold f fsMass
          field_simp
          ring
        _ = _ := by rw [prod_div_distrib, num, den]; field_simp
    have sub : fsS ⊆ n.primeFactors.erase 2 := fun _ hp => (fsCoreEntry h hp).1
    have fixed : (∏ p ∈ fsS, f p) = fsSimpleMass := by
      refine prod_congr rfl fun p hp => ?_
      unfold f
      rw [(fsCoreEntry h hp).2]
    rw [← mul_prod_erase _ f (mem_pf_of_pos ha), ← prod_sdiff sub, fixed] at full
    rw [mul_assoc, mul_comm fsSimpleMass]
    exact full

  -- The certificate lists primes whose square cannot be an exact prime
  -- power of n. A forbidden cube raises the minimum allowed exponent to four.
  -- In the first pass we additionally forbid a single hypothetical missing
  -- square. In the second pass 13 and 29 have been fully accounted for.
  let fsBlocked (late : Bool) (p e : ℕ) : Bool :=
    let v := 1 + p ^ e
    v % 3 == 0 || (e == 2 && v % 5 == 0) || v % 7 == 0 ||
      (late && !(p == 31) && !(p == 41) && (v % 13 == 0 || v % 29 == 0))

  let fsExp (late : Bool) (p : ℕ) : ℕ :=
    if fsBlocked late p 3 then 4 else 3

  let fsTrial : ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
      (fun _ prev x d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && prev x (d + 2)))
  have trialSucc (f x d : ℕ) : fsTrial (f+1) x d =
      (Nat.blt x (d * d) || (Nat.blt 0 (x % d) && fsTrial f x (d + 2))) := rfl

  have fsTrialSound : ∀ f x d, fsTrial f x d = true →
      ∀ m, d ≤ m → m ≤ x.sqrt → m % 2 = d % 2 → x % m ≠ 0 := by
    intro f
    induction f with
    | zero => intro x d h; exact False.elim (Bool.false_ne_true h)
    | succ f ih =>
      intro x d h m hm hmx hpar
      simp only [trialSucc, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
      rcases h with h | ⟨h1, h2⟩
      · exact False.elim ((Nat.sqrt_lt.mpr h).not_ge (hm.trans hmx))
      · rcases hm.eq_or_lt with rfl | hlt
        · omega
        exact ih x (d + 2) h2 m (by omega) hmx (by omega)

  let fsPrime (x : ℕ) : Bool :=
    Nat.blt 2 x && Nat.blt 0 (x % 2) && fsTrial 100 x 3

  have fsPrimeSound {x : ℕ} (h : fsPrime x = true) : x.Prime := by
    simp only [fsPrime, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨hx, odd⟩, ht⟩ := h
    refine Nat.prime_def_le_sqrt.mpr ⟨hx.le, ?_⟩
    intro m hm hs hd
    have hn : ¬ 2 ∣ m := fun e => odd.ne' (Nat.mod_eq_zero_of_dvd (e.trans hd))
    exact fsTrialSound 100 x 3 ht m (by omega) hs (by omega) (Nat.mod_eq_zero_of_dvd hd)

  let fsCheck (late : Bool) (pin : ℕ) (b : ℕ) (ps : List ℕ) :=
    ps.foldr (fun p (rest : ℕ → Bool) (prev : ℕ) =>
      Nat.blt prev p && fsPrime p && (p == pin || fsBlocked late p 2) && rest p)
      (fun _ => true) b
  have checkCons (late : Bool) (pin b p : ℕ) (ps : List ℕ) :
      fsCheck late pin b (p :: ps) =
      (Nat.blt b p && fsPrime p && (p == pin || fsBlocked late p 2) && fsCheck late pin p ps) := rfl

  have fsCheckSound {late : Bool} {pin b : ℕ} {l : List ℕ}
      (h : fsCheck late pin b l = true) :
      l.Nodup ∧ ∀ p ∈ l, b < p ∧ p.Prime ∧ (p = pin ∨ fsBlocked late p 2 = true) := by
    induction l generalizing b with
    | nil => simp
    | cons p l ih =>
      simp only [checkCons, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨hb, hp⟩, hf⟩, ht⟩ := h
      obtain ⟨nd, rest⟩ := ih ht
      refine ⟨List.nodup_cons.mpr ⟨fun hm => (lt_irrefl p) (rest p hm).1,nd⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨hb, fsPrimeSound hp, hf⟩
      · exact ⟨hb.trans (rest x hm).1,(rest x hm).2⟩

  -- All scores use directed upward rounding at each multiplication.
  -- The proof below bounds the exact rational product by score / 10^12.

  let fsScore (late : Bool) (ps : List ℕ) := ps.foldr (fun p (v : ℕ) =>
    let m := p ^ fsExp late p
    v * p ^ 2 * (m + 1) / ((p ^ 2 + 1) * m) + 1) 1000000000000
  have scoreCons (late : Bool) (p : ℕ) (ps : List ℕ) :
      fsScore late (p :: ps) = fsScore late ps * p ^ 2 * (p ^ fsExp late p + 1) /
        ((p ^ 2 + 1) * p ^ fsExp late p) + 1 := rfl

  let fsCertificate (late : Bool) (pin cap : ℕ) : Prop :=
    ∃ ps : List ℕ, fsCheck late pin 17 ps = true ∧ fsScore late ps ≤ cap

  -- A tighter rational endpoint for the product from the parent reduction.
  have fsSharp (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
      (∏ p ∈ S, fsMass p 2) ≤ (12158543:ℚ)/10000000 := by
    let P := (insert 2 S).subtype Nat.Prime
    have ha : (∏ p ∈ P, ((1:ℝ)+1/(p:ℝ)^2)) ≤ 15/Real.pi^2 := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds euler
      filter_upwards [Filter.eventually_ge_atTop P] with T hT
      exact Finset.prod_le_prod_of_subset_of_one_le hT (fun p _ => by positivity)
        (fun p _ _ => le_add_of_nonneg_right (by positivity))
    have eq : (∏ p ∈ P, (1+1/(p:ℝ)^2)) =
        ∏ p ∈ insert 2 S, (1+1/(p:ℝ)^2) := by
      apply Finset.prod_subtype_of_mem (fun p : ℕ => (1:ℝ)+1/(p:ℝ)^2)
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | h
      · exact Nat.prime_two
      · exact (hS p h).1
    rw [eq, Finset.prod_insert (by intro h; exact (hS 2 h).2 rfl)] at ha
    have hp := Real.pi_gt_d20
    have hp2 : (3.14159265 : ℝ)^2 < Real.pi^2 := by nlinarith [sq_nonneg (Real.pi-3.14159265)]
    have hb : 15 / Real.pi^2 < (5/4:ℝ)*(12158543/10000000) := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hz := ha.trans_lt hb
    norm_num at hz
    unfold fsMass
    apply Rat.cast_le (K := ℝ) |>.mp
    push_cast
    linarith

  let fsLoss (late : Bool) (p : ℕ) : ℚ :=
    fsMass p (fsExp late p) / fsMass p 2

  have fsRound (late : Bool) (p v : ℕ) (hp : 0 < p) :
      fsLoss late p * (v : ℚ) ≤
      ((v * p ^ 2 * (p ^ fsExp late p + 1) / ((p ^ 2 + 1) * p ^ fsExp late p) + 1 : ℕ) : ℚ) := by
    let e := fsExp late p
    let V := v * p ^ 2 * (p ^ e + 1) / ((p ^ 2 + 1) * p ^ e) + 1
    have h : (v:ℚ) * p ^ 2 * ((p:ℚ) ^ e + 1) ≤
        ((p:ℚ) ^ 2 + 1) * (p:ℚ) ^ e * (V:ℚ) := by
      exact_mod_cast (Nat.lt_mul_div_succ (v * p ^ 2 * (p ^ e + 1))
        (by positivity : 0 < (p ^ 2 + 1) * p ^ e)).le
    have id : fsLoss late p * (v:ℚ) =
        (v:ℚ) * p ^ 2 * ((p:ℚ) ^ e + 1) / (((p:ℚ) ^ 2 + 1) * (p:ℚ) ^ e) := by
      change (1 + 1 / (p:ℚ) ^ e) / (1 + 1 / (p:ℚ) ^ 2) * v = _
      field_simp
    rw [id, div_le_iff₀ (by positivity)]
    exact h.trans_eq (mul_comm _ _)

  have fsScoreBound (late : Bool) (ps : List ℕ)
      (hp : ∀ p ∈ ps, 0 < p) :
      (ps.map (fsLoss late)).prod ≤ (fsScore late ps : ℚ) / 1000000000000 := by
    induction ps with
    | nil => norm_num [fsScore]
    | cons p ps ih =>
      rw [List.map_cons, List.prod_cons, scoreCons]
      have h := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      have pos : 0 ≤ fsLoss late p := div_nonneg
        (fsMassPos _ _).le (fsMassPos _ _).le
      apply (mul_le_mul_of_nonneg_left h pos).trans
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (fsRound late p _ (hp p (List.mem_cons_self ..))) (by norm_num)

  have fsSieve {n : ℕ} (h : fsCore n) (f : ℕ → ℕ)
      (D : Finset ℕ)
      (primeD : ∀ p ∈ D, 13 < p ∧ p.Prime)
      (exponent : ∀ p ∈ D, p ∈ fsTail n → f p ≤ n.factorization p) :
      (∏ p ∈ fsTail n, fsMass p (n.factorization p)) * fsSquareMass ≤
        (12158543/10000000 : ℚ) * ∏ p ∈ D, (fsMass p (f p) / fsMass p 2) := by
    let U := fsTail n ∪ D
    have data (p : ℕ) (hp : p ∈ U) : p.Prime ∧ p ≠ 2 ∧ p ∉ fsS := by
      rcases mem_union.mp hp with hT | hD
      · exact ⟨(fsTailEntry h hT).1, (fsTailEntry h hT).2.1, (mem_sdiff.mp hT).2⟩
      · obtain ⟨gt,pr⟩ := primeD p hD
        refine ⟨pr,by omega,?_⟩
        simp only [fsS, mem_insert, mem_singleton]
        omega
    have dis : Disjoint U fsS := disjoint_left.mpr fun p hp => (data p hp).2.2
    have odd : ∀ p ∈ U ∪ fsS, p.Prime ∧ p ≠ 2 := by
      intro p hp
      rcases mem_union.mp hp with hu | hs
      · exact ⟨(data p hu).1,(data p hu).2.1⟩
      · exact (show ∀ x ∈ fsS, x.Prime ∧ x ≠ 2 by decide +kernel) p hs
    have squares := fsSharp _ odd
    rw [prod_union dis] at squares
    let W (p : ℕ) := fsMass p 2 * (if p ∈ D then (fsMass p (f p) / fsMass p 2) else 1)
    have ws (p : ℕ) : W p = fsMass p (if p ∈ D then f p else 2) := by
      unfold W
      split_ifs
      · field_simp [(fsMassPos p 2).ne']
      · rw [mul_one]
    have hw (p : ℕ) : 1 ≤ W p := by
      rw [ws]
      unfold fsMass
      exact le_add_of_nonneg_right (by positivity)
    have localLe : (∏ p ∈ fsTail n, fsMass p (n.factorization p)) ≤ ∏ p ∈ U, W p := by
      refine le_trans ?_ (prod_mono_set_of_one_le hw (show fsTail n ⊆ U from subset_union_left))
      refine prod_le_prod (fun p _ => (fsMassPos _ _).le) fun p hp => ?_
      rw [ws]
      apply fsMassLe (fsTailEntry h hp).1
      split_ifs with hd
      · exact exponent p hd hp
      · exact (fsTailEntry h hp).2.2
    have filt : U.filter (fun p => p ∈ D) = D := by
      ext p
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_union_right _ h,h⟩⟩
    unfold W at localLe
    rw [prod_mul_distrib, ← prod_filter, filt] at localLe
    apply (mul_le_mul_of_nonneg_right localLe
      (show 0 ≤ fsSquareMass from prod_nonneg fun _ _ => (fsMassPos _ _).le)).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right squares
      (prod_nonneg fun _ _ => div_nonneg (fsMassPos _ _).le (fsMassPos _ _).le)

  let fsLocks (n : ℕ) : Prop :=
    n.factorization 29 = 2 ∧ n.factorization 31 = 2 ∧ n.factorization 41 = 2

  let good (q : ℕ) := ∀ p ∈ n.primeFactors, 13 < p → p ≠ q →
    n.factorization p = 2 → ¬ 5 ∣ 1+p^n.factorization p
  have h : fsCore n := hs
  -- There is at most one exact square supplying 5. Use 501 as a
  -- surrogate if there is none, and derive a contradiction in that case.
  obtain ⟨q,hq,other,real⟩ : ∃ q, 17 ≤ q ∧ good q ∧
      (q ≤ 500 → q ∈ n.primeFactors ∧ n.factorization q = 2 ∧ 5 ∣ 1+q^2) := by
    by_cases ex : ∃ p ∈ n.primeFactors, 13 < p ∧ n.factorization p = 2 ∧
        5 ∣ 1+p^n.factorization p
    · obtain ⟨q,hq,gt,eq,dq⟩ := ex
      refine ⟨q,?_,?_,fun _ => ⟨hq,eq,by rwa [eq] at dq⟩⟩
      · have pr := Nat.prime_of_mem_primeFactors hq
        have small : ∀ t : Fin 17, t.val.Prime → t.val ≤ 13 := by decide
        by_contra! hlt
        exact gt.not_ge (small ⟨q,hlt⟩ pr)
      · intro p hp _ ne _ dp
        exact simple_collision hn (by decide : Nat.Prime 5) (by decide)
          (fsCoreEntry h (by decide : 5 ∈ fsS)).2 hp hq ne dp dq
    · exact ⟨501, by decide, fun p hp gt _ eq dp => ex ⟨p,hp,gt,eq,dp⟩,by simp⟩

  have fsBlockedSound {p : ℕ} (ne : p ≠ q)
      (hp : p ∈ fsTail n) (gt : 13 < p)
      {late : Bool} (hl : late = true → fsLocks n) :
      fsBlocked late p (n.factorization p) ≠ true := by
    intro hb
    obtain ⟨h5, e5⟩ := fsCoreEntry h (by decide : 5 ∈ fsS)
    obtain ⟨h13, e13⟩ := fsCoreEntry h (by decide : 13 ∈ fsS)
    have e3 := (fsCoreEntry h (by decide : 3 ∈ fsS)).2
    have e7 := (fsCoreEntry h (by decide : 7 ∈ fsS)).2
    have hp' := mem_of_mem_erase (mem_sdiff.mp hp).1
    simp only [fsBlocked, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
    rcases hb with ((d | ⟨e,d⟩) | d) | ⟨⟨⟨hL,n31⟩,n41⟩, d⟩
    · exact fsUsed hn Nat.prime_three (by decide) (mem_of_mem_erase h5)
        (by rw [e3,e5]; decide) hp' (by omega) (Nat.dvd_of_mod_eq_zero d)
    · exact other p hp' gt ne e (Nat.dvd_of_mod_eq_zero d)
    · exact fsUsed hn (by decide : Nat.Prime 7) (by decide) (mem_of_mem_erase h13)
        (by rw [e7,e13]; decide) hp' (by omega) (Nat.dvd_of_mod_eq_zero d)
    · obtain ⟨e29,e31,e41⟩ := hl hL
      rcases d with d | d
      · have ne : p ≠ 31 := by intro eq; subst p; contradiction
        exact fsUsed hn (by decide : Nat.Prime 13) (by decide)
          (mem_pf_of_pos (by omega : 0 < n.factorization 31))
          (by rw [e13,e31]; decide) hp' ne (Nat.dvd_of_mod_eq_zero d)
      · have ne : p ≠ 41 := by intro eq; subst p; contradiction
        exact fsUsed hn (by decide : Nat.Prime 29) (by decide)
          (mem_pf_of_pos (by omega : 0 < n.factorization 41))
          (by rw [e29,e41]; decide) hp' ne (Nat.dvd_of_mod_eq_zero d)


  -- The one exceptional factor can always be bounded in terms of any
  -- known lower bound B on q. When q = 17 it is outside all tables.
  have fsException (late : Bool) (D : Finset ℕ) (B : ℕ) (hB : 0 < B)
      (dq : q ∈ D → B ≤ q) :
      (∏ p ∈ D.erase q, fsLoss late p) ≤
        (∏ p ∈ D, fsLoss late p) * fsMass B 2 := by
    have nonneg (p : ℕ) : 0 ≤ fsLoss late p :=
      div_nonneg (fsMassPos _ _).le (fsMassPos _ _).le
    have big (p e : ℕ) : 1 ≤ fsMass p e := by
      unfold fsMass
      exact le_add_of_nonneg_right (by positivity)
    by_cases hmem : q ∈ D
    · have hq' : (B:ℚ) ≤ q := by exact_mod_cast dq hmem
      have m : fsMass q 2 ≤ fsMass B 2 := by
        unfold fsMass
        exact add_le_add_right (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by positivity) hq' 2)) _
      have t : 1 ≤ fsLoss late q * fsMass B 2 := by
        have u : fsLoss late q * fsMass q 2 = fsMass q (fsExp late q) :=
          div_mul_cancel₀ _ (fsMassPos q 2).ne'
        exact (big _ _).trans (u.symm.le.trans (mul_le_mul_of_nonneg_left m (nonneg q)))
      rw [← mul_prod_erase D (fsLoss late) hmem, mul_right_comm]
      exact le_mul_of_one_le_left (prod_nonneg fun p _ => nonneg p) t
    · rw [erase_eq_of_notMem hmem]
      exact le_mul_of_one_le_right (prod_nonneg fun p _ => nonneg p) (big _ _)

  -- D is the table, W is the extra family of restrictions at 17.
  have fsContradiction {pin cap : ℕ} {late : Bool} (B : ℕ)
      (hB : 0 < B) (big : q = 17 ∨ B ≤ q)
      (hl : late = true → fsLocks n)
      (miss : n.factorization pin ≠ 2)
      (cert : fsCertificate late pin cap)
      (W : Finset ℕ) (g : ℕ → ℕ)
      (validW : ∀ p ∈ W, 13 < p ∧ p.Prime ∧
        (p = 17 ∨ (p ≠ pin ∧ fsBlocked late p 2 ≠ true)))
      (exponentW : ∀ p ∈ W, p ∈ fsTail n → g p ≤ n.factorization p)
      (small : fsMass 2 28 * fsSimpleMass *
        ((12158543/10000000:ℚ) * ((∏ p ∈ W, fsMass p (g p) / fsMass p 2) *
          (((cap:ℚ) / 1000000000000) * fsMass B 2))) < 2 * fsSquareMass) : False := by
    obtain ⟨ps, chk, score⟩ := cert
    obtain ⟨nd, valid⟩ := fsCheckSound chk
    let D := ps.toFinset.erase q
    have hD (p : ℕ) (hp : p ∈ D) :
        17 < p ∧ p.Prime ∧ (p = pin ∨ fsBlocked late p 2 = true) :=
      valid p (List.mem_toFinset.mp (mem_of_mem_erase hp))
    have dis : Disjoint W D := by
      refine disjoint_left.mpr fun p hp hd => ?_
      obtain ⟨gt,_,cases⟩ := hD p hd
      rcases (validW p hp).2.2 with e | ⟨ne,no⟩
      · omega
      exact cases.elim ne no
    let f (p : ℕ) := if p ∈ W then g p else fsExp late p
    have prime (p : ℕ) (hp : p ∈ W ∪ D) : 13 < p ∧ p.Prime := by
      rcases mem_union.mp hp with hw | hd
      · exact ⟨(validW p hw).1,(validW p hw).2.1⟩
      · exact ⟨lt_trans (by decide : 13 < 17) (hD p hd).1,(hD p hd).2.1⟩
    have exponent (p : ℕ) (hp : p ∈ W ∪ D) (ht : p ∈ fsTail n) :
        f p ≤ n.factorization p := by
      unfold f
      split_ifs with hw
      · exact exponentW p hw ht
      have hd := (mem_union.mp hp).resolve_left hw
      obtain ⟨gt,_,test⟩ := hD p hd
      have no := fsBlockedSound (mem_erase.mp hd).1 ht (by omega) hl
      have low := (fsTailEntry h ht).2.2
      have ns : n.factorization p ≠ 2 := by
        intro eq
        rcases test with rfl | d
        · exact miss eq
        · rw [eq] at no
          exact no d
      unfold fsExp
      split_ifs with cb
      · have nc : n.factorization p ≠ 3 := by
          intro eq
          rw [eq] at no
          exact no cb
        omega
      · omega
    have sieve := fsSieve h f (W ∪ D) prime exponent
    have prodW : (∏ p ∈ W, fsMass p (f p) / fsMass p 2) =
        ∏ p ∈ W, fsMass p (g p) / fsMass p 2 := by
      refine prod_congr rfl fun p hp => ?_
      simp only [f, if_pos hp]
    have prodD : (∏ p ∈ D, fsMass p (f p) / fsMass p 2) = ∏ p ∈ D, fsLoss late p := by
      refine prod_congr rfl fun p hp => ?_
      have hx : p ∉ W := fun hw => disjoint_left.mp dis hw hp
      simp only [f, if_neg hx, fsLoss]
    rw [prod_union dis, prodW, prodD] at sieve
    have ex := fsException late ps.toFinset B hB (by
      intro hqD
      have u := (valid q (List.mem_toFinset.mp hqD)).1
      omega)
    rw [List.prod_toFinset _ nd] at ex
    have loss := fsScoreBound late ps (fun p hp => by have := (valid p hp).1; omega)
    have v : (fsScore late ps : ℚ) ≤ cap := by exact_mod_cast score
    have boundD := ex.trans (mul_le_mul_of_nonneg_right
      (loss.trans (div_le_div_of_nonneg_right v (by norm_num))) (fsMassPos _ _).le)
    have nonneg : 0 ≤ ∏ p ∈ W, fsMass p (g p) / fsMass p 2 :=
      prod_nonneg fun _ _ => div_nonneg (fsMassPos _ _).le (fsMassPos _ _).le
    have bound := sieve.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left boundD nonneg) (by norm_num))
    have fac := mul_le_mul_of_nonneg_right (fsMassLe Nat.prime_two ha)
      (show 0 ≤ fsSimpleMass from prod_nonneg fun _ _ => (fsMassPos _ _).le)
    have pos : 0 ≤ fsMass 2 28 * fsSimpleMass :=
      mul_nonneg (fsMassPos _ _).le (prod_nonneg fun _ _ => (fsMassPos _ _).le)
    have impossible := (mul_le_mul fac bound (mul_nonneg
        (prod_nonneg fun _ _ => (fsMassPos _ _).le)
        (prod_nonneg fun _ _ => (fsMassPos _ _).le)) pos).trans_lt small
    rw [← mul_assoc, fsBalance hn h (by omega)] at impossible
    exact lt_irrefl _ impossible
  have fsTable19 : fsCertificate false 19 992000000000 := by
    refine ⟨[
      19, 23, 37, 43, 47, 53, 67, 73, 83, 97, 103, 107,
      113, 127, 137, 157, 163, 167, 173, 193, 197, 223, 227, 233,
      257, 263, 277, 283, 293, 307, 313, 317, 337, 347, 353], ?_⟩
    decide +kernel

  have fsTable29 : fsCertificate false 29 993470000000 := by
    refine ⟨[
      23, 29, 37, 43, 47, 53, 67, 73, 83, 97, 103, 107,
      113, 127, 137, 157, 163, 167, 173, 193, 197, 223, 227, 233,
      257, 263, 277, 283, 293, 307, 313, 317, 337, 347, 353, 367,
      373, 383, 397, 433, 443, 457, 463, 467, 487], ?_⟩
    decide +kernel

  have fsTable31 : fsCertificate false 31 993470000000 := by
    refine ⟨[
      23, 31, 37, 43, 47, 53, 67, 73, 83, 97, 103, 107,
      113, 127, 137, 157, 163, 167, 173, 193, 197, 223, 227, 233,
      257, 263, 277, 283, 293, 307, 313, 317, 337, 347, 353, 367,
      373, 383, 397, 433, 443, 457, 463, 467, 487, 503, 523, 547,
      557, 563, 577, 587, 593, 607, 613, 617, 643, 647, 653, 673,
      677, 683, 727, 733, 743, 757, 773, 787, 797, 823, 827, 853,
      857, 863, 877, 883, 887, 907, 937, 947, 953, 967, 977, 983,
      997, 1013, 1033, 1063, 1087, 1093, 1097, 1103, 1117, 1123, 1153, 1163,
      1187, 1193, 1213, 1217, 1223, 1237, 1277, 1283, 1297, 1303, 1307, 1327,
      1367, 1373, 1423, 1427, 1433, 1447, 1453, 1483, 1487, 1493, 1523, 1543,
      1553, 1567, 1583, 1597, 1607, 1613, 1627, 1637, 1657, 1663, 1667, 1693,
      1697, 1723, 1733, 1747, 1753, 1777, 1783, 1787, 1823, 1847, 1867, 1873,
      1877, 1907, 1913, 1933, 1973, 1987, 1993, 1997], ?_⟩
    decide +kernel

  have fsTable41 : fsCertificate false 41 993975000000 := by
    refine ⟨[
      23, 37, 41, 43, 47, 53, 67, 73, 83, 97, 103, 107,
      113, 127, 137, 157, 163, 167, 173, 193, 197, 223, 227, 233,
      257, 263, 277, 283, 293, 307, 313, 317, 337, 347, 353, 367,
      373, 383, 397, 433, 443, 457, 463, 467, 487, 503, 523, 547,
      557, 563, 577, 587, 593, 607, 613, 617, 643, 647, 653, 673,
      677, 683], ?_⟩
    decide +kernel

  have fsTable0 : fsCertificate true 0 994205000000 := by
    refine ⟨[
      23, 37, 43, 47, 53, 67, 73, 83, 97, 103, 107, 109,
      113, 127, 137, 151, 157, 163, 167, 173, 191, 193, 197, 223,
      227, 229, 233, 239, 257, 263, 277, 281, 283, 293, 307, 313,
      317, 331, 337, 347, 353, 359, 367, 373, 383, 389, 397, 421,
      433, 443, 457, 463, 467, 487, 499, 503, 523, 541, 547, 557,
      563, 577, 587, 593, 607, 613, 617, 619, 643, 647, 653, 673,
      677, 683, 727, 733, 743, 757, 773, 787, 797, 811, 823, 827,
      829, 853, 857, 863, 877, 883, 887, 907, 911, 937, 941, 947,
      953, 967, 977, 983, 997, 1009, 1013, 1019, 1033, 1061, 1063, 1087,
      1093, 1097, 1103, 1117, 1123, 1153, 1163, 1187, 1193, 1201, 1213, 1217,
      1223, 1237, 1259, 1277, 1279, 1283, 1297, 1303, 1307, 1321, 1327, 1367,
      1373, 1399, 1409, 1423, 1427, 1433, 1447, 1451, 1453, 1483, 1487, 1493,
      1523, 1543, 1549, 1553, 1567, 1583, 1597, 1607, 1613, 1627, 1637, 1657,
      1663, 1667, 1669, 1693, 1697, 1699, 1721, 1723, 1733, 1747, 1753, 1777,
      1783, 1787, 1789, 1823, 1847, 1867, 1873, 1877, 1907, 1913, 1931, 1933,
      1973, 1987, 1993, 1997, 2003, 2017, 2027, 2053, 2063, 2083, 2087, 2111,
      2113, 2129, 2137, 2143, 2153, 2179, 2203, 2207, 2213, 2221, 2237, 2243,
      2267, 2273, 2287, 2293, 2297, 2309, 2333, 2347, 2357, 2371, 2377, 2383,
      2393, 2417, 2423, 2437, 2447, 2467, 2473, 2477, 2503, 2543, 2557, 2579,
      2593, 2617, 2621, 2633, 2647, 2657, 2663, 2677, 2683, 2687, 2693, 2699,
      2707, 2713, 2753, 2767, 2777, 2797, 2801, 2803, 2833, 2837, 2843, 2857,
      2887, 2897, 2903, 2917, 2927, 2953, 2957, 2963, 2969, 2999, 3011, 3023,
      3037, 3067, 3083, 3089, 3137, 3163, 3167, 3187, 3203, 3217, 3229, 3253,
      3257, 3271, 3307, 3313, 3323, 3343, 3347, 3359, 3373, 3407, 3413, 3433,
      3457, 3463, 3467, 3517, 3527, 3533, 3541, 3547, 3557, 3583, 3593, 3607,
      3613, 3617, 3623, 3637, 3643, 3671, 3673, 3677, 3697, 3727, 3733, 3739,
      3767, 3793, 3797, 3803, 3823, 3833, 3847, 3853, 3863, 3877, 3907, 3917,
      3923, 3931, 3943, 3947, 3967, 4003, 4007, 4013, 4019, 4027, 4051, 4057,
      4073, 4093, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4217, 4243,
      4253, 4259, 4273, 4283, 4297, 4327, 4337, 4357, 4363, 4373, 4391, 4397,
      4423, 4441, 4447, 4451, 4457, 4463, 4483, 4493, 4507, 4513, 4517, 4519,
      4523, 4547, 4567, 4583, 4597, 4603, 4637, 4643, 4649, 4657, 4663, 4673,
      4703, 4723, 4733, 4783, 4787, 4789, 4793, 4813, 4817, 4831, 4877, 4889,
      4903, 4909, 4919, 4933, 4937, 4943, 4957, 4967, 4973, 4987, 4993, 5003,
      5023, 5039, 5077, 5087, 5101, 5107, 5113, 5147, 5153, 5167, 5179, 5197,
      5227, 5231, 5233, 5237, 5261, 5273, 5297, 5303, 5309, 5323, 5333, 5347,
      5351, 5387, 5393, 5407, 5413, 5417, 5437, 5443, 5477, 5483, 5503, 5507,
      5527, 5557, 5563, 5569, 5573, 5623, 5647, 5653, 5657, 5683, 5689, 5693,
      5701, 5717, 5737, 5741, 5743, 5783, 5807, 5813, 5827, 5843, 5857, 5867,
      5881, 5897, 5903, 5923, 5927, 5953, 5987, 6007, 6011, 6037, 6043, 6047,
      6053, 6067, 6073, 6079, 6089, 6113, 6131, 6133, 6143, 6163, 6173, 6197,
      6203, 6217, 6247, 6257, 6263, 6271, 6277, 6287, 6317, 6323, 6337, 6343,
      6353, 6367, 6373, 6397, 6421, 6427, 6469, 6473, 6521, 6547, 6553, 6563,
      6571, 6577, 6599, 6607, 6637, 6653, 6661, 6673, 6703, 6733, 6737, 6763,
      6781, 6791, 6793, 6803, 6823, 6827, 6833, 6857, 6863, 6869, 6883, 6907,
      6911, 6917, 6947, 6967, 6977, 6983, 6997, 7001, 7013, 7027, 7043, 7057,
      7103, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7237, 7243, 7247,
      7253, 7283, 7297, 7307, 7333, 7349, 7393, 7417, 7433, 7457, 7477, 7487,
      7499, 7507, 7517, 7523, 7537, 7547, 7561, 7573, 7577, 7583, 7603, 7607,
      7639, 7643, 7649, 7673, 7687, 7691, 7703, 7717, 7723, 7727, 7753, 7757,
      7789, 7793, 7817, 7823, 7853, 7867, 7873, 7877, 7883, 7907, 7927, 7933,
      7937, 7951, 7963, 7993, 8017, 8039, 8053, 8081, 8087, 8093, 8117, 8123,
      8147, 8161, 8167, 8219, 8221, 8233, 8237, 8243, 8263, 8273, 8287, 8293,
      8297, 8311, 8317, 8353, 8363, 8369, 8377, 8387, 8419, 8423, 8429, 8443,
      8447, 8467, 8513, 8527, 8537, 8543, 8563, 8573, 8597, 8623, 8627, 8647,
      8663, 8677, 8689, 8693, 8707, 8713, 8731, 8737, 8741, 8747, 8753, 8783,
      8803, 8807, 8819, 8837, 8861, 8863, 8867, 8887, 8893, 8923, 8933, 8963], ?_⟩
    decide +kernel

  have at17 (h17 : 17 < q) (ht : 17 ∈ fsTail n) : 4 ≤ n.factorization 17 := by
    have low := (fsTailEntry h ht).2.2
    have no := fsBlockedSound (by omega : 17 ≠ q) ht (by decide)
      (by simp : false = true → fsLocks n)
    have h2 : n.factorization 17 ≠ 2 := by
      intro e
      rw [e] at no
      exact no (by decide)
    have h3 : n.factorization 17 ≠ 3 := by
      intro e
      rw [e] at no
      exact no (by decide)
    omega

  have small17 (h17 : q = 17) (e19 : n.factorization 19 ≠ 2) :
      n.factorization 29 = 2 ∧ n.factorization 31 = 2 := by
    have force {pin : ℕ} (hne : 19 ≠ pin) (cert : fsCertificate false pin 993470000000) :
        n.factorization pin = 2 := by
      by_contra miss
      refine fsContradiction 500 (by decide) (Or.inl h17) (by simp) miss cert
        {19} (fun _ => 4) ?_ ?_ ?_
      · intro p hp
        obtain rfl := mem_singleton.mp hp
        exact ⟨by decide,by decide,Or.inr ⟨hne,by decide⟩⟩
      · intro p hp ht
        obtain rfl := mem_singleton.mp hp
        have low := (fsTailEntry h ht).2.2
        have no := fsBlockedSound (by omega : 19 ≠ q) ht (by decide)
          (by simp : false = true → fsLocks n)
        have ne : n.factorization 19 ≠ 3 := by
          intro e
          rw [e] at no
          exact no (by decide)
        omega
      · decide +kernel
    exact ⟨force (by decide) fsTable29, force (by decide) fsTable31⟩

  have first {pin cap B : ℕ} (hB : 17 < B) (big : B ≤ q)
      (cert : fsCertificate false pin cap)
      (enough : fsMass 2 28 * fsSimpleMass *
        ((12158543/10000000:ℚ) * ((∏ p ∈ ({17}:Finset ℕ), fsMass p 4 / fsMass p 2) *
          (((cap:ℚ) / 1000000000000) * fsMass B 2))) < 2 * fsSquareMass) :
      n.factorization pin = 2 := by
    by_contra miss
    refine fsContradiction B (by omega) (Or.inr big) (by simp) miss cert {17}
      (fun _ => 4) ?_ ?_ enough
    · intro p hp
      obtain rfl := mem_singleton.mp hp
      exact ⟨by decide,by decide,Or.inl rfl⟩
    · intro p hp
      obtain rfl := mem_singleton.mp hp
      exact at17 (by omega)
  have f19 (big : 23 ≤ q) : n.factorization 19 = 2 :=
    first (by decide) big fsTable19 (by decide +kernel)
  have f2931 (big : 37 ≤ q) : n.factorization 29 = 2 ∧ n.factorization 31 = 2 :=
    ⟨first (by decide) big fsTable29 (by decide +kernel),
     first (by decide) big fsTable31 (by decide +kernel)⟩
  have f41 (big : 67 ≤ q) : n.factorization 41 = 2 :=
    first (by decide) big fsTable41 (by decide +kernel)
  by_cases small : q ≤ 500
  · obtain ⟨mem,eq,dq⟩ := real small
    exact ⟨q,mem,by omega,small,eq,dq,small17,f19,f2931,f41⟩
  exfalso
  have locks : fsLocks n :=
    ⟨(f2931 (by omega)).1,(f2931 (by omega)).2,f41 (by omega)⟩

  -- A second family of restrictions is now available from 13 and 29.
  -- If 17 is absent or has exponent above four, this already suffices.
  have last := fsContradiction 500 (by decide) (Or.inr (by omega)) (fun _ => locks)
    (by simp : n.factorization 0 ≠ 2) fsTable0
  by_cases e17 : n.factorization 17 = 4
  case neg =>
    refine last {17} (fun _ => 5) ?_ ?_ ?_
    · decide +kernel
    · intro p hp ht
      obtain rfl := mem_singleton.mp hp
      have := at17 (by omega) ht
      omega
    · decide +kernel

  -- Missing any of the three following squares also costs too much.
  let g (p : ℕ) := if p = 17 then 4 else 3
  have forceSq {p : ℕ} (certP : ∀ r ∈ ({17,p}:Finset ℕ), 13 < r ∧ r.Prime ∧
        (r = 17 ∨ (r ≠ 0 ∧ fsBlocked true r 2 ≠ true)))
      (tight : fsMass 2 28 * fsSimpleMass *
        ((12158543/10000000:ℚ) * ((∏ r ∈ ({17,p}:Finset ℕ), fsMass r (g r) / fsMass r 2) *
          ((994205000000 / 1000000000000) * fsMass 500 2))) < 2 * fsSquareMass) :
      n.factorization p = 2 := by
    by_contra miss
    refine last {17,p} g certP ?_ tight
    intro r hr ht
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact at17 (by omega) ht
    · have low := (fsTailEntry h ht).2.2
      unfold g
      split_ifs with h17
      · rw [h17, e17]
      · omega
  have e89 : n.factorization 89 = 2 := by
    apply forceSq
    · decide +kernel
    · decide +kernel
  have e149 : n.factorization 149 = 2 := by
    apply forceSq
    · decide +kernel
    · decide +kernel
  have e251 : n.factorization 251 = 2 := by
    apply forceSq
    · decide +kernel
    · decide +kernel

  -- The product of these three local factors is divisible by 17^4.
  -- Any further factor divisible by 17 would contradict e17.
  have no17 (p : ℕ) (hp : p ∈ n.primeFactors)
      (ne : p ≠ 89 ∧ p ≠ 149 ∧ p ≠ 251) (d : 17 ∣ 1+p^2) :
      n.factorization p ≠ 2 := by
    intro ep
    apply fsNoMore hn (by decide : Nat.Prime 17) (by decide)
    let v (k : ℕ) := 1 + k ^ n.factorization k
    have m89 : 89 ∈ n.primeFactors := mem_pf_of_pos (by omega)
    have m149 : 149 ∈ n.primeFactors.erase 89 := mem_erase.mpr
      ⟨by decide,mem_pf_of_pos (by omega)⟩
    have m251 : 251 ∈ (n.primeFactors.erase 89).erase 149 :=
      mem_erase.mpr ⟨by decide, mem_erase.mpr ⟨by decide,mem_pf_of_pos (by omega)⟩⟩
    have mp : p ∈ ((n.primeFactors.erase 89).erase 149).erase 251 :=
      mem_erase.mpr ⟨ne.2.2,mem_erase.mpr ⟨ne.2.1,mem_erase.mpr ⟨ne.1,hp⟩⟩⟩
    rw [← ucnt1052_formula n hn, ← mul_prod_erase _ v m89, ← mul_prod_erase _ v m149,
      ← mul_prod_erase _ v m251, ← mul_prod_erase _ v mp, e17,
      show (17:ℕ)^(4+1) = 17*(17*(17^2*17)) by decide]
    refine mul_dvd_mul ?_ (mul_dvd_mul ?_ (mul_dvd_mul ?_ (dvd_mul_of_dvd_left ?_ _)))
    · unfold v; rw [e89]; decide
    · unfold v; rw [e149]; decide
    · unfold v; rw [e251]; decide
    · unfold v; rwa [ep]

  let W : Finset ℕ := {17,599,659,701,761,769}
  refine last W g ?_ ?_ ?_
  · decide +kernel
  · intro p hp ht
    have sel : ∀ r ∈ W, r = 17 ∨ ((r ≠ 89 ∧ r ≠ 149 ∧ r ≠ 251) ∧ 17 ∣ 1+r^2) := by
      decide +kernel
    rcases sel p hp with rfl | ⟨ne,d⟩
    · exact at17 (by omega) ht
    · have miss := no17 p (mem_of_mem_erase (mem_sdiff.mp ht).1) ne d
      have low := (fsTailEntry h ht).2.2
      unfold g
      split_ifs with h17
      · rw [h17, e17]
      · omega
  · decide +kernel

-- The mass of any fixed list of exact odd squares may not exceed 65/64.
-- This tests candidate local configurations using only integer witnesses.
private theorem squareBudget {n : ℕ}
    (balance : 64 * ((2:ℚ)^n.factorization 2+1) *
      (∏ p ∈ (n.primeFactors.erase 2) \ ({3,5,7,13}:Finset ℕ),
        (1+1/(p:ℚ)^n.factorization p)) = 65*(2:ℚ)^n.factorization 2)
    (D : Finset ℕ) (odd : ∀ p ∈ D, p ≠ 2 ∧ p ∉ ({3,5,7,13}:Finset ℕ))
    (sq : ∀ p ∈ D, n.factorization p = 2)
    (bad : (65:ℚ)/64 ≤ ∏ p ∈ D, (1+1/(p:ℚ)^2)) : False := by
  let f (p : ℕ) := (1:ℚ)+1/(p:ℚ)^n.factorization p
  let R := (n.primeFactors.erase 2) \ ({3,5,7,13}:Finset ℕ)
  have incl : D ⊆ R := by
    intro p hp
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨(odd p hp).1,mem_pf_of_pos ?_⟩,(odd p hp).2⟩
    rw [sq p hp]
    decide
  have one (p : ℕ) : 1 ≤ f p := by
    unfold f
    exact le_add_of_nonneg_right (by positivity)
  have lo : (65:ℚ)/64 ≤ R.prod f := by
    apply bad.trans
    apply le_trans _ (prod_mono_set_of_one_le one incl)
    exact le_of_eq (prod_congr rfl fun p hp => by unfold f; rw [sq p hp])
  change 64 * ((2:ℚ)^n.factorization 2+1) * R.prod f = 65 * (2:ℚ)^n.factorization 2 at balance
  have prod := mul_le_mul_of_nonneg_left lo
    (by positivity : 0 ≤ 64 * ((2:ℚ)^n.factorization 2+1))
  linarith

-- The three alternatives retain the supplied odd-prime constraints.
-- The extra square conditions give smaller supports to analyze.

/-- The exceptional square is 17². Determine the size of the support with
exactly one of 19² and 29², and an additional exclusion at 41. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 28≤n.factorization 2 →
    4∣n.factorization 2 →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))=({3,5,7,13}:Finset ℕ) →
    n.factorization 11=2 → 61^2∣n →
    (∃ p ∈ n.primeFactors.erase 2, 19≤p ∧ 3≤n.factorization p ∧ Odd (n.factorization p) ∧
      p%3=1 ∧ (p%11=10 ∨ 5∣n.factorization p) ∧ 11∣1+p^n.factorization p) →
    (∃ p ∈ n.primeFactors.erase 2, p≠11 ∧ p≠61 ∧ 2≤n.factorization p ∧
      ¬4∣n.factorization p ∧ 61∣1+p^n.factorization p) →
    (∀ q ∈ n.primeFactors, q∉({3,5,7,13}:Finset ℕ) →
      ¬3∣1+q^n.factorization q ∧ ¬7∣1+q^n.factorization q) →
    (64*((2:ℚ)^n.factorization 2+1)*
      (∏ p ∈ (n.primeFactors.erase 2) \ ({3,5,7,13}:Finset ℕ),(1+1/(p:ℚ)^n.factorization p)) =
        65*(2:ℚ)^n.factorization 2) →
    n.factorization 17 = 2 →
    ((n.factorization 19 = 2 ∧ n.factorization 29 ≠ 2 ∧
        (n.factorization 31 = 2 → n.factorization 41 ≠ 2)) ∨
      (n.factorization 19 ≠ 2 ∧ n.factorization 29 = 2 ∧
        n.factorization 31 = 2 ∧ n.factorization 41 ≠ 2)) →
    (∀ q ∈ n.primeFactors, q ≠ 17 → ¬5∣1+q^n.factorization q) →
    (n.primeFactors \ ({2,3,5,7,11,13,61}:Finset ℕ)).card≤K

/-- The exceptional square is 23². This forces 19² and at least 53⁴. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 28≤n.factorization 2 →
    4∣n.factorization 2 →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))=({3,5,7,13}:Finset ℕ) →
    n.factorization 11=2 → 61^2∣n →
    (∃ p ∈ n.primeFactors.erase 2, 19≤p ∧ 3≤n.factorization p ∧ Odd (n.factorization p) ∧
      p%3=1 ∧ (p%11=10 ∨ 5∣n.factorization p) ∧ 11∣1+p^n.factorization p) →
    (∃ p ∈ n.primeFactors.erase 2, p≠11 ∧ p≠61 ∧ 2≤n.factorization p ∧
      ¬4∣n.factorization p ∧ 61∣1+p^n.factorization p) →
    (∀ q ∈ n.primeFactors, q∉({3,5,7,13}:Finset ℕ) →
      ¬3∣1+q^n.factorization q ∧ ¬7∣1+q^n.factorization q) →
    (64*((2:ℚ)^n.factorization 2+1)*
      (∏ p ∈ (n.primeFactors.erase 2) \ ({3,5,7,13}:Finset ℕ),(1+1/(p:ℚ)^n.factorization p)) =
        65*(2:ℚ)^n.factorization 2) →
    n.factorization 23 = 2 → n.factorization 19 = 2 → 4 ≤ n.factorization 53 →
    (n.factorization 29 ≠ 2 ∨ n.factorization 31 ≠ 2 ∨ n.factorization 41 ≠ 2) →
    (∀ q ∈ n.primeFactors, q ≠ 23 → ¬5∣1+q^n.factorization q) →
    (n.primeFactors \ ({2,3,5,7,11,13,61}:Finset ℕ)).card≤K

/-- The remaining suppliers form a finite list. Here 19², 29² and 31²
are forced, and the 13-part is exhausted. For suppliers at least 67,
41² is also forced and the 29-part is exhausted. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 28≤n.factorization 2 →
    4∣n.factorization 2 →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))=({3,5,7,13}:Finset ℕ) →
    n.factorization 11=2 → 61^2∣n →
    (∃ p ∈ n.primeFactors.erase 2, 19≤p ∧ 3≤n.factorization p ∧ Odd (n.factorization p) ∧
      p%3=1 ∧ (p%11=10 ∨ 5∣n.factorization p) ∧ 11∣1+p^n.factorization p) →
    (∃ p ∈ n.primeFactors.erase 2, p≠11 ∧ p≠61 ∧ 2≤n.factorization p ∧
      ¬4∣n.factorization p ∧ 61∣1+p^n.factorization p) →
    (∀ q ∈ n.primeFactors, q∉({3,5,7,13}:Finset ℕ) →
      ¬3∣1+q^n.factorization q ∧ ¬7∣1+q^n.factorization q) →
    (64*((2:ℚ)^n.factorization 2+1)*
      (∏ p ∈ (n.primeFactors.erase 2) \ ({3,5,7,13}:Finset ℕ),(1+1/(p:ℚ)^n.factorization p)) =
        65*(2:ℚ)^n.factorization 2) →
    n.factorization 19 = 2 → n.factorization 29 = 2 → n.factorization 31 = 2 →
    (∀ q ∈ n.primeFactors, q ≠ 31 → ¬13∣1+q^n.factorization q) →
    (∃ p ∈ n.primeFactors, 37 ≤ p ∧ p ≤ 500 ∧ n.factorization p = 2 ∧
      5∣1+p^2 ∧ ¬25∣1+p^2 ∧ ¬13∣1+p^2 ∧
      (∀ q ∈ n.primeFactors, q ≠ p → ¬5∣1+q^n.factorization q) ∧
      (67 ≤ p → n.factorization 41 = 2 ∧
        ∀ q ∈ n.primeFactors, q ≠ 41 → ¬29∣1+q^n.factorization q)) →
    (n.primeFactors \ ({2,3,5,7,11,13,61}:Finset ℕ)).card≤K

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1.H2 := by
  rintro ⟨K1,h1⟩ ⟨K2,h2⟩ ⟨K3,h3⟩
  refine ⟨29+K1+K2+K3,?_⟩
  intro n hn _ four core e11 sq61 s11 s61 sieve bal
  by_cases ha : 28 ≤ n.factorization 2
  case neg =>
    have bound := ucnt1052_card_le n hn
    rw [← Nat.factorization_def _ Nat.prime_two] at bound
    exact (card_le_card sdiff_subset).trans (by omega)
  obtain ⟨p,hp,gt,le,ep,dp,f17,f19,f2931,f41⟩ := smallFiveSupplier hn ha core
  have simple (q : ℕ) (hq : q ∈ ({3,5,7,13}:Finset ℕ)) : n.factorization q = 1 := by
    rw [← core] at hq
    exact (mem_filter.mp hq).2
  have only5 (q : ℕ) (hq : q ∈ n.primeFactors) (ne : q ≠ p) :
      ¬5∣1+q^n.factorization q :=
    fsUsed hn (by decide : Nat.Prime 5) (by decide) hp
      (by rw [simple 5 (by decide),pow_one,ep]; exact dp) hq ne
  have small : p = 17 ∨ p = 23 ∨ 37 ≤ p := by
    by_cases large : 37 ≤ p
    · exact Or.inr (Or.inr large)
    have tab : ∀ t : Fin 37, 13 < t.val → t.val.Prime → 5 ∣ 1+t.val^2 →
        t.val = 17 ∨ t.val = 23 := by decide +kernel
    have := tab ⟨p,by omega⟩ gt (Nat.prime_of_mem_primeFactors hp) dp
    exact this.imp_right Or.inl
  rcases small with rfl | rfl | big
  · have no41 (e29 : n.factorization 29 = 2) (e41 : n.factorization 41 = 2) : False :=
      fsUsed hn (by decide : Nat.Prime 29) (by decide)
        (mem_pf_of_pos (by omega : 0 < n.factorization 41))
        (by rw [e29,e41]; decide) hp (by decide) (by rw [ep]; decide)
    apply le_trans _ (show K1 ≤ 29+K1+K2+K3 by omega)
    refine h1 n hn ha four core e11 sq61 s11 s61 sieve bal ep ?_ only5
    by_cases e19 : n.factorization 19 = 2
    · left
      refine ⟨e19,?_,?_⟩
      · intro e29
        apply squareBudget bal {11,17,19,29} (by decide +kernel) _ (by decide +kernel)
        intro q hq
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> assumption
      · intro e31 e41
        apply squareBudget bal {11,17,19,31,41} (by decide +kernel) _ (by decide +kernel)
        intro q hq
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
    · obtain ⟨e29,e31⟩ := f17 rfl e19
      exact Or.inr ⟨e19,e29,e31,no41 e29⟩
  · have e19 := f19 (by decide)
    have h53 : 53 ∈ n.primeFactors := by
      have d : 53 ∣ 2*n := by
        rw [← ucnt1052_formula n hn]
        refine dvd_trans ?_ (dvd_prod_of_mem (fun p => 1+p^n.factorization p) hp)
        rw [ep]
        decide
      have pr : Nat.Prime 53 := by decide
      exact Nat.mem_primeFactors.mpr ⟨pr,(pr.dvd_mul.mp d).resolve_left (by decide),hn.2.ne'⟩
    have e53 : 4 ≤ n.factorization 53 := by
      have nz : 0 < n.factorization 53 := by
        rwa [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
      have ne1 : n.factorization 53 ≠ 1 := by
        intro e
        have h : 53 ∈ ({3,5,7,13}:Finset ℕ) := by
          rw [← core]
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,h53⟩,e⟩
        exact (by decide : 53 ∉ ({3,5,7,13}:Finset ℕ)) h
      have ne2 : n.factorization 53 ≠ 2 := by
        intro e
        exact only5 53 h53 (by decide) (by rw [e]; decide)
      have ne3 : n.factorization 53 ≠ 3 := by
        intro e
        exact (sieve 53 h53 (by decide)).1 (by rw [e]; decide)
      omega
    apply le_trans _ (show K2 ≤ 29+K1+K2+K3 by omega)
    refine h2 n hn ha four core e11 sq61 s11 s61 sieve bal ep e19 e53 ?_ only5
    by_contra! h
    obtain ⟨e29,e31,e41⟩ := h
    apply squareBudget bal {11,19,23,29,31,41} (by decide +kernel) _ (by decide +kernel)
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · obtain ⟨e29,e31⟩ := f2931 big
    have only13 (q : ℕ) (hq : q ∈ n.primeFactors) (ne : q ≠ 31) :
        ¬13∣1+q^n.factorization q :=
      fsUsed hn (by decide : Nat.Prime 13) (by decide)
        (mem_pf_of_pos (by omega : 0 < n.factorization 31))
        (by rw [simple 13 (by decide),e31]; decide) hq ne
    have no25 : ¬25∣1+p^2 := by
      intro bad
      apply fsNoMore hn (by decide : Nat.Prime 5) (by decide)
      rw [simple 5 (by decide), ← ucnt1052_formula n hn]
      refine dvd_trans ?_ (dvd_prod_of_mem (fun p => 1+p^n.factorization p) hp)
      rw [ep]
      exact bad
    have no13 := only13 p hp (by omega)
    rw [ep] at no13
    apply le_trans _ (show K3 ≤ 29+K1+K2+K3 by omega)
    refine h3 n hn ha four core e11 sq61 s11 s61 sieve bal (f19 (by omega)) e29 e31 only13
      ⟨p,hp,big,le,ep,dp,no25,no13,only5,?_⟩
    intro large
    have e41 := f41 large
    refine ⟨e41,fun q hq ne => ?_⟩
    exact fsUsed hn (by decide : Nat.Prime 29) (by decide)
      (mem_pf_of_pos (by omega : 0 < n.factorization 41))
      (by rw [e29,e41]; decide) hq ne


end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1_H2_R1
