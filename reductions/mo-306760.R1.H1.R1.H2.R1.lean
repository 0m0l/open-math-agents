import OMAReductions.R_mo_306760_R1_H1_R1

-- Reduction mo-306760.R1.H1.R1.H2.R1 of step mo-306760.R1.H1.R1.H2
-- Credit: @DanielP-clario

/-!
For odd nonunitary perfect numbers coprime to 3, Hagis (Fibonacci Quarterly 28
(1990), Proposition 1) gives at least 7 prime factors, or at least 15 if also
coprime to 5. We exclude 5, 6, and 7 prime factors: an exhaustive finite
support certificate leaves four possible seven-prime sets; adaptive rational
interval boxes exclude every positive even exponent vector for those sets.
We use the parent's normalized identity without duplicating it.
-/

namespace OMA.R_mo_306760_R1_H1_R1_H2_R1
open Finset

private def small : Finset ℕ := {5,7,11,13,17,19,23,29,31,37}
private def candidates : Finset (Finset ℕ) :=
  {{5,7,11,13,17,19,23},{5,7,11,13,17,19,29},
   {5,7,11,13,17,19,31},{5,7,11,13,17,19,37}}
private def ratio (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
private def cap (T : Finset ℕ) : ℚ := (∏ p ∈ T, ratio p) * (41/40 : ℚ)^(7-T.card)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem finite_cert :
    ∀ T ∈ small.powerset, T.card ≤ 7 → 2 < cap T → T ∈ candidates := by
  decide +kernel

private theorem candidate_card : ∀ T ∈ candidates, T.card = 7 := by decide +kernel

private theorem prime_cut (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (h : p ∉ small) : 41 ≤ p := by
  by_contra! hlt
  have hc : ∀ p : Fin 41, p.val.Prime → 5 ≤ p.val → p.val ∈ small := by decide +kernel
  exact h (hc ⟨p,hlt⟩ hp h5)

private theorem ratio_nonneg {p : ℕ} (h : 5 ≤ p) : 0 ≤ ratio p := by
  have hp : (5:ℚ) ≤ p := by exact_mod_cast h
  unfold ratio
  exact div_nonneg (by linarith) (by linarith)

private theorem ratio_le_tail {p : ℕ} (h : 41 ≤ p) : ratio p ≤ (41/40:ℚ) := by
  have hp : (41:ℚ) ≤ p := by exact_mod_cast h
  unfold ratio
  apply (div_le_iff₀ (by linarith : 0 < (p:ℚ)-1)).mpr
  linarith

private theorem support_classify {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ 5 ≤ p)
    (hc : S.card ≤ 7) (hbig : 2 < ∏ p ∈ S, ratio p) :
    S ∈ candidates := by
  let T := S ∩ small
  have hTS : T ⊆ S := Finset.inter_subset_left
  have hTm : T ∈ small.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have hTcard : T.card ≤ 7 := (Finset.card_le_card hTS).trans hc
  have htail (p : ℕ) (hpm : p ∈ S \ T) : 41 ≤ p := by
    obtain ⟨hpS,hpT⟩ := Finset.mem_sdiff.mp hpm
    exact prime_cut p (hp p hpS).1 (hp p hpS).2 (fun h => hpT (Finset.mem_inter.mpr ⟨hpS,h⟩))
  have htailprod : ∏ p ∈ S \ T, ratio p ≤ (41/40:ℚ)^((S \ T).card) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hpm
      exact ratio_nonneg (hp p (Finset.mem_sdiff.mp hpm).1).2
    · intro p hpm
      exact ratio_le_tail (htail p hpm)
  rw [Finset.card_sdiff_of_subset hTS] at htailprod
  have hpow : (41/40:ℚ)^(S.card - T.card) ≤ (41/40:ℚ)^(7-T.card) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hnon : 0 ≤ ∏ p ∈ T, ratio p :=
    Finset.prod_nonneg fun p hpm => ratio_nonneg (hp p (hTS hpm)).2
  have hs : ∏ p ∈ S, ratio p ≤ cap T := by
    rw [← Finset.prod_sdiff hTS, cap]
    simpa only [mul_comm ((41/40:ℚ)^(7-T.card))] using
      mul_le_mul_of_nonneg_right (htailprod.trans hpow) hnon
  have hcan := finite_cert T hTm hTcard (hbig.trans_le hs)
  have hcard := candidate_card T hcan
  have heq : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
  exact heq ▸ hcan

private def F (p x : Fin 7 → ℚ) : ℚ :=
  (∏ i : Fin 7, (p i-x i)/(p i-1)) - (∏ i : Fin 7, (1+x i))

private theorem antitoneF {p x y : Fin 7 → ℚ}
    (hp : ∀ i, 1 < p i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, y i ≤ 1)
    (hxy : ∀ i, x i ≤ y i) : F p y ≤ F p x := by
  unfold F
  apply sub_le_sub
  · apply Finset.prod_le_prod
    · intro i _
      exact div_nonneg (by linarith [hp i, hy i]) (by linarith [hp i])
    · intro i _
      exact div_le_div_of_nonneg_right (by linarith [hxy i]) (by linarith [hp i])
  · apply Finset.prod_le_prod
    · intro i _
      linarith [hx i]
    · intro i _
      linarith [hxy i]

private theorem reciprocal_le_one {p : ℚ} (hp : 1 < p) (e : ℕ) : 1/p^e ≤ 1 := by
  have h : (1:ℚ) ≤ p^e := one_le_pow₀ hp.le
  exact (div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using h)

private inductive BoxTree where
  | leaf
  | split (i : Fin 7) (l r : BoxTree)

private def loTag (p : Fin 7 → ℚ) (t : Fin 7 → ℕ × Bool) (i : Fin 7) : ℚ :=
  if (t i).2 then 0 else 1/(p i)^(t i).1

private def hiTag (p : Fin 7 → ℚ) (t : Fin 7 → ℕ × Bool) (i : Fin 7) : ℚ :=
  1/(p i)^(t i).1

private def validTag (t : Fin 7 → ℕ × Bool) (e : Fin 7 → ℕ) : Prop :=
  ∀ i, if (t i).2 then (t i).1 ≤ e i else e i = (t i).1

private theorem boxTag_excludes (p : Fin 7 → ℚ) (t : Fin 7 → ℕ × Bool) (e : Fin 7 → ℕ)
    (hp : ∀ i, 1 < p i) (he : validTag t e)
    (cert : F p (loTag p t) < 1 ∨ 1 < F p (hiTag p t)) :
    F p (fun i => 1/(p i)^(e i)) ≠ 1 := by
  have hpos (i : Fin 7) : 0 < p i := by linarith [hp i]
  let x : Fin 7 → ℚ := fun i => 1/(p i)^(e i)
  have hlo : ∀ i, loTag p t i ≤ x i := by
    intro i
    unfold loTag
    have hh := he i
    by_cases h : (t i).2 = true
    · simp only [h, if_true]
      dsimp [x]
      exact div_nonneg (by norm_num) (pow_nonneg (hpos i).le _)
    · simp [h] at hh
      simp [h,x,hh]
  have hhi : ∀ i, x i ≤ hiTag p t i := by
    intro i
    unfold hiTag
    have hh := he i
    by_cases h : (t i).2 = true
    · simp [h] at hh
      dsimp [x]
      exact one_div_le_one_div_of_le (pow_pos (hpos i) _) (pow_le_pow_right₀ (hp i).le hh)
    · simp [h] at hh
      dsimp [x]
      rw [hh]
  have hln : ∀ i, 0 ≤ loTag p t i := by
    intro i
    unfold loTag
    split
    · exact le_rfl
    · exact div_nonneg (by norm_num) (pow_nonneg (hpos i).le _)
  have hxn : ∀ i, 0 ≤ x i := by intro i; dsimp [x]; exact div_nonneg (by norm_num) (pow_nonneg (hpos i).le _)
  have hxu : ∀ i, x i ≤ 1 := fun i => reciprocal_le_one (hp i) _
  have hhu : ∀ i, hiTag p t i ≤ 1 := fun i => reciprocal_le_one (hp i) _
  have hUpper := antitoneF hp hln hxu hlo
  have hLower := antitoneF hp hxn hhu hhi
  intro h
  change F p x = 1 at h
  rcases cert with hu | hl
  · linarith only [h,hUpper,hu]
  · linarith only [h,hLower,hl]

private def checkTree (p : Fin 7 → ℚ) (t : Fin 7 → ℕ × Bool) : BoxTree → Bool
  | .leaf => decide (F p (loTag p t) < 1 ∨ 1 < F p (hiTag p t))
  | .split i l r =>
    (t i).2 &&
      checkTree p (Function.update t i ((t i).1,false)) l &&
      checkTree p (Function.update t i ((t i).1+2,true)) r

private theorem tree_sound (p : Fin 7 → ℚ) (e : Fin 7 → ℕ)
    (hp : ∀ i, 1 < p i) (he : ∀ i, Even (e i))
    (tree : BoxTree) (t : Fin 7 → ℕ × Bool)
    (ht : ∀ i, Even (t i).1) (hv : validTag t e) (hc : checkTree p t tree = true) :
    F p (fun i => 1/(p i)^(e i)) ≠ 1 := by
  induction tree generalizing t with
  | leaf =>
    have hcert : F p (loTag p t) < 1 ∨ 1 < F p (hiTag p t) := of_decide_eq_true hc
    exact boxTag_excludes p t e hp hv hcert
  | split i l r ihl ihr =>
    simp only [checkTree, Bool.and_eq_true] at hc
    obtain ⟨⟨htail,hl⟩,hr⟩ := hc
    by_cases hh : e i = (t i).1
    · apply ihl (Function.update t i ((t i).1,false)) ?_ ?_ hl
      · intro j
        by_cases hj : j=i
        · subst j; simpa using ht i
        · simpa [Function.update_of_ne hj] using ht j
      · intro j
        by_cases hj : j=i
        · subst j; simpa using hh
        · simpa [Function.update_of_ne hj] using hv j
    · have hlow : (t i).1 ≤ e i := by simpa [htail] using hv i
      have hnext : (t i).1+2 ≤ e i := by
        have h₁ := Nat.even_iff.mp (he i)
        have h₂ := Nat.even_iff.mp (ht i)
        omega
      apply ihr (Function.update t i ((t i).1+2,true)) ?_ ?_ hr
      · intro j
        by_cases hj : j=i
        · subst j; simp only [Function.update_self]
          exact (ht i).add (by decide)
        · simpa [Function.update_of_ne hj] using ht j
      · intro j
        by_cases hj : j=i
        · subst j; simpa using hnext
        · simpa [Function.update_of_ne hj] using hv j

private theorem tree_from_start (p : Fin 7 → ℚ) (e : Fin 7 → ℕ)
    (hp : ∀ i, 1 < p i) (he : ∀ i, Even (e i)) (h2 : ∀ i, 2 ≤ e i)
    (tree : BoxTree) (hc : checkTree p (fun _ => (2,true)) tree = true) :
    F p (fun i => 1/(p i)^(e i)) ≠ 1 := by
  exact tree_sound p e hp he tree (fun _ => (2,true)) (by intro; decide) (by exact h2) hc
private def tree23 : BoxTree := (.split 0 .leaf (.split 1 (.split 2 (.split 3 .leaf (.split 4 .leaf (.split 5 .leaf (.split 6 .leaf (.split 0 .leaf .leaf))))) (.split 3 (.split 4 (.split 5 .leaf (.split 6 .leaf (.split 0 .leaf .leaf))) (.split 5 (.split 6 .leaf (.split 0 .leaf .leaf)) (.split 6 (.split 0 .leaf .leaf) .leaf))) (.split 4 (.split 5 (.split 6 (.split 0 .leaf .leaf) .leaf) .leaf) .leaf))) .leaf))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem cert23 : checkTree ![5,7,11,13,17,19,23] (fun _ => (2,true)) tree23 = true := by decide +kernel

private theorem excludes_23 (e : Fin 7 → ℕ) (he : ∀ i, Even (e i)) (h2 : ∀ i, 2 ≤ e i) :
  F ![5,7,11,13,17,19,23] (fun i => 1/(![5,7,11,13,17,19,23] : Fin 7 → ℚ) i ^ (e i)) ≠ 1 :=
    tree_from_start _ e (by decide) he h2 tree23 cert23

private def tree29 : BoxTree := (.split 0 .leaf (.split 1 .leaf (.split 2 (.split 3 (.split 4 .leaf (.split 5 .leaf (.split 0 .leaf .leaf))) (.split 4 (.split 5 (.split 0 .leaf (.split 6 (.split 1 (.split 0 .leaf (.split 3 (.split 0 .leaf .leaf) .leaf)) .leaf) .leaf)) .leaf) .leaf)) .leaf)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem cert29 : checkTree ![5,7,11,13,17,19,29] (fun _ => (2,true)) tree29 = true := by decide +kernel

private theorem excludes_29 (e : Fin 7 → ℕ) (he : ∀ i, Even (e i)) (h2 : ∀ i, 2 ≤ e i) :
  F ![5,7,11,13,17,19,29] (fun i => 1/(![5,7,11,13,17,19,29] : Fin 7 → ℚ) i ^ (e i)) ≠ 1 :=
    tree_from_start _ e (by decide) he h2 tree29 cert29

private def tree31 : BoxTree := (.split 0 .leaf (.split 1 .leaf (.split 2 (.split 3 .leaf (.split 4 (.split 5 .leaf (.split 0 .leaf (.split 6 .leaf (.split 1 .leaf .leaf)))) (.split 5 (.split 0 .leaf (.split 6 (.split 1 .leaf (.split 0 .leaf (.split 3 .leaf (.split 4 (.split 1 (.split 0 (.split 3 .leaf .leaf) .leaf) .leaf) .leaf)))) .leaf)) .leaf))) (.split 3 (.split 4 (.split 5 (.split 0 .leaf (.split 6 .leaf (.split 1 .leaf .leaf))) (.split 0 (.split 6 .leaf .leaf) .leaf)) .leaf) .leaf))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem cert31 : checkTree ![5,7,11,13,17,19,31] (fun _ => (2,true)) tree31 = true := by decide +kernel

private theorem excludes_31 (e : Fin 7 → ℕ) (he : ∀ i, Even (e i)) (h2 : ∀ i, 2 ≤ e i) :
  F ![5,7,11,13,17,19,31] (fun i => 1/(![5,7,11,13,17,19,31] : Fin 7 → ℚ) i ^ (e i)) ≠ 1 :=
    tree_from_start _ e (by decide) he h2 tree31 cert31

private def tree37 : BoxTree := (.split 0 .leaf (.split 1 .leaf (.split 2 .leaf (.split 3 .leaf (.split 4 .leaf (.split 5 (.split 0 .leaf (.split 6 .leaf (.split 1 .leaf (.split 2 (.split 0 .leaf (.split 3 (.split 4 .leaf (.split 1 .leaf (.split 0 .leaf (.split 6 .leaf .leaf)))) .leaf)) (.split 0 (.split 3 .leaf .leaf) .leaf))))) (.split 0 (.split 6 (.split 1 .leaf .leaf) .leaf) .leaf)))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem cert37 : checkTree ![5,7,11,13,17,19,37] (fun _ => (2,true)) tree37 = true := by decide +kernel

private theorem excludes_37 (e : Fin 7 → ℕ) (he : ∀ i, Even (e i)) (h2 : ∀ i, 2 ≤ e i) :
  F ![5,7,11,13,17,19,37] (fun i => 1/(![5,7,11,13,17,19,37] : Fin 7 → ℚ) i ^ (e i)) ≠ 1 :=
    tree_from_start _ e (by decide) he h2 tree37 cert37


private def noFivePrimes : Finset ℕ := {7,11,13,17,19,23,29,31,37,41,43,47,53,59}

private theorem noFive_cut (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (h : p ∉ noFivePrimes) :
    61 ≤ p := by
  by_contra! hlt
  have hc : ∀ p : Fin 61, p.val.Prime → 7 ≤ p.val → p.val ∈ noFivePrimes := by decide +kernel
  exact h (hc ⟨p,hlt⟩ hp h7)

private theorem ratio_le_61 {p : ℕ} (h : 61 ≤ p) : ratio p ≤ (61/60:ℚ) := by
  have hp : (61:ℚ) ≤ p := by exact_mod_cast h
  unfold ratio
  apply (div_le_iff₀ (by linarith : 0 < (p:ℚ)-1)).mpr
  linarith

private theorem ratio_ge_61 {p : ℕ} (h : p ∈ noFivePrimes) : (61/60:ℚ) ≤ ratio p := by
  have hc : ∀ p ∈ noFivePrimes, (61/60:ℚ) ≤ ratio p := by decide +kernel
  exact hc p h

private theorem noFive_bound {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ 7 ≤ p)
    (hc : S.card ≤ 14) : ∏ p ∈ S, ratio p < 2 := by
  let T := S ∩ noFivePrimes
  have hTS : T ⊆ S := Finset.inter_subset_left
  have hTB : T ⊆ noFivePrimes := Finset.inter_subset_right
  have hbcard : noFivePrimes.card = 14 := by decide
  have htail (p : ℕ) (hpm : p ∈ S \ T) : 61 ≤ p := by
    obtain ⟨hpS,hpT⟩ := Finset.mem_sdiff.mp hpm
    exact noFive_cut p (hp p hpS).1 (hp p hpS).2 (fun h => hpT (Finset.mem_inter.mpr ⟨hpS,h⟩))
  have htailprod : ∏ p ∈ S \ T, ratio p ≤ (61/60:ℚ)^((S \ T).card) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hpm
      exact ratio_nonneg (by have := (hp p (Finset.mem_sdiff.mp hpm).1).2; omega)
    · intro p hpm
      exact ratio_le_61 (htail p hpm)
  have hmissing : (61/60:ℚ)^((noFivePrimes \ T).card) ≤ ∏ p ∈ noFivePrimes \ T, ratio p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (by intro _ _; norm_num)
      (fun p hpm => ratio_ge_61 (Finset.mem_sdiff.mp hpm).1)
  have hcomp : (S \ T).card ≤ (noFivePrimes \ T).card := by
    rw [Finset.card_sdiff_of_subset hTS, Finset.card_sdiff_of_subset hTB, hbcard]
    omega
  have hpow : (61/60:ℚ)^((S \ T).card) ≤ (61/60:ℚ)^((noFivePrimes \ T).card) :=
    pow_le_pow_right₀ (by norm_num) hcomp
  have hnon : 0 ≤ ∏ p ∈ T, ratio p :=
    Finset.prod_nonneg fun p hpm => ratio_nonneg (by have := (hp p (hTS hpm)).2; omega)
  have hs : ∏ p ∈ S, ratio p ≤ ∏ p ∈ noFivePrimes, ratio p := by
    rw [← Finset.prod_sdiff hTS, ← Finset.prod_sdiff hTB]
    exact mul_le_mul_of_nonneg_right ((htailprod.trans hpow).trans hmissing) hnon
  exact hs.trans_lt (by decide +kernel)

private def NRatio (S : Finset ℕ) (e : ℕ → ℕ) : ℚ :=
  (∏ p ∈ S, ((p:ℚ)-1/(p:ℚ)^(e p))/((p:ℚ)-1)) -
  (∏ p ∈ S, (1+1/(p:ℚ)^(e p)))

private theorem large_product {S : Finset ℕ} (e : ℕ → ℕ)
    (hp : ∀ p ∈ S, 5 ≤ p) (hne : S.Nonempty) (h : NRatio S e = 1) :
    2 < ∏ p ∈ S, ratio p := by
  have hpq (p : ℕ) (hpm : p ∈ S) : (1:ℚ) < p := by
    have := hp p hpm
    exact_mod_cast (show 1 < p by omega)
  have hx (p : ℕ) (hpm : p ∈ S) : 0 < (1:ℚ)/(p:ℚ)^(e p) :=
    div_pos (by norm_num) (pow_pos (by linarith [hpq p hpm]) _)
  have hx1 (p : ℕ) (hpm : p ∈ S) : (1:ℚ)/(p:ℚ)^(e p) ≤ 1 :=
    reciprocal_le_one (hpq p hpm) _
  have hs : ∏ p ∈ S, ((p:ℚ)-1/(p:ℚ)^(e p))/((p:ℚ)-1) ≤ ∏ p ∈ S, ratio p := by
    apply Finset.prod_le_prod
    · intro p hpm
      exact div_nonneg (by linarith [hpq p hpm,hx1 p hpm]) (by linarith [hpq p hpm])
    · intro p hpm
      unfold ratio
      exact div_le_div_of_nonneg_right (by linarith [hx p hpm]) (by linarith [hpq p hpm])
  have hu : 1 < ∏ p ∈ S, (1+1/(p:ℚ)^(e p)) := by
    have hh := Finset.prod_lt_prod_of_nonempty (s:=S) (f:=fun (_ : ℕ) => (1:ℚ))
      (g:=fun (p : ℕ) => 1+1/(p:ℚ)^(e p)) (fun _ _ => by norm_num)
      (fun p hpm => by linarith [hx p hpm]) hne
    simpa only [Finset.prod_const_one] using hh
  unfold NRatio at h
  linarith only [hs,hu,h]

private theorem named_excludes (S : Finset ℕ) (e : ℕ → ℕ) (p : Fin 7 → ℕ) (q : Fin 7 → ℚ)
    (hS : Finset.univ.image p = S) (hinj : Function.Injective p)
    (hc : ∀ i, q i = (p i : ℚ))
    (he : ∀ p ∈ S, Even (e p)) (h2 : ∀ p ∈ S, 2 ≤ e p)
    (cert : ∀ v : Fin 7 → ℕ, (∀ i, Even (v i)) → (∀ i, 2 ≤ v i) →
      F q (fun i => 1/(q i)^(v i)) ≠ 1)
    (h : NRatio S e = 1) : False := by
  have hmem (i : Fin 7) : p i ∈ S := by
    rw [← hS]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  apply cert (fun i => e (p i)) (fun i => he _ (hmem i)) (fun i => h2 _ (hmem i))
  unfold F
  simp_rw [hc]
  unfold NRatio at h
  rw [← hS, Finset.prod_image hinj.injOn, Finset.prod_image hinj.injOn] at h
  exact h

private theorem exclude_upto_seven (S : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 5 ≤ p)
    (he : ∀ p ∈ S, Even (e p)) (h2 : ∀ p ∈ S, 2 ≤ e p)
    (hl : 5 ≤ S.card) (hu : S.card ≤ 7) (h : NRatio S e = 1) : False := by
  have hb := large_product e (fun p hpm => (hp p hpm).2)
    (Finset.card_pos.mp (by omega)) h
  have hs := support_classify hp hu hb
  simp only [candidates,Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with hs | hs | hs | hs
  · exact named_excludes S e ![5,7,11,13,17,19,23] ![5,7,11,13,17,19,23]
      (by rw [hs]; decide +kernel) (by decide) (by decide) he h2 excludes_23 h
  · exact named_excludes S e ![5,7,11,13,17,19,29] ![5,7,11,13,17,19,29]
      (by rw [hs]; decide +kernel) (by decide) (by decide) he h2 excludes_29 h
  · exact named_excludes S e ![5,7,11,13,17,19,31] ![5,7,11,13,17,19,31]
      (by rw [hs]; decide +kernel) (by decide) (by decide) he h2 excludes_31 h
  · exact named_excludes S e ![5,7,11,13,17,19,37] ![5,7,11,13,17,19,37]
      (by rw [hs]; decide +kernel) (by decide) (by decide) he h2 excludes_37 h


open OMA.S_mo_306760

/-- Remaining odd nonunitary-perfect candidates containing 5 have at least eight primes. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → Odd n → IsSquare n →
  3 ∉ n.primeFactors → 5 ∈ n.primeFactors → 8 ≤ n.primeFactors.card →
  nonunitaryDivisorSum n ≠ n

/-- Remaining candidates without 3 or 5 have at least fifteen primes (Hagis). -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → IsSquare n →
  3 ∉ n.primeFactors → 5 ∉ n.primeFactors → 15 ≤ n.primeFactors.card →
  nonunitaryDivisorSum n ≠ n

theorem main : H1 → H2 → OMA.R_mo_306760_R1_H1_R1.H2 := by
  intro withFive withoutFive n hn ho hsq h3 hcard h
  have hp (p : ℕ) (hpm : p ∈ n.primeFactors) : p.Prime ∧ 5 ≤ p := by
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hp2 : p ≠ 2 := fun he => ho.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hpm)
    have hp3 : p ≠ 3 := fun he => h3 (he ▸ hpm)
    have hodd := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
    have hpl := hpp.two_le
    exact ⟨hpp, by omega⟩
  have hexp (p : ℕ) (hpm : p ∈ n.primeFactors) :
      Even (n.factorization p) ∧ 2 ≤ n.factorization p := by
    have hpos := (Nat.prime_of_mem_primeFactors hpm).factorization_pos_of_dvd
      hn.ne' (Nat.dvd_of_mem_primeFactors hpm)
    obtain ⟨m,hm⟩ := hsq
    have hm0 : m ≠ 0 := by
      intro hz
      simp [hz] at hm
      omega
    have hfac : n.factorization p = m.factorization p + m.factorization p := by
      rw [hm, Nat.factorization_mul hm0 hm0,Finsupp.add_apply]
    exact ⟨⟨_,hfac⟩,by omega⟩
  have heq : NRatio n.primeFactors n.factorization = 1 :=
    NonunitaryFourCertificates.normalizedIdentity hn h
  have hc8 : 8 ≤ n.primeFactors.card := by
    by_contra! hsmall
    exact exclude_upto_seven n.primeFactors n.factorization hp
      (fun p hpm => (hexp p hpm).1) (fun p hpm => (hexp p hpm).2)
      hcard (by omega) heq
  by_cases h5 : 5 ∈ n.primeFactors
  · exact withFive n hn ho hsq h3 h5 hc8 h
  · have hp7 (p : ℕ) (hpm : p ∈ n.primeFactors) : p.Prime ∧ 7 ≤ p := by
      have ⟨hq,hp5⟩ := hp p hpm
      have hpne : p ≠ 5 := fun he => h5 (he ▸ hpm)
      have hp2 : p ≠ 2 := by omega
      have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two hp2)
      exact ⟨hq,by omega⟩
    have hc15 : 15 ≤ n.primeFactors.card := by
      by_contra! hsmall
      have hupper := noFive_bound hp7 (by omega)
      have hlower := large_product n.factorization (fun p hpm => (hp p hpm).2)
        (Finset.card_pos.mp (by omega)) heq
      exact (lt_asymm hupper hlower)
    exact withoutFive n hn ho hsq h3 h5 hc15 h

end OMA.R_mo_306760_R1_H1_R1_H2_R1

