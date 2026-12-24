import OMAReductions.R_oeis_a247190_R1_H2_R1

/-!
See Rokowska and Schinzel, as discussed in section 1 of
T. Trudgian, arXiv 1310.6403, for the classical restrictions.
We use the reflection lemma from the merged A247190 R1.H1 proof.

The missing nonzero value is the negative of the central factorial.
Reflection forces negative partners to have the same parity. On even
indices below the center, combine each factorial with its reflection
by adding them. These sums are nonzero and distinct, and they pair by
negation. This proves p = 5 mod 8 without evaluating a long product.
-/

open Finset

private theorem fact_refl (p : ℕ) [Fact p.Prime] :
    ∀ k : ℕ, k ≤ p - 1 → ((k.factorial * (p - 1 - k).factorial : ℕ) : ZMod p) = (-1) ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [ZMod.wilsons_lemma]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hp := (Fact.out : p.Prime).two_le
    have e : p - 1 - k = (p - 1 - (k + 1)) + 1 := by omega
    rw [e, Nat.factorial_succ] at h1
    have hc : ((p - 1 - (k + 1) + 1 : ℕ) : ZMod p) = -((k : ZMod p) + 1) := by
      have : (p - 1 - (k + 1) + 1 : ℕ) + (k + 1) = p := by omega
      have h2 : (((p - 1 - (k + 1) + 1 : ℕ) + (k + 1) : ℕ) : ZMod p) = 0 := by
        rw [this]; exact ZMod.natCast_self p
      push_cast at h2 ⊢
      linear_combination h2
    push_cast at hc h1 ⊢
    rw [hc] at h1
    rw [Nat.factorial_succ]
    push_cast
    rw [pow_succ] at h1 ⊢
    linear_combination (-1 : ZMod p) * h1


private def F (p i : ℕ) : ZMod p := i.factorial

private def DistinctFacts (p : ℕ) : Prop :=
  ∀ i j : ℕ, 2 ≤ i → i ≤ p-1 → 2 ≤ j → j ≤ p-1 → F p i = F p j → i = j

private theorem refl_prod {p : ℕ} [Fact p.Prime] {i : ℕ} (hi : i ≤ p-1) :
    F p i * F p (p-1-i) = if i%2 = 0 then -1 else 1 := by
  have he := fact_refl p i hi
  rw [Nat.cast_mul] at he
  unfold F
  rw [he]
  split
  · exact Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)
  · exact Even.neg_one_pow (by rw [Nat.even_iff]; omega)

private theorem facts_ne {p i : ℕ} [Fact p.Prime] (hi : i ≤ p-1) : F p i ≠ 0 := by
  have h := refl_prod hi
  intro hz
  rw [hz,zero_mul] at h
  split at h <;> simp at h

private theorem ends {p : ℕ} [Fact p.Prime] (h5 : 5 < p) :
    F p (p-2) = 1 ∧ F p (p-1) = -1 := by
  have hh := refl_prod (p:=p) (i:=1) (by omega)
  rw [show p-1-1 = p-2 by omega] at hh
  exact ⟨by simpa [F] using hh,ZMod.wilsons_lemma p⟩

private theorem opp_ne {p i : ℕ} [Fact p.Prime] (h5 : 5 < p) (hi : i ≤ p-1) :
    F p i ≠ -F p i := by
  have hn : (2 : ZMod p) ≠ 0 := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hh
    omega
  intro he
  exact mul_ne_zero hn (facts_ne hi) (by linear_combination he)

private theorem opp_parity {p i j : ℕ} [Fact p.Prime] (hd : DistinctFacts p)
    (hi : 2 ≤ i) (hi' : i ≤ p-3) (hj : 2 ≤ j) (hj' : j ≤ p-3)
    (he : F p i = -F p j) : i%2 = j%2 := by
  by_contra hn
  have ei := refl_prod (p:=p) (i:=i) (by omega)
  have ej := refl_prod (p:=p) (i:=j) (by omega)
  rw [he] at ei
  have eq : F p (p-1-i) = F p (p-1-j) := by
    apply mul_left_cancel₀ (facts_ne (show j ≤ p-1 by omega))
    split at ei <;> split at ej <;> first | omega | linear_combination -ei - ej
  have := hd _ _ (by omega) (by omega) (by omega) (by omega) eq
  omega

private theorem missing {p : ℕ} [Fact p.Prime] (h5 : 5 < p) (h4 : p%4 = 1)
    (hd : DistinctFacts p) (i : ℕ) (hi : 2 ≤ i) (hi' : i ≤ p-1) :
    F p i ≠ -F p ((p-1)/2) := by
  let h := (p-1)/2
  change F p i ≠ -F p h
  intro he
  have hh := refl_prod (p:=p) (i:=h) (by omega)
  rw [show p-1-h = h by omega,if_pos (show h%2 = 0 by omega)] at hh
  have hi3 : i ≤ p-3 := by
    obtain ⟨e1,e2⟩ := ends (p:=p) h5
    have hne1 : i ≠ p-1 := by
      intro hx
      rw [hx,e2] at he
      have := hd h (p-2) (by omega) (by omega) (by omega) (by omega)
        (by rw [e1]; exact (neg_injective he).symm)
      omega
    have hne2 : i ≠ p-2 := by
      intro hx
      rw [hx,e1] at he
      have := hd h (p-1) (by omega) (by omega) (by omega) (by omega)
        (by rw [e2]; linear_combination he)
      omega
    omega
  have hpar := opp_parity hd hi hi3 (by omega) (by omega) he
  have ei := refl_prod (p:=p) (i:=i) hi'
  rw [if_pos (by omega : i%2 = 0)] at ei
  have eq : F p (p-1-i) = F p i := by
    apply mul_left_cancel₀ (facts_ne hi')
    rw [ei,he,neg_mul_neg,hh]
  have := hd _ _ (by omega) (by omega) hi hi' eq
  rw [show i = h by omega] at he
  exact opp_ne h5 (by omega) he

private theorem partners {p : ℕ} [Fact p.Prime] (h5 : 5 < p) (h4 : p%4 = 1)
    (hd : DistinctFacts p) {i : ℕ} (hi : 2 ≤ i) (hi' : i ≤ p-3)
    (hi0 : i ≠ (p-1)/2) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ p-3 ∧ j ≠ (p-1)/2 ∧ i ≠ j ∧
      i%2 = j%2 ∧ F p i = -F p j := by
  let A := (Icc 2 (p-1)).image (F p)
  let c := -F p ((p-1)/2)
  have ha : A.card = p-2 := by
    have inj : Set.InjOn (F p) (Icc 2 (p-1) : Finset ℕ) := by
      intro x hx y hy
      exact hd x y (mem_Icc.mp hx).1 (mem_Icc.mp hx).2 (mem_Icc.mp hy).1 (mem_Icc.mp hy).2
    unfold A
    rw [Finset.card_image_of_injOn inj,Nat.card_Icc]
    omega
  have cn : c ∉ A := by
    intro hc
    obtain ⟨k,hk,h⟩ := mem_image.mp hc
    exact missing h5 h4 hd k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 h
  have zn : (0 : ZMod p) ∉ insert c A := by
    rw [mem_insert]
    rintro (hz | hz)
    · exact (neg_ne_zero.mpr (facts_ne (show (p-1)/2 ≤ p-1 by omega))) hz.symm
    · obtain ⟨k,hk,h⟩ := mem_image.mp hz
      exact facts_ne (mem_Icc.mp hk).2 h
  have hall : insert 0 (insert c A) = (univ : Finset (ZMod p)) := by
    apply Finset.eq_univ_of_card
    rw [card_insert_of_notMem zn,card_insert_of_notMem cn,ha,ZMod.card]
    omega
  have hx : -F p i ∈ insert 0 (insert c A) := by rw [hall]; exact mem_univ _
  rw [mem_insert,mem_insert] at hx
  rcases hx with hz | hc | ha'
  · exact (neg_ne_zero.mpr (facts_ne (show i ≤ p-1 by omega)) hz).elim
  · exact (hi0 (hd _ _ hi (by omega) (by omega) (by omega) (neg_injective hc))).elim
  obtain ⟨j,hj,h⟩ := mem_image.mp ha'
  obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
  have he : F p i = -F p j := by rw [h,neg_neg]
  have hj3 : j ≤ p-3 := by
    obtain ⟨e1,e2⟩ := ends (p:=p) h5
    by_contra! hgt
    rcases (show j = p-2 ∨ j = p-1 by omega) with rfl | rfl
    · have := hd i (p-1) hi (by omega) (by omega) (by omega) (by rw [he,e1,e2])
      omega
    · have := hd i (p-2) hi (by omega) (by omega) (by omega) (by rw [he,e1,e2,neg_neg])
      omega
  have hnc : j ≠ (p-1)/2 := fun eq => missing h5 h4 hd i hi (by omega) (eq ▸ he)
  have hne : i ≠ j := by rintro rfl; exact opp_ne h5 (by omega) he
  exact ⟨j,hj,hj3,hnc,hne,opp_parity hd hi hi' hj hj3 he,he⟩

private theorem mod_eight {p : ℕ} [Fact p.Prime] (h5 : 5 < p) (h4 : p%4 = 1)
    (hd : DistinctFacts p) : p%8 = 5 := by
  let L := Ico 1 ((p-1)/4)
  let G := fun i : ℕ => F p i + F p (p-1-i)
  let S := L.image (fun a => G (2*a))
  have even_prod : ∀ i : ℕ, i ≤ p-1 → i%2 = 0 →
      F p i * F p (p-1-i) = -1 := by
    intro i hi he
    rw [refl_prod hi, if_pos he]
  have inj : Set.InjOn (fun a => G (2*a)) (L : Set ℕ) := by
    intro a ha b hb heq
    obtain ⟨ha,ha'⟩ := mem_Ico.mp ha
    obtain ⟨hb,hb'⟩ := mem_Ico.mp hb
    change F p (2*a) + F p (p-1-2*a) = F p (2*b) + F p (p-1-2*b) at heq
    have e1 := even_prod (2*a) (by omega) (by omega)
    have e2 := even_prod (2*b) (by omega) (by omega)
    have hmul : (F p (2*a)-F p (2*b)) * (F p (2*a)-F p (p-1-2*b)) = 0 := by
      linear_combination F p (2*a)*heq - e1 + e2
    rcases mul_eq_zero.mp hmul with h | h <;>
      have := hd _ _ (by omega) (by omega) (by omega) (by omega) (sub_eq_zero.mp h) <;>
      omega
  have nz : ∀ z ∈ S, z ≠ 0 := by
    intro z hz he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,ha'⟩ := mem_Ico.mp ha
    change F p (2*a) + F p (p-1-2*a) = 0 at he
    have e := even_prod (2*a) (by omega) (by omega)
    have hs : F p (2*a)*F p (2*a) = 1 := by
      linear_combination F p (2*a)*he - e
    obtain ⟨e1,e2⟩ := ends (p:=p) h5
    rcases mul_self_eq_one_iff.mp hs with h | h
    · have := hd _ _ (by omega) (by omega) (by omega) (by omega) (h.trans e1.symm)
      omega
    · have := hd _ _ (by omega) (by omega) (by omega) (by omega) (h.trans e2.symm)
      omega
  have neg_mem : ∀ z ∈ S, -z ∈ S := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,ha'⟩ := mem_Ico.mp ha
    obtain ⟨j,hj,hj',hj0,_,hj2,he⟩ :=
      partners (i:=2*a) h5 h4 hd (by omega) (by omega) (by omega)
    have e1 := even_prod (2*a) (by omega) (by omega)
    have e2 := even_prod j (by omega) (by omega)
    have eq : F p (p-1-j) = -F p (p-1-2*a) := by
      apply mul_left_cancel₀ (facts_ne (show j ≤ p-1 by omega))
      rw [he] at e1
      linear_combination e2 - e1
    have hs : G j = -G (2*a) := by unfold G; rw [he,eq]; ring
    by_cases hlt : j < (p-1)/2
    · refine mem_image.mpr ⟨j/2,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      rwa [show 2*(j/2) = j by omega]
    · refine mem_image.mpr ⟨(p-1-j)/2,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      rw [show 2*((p-1-j)/2) = p-1-j by omega,← hs]
      unfold G
      rw [show p-1-(p-1-j) = j by omega,add_comm]
  have hsum : ∑ _z ∈ S, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun z _ => -z) (by intros; decide) ?_ neg_mem
      (by intros; exact neg_neg _)
    intro z hz _ h
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro hx
      have hh := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hx)
      have := Nat.le_of_dvd (by decide) hh
      omega
    exact mul_ne_zero htwo (nz z hz) (by linear_combination -h)
  have he : 2 ∣ S.card := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hsum)
  change 2 ∣ (L.image (fun a => G (2*a))).card at he
  rw [card_image_of_injOn inj] at he
  unfold L at he
  rw [Nat.card_Ico] at he
  omega

private theorem no_five {p : ℕ} [Fact p.Prime] (h5 : 5 < p)
    (hd : DistinctFacts p) (x : ZMod p) (hx : x^2 = 5) : False := by
  let y := (x-1)/2
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hh
    omega
  have hy : y*(y+1) = 1 := by
    unfold y
    field_simp
    linear_combination hx
  let a := y.val
  have ac : (a : ZMod p) = y := ZMod.natCast_zmod_val y
  have hal : a < p := ZMod.val_lt _
  rw [← ac] at hy
  have h3 : 3 ≤ a := by
    by_contra! h
    interval_cases a
    · simp at hy
    · have h1 : (1 : ZMod p) = 0 := by
        push_cast at hy
        linear_combination hy
      exact one_ne_zero h1
    · have hdiv : p ∣ 5 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast at hy ⊢
        linear_combination hy
      have := Nat.le_of_dvd (by decide) hdiv
      omega
  have hu : a+1 ≤ p-1 := by
    by_contra! h
    have hz : (a : ZMod p)+1 = 0 := by
      have e : ((a+1 : ℕ) : ZMod p) = 0 := by rw [show a+1=p by omega,ZMod.natCast_self]
      simpa using e
    simp [hz] at hy
  have eq : F p (a+1) = F p (a-1) := by
    unfold F
    have e : a.factorial = a*(a-1).factorial := by
      simpa [Nat.sub_add_cancel (show 1 ≤ a by omega)] using Nat.factorial_succ (a-1)
    rw [Nat.factorial_succ,e]
    push_cast
    linear_combination ((a-1).factorial : ZMod p)*hy
  have := hd _ _ (by omega) hu (by omega) (by omega) eq
  omega

private theorem no_cubic {p : ℕ} [Fact p.Prime] (h5 : 5 < p) (h4 : p%4 = 1)
    (hd : DistinctFacts p) (x : ZMod p) (hx : x^3-x = 1) : False := by
  let a := x.val
  have ac : (a : ZMod p) = x := ZMod.natCast_zmod_val x
  have hal : a < p := ZMod.val_lt _
  rw [← ac] at hx
  have hl : 4 ≤ a := by
    by_contra! h
    interval_cases a
    · simp at hx
    · simp at hx
    · have hdiv : p ∣ 5 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast at hx ⊢
        linear_combination hx
      have := Nat.le_of_dvd (by decide) hdiv
      omega
    · have hdiv : p ∣ 23 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast at hx ⊢
        linear_combination hx
      have := (Nat.prime_dvd_prime_iff_eq Fact.out (by decide : Nat.Prime 23)).mp hdiv
      omega
  have hu : a+1 ≤ p-1 := by
    by_contra! h
    have hz : (a : ZMod p)+1 = 0 := by
      have e : ((a+1 : ℕ) : ZMod p) = 0 := by rw [show a+1=p by omega,ZMod.natCast_self]
      simpa using e
    rw [eq_neg_of_add_eq_zero_left hz] at hx
    norm_num at hx
  have eq : F p (a+1) = F p (a-2) := by
    unfold F
    have e : a.factorial = a*((a-1)*(a-2).factorial) := by
      have hh := Nat.factorial_succ (a-2)
      rw [show a-2+1=a-1 by omega] at hh
      rw [← hh]
      simpa [Nat.sub_add_cancel (show 1 ≤ a by omega)] using Nat.factorial_succ (a-1)
    rw [Nat.factorial_succ,e]
    push_cast [Nat.cast_sub (show 1 ≤ a by omega)]
    linear_combination ((a-2).factorial : ZMod p)*hx
  have := hd _ _ (by omega) hu (by omega) (by omega) eq
  omega

theorem OMA.solution : OMA.R_oeis_a247190_R1_H2_R1.H1 := by
  intro p hp h5 h4 h
  have : Fact p.Prime := ⟨hp⟩
  have hd : DistinctFacts p := by
    intro i j hi hi' hj hj' e
    unfold F at e
    rw [ZMod.natCast_eq_natCast_iff'] at e
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (h i j hi hij hj' e).elim
    · exact hij
    · exact (h j i hj hij hi' e.symm).elim
  refine ⟨mod_eight h5 h4 hd,no_five h5 hd,no_cubic h5 h4 hd,?_⟩
  intro i hi hi' hne
  obtain ⟨j,hj,hj',hj0,hij,hpar,he⟩ := partners h5 h4 hd hi hi' hne
  refine ⟨j,hj,hj',hj0,hij,hpar,?_⟩
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add]
  exact eq_neg_iff_add_eq_zero.mp he
