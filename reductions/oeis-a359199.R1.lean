import OMAStatements.S_oeis_a359199

/-! Fixed consecutive-prime certificates for A359199.
The standard Lucas helper is adapted from @i-kacba (A253176.R1). -/

-- Credit: @kimihiro64
namespace OMA.R_oeis_a359199_R1

open scoped BigOperators

private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)



private noncomputable abbrev pr := Nat.nth Nat.Prime

private lemma nextIndex {k q : ℕ} (hq : q.Prime) (hlt : pr k < q)
    (hno : ∀ n : ℕ, pr k < n → n < q → ¬n.Prime) : pr (k+1) = q := by
  obtain ⟨j,hj⟩ := Nat.subset_range_nth (p:=Nat.Prime) hq
  have hj' : pr j = q := hj
  have hkj : k < j := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (by simpa only [hj'] using hlt)
  have hl := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (show k < k+1 by omega)
  have hu : pr (k+1) ≤ q := by
    rw [← hj']
    exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  by_contra hv
  exact hno _ hl (lt_of_le_of_ne hu hv) (Nat.prime_nth_prime _)

private lemma noBetween (p q : ℕ) (l : List ℕ) (hlen : l.length = q-(p+1))
    (cert : ∀ i : Fin l.length, 1 < l.get i ∧ l.get i < p+1+i.val ∧ l.get i ∣ p+1+i.val) :
    ∀ t : ℕ, p < t → t < q → ¬t.Prime := by
  intro t hp hq ht
  let i : Fin l.length := ⟨t-(p+1), by omega⟩
  obtain ⟨hd1,hd2,hdiv⟩ := cert i
  have hti : p+1+i.val = t := by dsimp [i]; omega
  rw [hti] at hd2 hdiv
  rcases (Nat.dvd_prime ht).mp hdiv with h | h <;> omega

private lemma block (p q r s : ℕ)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (pq : p<q) (qr : q<r) (rs : r<s)
    (pq' : ∀ n, p < n → n < q → ¬n.Prime)
    (qr' : ∀ n, q < n → n < r → ¬n.Prime)
    (rs' : ∀ n, r < n → n < s → ¬n.Prime) :
    ∃ k, pr k = p ∧ pr (k+1) = q ∧ pr (k+2) = r ∧ pr (k+3) = s := by
  obtain ⟨k,hk⟩ := Nat.subset_range_nth (p:=Nat.Prime) pp
  have h0 : pr k = p := hk
  have h1 : pr (k+1) = q := nextIndex qp (h0.symm ▸ pq) (h0.symm ▸ pq')
  have h2 : pr (k+2) = r := nextIndex (k:=k+1) rp (h1.symm ▸ qr) (h1.symm ▸ qr')
  have h3 : pr (k+3) = s := nextIndex (k:=k+2) sp (h2.symm ▸ rs) (h2.symm ▸ rs')
  exact ⟨k,h0,h1,h2,h3⟩

private abbrev HasSum (n : ℕ) := ∃ k : ℕ, ∃ e : Fin 4 → ℤ,
    (∀ i, e i = 1 ∨ e i = -1) ∧ ∑ i : Fin 4, e i * (pr (k+i) : ℤ) = 2*n


private lemma p3 : Nat.Prime 3 := by norm_num
private lemma p5 : Nat.Prime 5 := by norm_num
private lemma p7 : Nat.Prime 7 := by norm_num
private lemma p11 : Nat.Prime 11 := by norm_num
private lemma p13 : Nat.Prime 13 := by norm_num
private lemma p17 : Nat.Prime 17 := by norm_num
private lemma p19 : Nat.Prime 19 := by norm_num
private lemma p23 : Nat.Prime 23 := by norm_num
private lemma p29 : Nat.Prime 29 := by norm_num
private lemma p31 : Nat.Prime 31 := by norm_num
private lemma p37 : Nat.Prime 37 := by norm_num
private lemma p41 : Nat.Prime 41 := by norm_num
private lemma p43 : Nat.Prime 43 := by norm_num
private lemma p47 : Nat.Prime 47 := by norm_num
private lemma p53 : Nat.Prime 53 := by norm_num
private lemma p59 : Nat.Prime 59 := by norm_num
private lemma p61 : Nat.Prime 61 := by norm_num
private lemma p67 : Nat.Prime 67 := by norm_num
private lemma p71 : Nat.Prime 71 := by norm_num
private lemma p73 : Nat.Prime 73 := by norm_num
private lemma p79 : Nat.Prime 79 := by norm_num
private lemma p83 : Nat.Prime 83 := by norm_num
private lemma p89 : Nat.Prime 89 := by norm_num
private lemma p97 : Nat.Prime 97 := by norm_num
private lemma p101 : Nat.Prime 101 := by norm_num
private lemma p103 : Nat.Prime 103 := by norm_num
private lemma p107 : Nat.Prime 107 := by norm_num
private lemma p109 : Nat.Prime 109 := by norm_num
private lemma p113 : Nat.Prime 113 := by norm_num
private lemma p127 : Nat.Prime 127 := by norm_num
private lemma p131 : Nat.Prime 131 := by norm_num
private lemma p137 : Nat.Prime 137 := by norm_num
private lemma p467 : Nat.Prime 467 := by norm_num
private lemma p479 : Nat.Prime 479 := by norm_num
private lemma p487 : Nat.Prime 487 := by norm_num
private lemma p491 : Nat.Prime 491 := by norm_num
private lemma p1123 : Nat.Prime 1123 := by norm_num
private lemma p1129 : Nat.Prime 1129 := by norm_num
private lemma p1151 : Nat.Prime 1151 := by norm_num
private lemma p1153 : Nat.Prime 1153 := by norm_num
private lemma p2153 : Nat.Prime 2153 := by norm_num
private lemma p2161 : Nat.Prime 2161 := by norm_num
private lemma p2179 : Nat.Prime 2179 := by norm_num
private lemma p2203 : Nat.Prime 2203 := by norm_num
private lemma p19081 : Nat.Prime 19081 := by
  apply prime_from_factors 19081 17 [2,2,2,3,3,5,53] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p19087 : Nat.Prime 19087 := by
  apply prime_from_factors 19087 19 [2,3,3181] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p19121 : Nat.Prime 19121 := by
  apply prime_from_factors 19121 6 [2,2,2,2,5,239] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p19139 : Nat.Prime 19139 := by
  apply prime_from_factors 19139 2 [2,7,1367] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p19319 : Nat.Prime 19319 := by
  apply prime_from_factors 19319 11 [2,13,743] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p19333 : Nat.Prime 19333 := by
  apply prime_from_factors 19333 2 [2,2,3,3,3,179] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p19373 : Nat.Prime 19373 := by
  apply prime_from_factors 19373 2 [2,2,29,167] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p19379 : Nat.Prime 19379 := by
  apply prime_from_factors 19379 2 [2,9689] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p35603 : Nat.Prime 35603 := by
  apply prime_from_factors 35603 2 [2,7,2543] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p35617 : Nat.Prime 35617 := by
  apply prime_from_factors 35617 11 [2,2,2,2,2,3,7,53] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p35671 : Nat.Prime 35671 := by
  apply prime_from_factors 35671 3 [2,3,5,29,41] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p35677 : Nat.Prime 35677 := by
  apply prime_from_factors 35677 2 [2,2,3,3,991] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p35729 : Nat.Prime 35729 := by
  apply prime_from_factors 35729 3 [2,2,2,2,7,11,29] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p35731 : Nat.Prime 35731 := by
  apply prime_from_factors 35731 2 [2,3,3,5,397] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p37897 : Nat.Prime 37897 := by
  apply prime_from_factors 37897 5 [2,2,2,3,1579] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p37907 : Nat.Prime 37907 := by
  apply prime_from_factors 37907 2 [2,11,1723] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p37951 : Nat.Prime 37951 := by
  apply prime_from_factors 37951 3 [2,3,5,5,11,23] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p37957 : Nat.Prime 37957 := by
  apply prime_from_factors 37957 2 [2,2,3,3163] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p54193 : Nat.Prime 54193 := by
  apply prime_from_factors 54193 10 [2,2,2,2,3,1129] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p54217 : Nat.Prime 54217 := by
  apply prime_from_factors 54217 5 [2,2,2,3,3,3,251] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p54251 : Nat.Prime 54251 := by
  apply prime_from_factors 54251 2 [2,5,5,5,7,31] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p54269 : Nat.Prime 54269 := by
  apply prime_from_factors 54269 2 [2,2,13567] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p89681 : Nat.Prime 89681 := by
  apply prime_from_factors 89681 3 [2,2,2,2,5,19,59] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p89689 : Nat.Prime 89689 := by
  apply prime_from_factors 89689 7 [2,2,2,3,37,101] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p89753 : Nat.Prime 89753 := by
  apply prime_from_factors 89753 3 [2,2,2,13,863] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p89759 : Nat.Prime 89759 := by
  apply prime_from_factors 89759 13 [2,44879] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p265619 : Nat.Prime 265619 := by
  apply prime_from_factors 265619 2 [2,59,2251] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p265621 : Nat.Prime 265621 := by
  apply prime_from_factors 265621 2 [2,2,3,5,19,233] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p265703 : Nat.Prime 265703 := by
  apply prime_from_factors 265703 5 [2,132851] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p265709 : Nat.Prime 265709 := by
  apply prime_from_factors 265709 2 [2,2,181,367] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p283289 : Nat.Prime 283289 := by
  apply prime_from_factors 283289 3 [2,2,2,17,2083] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p283303 : Nat.Prime 283303 := by
  apply prime_from_factors 283303 3 [2,3,3,15739] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p283369 : Nat.Prime 283369 := by
  apply prime_from_factors 283369 19 [2,2,2,3,11807] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p283397 : Nat.Prime 283397 := by
  apply prime_from_factors 283397 2 [2,2,70849] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p341347 : Nat.Prime 341347 := by
  apply prime_from_factors 341347 2 [2,3,56891] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p341357 : Nat.Prime 341357 := by
  apply prime_from_factors 341357 2 [2,2,61,1399] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p341423 : Nat.Prime 341423 := by
  apply prime_from_factors 341423 5 [2,170711] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p341443 : Nat.Prime 341443 := by
  apply prime_from_factors 341443 2 [2,3,3,3,6323] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p360649 : Nat.Prime 360649 := by
  apply prime_from_factors 360649 17 [2,2,2,3,3,5009] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p360653 : Nat.Prime 360653 := by
  apply prime_from_factors 360653 2 [2,2,90163] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p360749 : Nat.Prime 360749 := by
  apply prime_from_factors 360749 2 [2,2,90187] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p360769 : Nat.Prime 360769 := by
  apply prime_from_factors 360769 7 [2,2,2,2,2,2,3,1879] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p396733 : Nat.Prime 396733 := by
  apply prime_from_factors 396733 2 [2,2,3,7,4723] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p396833 : Nat.Prime 396833 := by
  apply prime_from_factors 396833 3 [2,2,2,2,2,12401] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p396871 : Nat.Prime 396871 := by
  apply prime_from_factors 396871 31 [2,3,5,13229] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p396881 : Nat.Prime 396881 := by
  apply prime_from_factors 396881 3 [2,2,2,2,5,11,11,41] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p404557 : Nat.Prime 404557 := by
  apply prime_from_factors 404557 2 [2,2,3,33713] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p404597 : Nat.Prime 404597 := by
  apply prime_from_factors 404597 2 [2,2,101149] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p404671 : Nat.Prime 404671 := by
  apply prime_from_factors 404671 7 [2,3,5,7,41,47] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p404693 : Nat.Prime 404693 := by
  apply prime_from_factors 404693 2 [2,2,101173] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p461707 : Nat.Prime 461707 := by
  apply prime_from_factors 461707 2 [2,3,7,10993] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p461717 : Nat.Prime 461717 := by
  apply prime_from_factors 461717 2 [2,2,115429] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p461801 : Nat.Prime 461801 := by
  apply prime_from_factors 461801 3 [2,2,2,5,5,2309] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p461803 : Nat.Prime 461803 := by
  apply prime_from_factors 461803 3 [2,3,11,6997] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p537403 : Nat.Prime 537403 := by
  apply prime_from_factors 537403 2 [2,3,89567] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p537413 : Nat.Prime 537413 := by
  apply prime_from_factors 537413 2 [2,2,134353] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p537497 : Nat.Prime 537497 := by
  apply prime_from_factors 537497 3 [2,2,2,67187] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p537527 : Nat.Prime 537527 := by
  apply prime_from_factors 537527 5 [2,11,53,461] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p860117 : Nat.Prime 860117 := by
  apply prime_from_factors 860117 2 [2,2,101,2129] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p860143 : Nat.Prime 860143 := by
  apply prime_from_factors 860143 3 [2,3,143357] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p860239 : Nat.Prime 860239 := by
  apply prime_from_factors 860239 3 [2,3,3,47791] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p860257 : Nat.Prime 860257 := by
  apply prime_from_factors 860257 5 [2,2,2,2,2,3,3,29,103] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p863377 : Nat.Prime 863377 := by
  apply prime_from_factors 863377 10 [2,2,2,2,3,17987] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p863393 : Nat.Prime 863393 := by
  apply prime_from_factors 863393 3 [2,2,2,2,2,26981] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p863479 : Nat.Prime 863479 := by
  apply prime_from_factors 863479 6 [2,3,3,7,7,11,89] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p863491 : Nat.Prime 863491 := by
  apply prime_from_factors 863491 13 [2,3,5,107,269] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p979553 : Nat.Prime 979553 := by
  apply prime_from_factors 979553 3 [2,2,2,2,2,7,4373] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p979567 : Nat.Prime 979567 := by
  apply prime_from_factors 979567 3 [2,3,7,83,281] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p979651 : Nat.Prime 979651 := by
  apply prime_from_factors 979651 2 [2,3,3,5,5,7,311] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p979691 : Nat.Prime 979691 := by
  apply prime_from_factors 979691 2 [2,5,313,313] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1050611 : Nat.Prime 1050611 := by
  apply prime_from_factors 1050611 2 [2,5,11,9551] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1050631 : Nat.Prime 1050631 := by
  apply prime_from_factors 1050631 15 [2,3,5,7,5003] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1050713 : Nat.Prime 1050713 := by
  apply prime_from_factors 1050713 3 [2,2,2,13,10103] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1050727 : Nat.Prime 1050727 := by
  apply prime_from_factors 1050727 3 [2,3,37,4733] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1467971 : Nat.Prime 1467971 := by
  apply prime_from_factors 1467971 6 [2,5,7,67,313] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1467989 : Nat.Prime 1467989 := by
  apply prime_from_factors 1467989 2 [2,2,366997] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1468079 : Nat.Prime 1468079 := by
  apply prime_from_factors 1468079 7 [2,173,4243] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1468109 : Nat.Prime 1468109 := by
  apply prime_from_factors 1468109 2 [2,2,367027] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1562719 : Nat.Prime 1562719 := by
  apply prime_from_factors 1562719 3 [2,3,260453] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1562753 : Nat.Prime 1562753 := by
  apply prime_from_factors 1562753 3 [2,2,2,2,2,2,2,29,421] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1562833 : Nat.Prime 1562833 := by
  apply prime_from_factors 1562833 11 [2,2,2,2,3,3,10853] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1562863 : Nat.Prime 1562863 := by
  apply prime_from_factors 1562863 3 [2,3,7,127,293] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1784023 : Nat.Prime 1784023 := by
  apply prime_from_factors 1784023 3 [2,3,29,10253] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1784053 : Nat.Prime 1784053 := by
  apply prime_from_factors 1784053 2 [2,2,3,3,3,16519] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1784137 : Nat.Prime 1784137 := by
  apply prime_from_factors 1784137 5 [2,2,2,3,79,941] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h | h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma p1784171 : Nat.Prime 1784171 := by
  apply prime_from_factors 1784171 2 [2,5,178417] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with h | h | h
    all_goals subst q; norm_num
  · decide
  · decide
private lemma no3_5 : ∀ t : ℕ, 3<t → t<5 → ¬t.Prime :=
  noBetween 3 5 [2] (by decide) (by decide)
private lemma no5_7 : ∀ t : ℕ, 5<t → t<7 → ¬t.Prime :=
  noBetween 5 7 [2] (by decide) (by decide)
private lemma no7_11 : ∀ t : ℕ, 7<t → t<11 → ¬t.Prime :=
  noBetween 7 11 [2,3,2] (by decide) (by decide)
private lemma no11_13 : ∀ t : ℕ, 11<t → t<13 → ¬t.Prime :=
  noBetween 11 13 [2] (by decide) (by decide)
private lemma no13_17 : ∀ t : ℕ, 13<t → t<17 → ¬t.Prime :=
  noBetween 13 17 [2,3,2] (by decide) (by decide)
private lemma no17_19 : ∀ t : ℕ, 17<t → t<19 → ¬t.Prime :=
  noBetween 17 19 [2] (by decide) (by decide)
private lemma no19_23 : ∀ t : ℕ, 19<t → t<23 → ¬t.Prime :=
  noBetween 19 23 [2,3,2] (by decide) (by decide)
private lemma no23_29 : ∀ t : ℕ, 23<t → t<29 → ¬t.Prime :=
  noBetween 23 29 [2,5,2,3,2] (by decide) (by decide)
private lemma no29_31 : ∀ t : ℕ, 29<t → t<31 → ¬t.Prime :=
  noBetween 29 31 [2] (by decide) (by decide)
private lemma no31_37 : ∀ t : ℕ, 31<t → t<37 → ¬t.Prime :=
  noBetween 31 37 [2,3,2,5,2] (by decide) (by decide)
private lemma no37_41 : ∀ t : ℕ, 37<t → t<41 → ¬t.Prime :=
  noBetween 37 41 [2,3,2] (by decide) (by decide)
private lemma no41_43 : ∀ t : ℕ, 41<t → t<43 → ¬t.Prime :=
  noBetween 41 43 [2] (by decide) (by decide)
private lemma no43_47 : ∀ t : ℕ, 43<t → t<47 → ¬t.Prime :=
  noBetween 43 47 [2,3,2] (by decide) (by decide)
private lemma no47_53 : ∀ t : ℕ, 47<t → t<53 → ¬t.Prime :=
  noBetween 47 53 [2,7,2,3,2] (by decide) (by decide)
private lemma no53_59 : ∀ t : ℕ, 53<t → t<59 → ¬t.Prime :=
  noBetween 53 59 [2,5,2,3,2] (by decide) (by decide)
private lemma no59_61 : ∀ t : ℕ, 59<t → t<61 → ¬t.Prime :=
  noBetween 59 61 [2] (by decide) (by decide)
private lemma no61_67 : ∀ t : ℕ, 61<t → t<67 → ¬t.Prime :=
  noBetween 61 67 [2,3,2,5,2] (by decide) (by decide)
private lemma no67_71 : ∀ t : ℕ, 67<t → t<71 → ¬t.Prime :=
  noBetween 67 71 [2,3,2] (by decide) (by decide)
private lemma no71_73 : ∀ t : ℕ, 71<t → t<73 → ¬t.Prime :=
  noBetween 71 73 [2] (by decide) (by decide)
private lemma no73_79 : ∀ t : ℕ, 73<t → t<79 → ¬t.Prime :=
  noBetween 73 79 [2,3,2,7,2] (by decide) (by decide)
private lemma no79_83 : ∀ t : ℕ, 79<t → t<83 → ¬t.Prime :=
  noBetween 79 83 [2,3,2] (by decide) (by decide)
private lemma no83_89 : ∀ t : ℕ, 83<t → t<89 → ¬t.Prime :=
  noBetween 83 89 [2,5,2,3,2] (by decide) (by decide)
private lemma no89_97 : ∀ t : ℕ, 89<t → t<97 → ¬t.Prime :=
  noBetween 89 97 [2,7,2,3,2,5,2] (by decide) (by decide)
private lemma no97_101 : ∀ t : ℕ, 97<t → t<101 → ¬t.Prime :=
  noBetween 97 101 [2,3,2] (by decide) (by decide)
private lemma no101_103 : ∀ t : ℕ, 101<t → t<103 → ¬t.Prime :=
  noBetween 101 103 [2] (by decide) (by decide)
private lemma no103_107 : ∀ t : ℕ, 103<t → t<107 → ¬t.Prime :=
  noBetween 103 107 [2,3,2] (by decide) (by decide)
private lemma no107_109 : ∀ t : ℕ, 107<t → t<109 → ¬t.Prime :=
  noBetween 107 109 [2] (by decide) (by decide)
private lemma no109_113 : ∀ t : ℕ, 109<t → t<113 → ¬t.Prime :=
  noBetween 109 113 [2,3,2] (by decide) (by decide)
private lemma no113_127 : ∀ t : ℕ, 113<t → t<127 → ¬t.Prime :=
  noBetween 113 127 [2,5,2,3,2,7,2,11,2,3,2,5,2] (by decide) (by decide)
private lemma no127_131 : ∀ t : ℕ, 127<t → t<131 → ¬t.Prime :=
  noBetween 127 131 [2,3,2] (by decide) (by decide)
private lemma no131_137 : ∀ t : ℕ, 131<t → t<137 → ¬t.Prime :=
  noBetween 131 137 [2,7,2,3,2] (by decide) (by decide)
private lemma no467_479 : ∀ t : ℕ, 467<t → t<479 → ¬t.Prime :=
  noBetween 467 479 [2,7,2,3,2,11,2,5,2,3,2] (by decide) (by decide)
private lemma no479_487 : ∀ t : ℕ, 479<t → t<487 → ¬t.Prime :=
  noBetween 479 487 [2,13,2,3,2,5,2] (by decide) (by decide)
private lemma no487_491 : ∀ t : ℕ, 487<t → t<491 → ¬t.Prime :=
  noBetween 487 491 [2,3,2] (by decide) (by decide)
private lemma no1123_1129 : ∀ t : ℕ, 1123<t → t<1129 → ¬t.Prime :=
  noBetween 1123 1129 [2,3,2,7,2] (by decide) (by decide)
private lemma no1129_1151 : ∀ t : ℕ, 1129<t → t<1151 → ¬t.Prime :=
  noBetween 1129 1151 [2,3,2,11,2,5,2,3,2,17,2,7,2,3,2,5,2,31,2,3,2] (by decide) (by decide)
private lemma no1151_1153 : ∀ t : ℕ, 1151<t → t<1153 → ¬t.Prime :=
  noBetween 1151 1153 [2] (by decide) (by decide)
private lemma no2153_2161 : ∀ t : ℕ, 2153<t → t<2161 → ¬t.Prime :=
  noBetween 2153 2161 [2,5,2,3,2,17,2] (by decide) (by decide)
private lemma no2161_2179 : ∀ t : ℕ, 2161<t → t<2179 → ¬t.Prime :=
  noBetween 2161 2179 [2,3,2,5,2,11,2,3,2,13,2,41,2,3,2,7,2] (by decide) (by decide)
private lemma no2179_2203 : ∀ t : ℕ, 2179<t → t<2203 → ¬t.Prime :=
  noBetween 2179 2203 [2,3,2,37,2,5,2,3,2,11,2,7,2,3,2,5,2,13,2,3,2,31,2] (by decide) (by decide)
private lemma no19081_19087 : ∀ t : ℕ, 19081<t → t<19087 → ¬t.Prime :=
  noBetween 19081 19087 [2,3,2,5,2] (by decide) (by decide)
private lemma no19087_19121 : ∀ t : ℕ, 19087<t → t<19121 → ¬t.Prime :=
  noBetween 19087 19121 [2,3,2,17,2,61,2,3,2,13,2,71,2,3,2,7,2,5,2,3,2,97,2,29,2,3,2,5,2,7,2,3,2] (by decide) (by decide)
private lemma no19121_19139 : ∀ t : ℕ, 19121<t → t<19139 → ¬t.Prime :=
  noBetween 19121 19139 [2,13,2,3,2,31,2,11,2,3,2,19,2,5,2,3,2] (by decide) (by decide)
private lemma no19319_19333 : ∀ t : ℕ, 19319<t → t<19333 → ¬t.Prime :=
  noBetween 19319 19333 [2,139,2,3,2,5,2,7,2,3,2,13,2] (by decide) (by decide)
private lemma no19333_19373 : ∀ t : ℕ, 19333<t → t<19373 → ¬t.Prime :=
  noBetween 19333 19373 [2,3,2,61,2,83,2,3,2,23,2,5,2,3,2,11,2,37,2,3,2,5,2,13,2,3,2,19,2,17,2,3,2,107,2,7,2,3,2] (by decide) (by decide)
private lemma no19373_19379 : ∀ t : ℕ, 19373<t → t<19379 → ¬t.Prime :=
  noBetween 19373 19379 [2,5,2,3,2] (by decide) (by decide)
private lemma no35603_35617 : ∀ t : ℕ, 35603<t → t<35617 → ¬t.Prime :=
  noBetween 35603 35617 [2,5,2,3,2,7,2,149,2,3,2,5,2] (by decide) (by decide)
private lemma no35617_35671 : ∀ t : ℕ, 35617<t → t<35671 → ¬t.Prime :=
  noBetween 35617 35671 [2,3,2,179,2,7,2,3,2,23,2,11,2,3,2,13,2,5,2,3,2,157,2,29,2,3,2,5,2,43,2,3,2,7,2,101,2,3,2,181,2,13,2,3,2,19,2,5,2,3,2,53,2] (by decide) (by decide)
private lemma no35671_35677 : ∀ t : ℕ, 35671<t → t<35677 → ¬t.Prime :=
  noBetween 35671 35677 [2,3,2,5,2] (by decide) (by decide)
private lemma no35677_35729 : ∀ t : ℕ, 35677<t → t<35729 → ¬t.Prime :=
  noBetween 35677 35729 [2,3,2,31,2,17,2,3,2,127,2,89,2,3,2,7,2,5,2,3,2,29,2,19,2,3,2,5,2,7,2,3,2,13,2,71,2,3,2,11,2,23,2,3,2,139,2,5,2,3,2] (by decide) (by decide)
private lemma no35729_35731 : ∀ t : ℕ, 35729<t → t<35731 → ¬t.Prime :=
  noBetween 35729 35731 [2] (by decide) (by decide)
private lemma no37897_37907 : ∀ t : ℕ, 37897<t → t<37907 → ¬t.Prime :=
  noBetween 37897 37907 [2,3,2,151,2,29,2,3,2] (by decide) (by decide)
private lemma no37907_37951 : ∀ t : ℕ, 37907<t → t<37951 → ¬t.Prime :=
  noBetween 37907 37951 [2,167,2,3,2,31,2,5,2,3,2,7,2,13,2,3,2,5,2,17,2,3,2,83,2,7,2,3,2,59,2,11,2,3,2,19,2,5,2,3,2,137,2] (by decide) (by decide)
private lemma no37951_37957 : ∀ t : ℕ, 37951<t → t<37957 → ¬t.Prime :=
  noBetween 37951 37957 [2,3,2,5,2] (by decide) (by decide)
private lemma no54193_54217 : ∀ t : ℕ, 54193<t → t<54217 → ¬t.Prime :=
  noBetween 54193 54217 [2,3,2,11,2,83,2,3,2,67,2,5,2,3,2,151,2,23,2,3,2,5,2] (by decide) (by decide)
private lemma no54217_54251 : ∀ t : ℕ, 54217<t → t<54251 → ¬t.Prime :=
  noBetween 54217 54251 [2,3,2,59,2,13,2,3,2,211,2,7,2,3,2,193,2,5,2,3,2,73,2,11,2,3,2,5,2,17,2,3,2] (by decide) (by decide)
private lemma no54251_54269 : ∀ t : ℕ, 54251<t → t<54269 → ¬t.Prime :=
  noBetween 54251 54269 [2,227,2,3,2,7,2,29,2,3,2,11,2,5,2,3,2] (by decide) (by decide)
private lemma no89681_89689 : ∀ t : ℕ, 89681<t → t<89689 → ¬t.Prime :=
  noBetween 89681 89689 [2,11,2,3,2,13,2] (by decide) (by decide)
private lemma no89689_89753 : ∀ t : ℕ, 89689<t → t<89753 → ¬t.Prime :=
  noBetween 89689 89753 [2,3,2,257,2,5,2,3,2,19,2,271,2,3,2,5,2,109,2,3,2,283,2,13,2,3,2,73,2,7,2,3,2,23,2,5,2,3,2,53,2,61,2,3,2,5,2,19,2,3,2,43,2,17,2,3,2,7,2,11,2,3,2] (by decide) (by decide)
private lemma no89753_89759 : ∀ t : ℕ, 89753<t → t<89759 → ¬t.Prime :=
  noBetween 89753 89759 [2,5,2,3,2] (by decide) (by decide)
private lemma no265619_265621 : ∀ t : ℕ, 265619<t → t<265621 → ¬t.Prime :=
  noBetween 265619 265621 [2] (by decide) (by decide)
private lemma no265621_265703 : ∀ t : ℕ, 265621<t → t<265703 → ¬t.Prime :=
  noBetween 265621 265703 [2,3,2,5,2,23,2,3,2,491,2,109,2,3,2,103,2,11,2,3,2,7,2,5,2,3,2,211,2,421,2,3,2,5,2,7,2,3,2,11,2,113,2,3,2,149,2,29,2,3,2,23,2,5,2,3,2,379,2,13,2,3,2,5,2,389,2,3,2,47,2,17,2,3,2,37,2,7,2,3,2] (by decide) (by decide)
private lemma no265703_265709 : ∀ t : ℕ, 265703<t → t<265709 → ¬t.Prime :=
  noBetween 265703 265709 [2,5,2,3,2] (by decide) (by decide)
private lemma no283289_283303 : ∀ t : ℕ, 283289<t → t<283303 → ¬t.Prime :=
  noBetween 283289 283303 [2,23,2,3,2,5,2,7,2,3,2,29,2] (by decide) (by decide)
private lemma no283303_283369 : ∀ t : ℕ, 283303<t → t<283369 → ¬t.Prime :=
  noBetween 283303 283369 [2,3,2,491,2,13,2,3,2,73,2,5,2,3,2,449,2,311,2,3,2,5,2,11,2,3,2,293,2,421,2,3,2,23,2,7,2,3,2,67,2,5,2,3,2,11,2,41,2,3,2,5,2,179,2,3,2,13,2,47,2,3,2,7,2] (by decide) (by decide)
private lemma no283369_283397 : ∀ t : ℕ, 283369<t → t<283397 → ¬t.Prime :=
  noBetween 283369 283397 [2,3,2,17,2,5,2,3,2,251,2,7,2,3,2,5,2,13,2,3,2,53,2,11,2,3,2] (by decide) (by decide)
private lemma no341347_341357 : ∀ t : ℕ, 341347<t → t<341357 → ¬t.Prime :=
  noBetween 341347 341357 [2,3,2,353,2,179,2,3,2] (by decide) (by decide)
private lemma no341357_341423 : ∀ t : ℕ, 341357<t → t<341423 → ¬t.Prime :=
  noBetween 341357 341423 [2,29,2,3,2,11,2,5,2,3,2,7,2,541,2,3,2,5,2,17,2,3,2,337,2,7,2,3,2,487,2,23,2,3,2,13,2,5,2,3,2,37,2,197,2,3,2,5,2,11,2,3,2,7,2,223,2,3,2,29,2,13,2,3,2] (by decide) (by decide)
private lemma no341423_341443 : ∀ t : ℕ, 341423<t → t<341443 → ¬t.Prime :=
  noBetween 341423 341443 [2,5,2,3,2,11,2,421,2,3,2,5,2,107,2,3,2,557,2] (by decide) (by decide)
private lemma no360649_360653 : ∀ t : ℕ, 360649<t → t<360653 → ¬t.Prime :=
  noBetween 360649 360653 [2,3,2] (by decide) (by decide)
private lemma no360653_360749 : ∀ t : ℕ, 360653<t → t<360749 → ¬t.Prime :=
  noBetween 360653 360749 [2,5,2,3,2,13,2,7,2,3,2,5,2,59,2,3,2,101,2,29,2,3,2,19,2,11,2,3,2,293,2,5,2,3,2,7,2,373,2,3,2,5,2,107,2,3,2,11,2,7,2,3,2,197,2,23,2,3,2,37,2,5,2,3,2,163,2,137,2,3,2,5,2,43,2,3,2,7,2,181,2,3,2,13,2,151,2,3,2,97,2,5,2,3,2] (by decide) (by decide)
private lemma no360749_360769 : ∀ t : ℕ, 360749<t → t<360769 → ¬t.Prime :=
  noBetween 360749 360769 [2,71,2,3,2,5,2,17,2,3,2,367,2,13,2,3,2,11,2] (by decide) (by decide)
private lemma no396733_396833 : ∀ t : ℕ, 396733<t → t<396833 → ¬t.Prime :=
  noBetween 396733 396833 [2,3,2,11,2,7,2,3,2,113,2,5,2,3,2,29,2,37,2,3,2,5,2,41,2,3,2,43,2,17,2,3,2,7,2,31,2,3,2,13,2,5,2,3,2,619,2,7,2,3,2,5,2,149,2,3,2,463,2,419,2,3,2,17,2,13,2,3,2,11,2,5,2,3,2,7,2,53,2,3,2,5,2,79,2,3,2,47,2,7,2,3,2,97,2,101,2,3,2] (by decide) (by decide)
private lemma no396833_396871 : ∀ t : ℕ, 396833<t → t<396871 → ¬t.Prime :=
  noBetween 396833 396871 [2,5,2,3,2,41,2,67,2,3,2,5,2,11,2,3,2,7,2,19,2,3,2,229,2,103,2,3,2,107,2,5,2,3,2,11,2] (by decide) (by decide)
private lemma no396871_396881 : ∀ t : ℕ, 396871<t → t<396881 → ¬t.Prime :=
  noBetween 396871 396881 [2,3,2,5,2,13,2,3,2] (by decide) (by decide)
private lemma no404557_404597 : ∀ t : ℕ, 404557<t → t<404597 → ¬t.Prime :=
  noBetween 404557 404597 [2,3,2,137,2,59,2,3,2,19,2,11,2,3,2,13,2,5,2,3,2,7,2,31,2,3,2,5,2,43,2,3,2,11,2,7,2,3,2] (by decide) (by decide)
private lemma no404597_404671 : ∀ t : ℕ, 404597<t → t<404671 → ¬t.Prime :=
  noBetween 404597 404671 [2,13,2,3,2,271,2,5,2,3,2,401,2,311,2,3,2,5,2,17,2,3,2,7,2,47,2,3,2,239,2,41,2,3,2,293,2,5,2,3,2,23,2,167,2,3,2,5,2,173,2,3,2,13,2,113,2,3,2,11,2,131,2,3,2,7,2,5,2,3,2,37,2] (by decide) (by decide)
private lemma no404671_404693 : ∀ t : ℕ, 404671<t → t<404693 → ¬t.Prime :=
  noBetween 404671 404693 [2,3,2,5,2,7,2,3,2,19,2,89,2,3,2,103,2,499,2,3,2] (by decide) (by decide)
private lemma no461707_461717 : ∀ t : ℕ, 461707<t → t<461717 → ¬t.Prime :=
  noBetween 461707 461717 [2,3,2,397,2,7,2,3,2] (by decide) (by decide)
private lemma no461717_461801 : ∀ t : ℕ, 461717<t → t<461801 → ¬t.Prime :=
  noBetween 461717 461801 [2,19,2,3,2,37,2,5,2,3,2,83,2,181,2,3,2,5,2,17,2,3,2,7,2,389,2,3,2,11,2,103,2,3,2,557,2,5,2,3,2,277,2,409,2,3,2,5,2,29,2,3,2,17,2,13,2,3,2,43,2,163,2,3,2,7,2,5,2,3,2,53,2,11,2,3,2,5,2,7,2,3,2] (by decide) (by decide)
private lemma no461801_461803 : ∀ t : ℕ, 461801<t → t<461803 → ¬t.Prime :=
  noBetween 461801 461803 [2] (by decide) (by decide)
private lemma no537403_537413 : ∀ t : ℕ, 537403<t → t<537413 → ¬t.Prime :=
  noBetween 537403 537413 [2,3,2,13,2,151,2,3,2] (by decide) (by decide)
private lemma no537413_537497 : ∀ t : ℕ, 537413<t → t<537497 → ¬t.Prime :=
  noBetween 537413 537497 [2,5,2,3,2,653,2,17,2,3,2,5,2,11,2,3,2,59,2,13,2,3,2,79,2,7,2,3,2,149,2,5,2,3,2,11,2,137,2,3,2,5,2,29,2,3,2,107,2,229,2,3,2,7,2,41,2,3,2,53,2,5,2,3,2,109,2,7,2,3,2,5,2,23,2,3,2,19,2,11,2,3,2] (by decide) (by decide)
private lemma no537497_537527 : ∀ t : ℕ, 537497<t → t<537527 → ¬t.Prime :=
  noBetween 537497 537527 [2,37,2,3,2,347,2,5,2,3,2,7,2,13,2,3,2,5,2,467,2,3,2,683,2,7,2,3,2] (by decide) (by decide)
private lemma no860117_860143 : ∀ t : ℕ, 860117<t → t<860143 → ¬t.Prime :=
  noBetween 860117 860143 [2,13,2,3,2,11,2,5,2,3,2,43,2,23,2,3,2,5,2,53,2,3,2,281,2] (by decide) (by decide)
private lemma no860143_860239 : ∀ t : ℕ, 860143<t → t<860239 → ¬t.Prime :=
  noBetween 860143 860239 [2,3,2,47,2,17,2,3,2,7,2,5,2,3,2,73,2,59,2,3,2,5,2,7,2,3,2,13,2,107,2,3,2,23,2,257,2,3,2,17,2,5,2,3,2,11,2,787,2,3,2,5,2,13,2,3,2,193,2,157,2,3,2,419,2,7,2,3,2,37,2,5,2,3,2,31,2,41,2,3,2,5,2,29,2,3,2,79,2,11,2,3,2,7,2] (by decide) (by decide)
private lemma no860239_860257 : ∀ t : ℕ, 860239<t → t<860257 → ¬t.Prime :=
  noBetween 860239 860257 [2,3,2,53,2,5,2,3,2,13,2,7,2,3,2,5,2] (by decide) (by decide)
private lemma no863377_863393 : ∀ t : ℕ, 863377<t → t<863393 → ¬t.Prime :=
  noBetween 863377 863393 [2,3,2,31,2,107,2,3,2,7,2,89,2,3,2] (by decide) (by decide)
private lemma no863393_863479 : ∀ t : ℕ, 863393<t → t<863479 → ¬t.Prime :=
  noBetween 863393 863479 [2,5,2,3,2,409,2,7,2,3,2,5,2,443,2,3,2,163,2,17,2,3,2,19,2,41,2,3,2,11,2,5,2,3,2,7,2,71,2,3,2,5,2,47,2,3,2,773,2,7,2,3,2,13,2,83,2,3,2,461,2,5,2,3,2,673,2,199,2,3,2,5,2,11,2,3,2,7,2,13,2,3,2,587,2] (by decide) (by decide)
private lemma no863479_863491 : ∀ t : ℕ, 863479<t → t<863491 → ¬t.Prime :=
  noBetween 863479 863491 [2,3,2,43,2,5,2,3,2,11,2] (by decide) (by decide)
private lemma no979553_979567 : ∀ t : ℕ, 979553<t → t<979567 → ¬t.Prime :=
  noBetween 979553 979567 [2,5,2,3,2,7,2,11,2,3,2,5,2] (by decide) (by decide)
private lemma no979567_979651 : ∀ t : ℕ, 979567<t → t<979651 → ¬t.Prime :=
  noBetween 979567 979651 [2,3,2,967,2,7,2,3,2,59,2,523,2,3,2,11,2,5,2,3,2,13,2,17,2,3,2,5,2,113,2,3,2,7,2,97,2,3,2,67,2,877,2,3,2,41,2,5,2,3,2,677,2,19,2,3,2,5,2,11,2,3,2,31,2,103,2,3,2,307,2,23,2,3,2,7,2,5,2,3,2,11,2] (by decide) (by decide)
private lemma no979651_979691 : ∀ t : ℕ, 979651<t → t<979691 → ¬t.Prime :=
  noBetween 979651 979691 [2,3,2,5,2,7,2,3,2,239,2,431,2,3,2,13,2,43,2,3,2,211,2,5,2,3,2,79,2,197,2,3,2,5,2,137,2,3,2] (by decide) (by decide)
private lemma no1050611_1050631 : ∀ t : ℕ, 1050611<t → t<1050631 → ¬t.Prime :=
  noBetween 1050611 1050631 [2,59,2,3,2,17,2,43,2,3,2,7,2,5,2,3,2,173,2] (by decide) (by decide)
private lemma no1050631_1050713 : ∀ t : ℕ, 1050631<t → t<1050713 → ¬t.Prime :=
  noBetween 1050631 1050713 [2,3,2,5,2,7,2,3,2,29,2,11,2,3,2,13,2,751,2,3,2,137,2,5,2,3,2,281,2,277,2,3,2,5,2,271,2,3,2,127,2,13,2,3,2,653,2,7,2,3,2,31,2,5,2,3,2,37,2,191,2,3,2,5,2,83,2,3,2,139,2,101,2,3,2,7,2,11,2,3,2] (by decide) (by decide)
private lemma no1050713_1050727 : ∀ t : ℕ, 1050713<t → t<1050727 → ¬t.Prime :=
  noBetween 1050713 1050727 [2,5,2,3,2,17,2,7,2,3,2,5,2] (by decide) (by decide)
private lemma no1467971_1467989 : ∀ t : ℕ, 1467971<t → t<1467989 → ¬t.Prime :=
  noBetween 1467971 1467989 [2,13,2,3,2,7,2,59,2,3,2,11,2,5,2,3,2] (by decide) (by decide)
private lemma no1467989_1468079 : ∀ t : ℕ, 1467989<t → t<1468079 → ¬t.Prime :=
  noBetween 1467989 1468079 [2,7,2,3,2,5,2,19,2,3,2,17,2,1063,2,3,2,271,2,29,2,3,2,853,2,5,2,3,2,7,2,23,2,3,2,5,2,11,2,3,2,859,2,7,2,3,2,67,2,383,2,3,2,647,2,5,2,3,2,11,2,13,2,3,2,5,2,79,2,3,2,7,2,43,2,3,2,23,2,17,2,3,2,19,2,5,2,3,2] (by decide) (by decide)
private lemma no1468079_1468109 : ∀ t : ℕ, 1468079<t → t<1468109 → ¬t.Prime :=
  noBetween 1468079 1468109 [2,661,2,3,2,5,2,41,2,3,2,181,2,11,2,3,2,59,2,251,2,3,2,7,2,5,2,3,2] (by decide) (by decide)
private lemma no1562719_1562753 : ∀ t : ℕ, 1562719<t → t<1562753 → ¬t.Prime :=
  noBetween 1562719 1562753 [2,3,2,29,2,5,2,3,2,7,2,19,2,3,2,5,2,11,2,3,2,31,2,7,2,3,2,199,2,43,2,3,2] (by decide) (by decide)
private lemma no1562753_1562833 : ∀ t : ℕ, 1562753<t → t<1562833 → ¬t.Prime :=
  noBetween 1562753 1562833 [2,5,2,3,2,11,2,907,2,3,2,5,2,97,2,3,2,7,2,101,2,3,2,139,2,547,2,3,2,487,2,5,2,3,2,409,2,599,2,3,2,5,2,41,2,3,2,197,2,11,2,3,2,19,2,313,2,3,2,7,2,5,2,3,2,103,2,13,2,3,2,5,2,7,2,3,2,751,2] (by decide) (by decide)
private lemma no1562833_1562863 : ∀ t : ℕ, 1562833<t → t<1562863 → ¬t.Prime :=
  noBetween 1562833 1562863 [2,3,2,1051,2,29,2,3,2,37,2,5,2,3,2,179,2,59,2,3,2,5,2,73,2,3,2,17,2] (by decide) (by decide)
private lemma no1784023_1784053 : ∀ t : ℕ, 1784023<t → t<1784053 → ¬t.Prime :=
  noBetween 1784023 1784053 [2,3,2,7,2,13,2,3,2,41,2,5,2,3,2,661,2,7,2,3,2,5,2,73,2,3,2,29,2] (by decide) (by decide)
private lemma no1784053_1784137 : ∀ t : ℕ, 1784053<t → t<1784137 → ¬t.Prime :=
  noBetween 1784053 1784137 [2,3,2,11,2,373,2,3,2,103,2,5,2,3,2,7,2,557,2,3,2,5,2,293,2,3,2,13,2,7,2,3,2,23,2,131,2,3,2,179,2,5,2,3,2,17,2,11,2,3,2,5,2,13,2,3,2,7,2,43,2,3,2,181,2,19,2,3,2,11,2,5,2,3,2,787,2,191,2,3,2,5,2] (by decide) (by decide)
private lemma no1784137_1784171 : ∀ t : ℕ, 1784137<t → t<1784171 → ¬t.Prime :=
  noBetween 1784137 1784171 [2,3,2,503,2,31,2,3,2,563,2,173,2,3,2,7,2,5,2,3,2,13,2,1069,2,3,2,5,2,7,2,3,2] (by decide) (by decide)
private lemma block3 : ∃ k, pr k = 3 ∧ pr (k+1) = 5 ∧ pr (k+2) = 7 ∧ pr (k+3) = 11 :=
  block 3 5 7 11 p3 p5 p7 p11 (by decide) (by decide) (by decide) no3_5 no5_7 no7_11
private lemma block5 : ∃ k, pr k = 5 ∧ pr (k+1) = 7 ∧ pr (k+2) = 11 ∧ pr (k+3) = 13 :=
  block 5 7 11 13 p5 p7 p11 p13 (by decide) (by decide) (by decide) no5_7 no7_11 no11_13
private lemma block7 : ∃ k, pr k = 7 ∧ pr (k+1) = 11 ∧ pr (k+2) = 13 ∧ pr (k+3) = 17 :=
  block 7 11 13 17 p7 p11 p13 p17 (by decide) (by decide) (by decide) no7_11 no11_13 no13_17
private lemma block11 : ∃ k, pr k = 11 ∧ pr (k+1) = 13 ∧ pr (k+2) = 17 ∧ pr (k+3) = 19 :=
  block 11 13 17 19 p11 p13 p17 p19 (by decide) (by decide) (by decide) no11_13 no13_17 no17_19
private lemma block13 : ∃ k, pr k = 13 ∧ pr (k+1) = 17 ∧ pr (k+2) = 19 ∧ pr (k+3) = 23 :=
  block 13 17 19 23 p13 p17 p19 p23 (by decide) (by decide) (by decide) no13_17 no17_19 no19_23
private lemma block17 : ∃ k, pr k = 17 ∧ pr (k+1) = 19 ∧ pr (k+2) = 23 ∧ pr (k+3) = 29 :=
  block 17 19 23 29 p17 p19 p23 p29 (by decide) (by decide) (by decide) no17_19 no19_23 no23_29
private lemma block19 : ∃ k, pr k = 19 ∧ pr (k+1) = 23 ∧ pr (k+2) = 29 ∧ pr (k+3) = 31 :=
  block 19 23 29 31 p19 p23 p29 p31 (by decide) (by decide) (by decide) no19_23 no23_29 no29_31
private lemma block23 : ∃ k, pr k = 23 ∧ pr (k+1) = 29 ∧ pr (k+2) = 31 ∧ pr (k+3) = 37 :=
  block 23 29 31 37 p23 p29 p31 p37 (by decide) (by decide) (by decide) no23_29 no29_31 no31_37
private lemma block29 : ∃ k, pr k = 29 ∧ pr (k+1) = 31 ∧ pr (k+2) = 37 ∧ pr (k+3) = 41 :=
  block 29 31 37 41 p29 p31 p37 p41 (by decide) (by decide) (by decide) no29_31 no31_37 no37_41
private lemma block31 : ∃ k, pr k = 31 ∧ pr (k+1) = 37 ∧ pr (k+2) = 41 ∧ pr (k+3) = 43 :=
  block 31 37 41 43 p31 p37 p41 p43 (by decide) (by decide) (by decide) no31_37 no37_41 no41_43
private lemma block37 : ∃ k, pr k = 37 ∧ pr (k+1) = 41 ∧ pr (k+2) = 43 ∧ pr (k+3) = 47 :=
  block 37 41 43 47 p37 p41 p43 p47 (by decide) (by decide) (by decide) no37_41 no41_43 no43_47
private lemma block41 : ∃ k, pr k = 41 ∧ pr (k+1) = 43 ∧ pr (k+2) = 47 ∧ pr (k+3) = 53 :=
  block 41 43 47 53 p41 p43 p47 p53 (by decide) (by decide) (by decide) no41_43 no43_47 no47_53
private lemma block43 : ∃ k, pr k = 43 ∧ pr (k+1) = 47 ∧ pr (k+2) = 53 ∧ pr (k+3) = 59 :=
  block 43 47 53 59 p43 p47 p53 p59 (by decide) (by decide) (by decide) no43_47 no47_53 no53_59
private lemma block47 : ∃ k, pr k = 47 ∧ pr (k+1) = 53 ∧ pr (k+2) = 59 ∧ pr (k+3) = 61 :=
  block 47 53 59 61 p47 p53 p59 p61 (by decide) (by decide) (by decide) no47_53 no53_59 no59_61
private lemma block53 : ∃ k, pr k = 53 ∧ pr (k+1) = 59 ∧ pr (k+2) = 61 ∧ pr (k+3) = 67 :=
  block 53 59 61 67 p53 p59 p61 p67 (by decide) (by decide) (by decide) no53_59 no59_61 no61_67
private lemma block59 : ∃ k, pr k = 59 ∧ pr (k+1) = 61 ∧ pr (k+2) = 67 ∧ pr (k+3) = 71 :=
  block 59 61 67 71 p59 p61 p67 p71 (by decide) (by decide) (by decide) no59_61 no61_67 no67_71
private lemma block61 : ∃ k, pr k = 61 ∧ pr (k+1) = 67 ∧ pr (k+2) = 71 ∧ pr (k+3) = 73 :=
  block 61 67 71 73 p61 p67 p71 p73 (by decide) (by decide) (by decide) no61_67 no67_71 no71_73
private lemma block67 : ∃ k, pr k = 67 ∧ pr (k+1) = 71 ∧ pr (k+2) = 73 ∧ pr (k+3) = 79 :=
  block 67 71 73 79 p67 p71 p73 p79 (by decide) (by decide) (by decide) no67_71 no71_73 no73_79
private lemma block71 : ∃ k, pr k = 71 ∧ pr (k+1) = 73 ∧ pr (k+2) = 79 ∧ pr (k+3) = 83 :=
  block 71 73 79 83 p71 p73 p79 p83 (by decide) (by decide) (by decide) no71_73 no73_79 no79_83
private lemma block73 : ∃ k, pr k = 73 ∧ pr (k+1) = 79 ∧ pr (k+2) = 83 ∧ pr (k+3) = 89 :=
  block 73 79 83 89 p73 p79 p83 p89 (by decide) (by decide) (by decide) no73_79 no79_83 no83_89
private lemma block79 : ∃ k, pr k = 79 ∧ pr (k+1) = 83 ∧ pr (k+2) = 89 ∧ pr (k+3) = 97 :=
  block 79 83 89 97 p79 p83 p89 p97 (by decide) (by decide) (by decide) no79_83 no83_89 no89_97
private lemma block83 : ∃ k, pr k = 83 ∧ pr (k+1) = 89 ∧ pr (k+2) = 97 ∧ pr (k+3) = 101 :=
  block 83 89 97 101 p83 p89 p97 p101 (by decide) (by decide) (by decide) no83_89 no89_97 no97_101
private lemma block89 : ∃ k, pr k = 89 ∧ pr (k+1) = 97 ∧ pr (k+2) = 101 ∧ pr (k+3) = 103 :=
  block 89 97 101 103 p89 p97 p101 p103 (by decide) (by decide) (by decide) no89_97 no97_101 no101_103
private lemma block97 : ∃ k, pr k = 97 ∧ pr (k+1) = 101 ∧ pr (k+2) = 103 ∧ pr (k+3) = 107 :=
  block 97 101 103 107 p97 p101 p103 p107 (by decide) (by decide) (by decide) no97_101 no101_103 no103_107
private lemma block101 : ∃ k, pr k = 101 ∧ pr (k+1) = 103 ∧ pr (k+2) = 107 ∧ pr (k+3) = 109 :=
  block 101 103 107 109 p101 p103 p107 p109 (by decide) (by decide) (by decide) no101_103 no103_107 no107_109
private lemma block103 : ∃ k, pr k = 103 ∧ pr (k+1) = 107 ∧ pr (k+2) = 109 ∧ pr (k+3) = 113 :=
  block 103 107 109 113 p103 p107 p109 p113 (by decide) (by decide) (by decide) no103_107 no107_109 no109_113
private lemma block107 : ∃ k, pr k = 107 ∧ pr (k+1) = 109 ∧ pr (k+2) = 113 ∧ pr (k+3) = 127 :=
  block 107 109 113 127 p107 p109 p113 p127 (by decide) (by decide) (by decide) no107_109 no109_113 no113_127
private lemma block113 : ∃ k, pr k = 113 ∧ pr (k+1) = 127 ∧ pr (k+2) = 131 ∧ pr (k+3) = 137 :=
  block 113 127 131 137 p113 p127 p131 p137 (by decide) (by decide) (by decide) no113_127 no127_131 no131_137
private lemma block467 : ∃ k, pr k = 467 ∧ pr (k+1) = 479 ∧ pr (k+2) = 487 ∧ pr (k+3) = 491 :=
  block 467 479 487 491 p467 p479 p487 p491 (by decide) (by decide) (by decide) no467_479 no479_487 no487_491
private lemma block1123 : ∃ k, pr k = 1123 ∧ pr (k+1) = 1129 ∧ pr (k+2) = 1151 ∧ pr (k+3) = 1153 :=
  block 1123 1129 1151 1153 p1123 p1129 p1151 p1153 (by decide) (by decide) (by decide) no1123_1129 no1129_1151 no1151_1153
private lemma block2153 : ∃ k, pr k = 2153 ∧ pr (k+1) = 2161 ∧ pr (k+2) = 2179 ∧ pr (k+3) = 2203 :=
  block 2153 2161 2179 2203 p2153 p2161 p2179 p2203 (by decide) (by decide) (by decide) no2153_2161 no2161_2179 no2179_2203
private lemma block19081 : ∃ k, pr k = 19081 ∧ pr (k+1) = 19087 ∧ pr (k+2) = 19121 ∧ pr (k+3) = 19139 :=
  block 19081 19087 19121 19139 p19081 p19087 p19121 p19139 (by decide) (by decide) (by decide) no19081_19087 no19087_19121 no19121_19139
private lemma block19319 : ∃ k, pr k = 19319 ∧ pr (k+1) = 19333 ∧ pr (k+2) = 19373 ∧ pr (k+3) = 19379 :=
  block 19319 19333 19373 19379 p19319 p19333 p19373 p19379 (by decide) (by decide) (by decide) no19319_19333 no19333_19373 no19373_19379
private lemma block35603 : ∃ k, pr k = 35603 ∧ pr (k+1) = 35617 ∧ pr (k+2) = 35671 ∧ pr (k+3) = 35677 :=
  block 35603 35617 35671 35677 p35603 p35617 p35671 p35677 (by decide) (by decide) (by decide) no35603_35617 no35617_35671 no35671_35677
private lemma block35671 : ∃ k, pr k = 35671 ∧ pr (k+1) = 35677 ∧ pr (k+2) = 35729 ∧ pr (k+3) = 35731 :=
  block 35671 35677 35729 35731 p35671 p35677 p35729 p35731 (by decide) (by decide) (by decide) no35671_35677 no35677_35729 no35729_35731
private lemma block37897 : ∃ k, pr k = 37897 ∧ pr (k+1) = 37907 ∧ pr (k+2) = 37951 ∧ pr (k+3) = 37957 :=
  block 37897 37907 37951 37957 p37897 p37907 p37951 p37957 (by decide) (by decide) (by decide) no37897_37907 no37907_37951 no37951_37957
private lemma block54193 : ∃ k, pr k = 54193 ∧ pr (k+1) = 54217 ∧ pr (k+2) = 54251 ∧ pr (k+3) = 54269 :=
  block 54193 54217 54251 54269 p54193 p54217 p54251 p54269 (by decide) (by decide) (by decide) no54193_54217 no54217_54251 no54251_54269
private lemma block89681 : ∃ k, pr k = 89681 ∧ pr (k+1) = 89689 ∧ pr (k+2) = 89753 ∧ pr (k+3) = 89759 :=
  block 89681 89689 89753 89759 p89681 p89689 p89753 p89759 (by decide) (by decide) (by decide) no89681_89689 no89689_89753 no89753_89759
private lemma block265619 : ∃ k, pr k = 265619 ∧ pr (k+1) = 265621 ∧ pr (k+2) = 265703 ∧ pr (k+3) = 265709 :=
  block 265619 265621 265703 265709 p265619 p265621 p265703 p265709 (by decide) (by decide) (by decide) no265619_265621 no265621_265703 no265703_265709
private lemma block283289 : ∃ k, pr k = 283289 ∧ pr (k+1) = 283303 ∧ pr (k+2) = 283369 ∧ pr (k+3) = 283397 :=
  block 283289 283303 283369 283397 p283289 p283303 p283369 p283397 (by decide) (by decide) (by decide) no283289_283303 no283303_283369 no283369_283397
private lemma block341347 : ∃ k, pr k = 341347 ∧ pr (k+1) = 341357 ∧ pr (k+2) = 341423 ∧ pr (k+3) = 341443 :=
  block 341347 341357 341423 341443 p341347 p341357 p341423 p341443 (by decide) (by decide) (by decide) no341347_341357 no341357_341423 no341423_341443
private lemma block360649 : ∃ k, pr k = 360649 ∧ pr (k+1) = 360653 ∧ pr (k+2) = 360749 ∧ pr (k+3) = 360769 :=
  block 360649 360653 360749 360769 p360649 p360653 p360749 p360769 (by decide) (by decide) (by decide) no360649_360653 no360653_360749 no360749_360769
private lemma block396733 : ∃ k, pr k = 396733 ∧ pr (k+1) = 396833 ∧ pr (k+2) = 396871 ∧ pr (k+3) = 396881 :=
  block 396733 396833 396871 396881 p396733 p396833 p396871 p396881 (by decide) (by decide) (by decide) no396733_396833 no396833_396871 no396871_396881
private lemma block404557 : ∃ k, pr k = 404557 ∧ pr (k+1) = 404597 ∧ pr (k+2) = 404671 ∧ pr (k+3) = 404693 :=
  block 404557 404597 404671 404693 p404557 p404597 p404671 p404693 (by decide) (by decide) (by decide) no404557_404597 no404597_404671 no404671_404693
private lemma block461707 : ∃ k, pr k = 461707 ∧ pr (k+1) = 461717 ∧ pr (k+2) = 461801 ∧ pr (k+3) = 461803 :=
  block 461707 461717 461801 461803 p461707 p461717 p461801 p461803 (by decide) (by decide) (by decide) no461707_461717 no461717_461801 no461801_461803
private lemma block537403 : ∃ k, pr k = 537403 ∧ pr (k+1) = 537413 ∧ pr (k+2) = 537497 ∧ pr (k+3) = 537527 :=
  block 537403 537413 537497 537527 p537403 p537413 p537497 p537527 (by decide) (by decide) (by decide) no537403_537413 no537413_537497 no537497_537527
private lemma block860117 : ∃ k, pr k = 860117 ∧ pr (k+1) = 860143 ∧ pr (k+2) = 860239 ∧ pr (k+3) = 860257 :=
  block 860117 860143 860239 860257 p860117 p860143 p860239 p860257 (by decide) (by decide) (by decide) no860117_860143 no860143_860239 no860239_860257
private lemma block863377 : ∃ k, pr k = 863377 ∧ pr (k+1) = 863393 ∧ pr (k+2) = 863479 ∧ pr (k+3) = 863491 :=
  block 863377 863393 863479 863491 p863377 p863393 p863479 p863491 (by decide) (by decide) (by decide) no863377_863393 no863393_863479 no863479_863491
private lemma block979553 : ∃ k, pr k = 979553 ∧ pr (k+1) = 979567 ∧ pr (k+2) = 979651 ∧ pr (k+3) = 979691 :=
  block 979553 979567 979651 979691 p979553 p979567 p979651 p979691 (by decide) (by decide) (by decide) no979553_979567 no979567_979651 no979651_979691
private lemma block1050611 : ∃ k, pr k = 1050611 ∧ pr (k+1) = 1050631 ∧ pr (k+2) = 1050713 ∧ pr (k+3) = 1050727 :=
  block 1050611 1050631 1050713 1050727 p1050611 p1050631 p1050713 p1050727 (by decide) (by decide) (by decide) no1050611_1050631 no1050631_1050713 no1050713_1050727
private lemma block1467971 : ∃ k, pr k = 1467971 ∧ pr (k+1) = 1467989 ∧ pr (k+2) = 1468079 ∧ pr (k+3) = 1468109 :=
  block 1467971 1467989 1468079 1468109 p1467971 p1467989 p1468079 p1468109 (by decide) (by decide) (by decide) no1467971_1467989 no1467989_1468079 no1468079_1468109
private lemma block1562719 : ∃ k, pr k = 1562719 ∧ pr (k+1) = 1562753 ∧ pr (k+2) = 1562833 ∧ pr (k+3) = 1562863 :=
  block 1562719 1562753 1562833 1562863 p1562719 p1562753 p1562833 p1562863 (by decide) (by decide) (by decide) no1562719_1562753 no1562753_1562833 no1562833_1562863
private lemma block1784023 : ∃ k, pr k = 1784023 ∧ pr (k+1) = 1784053 ∧ pr (k+2) = 1784137 ∧ pr (k+3) = 1784171 :=
  block 1784023 1784053 1784137 1784171 p1784023 p1784053 p1784137 p1784171 (by decide) (by decide) (by decide) no1784023_1784053 no1784053_1784137 no1784137_1784171
private lemma w0 : HasSum 0 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block5
  refine ⟨k,![1,-1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w1 : HasSum 1 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block3
  refine ⟨k,![1,-1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w2 : HasSum 2 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block3
  refine ⟨k,![1,1,1,-1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w3 : HasSum 3 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block3
  refine ⟨k,![-1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w4 : HasSum 4 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block7
  refine ⟨k,![-1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w5 : HasSum 5 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block3
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w6 : HasSum 6 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block3
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w7 : HasSum 7 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block5
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w8 : HasSum 8 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block3
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w9 : HasSum 9 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block19
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w10 : HasSum 10 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block3
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w11 : HasSum 11 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block5
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w12 : HasSum 12 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block79
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w13 : HasSum 13 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block3
  refine ⟨k,![1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w14 : HasSum 14 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block113
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w15 : HasSum 15 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block17
  refine ⟨k,![1,1,1,-1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w16 : HasSum 16 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block467
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w17 : HasSum 17 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block7
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w18 : HasSum 18 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block5
  refine ⟨k,![1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w19 : HasSum 19 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block11
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w20 : HasSum 20 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block19
  refine ⟨k,![1,1,1,-1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w21 : HasSum 21 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block17
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w22 : HasSum 22 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block19
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w23 : HasSum 23 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block13
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w24 : HasSum 24 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block7
  refine ⟨k,![1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w25 : HasSum 25 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block17
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w26 : HasSum 26 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block1123
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w27 : HasSum 27 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block17
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w28 : HasSum 28 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block19
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w29 : HasSum 29 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block23
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w30 : HasSum 30 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block11
  refine ⟨k,![1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w31 : HasSum 31 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block23
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w32 : HasSum 32 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block19
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w33 : HasSum 33 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block31
  refine ⟨k,![1,1,1,-1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w34 : HasSum 34 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block2153
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w35 : HasSum 35 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block31
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w36 : HasSum 36 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block13
  refine ⟨k,![1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w37 : HasSum 37 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block23
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w38 : HasSum 38 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block29
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w39 : HasSum 39 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block31
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w40 : HasSum 40 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block29
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w41 : HasSum 41 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block37
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w42 : HasSum 42 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block43
  refine ⟨k,![1,1,1,-1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w43 : HasSum 43 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block37
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w44 : HasSum 44 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block17
  refine ⟨k,![1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w45 : HasSum 45 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block31
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w46 : HasSum 46 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block19081
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w47 : HasSum 47 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block37
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w48 : HasSum 48 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block43
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w49 : HasSum 49 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block41
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w50 : HasSum 50 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block19319
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w51 : HasSum 51 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block19
  refine ⟨k,![1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w52 : HasSum 52 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block37897
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w53 : HasSum 53 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block53
  refine ⟨k,![1,1,1,-1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w54 : HasSum 54 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block43
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w55 : HasSum 55 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block54193
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w56 : HasSum 56 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block35671
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w57 : HasSum 57 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block47
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w58 : HasSum 58 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block43
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w59 : HasSum 59 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block53
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w60 : HasSum 60 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block23
  refine ⟨k,![1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w61 : HasSum 61 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block53
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w62 : HasSum 62 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block59
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w63 : HasSum 63 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block47
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w64 : HasSum 64 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block35603
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w65 : HasSum 65 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block61
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w66 : HasSum 66 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block67
  refine ⟨k,![1,1,1,-1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w67 : HasSum 67 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block53
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w68 : HasSum 68 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block59
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w69 : HasSum 69 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block29
  refine ⟨k,![1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w70 : HasSum 70 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block59
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w71 : HasSum 71 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block89681
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w72 : HasSum 72 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block67
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w73 : HasSum 73 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block73
  refine ⟨k,![1,1,1,-1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w74 : HasSum 74 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block67
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w75 : HasSum 75 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block61
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w76 : HasSum 76 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block31
  refine ⟨k,![1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w77 : HasSum 77 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block79
  refine ⟨k,![1,1,1,-1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w78 : HasSum 78 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block67
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w79 : HasSum 79 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block73
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w80 : HasSum 80 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block71
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w81 : HasSum 81 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block341347
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w82 : HasSum 82 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block71
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w83 : HasSum 83 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block73
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w84 : HasSum 84 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block37
  refine ⟨k,![1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w85 : HasSum 85 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block79
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w86 : HasSum 86 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block265619
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w87 : HasSum 87 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block283289
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w88 : HasSum 88 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block83
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w89 : HasSum 89 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block73
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w90 : HasSum 90 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block461707
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w91 : HasSum 91 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block79
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w92 : HasSum 92 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block41
  refine ⟨k,![1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w93 : HasSum 93 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block396733
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w94 : HasSum 94 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block89
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w95 : HasSum 95 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block79
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w96 : HasSum 96 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block83
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w97 : HasSum 97 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block97
  refine ⟨k,![1,1,1,-1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w98 : HasSum 98 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block89
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w99 : HasSum 99 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block1050611
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w100 : HasSum 100 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block863377
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w101 : HasSum 101 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block43
  refine ⟨k,![1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w102 : HasSum 102 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block83
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w103 : HasSum 103 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block97
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w104 : HasSum 104 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block537403
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w105 : HasSum 105 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block404557
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w106 : HasSum 106 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block89
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w107 : HasSum 107 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block97
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w108 : HasSum 108 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block360649
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w109 : HasSum 109 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block101
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w110 : HasSum 110 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block47
  refine ⟨k,![1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w111 : HasSum 111 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block979553
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w112 : HasSum 112 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block1562719
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w113 : HasSum 113 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block103
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w114 : HasSum 114 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block1467971
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w115 : HasSum 115 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block107
  refine ⟨k,![1,1,-1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w116 : HasSum 116 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block1784023
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w117 : HasSum 117 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block113
  refine ⟨k,![1,1,1,-1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w118 : HasSum 118 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block860117
  refine ⟨k,![-1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w119 : HasSum 119 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block107
  refine ⟨k,![1,-1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w120 : HasSum 120 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block53
  refine ⟨k,![1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma w121 : HasSum 121 := by
  obtain ⟨k,h0,h1,h2,h3⟩ := block107
  refine ⟨k,![-1,1,1,1],?_ ,?_⟩
  · intro i; fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ, h0, h1, h2, h3]
private lemma small0 (n : ℕ) (hl : 0 ≤ n) (hh : n ≤ 15) : HasSum n := by
  interval_cases n <;> first | exact w0 | exact w1 | exact w2 | exact w3 | exact w4 | exact w5 | exact w6 | exact w7 | exact w8 | exact w9 | exact w10 | exact w11 | exact w12 | exact w13 | exact w14 | exact w15
private lemma small16 (n : ℕ) (hl : 16 ≤ n) (hh : n ≤ 31) : HasSum n := by
  interval_cases n <;> first | exact w16 | exact w17 | exact w18 | exact w19 | exact w20 | exact w21 | exact w22 | exact w23 | exact w24 | exact w25 | exact w26 | exact w27 | exact w28 | exact w29 | exact w30 | exact w31
private lemma small32 (n : ℕ) (hl : 32 ≤ n) (hh : n ≤ 47) : HasSum n := by
  interval_cases n <;> first | exact w32 | exact w33 | exact w34 | exact w35 | exact w36 | exact w37 | exact w38 | exact w39 | exact w40 | exact w41 | exact w42 | exact w43 | exact w44 | exact w45 | exact w46 | exact w47
private lemma small48 (n : ℕ) (hl : 48 ≤ n) (hh : n ≤ 63) : HasSum n := by
  interval_cases n <;> first | exact w48 | exact w49 | exact w50 | exact w51 | exact w52 | exact w53 | exact w54 | exact w55 | exact w56 | exact w57 | exact w58 | exact w59 | exact w60 | exact w61 | exact w62 | exact w63
private lemma small64 (n : ℕ) (hl : 64 ≤ n) (hh : n ≤ 79) : HasSum n := by
  interval_cases n <;> first | exact w64 | exact w65 | exact w66 | exact w67 | exact w68 | exact w69 | exact w70 | exact w71 | exact w72 | exact w73 | exact w74 | exact w75 | exact w76 | exact w77 | exact w78 | exact w79
private lemma small80 (n : ℕ) (hl : 80 ≤ n) (hh : n ≤ 95) : HasSum n := by
  interval_cases n <;> first | exact w80 | exact w81 | exact w82 | exact w83 | exact w84 | exact w85 | exact w86 | exact w87 | exact w88 | exact w89 | exact w90 | exact w91 | exact w92 | exact w93 | exact w94 | exact w95
private lemma small96 (n : ℕ) (hl : 96 ≤ n) (hh : n ≤ 111) : HasSum n := by
  interval_cases n <;> first | exact w96 | exact w97 | exact w98 | exact w99 | exact w100 | exact w101 | exact w102 | exact w103 | exact w104 | exact w105 | exact w106 | exact w107 | exact w108 | exact w109 | exact w110 | exact w111
private lemma small112 (n : ℕ) (hl : 112 ≤ n) (hh : n ≤ 121) : HasSum n := by
  interval_cases n <;> first | exact w112 | exact w113 | exact w114 | exact w115 | exact w116 | exact w117 | exact w118 | exact w119 | exact w120 | exact w121
lemma checkedPrefix (n : ℕ) (h : n ≤ 121) : HasSum n := by
  by_cases H15 : n ≤ 15
  · exact small0 n (by omega) H15
  by_cases H31 : n ≤ 31
  · exact small16 n (by omega) H31
  by_cases H47 : n ≤ 47
  · exact small32 n (by omega) H47
  by_cases H63 : n ≤ 63
  · exact small48 n (by omega) H63
  by_cases H79 : n ≤ 79
  · exact small64 n (by omega) H79
  by_cases H95 : n ≤ 95
  · exact small80 n (by omega) H95
  by_cases H111 : n ≤ 111
  · exact small96 n (by omega) H111
  exact small112 n (by omega) h
def H1 : Prop := ∀ n : ℕ, 121 < n → n % 2 = 0 → ∃ k : ℕ, ∃ e : Fin 4 → ℤ,
  (∀ i, e i = 1 ∨ e i = -1) ∧ ∑ i : Fin 4, e i * (Nat.nth Nat.Prime (k+i) : ℤ) = 2*n

def H2 : Prop := ∀ n : ℕ, 121 < n → n % 2 = 1 → ∃ k : ℕ, ∃ e : Fin 4 → ℤ,
  (∀ i, e i = 1 ∨ e i = -1) ∧ ∑ i : Fin 4, e i * (Nat.nth Nat.Prime (k+i) : ℤ) = 2*n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359199.main := by
  intro h1 h2 n
  by_cases hn : n ≤ 121
  · exact checkedPrefix n hn
  by_cases he : n%2=0
  · exact h1 n (by omega) he
  · exact h2 n (by omega) (by omega)

end OMA.R_oeis_a359199_R1
