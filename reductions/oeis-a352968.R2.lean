import OMAStatements.S_oeis_a352968

/-!
# Scott Shannon's sequence A352968

The range contains every positive even integer, contains unbounded primes, and
has natural density one. More precisely, the sum of the reciprocals of any
finite set of omitted positive integers is at most four. These conclusions
are unconditional. The final theorem reduces exact coverage to two cases:

* H1 concerns a prime p ≥ 5 whose double is a strict local maximum. If p
  never appeared, 2p had to enter via 2, exhausting the smaller evens.
  Whenever 2p subsequently controls a step, the greedy rule then forces p.
* H2 concerns an odd prime already seen as a power, for which all sufficiently
  large double powers are strict local maxima. It suffices to produce one
  larger pure power from each represented power. If a multiple of p were
  missing, large minima would avoid p, giving these strict maxima and
  bounding all represented pure powers. Both hypotheses follow from the
  full permutation conjecture.

The two counting arguments use integer dilates of pair minima. If all prime
terms were bounded by B, disjoint pairs would give distinct minima bounded
linearly in their index, eventually coprime to every fixed modulus coprime
to B!. Counting disjoint dilates rules this out. If even minima ceased,
a large new prime p would force 2p to be the next term and then a minimum.
For the density bound, assign each even value 2k the minimum of its term
and its successor, together with the side on which the minimum occurs.
Multiplication by each missing integer gives mutually disjoint encodings,
because the gcd with the product of a finite omitted set recovers the
multiplier.
-/

namespace OMA.R_oeis_a352968_R2
open OMA.S_oeis_a352968

-- The index conventions and history identities are from perturbedmuffin's reduction R1.
lemma length_terms (j : ℕ) : (terms j).length = j + 3 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [terms, ih]

lemma rev_terms_succ (j : ℕ) :
    (terms (j + 1)).reverse = (terms j).reverse ++ [next (terms j)] := by
  simp [terms]

lemma stable (k m i : ℕ) (hkm : k ≤ m) (hi : i < k + 3) :
    (terms m).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [rev_terms_succ, List.getD_append _ _ _ _ (by simp [length_terms]; omega), ih]

lemma a_eq (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 3) : a i = (terms k).reverse.getD (i - 1) 0 := by
  unfold a
  rw [if_neg (by omega)]
  rcases le_total i k with h | h
  · exact (stable i k (i - 1) h (by omega)).symm
  · exact stable k i (i - 1) h (by omega)

lemma a_one : a 1 = 1 := by
  rw [a_eq 0 1 le_rfl (by omega)]
  rfl

lemma a_two : a 2 = 2 := by
  rw [a_eq 0 2 (by omega) (by omega)]
  rfl

lemma a_three : a 3 = 3 := by
  rw [a_eq 0 3 (by omega) (by omega)]
  rfl

lemma a_add_four (k : ℕ) : a (k + 4) = next (terms k) := by
  rw [a_eq (k + 1) (k + 4) (by omega) (by omega), rev_terms_succ,
    List.getD_append_right _ _ _ _ (by simp [length_terms])]
  simp [length_terms]

lemma mem_terms (k i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k + 3) : a i ∈ terms k := by
  rw [a_eq k i hi hik, List.getD_eq_getElem _ _ (by simp [length_terms]; omega)]
  exact List.mem_reverse.mp (List.getElem_mem _)

lemma get_pair (n : ℕ) :
    (terms n).getD 0 0=a (n+3) ∧ (terms n).getD 1 0=a (n+2) := by
  cases n with
  | zero => exact ⟨a_three.symm,a_two.symm⟩
  | succ n =>
    constructor
    · exact (a_add_four n).symm
    · cases n with
      | zero => exact a_three.symm
      | succ n => exact (a_add_four n).symm

lemma hist_iff {v n : ℕ} : v ∈ terms n ↔ ∃ i, 1 ≤ i ∧ i ≤ n+3 ∧ a i=v := by
  constructor
  · intro hv
    obtain ⟨t,ht,he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hv)
    have hb : t < n+3 := by simpa [length_terms] using ht
    refine ⟨t+1,by omega,by omega,?_⟩
    rw [a_eq n (t+1) (by omega) (by omega)]
    exact (List.getD_eq_getElem _ 0 ht).trans he
  · rintro ⟨i,hi,hn,he⟩
    exact he ▸ mem_terms n i hi hn

lemma entry_le_sum {L : List ℕ} {v : ℕ} (h : v ∈ L) : v ≤ L.sum := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · exact (ih h).trans (by simp)

lemma select_if {L : List ℕ} {c : ℕ} (h : 1 < c) (he : min (L.getD 1 0) (L.getD 0 0)=c) :
    0 < next L ∧ next L ∉ L ∧ 1 < (next L).gcd c := by
  rw [← he]
  apply Nat.sInf_mem (s := {v : ℕ | 0 < v ∧ v ∉ L ∧ 1 < v.gcd (min (L.getD 1 0) (L.getD 0 0))})
  have hle : L.sum < (L.sum+1)*c := by
    have hmult := Nat.mul_le_mul_left (L.sum+1) (show 1 ≤ c by omega)
    simp only [Nat.mul_one] at hmult
    omega
  refine ⟨(L.sum+1)*c,by omega,fun hh => hle.not_ge (entry_le_sum hh),?_⟩
  rw [he,Nat.gcd_eq_right (dvd_mul_left c _)]
  exact h

lemma good_pairs (n : ℕ) : 1 < a (n+2) ∧ 1 < a (n+3) := by
  induction n with
  | zero => simp [a_two,a_three]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    have pair := get_pair n
    have hh := select_if (L:=terms n) (lt_min ih.1 ih.2) (by rw [pair.1,pair.2])
    rw [← a_add_four] at hh
    have one := mem_terms n 1 (by decide) (by omega)
    rw [a_one] at one
    have hne : a (n+4) ≠ 1 := fun he => hh.2.1 (he ▸ one)
    change 1 < a (n+4)
    omega

lemma selected (n : ℕ) :
    0 < a (n+4) ∧ a (n+4) ∉ terms n ∧ 1 < (a (n+4)).gcd (min (a (n+2)) (a (n+3))) := by
  obtain ⟨h1,h2⟩ := good_pairs n
  obtain ⟨he1,he2⟩ := get_pair n
  have hb := select_if (L:=terms n) (lt_min h1 h2) (by rw [he1,he2])
  rwa [← a_add_four] at hb

lemma eligible {n v : ℕ} (hv : 0 < v) (hnew : v ∉ terms n)
    (hcop : 1 < v.gcd (min (a (n+2)) (a (n+3)))) : a (n+4) ≤ v := by
  rw [a_add_four]
  apply Nat.sInf_le
  obtain ⟨h1,h2⟩ := get_pair n
  exact ⟨hv,hnew,by simpa only [h1,h2] using hcop⟩

lemma prime_eligible {n p v : ℕ} (hp : p.Prime) (hv : 0 < v) (hnew : v ∉ terms n)
    (hd : p ∣ min (a (n+2)) (a (n+3))) (hpv : p ∣ v) : a (n+4) ≤ v :=
  eligible hv hnew (hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hv) (Nat.dvd_gcd hpv hd)))

lemma distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases Nat.lt_or_ge j 4 with h|h
  · interval_cases j <;> interval_cases i <;> simp [a_one,a_two,a_three]
  · obtain ⟨k,rfl⟩ : ∃ k, j=k+4 := ⟨j-4,by omega⟩
    intro he
    exact (selected k).2.1 (he ▸ mem_terms k i hi (by omega))

lemma positive {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  by_cases h : 4 ≤ i
  · obtain ⟨k,rfl⟩ : ∃ k, i=k+4 := ⟨i-4,by omega⟩
    exact (selected k).1
  · interval_cases i <;> simp [a_one,a_two,a_three]

lemma escape (m : ℕ) : ∃ N, ∀ n ≥ N, m < a (n+4) := by
  have inj : Function.Injective (fun i => a (i+4)) := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (distinct (by omega) (by omega) he).elim
    · exact h
    · exact (distinct (by omega) (by omega) he.symm).elim
  exact Filter.eventually_atTop.mp (inj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop m))

/-- A linearly bounded sequence of distinct integers cannot eventually avoid
every fixed modulus coprime to F. The proof uses disjoint integer dilates. -/
lemma dilation_packing {c : ℕ → ℕ} {C F : ℕ} (hf : 0 < F)
    (inj : Function.Injective c) (bound : ∀ i, c i ≤ C*(i+1))
    (avoid : ∀ L, 0 < L → F.Coprime L → ∃ N, ∀ j ≥ N, (c j).Coprime L) : False := by
  classical
  let A := 4*F*C
  let K := A+2
  let d := fun z : ℕ => z*F+1
  let L := (Finset.range (2^K)).prod d
  have dpos (z : ℕ) : 0 < d z := Nat.succ_pos _
  have hL : 0 < L := Finset.prod_pos (fun z _ => dpos z)
  have hcop : F.Coprime L := Nat.Coprime.prod_right (fun i _ =>
    (Nat.coprime_mul_right_add_right F 1 i).mpr (Nat.coprime_one_right _))
  obtain ⟨N,hN⟩ := avoid L hL hcop
  let M := 2^K*(N+1)
  have mpos : 0 < M := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.succ_pos _)
  let scale := fun h t : ℕ => 2^h + t % (2^h)
  have near (h t : ℕ) : 2^h ≤ scale h t ∧ scale h t < 2^(h+1) := by
    have hh := Nat.mod_lt t (Nat.pow_pos (by decide : 0 < 2) (n:=h))
    dsimp [scale]
    rw [pow_succ]
    omega
  have divL {h : ℕ} (hk : h < K) (t : ℕ) : d (scale h t) ∣ L :=
    Finset.dvd_prod_of_mem d (Finset.mem_range.mpr
      ((near h t).2.trans_le (Nat.pow_le_pow_right (by decide) (show h+1 ≤ K by omega))))
  let code := fun h t : ℕ => c (N + t/2^h) * d (scale h t)
  have upper {h t : ℕ} (hk : h < K) (ht : t < M) : code h t ≤ A*M := by
    let z := 2^h
    have zp : 0 < z := Nat.pow_pos (by decide : 0 < 2)
    have hz : z ≤ 2^K := Nat.pow_le_pow_right (by decide) hk.le
    have ens : z*(N+1) ≤ M := Nat.mul_le_mul_right (N+1) hz
    have rest : z*(t/z) ≤ t := Nat.mul_div_le _ _
    have hs : z*(N + t/z + 1) ≤ 2*M := by nlinarith only [ens,rest,ht]
    have hnear := (near h t).2
    rw [pow_succ] at hnear
    have small : scale h t + 1 ≤ 2*z := by dsimp [z]; omega
    have hb : d (scale h t) ≤ 2*F*z := by
      have := Nat.mul_le_mul_right F small
      dsimp only [d]
      nlinarith only [this,hf]
    have hh := Nat.mul_le_mul (bound (N+t/z)) hb
    change c (N+t/z)*d (scale h t) ≤ (4*F*C)*M
    nlinarith only [hh,Nat.mul_le_mul_left (2*F*C) hs]
  have unique {h k t s : ℕ} (hh : h < K) (hk : k < K)
      (eq : code h t=code k s) : h=k ∧ t=s := by
    have gcd_eq := congrArg (fun x : ℕ => x.gcd L) eq
    change (c (N+t/2^h)*d (scale h t)).gcd L=(c (N+s/2^k)*d (scale k s)).gcd L at gcd_eq
    rw [Nat.gcd_mul_of_coprime_of_dvd (hN _ (Nat.le_add_right _ _)) (divL hh t),
      Nat.gcd_mul_of_coprime_of_dvd (hN _ (Nat.le_add_right _ _)) (divL hk s)] at gcd_eq
    have scaled : scale h t=scale k s := by
      apply Nat.eq_of_mul_eq_mul_right hf
      exact Nat.add_right_cancel gcd_eq
    have same : h=k := by
      rcases lt_trichotomy h k with hlt|h0|hlt
      · have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+1 ≤ k by omega)
        exact False.elim (((near h t).2.trans_le (hb.trans (near k s).1)).ne scaled)
      · exact h0
      · have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ h by omega)
        exact False.elim (((near k s).2.trans_le (hb.trans (near h t).1)).ne scaled.symm)
    subst k
    have modulo : t % 2^h = s % 2^h := Nat.add_left_cancel scaled
    change c (N+t/2^h)*d (scale h t)=c (N+s/2^h)*d (scale h s) at eq
    rw [scaled] at eq
    have quotient := Nat.add_left_cancel (inj (Nat.eq_of_mul_eq_mul_right (dpos _) eq))
    exact ⟨rfl,by simpa only [← modulo,← quotient,Nat.mod_add_div] using
      (Nat.mod_add_div s (2^h)).symm.symm⟩
  let f : Fin K × Fin M → Fin (A*M+1) := fun v => ⟨code v.1.val v.2.val,by
    have := upper v.1.isLt v.2.isLt
    omega⟩
  have finj : Function.Injective f := by
    intro v w he
    obtain ⟨h,t⟩ := unique v.1.isLt w.1.isLt (congrArg Fin.val he)
    exact Prod.ext (Fin.ext h) (Fin.ext t)
  have hc := Fintype.card_le_of_injective f finj
  simp only [Fintype.card_prod,Fintype.card_fin] at hc
  change (A+2)*M ≤ A*M+1 at hc
  nlinarith only [hc,mpos]

lemma controlling_prime (n : ℕ) :
    ∃ p, p.Prime ∧ p ∣ min (a (n+2)) (a (n+3)) ∧ p ∣ a (n+4) ∧
      ∃ i, 1 ≤ i ∧ i ≤ n+4 ∧ a i=p := by
  have share := (selected n).2.2
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd share.ne'
  have hctrl := hd.trans (Nat.gcd_dvd_right _ _)
  have hval := hd.trans (Nat.gcd_dvd_left _ _)
  refine ⟨p,hp,hctrl,hval,?_⟩
  by_cases used : p ∈ terms n
  · obtain ⟨i,hi,hb,he⟩ := hist_iff.mp used
    exact ⟨i,hi,by omega,he⟩
  · exact ⟨n+4,by omega,le_rfl,le_antisymm (prime_eligible hp hp.pos used hctrl dvd_rfl)
      (Nat.le_of_dvd (selected n).1 hval)⟩

lemma some_multiple_free (n p : ℕ) (hp : 0 < p) :
    ∃ d, 1 ≤ d ∧ d ≤ n+4 ∧ p*d ∉ terms n := by
  by_contra! h
  have sub : (Finset.Icc 1 (n+4)).image (fun i => p*i) ⊆ (terms n).toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (h i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  have hc := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he),length_terms] at hc
  simp at hc

lemma step_bound {B : ℕ} (bound : ∀ i, 1 ≤ i → (a i).Prime → a i ≤ B) (n : ℕ) :
    a (n+4) ≤ B*(n+4) := by
  obtain ⟨p,hp,hctrl,_,i,hi,_,hei⟩ := controlling_prime n
  obtain ⟨d,hd,hd',hfree⟩ := some_multiple_free n p hp.pos
  have hpb : p ≤ B := hei ▸ bound i hi (hei ▸ hp)
  exact (prime_eligible hp (Nat.mul_pos hp.pos hd) hfree hctrl (dvd_mul_right p d)).trans (Nat.mul_le_mul hpb hd')

lemma different_pairs {i j : ℕ} (h : i < j) :
    min (a (2*i+4)) (a (2*i+5)) ≠ min (a (2*j+4)) (a (2*j+5)) := by
  have left := min_choice (a (2*i+4)) (a (2*i+5))
  have right := min_choice (a (2*j+4)) (a (2*j+5))
  rcases left with hl|hl <;> rcases right with hr|hr <;>
    rw [hl,hr] <;> apply distinct <;> omega

lemma prime_bound_avoids {B : ℕ} (bound : ∀ i, 1 ≤ i → (a i).Prime → a i ≤ B)
    {L : ℕ} (hL : 0 < L) (cop : B.factorial.Coprime L) :
    ∃ N, ∀ j ≥ N, (min (a (2*j+4)) (a (2*j+5))).Coprime L := by
  obtain ⟨N,hN⟩ := escape L
  refine ⟨N,fun j hj => ?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hctrl hdiv
  have high : B < p := by
    by_contra! h
    have hd := Nat.dvd_gcd (Nat.dvd_factorial hp.pos h) hdiv
    rw [cop.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have free : p ∉ terms (2*j+2) := by
    intro hx
    obtain ⟨i,hi,_,he⟩ := hist_iff.mp hx
    exact high.not_ge (he ▸ bound i hi (he ▸ hp))
  have hnext := prime_eligible (n:=2*j+2) hp hp.pos free hctrl dvd_rfl
  exact (hN (2*j+2) (by omega)).not_ge (hnext.trans (Nat.le_of_dvd hL hdiv))

/-- Prime-valued terms are unbounded. -/
lemma unbounded_prime (B : ℕ) : ∃ i, 1 ≤ i ∧ (a i).Prime ∧ B < a i := by
  by_contra! h
  let c := fun j => min (a (2*j+4)) (a (2*j+5))
  have inj : Function.Injective c := by
    intro i j he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (different_pairs hij he).elim
    · exact hij
    · exact (different_pairs hij he.symm).elim
  apply dilation_packing (c:=c) (F:=B.factorial) (C:=4*(B+1)) (Nat.factorial_pos B) inj
  · intro j
    exact (min_le_left _ _).trans ((step_bound h (2*j)).trans (by nlinarith))
  · intro L hL cop
    exact prime_bound_avoids h hL cop

lemma step_prime_controller {n p : ℕ} (hp : p.Prime)
    (hctrl : min (a (n+2)) (a (n+3))=p) : p ∣ a (n+4) := by
  obtain ⟨q,hq,hd,hval,_⟩ := controlling_prime n
  rw [hctrl] at hd
  have he := (Nat.dvd_prime hp).mp hd
  rcases he with he|he
  · exact (hq.ne_one he).elim
  · exact he ▸ hval

lemma prime_step_drops {n p : ℕ} (he : a (n+4)=p) (hp : p.Prime) :
    p < min (a (n+2)) (a (n+3)) := by
  obtain ⟨q,hq,hd,hval,_⟩ := controlling_prime n
  rw [he] at hval
  obtain hbad|hqp := (Nat.dvd_prime hp).mp hval
  · exact (hq.ne_one hbad).elim
  subst q
  have pos := (lt_min (good_pairs n).1 (good_pairs n).2)
  apply lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd)
  intro eq
  rcases min_choice (a (n+2)) (a (n+3)) with h|h
  · exact distinct (i:=n+2) (j:=n+4) (by omega) (by omega) (h.symm.trans (eq.symm.trans he.symm))
  · exact distinct (i:=n+3) (j:=n+4) (by omega) (by omega) (h.symm.trans (eq.symm.trans he.symm))

/-- Every permanently missing positive number is coprime to all sufficiently late minima. -/
lemma omitted_coprime {m : ℕ} (hm : 0 < m) (miss : ∀ n, m ∉ terms n) :
    ∃ N, ∀ n ≥ N, (min (a (n+2)) (a (n+3))).Coprime m := by
  obtain ⟨N,hN⟩ := escape m
  refine ⟨N,fun n hn => Nat.coprime_of_dvd (fun p hp hd hmdiv => ?_)⟩
  exact (hN n hn).not_ge (prime_eligible hp hm (miss n) hd hmdiv)

/-- An even controller occurs beyond every proposed cutoff. -/
lemma late_even_control (N : ℕ) : ∃ n ≥ N, 2 ∣ min (a (n+2)) (a (n+3)) := by
  by_contra! odd
  obtain ⟨i,hi,hp,hlarge⟩ := unbounded_prime ((terms (N+3)).sum+2)
  let p := a i
  have hist (j : ℕ) (hj : 1 ≤ j) (hb : j ≤ N+6) : a j < p := by
    have he := entry_le_sum (mem_terms (N+3) j hj (by omega))
    dsimp [p]; omega
  have ilate : N+6 < i := by
    by_contra! hh
    exact (hist i hi hh).false
  obtain ⟨d,hd⟩ : ∃ d, i=d+4 := ⟨i-4,by omega⟩
  have he : a (d+4)=p := congrArg a hd.symm
  have pp : p.Prime := hp
  have pp0 := pp.pos
  have free : 2*p ∉ terms d := by
    intro hh
    obtain ⟨j,hj,hb,hjval⟩ := hist_iff.mp hh
    have jlate : N+6 < j := by
      by_contra! hx
      have := hist j hj hx
      omega
    obtain ⟨k,rfl⟩ : ∃ k, j=k+4 := ⟨j-4,by omega⟩
    obtain ⟨q,hq,hctrl,hval,u,hu,huk,hue⟩ := controlling_prime k
    rw [hjval] at hval
    rcases hq.dvd_mul.mp hval with htwo|hprime
    · rcases (Nat.dvd_prime Nat.prime_two).mp htwo with hbad|hgood
      · exact hq.ne_one hbad
      · exact odd k (by omega) (hgood ▸ hctrl)
    · rcases (Nat.dvd_prime pp).mp hprime with hbad|hgood
      · exact hq.ne_one hbad
      · exact distinct hu (show u < i by omega) (hue.trans hgood)
  have drop := prime_step_drops he pp
  have drop' := drop.trans_le (min_le_right _ _)
  have ctrl₁ : min (a ((d+1)+2)) (a ((d+1)+3))=p := by
    change min (a (d+3)) (a (d+4))=p
    rw [he,min_eq_right drop'.le]
  have free₁ : 2*p ∉ terms (d+1) := by
    change 2*p ∉ next (terms d) :: terms d
    rw [← a_add_four,he]
    simpa [show 2*p ≠ p by omega] using free
  have upper := prime_eligible (n:=d+1) pp (show 0 < 2*p by omega) free₁
    (ctrl₁ ▸ dvd_rfl) (dvd_mul_left p 2)
  have div₁ := step_prime_controller pp ctrl₁
  obtain ⟨k,hk⟩ := div₁
  have val₁ : a (d+5)=2*p := by
    have diff := distinct (i:=d+4) (j:=d+5) (by omega) (by omega)
    rw [he] at diff
    have pos := (selected (d+1)).1
    change a (d+5)=p*k at hk
    change a (d+5) ≤ 2*p at upper
    change 0 < a (d+5) at pos
    have htwo : 2 ≤ k := by
      by_contra! ht
      interval_cases k <;> simp_all
    exact le_antisymm upper (by rw [hk]; have := Nat.mul_le_mul_left p htwo; omega)
  have ctrl₂ : min (a ((d+2)+2)) (a ((d+2)+3))=p := by
    change min (a (d+4)) (a (d+5))=p
    rw [he,val₁,min_eq_left (by omega)]
  obtain ⟨t,ht⟩ := step_prime_controller pp ctrl₂
  change a (d+6)=p*t at ht
  have pos := (selected (d+2)).1
  change 0 < a (d+6) at pos
  have d₁ := distinct (i:=d+4) (j:=d+6) (by omega) (by omega)
  have d₂ := distinct (i:=d+5) (j:=d+6) (by omega) (by omega)
  rw [he] at d₁
  rw [val₁] at d₂
  have hthree : 3 ≤ t := by
    by_contra! hb
    interval_cases t <;> simp_all [mul_comm]
  have bigger : 2*p ≤ a (d+6) := by
    rw [ht]
    have := Nat.mul_le_mul_left p (show 2 ≤ t by omega)
    omega
  apply odd (d+3) (by omega)
  change 2 ∣ min (a (d+5)) (a (d+6))
  rw [val₁,min_eq_left bigger]
  exact dvd_mul_right _ _

lemma evens_covered {m : ℕ} (hm : 0 < m) (hm2 : 2 ∣ m) : ∃ i, 1 ≤ i ∧ a i=m := by
  by_contra! miss
  have absent (n) : m ∉ terms n := by
    intro hx
    obtain ⟨i,hi,_,he⟩ := hist_iff.mp hx
    exact miss i hi he
  obtain ⟨N,hN⟩ := omitted_coprime hm absent
  obtain ⟨n,hn,hd⟩ := late_even_control N
  have h := Nat.dvd_gcd hd hm2
  rw [(hN n hn).gcd_eq_one] at h
  exact Nat.prime_two.not_dvd_one h

lemma equal_index {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (he : a i=a j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (distinct hi h he).elim
  · exact h
  · exact (distinct hj h he.symm).elim

/-- Use the pair starting at each even term. A bit specifies which member was the minimum. -/
lemma even_minima (D : Finset ℕ) (pos : ∀ d ∈ D, 0 < d)
    (miss : ∀ d ∈ D, ∀ n, d ∉ terms n) :
    ∃ (c : ℕ → ℕ) (s : ℕ → Bool) (N : ℕ),
      Function.Injective (fun k => (c k,s k)) ∧ (∀ k, c k ≤ 2*(k+1)) ∧
      ∀ k ≥ N, (c k).Coprime (D.prod id) := by
  classical
  have cover (k : ℕ) := evens_covered (m:=2*(k+1)) (by omega) (dvd_mul_right _ _)
  choose i hi he using cover
  let s := fun k => decide (a (i k) ≤ a (i k+1))
  let c := fun k => min (a (i k)) (a (i k+1))
  let v := fun k => i k + (if s k then 0 else 1)
  have val (k) : a (v k)=c k := by
    by_cases hh : a (i k) ≤ a (i k+1)
    · simp [v,s,c,hh]
    · simp [v,s,c,hh,min_eq_right (le_of_not_ge hh)]
  have iv (k) : 1 ≤ v k := (hi k).trans (Nat.le_add_right _ _)
  have hfor (d : ℕ) (hd : d ∈ D) := omitted_coprime (pos d hd) (miss d hd)
  have all : ∃ n₀, ∀ n ≥ n₀, (min (a (n+2)) (a (n+3))).Coprime (D.prod id) := by
    choose! e h using hfor
    refine ⟨D.sup e,fun n hn => Nat.Coprime.prod_right (fun d hd => ?_)⟩
    exact h d hd n ((Finset.le_sup hd).trans hn)
  obtain ⟨n₀,h₀⟩ := all
  refine ⟨c,s,(terms n₀).sum+1,?_,fun k => (min_le_left _ _).trans_eq (he k),?_⟩
  · intro j k hpair
    have hv := equal_index (iv j) (iv k) ((val j).trans ((congrArg Prod.fst hpair).trans (val k).symm))
    have hs : s j=s k := congrArg Prod.snd hpair
    change i j + (if s j then 0 else 1) = i k + (if s k then 0 else 1) at hv
    rw [hs] at hv
    have hh := congrArg a (Nat.add_right_cancel hv)
    rw [he,he] at hh
    omega
  · intro k hk
    have late : n₀+2 ≤ i k := by
      by_contra! hb
      have hle := entry_le_sum (mem_terms n₀ (i k) (hi k) (by omega))
      rw [he] at hle
      omega
    obtain ⟨n,hn,hni⟩ : ∃ n ≥ n₀, i k=n+2 := ⟨i k-2,by omega,by omega⟩
    simpa only [c,hni] using h₀ n hn

/-- If encoded minima below 2k eventually avoid every divisor in D, distinct
dilates give a uniform bound on the harmonic mass of D. -/
lemma reciprocal_packing (D : Finset ℕ) (pos : ∀ d ∈ D, 0 < d)
    (c : ℕ → ℕ) (s : ℕ → Bool) (N : ℕ) (inj : Function.Injective (fun k => (c k,s k)))
    (bound : ∀ k, c k ≤ 2*(k+1)) (avoid : ∀ k ≥ N, (c k).Coprime (D.prod id)) :
    ∑ d ∈ D, (1 : ℝ)/d ≤ 4 := by
  classical
  let L := D.prod id
  have hL : 0 < L := Finset.prod_pos (fun d hd => pos d hd)
  have hdvd {d : ℕ} (hd : d ∈ D) : d ∣ L := Finset.dvd_prod_of_mem id hd
  have scaled : (∑ d ∈ D, L/d) ≤ 4*L := by
    let T := 4*N*L+3
    let f := fun d j : ℕ => (c (N+j)*d,s (N+j))
    let block := fun d : ℕ => (Finset.range (T*(L/d))).image (f d)
    have injd {d : ℕ} (hd : d ∈ D) : Function.Injective (f d) := by
      intro a b he
      have hfst : c (N+a)=c (N+b) := Nat.eq_of_mul_eq_mul_right (pos d hd) (congrArg Prod.fst he)
      have hsnd : s (N+a)=s (N+b) := congrArg Prod.snd he
      exact Nat.add_left_cancel (inj (Prod.ext hfst hsnd))
    have recover {d : ℕ} (hd : d ∈ D) (j : ℕ) : ((f d j).1).gcd L=d :=
      Nat.gcd_mul_of_coprime_of_dvd (avoid (N+j) (Nat.le_add_right _ _)) (hdvd hd)
    have disj : (D : Set ℕ).PairwiseDisjoint block := by
      intro d hd e he hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨j,_,hx⟩ := Finset.mem_image.mp hx
      obtain ⟨k,_,hy⟩ := Finset.mem_image.mp hy
      exact hne ((recover hd j).symm.trans ((congrArg (fun p : ℕ × Bool => p.1.gcd L) (hx.trans hy.symm)).trans (recover he k)))
    let box := Finset.range (2*(N*L + T*L)+1) ×ˢ (Finset.univ : Finset Bool)
    have sub : D.biUnion block ⊆ box := by
      apply Finset.biUnion_subset.mpr
      intro d hd x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,Finset.mem_univ _⟩
      have hj' := Finset.mem_range.mp hj
      have h1 := Nat.mul_le_mul_right d (bound (N+j))
      have h2 := Nat.mul_le_mul_right d (show j+1 ≤ T*(L/d) by omega)
      have h3 := Nat.mul_le_mul_left N (Nat.le_of_dvd hL (hdvd hd))
      have h4 : T*(L/d)*d=T*L := by rw [Nat.mul_assoc,Nat.div_mul_cancel (hdvd hd)]
      change c (N+j)*d < 2*(N*L+T*L)+1
      nlinarith only [h1,h2,h3,h4]
    have hc := Finset.card_le_card sub
    rw [Finset.card_biUnion disj] at hc
    have block_card {d : ℕ} (hd : d ∈ D) : (block d).card = T*(L/d) := by
      simp only [block,Finset.card_image_of_injective _ (injd hd),Finset.card_range]
    simp only [box,Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_bool] at hc
    rw [Finset.sum_congr rfl (fun d hd => block_card hd),← Finset.mul_sum] at hc
    by_contra! gt
    have hh := Nat.mul_le_mul_left T (show 4*L+1 ≤ ∑ d ∈ D, L/d by omega)
    dsimp only [T] at hh hc
    nlinarith only [hh,hc]
  have cast_bound : (∑ d ∈ D, ((L/d : ℕ) : ℝ)) ≤ 4*(L:ℝ) := by exact_mod_cast scaled
  have hmul : (L:ℝ) * (∑ d ∈ D, (1 : ℝ)/d) = ∑ d ∈ D, ((L/d : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.cast_div (hdvd hd) (by exact_mod_cast (pos d hd).ne')]
    ring
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  nlinarith only [hmul,cast_bound,hp]

/-- Any finite collection of missing positive integers has reciprocal sum at most four. -/
lemma missing_reciprocal_bound (D : Finset ℕ) (pos : ∀ d ∈ D, 0 < d)
    (miss : ∀ d ∈ D, ∀ i, 1 ≤ i → a i ≠ d) : ∑ d ∈ D, (1 : ℝ)/d ≤ 4 := by
  have absent (d : ℕ) (hd : d ∈ D) (n : ℕ) : d ∉ terms n := by
    intro hx
    obtain ⟨i,hi,_,he⟩ := hist_iff.mp hx
    exact miss d hd i hi he
  obtain ⟨c,s,N,inj,bound,avoid⟩ := even_minima D pos absent
  exact reciprocal_packing D pos c s N inj bound avoid

/-- The number of omitted positive integers up to x is o(x). The finite-set
formulation applies to any selection of missing numbers in the interval. -/
lemma omissions_density_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x ≥ N, ∀ D : Finset ℕ,
      (∀ d ∈ D, 0 < d ∧ d ≤ x ∧ ∀ i, 1 ≤ i → a i ≠ d) → (D.card : ℝ) < ε*x := by
  classical
  let S := fun d : ℕ => 0 < d ∧ ∀ i, 1 ≤ i → a i ≠ d
  let f := fun d : ℕ => if S d then (1 : ℝ)/d else 0
  have fpos (d : ℕ) : 0 ≤ f d := by dsimp [f]; split <;> positivity
  have total : Summable f := by
    apply summable_of_sum_le (c:=4) fpos
    intro D
    have pos (d) (hd : d ∈ D.filter S) := (Finset.mem_filter.mp hd).2.1
    have miss (d) (hd : d ∈ D.filter S) := (Finset.mem_filter.mp hd).2.2
    simpa only [f,Finset.sum_filter] using missing_reciprocal_bound (D.filter S) pos miss
  obtain ⟨K,hK⟩ := summable_iff_vanishing_norm.mp total (ε/2) (by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(K.card:ℝ)/ε)
  refine ⟨N,fun x hx D hD => ?_⟩
  let E := D \ K
  have es (d) (hd : d ∈ E) := hD d (Finset.mem_sdiff.mp hd).1
  have small := hK E Finset.sdiff_disjoint
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun d _ => fpos d))] at small
  have ne : (E.card:ℝ) ≤ x*(∑ d ∈ E, f d) := by
    rw [Finset.mul_sum]
    calc
      (E.card:ℝ) = ∑ _d ∈ E, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun d hd => by
        have h := es d hd
        have ps : S d := ⟨h.1,h.2.2⟩
        simp only [f,if_pos ps,one_div,← div_eq_mul_inv]
        apply (one_le_div (by exact_mod_cast h.1 : (0:ℝ)<d)).mpr
        exact_mod_cast h.2.1)
  have splitcard : (D.card:ℝ) ≤ E.card+(K.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s:=D) (t:=K))
  have far : 2*(K.card:ℝ) < ε*x := by
    have h := (div_lt_iff₀ hε).mp hN
    have t : (N:ℝ) ≤ x := by exact_mod_cast hx
    nlinarith only [h,mul_le_mul_of_nonneg_right t hε.le]
  have hx0 : (0:ℝ) ≤ x := by positivity
  nlinarith only [ne,splitcard,far,mul_le_mul_of_nonneg_left small.le hx0]

/-- If a prime is omitted then its double, which does occur, is a strict local maximum.
At its first appearance every smaller even was already used. -/
lemma missing_prime_peak {p : ℕ} (hp : p.Prime) (hlarge : 5 ≤ p)
    (miss : ∀ i, 1 ≤ i → a i ≠ p) :
    ∃ i, 2 ≤ i ∧ a i=2*p ∧ a (i-1)<2*p ∧ a (i+1)<2*p := by
  have absent (n : ℕ) : p ∉ terms n := by
    intro hx
    obtain ⟨i,hi,_,he⟩ := hist_iff.mp hx
    exact miss i hi he
  have force (n : ℕ) {q : ℕ} (hq : q.Prime) (hqd : q ∣ 2*p)
      (seen : ∃ i, 1 ≤ i ∧ i ≤ n+4 ∧ a i=q) : q=2 := by
    rcases hq.dvd_mul.mp hqd with h|h
    · exact ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hq.ne_one
    · have he := ((Nat.dvd_prime hp).mp h).resolve_left hq.ne_one
      obtain ⟨i,hi,_,hev⟩ := seen
      exact (miss i hi (hev.trans he)).elim
  obtain ⟨i,hi,he⟩ := evens_covered (m:=2*p) (by omega) (dvd_mul_right _ _)
  have hfour : 4 ≤ i := by
    by_contra! hh
    interval_cases i <;> simp_all [a_one,a_two,a_three] <;> omega
  obtain ⟨t,rfl⟩ : ∃ t, i=t+4 := ⟨i-4,by omega⟩
  obtain ⟨q,hq,hctrl,hval,seen⟩ := controlling_prime t
  rw [he] at hval
  have htwo : 2 ∣ min (a (t+2)) (a (t+3)) := force t hq hval seen ▸ hctrl
  have used {v : ℕ} (hv : 0 < v) (hsmall : v < 2*p) (heven : 2 ∣ v) : v ∈ terms t := by
    by_contra free
    have h := prime_eligible Nat.prime_two hv free htwo heven
    omega
  have no_control {n : ℕ} (hn : t ≤ n) (hnc : min (a (n+2)) (a (n+3))=2*p) : False := by
    have upper := prime_eligible (n:=n) hp hp.pos (absent n)
      (show p ∣ min (a (n+2)) (a (n+3)) from hnc ▸ dvd_mul_left p 2) dvd_rfl
    obtain ⟨q',hq',hctrl',hval',seen'⟩ := controlling_prime n
    rw [hnc] at hctrl'
    have hv2 : 2 ∣ a (n+4) := force n hq' hctrl' seen' ▸ hval'
    obtain ⟨j,hj,hjt,heq⟩ := hist_iff.mp (used (selected n).1 (by omega) hv2)
    exact distinct hj (show j < n+4 by omega) heq
  refine ⟨t+4,by omega,he,?_,?_⟩
  · change a (t+3)<2*p
    by_contra! hb
    apply no_control (n:=t+1) (by omega)
    change min (a (t+3)) (a (t+4))=2*p
    rw [he,min_eq_right hb]
  · by_contra! hb
    apply no_control (n:=t+2) (by omega)
    change min (a (t+4)) (a (t+5))=2*p
    rw [he,min_eq_left hb]

/-- The remaining prime-entry case is a prime whose double is a strict local maximum. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    (∃ i, 2 ≤ i ∧ a i=2*p ∧ a (i-1)<2*p ∧ a (i+1)<2*p) →
    ∃ j, 1 ≤ j ∧ a j=p

/-- Only consider an odd prime for which all sufficiently high double powers are strict peaks.
Starting with any represented positive power, find a larger pure power at some index. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    (∃ E : ℕ, ∀ e ≥ E, ∀ i, 2 ≤ i → a i=2*p^e → a (i-1)<a i ∧ a (i+1)<a i) →
    ∀ k : ℕ, 1 ≤ k → (∃ i, 1 ≤ i ∧ a i=p^k) →
      ∃ j e, 1 ≤ j ∧ 1 ≤ e ∧ a j=p^e ∧ p^k < a j

lemma all_primes (h : H1) {p : ℕ} (hp : p.Prime) : ∃ j, 1 ≤ j ∧ a j=p := by
  by_cases ht : 5 ≤ p
  · by_contra! miss
    obtain ⟨j,hj,he⟩ := h p hp ht (missing_prime_peak hp ht miss)
    exact miss j hj he
  · have hb := hp.two_le
    interval_cases p
    · exact ⟨2,by decide,a_two⟩
    · exact ⟨3,by decide,a_three⟩
    · norm_num at hp

lemma late_double_peaks {p N : ℕ} (hp : p.Prime)
    (avoid : ∀ n ≥ N, ¬p ∣ min (a (n+2)) (a (n+3))) :
    ∃ E : ℕ, ∀ e ≥ E, ∀ i, 2 ≤ i → a i=2*p^e → a (i-1)<a i ∧ a (i+1)<a i := by
  refine ⟨(terms N).sum+1,fun e he i hi hval => ?_⟩
  have big : e < p^e := Nat.lt_pow_self hp.one_lt
  have ilate : N+3 < i := by
    by_contra! small
    have := entry_le_sum (mem_terms N i (by omega) small)
    omega
  obtain ⟨d,rfl⟩ : ∃ d, i=d+4 := ⟨i-4,by omega⟩
  have div : p ∣ a (d+4) := hval ▸ (dvd_pow_self p (show e ≠ 0 by omega)).trans (dvd_mul_left _ 2)
  constructor
  · change a (d+3)<a (d+4)
    by_contra! h
    apply avoid (d+1) (by omega)
    change p ∣ min (a (d+3)) (a (d+4))
    rwa [min_eq_right h]
  · change a (d+5)<a (d+4)
    by_contra! h
    apply avoid (d+2) (by omega)
    change p ∣ min (a (d+4)) (a (d+5))
    rwa [min_eq_left h]

lemma all_values (h₁ : H1) (h₂ : H2) (m : ℕ) (hm : 1 ≤ m) : ∃ i, 1 ≤ i ∧ a i=m := by
  by_contra! miss
  have mne : m ≠ 1 := fun he => miss 1 (by decide) (a_one.trans he.symm)
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd mne
  have p3 : 3 ≤ p := by
    by_contra! h
    have he : p=2 := by have := hp.two_le; omega
    obtain ⟨i,hi,he⟩ := evens_covered hm (he ▸ hpm)
    exact miss i hi he
  have absent (n : ℕ) : m ∉ terms n := by
    intro hx
    obtain ⟨i,hi,_,he⟩ := hist_iff.mp hx
    exact miss i hi he
  obtain ⟨N,hN⟩ := omitted_coprime hm absent
  have avoid (n : ℕ) (hn : N ≤ n) (dvd : p ∣ min (a (n+2)) (a (n+3))) : False := by
    have hh := Nat.dvd_gcd dvd hpm
    rw [(hN n hn).gcd_eq_one] at hh
    exact hp.not_dvd_one hh
  have nextpow := h₂ p hp p3 (late_double_peaks hp avoid)
  have large (b : ℕ) : ∃ i k, 1 ≤ i ∧ 1 ≤ k ∧ a i=p^k ∧ b ≤ a i := by
    induction b with
    | zero =>
      obtain ⟨i,hi,he⟩ := all_primes h₁ hp
      exact ⟨i,1,hi,le_rfl,by simpa using he,Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨i,k,hi,hk,he,hb⟩ := ih
      obtain ⟨j,e,hj,he',hval,hlt⟩ := nextpow k hk ⟨i,hi,he⟩
      exact ⟨j,e,hj,he',hval,by omega⟩
  obtain ⟨i,k,hi,_,he,hbig⟩ := large ((terms N).sum+1)
  have ilate : N+3 < i := by
    by_contra! small
    have := entry_le_sum (mem_terms N i hi small)
    omega
  obtain ⟨n,rfl⟩ : ∃ n, i=n+4 := ⟨i-4,by omega⟩
  obtain ⟨q,hq,hctrl,hval,_⟩ := controlling_prime n
  rw [he] at hval
  have eq := ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hval)).resolve_left hq.ne_one
  exact avoid n (by omega) (eq ▸ hctrl)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352968.main := by
  intro h₁ h₂
  exact ⟨fun _ hi => positive hi,fun _ hi _ hj he => equal_index hi hj he,
    fun m hm => all_values h₁ h₂ m hm⟩

end OMA.R_oeis_a352968_R2
