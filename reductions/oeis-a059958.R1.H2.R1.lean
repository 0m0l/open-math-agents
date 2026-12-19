import OMAReductions.R_oeis_a059958_R1

/-! Reduce the open tail to two finite overshoot checks and the high-record
modulus criterion. The threshold equivalence, least-modulus window and
sorted-product pruning proofs are adapted from @anywheredoor's desk notes
#816329 through #816347. The earlier witnesses are the OEIS A059958 values.
-/

/-! Complete bounded product search for prime supports of consecutive integers.
The sorted-list pruning proof is adapted from @anywheredoor's desk notes.
-/

namespace RecordSearch

open Finset

private abbrev countAt (m : ℕ) : ℕ := (m*(m+1)).primeFactors.card
private def witness : ℕ := 567969628457303709
private def cap : ℕ := witness*(witness+1)

private theorem smallest_product (T S : Finset ℕ) (B : ℕ)
    (hc : T.card=S.card) (hT : ∀ p∈T,p≤B) (hS : ∀ p∈S\T, B≤p) :
    (∏ p∈T,p) ≤ ∏ p∈S,p := by
  have hd : (T\S).card = (S\T).card := Finset.card_sdiff_comm hc
  have ha := Finset.prod_le_pow_card (T\S) id B
    (fun p hp => hT p (mem_sdiff.mp hp).1)
  have hb := Finset.pow_card_le_prod (S\T) id B hS
  change (∏ p ∈ T\S,p) ≤ B^(T\S).card at ha
  change B^(S\T).card ≤ (∏ p ∈ S\T,p) at hb
  rw [hd] at ha
  have hmul := Nat.mul_le_mul_right (∏ p∈T∩S,p) (ha.trans hb)
  rw [← prod_union (Finset.disjoint_sdiff_inter T S),sdiff_union_inter] at hmul
  rw [inter_comm T S,← prod_union (Finset.disjoint_sdiff_inter S T),sdiff_union_inter] at hmul
  exact hmul

private theorem lower_product_of_sorted {xs ys : List ℕ} (sub : ys.Sublist xs)
    (sorted : xs.Pairwise (·≤·)) : (xs.take ys.length).prod ≤ ys.prod := by
  induction sub with
  | slnil => simp
  | @cons ys xs a h ih =>
    have hs := List.pairwise_cons.mp sorted
    cases ys with
    | nil => simp
    | cons b tl =>
      have hlen := h.length_le
      have hk : tl.length < xs.length := by simpa using hlen
      apply le_trans _ (ih hs.2)
      rw [List.length_cons, List.take_succ_cons, List.prod_cons,
        List.take_succ_eq_append_getElem hk, List.prod_append, List.prod_singleton]
      rw [mul_comm a]
      exact Nat.mul_le_mul_left _ (hs.1 _ (List.getElem_mem _))
  | cons_cons a h ih =>
    have hs := List.pairwise_cons.mp sorted
    simp only [List.length_cons,List.take_succ_cons,List.prod_cons]
    exact Nat.mul_le_mul_left _ (ih hs.2)

private def first23Primes : Finset ℕ := (range 84).filter Nat.Prime

private theorem first23_product (S : Finset ℕ) (hc : S.card = 23)
    (hS : ∀ p ∈ S, p.Prime) :
    267064515689275851355624017992790 ≤ ∏ p ∈ S, p := by
  have hprod : (∏ p ∈ first23Primes, p) = 267064515689275851355624017992790 := by
    decide +kernel
  rw [← hprod]
  apply smallest_product first23Primes S 83 (by rw [hc]; decide)
  · intro p hp
    have h := mem_range.mp (mem_filter.mp hp).1
    omega
  · intro p hp
    obtain ⟨hmem,hnot⟩ := mem_sdiff.mp hp
    have h : ¬p < 84 := fun h => hnot (mem_filter.mpr ⟨mem_range.mpr h,hS p hmem⟩)
    omega

private def allowed : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201]

private theorem allowed_eq : allowed.toFinset = (range 1208).filter Nat.Prime := by
  have raw : allowed.toFinset = (range 1208).filter (fun p => 2 ≤ p ∧ p.minFac = p) := by
    decide +kernel
  rw [raw]
  ext p
  simp [Nat.prime_def_minFac]

private theorem allowed_sorted : allowed.Pairwise (· ≤ ·) := by decide +kernel

private theorem prime_cap (S : Finset ℕ) (hc : S.card = 24) (hS : ∀ p ∈ S, p.Prime)
    (hP : (∏ p ∈ S, p) ≤ cap) : S ⊆ allowed.toFinset := by
  intro p hp
  rw [allowed_eq]
  have hc23 : (S.erase p).card = 23 := by rw [card_erase_of_mem hp,hc]
  have hh := first23_product (S.erase p) hc23 fun q hq => hS q (mem_of_mem_erase hq)
  have hh' := Nat.mul_le_mul_left p hh
  have he : p*(∏ q ∈ S.erase p, q) = ∏ q ∈ S, q := by
    nth_rw 2 [← insert_erase hp]
    rw [prod_insert (notMem_erase p S)]
  rw [he] at hh'
  have hlimit := hh'.trans hP
  change p*267064515689275851355624017992790 ≤ cap at hlimit
  unfold cap witness at hlimit
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hS p hp⟩

private def nonsquare (value : ℕ) : Bool :=
  decide ((4*value+1).sqrt^2 ≠ 4*value+1)

private def reject (bound : ℕ) : List ℕ → ℕ → ℕ → Bool
  | _, 0, acc => (List.range (bound/acc)).all fun i => nonsquare (acc*(i+1))
  | [], _+1, _ => true
  | p::ps, k+1, acc =>
    if bound < acc*((p::ps).take (k+1)).prod then true
    else reject bound ps k (acc*p) && reject bound ps (k+1) acc

private theorem reject_leaf {bound acc q : ℕ} {xs : List ℕ} (ha : 0 < acc) (hq : 0 < q)
    (hCap : acc*q ≤ bound) (h : reject bound xs 0 acc = true) :
    nonsquare (acc*q) = true := by
  have hq' : q ≤ bound/acc := by
    apply (Nat.le_div_iff_mul_le ha).2
    simpa [Nat.mul_comm] using hCap
  have hmem : q-1 ∈ List.range (bound/acc) := by
    apply List.mem_range.mpr
    omega
  simp only [reject, List.all_eq_true] at h
  simpa [Nat.sub_add_cancel hq] using h (q-1) hmem

private theorem reject_sound (bound : ℕ) {xs ys : List ℕ} (sub : ys.Sublist xs)
    (sorted : xs.Pairwise (·≤·)) (acc q : ℕ) (ha : 0 < acc*ys.prod)
    (hq : 0 < q) (hCap : (acc*ys.prod)*q ≤ bound)
    (h : reject bound xs ys.length acc = true) :
    nonsquare ((acc*ys.prod)*q) = true := by
  have hlower : acc*ys.prod ≤ bound := le_trans
    (Nat.le_mul_of_pos_right _ hq) hCap
  induction sub generalizing acc with
  | slnil => simpa using reject_leaf (by simpa using ha) hq (by simpa using hCap) h
  | @cons ys xs a sub ih =>
    have hs := List.pairwise_cons.mp sorted
    cases ys with
    | nil => simpa using reject_leaf (by simpa using ha) hq (by simpa using hCap) h
    | cons y ys =>
      have low := lower_product_of_sorted (List.Sublist.cons a sub) sorted
      have hPrune : ¬bound < acc*((a::xs).take (ys.length+1)).prod :=
        not_lt_of_ge ((Nat.mul_le_mul_left acc low).trans hlower)
      rw [List.length_cons, reject, if_neg hPrune, Bool.and_eq_true] at h
      exact ih hs.2 acc ha hCap h.2 hlower
  | cons_cons a sub ih =>
    have hs := List.pairwise_cons.mp sorted
    have low := lower_product_of_sorted (List.Sublist.cons_cons a sub) sorted
    have hPrune := not_lt_of_ge ((Nat.mul_le_mul_left acc low).trans hlower)
    rw [List.length_cons] at hPrune
    rw [List.length_cons, reject, if_neg hPrune, Bool.and_eq_true] at h
    simp only [List.prod_cons, ← mul_assoc] at ha hCap hlower ⊢
    exact ih hs.2 (acc*a) ha hCap h.1 hlower

/-- A successful bounded check rules out the first crossing of level 24 before
or at the level-23 witness. -/
theorem no_level24_of_reject (checked : reject cap allowed 24 1 = true)
    (m : ℕ) (hm : 1 ≤ m) (hu : m ≤ witness) : countAt m < 24 := by
  by_contra! hn
  obtain ⟨S,hs,hcard⟩ := exists_subset_card_eq hn
  let D := ∏ p ∈ S, p
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hs hp)).1
  have hdiv : D ∣ m*(m+1) := (Finset.prod_dvd_prod_of_subset S _ id hs).trans
    (m*(m+1)).prod_primeFactors_dvd
  have hpos : 0 < m*(m+1) := by positivity
  have hu' : m*(m+1) ≤ cap := Nat.mul_le_mul hu (Nat.succ_le_succ hu)
  have hDCap : D ≤ cap := (Nat.le_of_dvd hpos hdiv).trans hu'
  obtain ⟨q,hq⟩ := hdiv
  have hq0 : 0 < q := by
    by_contra! h
    have hzero : q = 0 := by omega
    simp [hzero] at hq
    omega
  let ys := S.sort (·≤·)
  have hlen : ys.length = 24 := (S.length_sort _).trans hcard
  have hsprod : ys.prod = D := by
    simpa [ys, D] using (List.prod_toFinset id (S.sort_nodup (·≤·))).symm
  have subset : ys ⊆ allowed := by
    intro p hp
    apply List.mem_toFinset.mp
    exact prime_cap S hcard hS hDCap ((Finset.mem_sort _).mp hp)
  have sub : ys.Sublist allowed := List.sublist_of_subperm_of_pairwise
    ((S.sort_nodup _).subperm subset) (S.pairwise_sort _) allowed_sorted
  have hsquare := reject_sound cap sub allowed_sorted 1 q
    (by rw [one_mul,hsprod]; exact Finset.prod_pos fun p hp => (hS p hp).pos) hq0
    (by rwa [one_mul,hsprod,← hq]) (by rwa [hlen])
  rw [one_mul,hsprod,← hq,nonsquare,decide_eq_true_eq,
    show 4*(m*(m+1))+1=(2*m+1)^2 by ring,Nat.sqrt_eq'] at hsquare
  exact hsquare rfl


end RecordSearch

/-! Attributed threshold equivalence adapted from @anywheredoor's desk notes. -/

open Finset
open OMA.S_oeis_a059958

namespace Record23

private abbrev countAt (m : ℕ) : ℕ := (m*(m+1)).primeFactors.card

private theorem count_eq_sum {m : ℕ} (_hm : 1 ≤ m) :
    countAt m = m.primeFactors.card + (m+1).primeFactors.card := by
  have cop : m.Coprime (m+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)
  have hDisj : Disjoint m.primeFactors (m+1).primeFactors := by
    apply Finset.disjoint_left.mpr
    intro p hp1 hp2
    have h₁ := (Nat.mem_primeFactors.mp hp1).2.1
    have h₂ := (Nat.mem_primeFactors.mp hp2).2.1
    have hd := (Nat.dvd_gcd h₁ h₂)
    rw [cop.gcd_eq_one] at hd
    exact (Nat.mem_primeFactors.mp hp1).1.not_dvd_one hd
  unfold countAt
  rw [cop.primeFactors_mul,Finset.card_union_of_disjoint hDisj]

private theorem finitePrimeSet (n : ℕ) : ∃ S : Finset ℕ, S.card=n ∧ ∀ p∈S, p.Prime := by
  let S := (range n).image (Nat.nth Nat.Prime)
  have inj := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  refine ⟨S,?_,?_⟩
  · rw [show S = (range n).image (Nat.nth Nat.Prime) from rfl,card_image_of_injective _ inj,card_range]
  · intro p hp
    rcases mem_image.mp hp with ⟨i,_,rfl⟩
    exact Nat.prime_nth_prime i

/-- The selected distinct primes suffice to certify a threshold. -/
theorem count_ge_of_prod_dvd {n m : ℕ} (hm : 1 ≤ m) (S : Finset ℕ)
    (hS : ∀ p∈S,p.Prime) (hcard : S.card=n) (hd : (∏ p∈S, p) ∣ m*(m+1)) : n ≤ countAt m := by
  have hnn : m*(m+1) ≠ 0 := by positivity
  have hSub : S ⊆ (m*(m+1)).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hS p hp,(Finset.dvd_prod_of_mem id hp).trans hd,hnn⟩
  simpa only [hcard] using Finset.card_le_card hSub

private theorem nonempty_threshold (n : ℕ) : {m : ℕ | 1 ≤ m ∧ n ≤ countAt m}.Nonempty := by
  obtain ⟨S,hcard,hS⟩ := finitePrimeSet n
  let P := ∏ p∈S, p
  have pos : 0 < P := Finset.prod_pos fun p hp => (hS p hp).pos
  exact ⟨P,pos,count_ge_of_prod_dvd pos S hS hcard (dvd_mul_right _ _)⟩

theorem least_spec (n : ℕ) : 1 ≤ a n ∧ n ≤ countAt (a n) := Nat.sInf_mem (nonempty_threshold n)

theorem least_le {n m : ℕ} (hm : 1 ≤ m) (hn : n ≤ countAt m) : a n ≤ m :=
  Nat.sInf_le (s:={r : ℕ | 1 ≤ r ∧ n ≤ countAt r}) ⟨hm,hn⟩

theorem monotone_a : Monotone a := fun _ m h =>
  least_le (least_spec m).1 (h.trans (least_spec m).2)

private theorem base_spec_of_nonempty (n : ℕ)
    (h : {b : ℕ | 2 ≤ b ∧ b.primeFactors.card+(b-1).primeFactors.card=n}.Nonempty) :
    2 ≤ base n ∧ n = countAt (base n-1) := by
  obtain ⟨hb,hs⟩ := Nat.sInf_mem h
  change 2 ≤ base n at hb
  change (base n).primeFactors.card + (base n-1).primeFactors.card=n at hs
  refine ⟨hb,?_⟩
  rw [count_eq_sum (by omega : 1 ≤ base n-1),show base n-1+1=base n by omega,add_comm,hs]

/-- The proposed equality at a given level holds exactly when the first
    crossing of that level attains it without overshooting. -/
theorem eq_iff_exact (n : ℕ) : a n = base n-1 ↔ countAt (a n) = n := by
  constructor
  · intro h
    have ha := (least_spec n).1
    have he : {b : ℕ | 2 ≤ b ∧ b.primeFactors.card+(b-1).primeFactors.card=n}.Nonempty := by
      by_contra! hempty
      have hb : base n = 0 := by simp [base,hempty]
      omega
    exact h ▸ (base_spec_of_nonempty n he).2.symm
  · intro h
    have ha := (least_spec n).1
    have hp : (a n+1).primeFactors.card + ((a n+1)-1).primeFactors.card=n := by
      rw [Nat.add_sub_cancel,add_comm,← count_eq_sum ha,h]
    have mem : a n+1 ∈ {b : ℕ | 2 ≤ b ∧ b.primeFactors.card+(b-1).primeFactors.card=n} :=
      ⟨by omega,hp⟩
    have hle : base n ≤ a n+1 := Nat.sInf_le mem
    obtain ⟨hb,he⟩ := base_spec_of_nonempty n ⟨a n+1,mem⟩
    have hmin : a n ≤ base n - 1 := least_le (by omega) he.le
    omega


theorem prime_of_minFac_filter (S : Finset ℕ)
    (h : S.filter (fun p => 2 ≤ p ∧ p.minFac = p) = S) : ∀ p ∈ S, p.Prime := by
  intro p hp
  have hp' : p ∈ S.filter (fun p => 2 ≤ p ∧ p.minFac = p) := h.symm ▸ hp
  exact Nat.prime_def_minFac.mpr (Finset.mem_filter.mp hp').2

private def witnessPrimes : Finset ℕ :=
  {2,3,5,7,11,13,17,19,23,29,31,41,43,53,59,71,73,79,89,139,269,277,773}

theorem witness_lower : 23 ≤ countAt RecordSearch.witness := by
  apply count_ge_of_prod_dvd (by decide) witnessPrimes
  · exact prime_of_minFac_filter _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

theorem agree_at_23 (search : RecordSearch.reject RecordSearch.cap RecordSearch.allowed 24 1 = true) :
    a 23 = base 23 - 1 := by
  have ha := least_spec 23
  have hUpper := least_le (by decide) witness_lower
  have hlt := RecordSearch.no_level24_of_reject search (a 23) ha.1 hUpper
  exact (eq_iff_exact 23).mpr (by change countAt (a 23) < 24 at hlt; omega)


end Record23

namespace OMA.R_oeis_a059958_R1_H2_R1

open Finset
open OMA.S_oeis_a059958
open Record23

/-- A record has no selected prime divisor product strictly between `m+1`
    and `2m`. The additional alternative `D = m` accounts for translation. -/
theorem record_modulus_gap (n : ℕ) (S : Finset ℕ) (hcard : S.card=n)
    (hs : S ⊆ ((a n)*(a n+1)).primeFactors) :
    let D := ∏ p∈S, p
    D = a n ∨ D = a n+1 ∨ 2*(a n)+1 ≤ D := by
  let m := a n
  let D := ∏ p∈S, p
  have hS : ∀ p∈S,p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hs hp)).1
  have hd : D ∣ m*(m+1) := (Finset.prod_dvd_prod_of_subset S _ id hs).trans (m*(m+1)).prod_primeFactors_dvd
  have hpos : 0 < D := Finset.prod_pos fun p hp => (hS p hp).pos
  have min (r : ℕ) (hr : 1 ≤ r) (hdiv : D ∣ r*(r+1)) : m ≤ r :=
    least_le hr (count_ge_of_prod_dvd hr S hS hcard hdiv)
  have hDm : m ≤ D := by
    by_contra! hl
    let r := m-D
    have he : r+D=m := by dsimp [r]; omega
    have eMod : m ≡ r [MOD D] := by
      change m % D = r % D
      rw [← he,Nat.add_mod_right]
    have eProd := eMod.mul (eMod.add_right 1)
    have eDiv := Nat.modEq_zero_iff_dvd.mp (eProd.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    have hb := min r (by dsimp [r]; omega) eDiv
    dsimp [r] at hb
    omega
  change D=m ∨ D=m+1 ∨ 2*m+1≤D
  by_cases he : D=m
  · exact Or.inl he
  by_cases he' : D=m+1
  · exact Or.inr (Or.inl he')
  right; right
  by_contra! hD
  let r := D-(m+1)
  have hsum : r+m+1=D := by dsimp [r]; omega
  have e : r*(r+1)+D*(2*m+1)=m*(m+1)+D*D := by rw [← hsum]; ring
  have hCombined := Nat.dvd_add hd (dvd_mul_right D D)
  rw [← e] at hCombined
  have hDiv : D ∣ r*(r+1) := (Nat.dvd_add_iff_left (dvd_mul_right D (2*m+1))).mpr hCombined
  have hh := min r (by dsimp [r]; omega) hDiv
  dsimp [r] at hh
  omega


/-- Explicit witnesses for levels 8 through 22 in the OEIS table. -/
private def earlier : Fin 15 → ℕ :=
  ![7314, 38570, 254540, 728364, 11243154, 58524465, 812646120, 5163068910, 58720148850, 555409903685, 4339149420605, 69322940121435, 490005293940084, 5819629108725509, 76622240600506314]

private def support : Fin 15 → Finset ℕ :=
  ![{2, 3, 5, 7, 11, 19, 23, 53},
    {2, 3, 5, 7, 13, 19, 23, 29, 43},
    {2, 3, 5, 7, 11, 13, 17, 23, 31, 89},
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 41},
    {2, 3, 5, 7, 11, 13, 17, 19, 29, 53, 61, 139},
    {2, 3, 5, 7, 11, 13, 19, 23, 29, 31, 41, 73, 97},
    {2, 3, 5, 7, 11, 13, 17, 23, 29, 31, 43, 47, 71, 109},
    {2, 3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 47, 67},
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 61, 71, 499},
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 53, 67, 73, 103, 163, 277},
    {2, 3, 5, 7, 11, 13, 17, 19, 31, 37, 43, 47, 53, 59, 73, 83, 193, 229},
    {2, 3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 59, 61, 73, 97, 139, 151, 251},
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 67, 107, 113, 139, 227, 359},
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 67, 73, 79, 109, 113, 151, 197, 619},
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 83, 103, 127, 131, 137, 173, 181, 193}]

private theorem witness_earlier (i : Fin 15) : 1 ≤ earlier i ∧ i.val+8 ≤ countAt (earlier i) := by
  constructor
  · fin_cases i <;> decide
  refine count_ge_of_prod_dvd (by fin_cases i <;> decide) (support i) ?_ ?_ ?_
  · apply prime_of_minFac_filter
    fin_cases i <;> decide +kernel
  · fin_cases i <;> decide +kernel
  · fin_cases i <;> decide +kernel

/-- Overshoot exclusion below each explicit earlier witness. -/
def H1 : Prop :=
  ∀ (i : Fin 15) (m : ℕ), 1 ≤ m → m ≤ earlier i → countAt m < i.val+9

/-- Fully specified finite arithmetic check for the 23-factor witness. -/
def H2 : Prop := RecordSearch.reject RecordSearch.cap RecordSearch.allowed 24 1 = true

/-- A potential high-level record satisfying every modulus window must admit
a smaller positive representative with an n-prime squarefree divisor. -/
def H3 : Prop :=
  ∀ n m : ℕ, 24 ≤ n → RecordSearch.witness < m → n+1 ≤ countAt m →
    (∀ S : Finset ℕ, S.card = n → S ⊆ (m*(m+1)).primeFactors →
      let D := ∏ p ∈ S, p
      D = m ∨ D = m+1 ∨ 2*m+1 ≤ D) →
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card = n ∧
      (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S, p) ∣ r*(r+1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a059958_R1.H2 := by
  intro h1 h2 h3 n hn
  by_cases hSmall : n < 23
  · let i : Fin 15 := ⟨n-8, by omega⟩
    have hi : i.val+8 = n := by dsimp [i]; omega
    obtain ⟨hpos,hcount⟩ := witness_earlier i
    rw [hi] at hcount
    obtain ⟨hmin,hge⟩ := least_spec n
    have hlt := h1 i (a n) hmin (least_le hpos hcount)
    exact (eq_iff_exact n).mpr (by omega)
  by_cases hn23 : n = 23
  · subst n
    exact agree_at_23 h2
  obtain ⟨hpos,hge⟩ := least_spec n
  have hn24 : 24 ≤ n := by omega
  have hu : RecordSearch.witness < a n := by
    by_contra! h
    have hlt := RecordSearch.no_level24_of_reject h2 (a n) hpos h
    change countAt (a n) < 24 at hlt
    omega
  apply (eq_iff_exact n).mpr
  by_contra! h
  have hOvershoot : n+1 ≤ countAt (a n) := by omega
  obtain ⟨r,hr,hrsmall,S,hcard,hprime,hprod⟩ :=
    h3 n (a n) hn24 hu hOvershoot (record_modulus_gap n)
  have h := least_le hr (count_ge_of_prod_dvd hr S hprime hcard hprod)
  omega


end OMA.R_oeis_a059958_R1_H2_R1
