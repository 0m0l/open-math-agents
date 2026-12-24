import OMAReductions.R_oeis_a380415_R1

/-!
# Synchronization of the first 400 nested totients

For OEIS A380415, @mradon1337 supplied the statement. @Cryptokraken974
formulated the finite synchronization step, computed the reachable images,
and verified the outer 374 maps on the 872 intermediate values in that calculation.

Here every seed at most 2,000,000 is covered by an interval certificate.
At each layer the proof checks its upper boundary and a short list of additional
even states. Below the boundary, the estimate φ(n) ≤ n suffices. If p divides
n, the sharper estimate φ(n) ≤ n − n/p often puts the next state directly
inside a previously certified interval. All other transitions use the exact
totient. This proves H2 of the first reduction.
-/

/-!
# Bounded totient computation for the OEIS A380415 finite entrance check

A gcd with a primorial avoids trial division of a large prime. For a composite
number within the bound, that gcd contains a prime divisor. The exact totient
recursion then removes one prime factor at a time.
-/

namespace A380415Totient

/-- Product of every prime at most 1500. The proof needs only divisibility. -/
def wheel : ℕ := 100011775713705647342085876224360975961797385167350897112376838062839491706403647724797055114806863470526629265119013875729405872094348125336381177862315327337756031471587052331292418383036726372482033490351693487501409230172344128596112472095563271632363268545398961225854310999688208619313591547489806687667965084046501989049434026219938309572724551027466561881176834038780124568086124532342939117388224911695272555071630768591659766497862348377588582570253697963217670223561610427535259257647559986077636129283752115320063847932948216884266137873300503611682909412640192452523004992140524801473407384694287272469624328179700053211530

/-- Each eligible small prime is represented in the wheel. -/
theorem wheel_spec (p : ℕ) (hp : p.Prime) (h : p ≤ 1500) : p ∣ wheel := by
  have cert : Nat.factorial 1500 ∣ wheel^1500 := by decide +kernel
  exact hp.dvd_of_dvd_pow ((Nat.dvd_factorial hp.pos h).trans cert)

/-- If there is no small prime divisor the input is prime. -/
theorem prime_if_coprime {n : ℕ} (hn : 2 ≤ n) (hcap : n ≤ 2250000)
    (hg : n.gcd wheel = 1) : n.Prime := by
  by_contra h
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) h
  have hsmall : n.minFac ≤ 1500 := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul hh hh]
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hv := Nat.dvd_gcd (Nat.minFac_dvd n) (wheel_spec n.minFac hp hsmall)
  rw [hg,Nat.dvd_one] at hv
  exact hp.ne_one hv

inductive FactorTree where
  | leaf (p : ℕ)
  | node (leftProduct : ℕ) (left right : FactorTree)

def FactorTree.product : FactorTree → ℕ
  | .leaf p => p
  | .node _ l r => l.product * r.product

/-- Bounded compositeness check for the prime leaves. A composite at most
1500 has a prime divisor at most 38. -/
def leafPrime (p : ℕ) : Bool := decide (2 ≤ p) && decide (p ≤ 1500) &&
  (List.range 39).all fun i => decide (i < 2 ∨ p < i*i ∨ p%i ≠ 0)

theorem leafPrime_spec {p : ℕ} (hv : leafPrime p = true) : p.Prime := by
  obtain ⟨⟨hlo,hhi⟩,hall⟩ := by
    simpa only [leafPrime,Bool.and_eq_true,decide_eq_true_eq] using hv
  by_contra h
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) h
  have hp := Nat.minFac_prime (by omega : p ≠ 1)
  have hsmall : p.minFac < 39 := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul hh hh]
  have he := List.all_eq_true.mp hall p.minFac (List.mem_range.mpr hsmall)
  have hb := of_decide_eq_true he
  rcases hb with ht | ht | ht
  · exact (Nat.not_lt_of_ge hp.two_le) ht
  · nlinarith
  · exact ht (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

def FactorTree.valid : FactorTree → Bool
  | .leaf p => leafPrime p
  | .node w l r => (w == l.product) && l.valid && r.valid

def FactorTree.pick (n : ℕ) : FactorTree → ℕ
  | .leaf p => p
  | .node w l r => if n.gcd w = 1 then r.pick n else l.pick n

theorem FactorTree.spec (t : FactorTree) (hv : t.valid = true) (n : ℕ)
    (h : ¬n.Coprime t.product) : (t.pick n).Prime ∧ t.pick n ∣ n := by
  induction t with
  | leaf p =>
    have hp : p.Prime := leafPrime_spec hv
    refine ⟨hp, ?_⟩
    change p ∣ n
    by_contra hn
    exact h ((hp.coprime_iff_not_dvd.mpr hn).symm)
  | node w l r il ir =>
    obtain ⟨⟨hw,hl⟩,hr⟩ := by simpa [FactorTree.valid] using hv
    subst w
    simp only [FactorTree.pick]
    split
    · rename_i hg
      apply ir hr
      intro hh
      exact h (Nat.Coprime.mul_right hg hh)
    · rename_i hg
      exact il hl hg

def factors : FactorTree := (.node 2 (.leaf 2) (.node 3 (.leaf 3) (.node 5 (.leaf 5) (.node 7 (.leaf 7) (.node 11 (.leaf 11) (.node 13 (.leaf 13) (.node 1959495064545277784551191217808283449485456304050987457357802067099138158641899186386594010595929425182680409142947561201968434359233072674536242338368129852014635110213989036867076084412725159894499827837755337513012233361251353706178458271053491920071160171226427544628648270977 (.node 2033863785079360509466498281351909928416788008266346036918597954539152999456551564008751220939279508042696680357407917034007 (.node 7503148018375996581048625915051348696326512266478739397 (.node 1356299720254712758928449 (.node 435656388001 (.node 215441 (.node 323 (.node 17 (.leaf 17) (.leaf 19)) (.node 23 (.leaf 23) (.leaf 29))) (.node 1147 (.node 31 (.leaf 31) (.leaf 37)) (.node 41 (.leaf 41) (.leaf 43)))) (.node 8965109 (.node 2491 (.node 47 (.leaf 47) (.leaf 53)) (.node 59 (.leaf 59) (.leaf 61))) (.node 4757 (.node 67 (.leaf 67) (.leaf 71)) (.leaf 73)))) (.node 6868087171373809 (.node 56606581 (.node 6557 (.node 79 (.leaf 79) (.leaf 83)) (.node 89 (.leaf 89) (.leaf 97))) (.node 10403 (.node 101 (.leaf 101) (.leaf 103)) (.node 107 (.leaf 107) (.leaf 109)))) (.node 257557397 (.node 14351 (.node 113 (.leaf 113) (.leaf 127)) (.node 131 (.leaf 131) (.leaf 137))) (.node 20711 (.node 139 (.leaf 139) (.leaf 149)) (.leaf 151))))) (.node 19728587605301709733549754062513997 (.node 883023198139052797 (.node 739349581 (.node 25591 (.node 157 (.leaf 157) (.leaf 163)) (.node 167 (.leaf 167) (.leaf 173))) (.node 32399 (.node 179 (.leaf 179) (.leaf 181)) (.node 191 (.leaf 191) (.leaf 193)))) (.node 1844618759 (.node 39203 (.node 197 (.leaf 197) (.leaf 199)) (.node 211 (.leaf 211) (.leaf 223))) (.node 51983 (.node 227 (.leaf 227) (.leaf 229)) (.leaf 233)))) (.node 71235931512604841 (.node 3715538693 (.node 57599 (.node 239 (.leaf 239) (.leaf 241)) (.node 251 (.leaf 251) (.leaf 257))) (.node 70747 (.node 263 (.leaf 263) (.leaf 269)) (.leaf 271))) (.node 6454166203 (.node 77837 (.node 277 (.leaf 277) (.leaf 281)) (.node 283 (.leaf 283) (.leaf 293))) (.node 95477 (.node 307 (.leaf 307) (.leaf 311)) (.leaf 313)))))) (.node 4096365670381582688020734939434460236742314045600205465031170195248453816591 (.node 273125268525306546105310655683538775641 (.node 199162365948284954473 (.node 12270058453 (.node 104927 (.node 317 (.leaf 317) (.leaf 331)) (.node 337 (.leaf 337) (.leaf 347))) (.node 123197 (.node 349 (.leaf 349) (.leaf 353)) (.node 359 (.leaf 359) (.leaf 367)))) (.node 21061845229 (.node 141367 (.node 373 (.leaf 373) (.leaf 379)) (.node 383 (.leaf 383) (.leaf 389))) (.node 159197 (.node 397 (.leaf 397) (.leaf 401)) (.leaf 409)))) (.node 2874589750762769821 (.node 32920110577 (.node 176399 (.node 419 (.leaf 419) (.leaf 421)) (.node 431 (.leaf 431) (.leaf 433))) (.node 194477 (.node 439 (.leaf 439) (.leaf 443)) (.leaf 449))) (.node 45552791617 (.node 210677 (.node 457 (.leaf 457) (.leaf 461)) (.node 463 (.leaf 463) (.leaf 467))) (.node 233273 (.node 479 (.leaf 479) (.leaf 487)) (.leaf 491))))) (.node 126275097189525882206030036536293709597541 (.node 5738065637252318169601 (.node 66561643433 (.node 250997 (.node 499 (.leaf 499) (.leaf 503)) (.node 509 (.leaf 509) (.leaf 521))) (.node 282943 (.node 523 (.leaf 523) (.leaf 541)) (.node 547 (.leaf 547) (.leaf 557)))) (.node 105543765049 (.node 320347 (.node 563 (.leaf 563) (.leaf 569)) (.node 571 (.leaf 571) (.leaf 577))) (.node 348091 (.node 587 (.leaf 587) (.leaf 593)) (.leaf 599)))) (.node 34545130640773271503 (.node 137977668347 (.node 364807 (.node 601 (.leaf 601) (.leaf 607)) (.node 613 (.leaf 613) (.leaf 617))) (.node 390589 (.node 619 (.leaf 619) (.leaf 631)) (.leaf 641))) (.node 179025068867 (.node 416021 (.node 643 (.leaf 643) (.leaf 647)) (.node 653 (.leaf 653) (.leaf 659))) (.node 444853 (.node 661 (.leaf 661) (.leaf 673)) (.leaf 677))))))) (.node 566045908547194399394970518314441714703323305145197153734313727140457742634694986921174979487642720977536714690036597471752295136540391892303120747809274951351488163690181 (.node 849897548423750173606719153416893036287651645823424226583778345240666303217187162861 (.node 9987678902134562866475713575262434179878933 (.node 66416306232193514779487 (.node 234564888577 (.node 471953 (.node 683 (.leaf 683) (.leaf 691)) (.node 701 (.leaf 701) (.leaf 709))) (.node 522713 (.node 719 (.leaf 719) (.leaf 727)) (.node 733 (.leaf 733) (.leaf 739)))) (.node 321446933461 (.node 557993 (.node 743 (.leaf 743) (.leaf 751)) (.node 757 (.leaf 757) (.leaf 761))) (.node 594437 (.node 769 (.leaf 769) (.leaf 773)) (.leaf 787)))) (.node 242231561985620694667 (.node 429309851363 (.node 644773 (.node 797 (.leaf 797) (.leaf 809)) (.node 811 (.leaf 811) (.leaf 821))) (.node 680621 (.node 823 (.leaf 823) (.leaf 827)) (.leaf 829))) (.node 526847565721 (.node 715667 (.node 839 (.leaf 839) (.leaf 853)) (.node 857 (.leaf 857) (.leaf 859))) (.node 756851 (.node 863 (.leaf 863) (.leaf 877)) (.leaf 881))))) (.node 392898840189383685113322550295757617697302333 (.node 487158659916314400757339 (.node 647157498217 (.node 783221 (.node 883 (.leaf 883) (.leaf 887)) (.node 907 (.leaf 907) (.leaf 911))) (.node 853751 (.node 919 (.leaf 919) (.leaf 929)) (.node 937 (.leaf 937) (.leaf 941)))) (.node 847400241887 (.node 902491 (.node 947 (.leaf 947) (.leaf 953)) (.node 967 (.leaf 967) (.leaf 971))) (.node 960391 (.node 977 (.leaf 977) (.leaf 983)) (.leaf 991)))) (.node 1129157914163284700873 (.node 1038412611331 (.node 1005973 (.node 997 (.leaf 997) (.leaf 1009)) (.node 1013 (.leaf 1013) (.leaf 1019))) (.node 1052651 (.node 1021 (.leaf 1021) (.leaf 1031)) (.leaf 1033))) (.node 1215371745121 (.node 1089911 (.node 1039 (.leaf 1039) (.leaf 1049)) (.node 1051 (.leaf 1051) (.leaf 1061))) (.node 1136347 (.node 1063 (.leaf 1063) (.leaf 1069)) (.leaf 1087)))))) (.node 152413584192371195210840070218925136443185469599519589301146100393478722569465401552849143 (.node 6849640383426896536413818456889250722298663667 (.node 2266133390618053478472883 (.node 1442869497833 (.node 1192463 (.node 1091 (.leaf 1091) (.leaf 1093)) (.node 1097 (.leaf 1097) (.leaf 1103))) (.node 1238753 (.node 1109 (.leaf 1109) (.leaf 1117)) (.node 1123 (.leaf 1123) (.leaf 1129)))) (.node 1807345743919 (.node 1327103 (.node 1151 (.leaf 1151) (.leaf 1153)) (.node 1163 (.leaf 1163) (.leaf 1171))) (.node 1401847 (.node 1181 (.leaf 1181) (.leaf 1187)) (.leaf 1193)))) (.node 4057891951357651194629 (.node 2168307357883 (.node 1456813 (.node 1201 (.leaf 1201) (.leaf 1213)) (.node 1217 (.leaf 1217) (.leaf 1223))) (.node 1512899 (.node 1229 (.leaf 1229) (.leaf 1231)) (.leaf 1237))) (.node 2568322817953 (.node 1572491 (.node 1249 (.leaf 1249) (.leaf 1259)) (.node 1277 (.leaf 1277) (.leaf 1279))) (.node 1653787 (.node 1283 (.leaf 1283) (.leaf 1289)) (.leaf 1291))))) (.node 93821905334767049151083700589894492799754269341 (.node 9043029282962417010113761 (.node 2873672526337 (.node 1687397 (.node 1297 (.leaf 1297) (.leaf 1301)) (.node 1303 (.leaf 1303) (.leaf 1307))) (.node 1742399 (.node 1319 (.leaf 1319) (.leaf 1321)) (.node 1327 (.leaf 1327) (.leaf 1361)))) (.node 3626189072929 (.node 1876891 (.node 1367 (.leaf 1367) (.leaf 1373)) (.node 1381 (.leaf 1381) (.leaf 1399))) (.node 2005007 (.node 1409 (.leaf 1409) (.leaf 1423)) (.leaf 1427)))) (.node 13115838574469629840337 (.node 4263907201381 (.node 2047757 (.node 1429 (.leaf 1429) (.leaf 1433)) (.node 1439 (.leaf 1439) (.leaf 1447))) (.node 2108303 (.node 1451 (.leaf 1451) (.leaf 1453)) (.leaf 1459))) (.node 4804186414771 (.node 2178551 (.node 1471 (.leaf 1471) (.leaf 1481)) (.node 1483 (.leaf 1483) (.leaf 1487))) (.node 2223077 (.node 1489 (.leaf 1489) (.leaf 1493)) (.leaf 1499))))))))))))))

set_option maxRecDepth 4096 in
theorem factors_ok : factors.valid = true ∧ factors.product = wheel := by decide +kernel

def runWith (tree : FactorTree) : ℕ → ℕ → ℕ
  | 0,n => n
  | _+1,0 => 0
  | _+1,1 => 1
  | f+1,n+2 =>
    match (n+2).gcd wheel with
    | 0 => 0
    | 1 => n+1
    | g+2 =>
      match tree.pick (g+2) with
      | 0 => 0
      | p+1 =>
        let m := (n+2)/(p+1)
        (if m%(p+1) = 0 then p+1 else p) * runWith tree f m

theorem runWith_correct (tree : FactorTree)
    (hv : tree.valid = true ∧ tree.product = wheel) (fuel n : ℕ) (hcap : n ≤ 2250000) (hsize : n < 2^fuel) :
    runWith tree fuel n = n.totient := by
  induction fuel generalizing n with
  | zero => have : n=0 := by simpa using hsize
            simp [this,runWith]
  | succ f ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n+2 =>
      rw [runWith]
      generalize hg : (n+2).gcd wheel = g
      match g with
      | 0 => exact (Nat.gcd_pos_of_pos_left wheel (by omega : 0<n+2)).ne' hg |>.elim
      | 1 => exact (Nat.totient_prime (prime_if_coprime (by omega) hcap hg)).symm
      | g+2 =>
        have hgw : g+2 ∣ wheel := hg ▸ Nat.gcd_dvd_right (n+2) wheel
        have hgn : g+2 ∣ n+2 := hg ▸ Nat.gcd_dvd_left (n+2) wheel
        have hcross : ¬(g+2).Coprime tree.product := by
          rw [hv.2,Nat.Coprime,Nat.gcd_eq_left hgw]
          omega
        obtain ⟨hp,hd⟩ := tree.spec hv.1 (g+2) hcross
        generalize he : tree.pick (g+2) = p at hp hd ⊢
        cases p with
        | zero => exact hp.ne_zero rfl |>.elim
        | succ p =>
          set m := (n+2)/(p+1)
          have hmul : m*(p+1) = n+2 := Nat.div_mul_cancel (hd.trans hgn)
          have hsz : m < 2^f := by
            apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
            exact (show n+2 < 2^f*2 by simpa [pow_succ] using hsize).trans_le
              (Nat.mul_le_mul_left _ hp.two_le)
          change (match tree.pick (g+2) with
            | 0 => 0
            | p+1 => (if ((n+2)/(p+1))%(p+1) = 0 then p+1 else p)*runWith tree f ((n+2)/(p+1))) = _
          rw [he]
          change (if m%(p+1) = 0 then p+1 else p)*runWith tree f m = _
          rw [ih m ((Nat.div_le_self ..).trans hcap) hsz]
          conv_rhs => rw [← hmul,Nat.mul_comm]
          split_ifs with hh
          · exact (Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero hh)).symm
          · exact (Nat.totient_mul_of_prime_of_not_dvd hp (fun hd => hh (Nat.mod_eq_zero_of_dvd hd))).symm

def quick : ℕ → ℕ → ℕ := runWith factors

theorem quick_correct (fuel n : ℕ) (hcap : n ≤ 2250000) (hsize : n < 2^fuel) :
    quick fuel n = n.totient := runWith_correct factors factors_ok fuel n hcap hsize

end A380415Totient

/-! Finite checks for the 400-level totient fold of OEIS A380415. -/

namespace TotientSync

def maps (lo : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | d+1, v => maps lo d ((2*(lo+d)+1+v).totient)

theorem maps_eq_fold (d v : ℕ) :
    maps 0 d v = (List.range d).foldr (fun i w : ℕ => (2*i+1+w).totient) v := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih => simp [maps, List.range_succ, ih]

/-- Check a power-of-two interval, split into equal halves. -/
def every (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, l => f l
  | k+1, l => every f k l && every f k (l+2^k)

theorem every_spec {f : ℕ → Bool} (k l i : ℕ) (h : every f k l = true)
    (hl : l ≤ i) (hi : i < l+2^k) : f i = true := by
  induction k generalizing l with
  | zero =>
    simp only [pow_zero] at hi
    have eq : i=l := by omega
    subst i
    exact h
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.1 h
    rw [pow_succ] at hi
    by_cases hlt : i < l+2^k
    · exact ih l h₁ hl hlt
    · exact ih (l+2^k) h₂ (by omega) (by omega)

set_option maxRecDepth 10000 in
/-- All first images are even and bounded by the input, independently of the first totient. -/
theorem seeds (tail : ∀ x ≤ 1000399, maps 0 399 (2*x) = 20) :
    OMA.R_oeis_a380415_R1.H2 := by
  intro v hv
  rw [← maps_eq_fold]
  rw [show (400:ℕ) = 399+1 by decide, maps]
  change maps 0 399 (799+v).totient = 20
  obtain ⟨x,hx⟩ := Nat.totient_even (n := 799+v) (by omega)
  have hb := Nat.totient_le (799+v)
  rw [hx] at hb ⊢
  have hv' : x ≤ 1000399 := by omega
  simpa only [two_mul] using tail x hv'

end TotientSync

namespace TotientSync

private theorem totient_drop {n p : ℕ} (hp : 1 < p) (hd : p ∣ n) :
    n.totient ≤ n - n/p := by
  classical
  obtain ⟨a,rfl⟩ := hd
  have mulpos : 0 < p := by omega
  rw [Nat.mul_div_cancel_left _ mulpos, Nat.totient_eq_card_coprime]
  let A := (Finset.range (p*a)).filter (fun j => (p*a).Coprime j)
  let B := (Finset.range a).image (fun j => p*j)
  have count : B.card = a := by
    change (Finset.image _ _).card = _
    rw [Finset.card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left mulpos e), Finset.card_range]
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v hv hb
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    have hcop : (p*a).Coprime (p*j) := (Finset.mem_filter.mp hv).2
    have hdiv := Nat.dvd_gcd (Nat.dvd_mul_right p a) (Nat.dvd_mul_right p j)
    rw [hcop.gcd_eq_one] at hdiv
    have := Nat.eq_one_of_dvd_one hdiv
    omega
  have sub : A ∪ B ⊆ Finset.range (p*a) := by
    intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) mulpos)
  have h := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, count, Finset.card_range] at h
  change A.card ≤ _
  omega

/-- A known divisor can certify entry into a lower interval without a full totient evaluation. -/
def cheap (n bound : ℕ) : Bool :=
  n/2 < bound || ([3,5,7,11,13,17,19,23,29,31] : List ℕ).any
    (fun p => n%p == 0 && (n-n/p)/2 < bound)

theorem cheap_sound {n bound : ℕ} (h : cheap n bound = true) : n.totient/2 < bound := by
  rcases Bool.or_eq_true_iff.mp h with u|u
  · have b : n/2 < bound := of_decide_eq_true u
    exact (Nat.div_le_div_right (Nat.totient_le n)).trans_lt b
  · obtain ⟨p,hp,ht⟩ := List.any_eq_true.mp u
    obtain ⟨hd,hs⟩ := Bool.and_eq_true_iff.mp ht
    have hp' : 1 < p := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      omega
    have drop := totient_drop hp' (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd))
    exact (Nat.div_le_div_right drop).trans_lt (of_decide_eq_true hs)

def walk (phi cap : ℕ → ℕ) (saved : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0,x => 2*x == 20
  | 1,x => phi (1+2*x) == 20
  | i+2,x =>
    let n := 2*(i+1)+1+2*x
    let bound := cap (i+1)
    if cheap n bound then true else
    let y := phi n / 2
    y < bound || saved (i+1) y || walk phi cap saved (i+1) y

theorem walk_sound (phi cap : ℕ → ℕ) (saved : ℕ → ℕ → Bool)
    (hphi : ∀ n, phi n = n.totient) (k x : ℕ)
    (known : ∀ i < k, ∀ y, y < cap i ∨ saved i y = true → maps 0 i (2*y) = 20)
    (h : walk phi cap saved k x = true) : maps 0 k (2*x) = 20 := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    rcases k with _|k
    · exact beq_iff_eq.mp h
    rcases k with _|i
    · simpa only [maps, Nat.zero_add, Nat.mul_zero, hphi] using (beq_iff_eq.mp h : phi (1+2*x) = 20)
    let n := 2*(i+1)+1+2*x
    let y := phi n / 2
    have he : n.totient = 2*y := by
      have e := Nat.totient_even (n := n) (by dsimp [n]; omega)
      obtain ⟨z,hz⟩ := e
      dsimp [y]
      rw [hphi,hz]
      omega
    rw [maps, Nat.zero_add]
    change maps 0 (i+1) n.totient = 20
    rw [he]
    by_cases hc : cheap n (cap (i+1)) = true
    · apply known (i+1) (by omega) y (Or.inl ?_)
      simpa only [y,hphi] using cheap_sound hc
    · change (if cheap n (cap (i+1)) then true else (decide (y < cap (i+1)) || saved (i+1) y || walk phi cap saved (i+1) y)) = true at h
      rw [if_neg hc] at h
      rcases Bool.or_eq_true_iff.mp h with stop|tail
      · rcases Bool.or_eq_true_iff.mp stop with low|saved'
        · exact known _ (by omega) _ (Or.inl (of_decide_eq_true low))
        · exact known _ (by omega) _ (Or.inr saved')
      · exact ih (i+1) (by omega) y (fun j hj => known j (by omega)) tail

end TotientSync

namespace TotientSync

inductive Leaf where
  | e
  | s (value : ℕ)
  | n (value : ℕ) (left right : Leaf)

def Leaf.has (x : ℕ) : Leaf → Bool
  | .e => false
  | .s a => x == a
  | .n a l r => if x < a then l.has x else if x = a then true else r.has x

def Leaf.check (f : ℕ → Bool) : Leaf → Bool
  | .e => true
  | .s a => f a
  | .n a l r => f a && l.check f && r.check f

theorem Leaf.sound {f : ℕ → Bool} {x : ℕ} (t : Leaf)
    (h : t.check f = true) (hx : t.has x = true) : f x = true := by
  induction t with
  | e => simp [Leaf.has] at hx
  | s a =>
    have : x = a := beq_iff_eq.mp hx
    subst x
    exact h
  | n a l r il ir =>
    obtain ⟨h',hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ha,hl⟩ := Bool.and_eq_true_iff.mp h'
    simp only [Leaf.has] at hx
    split at hx
    · exact il hl hx
    · split at hx
      · rename_i he; exact he ▸ ha
      · exact ir hr hx

def start (cap : ℕ → ℕ) (k : ℕ) : ℕ :=
  if 1 < k then cap (k-1) - (k-1) else 0

def row (phi cap : ℕ → ℕ) (tree : ℕ → Leaf) (k : ℕ) : Bool :=
  let lo := start cap k
  let hi := cap k
  let test := walk phi cap (fun j y => (tree j).has y) k
  (tree k).check test &&
    (lo ≥ hi || every (fun x => x ≥ hi || test x) (Nat.clog 2 (hi-lo)) lo)

theorem row_sound (phi cap : ℕ → ℕ) (tree : ℕ → Leaf) (hphi : ∀ n, phi n = n.totient)
    (bound : ℕ) (checked : ∀ k ≤ bound, row phi cap tree k = true) :
    ∀ k ≤ bound, ∀ x, x < cap k ∨ (tree k).has x = true → maps 0 k (2*x) = 20 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk x hx
    have prev : ∀ j < k, ∀ y, y < cap j ∨ (tree j).has y = true → maps 0 j (2*y) = 20 :=
      fun j hj => ih j hj (by omega)
    obtain ⟨hsaved,hprefix⟩ := Bool.and_eq_true_iff.mp (checked k hk)
    rcases hx with hx|hx
    · by_cases free : x < start cap k
      · rcases k with _|k
        · simp [start] at free
        rcases k with _|j
        · simp [start] at free
        have hb : x < cap (j+1) - (j+1) := by simpa [start] using free
        let n := 2*(j+1)+1+2*x
        obtain ⟨y,hy⟩ := Nat.totient_even (n := n) (by dsimp [n]; omega)
        have hbound := Nat.totient_le n
        rw [hy] at hbound
        have low : y < cap (j+1) := by dsimp [n] at hbound; omega
        rw [maps, Nat.zero_add]
        change maps 0 (j+1) n.totient = 20
        rw [hy, ← two_mul]
        exact prev (j+1) (by omega) y (Or.inl low)
      · apply walk_sound phi cap (fun j y => (tree j).has y) hphi k x prev
        rcases Bool.or_eq_true_iff.mp hprefix with done|block
        · have h' : start cap k ≥ cap k := of_decide_eq_true done
          omega
        have below := Nat.le_pow_clog (by decide : 1 < 2) (cap k - start cap k)
        have test := every_spec _ (start cap k) x block (by omega) (by omega)
        rcases Bool.or_eq_true_iff.mp test with skipped|ok
        · have h' : x ≥ cap k := of_decide_eq_true skipped
          omega
        · exact ok
    · apply walk_sound phi cap (fun j y => (tree j).has y) hphi k x prev
      exact (tree k).sound hsaved hx

end TotientSync

namespace TotientSync

def caps (k : ℕ) : ℕ := (0x7a1e83b8609d00e8e20a76e10d359339a1186cadf862a372ff09574a38b4f5357d65aa9e114aafca04b84da99259bb5233d28ce25441d120e980fe4bc7ab9d3b30e1c8770dbdb869d1d32e4f987584bbec85a2a72b39594b3c09e7ea4bc3b242e0914220839203e9d81dc300e20a86b26832b7e17f848b4f5451b022812e0f62487ab103caec1c1e509cdd84a994221d60ff1c05c9e82b26c138c20859902cf90146980974403c4c0157b80a7a00566a0001b00018000018000660000c000900006a4000140000100031000078002880001f000000001e40000a000200000a8000100000000004000000000580001000002000000000840000000004000108000000000e00000000028000080000000001000000000000000a000020000380000000002000020000000000000000000040000000000c00000000000000600000c00012000080000100000400006000070000600001000000000000000080000800002000050000180002800004000050000600000400002000050000c000000000120002a000008001780001800001000000000140000600000000050000300008200002000010000080000200004000018000240005800006000008000580000a00001000008000040000e0000000001800004000040000d0000000001400006000040000080001c000020002b0000100000800002000060000200001400034000000000b00000c00008000000000000000c00014000030000080000000002000050000000000c000000001200001000008000080001100000800000000040000f0000380004800000000190000080000c00016000130000100000000002000210000180001c00032000060000080001c0001c0000d0000000001c0000a000000000280001400002000020000000001000002000000000000000400006000010000280000400000000060000280001000004000000000000000c00006000040000280000000000000000000080001000000000000000080001c0000200000000000000040000600003000018000000000200000000000000040000000004000000000000000a0000000000000004000000000500001000038000020000000000000000000000000400000000000000020000b0000180001000000000000000000000000006000000000180000000000000000000000000c0000e000030000000000800002000010000000000c00000000000000100000800000000000000000000400000000000000000000400002000000000000000400000000000000080000000000000000000080000000000000000000000000000000000000000000000000002000000000000000000000000000000080000000000000000000000000000000000000000080000000002000000000080000000000000000000000000c0000000000000000000000000000000000000000000000000000 >>> (21*k)) % 2097152


def leaves8 : Leaf := (Leaf.n 14 (Leaf.s 12) (Leaf.s 44))


def leaves16 : Leaf := (Leaf.n 51 (Leaf.s 10) (Leaf.s 66))


def leaves24 : Leaf := (Leaf.n 104 (Leaf.s 75) (Leaf.s 243))


def leaves32 : Leaf := (Leaf.n 120 (Leaf.s 24) (Leaf.s 156))


def leaves40 : Leaf := (Leaf.n 120 (Leaf.n 106 (Leaf.s 40) Leaf.e) (Leaf.n 140 (Leaf.s 130) Leaf.e))


def leaves48 : Leaf := (Leaf.n 176 (Leaf.n 130 (Leaf.s 78) (Leaf.s 156)) (Leaf.n 336 (Leaf.s 253) (Leaf.s 464)))


def leaves56 : Leaf := (Leaf.n 296 (Leaf.n 160 (Leaf.n 130 (Leaf.s 66) Leaf.e) (Leaf.n 216 (Leaf.s 210) Leaf.e)) (Leaf.n 336 (Leaf.n 330 (Leaf.s 329) Leaf.e) (Leaf.s 352)))


def leaves64 : Leaf := (Leaf.n 252 (Leaf.n 160 (Leaf.n 106 (Leaf.n 78 (Leaf.s 66) Leaf.e) (Leaf.n 130 (Leaf.s 108) Leaf.e)) (Leaf.n 192 (Leaf.n 180 (Leaf.s 168) Leaf.e) (Leaf.n 232 (Leaf.s 210) Leaf.e))) (Leaf.n 393 (Leaf.n 345 (Leaf.n 324 (Leaf.s 309) Leaf.e) (Leaf.n 363 (Leaf.s 346) Leaf.e)) (Leaf.n 483 (Leaf.n 432 (Leaf.s 396) Leaf.e) (Leaf.n 645 (Leaf.s 486) Leaf.e))))


def leaves72 : Leaf := (Leaf.n 264 (Leaf.n 78 (Leaf.n 60 (Leaf.n 48 (Leaf.s 42) (Leaf.s 56)) (Leaf.n 75 (Leaf.s 74) Leaf.e)) (Leaf.n 198 (Leaf.n 116 (Leaf.s 114) (Leaf.s 146)) (Leaf.n 252 (Leaf.s 228) Leaf.e))) (Leaf.n 375 (Leaf.n 306 (Leaf.n 290 (Leaf.s 288) (Leaf.s 296)) (Leaf.n 350 (Leaf.s 336) Leaf.e)) (Leaf.n 552 (Leaf.n 440 (Leaf.s 378) (Leaf.s 525)) (Leaf.n 615 (Leaf.s 560) Leaf.e))))


def leaves80 : Leaf := (Leaf.n 398 (Leaf.n 216 (Leaf.n 81 (Leaf.n 66 (Leaf.s 40) Leaf.e) (Leaf.n 200 (Leaf.s 184) Leaf.e)) (Leaf.n 324 (Leaf.n 320 (Leaf.s 278) Leaf.e) (Leaf.n 396 (Leaf.s 341) Leaf.e))) (Leaf.n 534 (Leaf.n 460 (Leaf.n 444 (Leaf.s 440) Leaf.e) (Leaf.n 492 (Leaf.s 464) Leaf.e)) (Leaf.n 740 (Leaf.n 600 (Leaf.s 548) Leaf.e) (Leaf.n 864 (Leaf.s 780) Leaf.e))))


def leaves88 : Leaf := (Leaf.n 312 (Leaf.n 280 (Leaf.n 243 (Leaf.n 192 (Leaf.s 58) Leaf.e) (Leaf.s 260)) (Leaf.n 288 (Leaf.s 282) (Leaf.s 303))) (Leaf.n 548 (Leaf.n 540 (Leaf.n 378 (Leaf.s 336) Leaf.e) (Leaf.s 543)) (Leaf.n 648 (Leaf.s 576) (Leaf.s 828))))


def leaves96 : Leaf := (Leaf.n 216 (Leaf.n 171 (Leaf.n 136 (Leaf.n 108 (Leaf.s 96) (Leaf.s 120)) (Leaf.n 168 (Leaf.s 150) Leaf.e)) (Leaf.n 186 (Leaf.n 180 (Leaf.s 176) Leaf.e) (Leaf.n 200 (Leaf.s 194) Leaf.e))) (Leaf.n 576 (Leaf.n 336 (Leaf.n 264 (Leaf.s 228) (Leaf.s 306)) (Leaf.n 552 (Leaf.s 468) Leaf.e)) (Leaf.n 770 (Leaf.n 741 (Leaf.s 594) Leaf.e) (Leaf.n 848 (Leaf.s 831) Leaf.e))))


def leaves104 : Leaf := (Leaf.n 312 (Leaf.n 260 (Leaf.n 90 (Leaf.n 84 (Leaf.s 70) Leaf.e) (Leaf.s 105)) (Leaf.n 300 (Leaf.n 288 (Leaf.s 284) Leaf.e) (Leaf.s 306))) (Leaf.n 744 (Leaf.n 568 (Leaf.n 480 (Leaf.s 330) Leaf.e) (Leaf.s 676)) (Leaf.n 893 (Leaf.s 860) (Leaf.s 1070))))


def leaves112 : Leaf := (Leaf.n 336 (Leaf.n 264 (Leaf.n 216 (Leaf.n 162 (Leaf.s 60) Leaf.e) (Leaf.n 243 (Leaf.s 226) Leaf.e)) (Leaf.n 306 (Leaf.n 285 (Leaf.s 280) Leaf.e) (Leaf.s 330))) (Leaf.n 600 (Leaf.n 466 (Leaf.n 441 (Leaf.s 346) Leaf.e) (Leaf.n 585 (Leaf.s 540) Leaf.e)) (Leaf.n 873 (Leaf.n 792 (Leaf.s 702) Leaf.e) (Leaf.s 1166))))


def leaves120 : Leaf := (Leaf.n 468 (Leaf.n 230 (Leaf.n 180 (Leaf.n 120 (Leaf.s 108) (Leaf.s 162)) (Leaf.n 228 (Leaf.s 204) Leaf.e)) (Leaf.n 392 (Leaf.n 296 (Leaf.s 245) (Leaf.s 300)) (Leaf.n 466 (Leaf.s 440) Leaf.e))) (Leaf.n 650 (Leaf.n 600 (Leaf.n 525 (Leaf.s 522) (Leaf.s 534)) (Leaf.n 624 (Leaf.s 606) Leaf.e)) (Leaf.n 728 (Leaf.n 714 (Leaf.s 666) Leaf.e) (Leaf.n 894 (Leaf.s 876) Leaf.e))))


def leaves128 : Leaf := (Leaf.n 448 (Leaf.n 320 (Leaf.n 296 (Leaf.n 240 (Leaf.s 216) (Leaf.s 280)) (Leaf.n 312 (Leaf.s 308) Leaf.e)) (Leaf.n 378 (Leaf.n 338 (Leaf.s 330) (Leaf.s 360)) (Leaf.n 444 (Leaf.s 432) Leaf.e))) (Leaf.n 600 (Leaf.n 570 (Leaf.n 528 (Leaf.s 524) (Leaf.s 540)) (Leaf.n 596 (Leaf.s 576) Leaf.e)) (Leaf.n 743 (Leaf.n 704 (Leaf.s 612) (Leaf.s 720)) (Leaf.n 1064 (Leaf.s 840) Leaf.e))))


def leaves136 : Leaf := (Leaf.n 410 (Leaf.n 216 (Leaf.n 168 (Leaf.n 150 (Leaf.n 100 (Leaf.s 72) Leaf.e) (Leaf.s 160)) (Leaf.n 200 (Leaf.s 180) (Leaf.s 210))) (Leaf.n 345 (Leaf.n 330 (Leaf.n 280 (Leaf.s 234) Leaf.e) (Leaf.s 336)) (Leaf.n 396 (Leaf.s 378) (Leaf.s 408)))) (Leaf.n 741 (Leaf.n 570 (Leaf.n 490 (Leaf.n 488 (Leaf.s 414) Leaf.e) (Leaf.s 500)) (Leaf.n 618 (Leaf.s 576) (Leaf.s 651))) (Leaf.n 1071 (Leaf.n 956 (Leaf.s 891) (Leaf.s 980)) (Leaf.n 1191 (Leaf.s 1080) (Leaf.s 2024)))))


def leaves144 : Leaf := (Leaf.n 650 (Leaf.n 465 (Leaf.n 330 (Leaf.n 146 (Leaf.n 136 (Leaf.s 96) Leaf.e) (Leaf.s 216)) (Leaf.n 406 (Leaf.s 360) (Leaf.s 420))) (Leaf.n 576 (Leaf.n 522 (Leaf.n 498 (Leaf.s 466) Leaf.e) (Leaf.s 564)) (Leaf.n 600 (Leaf.s 584) (Leaf.s 624)))) (Leaf.n 1029 (Leaf.n 840 (Leaf.n 770 (Leaf.n 719 (Leaf.s 666) Leaf.e) (Leaf.s 792)) (Leaf.n 948 (Leaf.s 936) (Leaf.s 975))) (Leaf.n 1304 (Leaf.n 1170 (Leaf.s 1080) (Leaf.s 1196)) (Leaf.n 1653 (Leaf.s 1376) (Leaf.s 1826)))))


def leaves152 : Leaf := (Leaf.n 522 (Leaf.n 336 (Leaf.n 280 (Leaf.n 224 (Leaf.n 160 (Leaf.s 120) (Leaf.s 184)) (Leaf.n 276 (Leaf.s 254) Leaf.e)) (Leaf.n 306 (Leaf.n 288 (Leaf.s 282) Leaf.e) (Leaf.n 330 (Leaf.s 308) Leaf.e))) (Leaf.n 470 (Leaf.n 420 (Leaf.n 378 (Leaf.s 360) (Leaf.s 384)) (Leaf.n 456 (Leaf.s 432) Leaf.e)) (Leaf.n 506 (Leaf.n 480 (Leaf.s 476) Leaf.e) (Leaf.n 520 (Leaf.s 516) Leaf.e)))) (Leaf.n 768 (Leaf.n 612 (Leaf.n 580 (Leaf.n 570 (Leaf.s 552) (Leaf.s 576)) (Leaf.n 600 (Leaf.s 581) Leaf.e)) (Leaf.n 713 (Leaf.n 696 (Leaf.s 690) Leaf.e) (Leaf.n 732 (Leaf.s 714) Leaf.e))) (Leaf.n 1118 (Leaf.n 803 (Leaf.n 800 (Leaf.s 792) Leaf.e) (Leaf.n 935 (Leaf.s 810) Leaf.e)) (Leaf.n 1448 (Leaf.n 1271 (Leaf.s 1178) Leaf.e) (Leaf.n 1958 (Leaf.s 1512) Leaf.e)))))


def leaves160 : Leaf := (Leaf.n 440 (Leaf.n 178 (Leaf.n 144 (Leaf.n 112 (Leaf.n 106 (Leaf.s 88) (Leaf.s 108)) (Leaf.n 132 (Leaf.s 120) (Leaf.s 138))) (Leaf.n 165 (Leaf.n 150 (Leaf.s 147) (Leaf.s 160)) (Leaf.n 173 (Leaf.s 168) Leaf.e))) (Leaf.n 336 (Leaf.n 264 (Leaf.n 198 (Leaf.s 180) (Leaf.s 200)) (Leaf.n 312 (Leaf.s 306) (Leaf.s 324))) (Leaf.n 384 (Leaf.n 360 (Leaf.s 344) (Leaf.s 378)) (Leaf.n 418 (Leaf.s 400) Leaf.e)))) (Leaf.n 680 (Leaf.n 522 (Leaf.n 466 (Leaf.n 450 (Leaf.s 441) (Leaf.s 465)) (Leaf.n 490 (Leaf.s 468) (Leaf.s 502))) (Leaf.n 616 (Leaf.n 576 (Leaf.s 540) (Leaf.s 600)) (Leaf.n 656 (Leaf.s 651) Leaf.e))) (Leaf.n 804 (Leaf.n 740 (Leaf.n 714 (Leaf.s 711) (Leaf.s 735)) (Leaf.n 800 (Leaf.s 789) Leaf.e)) (Leaf.n 879 (Leaf.n 860 (Leaf.s 816) (Leaf.s 873)) (Leaf.n 1050 (Leaf.s 900) Leaf.e)))))


def leaves168 : Leaf := (Leaf.n 572 (Leaf.n 414 (Leaf.n 336 (Leaf.n 264 (Leaf.n 250 (Leaf.s 168) Leaf.e) (Leaf.n 312 (Leaf.s 306) Leaf.e)) (Leaf.n 384 (Leaf.n 378 (Leaf.s 346) Leaf.e) (Leaf.n 396 (Leaf.s 392) Leaf.e))) (Leaf.n 480 (Leaf.n 450 (Leaf.n 420 (Leaf.s 418) Leaf.e) (Leaf.n 468 (Leaf.s 465) Leaf.e)) (Leaf.n 524 (Leaf.n 506 (Leaf.s 504) Leaf.e) (Leaf.n 564 (Leaf.s 530) Leaf.e)))) (Leaf.n 704 (Leaf.n 648 (Leaf.n 618 (Leaf.n 594 (Leaf.s 576) Leaf.e) (Leaf.n 638 (Leaf.s 630) Leaf.e)) (Leaf.n 663 (Leaf.n 658 (Leaf.s 650) Leaf.e) (Leaf.n 683 (Leaf.s 666) Leaf.e))) (Leaf.n 936 (Leaf.n 834 (Leaf.n 830 (Leaf.s 744) Leaf.e) (Leaf.n 903 (Leaf.s 858) Leaf.e)) (Leaf.n 1040 (Leaf.n 980 (Leaf.s 966) Leaf.e) (Leaf.n 1140 (Leaf.s 1134) Leaf.e)))))


def leaves176 : Leaf := (Leaf.n 544 (Leaf.n 360 (Leaf.n 280 (Leaf.n 216 (Leaf.n 190 (Leaf.s 168) (Leaf.s 210)) (Leaf.n 234 (Leaf.s 220) (Leaf.s 276))) (Leaf.n 330 (Leaf.n 312 (Leaf.s 296) (Leaf.s 320)) (Leaf.n 359 (Leaf.s 336) Leaf.e))) (Leaf.n 464 (Leaf.n 408 (Leaf.n 396 (Leaf.s 384) (Leaf.s 400)) (Leaf.n 444 (Leaf.s 420) (Leaf.s 456))) (Leaf.n 528 (Leaf.n 506 (Leaf.s 490) (Leaf.s 522)) (Leaf.n 540 (Leaf.s 534) Leaf.e)))) (Leaf.n 810 (Leaf.n 600 (Leaf.n 554 (Leaf.n 551 (Leaf.s 546) (Leaf.s 552)) (Leaf.n 594 (Leaf.s 570) (Leaf.s 596))) (Leaf.n 714 (Leaf.n 660 (Leaf.s 644) (Leaf.s 690)) (Leaf.n 791 (Leaf.s 744) Leaf.e))) (Leaf.n 1000 (Leaf.n 905 (Leaf.n 860 (Leaf.s 840) (Leaf.s 876)) (Leaf.n 996 (Leaf.s 972) Leaf.e)) (Leaf.n 1166 (Leaf.n 1032 (Leaf.s 1008) (Leaf.s 1044)) (Leaf.n 1230 (Leaf.s 1175) Leaf.e)))))


def leaves184 : Leaf := (Leaf.n 616 (Leaf.n 378 (Leaf.n 282 (Leaf.n 186 (Leaf.n 120 (Leaf.s 100) (Leaf.s 156)) (Leaf.n 226 (Leaf.s 216) Leaf.e)) (Leaf.n 346 (Leaf.n 312 (Leaf.s 300) Leaf.e) (Leaf.n 372 (Leaf.s 360) Leaf.e))) (Leaf.n 540 (Leaf.n 420 (Leaf.n 396 (Leaf.s 384) (Leaf.s 400)) (Leaf.n 500 (Leaf.s 468) Leaf.e)) (Leaf.n 576 (Leaf.n 562 (Leaf.s 546) Leaf.e) (Leaf.n 612 (Leaf.s 586) Leaf.e)))) (Leaf.n 828 (Leaf.n 729 (Leaf.n 690 (Leaf.n 642 (Leaf.s 639) (Leaf.s 664)) (Leaf.n 720 (Leaf.s 696) Leaf.e)) (Leaf.n 756 (Leaf.n 738 (Leaf.s 735) Leaf.e) (Leaf.n 810 (Leaf.s 780) Leaf.e))) (Leaf.n 1148 (Leaf.n 956 (Leaf.n 954 (Leaf.s 840) Leaf.e) (Leaf.n 1080 (Leaf.s 1064) Leaf.e)) (Leaf.n 1836 (Leaf.n 1359 (Leaf.s 1332) Leaf.e) (Leaf.n 1980 (Leaf.s 1953) Leaf.e)))))


def leaves192 : Leaf := (Leaf.n 804 (Leaf.n 536 (Leaf.n 408 (Leaf.n 378 (Leaf.n 360 (Leaf.s 120) Leaf.e) (Leaf.n 400 (Leaf.s 392) Leaf.e)) (Leaf.n 504 (Leaf.n 468 (Leaf.s 464) Leaf.e) (Leaf.s 516))) (Leaf.n 728 (Leaf.n 624 (Leaf.n 584 (Leaf.s 576) Leaf.e) (Leaf.n 720 (Leaf.s 630) Leaf.e)) (Leaf.n 792 (Leaf.n 770 (Leaf.s 735) Leaf.e) (Leaf.s 800)))) (Leaf.n 1029 (Leaf.n 900 (Leaf.n 840 (Leaf.n 828 (Leaf.s 826) Leaf.e) (Leaf.n 880 (Leaf.s 864) Leaf.e)) (Leaf.n 984 (Leaf.n 936 (Leaf.s 915) Leaf.e) (Leaf.s 1008))) (Leaf.n 1335 (Leaf.n 1088 (Leaf.n 1068 (Leaf.s 1056) Leaf.e) (Leaf.s 1134)) (Leaf.n 1584 (Leaf.n 1484 (Leaf.s 1404) Leaf.e) (Leaf.s 1773)))))


def leaves200 : Leaf := (Leaf.n 648 (Leaf.n 488 (Leaf.n 360 (Leaf.n 306 (Leaf.n 200 (Leaf.n 180 (Leaf.s 108) Leaf.e) (Leaf.s 280)) (Leaf.n 336 (Leaf.s 308) (Leaf.s 344))) (Leaf.n 442 (Leaf.n 400 (Leaf.n 380 (Leaf.s 378) Leaf.e) (Leaf.s 440)) (Leaf.n 468 (Leaf.s 444) (Leaf.s 480)))) (Leaf.n 575 (Leaf.n 524 (Leaf.n 516 (Leaf.n 509 (Leaf.s 504) Leaf.e) (Leaf.s 522)) (Leaf.n 562 (Leaf.s 528) (Leaf.s 570))) (Leaf.n 611 (Leaf.n 586 (Leaf.s 576) (Leaf.s 606)) (Leaf.n 640 (Leaf.s 636) (Leaf.s 646))))) (Leaf.n 960 (Leaf.n 804 (Leaf.n 768 (Leaf.n 726 (Leaf.n 725 (Leaf.s 680) Leaf.e) (Leaf.s 761)) (Leaf.n 786 (Leaf.s 780) (Leaf.s 792))) (Leaf.n 880 (Leaf.n 860 (Leaf.n 858 (Leaf.s 840) Leaf.e) (Leaf.s 864)) (Leaf.n 944 (Leaf.s 906) (Leaf.s 956)))) (Leaf.n 1205 (Leaf.n 1049 (Leaf.n 1032 (Leaf.n 1031 (Leaf.s 1008) Leaf.e) (Leaf.s 1038)) (Leaf.n 1140 (Leaf.s 1050) (Leaf.s 1200))) (Leaf.n 1320 (Leaf.n 1224 (Leaf.s 1208) (Leaf.s 1248)) (Leaf.n 1758 (Leaf.s 1394) (Leaf.s 2442))))))


def leaves208 : Leaf := (Leaf.n 723 (Leaf.n 498 (Leaf.n 352 (Leaf.n 324 (Leaf.n 288 (Leaf.n 270 (Leaf.s 138) Leaf.e) (Leaf.s 312)) (Leaf.n 332 (Leaf.s 330) (Leaf.s 336))) (Leaf.n 420 (Leaf.n 378 (Leaf.s 360) (Leaf.s 396)) (Leaf.n 444 (Leaf.s 432) (Leaf.s 466)))) (Leaf.n 594 (Leaf.n 540 (Leaf.n 516 (Leaf.s 500) (Leaf.s 522)) (Leaf.n 564 (Leaf.s 546) (Leaf.s 570))) (Leaf.n 660 (Leaf.n 644 (Leaf.s 616) (Leaf.s 650)) (Leaf.n 690 (Leaf.s 680) (Leaf.s 720))))) (Leaf.n 1004 (Leaf.n 846 (Leaf.n 800 (Leaf.n 760 (Leaf.s 728) (Leaf.s 783)) (Leaf.n 816 (Leaf.s 810) (Leaf.s 840))) (Leaf.n 888 (Leaf.n 860 (Leaf.s 849) (Leaf.s 880)) (Leaf.n 936 (Leaf.s 930) (Leaf.s 970)))) (Leaf.n 1116 (Leaf.n 1044 (Leaf.n 1026 (Leaf.s 1018) (Leaf.s 1041)) (Leaf.n 1080 (Leaf.s 1056) (Leaf.s 1090))) (Leaf.n 1170 (Leaf.n 1124 (Leaf.s 1119) (Leaf.s 1143)) (Leaf.n 1484 (Leaf.s 1278) (Leaf.s 1518))))))


def leaves216 : Leaf := (Leaf.n 776 (Leaf.n 465 (Leaf.n 378 (Leaf.n 272 (Leaf.n 198 (Leaf.s 112) (Leaf.s 216)) (Leaf.n 360 (Leaf.s 300) Leaf.e)) (Leaf.n 414 (Leaf.n 410 (Leaf.s 396) Leaf.e) (Leaf.n 442 (Leaf.s 420) Leaf.e))) (Leaf.n 632 (Leaf.n 594 (Leaf.n 534 (Leaf.s 504) (Leaf.s 576)) (Leaf.n 630 (Leaf.s 624) Leaf.e)) (Leaf.n 672 (Leaf.n 650 (Leaf.s 648) Leaf.e) (Leaf.n 725 (Leaf.s 702) Leaf.e)))) (Leaf.n 1134 (Leaf.n 954 (Leaf.n 876 (Leaf.n 800 (Leaf.s 792) (Leaf.s 858)) (Leaf.n 894 (Leaf.s 880) Leaf.e)) (Leaf.n 1050 (Leaf.n 1016 (Leaf.s 996) Leaf.e) (Leaf.n 1068 (Leaf.s 1060) Leaf.e))) (Leaf.n 1280 (Leaf.n 1170 (Leaf.n 1160 (Leaf.s 1146) (Leaf.s 1169)) (Leaf.n 1188 (Leaf.s 1172) Leaf.e)) (Leaf.n 1911 (Leaf.n 1656 (Leaf.s 1458) Leaf.e) (Leaf.n 2499 (Leaf.s 2304) Leaf.e)))))


def leaves224 : Leaf := (Leaf.n 848 (Leaf.n 562 (Leaf.n 400 (Leaf.n 224 (Leaf.n 150 (Leaf.s 144) (Leaf.s 200)) (Leaf.n 230 (Leaf.s 228) (Leaf.s 282))) (Leaf.n 498 (Leaf.n 468 (Leaf.s 442) (Leaf.s 480)) (Leaf.n 548 (Leaf.s 540) (Leaf.s 552)))) (Leaf.n 700 (Leaf.n 644 (Leaf.n 600 (Leaf.s 594) (Leaf.s 605)) (Leaf.n 690 (Leaf.s 648) (Leaf.s 696))) (Leaf.n 786 (Leaf.n 743 (Leaf.s 720) (Leaf.s 756)) (Leaf.n 820 (Leaf.s 809) (Leaf.s 840))))) (Leaf.n 1106 (Leaf.n 944 (Leaf.n 928 (Leaf.n 864 (Leaf.s 854) (Leaf.s 900)) (Leaf.n 935 (Leaf.s 930) (Leaf.s 936))) (Leaf.n 1040 (Leaf.n 1008 (Leaf.s 952) (Leaf.s 1032)) (Leaf.n 1092 (Leaf.s 1050) (Leaf.s 1096)))) (Leaf.n 1349 (Leaf.n 1188 (Leaf.n 1146 (Leaf.s 1116) (Leaf.s 1176)) (Leaf.n 1260 (Leaf.s 1220) (Leaf.s 1265))) (Leaf.n 1568 (Leaf.n 1484 (Leaf.s 1356) (Leaf.s 1520)) (Leaf.n 2069 (Leaf.s 1649) Leaf.e)))))


def leaves232 : Leaf := (Leaf.n 442 (Leaf.n 239 (Leaf.n 198 (Leaf.n 172 (Leaf.n 156 (Leaf.n 132 (Leaf.s 120) Leaf.e) (Leaf.n 166 (Leaf.s 162) Leaf.e)) (Leaf.n 180 (Leaf.n 178 (Leaf.s 174) Leaf.e) (Leaf.s 192))) (Leaf.n 216 (Leaf.n 210 (Leaf.n 204 (Leaf.s 200) Leaf.e) (Leaf.s 212)) (Leaf.n 232 (Leaf.n 230 (Leaf.s 224) Leaf.e) (Leaf.s 233)))) (Leaf.n 261 (Leaf.n 251 (Leaf.n 245 (Leaf.n 243 (Leaf.s 240) Leaf.e) (Leaf.s 249)) (Leaf.n 254 (Leaf.n 253 (Leaf.s 252) Leaf.e) (Leaf.s 260))) (Leaf.n 378 (Leaf.n 273 (Leaf.n 270 (Leaf.s 264) Leaf.e) (Leaf.s 312)) (Leaf.n 432 (Leaf.n 408 (Leaf.s 400) Leaf.e) (Leaf.s 440))))) (Leaf.n 900 (Leaf.n 663 (Leaf.n 600 (Leaf.n 570 (Leaf.n 540 (Leaf.s 480) Leaf.e) (Leaf.n 584 (Leaf.s 576) Leaf.e)) (Leaf.n 658 (Leaf.n 648 (Leaf.s 624) Leaf.e) (Leaf.s 660))) (Leaf.n 756 (Leaf.n 704 (Leaf.n 696 (Leaf.s 672) Leaf.e) (Leaf.s 720)) (Leaf.n 840 (Leaf.n 826 (Leaf.s 760) Leaf.e) (Leaf.s 882)))) (Leaf.n 1224 (Leaf.n 1041 (Leaf.n 993 (Leaf.n 972 (Leaf.s 946) Leaf.e) (Leaf.s 1018)) (Leaf.n 1065 (Leaf.n 1050 (Leaf.s 1044) Leaf.e) (Leaf.s 1080))) (Leaf.n 1440 (Leaf.n 1365 (Leaf.n 1290 (Leaf.s 1275) Leaf.e) (Leaf.s 1400)) (Leaf.n 1836 (Leaf.n 1653 (Leaf.s 1638) Leaf.e) (Leaf.s 2120))))))


def leaves240 : Leaf := (Leaf.n 440 (Leaf.n 246 (Leaf.n 196 (Leaf.n 168 (Leaf.n 156 (Leaf.n 132 (Leaf.s 120) (Leaf.s 144)) (Leaf.n 162 (Leaf.s 160) (Leaf.s 166))) (Leaf.n 180 (Leaf.n 174 (Leaf.s 172) (Leaf.s 178)) (Leaf.n 192 (Leaf.s 190) Leaf.e))) (Leaf.n 220 (Leaf.n 210 (Leaf.n 200 (Leaf.s 198) (Leaf.s 204)) (Leaf.n 216 (Leaf.s 212) Leaf.e)) (Leaf.n 240 (Leaf.n 230 (Leaf.s 224) (Leaf.s 234)) (Leaf.n 245 (Leaf.s 243) Leaf.e)))) (Leaf.n 285 (Leaf.n 261 (Leaf.n 253 (Leaf.n 251 (Leaf.s 249) (Leaf.s 252)) (Leaf.n 260 (Leaf.s 254) Leaf.e)) (Leaf.n 278 (Leaf.n 270 (Leaf.s 264) (Leaf.s 273)) (Leaf.n 284 (Leaf.s 281) Leaf.e))) (Leaf.n 306 (Leaf.n 299 (Leaf.n 293 (Leaf.s 288) (Leaf.s 296)) (Leaf.n 303 (Leaf.s 300) Leaf.e)) (Leaf.n 400 (Leaf.n 344 (Leaf.s 336) (Leaf.s 392)) (Leaf.n 432 (Leaf.s 416) Leaf.e))))) (Leaf.n 960 (Leaf.n 648 (Leaf.n 491 (Leaf.n 480 (Leaf.n 464 (Leaf.s 450) (Leaf.s 465)) (Leaf.n 485 (Leaf.s 483) Leaf.e)) (Leaf.n 600 (Leaf.n 570 (Leaf.s 564) (Leaf.s 586)) (Leaf.n 624 (Leaf.s 618) Leaf.e))) (Leaf.n 744 (Leaf.n 720 (Leaf.n 672 (Leaf.s 650) (Leaf.s 696)) (Leaf.n 740 (Leaf.s 726) Leaf.e)) (Leaf.n 896 (Leaf.n 834 (Leaf.s 828) (Leaf.s 888)) (Leaf.n 936 (Leaf.s 900) Leaf.e)))) (Leaf.n 1314 (Leaf.n 1130 (Leaf.n 1068 (Leaf.n 1040 (Leaf.s 1008) (Leaf.s 1048)) (Leaf.n 1080 (Leaf.s 1074) Leaf.e)) (Leaf.n 1184 (Leaf.n 1160 (Leaf.s 1140) (Leaf.s 1170)) (Leaf.n 1296 (Leaf.s 1188) Leaf.e))) (Leaf.n 1536 (Leaf.n 1428 (Leaf.n 1350 (Leaf.s 1334) (Leaf.s 1374)) (Leaf.n 1512 (Leaf.s 1463) Leaf.e)) (Leaf.n 1703 (Leaf.n 1614 (Leaf.s 1568) (Leaf.s 1656)) (Leaf.n 1911 (Leaf.s 1830) Leaf.e))))))


def leaves248 : Leaf := (Leaf.n 548 (Leaf.n 390 (Leaf.n 280 (Leaf.n 216 (Leaf.n 172 (Leaf.n 162 (Leaf.s 156) (Leaf.s 166)) (Leaf.n 204 (Leaf.s 200) (Leaf.s 210))) (Leaf.n 251 (Leaf.n 240 (Leaf.s 230) (Leaf.s 249)) (Leaf.n 264 (Leaf.s 254) Leaf.e))) (Leaf.n 346 (Leaf.n 324 (Leaf.n 306 (Leaf.s 288) (Leaf.s 312)) (Leaf.n 336 (Leaf.s 330) (Leaf.s 342))) (Leaf.n 378 (Leaf.n 358 (Leaf.s 352) (Leaf.s 360)) (Leaf.n 384 (Leaf.s 382) Leaf.e)))) (Leaf.n 462 (Leaf.n 426 (Leaf.n 406 (Leaf.n 400 (Leaf.s 396) (Leaf.s 404)) (Leaf.n 414 (Leaf.s 410) (Leaf.s 420))) (Leaf.n 440 (Leaf.n 432 (Leaf.s 428) (Leaf.s 438)) (Leaf.n 456 (Leaf.s 444) Leaf.e))) (Leaf.n 509 (Leaf.n 480 (Leaf.n 468 (Leaf.s 464) (Leaf.s 470)) (Leaf.n 498 (Leaf.s 488) (Leaf.s 504))) (Leaf.n 534 (Leaf.n 524 (Leaf.s 510) (Leaf.s 528)) (Leaf.n 546 (Leaf.s 540) Leaf.e))))) (Leaf.n 858 (Leaf.n 704 (Leaf.n 618 (Leaf.n 570 (Leaf.n 554 (Leaf.s 551) (Leaf.s 568)) (Leaf.n 600 (Leaf.s 576) (Leaf.s 612))) (Leaf.n 672 (Leaf.n 644 (Leaf.s 640) (Leaf.s 648)) (Leaf.n 696 (Leaf.s 690) Leaf.e))) (Leaf.n 768 (Leaf.n 744 (Leaf.n 716 (Leaf.s 714) (Leaf.s 738)) (Leaf.n 750 (Leaf.s 746) (Leaf.s 756))) (Leaf.n 809 (Leaf.n 780 (Leaf.s 779) (Leaf.s 800)) (Leaf.n 840 (Leaf.s 810) Leaf.e)))) (Leaf.n 1162 (Leaf.n 1013 (Leaf.n 918 (Leaf.n 888 (Leaf.s 870) (Leaf.s 900)) (Leaf.n 936 (Leaf.s 920) (Leaf.s 996))) (Leaf.n 1076 (Leaf.n 1060 (Leaf.s 1031) (Leaf.s 1074)) (Leaf.n 1148 (Leaf.s 1104) Leaf.e))) (Leaf.n 1304 (Leaf.n 1223 (Leaf.n 1200 (Leaf.s 1188) (Leaf.s 1220)) (Leaf.n 1238 (Leaf.s 1224) (Leaf.s 1289))) (Leaf.n 1608 (Leaf.n 1500 (Leaf.s 1388) (Leaf.s 1584)) (Leaf.n 2430 (Leaf.s 1733) Leaf.e))))))


def leaves256 : Leaf := (Leaf.n 756 (Leaf.n 500 (Leaf.n 360 (Leaf.n 330 (Leaf.n 306 (Leaf.s 162) (Leaf.s 312)) (Leaf.n 346 (Leaf.s 336) Leaf.e)) (Leaf.n 456 (Leaf.n 384 (Leaf.s 378) (Leaf.s 432)) (Leaf.n 490 (Leaf.s 480) Leaf.e))) (Leaf.n 648 (Leaf.n 576 (Leaf.n 540 (Leaf.s 522) (Leaf.s 570)) (Leaf.n 600 (Leaf.s 594) Leaf.e)) (Leaf.n 690 (Leaf.n 682 (Leaf.s 672) Leaf.e) (Leaf.n 714 (Leaf.s 696) Leaf.e)))) (Leaf.n 1076 (Leaf.n 944 (Leaf.n 816 (Leaf.n 792 (Leaf.s 770) (Leaf.s 810)) (Leaf.n 876 (Leaf.s 840) Leaf.e)) (Leaf.n 1008 (Leaf.n 999 (Leaf.s 982) Leaf.e) (Leaf.n 1065 (Leaf.s 1048) Leaf.e))) (Leaf.n 1584 (Leaf.n 1160 (Leaf.n 1104 (Leaf.s 1100) (Leaf.s 1122)) (Leaf.n 1424 (Leaf.s 1316) Leaf.e)) (Leaf.n 1980 (Leaf.n 1665 (Leaf.s 1624) Leaf.e) (Leaf.n 2528 (Leaf.s 2232) Leaf.e)))))


def leaves264 : Leaf := (Leaf.n 1088 (Leaf.n 792 (Leaf.n 600 (Leaf.n 540 (Leaf.n 438 (Leaf.s 253) (Leaf.s 504)) (Leaf.n 594 (Leaf.s 570) Leaf.e)) (Leaf.n 704 (Leaf.n 690 (Leaf.s 624) Leaf.e) (Leaf.n 728 (Leaf.s 720) Leaf.e))) (Leaf.n 894 (Leaf.n 840 (Leaf.n 820 (Leaf.s 800) Leaf.e) (Leaf.n 890 (Leaf.s 876) Leaf.e)) (Leaf.n 996 (Leaf.n 950 (Leaf.s 936) Leaf.e) (Leaf.n 1080 (Leaf.s 1008) Leaf.e)))) (Leaf.n 1398 (Leaf.n 1304 (Leaf.n 1248 (Leaf.n 1200 (Leaf.s 1194) Leaf.e) (Leaf.n 1296 (Leaf.s 1260) Leaf.e)) (Leaf.n 1344 (Leaf.n 1335 (Leaf.s 1332) Leaf.e) (Leaf.n 1386 (Leaf.s 1364) Leaf.e))) (Leaf.n 1544 (Leaf.n 1524 (Leaf.n 1448 (Leaf.s 1430) Leaf.e) (Leaf.n 1536 (Leaf.s 1530) Leaf.e)) (Leaf.n 1820 (Leaf.n 1724 (Leaf.s 1638) Leaf.e) (Leaf.n 2618 (Leaf.s 2096) Leaf.e)))))


def leaves272 : Leaf := (Leaf.n 935 (Leaf.n 658 (Leaf.n 522 (Leaf.n 408 (Leaf.n 216 (Leaf.s 180) (Leaf.s 273)) (Leaf.n 504 (Leaf.s 498) Leaf.e)) (Leaf.n 570 (Leaf.n 560 (Leaf.s 545) (Leaf.s 562)) (Leaf.n 618 (Leaf.s 600) Leaf.e))) (Leaf.n 780 (Leaf.n 720 (Leaf.n 686 (Leaf.s 664) (Leaf.s 696)) (Leaf.n 744 (Leaf.s 725) Leaf.e)) (Leaf.n 848 (Leaf.n 840 (Leaf.s 786) Leaf.e) (Leaf.n 864 (Leaf.s 858) Leaf.e)))) (Leaf.n 1284 (Leaf.n 1121 (Leaf.n 996 (Leaf.n 952 (Leaf.s 944) (Leaf.s 966)) (Leaf.n 1043 (Leaf.s 1008) Leaf.e)) (Leaf.n 1208 (Leaf.n 1205 (Leaf.s 1136) Leaf.e) (Leaf.n 1224 (Leaf.s 1218) Leaf.e))) (Leaf.n 1500 (Leaf.n 1360 (Leaf.n 1320 (Leaf.s 1296) (Leaf.s 1328)) (Leaf.n 1434 (Leaf.s 1400) Leaf.e)) (Leaf.n 1716 (Leaf.n 1625 (Leaf.s 1536) Leaf.e) (Leaf.n 1980 (Leaf.s 1925) Leaf.e)))))


def leaves280 : Leaf := (Leaf.n 1050 (Leaf.n 642 (Leaf.n 480 (Leaf.n 400 (Leaf.n 384 (Leaf.s 232) Leaf.e) (Leaf.s 432)) (Leaf.n 561 (Leaf.s 504) (Leaf.s 594))) (Leaf.n 880 (Leaf.n 792 (Leaf.n 786 (Leaf.s 720) Leaf.e) (Leaf.s 876)) (Leaf.n 939 (Leaf.s 928) (Leaf.s 946)))) (Leaf.n 1404 (Leaf.n 1224 (Leaf.n 1089 (Leaf.n 1080 (Leaf.s 1071) Leaf.e) (Leaf.s 1170)) (Leaf.n 1360 (Leaf.s 1306) (Leaf.s 1386))) (Leaf.n 1692 (Leaf.n 1536 (Leaf.n 1518 (Leaf.s 1484) Leaf.e) (Leaf.s 1620)) (Leaf.n 1821 (Leaf.s 1779) (Leaf.s 1965)))))


def leaves288 : Leaf := (Leaf.n 1026 (Leaf.n 666 (Leaf.n 586 (Leaf.n 504 (Leaf.n 432 (Leaf.s 288) Leaf.e) (Leaf.n 576 (Leaf.s 522) Leaf.e)) (Leaf.n 632 (Leaf.n 630 (Leaf.s 618) Leaf.e) (Leaf.n 660 (Leaf.s 642) Leaf.e))) (Leaf.n 873 (Leaf.n 774 (Leaf.n 738 (Leaf.s 704) Leaf.e) (Leaf.n 830 (Leaf.s 810) Leaf.e)) (Leaf.n 1008 (Leaf.n 920 (Leaf.s 880) Leaf.e) (Leaf.s 1014)))) (Leaf.n 1386 (Leaf.n 1140 (Leaf.n 1080 (Leaf.n 1056 (Leaf.s 1044) Leaf.e) (Leaf.n 1134 (Leaf.s 1100) Leaf.e)) (Leaf.n 1260 (Leaf.n 1218 (Leaf.s 1162) Leaf.e) (Leaf.n 1352 (Leaf.s 1278) Leaf.e))) (Leaf.n 1854 (Leaf.n 1524 (Leaf.n 1458 (Leaf.s 1440) Leaf.e) (Leaf.n 1740 (Leaf.s 1710) Leaf.e)) (Leaf.n 2430 (Leaf.n 2088 (Leaf.s 1926) Leaf.e) (Leaf.s 3080)))))


def leaves296 : Leaf := (Leaf.n 1254 (Leaf.n 880 (Leaf.n 714 (Leaf.n 488 (Leaf.n 408 (Leaf.s 384) (Leaf.s 462)) (Leaf.n 540 (Leaf.s 522) (Leaf.s 664))) (Leaf.n 816 (Leaf.n 786 (Leaf.s 776) (Leaf.s 791)) (Leaf.n 864 (Leaf.s 840) (Leaf.s 876)))) (Leaf.n 1074 (Leaf.n 956 (Leaf.n 948 (Leaf.s 936) (Leaf.s 954)) (Leaf.n 1008 (Leaf.s 970) (Leaf.s 1032))) (Leaf.n 1178 (Leaf.n 1120 (Leaf.s 1080) (Leaf.s 1169)) (Leaf.n 1196 (Leaf.s 1188) (Leaf.s 1211))))) (Leaf.n 1500 (Leaf.n 1344 (Leaf.n 1296 (Leaf.n 1289 (Leaf.s 1260) (Leaf.s 1295)) (Leaf.n 1304 (Leaf.s 1300) (Leaf.s 1316))) (Leaf.n 1421 (Leaf.n 1400 (Leaf.s 1388) (Leaf.s 1410)) (Leaf.n 1440 (Leaf.s 1434) (Leaf.s 1469)))) (Leaf.n 1914 (Leaf.n 1724 (Leaf.n 1628 (Leaf.s 1524) (Leaf.s 1664)) (Leaf.n 1824 (Leaf.s 1796) (Leaf.s 1860))) (Leaf.n 2388 (Leaf.n 2034 (Leaf.s 2024) (Leaf.s 2304)) (Leaf.n 2636 (Leaf.s 2549) (Leaf.s 3408))))))


def leaves304 : Leaf := (Leaf.n 1040 (Leaf.n 576 (Leaf.n 414 (Leaf.n 330 (Leaf.n 294 (Leaf.n 264 (Leaf.s 216) (Leaf.s 288)) (Leaf.n 324 (Leaf.s 312) Leaf.e)) (Leaf.n 360 (Leaf.n 348 (Leaf.s 346) Leaf.e) (Leaf.n 408 (Leaf.s 378) Leaf.e))) (Leaf.n 504 (Leaf.n 464 (Leaf.n 432 (Leaf.s 420) Leaf.e) (Leaf.n 500 (Leaf.s 490) Leaf.e)) (Leaf.n 554 (Leaf.n 552 (Leaf.s 540) Leaf.e) (Leaf.n 564 (Leaf.s 560) Leaf.e)))) (Leaf.n 756 (Leaf.n 642 (Leaf.n 612 (Leaf.n 600 (Leaf.s 586) Leaf.e) (Leaf.n 640 (Leaf.s 624) Leaf.e)) (Leaf.n 682 (Leaf.n 672 (Leaf.s 648) Leaf.e) (Leaf.n 742 (Leaf.s 720) Leaf.e))) (Leaf.n 888 (Leaf.n 862 (Leaf.n 840 (Leaf.s 786) Leaf.e) (Leaf.n 882 (Leaf.s 864) Leaf.e)) (Leaf.n 968 (Leaf.n 960 (Leaf.s 954) Leaf.e) (Leaf.n 1008 (Leaf.s 1000) Leaf.e))))) (Leaf.n 1602 (Leaf.n 1248 (Leaf.n 1160 (Leaf.n 1104 (Leaf.n 1081 (Leaf.s 1080) (Leaf.s 1089)) (Leaf.n 1152 (Leaf.s 1120) Leaf.e)) (Leaf.n 1188 (Leaf.n 1170 (Leaf.s 1162) Leaf.e) (Leaf.n 1242 (Leaf.s 1224) Leaf.e))) (Leaf.n 1380 (Leaf.n 1323 (Leaf.n 1288 (Leaf.s 1260) Leaf.e) (Leaf.n 1344 (Leaf.s 1335) Leaf.e)) (Leaf.n 1552 (Leaf.n 1509 (Leaf.s 1500) Leaf.e) (Leaf.n 1580 (Leaf.s 1560) Leaf.e)))) (Leaf.n 1968 (Leaf.n 1728 (Leaf.n 1638 (Leaf.n 1635 (Leaf.s 1608) Leaf.e) (Leaf.n 1720 (Leaf.s 1652) Leaf.e)) (Leaf.n 1845 (Leaf.n 1800 (Leaf.s 1755) Leaf.e) (Leaf.n 1953 (Leaf.s 1944) Leaf.e))) (Leaf.n 2300 (Leaf.n 2049 (Leaf.n 2000 (Leaf.s 1986) Leaf.e) (Leaf.n 2268 (Leaf.s 2160) Leaf.e)) (Leaf.n 3080 (Leaf.n 3039 (Leaf.s 2739) Leaf.e) (Leaf.n 3536 (Leaf.s 3435) Leaf.e))))))


def leaves312 : Leaf := (Leaf.n 1316 (Leaf.n 860 (Leaf.n 648 (Leaf.n 530 (Leaf.n 442 (Leaf.n 392 (Leaf.n 384 (Leaf.s 360) Leaf.e) (Leaf.s 408)) (Leaf.n 500 (Leaf.n 486 (Leaf.s 468) Leaf.e) (Leaf.s 504))) (Leaf.n 586 (Leaf.n 576 (Leaf.n 570 (Leaf.s 536) Leaf.e) (Leaf.s 584)) (Leaf.n 624 (Leaf.n 600 (Leaf.s 594) Leaf.e) (Leaf.s 632)))) (Leaf.n 768 (Leaf.n 732 (Leaf.n 720 (Leaf.n 696 (Leaf.s 660) Leaf.e) (Leaf.s 726)) (Leaf.n 756 (Leaf.n 744 (Leaf.s 738) Leaf.e) (Leaf.s 760))) (Leaf.n 810 (Leaf.n 792 (Leaf.n 776 (Leaf.s 770) Leaf.e) (Leaf.s 800)) (Leaf.n 826 (Leaf.n 820 (Leaf.s 818) Leaf.e) (Leaf.s 840))))) (Leaf.n 1056 (Leaf.n 952 (Leaf.n 906 (Leaf.n 890 (Leaf.n 888 (Leaf.s 864) Leaf.e) (Leaf.s 896)) (Leaf.n 930 (Leaf.n 928 (Leaf.s 920) Leaf.e) (Leaf.s 936))) (Leaf.n 1008 (Leaf.n 984 (Leaf.n 960 (Leaf.s 953) Leaf.e) (Leaf.s 990)) (Leaf.n 1041 (Leaf.n 1040 (Leaf.s 1014) Leaf.e) (Leaf.s 1050)))) (Leaf.n 1152 (Leaf.n 1088 (Leaf.n 1080 (Leaf.n 1076 (Leaf.s 1068) Leaf.e) (Leaf.s 1081)) (Leaf.n 1112 (Leaf.n 1100 (Leaf.s 1092) Leaf.e) (Leaf.s 1130))) (Leaf.n 1250 (Leaf.n 1236 (Leaf.n 1218 (Leaf.s 1194) Leaf.e) (Leaf.s 1242)) (Leaf.n 1310 (Leaf.n 1308 (Leaf.s 1304) Leaf.e) (Leaf.s 1314)))))) (Leaf.n 1856 (Leaf.n 1568 (Leaf.n 1440 (Leaf.n 1360 (Leaf.n 1344 (Leaf.n 1343 (Leaf.s 1320) Leaf.e) (Leaf.s 1352)) (Leaf.n 1432 (Leaf.n 1400 (Leaf.s 1386) Leaf.e) (Leaf.s 1434))) (Leaf.n 1536 (Leaf.n 1508 (Leaf.n 1500 (Leaf.s 1484) Leaf.e) (Leaf.s 1512)) (Leaf.n 1560 (Leaf.n 1554 (Leaf.s 1544) Leaf.e) (Leaf.s 1566)))) (Leaf.n 1710 (Leaf.n 1640 (Leaf.n 1608 (Leaf.n 1592 (Leaf.s 1590) Leaf.e) (Leaf.s 1610)) (Leaf.n 1695 (Leaf.n 1680 (Leaf.s 1665) Leaf.e) (Leaf.s 1704))) (Leaf.n 1786 (Leaf.n 1752 (Leaf.n 1740 (Leaf.s 1716) Leaf.e) (Leaf.s 1776)) (Leaf.n 1826 (Leaf.n 1821 (Leaf.s 1800) Leaf.e) (Leaf.s 1848))))) (Leaf.n 2400 (Leaf.n 2100 (Leaf.n 2048 (Leaf.n 1956 (Leaf.n 1884 (Leaf.s 1872) Leaf.e) (Leaf.s 2024)) (Leaf.n 2088 (Leaf.n 2076 (Leaf.s 2064) Leaf.e) (Leaf.s 2096))) (Leaf.n 2266 (Leaf.n 2232 (Leaf.n 2226 (Leaf.s 2130) Leaf.e) (Leaf.s 2256)) (Leaf.n 2360 (Leaf.n 2340 (Leaf.s 2312) Leaf.e) (Leaf.s 2376)))) (Leaf.n 3752 (Leaf.n 2970 (Leaf.n 2688 (Leaf.n 2454 (Leaf.s 2424) Leaf.e) (Leaf.s 2760)) (Leaf.n 3456 (Leaf.n 3132 (Leaf.s 3005) Leaf.e) (Leaf.s 3520))) (Leaf.n 4598 (Leaf.n 4188 (Leaf.n 4158 (Leaf.s 4080) Leaf.e) (Leaf.s 4224)) (Leaf.n 4974 (Leaf.n 4800 (Leaf.s 4685) Leaf.e) (Leaf.s 6360)))))))

def branch320_0 : Leaf := (Leaf.n 290 (Leaf.n 243 (Leaf.n 220 (Leaf.n 192 (Leaf.n 180 (Leaf.s 168) (Leaf.s 184)) (Leaf.n 208 (Leaf.s 200) (Leaf.s 216))) (Leaf.n 232 (Leaf.n 226 (Leaf.s 222) (Leaf.s 228)) (Leaf.n 238 (Leaf.s 234) (Leaf.s 240)))) (Leaf.n 268 (Leaf.n 256 (Leaf.n 250 (Leaf.s 246) (Leaf.s 252)) (Leaf.n 262 (Leaf.s 260) (Leaf.s 264))) (Leaf.n 280 (Leaf.n 272 (Leaf.s 270) (Leaf.s 276)) (Leaf.n 288 (Leaf.s 282) Leaf.e)))) (Leaf.n 328 (Leaf.n 312 (Leaf.n 300 (Leaf.n 294 (Leaf.s 292) (Leaf.s 296)) (Leaf.n 308 (Leaf.s 306) (Leaf.s 310))) (Leaf.n 321 (Leaf.n 318 (Leaf.s 316) (Leaf.s 320)) (Leaf.n 324 (Leaf.s 323) (Leaf.s 326)))) (Leaf.n 344 (Leaf.n 336 (Leaf.n 330 (Leaf.s 329) (Leaf.s 332)) (Leaf.n 341 (Leaf.s 338) (Leaf.s 342))) (Leaf.n 350 (Leaf.n 346 (Leaf.s 345) (Leaf.s 348)) (Leaf.n 354 (Leaf.s 352) Leaf.e)))))
def branch320_1 : Leaf := (Leaf.n 416 (Leaf.n 388 (Leaf.n 371 (Leaf.n 363 (Leaf.n 359 (Leaf.s 358) (Leaf.s 360)) (Leaf.n 368 (Leaf.s 366) (Leaf.s 369))) (Leaf.n 380 (Leaf.n 375 (Leaf.s 372) (Leaf.s 378)) (Leaf.n 384 (Leaf.s 382) (Leaf.s 386)))) (Leaf.n 405 (Leaf.n 396 (Leaf.n 392 (Leaf.s 390) (Leaf.s 393)) (Leaf.n 400 (Leaf.s 398) (Leaf.s 404))) (Leaf.n 411 (Leaf.n 408 (Leaf.s 406) (Leaf.s 410)) (Leaf.n 414 (Leaf.s 413) Leaf.e)))) (Leaf.n 450 (Leaf.n 431 (Leaf.n 426 (Leaf.n 419 (Leaf.s 418) (Leaf.s 420)) (Leaf.n 429 (Leaf.s 428) (Leaf.s 430))) (Leaf.n 441 (Leaf.n 438 (Leaf.s 432) (Leaf.s 440)) (Leaf.n 444 (Leaf.s 443) Leaf.e))) (Leaf.n 464 (Leaf.n 456 (Leaf.n 453 (Leaf.s 452) (Leaf.s 455)) (Leaf.n 460 (Leaf.s 459) (Leaf.s 462))) (Leaf.n 473 (Leaf.n 468 (Leaf.s 465) (Leaf.s 470)) (Leaf.n 480 (Leaf.s 476) Leaf.e)))))
def branch320_2 : Leaf := (Leaf.n 551 (Leaf.n 519 (Leaf.n 500 (Leaf.n 491 (Leaf.n 486 (Leaf.s 485) (Leaf.s 488)) (Leaf.n 495 (Leaf.s 492) (Leaf.s 498))) (Leaf.n 510 (Leaf.n 506 (Leaf.s 504) (Leaf.s 509)) (Leaf.n 515 (Leaf.s 512) (Leaf.s 516)))) (Leaf.n 534 (Leaf.n 525 (Leaf.n 522 (Leaf.s 520) (Leaf.s 524)) (Leaf.n 530 (Leaf.s 528) (Leaf.s 531))) (Leaf.n 545 (Leaf.n 540 (Leaf.s 536) (Leaf.s 543)) (Leaf.n 548 (Leaf.s 546) Leaf.e)))) (Leaf.n 590 (Leaf.n 572 (Leaf.n 560 (Leaf.n 554 (Leaf.s 552) (Leaf.s 558)) (Leaf.n 562 (Leaf.s 561) (Leaf.s 564))) (Leaf.n 581 (Leaf.n 576 (Leaf.s 575) (Leaf.s 580)) (Leaf.n 586 (Leaf.s 585) (Leaf.s 588)))) (Leaf.n 611 (Leaf.n 600 (Leaf.n 594 (Leaf.s 593) (Leaf.s 596)) (Leaf.n 606 (Leaf.s 605) (Leaf.s 608))) (Leaf.n 616 (Leaf.n 614 (Leaf.s 612) (Leaf.s 615)) (Leaf.n 624 (Leaf.s 618) Leaf.e)))))
def branch320_3 : Leaf := (Leaf.n 864 (Leaf.n 740 (Leaf.n 648 (Leaf.n 640 (Leaf.n 638 (Leaf.s 630) (Leaf.s 639)) (Leaf.n 642 (Leaf.s 641) (Leaf.s 646))) (Leaf.n 690 (Leaf.n 652 (Leaf.s 650) (Leaf.s 680)) (Leaf.n 720 (Leaf.s 696) (Leaf.s 738)))) (Leaf.n 810 (Leaf.n 780 (Leaf.n 768 (Leaf.s 744) (Leaf.s 776)) (Leaf.n 792 (Leaf.s 786) (Leaf.s 800))) (Leaf.n 848 (Leaf.n 828 (Leaf.s 820) (Leaf.s 840)) (Leaf.n 860 (Leaf.s 858) Leaf.e)))) (Leaf.n 966 (Leaf.n 920 (Leaf.n 888 (Leaf.n 880 (Leaf.s 870) (Leaf.s 882)) (Leaf.n 900 (Leaf.s 896) (Leaf.s 905))) (Leaf.n 946 (Leaf.n 936 (Leaf.s 924) (Leaf.s 944)) (Leaf.n 965 (Leaf.s 950) Leaf.e))) (Leaf.n 1055 (Leaf.n 1019 (Leaf.n 998 (Leaf.s 986) (Leaf.s 1008)) (Leaf.n 1034 (Leaf.s 1029) (Leaf.s 1040))) (Leaf.n 1102 (Leaf.n 1080 (Leaf.s 1076) (Leaf.s 1086)) (Leaf.n 1106 (Leaf.s 1104) Leaf.e)))))
def branch320_4 : Leaf := (Leaf.n 1386 (Leaf.n 1230 (Leaf.n 1169 (Leaf.n 1146 (Leaf.n 1130 (Leaf.s 1122) (Leaf.s 1140)) (Leaf.n 1162 (Leaf.s 1148) (Leaf.s 1164))) (Leaf.n 1200 (Leaf.n 1188 (Leaf.s 1176) (Leaf.s 1196)) (Leaf.n 1220 (Leaf.s 1210) (Leaf.s 1224)))) (Leaf.n 1306 (Leaf.n 1260 (Leaf.n 1248 (Leaf.s 1238) (Leaf.s 1250)) (Leaf.n 1290 (Leaf.s 1288) (Leaf.s 1296))) (Leaf.n 1344 (Leaf.n 1320 (Leaf.s 1310) (Leaf.s 1328)) (Leaf.n 1364 (Leaf.s 1360) Leaf.e)))) (Leaf.n 1518 (Leaf.n 1464 (Leaf.n 1428 (Leaf.n 1404 (Leaf.s 1400) (Leaf.s 1426)) (Leaf.n 1450 (Leaf.s 1440) (Leaf.s 1454))) (Leaf.n 1484 (Leaf.n 1480 (Leaf.s 1476) (Leaf.s 1482)) (Leaf.n 1505 (Leaf.s 1486) (Leaf.s 1512)))) (Leaf.n 1626 (Leaf.n 1560 (Leaf.n 1530 (Leaf.s 1520) (Leaf.s 1536)) (Leaf.n 1602 (Leaf.s 1584) (Leaf.s 1608))) (Leaf.n 1656 (Leaf.n 1649 (Leaf.s 1638) (Leaf.s 1650)) (Leaf.n 1664 (Leaf.s 1661) Leaf.e)))))
def branch320_5 : Leaf := (Leaf.n 2006 (Leaf.n 1808 (Leaf.n 1728 (Leaf.n 1710 (Leaf.n 1696 (Leaf.s 1686) (Leaf.s 1706)) (Leaf.n 1720 (Leaf.s 1716) (Leaf.s 1724))) (Leaf.n 1758 (Leaf.n 1746 (Leaf.s 1745) (Leaf.s 1752)) (Leaf.n 1794 (Leaf.s 1782) (Leaf.s 1800)))) (Leaf.n 1901 (Leaf.n 1872 (Leaf.n 1829 (Leaf.s 1818) (Leaf.s 1850)) (Leaf.n 1890 (Leaf.s 1880) (Leaf.s 1896))) (Leaf.n 1950 (Leaf.n 1920 (Leaf.s 1914) (Leaf.s 1940)) (Leaf.n 2000 (Leaf.s 1958) Leaf.e)))) (Leaf.n 2187 (Leaf.n 2120 (Leaf.n 2046 (Leaf.n 2028 (Leaf.s 2026) (Leaf.s 2034)) (Leaf.n 2088 (Leaf.s 2069) (Leaf.s 2100))) (Leaf.n 2168 (Leaf.n 2136 (Leaf.s 2135) (Leaf.s 2160)) (Leaf.n 2178 (Leaf.s 2174) Leaf.e))) (Leaf.n 2320 (Leaf.n 2266 (Leaf.n 2226 (Leaf.s 2200) (Leaf.s 2228)) (Leaf.n 2304 (Leaf.s 2292) (Leaf.s 2310))) (Leaf.n 2352 (Leaf.n 2336 (Leaf.s 2321) (Leaf.s 2346)) (Leaf.n 2442 (Leaf.s 2376) Leaf.e)))))
def branch320_6 : Leaf := (Leaf.n 3048 (Leaf.n 2640 (Leaf.n 2520 (Leaf.n 2490 (Leaf.n 2478 (Leaf.s 2448) (Leaf.s 2484)) (Leaf.n 2501 (Leaf.s 2496) (Leaf.s 2514))) (Leaf.n 2580 (Leaf.n 2538 (Leaf.s 2530) (Leaf.s 2573)) (Leaf.n 2610 (Leaf.s 2586) (Leaf.s 2639)))) (Leaf.n 2904 (Leaf.n 2730 (Leaf.n 2652 (Leaf.s 2646) (Leaf.s 2658)) (Leaf.n 2784 (Leaf.s 2754) (Leaf.s 2820))) (Leaf.n 3000 (Leaf.n 2946 (Leaf.s 2924) (Leaf.s 2976)) (Leaf.n 3036 (Leaf.s 3023) Leaf.e)))) (Leaf.n 3312 (Leaf.n 3164 (Leaf.n 3096 (Leaf.n 3071 (Leaf.s 3066) (Leaf.s 3081)) (Leaf.n 3143 (Leaf.s 3108) (Leaf.s 3161))) (Leaf.n 3260 (Leaf.n 3200 (Leaf.s 3192) (Leaf.s 3240)) (Leaf.n 3290 (Leaf.s 3288) Leaf.e))) (Leaf.n 3456 (Leaf.n 3360 (Leaf.n 3336 (Leaf.s 3330) (Leaf.s 3344)) (Leaf.n 3428 (Leaf.s 3380) (Leaf.s 3450))) (Leaf.n 3564 (Leaf.n 3528 (Leaf.s 3500) (Leaf.s 3560)) (Leaf.n 3596 (Leaf.s 3570) Leaf.e)))))
def branch320_7 : Leaf := (Leaf.n 5274 (Leaf.n 4148 (Leaf.n 3920 (Leaf.n 3761 (Leaf.n 3666 (Leaf.s 3648) (Leaf.s 3716)) (Leaf.n 3840 (Leaf.s 3762) (Leaf.s 3870))) (Leaf.n 4026 (Leaf.n 4002 (Leaf.s 3941) (Leaf.s 4020)) (Leaf.n 4121 (Leaf.s 4056) (Leaf.s 4140)))) (Leaf.n 4800 (Leaf.n 4601 (Leaf.n 4400 (Leaf.s 4304) (Leaf.s 4484)) (Leaf.n 4746 (Leaf.s 4620) (Leaf.s 4788))) (Leaf.n 5082 (Leaf.n 4884 (Leaf.s 4874) (Leaf.s 4961)) (Leaf.n 5250 (Leaf.s 5160) Leaf.e)))) (Leaf.n 7445 (Leaf.n 6288 (Leaf.n 5922 (Leaf.n 5684 (Leaf.s 5585) (Leaf.s 5720)) (Leaf.n 6080 (Leaf.s 6048) (Leaf.s 6264))) (Leaf.n 7103 (Leaf.n 6744 (Leaf.s 6630) (Leaf.s 6900)) (Leaf.n 7440 (Leaf.s 7184) Leaf.e))) (Leaf.n 9986 (Leaf.n 7854 (Leaf.n 7644 (Leaf.s 7488) (Leaf.s 7728)) (Leaf.n 8784 (Leaf.s 8160) (Leaf.s 9720))) (Leaf.n 11562 (Leaf.n 10880 (Leaf.s 10793) (Leaf.s 11136)) (Leaf.n 14681 (Leaf.s 12341) Leaf.e)))))
def leaves320 : Leaf := (Leaf.n 1120 (Leaf.n 483 (Leaf.n 356 branch320_0 branch320_1) (Leaf.n 629 branch320_2 branch320_3)) (Leaf.n 2444 (Leaf.n 1685 branch320_4 branch320_5) (Leaf.n 3606 branch320_6 branch320_7)))

def branch328_0 : Leaf := (Leaf.n 338 (Leaf.n 272 (Leaf.n 228 (Leaf.n 192 (Leaf.n 180 (Leaf.s 168) (Leaf.s 184)) (Leaf.n 222 (Leaf.s 216) (Leaf.s 226))) (Leaf.n 240 (Leaf.n 234 (Leaf.s 232) (Leaf.s 238)) (Leaf.n 246 (Leaf.s 243) (Leaf.s 250)))) (Leaf.n 312 (Leaf.n 296 (Leaf.n 280 (Leaf.s 276) (Leaf.s 288)) (Leaf.n 306 (Leaf.s 300) (Leaf.s 308))) (Leaf.n 329 (Leaf.n 320 (Leaf.s 318) (Leaf.s 324)) (Leaf.n 336 (Leaf.s 330) Leaf.e)))) (Leaf.n 420 (Leaf.n 363 (Leaf.n 350 (Leaf.n 345 (Leaf.s 341) (Leaf.s 346)) (Leaf.n 359 (Leaf.s 354) (Leaf.s 360))) (Leaf.n 375 (Leaf.n 369 (Leaf.s 366) (Leaf.s 371)) (Leaf.n 396 (Leaf.s 378) (Leaf.s 408)))) (Leaf.n 524 (Leaf.n 480 (Leaf.n 438 (Leaf.s 432) (Leaf.s 468)) (Leaf.n 516 (Leaf.s 504) (Leaf.s 522))) (Leaf.n 576 (Leaf.n 562 (Leaf.s 552) (Leaf.s 570)) (Leaf.n 592 (Leaf.s 586) Leaf.e)))))
def branch328_1 : Leaf := (Leaf.n 840 (Leaf.n 696 (Leaf.n 660 (Leaf.n 624 (Leaf.n 616 (Leaf.s 600) (Leaf.s 618)) (Leaf.n 642 (Leaf.s 630) (Leaf.s 648))) (Leaf.n 678 (Leaf.n 666 (Leaf.s 664) (Leaf.s 672)) (Leaf.n 682 (Leaf.s 680) (Leaf.s 690)))) (Leaf.n 786 (Leaf.n 756 (Leaf.n 720 (Leaf.s 718) (Leaf.s 738)) (Leaf.n 768 (Leaf.s 764) (Leaf.s 780))) (Leaf.n 820 (Leaf.n 810 (Leaf.s 792) (Leaf.s 816)) (Leaf.n 838 (Leaf.s 828) Leaf.e)))) (Leaf.n 936 (Leaf.n 888 (Leaf.n 876 (Leaf.n 862 (Leaf.s 858) (Leaf.s 873)) (Leaf.n 880 (Leaf.s 879) (Leaf.s 882))) (Leaf.n 928 (Leaf.n 906 (Leaf.s 900) (Leaf.s 910)) (Leaf.n 933 (Leaf.s 930) Leaf.e))) (Leaf.n 1026 (Leaf.n 972 (Leaf.n 954 (Leaf.s 946) (Leaf.s 960)) (Leaf.n 1008 (Leaf.s 984) (Leaf.s 1018))) (Leaf.n 1040 (Leaf.n 1032 (Leaf.s 1030) (Leaf.s 1038)) (Leaf.n 1044 (Leaf.s 1041) Leaf.e)))))
def branch328_2 : Leaf := (Leaf.n 1248 (Leaf.n 1154 (Leaf.n 1120 (Leaf.n 1080 (Leaf.n 1056 (Leaf.s 1050) (Leaf.s 1074)) (Leaf.n 1102 (Leaf.s 1100) (Leaf.s 1104))) (Leaf.n 1144 (Leaf.n 1128 (Leaf.s 1122) (Leaf.s 1134)) (Leaf.n 1148 (Leaf.s 1146) (Leaf.s 1150)))) (Leaf.n 1200 (Leaf.n 1176 (Leaf.n 1168 (Leaf.s 1160) (Leaf.s 1170)) (Leaf.n 1188 (Leaf.s 1186) (Leaf.s 1196))) (Leaf.n 1230 (Leaf.n 1210 (Leaf.s 1208) (Leaf.s 1224)) (Leaf.n 1242 (Leaf.s 1233) Leaf.e)))) (Leaf.n 1368 (Leaf.n 1329 (Leaf.n 1292 (Leaf.n 1260 (Leaf.s 1258) (Leaf.s 1288)) (Leaf.n 1304 (Leaf.s 1296) (Leaf.s 1320))) (Leaf.n 1350 (Leaf.n 1341 (Leaf.s 1332) (Leaf.s 1344)) (Leaf.n 1359 (Leaf.s 1352) (Leaf.s 1360)))) (Leaf.n 1428 (Leaf.n 1400 (Leaf.n 1383 (Leaf.s 1380) (Leaf.s 1388)) (Leaf.n 1416 (Leaf.s 1404) (Leaf.s 1426))) (Leaf.n 1450 (Leaf.n 1440 (Leaf.s 1436) (Leaf.s 1448)) (Leaf.n 1464 (Leaf.s 1458) Leaf.e)))))
def branch328_3 : Leaf := (Leaf.n 1698 (Leaf.n 1602 (Leaf.n 1539 (Leaf.n 1518 (Leaf.n 1500 (Leaf.s 1498) (Leaf.s 1512)) (Leaf.n 1522 (Leaf.s 1520) (Leaf.s 1530))) (Leaf.n 1578 (Leaf.n 1560 (Leaf.s 1540) (Leaf.s 1570)) (Leaf.n 1593 (Leaf.s 1584) (Leaf.s 1600)))) (Leaf.n 1650 (Leaf.n 1626 (Leaf.n 1618 (Leaf.s 1608) (Leaf.s 1620)) (Leaf.n 1638 (Leaf.s 1632) (Leaf.s 1640))) (Leaf.n 1676 (Leaf.n 1666 (Leaf.s 1656) (Leaf.s 1671)) (Leaf.n 1696 (Leaf.s 1680) Leaf.e)))) (Leaf.n 1791 (Leaf.n 1758 (Leaf.n 1728 (Leaf.n 1720 (Leaf.s 1710) (Leaf.s 1724)) (Leaf.n 1746 (Leaf.s 1740) (Leaf.s 1749))) (Leaf.n 1776 (Leaf.n 1766 (Leaf.s 1764) (Leaf.s 1772)) (Leaf.n 1786 (Leaf.s 1782) Leaf.e))) (Leaf.n 1880 (Leaf.n 1836 (Leaf.n 1808 (Leaf.s 1800) (Leaf.s 1810)) (Leaf.n 1856 (Leaf.s 1848) (Leaf.s 1872))) (Leaf.n 1904 (Leaf.n 1892 (Leaf.s 1890) (Leaf.s 1896)) (Leaf.n 1930 (Leaf.s 1920) Leaf.e)))))
def branch328_4 : Leaf := (Leaf.n 2178 (Leaf.n 2052 (Leaf.n 1992 (Leaf.n 1964 (Leaf.n 1958 (Leaf.s 1953) (Leaf.s 1960)) (Leaf.n 1980 (Leaf.s 1978) (Leaf.s 1986))) (Leaf.n 2016 (Leaf.n 2008 (Leaf.s 2001) (Leaf.s 2013)) (Leaf.n 2038 (Leaf.s 2026) (Leaf.s 2048)))) (Leaf.n 2120 (Leaf.n 2082 (Leaf.n 2064 (Leaf.s 2062) (Leaf.s 2080)) (Leaf.n 2108 (Leaf.s 2088) (Leaf.s 2112))) (Leaf.n 2148 (Leaf.n 2136 (Leaf.s 2130) (Leaf.s 2142)) (Leaf.n 2163 (Leaf.s 2160) Leaf.e)))) (Leaf.n 2266 (Leaf.n 2216 (Leaf.n 2200 (Leaf.n 2184 (Leaf.s 2180) (Leaf.s 2187)) (Leaf.n 2204 (Leaf.s 2202) (Leaf.s 2211))) (Leaf.n 2232 (Leaf.n 2224 (Leaf.s 2220) (Leaf.s 2226)) (Leaf.n 2242 (Leaf.s 2240) (Leaf.s 2250)))) (Leaf.n 2320 (Leaf.n 2304 (Leaf.n 2283 (Leaf.s 2268) (Leaf.s 2300)) (Leaf.n 2312 (Leaf.s 2310) (Leaf.s 2316))) (Leaf.n 2338 (Leaf.n 2330 (Leaf.s 2328) (Leaf.s 2336)) (Leaf.n 2352 (Leaf.s 2340) Leaf.e)))))
def branch328_5 : Leaf := (Leaf.n 2553 (Leaf.n 2460 (Leaf.n 2408 (Leaf.n 2378 (Leaf.n 2372 (Leaf.s 2360) (Leaf.s 2376)) (Leaf.n 2392 (Leaf.s 2391) (Leaf.s 2400))) (Leaf.n 2430 (Leaf.n 2420 (Leaf.s 2410) (Leaf.s 2424)) (Leaf.n 2448 (Leaf.s 2436) (Leaf.s 2458)))) (Leaf.n 2520 (Leaf.n 2496 (Leaf.n 2484 (Leaf.s 2466) (Leaf.s 2490)) (Leaf.n 2510 (Leaf.s 2504) (Leaf.s 2514))) (Leaf.n 2542 (Leaf.n 2538 (Leaf.s 2530) (Leaf.s 2540)) (Leaf.n 2548 (Leaf.s 2544) Leaf.e)))) (Leaf.n 2688 (Leaf.n 2628 (Leaf.n 2592 (Leaf.n 2584 (Leaf.s 2556) (Leaf.s 2586)) (Leaf.n 2600 (Leaf.s 2594) (Leaf.s 2616))) (Leaf.n 2664 (Leaf.n 2640 (Leaf.s 2636) (Leaf.s 2658)) (Leaf.n 2682 (Leaf.s 2673) Leaf.e))) (Leaf.n 2780 (Leaf.n 2710 (Leaf.n 2703 (Leaf.s 2700) (Leaf.s 2706)) (Leaf.n 2730 (Leaf.s 2720) (Leaf.s 2760))) (Leaf.n 2802 (Leaf.n 2790 (Leaf.s 2784) (Leaf.s 2800)) (Leaf.n 2818 (Leaf.s 2808) Leaf.e)))))
def branch328_6 : Leaf := (Leaf.n 3104 (Leaf.n 2972 (Leaf.n 2900 (Leaf.n 2858 (Leaf.n 2850 (Leaf.s 2842) (Leaf.s 2856)) (Leaf.n 2880 (Leaf.s 2871) (Leaf.s 2898))) (Leaf.n 2928 (Leaf.n 2913 (Leaf.s 2904) (Leaf.s 2916)) (Leaf.n 2962 (Leaf.s 2952) (Leaf.s 2970)))) (Leaf.n 3044 (Leaf.n 3018 (Leaf.n 3000 (Leaf.s 2988) (Leaf.s 3003)) (Leaf.n 3024 (Leaf.s 3020) (Leaf.s 3036))) (Leaf.n 3074 (Leaf.n 3066 (Leaf.s 3060) (Leaf.s 3072)) (Leaf.n 3096 (Leaf.s 3080) Leaf.e)))) (Leaf.n 3249 (Leaf.n 3180 (Leaf.n 3128 (Leaf.n 3120 (Leaf.s 3114) (Leaf.s 3123)) (Leaf.n 3162 (Leaf.s 3132) (Leaf.s 3168))) (Leaf.n 3222 (Leaf.n 3202 (Leaf.s 3186) (Leaf.s 3216)) (Leaf.n 3240 (Leaf.s 3234) (Leaf.s 3248)))) (Leaf.n 3312 (Leaf.n 3294 (Leaf.n 3276 (Leaf.s 3258) (Leaf.s 3288)) (Leaf.n 3300 (Leaf.s 3298) (Leaf.s 3306))) (Leaf.n 3360 (Leaf.n 3322 (Leaf.s 3318) (Leaf.s 3336)) (Leaf.n 3384 (Leaf.s 3380) Leaf.e)))))
def branch328_7 : Leaf := (Leaf.n 3720 (Leaf.n 3528 (Leaf.n 3456 (Leaf.n 3420 (Leaf.n 3410 (Leaf.s 3402) (Leaf.s 3416)) (Leaf.n 3432 (Leaf.s 3428) (Leaf.s 3444))) (Leaf.n 3483 (Leaf.n 3466 (Leaf.s 3464) (Leaf.s 3480)) (Leaf.n 3500 (Leaf.s 3490) (Leaf.s 3520)))) (Leaf.n 3630 (Leaf.n 3576 (Leaf.n 3564 (Leaf.s 3560) (Leaf.s 3570)) (Leaf.n 3609 (Leaf.s 3600) (Leaf.s 3616))) (Leaf.n 3648 (Leaf.n 3640 (Leaf.s 3636) (Leaf.s 3642)) (Leaf.n 3696 (Leaf.s 3672) Leaf.e)))) (Leaf.n 3864 (Leaf.n 3780 (Leaf.n 3744 (Leaf.n 3729 (Leaf.s 3728) (Leaf.s 3738)) (Leaf.n 3768 (Leaf.s 3762) (Leaf.s 3778))) (Leaf.n 3824 (Leaf.n 3792 (Leaf.s 3784) (Leaf.s 3801)) (Leaf.n 3849 (Leaf.s 3840) Leaf.e))) (Leaf.n 3930 (Leaf.n 3900 (Leaf.n 3879 (Leaf.s 3870) (Leaf.s 3888)) (Leaf.n 3908 (Leaf.s 3906) (Leaf.s 3912))) (Leaf.n 3960 (Leaf.n 3954 (Leaf.s 3933) (Leaf.s 3956)) (Leaf.n 3978 (Leaf.s 3968) Leaf.e)))))
def branch328_8 : Leaf := (Leaf.n 4210 (Leaf.n 4089 (Leaf.n 4032 (Leaf.n 4002 (Leaf.n 3996 (Leaf.s 3981) (Leaf.s 4000)) (Leaf.n 4018 (Leaf.s 4008) (Leaf.s 4026))) (Leaf.n 4076 (Leaf.n 4052 (Leaf.s 4050) (Leaf.s 4056)) (Leaf.n 4080 (Leaf.s 4078) (Leaf.s 4088)))) (Leaf.n 4138 (Leaf.n 4104 (Leaf.n 4098 (Leaf.s 4090) (Leaf.s 4100)) (Leaf.n 4131 (Leaf.s 4116) (Leaf.s 4136))) (Leaf.n 4180 (Leaf.n 4160 (Leaf.s 4140) (Leaf.s 4176)) (Leaf.n 4200 (Leaf.s 4196) Leaf.e)))) (Leaf.n 4346 (Leaf.n 4272 (Leaf.n 4242 (Leaf.n 4218 (Leaf.s 4212) (Leaf.s 4224)) (Leaf.n 4268 (Leaf.s 4248) (Leaf.s 4269))) (Leaf.n 4312 (Leaf.n 4284 (Leaf.s 4281) (Leaf.s 4290)) (Leaf.n 4338 (Leaf.s 4320) (Leaf.s 4344)))) (Leaf.n 4443 (Leaf.n 4410 (Leaf.n 4370 (Leaf.s 4368) (Leaf.s 4401)) (Leaf.n 4428 (Leaf.s 4416) (Leaf.s 4440))) (Leaf.n 4464 (Leaf.n 4452 (Leaf.s 4450) (Leaf.s 4462)) (Leaf.n 4484 (Leaf.s 4482) Leaf.e)))))
def branch328_9 : Leaf := (Leaf.n 4752 (Leaf.n 4608 (Leaf.n 4551 (Leaf.n 4521 (Leaf.n 4518 (Leaf.s 4506) (Leaf.s 4520)) (Leaf.n 4530 (Leaf.s 4522) (Leaf.s 4536))) (Leaf.n 4584 (Leaf.n 4568 (Leaf.s 4560) (Leaf.s 4580)) (Leaf.n 4600 (Leaf.s 4599) (Leaf.s 4602)))) (Leaf.n 4664 (Leaf.n 4644 (Leaf.n 4641 (Leaf.s 4620) (Leaf.s 4642)) (Leaf.n 4650 (Leaf.s 4648) (Leaf.s 4656))) (Leaf.n 4704 (Leaf.n 4690 (Leaf.s 4680) (Leaf.s 4698)) (Leaf.n 4736 (Leaf.s 4716) Leaf.e)))) (Leaf.n 4929 (Leaf.n 4844 (Leaf.n 4818 (Leaf.n 4800 (Leaf.s 4776) (Leaf.s 4809)) (Leaf.n 4836 (Leaf.s 4824) (Leaf.s 4840))) (Leaf.n 4896 (Leaf.n 4874 (Leaf.s 4860) (Leaf.s 4892)) (Leaf.n 4920 (Leaf.s 4914) Leaf.e))) (Leaf.n 5002 (Leaf.n 4980 (Leaf.n 4941 (Leaf.s 4930) (Leaf.s 4968)) (Leaf.n 4988 (Leaf.s 4983) (Leaf.s 4992))) (Leaf.n 5060 (Leaf.n 5040 (Leaf.s 5004) (Leaf.s 5058)) (Leaf.n 5098 (Leaf.s 5088) Leaf.e)))))
def branch328_10 : Leaf := (Leaf.n 5482 (Leaf.n 5320 (Leaf.n 5184 (Leaf.n 5121 (Leaf.n 5118 (Leaf.s 5112) (Leaf.s 5120)) (Leaf.n 5148 (Leaf.s 5146) (Leaf.s 5178))) (Leaf.n 5240 (Leaf.n 5220 (Leaf.s 5200) (Leaf.s 5228)) (Leaf.n 5298 (Leaf.s 5256) (Leaf.s 5300)))) (Leaf.n 5400 (Leaf.n 5346 (Leaf.n 5328 (Leaf.s 5324) (Leaf.s 5331)) (Leaf.n 5376 (Leaf.s 5361) (Leaf.s 5398))) (Leaf.n 5460 (Leaf.n 5420 (Leaf.s 5418) (Leaf.s 5432)) (Leaf.n 5480 (Leaf.s 5466) Leaf.e)))) (Leaf.n 5712 (Leaf.n 5592 (Leaf.n 5530 (Leaf.n 5508 (Leaf.s 5493) (Leaf.s 5523)) (Leaf.n 5541 (Leaf.s 5536) (Leaf.s 5544))) (Leaf.n 5643 (Leaf.n 5616 (Leaf.s 5610) (Leaf.s 5628)) (Leaf.n 5670 (Leaf.s 5658) (Leaf.s 5700)))) (Leaf.n 5804 (Leaf.n 5760 (Leaf.n 5736 (Leaf.s 5724) (Leaf.s 5751)) (Leaf.n 5792 (Leaf.s 5778) (Leaf.s 5796))) (Leaf.n 5850 (Leaf.n 5828 (Leaf.s 5810) (Leaf.s 5832)) (Leaf.n 5871 (Leaf.s 5856) Leaf.e)))))
def branch328_11 : Leaf := (Leaf.n 6291 (Leaf.n 6060 (Leaf.n 5940 (Leaf.n 5922 (Leaf.n 5900 (Leaf.s 5888) (Leaf.s 5904)) (Leaf.n 5928 (Leaf.s 5924) (Leaf.s 5938))) (Leaf.n 6003 (Leaf.n 5976 (Leaf.s 5948) (Leaf.s 5986)) (Leaf.n 6024 (Leaf.s 6010) (Leaf.s 6048)))) (Leaf.n 6210 (Leaf.n 6120 (Leaf.n 6072 (Leaf.s 6066) (Leaf.s 6078)) (Leaf.n 6188 (Leaf.s 6134) (Leaf.s 6202))) (Leaf.n 6264 (Leaf.n 6243 (Leaf.s 6240) (Leaf.s 6248)) (Leaf.n 6290 (Leaf.s 6286) Leaf.e)))) (Leaf.n 6453 (Leaf.n 6399 (Leaf.n 6360 (Leaf.n 6336 (Leaf.s 6300) (Leaf.s 6348)) (Leaf.n 6380 (Leaf.s 6378) (Leaf.s 6381))) (Leaf.n 6426 (Leaf.n 6408 (Leaf.s 6404) (Leaf.s 6424)) (Leaf.n 6450 (Leaf.s 6440) Leaf.e))) (Leaf.n 6528 (Leaf.n 6496 (Leaf.n 6480 (Leaf.s 6456) (Leaf.s 6490)) (Leaf.n 6501 (Leaf.s 6498) (Leaf.s 6516))) (Leaf.n 6600 (Leaf.n 6562 (Leaf.s 6546) (Leaf.s 6588)) (Leaf.n 6624 (Leaf.s 6618) Leaf.e)))))
def branch328_12 : Leaf := (Leaf.n 7140 (Leaf.n 6882 (Leaf.n 6783 (Leaf.n 6720 (Leaf.n 6658 (Leaf.s 6648) (Leaf.s 6663)) (Leaf.n 6778 (Leaf.s 6738) (Leaf.s 6780))) (Leaf.n 6816 (Leaf.n 6804 (Leaf.s 6788) (Leaf.s 6808)) (Leaf.n 6846 (Leaf.s 6840) (Leaf.s 6860)))) (Leaf.n 7026 (Leaf.n 6946 (Leaf.n 6912 (Leaf.s 6903) (Leaf.s 6920)) (Leaf.n 7000 (Leaf.s 6952) (Leaf.s 7020))) (Leaf.n 7056 (Leaf.n 7040 (Leaf.s 7028) (Leaf.s 7053)) (Leaf.n 7128 (Leaf.s 7071) Leaf.e)))) (Leaf.n 7368 (Leaf.n 7209 (Leaf.n 7182 (Leaf.n 7173 (Leaf.s 7160) (Leaf.s 7176)) (Leaf.n 7200 (Leaf.s 7186) (Leaf.s 7203))) (Leaf.n 7282 (Leaf.n 7260 (Leaf.s 7218) (Leaf.s 7281)) (Leaf.n 7320 (Leaf.s 7290) (Leaf.s 7360)))) (Leaf.n 7456 (Leaf.n 7434 (Leaf.n 7416 (Leaf.s 7380) (Leaf.s 7424)) (Leaf.n 7440 (Leaf.s 7436) (Leaf.s 7452))) (Leaf.n 7508 (Leaf.n 7491 (Leaf.s 7488) (Leaf.s 7500)) (Leaf.n 7546 (Leaf.s 7536) Leaf.e)))))
def branch328_13 : Leaf := (Leaf.n 8208 (Leaf.n 7868 (Leaf.n 7713 (Leaf.n 7642 (Leaf.n 7599 (Leaf.s 7580) (Leaf.s 7632)) (Leaf.n 7668 (Leaf.s 7656) (Leaf.s 7698))) (Leaf.n 7803 (Leaf.n 7776 (Leaf.s 7760) (Leaf.s 7800)) (Leaf.n 7822 (Leaf.s 7820) (Leaf.s 7844)))) (Leaf.n 8064 (Leaf.n 7938 (Leaf.n 7896 (Leaf.s 7884) (Leaf.s 7920)) (Leaf.n 8010 (Leaf.s 8000) (Leaf.s 8012))) (Leaf.n 8178 (Leaf.n 8091 (Leaf.s 8076) (Leaf.s 8112)) (Leaf.n 8190 (Leaf.s 8184) Leaf.e)))) (Leaf.n 8601 (Leaf.n 8460 (Leaf.n 8328 (Leaf.n 8252 (Leaf.s 8218) (Leaf.s 8300)) (Leaf.n 8379 (Leaf.s 8352) (Leaf.s 8400))) (Leaf.n 8553 (Leaf.n 8492 (Leaf.s 8468) (Leaf.s 8536)) (Leaf.n 8568 (Leaf.s 8564) Leaf.e))) (Leaf.n 8919 (Leaf.n 8721 (Leaf.n 8658 (Leaf.s 8640) (Leaf.s 8680)) (Leaf.n 8746 (Leaf.s 8730) (Leaf.s 8840))) (Leaf.n 9072 (Leaf.n 8928 (Leaf.s 8924) (Leaf.s 9048)) (Leaf.n 9120 (Leaf.s 9092) Leaf.e)))))
def branch328_14 : Leaf := (Leaf.n 9968 (Leaf.n 9458 (Leaf.n 9360 (Leaf.n 9264 (Leaf.n 9186 (Leaf.s 9168) (Leaf.s 9260)) (Leaf.n 9300 (Leaf.s 9282) (Leaf.s 9306))) (Leaf.n 9402 (Leaf.n 9380 (Leaf.s 9376) (Leaf.s 9393)) (Leaf.n 9432 (Leaf.s 9404) (Leaf.s 9450)))) (Leaf.n 9828 (Leaf.n 9708 (Leaf.n 9504 (Leaf.s 9500) (Leaf.s 9596)) (Leaf.n 9758 (Leaf.s 9744) (Leaf.s 9788))) (Leaf.n 9888 (Leaf.n 9848 (Leaf.s 9840) (Leaf.s 9882)) (Leaf.n 9936 (Leaf.s 9906) Leaf.e)))) (Leaf.n 10968 (Leaf.n 10359 (Leaf.n 10120 (Leaf.n 10080 (Leaf.s 9972) (Leaf.s 10098)) (Leaf.n 10162 (Leaf.s 10160) (Leaf.s 10296))) (Leaf.n 10764 (Leaf.n 10560 (Leaf.s 10440) (Leaf.s 10620)) (Leaf.n 10836 (Leaf.s 10800) (Leaf.s 10962)))) (Leaf.n 11300 (Leaf.n 11060 (Leaf.n 11000 (Leaf.s 10980) (Leaf.s 11031)) (Leaf.n 11088 (Leaf.s 11061) (Leaf.s 11151))) (Leaf.n 11481 (Leaf.n 11424 (Leaf.s 11340) (Leaf.s 11440)) (Leaf.n 11583 (Leaf.s 11528) Leaf.e)))))
def branch328_15 : Leaf := (Leaf.n 14328 (Leaf.n 12780 (Leaf.n 12096 (Leaf.n 11880 (Leaf.n 11804 (Leaf.s 11781) (Leaf.s 11808)) (Leaf.n 11972 (Leaf.s 11968) (Leaf.s 11976))) (Leaf.n 12320 (Leaf.n 12284 (Leaf.s 12230) (Leaf.s 12300)) (Leaf.n 12591 (Leaf.s 12453) (Leaf.s 12600)))) (Leaf.n 13624 (Leaf.n 13256 (Leaf.n 12951 (Leaf.s 12888) (Leaf.s 13098)) (Leaf.n 13500 (Leaf.s 13320) (Leaf.s 13608))) (Leaf.n 14080 (Leaf.n 13923 (Leaf.s 13752) (Leaf.s 13938)) (Leaf.n 14220 (Leaf.s 14156) Leaf.e)))) (Leaf.n 16983 (Leaf.n 15768 (Leaf.n 15264 (Leaf.n 14931 (Leaf.s 14612) (Leaf.s 14960)) (Leaf.n 15561 (Leaf.s 15351) (Leaf.s 15752))) (Leaf.n 16320 (Leaf.n 16128 (Leaf.s 15981) (Leaf.s 16188)) (Leaf.n 16743 (Leaf.s 16536) Leaf.e))) (Leaf.n 22428 (Leaf.n 18720 (Leaf.n 17438 (Leaf.s 17343) (Leaf.s 18000)) (Leaf.n 19683 (Leaf.s 18932) (Leaf.s 20684))) (Leaf.n 23076 (Leaf.n 22770 (Leaf.s 22700) (Leaf.s 22800)) (Leaf.n 29108 (Leaf.s 23868) Leaf.e)))))
def leaves328 : Leaf := (Leaf.n 3980 (Leaf.n 1944 (Leaf.n 1048 (Leaf.n 594 branch328_0 branch328_1) (Leaf.n 1482 branch328_2 branch328_3)) (Leaf.n 2828 (Leaf.n 2358 branch328_4 branch328_5) (Leaf.n 3390 branch328_6 branch328_7))) (Leaf.n 6633 (Leaf.n 5106 (Leaf.n 4500 branch328_8 branch328_9) (Leaf.n 5874 branch328_10 branch328_11)) (Leaf.n 9164 (Leaf.n 7560 branch328_12 branch328_13) (Leaf.n 11586 branch328_14 branch328_15))))

def branch336_0 : Leaf := (Leaf.n 15560 (Leaf.n 15498 (Leaf.n 15465 (Leaf.n 15450 (Leaf.n 15444 (Leaf.n 15440 (Leaf.s 15438) Leaf.e) (Leaf.s 15446)) (Leaf.n 15455 (Leaf.s 15452) (Leaf.s 15456))) (Leaf.n 15480 (Leaf.n 15474 (Leaf.n 15470 (Leaf.s 15468) Leaf.e) (Leaf.s 15476)) (Leaf.n 15488 (Leaf.s 15485) (Leaf.s 15491)))) (Leaf.n 15520 (Leaf.n 15510 (Leaf.n 15506 (Leaf.n 15504 (Leaf.s 15500) Leaf.e) (Leaf.s 15509)) (Leaf.n 15516 (Leaf.s 15512) (Leaf.s 15519))) (Leaf.n 15540 (Leaf.n 15534 (Leaf.n 15531 (Leaf.s 15525) Leaf.e) (Leaf.s 15539)) (Leaf.n 15548 (Leaf.s 15545) (Leaf.s 15552))))) (Leaf.n 15606 (Leaf.n 15580 (Leaf.n 15573 (Leaf.n 15569 (Leaf.n 15564 (Leaf.s 15561) Leaf.e) (Leaf.s 15570)) (Leaf.n 15576 (Leaf.s 15575) (Leaf.s 15579))) (Leaf.n 15591 (Leaf.n 15588 (Leaf.n 15584 (Leaf.s 15582) Leaf.e) (Leaf.s 15590)) (Leaf.n 15596 (Leaf.s 15594) (Leaf.s 15600)))) (Leaf.n 15632 (Leaf.n 15623 (Leaf.n 15615 (Leaf.n 15611 (Leaf.s 15609) Leaf.e) (Leaf.s 15618)) (Leaf.n 15626 (Leaf.s 15624) (Leaf.s 15629))) (Leaf.n 15644 (Leaf.n 15638 (Leaf.n 15635 (Leaf.s 15633) Leaf.e) (Leaf.s 15642)) (Leaf.n 15653 (Leaf.s 15648) (Leaf.s 15656))))))
def branch336_1 : Leaf := (Leaf.n 15773 (Leaf.n 15704 (Leaf.n 15682 (Leaf.n 15666 (Leaf.n 15663 (Leaf.n 15662 (Leaf.s 15660) Leaf.e) (Leaf.s 15664)) (Leaf.n 15678 (Leaf.s 15668) (Leaf.s 15680))) (Leaf.n 15695 (Leaf.n 15690 (Leaf.n 15689 (Leaf.s 15686) Leaf.e) (Leaf.s 15693)) (Leaf.n 15698 (Leaf.s 15696) (Leaf.s 15700)))) (Leaf.n 15750 (Leaf.n 15734 (Leaf.n 15720 (Leaf.n 15714 (Leaf.s 15708) Leaf.e) (Leaf.s 15732)) (Leaf.n 15740 (Leaf.s 15738) (Leaf.s 15744))) (Leaf.n 15765 (Leaf.n 15756 (Leaf.n 15755 (Leaf.s 15752) Leaf.e) (Leaf.s 15758)) (Leaf.n 15770 (Leaf.s 15768) (Leaf.s 15771))))) (Leaf.n 15828 (Leaf.n 15803 (Leaf.n 15786 (Leaf.n 15780 (Leaf.n 15776 (Leaf.s 15774) Leaf.e) (Leaf.s 15783)) (Leaf.n 15792 (Leaf.s 15791) (Leaf.s 15800))) (Leaf.n 15820 (Leaf.n 15816 (Leaf.n 15813 (Leaf.s 15810) Leaf.e) (Leaf.s 15818)) (Leaf.n 15822 (Leaf.s 15821) (Leaf.s 15824)))) (Leaf.n 15860 (Leaf.n 15836 (Leaf.n 15833 (Leaf.n 15831 (Leaf.s 15830) Leaf.e) (Leaf.s 15834)) (Leaf.n 15843 (Leaf.s 15840) (Leaf.s 15849))) (Leaf.n 15875 (Leaf.n 15864 (Leaf.n 15863 (Leaf.s 15861) Leaf.e) (Leaf.s 15870)) (Leaf.n 15884 (Leaf.s 15876) (Leaf.s 15885))))))
def branch336_2 : Leaf := (Leaf.n 16014 (Leaf.n 15953 (Leaf.n 15924 (Leaf.n 15908 (Leaf.n 15900 (Leaf.n 15899 (Leaf.s 15896) Leaf.e) (Leaf.s 15906)) (Leaf.n 15920 (Leaf.s 15912) (Leaf.s 15923))) (Leaf.n 15941 (Leaf.n 15931 (Leaf.n 15930 (Leaf.s 15929) Leaf.e) (Leaf.s 15936)) (Leaf.n 15948 (Leaf.s 15945) (Leaf.s 15950)))) (Leaf.n 15990 (Leaf.n 15978 (Leaf.n 15968 (Leaf.n 15966 (Leaf.s 15960) Leaf.e) (Leaf.s 15972)) (Leaf.n 15984 (Leaf.s 15981) (Leaf.s 15986))) (Leaf.n 16004 (Leaf.n 16000 (Leaf.n 15996 (Leaf.s 15995) Leaf.e) (Leaf.s 16001)) (Leaf.n 16010 (Leaf.s 16008) (Leaf.s 16013))))) (Leaf.n 16064 (Leaf.n 16040 (Leaf.n 16029 (Leaf.n 16025 (Leaf.n 16020 (Leaf.s 16016) Leaf.e) (Leaf.s 16028)) (Leaf.n 16034 (Leaf.s 16031) (Leaf.s 16038))) (Leaf.n 16056 (Leaf.n 16049 (Leaf.n 16044 (Leaf.s 16041) Leaf.e) (Leaf.s 16050)) (Leaf.n 16059 (Leaf.s 16058) (Leaf.s 16060)))) (Leaf.n 16091 (Leaf.n 16079 (Leaf.n 16071 (Leaf.n 16070 (Leaf.s 16068) Leaf.e) (Leaf.s 16074)) (Leaf.n 16086 (Leaf.s 16080) (Leaf.s 16090))) (Leaf.n 16101 (Leaf.n 16095 (Leaf.n 16094 (Leaf.s 16092) Leaf.e) (Leaf.s 16100)) (Leaf.n 16106 (Leaf.s 16104) (Leaf.s 16116))))))
def branch336_3 : Leaf := (Leaf.n 16224 (Leaf.n 16176 (Leaf.n 16149 (Leaf.n 16130 (Leaf.n 16125 (Leaf.n 16124 (Leaf.s 16120) Leaf.e) (Leaf.s 16128)) (Leaf.n 16140 (Leaf.s 16136) (Leaf.s 16148))) (Leaf.n 16160 (Leaf.n 16154 (Leaf.n 16152 (Leaf.s 16151) Leaf.e) (Leaf.s 16158)) (Leaf.n 16163 (Leaf.s 16161) (Leaf.s 16170)))) (Leaf.n 16205 (Leaf.n 16188 (Leaf.n 16184 (Leaf.n 16181 (Leaf.s 16179) Leaf.e) (Leaf.s 16185)) (Leaf.n 16194 (Leaf.s 16190) (Leaf.s 16200))) (Leaf.n 16214 (Leaf.n 16211 (Leaf.n 16208 (Leaf.s 16206) Leaf.e) (Leaf.s 16212)) (Leaf.n 16220 (Leaf.s 16218) (Leaf.s 16221))))) (Leaf.n 16284 (Leaf.n 16253 (Leaf.n 16245 (Leaf.n 16239 (Leaf.n 16236 (Leaf.s 16233) Leaf.e) (Leaf.s 16240)) (Leaf.n 16250 (Leaf.s 16248) (Leaf.s 16251))) (Leaf.n 16268 (Leaf.n 16265 (Leaf.n 16260 (Leaf.s 16254) Leaf.e) (Leaf.s 16266)) (Leaf.n 16280 (Leaf.s 16272) (Leaf.s 16281)))) (Leaf.n 16304 (Leaf.n 16293 (Leaf.n 16290 (Leaf.n 16289 (Leaf.s 16286) Leaf.e) (Leaf.s 16292)) (Leaf.n 16301 (Leaf.s 16298) (Leaf.s 16302))) (Leaf.n 16320 (Leaf.n 16310 (Leaf.n 16308 (Leaf.s 16305) Leaf.e) (Leaf.s 16316)) (Leaf.n 16326 (Leaf.s 16323) (Leaf.s 16332))))))
def branch336_4 : Leaf := (Leaf.n 16454 (Leaf.n 16394 (Leaf.n 16359 (Leaf.n 16352 (Leaf.n 16346 (Leaf.n 16344 (Leaf.s 16343) Leaf.e) (Leaf.s 16350)) (Leaf.n 16356 (Leaf.s 16353) (Leaf.s 16358))) (Leaf.n 16380 (Leaf.n 16374 (Leaf.n 16368 (Leaf.s 16360) Leaf.e) (Leaf.s 16376)) (Leaf.n 16389 (Leaf.s 16385) (Leaf.s 16391)))) (Leaf.n 16421 (Leaf.n 16412 (Leaf.n 16401 (Leaf.n 16400 (Leaf.s 16398) Leaf.e) (Leaf.s 16410)) (Leaf.n 16416 (Leaf.s 16415) (Leaf.s 16419))) (Leaf.n 16436 (Leaf.n 16430 (Leaf.n 16428 (Leaf.s 16422) Leaf.e) (Leaf.s 16434)) (Leaf.n 16443 (Leaf.s 16440) (Leaf.s 16446))))) (Leaf.n 16500 (Leaf.n 16478 (Leaf.n 16466 (Leaf.n 16460 (Leaf.n 16458 (Leaf.s 16455) Leaf.e) (Leaf.s 16464)) (Leaf.n 16470 (Leaf.s 16469) (Leaf.s 16472))) (Leaf.n 16491 (Leaf.n 16488 (Leaf.n 16485 (Leaf.s 16484) Leaf.e) (Leaf.s 16490)) (Leaf.n 16496 (Leaf.s 16493) (Leaf.s 16499)))) (Leaf.n 16530 (Leaf.n 16518 (Leaf.n 16512 (Leaf.n 16511 (Leaf.s 16506) Leaf.e) (Leaf.s 16514)) (Leaf.n 16524 (Leaf.s 16520) (Leaf.s 16526))) (Leaf.n 16545 (Leaf.n 16541 (Leaf.n 16536 (Leaf.s 16535) Leaf.e) (Leaf.s 16544)) (Leaf.n 16554 (Leaf.s 16553) (Leaf.s 16556))))))
def branch336_5 : Leaf := (Leaf.n 16674 (Leaf.n 16610 (Leaf.n 16590 (Leaf.n 16575 (Leaf.n 16572 (Leaf.n 16566 (Leaf.s 16560) Leaf.e) (Leaf.s 16574)) (Leaf.n 16580 (Leaf.s 16578) (Leaf.s 16589))) (Leaf.n 16601 (Leaf.n 16596 (Leaf.n 16595 (Leaf.s 16592) Leaf.e) (Leaf.s 16599)) (Leaf.n 16605 (Leaf.s 16604) (Leaf.s 16608)))) (Leaf.n 16650 (Leaf.n 16632 (Leaf.n 16620 (Leaf.n 16614 (Leaf.s 16611) Leaf.e) (Leaf.s 16623)) (Leaf.n 16643 (Leaf.s 16640) (Leaf.s 16644))) (Leaf.n 16665 (Leaf.n 16658 (Leaf.n 16656 (Leaf.s 16655) Leaf.e) (Leaf.s 16664)) (Leaf.n 16671 (Leaf.s 16668) (Leaf.s 16673))))) (Leaf.n 16734 (Leaf.n 16701 (Leaf.n 16688 (Leaf.n 16680 (Leaf.n 16679 (Leaf.s 16676) Leaf.e) (Leaf.s 16686)) (Leaf.n 16695 (Leaf.s 16692) (Leaf.s 16698))) (Leaf.n 16716 (Leaf.n 16710 (Leaf.n 16706 (Leaf.s 16704) Leaf.e) (Leaf.s 16713)) (Leaf.n 16728 (Leaf.s 16724) (Leaf.s 16730)))) (Leaf.n 16760 (Leaf.n 16746 (Leaf.n 16742 (Leaf.n 16740 (Leaf.s 16739) Leaf.e) (Leaf.s 16743)) (Leaf.n 16751 (Leaf.s 16748) (Leaf.s 16752))) (Leaf.n 16773 (Leaf.n 16770 (Leaf.n 16766 (Leaf.s 16764) Leaf.e) (Leaf.s 16772)) (Leaf.n 16781 (Leaf.s 16776) (Leaf.s 16784))))))
def branch336_6 : Leaf := (Leaf.n 16896 (Leaf.n 16839 (Leaf.n 16809 (Leaf.n 16799 (Leaf.n 16794 (Leaf.n 16793 (Leaf.s 16790) Leaf.e) (Leaf.s 16796)) (Leaf.n 16806 (Leaf.s 16800) (Leaf.s 16808))) (Leaf.n 16820 (Leaf.n 16814 (Leaf.n 16812 (Leaf.s 16811) Leaf.e) (Leaf.s 16818)) (Leaf.n 16830 (Leaf.s 16823) (Leaf.s 16836)))) (Leaf.n 16872 (Leaf.n 16856 (Leaf.n 16850 (Leaf.n 16848 (Leaf.s 16844) Leaf.e) (Leaf.s 16851)) (Leaf.n 16866 (Leaf.s 16860) (Leaf.s 16869))) (Leaf.n 16883 (Leaf.n 16878 (Leaf.n 16875 (Leaf.s 16874) Leaf.e) (Leaf.s 16880)) (Leaf.n 16886 (Leaf.s 16884) (Leaf.s 16895))))) (Leaf.n 16952 (Leaf.n 16920 (Leaf.n 16908 (Leaf.n 16904 (Leaf.n 16902 (Leaf.s 16898) Leaf.e) (Leaf.s 16905)) (Leaf.n 16913 (Leaf.s 16910) (Leaf.s 16914))) (Leaf.n 16940 (Leaf.n 16931 (Leaf.n 16928 (Leaf.s 16925) Leaf.e) (Leaf.s 16935)) (Leaf.n 16946 (Leaf.s 16944) (Leaf.s 16950)))) (Leaf.n 16983 (Leaf.n 16968 (Leaf.n 16962 (Leaf.n 16961 (Leaf.s 16955) Leaf.e) (Leaf.s 16965)) (Leaf.n 16974 (Leaf.s 16970) (Leaf.s 16980))) (Leaf.n 17009 (Leaf.n 16998 (Leaf.n 16994 (Leaf.s 16992) Leaf.e) (Leaf.s 17000)) (Leaf.n 17015 (Leaf.s 17010) (Leaf.s 17016))))))
def branch336_7 : Leaf := (Leaf.n 17141 (Leaf.n 17082 (Leaf.n 17063 (Leaf.n 17050 (Leaf.n 17030 (Leaf.n 17028 (Leaf.s 17024) Leaf.e) (Leaf.s 17040)) (Leaf.n 17060 (Leaf.s 17052) (Leaf.s 17061))) (Leaf.n 17073 (Leaf.n 17070 (Leaf.n 17066 (Leaf.s 17064) Leaf.e) (Leaf.s 17072)) (Leaf.n 17078 (Leaf.s 17076) (Leaf.s 17079)))) (Leaf.n 17110 (Leaf.n 17100 (Leaf.n 17088 (Leaf.n 17085 (Leaf.s 17084) Leaf.e) (Leaf.s 17091)) (Leaf.n 17106 (Leaf.s 17105) (Leaf.s 17108))) (Leaf.n 17130 (Leaf.n 17126 (Leaf.n 17120 (Leaf.s 17115) Leaf.e) (Leaf.s 17129)) (Leaf.n 17136 (Leaf.s 17133) (Leaf.s 17138))))) (Leaf.n 17201 (Leaf.n 17163 (Leaf.n 17154 (Leaf.n 17150 (Leaf.n 17148 (Leaf.s 17144) Leaf.e) (Leaf.s 17151)) (Leaf.n 17159 (Leaf.s 17156) (Leaf.s 17160))) (Leaf.n 17184 (Leaf.n 17180 (Leaf.n 17175 (Leaf.s 17168) Leaf.e) (Leaf.s 17183)) (Leaf.n 17192 (Leaf.s 17190) (Leaf.s 17196)))) (Leaf.n 17234 (Leaf.n 17219 (Leaf.n 17214 (Leaf.n 17210 (Leaf.s 17208) Leaf.e) (Leaf.s 17216)) (Leaf.n 17226 (Leaf.s 17220) (Leaf.s 17228))) (Leaf.n 17243 (Leaf.n 17240 (Leaf.n 17238 (Leaf.s 17235) Leaf.e) (Leaf.s 17241)) (Leaf.n 17249 (Leaf.s 17244) (Leaf.s 17250))))))
def branch336_8 : Leaf := (Leaf.n 17360 (Leaf.n 17304 (Leaf.n 17280 (Leaf.n 17268 (Leaf.n 17259 (Leaf.n 17256 (Leaf.s 17255) Leaf.e) (Leaf.s 17262)) (Leaf.n 17271 (Leaf.s 17270) (Leaf.s 17274))) (Leaf.n 17296 (Leaf.n 17294 (Leaf.n 17292 (Leaf.s 17291) Leaf.e) (Leaf.s 17295)) (Leaf.n 17301 (Leaf.s 17300) (Leaf.s 17303)))) (Leaf.n 17334 (Leaf.n 17324 (Leaf.n 17315 (Leaf.n 17310 (Leaf.s 17306) Leaf.e) (Leaf.s 17316)) (Leaf.n 17330 (Leaf.s 17325) (Leaf.s 17333))) (Leaf.n 17343 (Leaf.n 17340 (Leaf.n 17339 (Leaf.s 17336) Leaf.e) (Leaf.s 17342)) (Leaf.n 17351 (Leaf.s 17346) (Leaf.s 17358))))) (Leaf.n 17420 (Leaf.n 17381 (Leaf.n 17376 (Leaf.n 17370 (Leaf.n 17369 (Leaf.s 17364) Leaf.e) (Leaf.s 17373)) (Leaf.n 17379 (Leaf.s 17378) (Leaf.s 17380))) (Leaf.n 17403 (Leaf.n 17400 (Leaf.n 17390 (Leaf.s 17388) Leaf.e) (Leaf.s 17402)) (Leaf.n 17409 (Leaf.s 17408) (Leaf.s 17412)))) (Leaf.n 17444 (Leaf.n 17435 (Leaf.n 17424 (Leaf.n 17423 (Leaf.s 17421) Leaf.e) (Leaf.s 17430)) (Leaf.n 17441 (Leaf.s 17438) (Leaf.s 17442))) (Leaf.n 17460 (Leaf.n 17456 (Leaf.n 17450 (Leaf.s 17448) Leaf.e) (Leaf.s 17459)) (Leaf.n 17472 (Leaf.s 17469) (Leaf.s 17474))))))
def branch336_9 : Leaf := (Leaf.n 17613 (Leaf.n 17549 (Leaf.n 17520 (Leaf.n 17504 (Leaf.n 17490 (Leaf.n 17482 (Leaf.s 17481) Leaf.e) (Leaf.s 17496)) (Leaf.n 17513 (Leaf.s 17511) (Leaf.s 17514))) (Leaf.n 17534 (Leaf.n 17529 (Leaf.n 17526 (Leaf.s 17525) Leaf.e) (Leaf.s 17532)) (Leaf.n 17541 (Leaf.s 17540) (Leaf.s 17544)))) (Leaf.n 17574 (Leaf.n 17558 (Leaf.n 17555 (Leaf.n 17553 (Leaf.s 17550) Leaf.e) (Leaf.s 17556)) (Leaf.n 17568 (Leaf.s 17564) (Leaf.s 17570))) (Leaf.n 17598 (Leaf.n 17580 (Leaf.n 17579 (Leaf.s 17576) Leaf.e) (Leaf.s 17585)) (Leaf.n 17610 (Leaf.s 17600) (Leaf.s 17612))))) (Leaf.n 17664 (Leaf.n 17640 (Leaf.n 17630 (Leaf.n 17625 (Leaf.n 17622 (Leaf.s 17616) Leaf.e) (Leaf.s 17628)) (Leaf.n 17634 (Leaf.s 17633) (Leaf.s 17639))) (Leaf.n 17658 (Leaf.n 17648 (Leaf.n 17646 (Leaf.s 17645) Leaf.e) (Leaf.s 17655)) (Leaf.n 17661 (Leaf.s 17660) (Leaf.s 17663)))) (Leaf.n 17700 (Leaf.n 17681 (Leaf.n 17676 (Leaf.n 17669 (Leaf.s 17666) Leaf.e) (Leaf.s 17680)) (Leaf.n 17690 (Leaf.s 17688) (Leaf.s 17696))) (Leaf.n 17711 (Leaf.n 17709 (Leaf.n 17706 (Leaf.s 17703) Leaf.e) (Leaf.s 17710)) (Leaf.n 17718 (Leaf.s 17712) (Leaf.s 17720))))))
def branch336_10 : Leaf := (Leaf.n 17874 (Leaf.n 17784 (Leaf.n 17756 (Leaf.n 17745 (Leaf.n 17732 (Leaf.n 17730 (Leaf.s 17724) Leaf.e) (Leaf.s 17736)) (Leaf.n 17753 (Leaf.s 17748) (Leaf.s 17754))) (Leaf.n 17768 (Leaf.n 17765 (Leaf.n 17763 (Leaf.s 17760) Leaf.e) (Leaf.s 17766)) (Leaf.n 17772 (Leaf.s 17771) (Leaf.s 17780)))) (Leaf.n 17816 (Leaf.n 17798 (Leaf.n 17795 (Leaf.n 17790 (Leaf.s 17786) Leaf.e) (Leaf.s 17796)) (Leaf.n 17802 (Leaf.s 17801) (Leaf.s 17808))) (Leaf.n 17856 (Leaf.n 17838 (Leaf.n 17835 (Leaf.s 17820) Leaf.e) (Leaf.s 17850)) (Leaf.n 17865 (Leaf.s 17864) (Leaf.s 17873))))) (Leaf.n 17928 (Leaf.n 17900 (Leaf.n 17886 (Leaf.n 17880 (Leaf.n 17879 (Leaf.s 17876) Leaf.e) (Leaf.s 17885)) (Leaf.n 17892 (Leaf.s 17888) (Leaf.s 17898))) (Leaf.n 17919 (Leaf.n 17915 (Leaf.n 17904 (Leaf.s 17901) Leaf.e) (Leaf.s 17918)) (Leaf.n 17922 (Leaf.s 17920) (Leaf.s 17925)))) (Leaf.n 17955 (Leaf.n 17940 (Leaf.n 17936 (Leaf.n 17934 (Leaf.s 17931) Leaf.e) (Leaf.s 17939)) (Leaf.n 17949 (Leaf.s 17948) (Leaf.s 17952))) (Leaf.n 17966 (Leaf.n 17961 (Leaf.n 17960 (Leaf.s 17958) Leaf.e) (Leaf.s 17964)) (Leaf.n 17976 (Leaf.s 17975) (Leaf.s 17981))))))
def branch336_11 : Leaf := (Leaf.n 18110 (Leaf.n 18048 (Leaf.n 18006 (Leaf.n 17999 (Leaf.n 17991 (Leaf.n 17988 (Leaf.s 17984) Leaf.e) (Leaf.s 17996)) (Leaf.n 18003 (Leaf.s 18000) (Leaf.s 18005))) (Leaf.n 18033 (Leaf.n 18030 (Leaf.n 18018 (Leaf.s 18008) Leaf.e) (Leaf.s 18032)) (Leaf.n 18040 (Leaf.s 18036) (Leaf.s 18041)))) (Leaf.n 18078 (Leaf.n 18065 (Leaf.n 18058 (Leaf.n 18054 (Leaf.s 18053) Leaf.e) (Leaf.s 18060)) (Leaf.n 18072 (Leaf.s 18068) (Leaf.s 18075))) (Leaf.n 18096 (Leaf.n 18093 (Leaf.n 18090 (Leaf.s 18080) Leaf.e) (Leaf.s 18095)) (Leaf.n 18104 (Leaf.s 18102) (Leaf.s 18108))))) (Leaf.n 18170 (Leaf.n 18134 (Leaf.n 18126 (Leaf.n 18122 (Leaf.n 18120 (Leaf.s 18114) Leaf.e) (Leaf.s 18125)) (Leaf.n 18131 (Leaf.s 18128) (Leaf.s 18132))) (Leaf.n 18149 (Leaf.n 18145 (Leaf.n 18144 (Leaf.s 18138) Leaf.e) (Leaf.s 18146)) (Leaf.n 18156 (Leaf.s 18153) (Leaf.s 18159)))) (Leaf.n 18216 (Leaf.n 18186 (Leaf.n 18176 (Leaf.n 18174 (Leaf.s 18171) Leaf.e) (Leaf.s 18180)) (Leaf.n 18194 (Leaf.s 18191) (Leaf.s 18200))) (Leaf.n 18234 (Leaf.n 18228 (Leaf.n 18225 (Leaf.s 18224) Leaf.e) (Leaf.s 18233)) (Leaf.n 18239 (Leaf.s 18236) (Leaf.s 18240))))))
def branch336_12 : Leaf := (Leaf.n 18345 (Leaf.n 18293 (Leaf.n 18275 (Leaf.n 18261 (Leaf.n 18258 (Leaf.n 18252 (Leaf.s 18248) Leaf.e) (Leaf.s 18260)) (Leaf.n 18264 (Leaf.s 18263) (Leaf.s 18270))) (Leaf.n 18285 (Leaf.n 18282 (Leaf.n 18281 (Leaf.s 18279) Leaf.e) (Leaf.s 18284)) (Leaf.n 18290 (Leaf.s 18288) (Leaf.s 18291)))) (Leaf.n 18321 (Leaf.n 18308 (Leaf.n 18303 (Leaf.n 18300 (Leaf.s 18299) Leaf.e) (Leaf.s 18306)) (Leaf.n 18314 (Leaf.s 18312) (Leaf.s 18318))) (Leaf.n 18336 (Leaf.n 18330 (Leaf.n 18326 (Leaf.s 18324) Leaf.e) (Leaf.s 18335)) (Leaf.n 18341 (Leaf.s 18338) (Leaf.s 18342))))) (Leaf.n 18408 (Leaf.n 18380 (Leaf.n 18360 (Leaf.n 18354 (Leaf.n 18350 (Leaf.s 18348) Leaf.e) (Leaf.s 18356)) (Leaf.n 18369 (Leaf.s 18368) (Leaf.s 18374))) (Leaf.n 18393 (Leaf.n 18390 (Leaf.n 18389 (Leaf.s 18383) Leaf.e) (Leaf.s 18392)) (Leaf.n 18396 (Leaf.s 18395) (Leaf.s 18404)))) (Leaf.n 18438 (Leaf.n 18426 (Leaf.n 18420 (Leaf.n 18416 (Leaf.s 18410) Leaf.e) (Leaf.s 18423)) (Leaf.n 18432 (Leaf.s 18428) (Leaf.s 18435))) (Leaf.n 18452 (Leaf.n 18449 (Leaf.n 18444 (Leaf.s 18443) Leaf.e) (Leaf.s 18450)) (Leaf.n 18459 (Leaf.s 18456) (Leaf.s 18461))))))
def branch336_13 : Leaf := (Leaf.n 18594 (Leaf.n 18522 (Leaf.n 18496 (Leaf.n 18480 (Leaf.n 18471 (Leaf.n 18468 (Leaf.s 18465) Leaf.e) (Leaf.s 18473)) (Leaf.n 18489 (Leaf.s 18486) (Leaf.s 18492))) (Leaf.n 18509 (Leaf.n 18501 (Leaf.n 18500 (Leaf.s 18498) Leaf.e) (Leaf.s 18506)) (Leaf.n 18512 (Leaf.s 18510) (Leaf.s 18519)))) (Leaf.n 18560 (Leaf.n 18543 (Leaf.n 18530 (Leaf.n 18528 (Leaf.s 18524) Leaf.e) (Leaf.s 18540)) (Leaf.n 18548 (Leaf.s 18546) (Leaf.s 18558))) (Leaf.n 18579 (Leaf.n 18569 (Leaf.n 18564 (Leaf.s 18561) Leaf.e) (Leaf.s 18576)) (Leaf.n 18585 (Leaf.s 18584) (Leaf.s 18590))))) (Leaf.n 18654 (Leaf.n 18621 (Leaf.n 18611 (Leaf.n 18606 (Leaf.n 18600 (Leaf.s 18599) Leaf.e) (Leaf.s 18608)) (Leaf.n 18618 (Leaf.s 18612) (Leaf.s 18620))) (Leaf.n 18638 (Leaf.n 18630 (Leaf.n 18626 (Leaf.s 18624) Leaf.e) (Leaf.s 18636)) (Leaf.n 18648 (Leaf.s 18642) (Leaf.s 18653)))) (Leaf.n 18684 (Leaf.n 18669 (Leaf.n 18666 (Leaf.n 18660 (Leaf.s 18656) Leaf.e) (Leaf.s 18668)) (Leaf.n 18680 (Leaf.s 18678) (Leaf.s 18681))) (Leaf.n 18704 (Leaf.n 18696 (Leaf.n 18690 (Leaf.s 18689) Leaf.e) (Leaf.s 18698)) (Leaf.n 18720 (Leaf.s 18711) (Leaf.s 18723))))))
def branch336_14 : Leaf := (Leaf.n 18849 (Leaf.n 18788 (Leaf.n 18758 (Leaf.n 18746 (Leaf.n 18741 (Leaf.n 18738 (Leaf.s 18734) Leaf.e) (Leaf.s 18744)) (Leaf.n 18753 (Leaf.s 18750) (Leaf.s 18755))) (Leaf.n 18780 (Leaf.n 18773 (Leaf.n 18768 (Leaf.s 18764) Leaf.e) (Leaf.s 18774)) (Leaf.n 18785 (Leaf.s 18783) (Leaf.s 18786)))) (Leaf.n 18816 (Leaf.n 18800 (Leaf.n 18794 (Leaf.n 18792 (Leaf.s 18789) Leaf.e) (Leaf.s 18795)) (Leaf.n 18809 (Leaf.s 18803) (Leaf.s 18810))) (Leaf.n 18840 (Leaf.n 18828 (Leaf.n 18824 (Leaf.s 18821) Leaf.e) (Leaf.s 18831)) (Leaf.n 18846 (Leaf.s 18845) (Leaf.s 18848))))) (Leaf.n 18923 (Leaf.n 18890 (Leaf.n 18872 (Leaf.n 18864 (Leaf.n 18860 (Leaf.s 18858) Leaf.e) (Leaf.s 18870)) (Leaf.n 18876 (Leaf.s 18873) (Leaf.s 18882))) (Leaf.n 18906 (Leaf.n 18900 (Leaf.n 18899 (Leaf.s 18891) Leaf.e) (Leaf.s 18905)) (Leaf.n 18915 (Leaf.s 18908) (Leaf.s 18920)))) (Leaf.n 18944 (Leaf.n 18935 (Leaf.n 18930 (Leaf.n 18926 (Leaf.s 18924) Leaf.e) (Leaf.s 18932)) (Leaf.n 18939 (Leaf.s 18936) (Leaf.s 18942))) (Leaf.n 18960 (Leaf.n 18954 (Leaf.n 18953 (Leaf.s 18948) Leaf.e) (Leaf.s 18956)) (Leaf.n 18974 (Leaf.s 18972) (Leaf.s 18975))))))
def branch336_15 : Leaf := (Leaf.n 19104 (Leaf.n 19034 (Leaf.n 19000 (Leaf.n 18993 (Leaf.n 18983 (Leaf.n 18981 (Leaf.s 18980) Leaf.e) (Leaf.s 18984)) (Leaf.n 18996 (Leaf.s 18995) (Leaf.s 18998))) (Leaf.n 19023 (Leaf.n 19010 (Leaf.n 19008 (Leaf.s 19005) Leaf.e) (Leaf.s 19019)) (Leaf.n 19026 (Leaf.s 19024) (Leaf.s 19032)))) (Leaf.n 19080 (Leaf.n 19059 (Leaf.n 19044 (Leaf.n 19041 (Leaf.s 19040) Leaf.e) (Leaf.s 19056)) (Leaf.n 19074 (Leaf.s 19064) (Leaf.s 19076))) (Leaf.n 19092 (Leaf.n 19088 (Leaf.n 19083 (Leaf.s 19082) Leaf.e) (Leaf.s 19091)) (Leaf.n 19098 (Leaf.s 19094) (Leaf.s 19100))))) (Leaf.n 19163 (Leaf.n 19130 (Leaf.n 19116 (Leaf.n 19110 (Leaf.n 19109 (Leaf.s 19106) Leaf.e) (Leaf.s 19115)) (Leaf.n 19119 (Leaf.s 19118) (Leaf.s 19124))) (Leaf.n 19151 (Leaf.n 19143 (Leaf.n 19140 (Leaf.s 19136) Leaf.e) (Leaf.s 19149)) (Leaf.n 19158 (Leaf.s 19152) (Leaf.s 19160)))) (Leaf.n 19196 (Leaf.n 19176 (Leaf.n 19170 (Leaf.n 19166 (Leaf.s 19164) Leaf.e) (Leaf.s 19175)) (Leaf.n 19185 (Leaf.s 19184) (Leaf.s 19188))) (Leaf.n 19215 (Leaf.n 19206 (Leaf.s 19200) (Leaf.s 19208)) (Leaf.n 19224 (Leaf.s 19223) (Leaf.s 19226))))))
def branch336_16 : Leaf := (Leaf.n 19373 (Leaf.n 19310 (Leaf.n 19280 (Leaf.n 19271 (Leaf.n 19256 (Leaf.n 19250 (Leaf.s 19230) Leaf.e) (Leaf.s 19260)) (Leaf.n 19274 (Leaf.s 19272) (Leaf.s 19278))) (Leaf.n 19301 (Leaf.n 19292 (Leaf.n 19284 (Leaf.s 19283) Leaf.e) (Leaf.s 19296)) (Leaf.n 19305 (Leaf.s 19304) (Leaf.s 19306)))) (Leaf.n 19338 (Leaf.n 19326 (Leaf.n 19320 (Leaf.n 19319 (Leaf.s 19314) Leaf.e) (Leaf.s 19325)) (Leaf.n 19334 (Leaf.s 19332) (Leaf.s 19335))) (Leaf.n 19356 (Leaf.n 19353 (Leaf.n 19349 (Leaf.s 19346) Leaf.e) (Leaf.s 19355)) (Leaf.n 19364 (Leaf.s 19361) (Leaf.s 19368))))) (Leaf.n 19433 (Leaf.n 19400 (Leaf.n 19391 (Leaf.n 19383 (Leaf.n 19376 (Leaf.s 19374) Leaf.e) (Leaf.s 19388)) (Leaf.n 19395 (Leaf.s 19392) (Leaf.s 19398))) (Leaf.n 19419 (Leaf.n 19410 (Leaf.n 19404 (Leaf.s 19401) Leaf.e) (Leaf.s 19416)) (Leaf.n 19425 (Leaf.s 19422) (Leaf.s 19430)))) (Leaf.n 19476 (Leaf.n 19458 (Leaf.n 19445 (Leaf.n 19440 (Leaf.s 19436) Leaf.e) (Leaf.s 19451)) (Leaf.n 19461 (Leaf.s 19460) (Leaf.s 19466))) (Leaf.n 19496 (Leaf.n 19485 (Leaf.n 19482 (Leaf.s 19479) Leaf.e) (Leaf.s 19488)) (Leaf.n 19509 (Leaf.s 19500) (Leaf.s 19511))))))
def branch336_17 : Leaf := (Leaf.n 19646 (Leaf.n 19569 (Leaf.n 19548 (Leaf.n 19532 (Leaf.n 19523 (Leaf.n 19521 (Leaf.s 19520) Leaf.e) (Leaf.s 19530)) (Leaf.n 19539 (Leaf.s 19536) (Leaf.s 19544))) (Leaf.n 19559 (Leaf.n 19553 (Leaf.n 19551 (Leaf.s 19550) Leaf.e) (Leaf.s 19556)) (Leaf.n 19566 (Leaf.s 19560) (Leaf.s 19568)))) (Leaf.n 19604 (Leaf.n 19590 (Leaf.n 19581 (Leaf.n 19580 (Leaf.s 19578) Leaf.e) (Leaf.s 19584)) (Leaf.n 19596 (Leaf.s 19595) (Leaf.s 19599))) (Leaf.n 19619 (Leaf.n 19614 (Leaf.n 19613 (Leaf.s 19608) Leaf.e) (Leaf.s 19616)) (Leaf.n 19625 (Leaf.s 19620) (Leaf.s 19640))))) (Leaf.n 19716 (Leaf.n 19683 (Leaf.n 19664 (Leaf.n 19658 (Leaf.n 19656 (Leaf.s 19650) Leaf.e) (Leaf.s 19661)) (Leaf.n 19671 (Leaf.s 19670) (Leaf.s 19679))) (Leaf.n 19704 (Leaf.n 19688 (Leaf.n 19686 (Leaf.s 19685) Leaf.e) (Leaf.s 19691)) (Leaf.n 19710 (Leaf.s 19709) (Leaf.s 19712)))) (Leaf.n 19781 (Leaf.n 19754 (Leaf.n 19734 (Leaf.n 19730 (Leaf.s 19719) Leaf.e) (Leaf.s 19740)) (Leaf.n 19776 (Leaf.s 19755) (Leaf.s 19778))) (Leaf.n 19818 (Leaf.n 19808 (Leaf.n 19800 (Leaf.s 19784) Leaf.e) (Leaf.s 19815)) (Leaf.n 19832 (Leaf.s 19826) (Leaf.s 19856))))))
def branch336_18 : Leaf := (Leaf.n 20061 (Leaf.n 19952 (Leaf.n 19914 (Leaf.n 19889 (Leaf.n 19880 (Leaf.n 19872 (Leaf.s 19866) Leaf.e) (Leaf.s 19884)) (Leaf.n 19895 (Leaf.s 19890) (Leaf.s 19910))) (Leaf.n 19938 (Leaf.n 19931 (Leaf.n 19926 (Leaf.s 19920) Leaf.e) (Leaf.s 19934)) (Leaf.n 19944 (Leaf.s 19940) (Leaf.s 19950)))) (Leaf.n 20010 (Leaf.n 19998 (Leaf.n 19992 (Leaf.n 19976 (Leaf.s 19968) Leaf.e) (Leaf.s 19994)) (Leaf.n 20004 (Leaf.s 20000) (Leaf.s 20006))) (Leaf.n 20042 (Leaf.n 20019 (Leaf.n 20016 (Leaf.s 20015) Leaf.e) (Leaf.s 20034)) (Leaf.n 20052 (Leaf.s 20046) (Leaf.s 20055))))) (Leaf.n 20175 (Leaf.n 20120 (Leaf.n 20094 (Leaf.n 20076 (Leaf.n 20072 (Leaf.s 20064) Leaf.e) (Leaf.s 20088)) (Leaf.n 20106 (Leaf.s 20096) (Leaf.s 20114))) (Leaf.n 20150 (Leaf.n 20132 (Leaf.n 20130 (Leaf.s 20126) Leaf.e) (Leaf.s 20144)) (Leaf.n 20160 (Leaf.s 20154) (Leaf.s 20171)))) (Leaf.n 20249 (Leaf.n 20232 (Leaf.n 20196 (Leaf.n 20180 (Leaf.s 20178) Leaf.e) (Leaf.s 20216)) (Leaf.n 20240 (Leaf.s 20235) (Leaf.s 20246))) (Leaf.n 20280 (Leaf.n 20264 (Leaf.n 20259 (Leaf.s 20250) Leaf.e) (Leaf.s 20279)) (Leaf.n 20288 (Leaf.s 20286) (Leaf.s 20304))))))
def branch336_19 : Leaf := (Leaf.n 20592 (Leaf.n 20448 (Leaf.n 20385 (Leaf.n 20360 (Leaf.n 20346 (Leaf.n 20340 (Leaf.s 20328) Leaf.e) (Leaf.s 20354)) (Leaf.n 20378 (Leaf.s 20370) (Leaf.s 20379))) (Leaf.n 20420 (Leaf.n 20411 (Leaf.n 20400 (Leaf.s 20394) Leaf.e) (Leaf.s 20412)) (Leaf.n 20426 (Leaf.s 20424) (Leaf.s 20436)))) (Leaf.n 20511 (Leaf.n 20480 (Leaf.n 20466 (Leaf.n 20460 (Leaf.s 20451) Leaf.e) (Leaf.s 20474)) (Leaf.n 20490 (Leaf.s 20486) (Leaf.s 20496))) (Leaf.n 20571 (Leaf.n 20556 (Leaf.n 20540 (Leaf.s 20520) Leaf.e) (Leaf.s 20565)) (Leaf.n 20582 (Leaf.s 20580) (Leaf.s 20589))))) (Leaf.n 20706 (Leaf.n 20634 (Leaf.n 20616 (Leaf.n 20608 (Leaf.n 20601 (Leaf.s 20600) Leaf.e) (Leaf.s 20615)) (Leaf.n 20628 (Leaf.s 20622) (Leaf.s 20631))) (Leaf.n 20694 (Leaf.n 20664 (Leaf.n 20649 (Leaf.s 20640) Leaf.e) (Leaf.s 20690)) (Leaf.n 20700 (Leaf.s 20696) (Leaf.s 20705)))) (Leaf.n 20770 (Leaf.n 20756 (Leaf.n 20745 (Leaf.n 20736 (Leaf.s 20721) Leaf.e) (Leaf.s 20750)) (Leaf.n 20760 (Leaf.s 20759) (Leaf.s 20769))) (Leaf.n 20805 (Leaf.n 20800 (Leaf.n 20796 (Leaf.s 20790) Leaf.e) (Leaf.s 20804)) (Leaf.n 20810 (Leaf.s 20808) (Leaf.s 20838))))))
def branch336_20 : Leaf := (Leaf.n 21104 (Leaf.n 20976 (Leaf.n 20912 (Leaf.n 20888 (Leaf.n 20868 (Leaf.n 20864 (Leaf.s 20859) Leaf.e) (Leaf.s 20880)) (Leaf.n 20904 (Leaf.s 20900) (Leaf.s 20906))) (Leaf.n 20951 (Leaf.n 20925 (Leaf.n 20924 (Leaf.s 20916) Leaf.e) (Leaf.s 20946)) (Leaf.n 20960 (Leaf.s 20952) (Leaf.s 20970)))) (Leaf.n 21036 (Leaf.n 21024 (Leaf.n 21006 (Leaf.n 21000 (Leaf.s 20984) Leaf.e) (Leaf.s 21011)) (Leaf.n 21032 (Leaf.s 21030) (Leaf.s 21035))) (Leaf.n 21078 (Leaf.n 21060 (Leaf.n 21054 (Leaf.s 21041) Leaf.e) (Leaf.s 21069)) (Leaf.n 21090 (Leaf.s 21089) (Leaf.s 21096))))) (Leaf.n 21204 (Leaf.n 21161 (Leaf.n 21141 (Leaf.n 21120 (Leaf.n 21114 (Leaf.s 21110) Leaf.e) (Leaf.s 21140)) (Leaf.n 21149 (Leaf.s 21146) (Leaf.s 21150))) (Leaf.n 21182 (Leaf.n 21176 (Leaf.n 21168 (Leaf.s 21165) Leaf.e) (Leaf.s 21179)) (Leaf.n 21192 (Leaf.s 21186) (Leaf.s 21195)))) (Leaf.n 21248 (Leaf.n 21230 (Leaf.n 21221 (Leaf.n 21216 (Leaf.s 21210) Leaf.e) (Leaf.s 21222)) (Leaf.n 21236 (Leaf.s 21234) (Leaf.s 21240))) (Leaf.n 21320 (Leaf.n 21288 (Leaf.n 21284 (Leaf.s 21264) Leaf.e) (Leaf.s 21312)) (Leaf.n 21336 (Leaf.s 21330) (Leaf.s 21344))))))
def branch336_21 : Leaf := (Leaf.n 21695 (Leaf.n 21488 (Leaf.n 21426 (Leaf.n 21396 (Leaf.n 21384 (Leaf.n 21371 (Leaf.s 21368) Leaf.e) (Leaf.s 21386)) (Leaf.n 21414 (Leaf.s 21410) (Leaf.s 21420))) (Leaf.n 21450 (Leaf.n 21440 (Leaf.n 21438 (Leaf.s 21429) Leaf.e) (Leaf.s 21449)) (Leaf.n 21476 (Leaf.s 21464) (Leaf.s 21480)))) (Leaf.n 21588 (Leaf.n 21528 (Leaf.n 21520 (Leaf.n 21501 (Leaf.s 21489) Leaf.e) (Leaf.s 21525)) (Leaf.n 21566 (Leaf.s 21531) (Leaf.s 21579))) (Leaf.n 21654 (Leaf.n 21620 (Leaf.n 21608 (Leaf.s 21600) Leaf.e) (Leaf.s 21624)) (Leaf.n 21660 (Leaf.s 21656) (Leaf.s 21690))))) (Leaf.n 22020 (Leaf.n 21860 (Leaf.n 21800 (Leaf.n 21760 (Leaf.n 21750 (Leaf.s 21720) Leaf.e) (Leaf.s 21786)) (Leaf.n 21810 (Leaf.s 21806) (Leaf.s 21816))) (Leaf.n 21960 (Leaf.n 21896 (Leaf.n 21894 (Leaf.s 21876) Leaf.e) (Leaf.s 21924)) (Leaf.n 21996 (Leaf.s 21981) (Leaf.s 22008)))) (Leaf.n 22124 (Leaf.n 22079 (Leaf.n 22056 (Leaf.n 22050 (Leaf.s 22032) Leaf.e) (Leaf.s 22064)) (Leaf.n 22094 (Leaf.s 22080) (Leaf.s 22100))) (Leaf.n 22160 (Leaf.n 22154 (Leaf.n 22139 (Leaf.s 22134) Leaf.e) (Leaf.s 22155)) (Leaf.n 22184 (Leaf.s 22176) (Leaf.s 22191))))))
def branch336_22 : Leaf := (Leaf.n 22745 (Leaf.n 22439 (Leaf.n 22320 (Leaf.n 22256 (Leaf.n 22232 (Leaf.n 22224 (Leaf.s 22208) Leaf.e) (Leaf.s 22250)) (Leaf.n 22272 (Leaf.s 22260) (Leaf.s 22281))) (Leaf.n 22400 (Leaf.n 22376 (Leaf.n 22368 (Leaf.s 22338) Leaf.e) (Leaf.s 22386)) (Leaf.n 22418 (Leaf.s 22410) (Leaf.s 22424)))) (Leaf.n 22586 (Leaf.n 22512 (Leaf.n 22464 (Leaf.n 22448 (Leaf.s 22440) Leaf.e) (Leaf.s 22476)) (Leaf.n 22576 (Leaf.s 22530) (Leaf.s 22580))) (Leaf.n 22646 (Leaf.n 22640 (Leaf.n 22629 (Leaf.s 22616) Leaf.e) (Leaf.s 22644)) (Leaf.n 22659 (Leaf.s 22650) (Leaf.s 22680))))) (Leaf.n 22950 (Leaf.n 22860 (Leaf.n 22820 (Leaf.n 22776 (Leaf.n 22761 (Leaf.s 22748) Leaf.e) (Leaf.s 22794)) (Leaf.n 22842 (Leaf.s 22836) (Leaf.s 22848))) (Leaf.n 22914 (Leaf.n 22904 (Leaf.n 22872 (Leaf.s 22868) Leaf.e) (Leaf.s 22908)) (Leaf.n 22926 (Leaf.s 22920) (Leaf.s 22946)))) (Leaf.n 23076 (Leaf.n 23036 (Leaf.n 23010 (Leaf.n 23004 (Leaf.s 22989) Leaf.e) (Leaf.s 23030)) (Leaf.n 23048 (Leaf.s 23040) (Leaf.s 23049))) (Leaf.n 23136 (Leaf.n 23100 (Leaf.n 23096 (Leaf.s 23084) Leaf.e) (Leaf.s 23130)) (Leaf.n 23184 (Leaf.s 23168) (Leaf.s 23210))))))
def branch336_23 : Leaf := (Leaf.n 23730 (Leaf.n 23409 (Leaf.n 23328 (Leaf.n 23280 (Leaf.n 23249 (Leaf.n 23244 (Leaf.s 23232) Leaf.e) (Leaf.s 23274)) (Leaf.n 23320 (Leaf.s 23310) (Leaf.s 23324))) (Leaf.n 23370 (Leaf.n 23361 (Leaf.n 23340 (Leaf.s 23338) Leaf.e) (Leaf.s 23364)) (Leaf.n 23390 (Leaf.s 23384) (Leaf.s 23400)))) (Leaf.n 23548 (Leaf.n 23472 (Leaf.n 23432 (Leaf.n 23426 (Leaf.s 23424) Leaf.e) (Leaf.s 23466)) (Leaf.n 23510 (Leaf.s 23490) (Leaf.s 23520))) (Leaf.n 23634 (Leaf.n 23610 (Leaf.n 23568 (Leaf.s 23562) Leaf.e) (Leaf.s 23616)) (Leaf.n 23709 (Leaf.s 23688) (Leaf.s 23720))))) (Leaf.n 24081 (Leaf.n 23934 (Leaf.n 23840 (Leaf.n 23766 (Leaf.n 23760 (Leaf.s 23744) Leaf.e) (Leaf.s 23816)) (Leaf.n 23868 (Leaf.s 23856) (Leaf.s 23874))) (Leaf.n 24024 (Leaf.n 24000 (Leaf.n 23988 (Leaf.s 23940) Leaf.e) (Leaf.s 24012)) (Leaf.n 24065 (Leaf.s 24030) (Leaf.s 24072)))) (Leaf.n 24236 (Leaf.n 24176 (Leaf.n 24120 (Leaf.n 24102 (Leaf.s 24096) Leaf.e) (Leaf.s 24160)) (Leaf.n 24200 (Leaf.s 24192) (Leaf.s 24206))) (Leaf.n 24336 (Leaf.n 24312 (Leaf.s 24288) (Leaf.s 24320)) (Leaf.n 24360 (Leaf.s 24354) (Leaf.s 24384))))))
def branch336_24 : Leaf := (Leaf.n 25166 (Leaf.n 24786 (Leaf.n 24640 (Leaf.n 24560 (Leaf.n 24528 (Leaf.n 24476 (Leaf.s 24440) Leaf.e) (Leaf.s 24540)) (Leaf.n 24600 (Leaf.s 24570) (Leaf.s 24624))) (Leaf.n 24716 (Leaf.n 24698 (Leaf.n 24696 (Leaf.s 24660) Leaf.e) (Leaf.s 24704)) (Leaf.n 24753 (Leaf.s 24720) (Leaf.s 24768)))) (Leaf.n 24992 (Leaf.n 24920 (Leaf.n 24840 (Leaf.n 24824 (Leaf.s 24816) Leaf.e) (Leaf.s 24900)) (Leaf.n 24936 (Leaf.s 24921) (Leaf.s 24960))) (Leaf.n 25026 (Leaf.n 25010 (Leaf.n 25004 (Leaf.s 24996) Leaf.e) (Leaf.s 25016)) (Leaf.n 25080 (Leaf.s 25064) (Leaf.s 25088))))) (Leaf.n 25446 (Leaf.n 25272 (Leaf.n 25220 (Leaf.n 25212 (Leaf.n 25194 (Leaf.s 25191) Leaf.e) (Leaf.s 25218)) (Leaf.n 25251 (Leaf.s 25224) (Leaf.s 25254))) (Leaf.n 25380 (Leaf.n 25304 (Leaf.n 25299 (Leaf.s 25296) Leaf.e) (Leaf.s 25344)) (Leaf.n 25416 (Leaf.s 25410) (Leaf.s 25436)))) (Leaf.n 25608 (Leaf.n 25536 (Leaf.n 25512 (Leaf.n 25500 (Leaf.s 25496) Leaf.e) (Leaf.s 25532)) (Leaf.n 25560 (Leaf.s 25554) (Leaf.s 25599))) (Leaf.n 25724 (Leaf.n 25704 (Leaf.n 25680 (Leaf.s 25628) Leaf.e) (Leaf.s 25719)) (Leaf.n 25736 (Leaf.s 25730) (Leaf.s 25740))))))
def branch336_25 : Leaf := (Leaf.n 26384 (Leaf.n 26088 (Leaf.n 25938 (Leaf.n 25860 (Leaf.n 25800 (Leaf.n 25796 (Leaf.s 25776) Leaf.e) (Leaf.s 25850)) (Leaf.n 25872 (Leaf.s 25866) (Leaf.s 25920))) (Leaf.n 26048 (Leaf.n 26004 (Leaf.n 26000 (Leaf.s 25970) Leaf.e) (Leaf.s 26040)) (Leaf.n 26076 (Leaf.s 26072) (Leaf.s 26080)))) (Leaf.n 26264 (Leaf.n 26180 (Leaf.n 26136 (Leaf.n 26106 (Leaf.s 26100) Leaf.e) (Leaf.s 26150)) (Leaf.n 26240 (Leaf.s 26208) (Leaf.s 26244))) (Leaf.n 26352 (Leaf.n 26320 (Leaf.n 26312 (Leaf.s 26271) Leaf.e) (Leaf.s 26336)) (Leaf.n 26376 (Leaf.s 26360) (Leaf.s 26378))))) (Leaf.n 26816 (Leaf.n 26580 (Leaf.n 26450 (Leaf.n 26418 (Leaf.n 26406 (Leaf.s 26400) Leaf.e) (Leaf.s 26430)) (Leaf.n 26520 (Leaf.s 26472) (Leaf.s 26574))) (Leaf.n 26726 (Leaf.n 26660 (Leaf.n 26619 (Leaf.s 26586) Leaf.e) (Leaf.s 26688)) (Leaf.n 26772 (Leaf.s 26730) (Leaf.s 26796)))) (Leaf.n 27104 (Leaf.n 26972 (Leaf.n 26880 (Leaf.n 26828 (Leaf.s 26820) Leaf.e) (Leaf.s 26924)) (Leaf.n 27060 (Leaf.s 26996) (Leaf.s 27090))) (Leaf.n 27210 (Leaf.n 27170 (Leaf.n 27144 (Leaf.s 27108) Leaf.e) (Leaf.s 27200)) (Leaf.n 27224 (Leaf.s 27216) (Leaf.s 27258))))))
def branch336_26 : Leaf := (Leaf.n 28020 (Leaf.n 27606 (Leaf.n 27512 (Leaf.n 27450 (Leaf.n 27356 (Leaf.n 27336 (Leaf.s 27300) Leaf.e) (Leaf.s 27416)) (Leaf.n 27491 (Leaf.s 27456) (Leaf.s 27504))) (Leaf.n 27552 (Leaf.n 27536 (Leaf.n 27530 (Leaf.s 27522) Leaf.e) (Leaf.s 27540)) (Leaf.n 27585 (Leaf.s 27584) (Leaf.s 27594)))) (Leaf.n 27836 (Leaf.n 27720 (Leaf.n 27678 (Leaf.n 27669 (Leaf.s 27648) Leaf.e) (Leaf.s 27714)) (Leaf.n 27740 (Leaf.s 27738) (Leaf.s 27824))) (Leaf.n 27921 (Leaf.n 27896 (Leaf.n 27860 (Leaf.s 27840) Leaf.e) (Leaf.s 27900)) (Leaf.n 27960 (Leaf.s 27948) (Leaf.s 28000))))) (Leaf.n 28441 (Leaf.n 28250 (Leaf.n 28160 (Leaf.n 28080 (Leaf.n 28056 (Leaf.s 28050) Leaf.e) (Leaf.s 28130)) (Leaf.n 28224 (Leaf.s 28200) (Leaf.s 28236))) (Leaf.n 28380 (Leaf.n 28336 (Leaf.n 28314 (Leaf.s 28290) Leaf.e) (Leaf.s 28356)) (Leaf.n 28416 (Leaf.s 28404) (Leaf.s 28424)))) (Leaf.n 28796 (Leaf.n 28650 (Leaf.n 28569 (Leaf.n 28560 (Leaf.s 28480) Leaf.e) (Leaf.s 28586)) (Leaf.n 28680 (Leaf.s 28674) (Leaf.s 28772))) (Leaf.n 28890 (Leaf.n 28844 (Leaf.n 28820 (Leaf.s 28800) Leaf.e) (Leaf.s 28848)) (Leaf.n 28940 (Leaf.s 28896) (Leaf.s 28952))))))
def branch336_27 : Leaf := (Leaf.n 29825 (Leaf.n 29456 (Leaf.n 29160 (Leaf.n 29096 (Leaf.n 29024 (Leaf.n 29016 (Leaf.s 28980) Leaf.e) (Leaf.s 29036)) (Leaf.n 29120 (Leaf.s 29106) (Leaf.s 29121))) (Leaf.n 29322 (Leaf.n 29226 (Leaf.n 29220 (Leaf.s 29210) Leaf.e) (Leaf.s 29232)) (Leaf.n 29394 (Leaf.s 29370) (Leaf.s 29400)))) (Leaf.n 29636 (Leaf.n 29600 (Leaf.n 29556 (Leaf.n 29546 (Leaf.s 29541) Leaf.e) (Leaf.s 29592)) (Leaf.n 29616 (Leaf.s 29610) (Leaf.s 29624))) (Leaf.n 29736 (Leaf.n 29688 (Leaf.n 29684 (Leaf.s 29640) Leaf.e) (Leaf.s 29700)) (Leaf.n 29760 (Leaf.s 29744) (Leaf.s 29810))))) (Leaf.n 30210 (Leaf.n 30014 (Leaf.n 29904 (Leaf.n 29889 (Leaf.n 29876 (Leaf.s 29832) Leaf.e) (Leaf.s 29898)) (Leaf.n 29916 (Leaf.s 29912) (Leaf.s 30000))) (Leaf.n 30144 (Leaf.n 30050 (Leaf.n 30038 (Leaf.s 30024) Leaf.e) (Leaf.s 30114)) (Leaf.n 30171 (Leaf.s 30152) (Leaf.s 30176)))) (Leaf.n 30576 (Leaf.n 30360 (Leaf.n 30324 (Leaf.n 30268 (Leaf.s 30240) Leaf.e) (Leaf.s 30336)) (Leaf.n 30528 (Leaf.s 30381) (Leaf.s 30549))) (Leaf.n 30780 (Leaf.n 30660 (Leaf.n 30630 (Leaf.s 30624) Leaf.e) (Leaf.s 30680)) (Leaf.n 30828 (Leaf.s 30810) (Leaf.s 30864))))))
def branch336_28 : Leaf := (Leaf.n 32186 (Leaf.n 31536 (Leaf.n 31200 (Leaf.n 31040 (Leaf.n 30930 (Leaf.n 30888 (Leaf.s 30884) Leaf.e) (Leaf.s 30968)) (Leaf.n 31136 (Leaf.s 31116) (Leaf.s 31176))) (Leaf.n 31364 (Leaf.n 31316 (Leaf.n 31248 (Leaf.s 31218) Leaf.e) (Leaf.s 31320)) (Leaf.n 31458 (Leaf.s 31436) (Leaf.s 31491)))) (Leaf.n 31914 (Leaf.n 31752 (Leaf.n 31610 (Leaf.n 31590 (Leaf.s 31548) Leaf.e) (Leaf.s 31656)) (Leaf.n 31800 (Leaf.s 31766) (Leaf.s 31850))) (Leaf.n 31974 (Leaf.n 31928 (Leaf.n 31926 (Leaf.s 31922) Leaf.e) (Leaf.s 31956)) (Leaf.n 32144 (Leaf.s 32016) (Leaf.s 32184))))) (Leaf.n 32750 (Leaf.n 32472 (Leaf.n 32372 (Leaf.n 32316 (Leaf.n 32280 (Leaf.s 32256) Leaf.e) (Leaf.s 32358)) (Leaf.n 32384 (Leaf.s 32382) (Leaf.s 32448))) (Leaf.n 32640 (Leaf.n 32580 (Leaf.n 32544 (Leaf.s 32480) Leaf.e) (Leaf.s 32628)) (Leaf.n 32718 (Leaf.s 32712) (Leaf.s 32742)))) (Leaf.n 32970 (Leaf.n 32868 (Leaf.n 32781 (Leaf.n 32778 (Leaf.s 32760) Leaf.e) (Leaf.s 32844)) (Leaf.n 32946 (Leaf.s 32880) (Leaf.s 32960))) (Leaf.n 33290 (Leaf.n 33120 (Leaf.n 33068 (Leaf.s 33000) Leaf.e) (Leaf.s 33210)) (Leaf.n 33369 (Leaf.s 33366) (Leaf.s 33440))))))
def branch336_29 : Leaf := (Leaf.n 35280 (Leaf.n 34260 (Leaf.n 33870 (Leaf.n 33660 (Leaf.n 33564 (Leaf.n 33536 (Leaf.s 33534) Leaf.e) (Leaf.s 33594)) (Leaf.n 33800 (Leaf.s 33696) (Leaf.s 33840))) (Leaf.n 34104 (Leaf.n 33996 (Leaf.n 33930 (Leaf.s 33920) Leaf.e) (Leaf.s 34010)) (Leaf.n 34232 (Leaf.s 34200) (Leaf.s 34244)))) (Leaf.n 34916 (Leaf.n 34656 (Leaf.n 34398 (Leaf.n 34370 (Leaf.s 34356) Leaf.e) (Leaf.s 34560)) (Leaf.n 34736 (Leaf.s 34704) (Leaf.s 34848))) (Leaf.n 35160 (Leaf.n 35060 (Leaf.n 35040 (Leaf.s 34920) Leaf.e) (Leaf.s 35088)) (Leaf.n 35196 (Leaf.s 35190) (Leaf.s 35250))))) (Leaf.n 36111 (Leaf.n 35616 (Leaf.n 35484 (Leaf.n 35420 (Leaf.n 35331 (Leaf.s 35328) Leaf.e) (Leaf.s 35456)) (Leaf.n 35511 (Leaf.s 35499) (Leaf.s 35580))) (Leaf.n 35964 (Leaf.n 35796 (Leaf.n 35712 (Leaf.s 35640) Leaf.e) (Leaf.s 35831)) (Leaf.n 35970 (Leaf.s 35966) (Leaf.s 36050)))) (Leaf.n 36519 (Leaf.n 36360 (Leaf.n 36246 (Leaf.n 36176 (Leaf.s 36114) Leaf.e) (Leaf.s 36260)) (Leaf.n 36444 (Leaf.s 36386) (Leaf.s 36504))) (Leaf.n 36836 (Leaf.n 36818 (Leaf.n 36566 (Leaf.s 36530) Leaf.e) (Leaf.s 36824)) (Leaf.n 36864 (Leaf.s 36840) (Leaf.s 36890))))))
def branch336_30 : Leaf := (Leaf.n 39120 (Leaf.n 38280 (Leaf.n 37610 (Leaf.n 37349 (Leaf.n 37311 (Leaf.n 37296 (Leaf.s 37260) Leaf.e) (Leaf.s 37320)) (Leaf.n 37479 (Leaf.s 37464) (Leaf.s 37596))) (Leaf.n 37800 (Leaf.n 37674 (Leaf.n 37668 (Leaf.s 37664) Leaf.e) (Leaf.s 37700)) (Leaf.n 38016 (Leaf.s 37962) (Leaf.s 38240)))) (Leaf.n 38610 (Leaf.n 38400 (Leaf.n 38346 (Leaf.n 38340 (Leaf.s 38304) Leaf.e) (Leaf.s 38376)) (Leaf.n 38540 (Leaf.s 38456) (Leaf.s 38568))) (Leaf.n 38919 (Leaf.n 38864 (Leaf.n 38832 (Leaf.s 38784) Leaf.e) (Leaf.s 38880)) (Leaf.n 39000 (Leaf.s 38946) (Leaf.s 39114))))) (Leaf.n 40230 (Leaf.n 39696 (Leaf.n 39474 (Leaf.n 39338 (Leaf.n 39312 (Leaf.s 39160) Leaf.e) (Leaf.s 39368)) (Leaf.n 39680 (Leaf.s 39639) (Leaf.s 39690))) (Leaf.n 39936 (Leaf.n 39870 (Leaf.n 39774 (Leaf.s 39704) Leaf.e) (Leaf.s 39900)) (Leaf.n 40064 (Leaf.s 40010) (Leaf.s 40116)))) (Leaf.n 40920 (Leaf.n 40670 (Leaf.n 40352 (Leaf.n 40304 (Leaf.s 40236) Leaf.e) (Leaf.s 40610)) (Leaf.n 40686 (Leaf.s 40680) (Leaf.s 40850))) (Leaf.n 41738 (Leaf.n 41354 (Leaf.n 40940 (Leaf.s 40926) Leaf.e) (Leaf.s 41511)) (Leaf.n 41916 (Leaf.s 41859) (Leaf.s 42404))))))
def branch336_31 : Leaf := (Leaf.n 49476 (Leaf.n 45696 (Leaf.n 44064 (Leaf.n 43464 (Leaf.n 43200 (Leaf.n 42714 (Leaf.s 42690) Leaf.e) (Leaf.s 43362)) (Leaf.n 43776 (Leaf.s 43722) (Leaf.s 43848))) (Leaf.n 45144 (Leaf.n 44792 (Leaf.n 44724 (Leaf.s 44280) Leaf.e) (Leaf.s 44874)) (Leaf.n 45548 (Leaf.s 45530) (Leaf.s 45624)))) (Leaf.n 47136 (Leaf.n 46440 (Leaf.n 46200 (Leaf.n 46170 (Leaf.s 46160) Leaf.e) (Leaf.s 46368)) (Leaf.n 46956 (Leaf.s 46551) (Leaf.s 47060))) (Leaf.n 48224 (Leaf.n 47504 (Leaf.n 47330 (Leaf.s 47178) Leaf.e) (Leaf.s 47936)) (Leaf.n 49008 (Leaf.s 48536) (Leaf.s 49161))))) (Leaf.n 56672 (Leaf.n 53570 (Leaf.n 51060 (Leaf.n 50624 (Leaf.n 50298 (Leaf.s 50148) Leaf.e) (Leaf.s 50712)) (Leaf.n 52976 (Leaf.s 51090) (Leaf.s 53139))) (Leaf.n 55650 (Leaf.n 54536 (Leaf.n 53804 (Leaf.s 53784) Leaf.e) (Leaf.s 55134)) (Leaf.n 56154 (Leaf.s 56072) (Leaf.s 56588)))) (Leaf.n 62720 (Leaf.n 59616 (Leaf.n 59184 (Leaf.n 58134 (Leaf.s 57968) Leaf.e) (Leaf.s 59400)) (Leaf.n 60480 (Leaf.s 59808) (Leaf.s 61074))) (Leaf.n 70880 (Leaf.n 65888 (Leaf.s 62868) (Leaf.s 70676)) (Leaf.n 92610 (Leaf.s 80760) (Leaf.s 95396))))))
def leaves336 : Leaf := (Leaf.n 19229 (Leaf.n 17252 (Leaf.n 16340 (Leaf.n 15888 (Leaf.n 15659 branch336_0 branch336_1) (Leaf.n 16118 branch336_2 branch336_3)) (Leaf.n 16788 (Leaf.n 16559 branch336_4 branch336_5) (Leaf.n 17019 branch336_6 branch336_7))) (Leaf.n 18246 (Leaf.n 17723 (Leaf.n 17480 branch336_8 branch336_9) (Leaf.n 17982 branch336_10 branch336_11)) (Leaf.n 18731 (Leaf.n 18464 branch336_12 branch336_13) (Leaf.n 18978 branch336_14 branch336_15)))) (Leaf.n 24404 (Leaf.n 20840 (Leaf.n 19859 (Leaf.n 19512 branch336_16 branch336_17) (Leaf.n 20306 branch336_18 branch336_19)) (Leaf.n 22194 (Leaf.n 21360 branch336_20 branch336_21) (Leaf.n 23220 branch336_22 branch336_23))) (Leaf.n 30870 (Leaf.n 27260 (Leaf.n 25760 branch336_24 branch336_25) (Leaf.n 28971 branch336_26 branch336_27)) (Leaf.n 37184 (Leaf.n 33516 branch336_28 branch336_29) (Leaf.n 42680 branch336_30 branch336_31)))))

def branch344_0 : Leaf := (Leaf.n 65492 (Leaf.n 65393 (Leaf.n 65328 (Leaf.n 65319 (Leaf.n 65315 (Leaf.n 65310 (Leaf.s 65309) Leaf.e) (Leaf.n 65318 (Leaf.s 65316) Leaf.e)) (Leaf.n 65324 (Leaf.n 65322 (Leaf.s 65321) Leaf.e) (Leaf.s 65325))) (Leaf.n 65364 (Leaf.n 65346 (Leaf.n 65343 (Leaf.s 65340) Leaf.e) (Leaf.n 65360 (Leaf.s 65349) Leaf.e)) (Leaf.n 65384 (Leaf.n 65382 (Leaf.s 65366) Leaf.e) (Leaf.s 65391)))) (Leaf.n 65429 (Leaf.n 65414 (Leaf.n 65403 (Leaf.n 65400 (Leaf.s 65394) Leaf.e) (Leaf.n 65408 (Leaf.s 65405) Leaf.e)) (Leaf.n 65421 (Leaf.n 65420 (Leaf.s 65418) Leaf.e) (Leaf.s 65424))) (Leaf.n 65472 (Leaf.n 65448 (Leaf.n 65436 (Leaf.s 65430) Leaf.e) (Leaf.n 65463 (Leaf.s 65450) Leaf.e)) (Leaf.n 65486 (Leaf.n 65484 (Leaf.s 65478) Leaf.e) (Leaf.s 65490))))) (Leaf.n 65585 (Leaf.n 65538 (Leaf.n 65514 (Leaf.n 65505 (Leaf.n 65504 (Leaf.s 65493) Leaf.e) (Leaf.n 65511 (Leaf.s 65508) Leaf.e)) (Leaf.n 65531 (Leaf.n 65529 (Leaf.s 65520) Leaf.e) (Leaf.s 65535))) (Leaf.n 65564 (Leaf.n 65556 (Leaf.n 65555 (Leaf.s 65550) Leaf.e) (Leaf.n 65562 (Leaf.s 65560) Leaf.e)) (Leaf.n 65574 (Leaf.n 65571 (Leaf.s 65568) Leaf.e) (Leaf.s 65580)))) (Leaf.n 65640 (Leaf.n 65610 (Leaf.n 65600 (Leaf.n 65592 (Leaf.s 65586) Leaf.e) (Leaf.n 65606 (Leaf.s 65601) Leaf.e)) (Leaf.n 65625 (Leaf.n 65624 (Leaf.s 65615) Leaf.e) (Leaf.s 65633))) (Leaf.n 65660 (Leaf.n 65651 (Leaf.n 65648 (Leaf.s 65646) Leaf.e) (Leaf.n 65658 (Leaf.s 65655) Leaf.e)) (Leaf.n 65678 (Leaf.n 65676 (Leaf.s 65664) Leaf.e) (Leaf.s 65681))))))
def branch344_1 : Leaf := (Leaf.n 65850 (Leaf.n 65754 (Leaf.n 65723 (Leaf.n 65712 (Leaf.n 65690 (Leaf.n 65688 (Leaf.s 65685) Leaf.e) (Leaf.n 65706 (Leaf.s 65700) Leaf.e)) (Leaf.n 65718 (Leaf.n 65715 (Leaf.s 65714) Leaf.e) (Leaf.s 65720))) (Leaf.n 65739 (Leaf.n 65730 (Leaf.n 65728 (Leaf.s 65724) Leaf.e) (Leaf.n 65738 (Leaf.s 65736) Leaf.e)) (Leaf.n 65750 (Leaf.n 65748 (Leaf.s 65744) Leaf.e) (Leaf.s 65753)))) (Leaf.n 65808 (Leaf.n 65780 (Leaf.n 65762 (Leaf.n 65760 (Leaf.s 65759) Leaf.e) (Leaf.n 65772 (Leaf.s 65771) Leaf.e)) (Leaf.n 65800 (Leaf.n 65795 (Leaf.s 65790) Leaf.e) (Leaf.s 65805))) (Leaf.n 65835 (Leaf.n 65820 (Leaf.n 65819 (Leaf.s 65813) Leaf.e) (Leaf.n 65832 (Leaf.s 65828) Leaf.e)) (Leaf.n 65844 (Leaf.n 65843 (Leaf.s 65840) Leaf.e) (Leaf.s 65846))))) (Leaf.n 65934 (Leaf.n 65888 (Leaf.n 65871 (Leaf.n 65856 (Leaf.n 65855 (Leaf.s 65853) Leaf.e) (Leaf.n 65868 (Leaf.s 65865) Leaf.e)) (Leaf.n 65880 (Leaf.n 65879 (Leaf.s 65874) Leaf.e) (Leaf.s 65885))) (Leaf.n 65918 (Leaf.n 65898 (Leaf.n 65891 (Leaf.s 65889) Leaf.e) (Leaf.n 65912 (Leaf.s 65900) Leaf.e)) (Leaf.n 65928 (Leaf.n 65924 (Leaf.s 65919) Leaf.e) (Leaf.s 65930)))) (Leaf.n 65968 (Leaf.n 65954 (Leaf.n 65945 (Leaf.n 65940 (Leaf.s 65936) Leaf.e) (Leaf.n 65949 (Leaf.s 65946) Leaf.e)) (Leaf.n 65964 (Leaf.n 65963 (Leaf.s 65960) Leaf.e) (Leaf.s 65966))) (Leaf.n 65984 (Leaf.n 65973 (Leaf.n 65970 (Leaf.s 65969) Leaf.e) (Leaf.s 65979)) (Leaf.n 66009 (Leaf.n 66000 (Leaf.s 65988) Leaf.e) (Leaf.s 66023))))))
def branch344_2 : Leaf := (Leaf.n 66183 (Leaf.n 66106 (Leaf.n 66068 (Leaf.n 66051 (Leaf.n 66038 (Leaf.n 66035 (Leaf.s 66029) Leaf.e) (Leaf.n 66048 (Leaf.s 66044) Leaf.e)) (Leaf.n 66060 (Leaf.n 66056 (Leaf.s 66054) Leaf.e) (Leaf.s 66066))) (Leaf.n 66086 (Leaf.n 66078 (Leaf.n 66075 (Leaf.s 66072) Leaf.e) (Leaf.n 66084 (Leaf.s 66080) Leaf.e)) (Leaf.n 66096 (Leaf.n 66092 (Leaf.s 66090) Leaf.e) (Leaf.s 66099)))) (Leaf.n 66143 (Leaf.n 66123 (Leaf.n 66114 (Leaf.n 66110 (Leaf.s 66108) Leaf.e) (Leaf.n 66120 (Leaf.s 66116) Leaf.e)) (Leaf.n 66132 (Leaf.n 66131 (Leaf.s 66128) Leaf.e) (Leaf.s 66141))) (Leaf.n 66165 (Leaf.n 66150 (Leaf.n 66149 (Leaf.s 66144) Leaf.e) (Leaf.n 66164 (Leaf.s 66156) Leaf.e)) (Leaf.n 66173 (Leaf.n 66170 (Leaf.s 66168) Leaf.e) (Leaf.s 66180))))) (Leaf.n 66270 (Leaf.n 66222 (Leaf.n 66201 (Leaf.n 66192 (Leaf.n 66191 (Leaf.s 66185) Leaf.e) (Leaf.n 66198 (Leaf.s 66194) Leaf.e)) (Leaf.n 66218 (Leaf.n 66210 (Leaf.s 66204) Leaf.e) (Leaf.s 66219))) (Leaf.n 66255 (Leaf.n 66245 (Leaf.n 66240 (Leaf.s 66234) Leaf.e) (Leaf.n 66249 (Leaf.s 66248) Leaf.e)) (Leaf.n 66264 (Leaf.n 66263 (Leaf.s 66261) Leaf.e) (Leaf.s 66266)))) (Leaf.n 66311 (Leaf.n 66300 (Leaf.n 66286 (Leaf.n 66276 (Leaf.s 66273) Leaf.e) (Leaf.n 66294 (Leaf.s 66288) Leaf.e)) (Leaf.n 66308 (Leaf.n 66305 (Leaf.s 66303) Leaf.e) (Leaf.s 66309))) (Leaf.n 66330 (Leaf.n 66318 (Leaf.n 66315 (Leaf.s 66312) Leaf.e) (Leaf.s 66323)) (Leaf.n 66338 (Leaf.n 66336 (Leaf.s 66333) Leaf.e) (Leaf.s 66339))))))
def branch344_3 : Leaf := (Leaf.n 66519 (Leaf.n 66429 (Leaf.n 66378 (Leaf.n 66366 (Leaf.n 66353 (Leaf.n 66350 (Leaf.s 66348) Leaf.e) (Leaf.n 66360 (Leaf.s 66354) Leaf.e)) (Leaf.n 66374 (Leaf.n 66369 (Leaf.s 66368) Leaf.e) (Leaf.s 66375))) (Leaf.n 66408 (Leaf.n 66392 (Leaf.n 66381 (Leaf.s 66380) Leaf.e) (Leaf.n 66402 (Leaf.s 66396) Leaf.e)) (Leaf.n 66425 (Leaf.n 66420 (Leaf.s 66416) Leaf.e) (Leaf.s 66428)))) (Leaf.n 66473 (Leaf.n 66455 (Leaf.n 66443 (Leaf.n 66440 (Leaf.s 66431) Leaf.e) (Leaf.n 66450 (Leaf.s 66446) Leaf.e)) (Leaf.n 66464 (Leaf.n 66462 (Leaf.s 66456) Leaf.e) (Leaf.s 66468))) (Leaf.n 66486 (Leaf.n 66480 (Leaf.n 66476 (Leaf.s 66474) Leaf.e) (Leaf.n 66485 (Leaf.s 66483) Leaf.e)) (Leaf.n 66506 (Leaf.n 66500 (Leaf.s 66494) Leaf.e) (Leaf.s 66516))))) (Leaf.n 66608 (Leaf.n 66560 (Leaf.n 66548 (Leaf.n 66534 (Leaf.n 66528 (Leaf.s 66525) Leaf.e) (Leaf.n 66543 (Leaf.s 66536) Leaf.e)) (Leaf.n 66554 (Leaf.n 66552 (Leaf.s 66551) Leaf.e) (Leaf.s 66558))) (Leaf.n 66588 (Leaf.n 66578 (Leaf.n 66576 (Leaf.s 66572) Leaf.e) (Leaf.n 66584 (Leaf.s 66582) Leaf.e)) (Leaf.n 66600 (Leaf.n 66593 (Leaf.s 66591) Leaf.e) (Leaf.s 66606)))) (Leaf.n 66650 (Leaf.n 66635 (Leaf.n 66624 (Leaf.n 66620 (Leaf.s 66612) Leaf.e) (Leaf.n 66630 (Leaf.s 66626) Leaf.e)) (Leaf.n 66640 (Leaf.n 66639 (Leaf.s 66638) Leaf.e) (Leaf.s 66641))) (Leaf.n 66663 (Leaf.n 66659 (Leaf.n 66654 (Leaf.s 66651) Leaf.e) (Leaf.s 66660)) (Leaf.n 66674 (Leaf.n 66668 (Leaf.s 66666) Leaf.e) (Leaf.s 66675))))))
def branch344_4 : Leaf := (Leaf.n 66858 (Leaf.n 66770 (Leaf.n 66725 (Leaf.n 66708 (Leaf.n 66695 (Leaf.n 66693 (Leaf.s 66690) Leaf.e) (Leaf.n 66701 (Leaf.s 66696) Leaf.e)) (Leaf.n 66720 (Leaf.n 66719 (Leaf.s 66710) Leaf.e) (Leaf.s 66723))) (Leaf.n 66749 (Leaf.n 66740 (Leaf.n 66732 (Leaf.s 66726) Leaf.e) (Leaf.n 66746 (Leaf.s 66744) Leaf.e)) (Leaf.n 66759 (Leaf.n 66752 (Leaf.s 66750) Leaf.e) (Leaf.s 66768)))) (Leaf.n 66815 (Leaf.n 66791 (Leaf.n 66779 (Leaf.n 66776 (Leaf.s 66771) Leaf.e) (Leaf.n 66785 (Leaf.s 66780) Leaf.e)) (Leaf.n 66804 (Leaf.n 66798 (Leaf.s 66792) Leaf.e) (Leaf.s 66810))) (Leaf.n 66840 (Leaf.n 66828 (Leaf.n 66824 (Leaf.s 66816) Leaf.e) (Leaf.n 66836 (Leaf.s 66834) Leaf.e)) (Leaf.n 66854 (Leaf.n 66848 (Leaf.s 66845) Leaf.e) (Leaf.s 66855))))) (Leaf.n 66948 (Leaf.n 66905 (Leaf.n 66882 (Leaf.n 66866 (Leaf.n 66864 (Leaf.s 66861) Leaf.e) (Leaf.n 66880 (Leaf.s 66878) Leaf.e)) (Leaf.n 66896 (Leaf.n 66890 (Leaf.s 66884) Leaf.e) (Leaf.s 66900))) (Leaf.n 66926 (Leaf.n 66920 (Leaf.n 66915 (Leaf.s 66906) Leaf.e) (Leaf.n 66924 (Leaf.s 66921) Leaf.e)) (Leaf.n 66936 (Leaf.n 66932 (Leaf.s 66930) Leaf.e) (Leaf.s 66938)))) (Leaf.n 66999 (Leaf.n 66981 (Leaf.n 66960 (Leaf.n 66959 (Leaf.s 66950) Leaf.e) (Leaf.n 66974 (Leaf.s 66968) Leaf.e)) (Leaf.n 66990 (Leaf.n 66989 (Leaf.s 66983) Leaf.e) (Leaf.s 66996))) (Leaf.n 67026 (Leaf.n 67016 (Leaf.n 67014 (Leaf.s 67004) Leaf.e) (Leaf.n 67023 (Leaf.s 67019) Leaf.e)) (Leaf.n 67032 (Leaf.n 67029 (Leaf.s 67028) Leaf.e) (Leaf.s 67038))))))
def branch344_5 : Leaf := (Leaf.n 67218 (Leaf.n 67134 (Leaf.n 67095 (Leaf.n 67068 (Leaf.n 67046 (Leaf.n 67044 (Leaf.s 67043) Leaf.e) (Leaf.n 67064 (Leaf.s 67050) Leaf.e)) (Leaf.n 67085 (Leaf.n 67080 (Leaf.s 67076) Leaf.e) (Leaf.s 67088))) (Leaf.n 67113 (Leaf.n 67104 (Leaf.n 67103 (Leaf.s 67100) Leaf.e) (Leaf.n 67109 (Leaf.s 67106) Leaf.e)) (Leaf.n 67128 (Leaf.n 67124 (Leaf.s 67121) Leaf.e) (Leaf.s 67131)))) (Leaf.n 67169 (Leaf.n 67158 (Leaf.n 67145 (Leaf.n 67143 (Leaf.s 67140) Leaf.e) (Leaf.n 67152 (Leaf.s 67146) Leaf.e)) (Leaf.n 67163 (Leaf.n 67161 (Leaf.s 67160) Leaf.e) (Leaf.s 67166))) (Leaf.n 67184 (Leaf.n 67176 (Leaf.n 67172 (Leaf.s 67170) Leaf.e) (Leaf.n 67181 (Leaf.s 67179) Leaf.e)) (Leaf.n 67200 (Leaf.n 67199 (Leaf.s 67185) Leaf.e) (Leaf.s 67208))))) (Leaf.n 67296 (Leaf.n 67254 (Leaf.n 67240 (Leaf.n 67232 (Leaf.n 67230 (Leaf.s 67221) Leaf.e) (Leaf.n 67236 (Leaf.s 67235) Leaf.e)) (Leaf.n 67251 (Leaf.n 67244 (Leaf.s 67242) Leaf.e) (Leaf.s 67253))) (Leaf.n 67280 (Leaf.n 67266 (Leaf.n 67260 (Leaf.s 67256) Leaf.e) (Leaf.n 67272 (Leaf.s 67268) Leaf.e)) (Leaf.n 67293 (Leaf.n 67290 (Leaf.s 67284) Leaf.e) (Leaf.s 67295)))) (Leaf.n 67353 (Leaf.n 67338 (Leaf.n 67319 (Leaf.n 67304 (Leaf.s 67298) Leaf.e) (Leaf.n 67334 (Leaf.s 67320) Leaf.e)) (Leaf.n 67344 (Leaf.n 67341 (Leaf.s 67340) Leaf.e) (Leaf.s 67349))) (Leaf.n 67376 (Leaf.n 67370 (Leaf.n 67368 (Leaf.s 67365) Leaf.e) (Leaf.s 67374)) (Leaf.n 67392 (Leaf.n 67388 (Leaf.s 67380) Leaf.e) (Leaf.s 67394))))))
def branch344_6 : Leaf := (Leaf.n 67565 (Leaf.n 67482 (Leaf.n 67436 (Leaf.n 67419 (Leaf.n 67403 (Leaf.n 67400 (Leaf.s 67398) Leaf.e) (Leaf.n 67418 (Leaf.s 67410) Leaf.e)) (Leaf.n 67428 (Leaf.n 67425 (Leaf.s 67424) Leaf.e) (Leaf.s 67433))) (Leaf.n 67460 (Leaf.n 67452 (Leaf.n 67443 (Leaf.s 67440) Leaf.e) (Leaf.n 67458 (Leaf.s 67454) Leaf.e)) (Leaf.n 67473 (Leaf.n 67470 (Leaf.s 67461) Leaf.e) (Leaf.s 67475)))) (Leaf.n 67521 (Leaf.n 67508 (Leaf.n 67499 (Leaf.n 67494 (Leaf.s 67488) Leaf.e) (Leaf.n 67503 (Leaf.s 67500) Leaf.e)) (Leaf.n 67514 (Leaf.n 67512 (Leaf.s 67509) Leaf.e) (Leaf.s 67518))) (Leaf.n 67544 (Leaf.n 67536 (Leaf.n 67529 (Leaf.s 67524) Leaf.e) (Leaf.n 67540 (Leaf.s 67538) Leaf.e)) (Leaf.n 67559 (Leaf.n 67550 (Leaf.s 67548) Leaf.e) (Leaf.s 67560))))) (Leaf.n 67656 (Leaf.n 67608 (Leaf.n 67592 (Leaf.n 67584 (Leaf.n 67575 (Leaf.s 67574) Leaf.e) (Leaf.n 67590 (Leaf.s 67586) Leaf.e)) (Leaf.n 67604 (Leaf.n 67598 (Leaf.s 67596) Leaf.e) (Leaf.s 67605))) (Leaf.n 67635 (Leaf.n 67626 (Leaf.n 67620 (Leaf.s 67610) Leaf.e) (Leaf.n 67632 (Leaf.s 67628) Leaf.e)) (Leaf.n 67641 (Leaf.n 67640 (Leaf.s 67638) Leaf.e) (Leaf.s 67650)))) (Leaf.n 67701 (Leaf.n 67676 (Leaf.n 67664 (Leaf.n 67662 (Leaf.s 67659) Leaf.e) (Leaf.n 67674 (Leaf.s 67673) Leaf.e)) (Leaf.n 67694 (Leaf.n 67683 (Leaf.s 67680) Leaf.e) (Leaf.s 67695))) (Leaf.n 67724 (Leaf.n 67715 (Leaf.n 67713 (Leaf.s 67704) Leaf.e) (Leaf.s 67716)) (Leaf.n 67731 (Leaf.n 67730 (Leaf.s 67728) Leaf.e) (Leaf.s 67733))))))
def branch344_7 : Leaf := (Leaf.n 67914 (Leaf.n 67808 (Leaf.n 67785 (Leaf.n 67760 (Leaf.n 67748 (Leaf.n 67740 (Leaf.s 67739) Leaf.e) (Leaf.n 67758 (Leaf.s 67755) Leaf.e)) (Leaf.n 67779 (Leaf.n 67770 (Leaf.s 67766) Leaf.e) (Leaf.s 67782))) (Leaf.n 67800 (Leaf.n 67794 (Leaf.n 67790 (Leaf.s 67788) Leaf.e) (Leaf.n 67799 (Leaf.s 67796) Leaf.e)) (Leaf.n 67804 (Leaf.n 67803 (Leaf.s 67802) Leaf.e) (Leaf.s 67806)))) (Leaf.n 67860 (Leaf.n 67835 (Leaf.n 67823 (Leaf.n 67818 (Leaf.s 67811) Leaf.e) (Leaf.n 67830 (Leaf.s 67824) Leaf.e)) (Leaf.n 67850 (Leaf.n 67848 (Leaf.s 67842) Leaf.e) (Leaf.s 67859))) (Leaf.n 67890 (Leaf.n 67871 (Leaf.n 67865 (Leaf.s 67863) Leaf.e) (Leaf.n 67878 (Leaf.s 67872) Leaf.e)) (Leaf.n 67899 (Leaf.n 67896 (Leaf.s 67893) Leaf.e) (Leaf.s 67908))))) (Leaf.n 68016 (Leaf.n 67956 (Leaf.n 67943 (Leaf.n 67929 (Leaf.n 67925 (Leaf.s 67920) Leaf.e) (Leaf.n 67940 (Leaf.s 67932) Leaf.e)) (Leaf.n 67950 (Leaf.n 67949 (Leaf.s 67946) Leaf.e) (Leaf.s 67955))) (Leaf.n 67989 (Leaf.n 67976 (Leaf.n 67968 (Leaf.s 67964) Leaf.e) (Leaf.n 67988 (Leaf.s 67980) Leaf.e)) (Leaf.n 68006 (Leaf.n 68004 (Leaf.s 68000) Leaf.e) (Leaf.s 68013)))) (Leaf.n 68066 (Leaf.n 68040 (Leaf.n 68033 (Leaf.n 68028 (Leaf.s 68021) Leaf.e) (Leaf.n 68036 (Leaf.s 68034) Leaf.e)) (Leaf.n 68055 (Leaf.n 68049 (Leaf.s 68046) Leaf.e) (Leaf.s 68060))) (Leaf.n 68088 (Leaf.n 68076 (Leaf.n 68072 (Leaf.s 68069) Leaf.e) (Leaf.s 68081)) (Leaf.n 68103 (Leaf.n 68096 (Leaf.s 68094) Leaf.e) (Leaf.s 68108))))))
def branch344_8 : Leaf := (Leaf.n 68261 (Leaf.n 68180 (Leaf.n 68151 (Leaf.n 68130 (Leaf.n 68120 (Leaf.n 68118 (Leaf.s 68112) Leaf.e) (Leaf.n 68126 (Leaf.s 68123) Leaf.e)) (Leaf.n 68142 (Leaf.n 68138 (Leaf.s 68136) Leaf.e) (Leaf.s 68150))) (Leaf.n 68168 (Leaf.n 68160 (Leaf.n 68159 (Leaf.s 68154) Leaf.e) (Leaf.n 68166 (Leaf.s 68163) Leaf.e)) (Leaf.n 68175 (Leaf.n 68172 (Leaf.s 68171) Leaf.e) (Leaf.s 68178)))) (Leaf.n 68223 (Leaf.n 68199 (Leaf.n 68190 (Leaf.n 68189 (Leaf.s 68186) Leaf.e) (Leaf.n 68198 (Leaf.s 68196) Leaf.e)) (Leaf.n 68210 (Leaf.n 68208 (Leaf.s 68201) Leaf.e) (Leaf.s 68214))) (Leaf.n 68244 (Leaf.n 68235 (Leaf.n 68231 (Leaf.s 68226) Leaf.e) (Leaf.n 68241 (Leaf.s 68240) Leaf.e)) (Leaf.n 68256 (Leaf.n 68255 (Leaf.s 68250) Leaf.e) (Leaf.s 68259))))) (Leaf.n 68352 (Leaf.n 68300 (Leaf.n 68279 (Leaf.n 68268 (Leaf.n 68265 (Leaf.s 68264) Leaf.e) (Leaf.n 68273 (Leaf.s 68270) Leaf.e)) (Leaf.n 68288 (Leaf.n 68286 (Leaf.s 68280) Leaf.e) (Leaf.s 68292))) (Leaf.n 68324 (Leaf.n 68306 (Leaf.n 68303 (Leaf.s 68301) Leaf.e) (Leaf.n 68320 (Leaf.s 68310) Leaf.e)) (Leaf.n 68345 (Leaf.n 68328 (Leaf.s 68325) Leaf.e) (Leaf.s 68346)))) (Leaf.n 68382 (Leaf.n 68369 (Leaf.n 68363 (Leaf.n 68355 (Leaf.s 68354) Leaf.e) (Leaf.n 68366 (Leaf.s 68364) Leaf.e)) (Leaf.n 68376 (Leaf.n 68375 (Leaf.s 68370) Leaf.e) (Leaf.s 68378))) (Leaf.n 68418 (Leaf.n 68400 (Leaf.n 68388 (Leaf.s 68384) Leaf.e) (Leaf.n 68406 (Leaf.s 68405) Leaf.e)) (Leaf.n 68429 (Leaf.n 68424 (Leaf.s 68420) Leaf.e) (Leaf.s 68430))))))
def branch344_9 : Leaf := (Leaf.n 68609 (Leaf.n 68514 (Leaf.n 68478 (Leaf.n 68456 (Leaf.n 68441 (Leaf.n 68440 (Leaf.s 68439) Leaf.e) (Leaf.n 68448 (Leaf.s 68444) Leaf.e)) (Leaf.n 68474 (Leaf.n 68471 (Leaf.s 68460) Leaf.e) (Leaf.s 68475))) (Leaf.n 68495 (Leaf.n 68486 (Leaf.n 68481 (Leaf.s 68480) Leaf.e) (Leaf.n 68493 (Leaf.s 68489) Leaf.e)) (Leaf.n 68508 (Leaf.n 68499 (Leaf.s 68496) Leaf.e) (Leaf.s 68510)))) (Leaf.n 68565 (Leaf.n 68544 (Leaf.n 68536 (Leaf.n 68532 (Leaf.s 68526) Leaf.e) (Leaf.n 68543 (Leaf.s 68538) Leaf.e)) (Leaf.n 68559 (Leaf.n 68558 (Leaf.s 68552) Leaf.e) (Leaf.s 68562))) (Leaf.n 68591 (Leaf.n 68576 (Leaf.n 68573 (Leaf.s 68571) Leaf.e) (Leaf.n 68588 (Leaf.s 68580) Leaf.e)) (Leaf.n 68600 (Leaf.n 68598 (Leaf.s 68595) Leaf.e) (Leaf.s 68604))))) (Leaf.n 68706 (Leaf.n 68670 (Leaf.n 68639 (Leaf.n 68625 (Leaf.n 68619 (Leaf.s 68616) Leaf.e) (Leaf.n 68636 (Leaf.s 68628) Leaf.e)) (Leaf.n 68660 (Leaf.n 68651 (Leaf.s 68640) Leaf.e) (Leaf.s 68669))) (Leaf.n 68688 (Leaf.n 68679 (Leaf.n 68676 (Leaf.s 68672) Leaf.e) (Leaf.n 68684 (Leaf.s 68681) Leaf.e)) (Leaf.n 68696 (Leaf.n 68693 (Leaf.s 68691) Leaf.e) (Leaf.s 68699)))) (Leaf.n 68741 (Leaf.n 68724 (Leaf.n 68718 (Leaf.n 68712 (Leaf.s 68708) Leaf.e) (Leaf.n 68723 (Leaf.s 68721) Leaf.e)) (Leaf.n 68736 (Leaf.n 68730 (Leaf.s 68726) Leaf.e) (Leaf.s 68738))) (Leaf.n 68768 (Leaf.n 68759 (Leaf.n 68753 (Leaf.s 68745) Leaf.e) (Leaf.s 68760)) (Leaf.n 68790 (Leaf.n 68786 (Leaf.s 68783) Leaf.e) (Leaf.s 68793))))))
def branch344_10 : Leaf := (Leaf.n 68999 (Leaf.n 68901 (Leaf.n 68850 (Leaf.n 68826 (Leaf.n 68816 (Leaf.n 68811 (Leaf.s 68798) Leaf.e) (Leaf.n 68820 (Leaf.s 68819) Leaf.e)) (Leaf.n 68838 (Leaf.n 68832 (Leaf.s 68829) Leaf.e) (Leaf.s 68849))) (Leaf.n 68880 (Leaf.n 68861 (Leaf.n 68856 (Leaf.s 68853) Leaf.e) (Leaf.n 68871 (Leaf.s 68868) Leaf.e)) (Leaf.n 68895 (Leaf.n 68888 (Leaf.s 68885) Leaf.e) (Leaf.s 68900)))) (Leaf.n 68954 (Leaf.n 68933 (Leaf.n 68915 (Leaf.n 68913 (Leaf.s 68904) Leaf.e) (Leaf.n 68928 (Leaf.s 68924) Leaf.e)) (Leaf.n 68940 (Leaf.n 68936 (Leaf.s 68934) Leaf.e) (Leaf.s 68952))) (Leaf.n 68973 (Leaf.n 68963 (Leaf.n 68960 (Leaf.s 68955) Leaf.e) (Leaf.n 68970 (Leaf.s 68966) Leaf.e)) (Leaf.n 68991 (Leaf.n 68978 (Leaf.s 68976) Leaf.e) (Leaf.s 68996))))) (Leaf.n 69084 (Leaf.n 69038 (Leaf.n 69024 (Leaf.n 69006 (Leaf.n 69003 (Leaf.s 69000) Leaf.e) (Leaf.n 69020 (Leaf.s 69012) Leaf.e)) (Leaf.n 69030 (Leaf.n 69029 (Leaf.s 69026) Leaf.e) (Leaf.s 69035))) (Leaf.n 69069 (Leaf.n 69050 (Leaf.n 69048 (Leaf.s 69039) Leaf.e) (Leaf.n 69056 (Leaf.s 69053) Leaf.e)) (Leaf.n 69080 (Leaf.n 69078 (Leaf.s 69071) Leaf.e) (Leaf.s 69081)))) (Leaf.n 69125 (Leaf.n 69104 (Leaf.n 69090 (Leaf.n 69089 (Leaf.s 69088) Leaf.e) (Leaf.n 69098 (Leaf.s 69095) Leaf.e)) (Leaf.n 69120 (Leaf.n 69119 (Leaf.s 69108) Leaf.e) (Leaf.s 69123))) (Leaf.n 69156 (Leaf.n 69150 (Leaf.n 69144 (Leaf.s 69141) Leaf.e) (Leaf.s 69155)) (Leaf.n 69162 (Leaf.n 69161 (Leaf.s 69159) Leaf.e) (Leaf.s 69168))))))
def branch344_11 : Leaf := (Leaf.n 69341 (Leaf.n 69255 (Leaf.n 69216 (Leaf.n 69201 (Leaf.n 69190 (Leaf.n 69186 (Leaf.s 69185) Leaf.e) (Leaf.n 69200 (Leaf.s 69194) Leaf.e)) (Leaf.n 69210 (Leaf.n 69204 (Leaf.s 69203) Leaf.e) (Leaf.s 69213))) (Leaf.n 69234 (Leaf.n 69225 (Leaf.n 69224 (Leaf.s 69218) Leaf.e) (Leaf.n 69230 (Leaf.s 69228) Leaf.e)) (Leaf.n 69248 (Leaf.n 69246 (Leaf.s 69240) Leaf.e) (Leaf.s 69252)))) (Leaf.n 69293 (Leaf.n 69281 (Leaf.n 69273 (Leaf.n 69264 (Leaf.s 69258) Leaf.e) (Leaf.n 69279 (Leaf.s 69276) Leaf.e)) (Leaf.n 69288 (Leaf.n 69285 (Leaf.s 69284) Leaf.e) (Leaf.s 69290))) (Leaf.n 69320 (Leaf.n 69308 (Leaf.n 69300 (Leaf.s 69299) Leaf.e) (Leaf.n 69318 (Leaf.s 69314) Leaf.e)) (Leaf.n 69336 (Leaf.n 69330 (Leaf.s 69323) Leaf.e) (Leaf.s 69339))))) (Leaf.n 69440 (Leaf.n 69396 (Leaf.n 69372 (Leaf.n 69365 (Leaf.n 69363 (Leaf.s 69360) Leaf.e) (Leaf.n 69369 (Leaf.s 69368) Leaf.e)) (Leaf.n 69384 (Leaf.n 69381 (Leaf.s 69378) Leaf.e) (Leaf.s 69390))) (Leaf.n 69414 (Leaf.n 69402 (Leaf.n 69399 (Leaf.s 69398) Leaf.e) (Leaf.n 69410 (Leaf.s 69408) Leaf.e)) (Leaf.n 69431 (Leaf.n 69426 (Leaf.s 69420) Leaf.e) (Leaf.s 69434)))) (Leaf.n 69483 (Leaf.n 69458 (Leaf.n 69446 (Leaf.n 69444 (Leaf.s 69441) Leaf.e) (Leaf.n 69452 (Leaf.s 69449) Leaf.e)) (Leaf.n 69479 (Leaf.n 69468 (Leaf.s 69461) Leaf.e) (Leaf.s 69480))) (Leaf.n 69516 (Leaf.n 69500 (Leaf.n 69498 (Leaf.s 69488) Leaf.e) (Leaf.s 69510)) (Leaf.n 69538 (Leaf.n 69534 (Leaf.s 69533) Leaf.e) (Leaf.s 69539))))))
def branch344_12 : Leaf := (Leaf.n 69732 (Leaf.n 69648 (Leaf.n 69588 (Leaf.n 69564 (Leaf.n 69554 (Leaf.n 69552 (Leaf.s 69545) Leaf.e) (Leaf.n 69561 (Leaf.s 69560) Leaf.e)) (Leaf.n 69580 (Leaf.n 69576 (Leaf.s 69566) Leaf.e) (Leaf.s 69584))) (Leaf.n 69620 (Leaf.n 69600 (Leaf.n 69599 (Leaf.s 69593) Leaf.e) (Leaf.n 69612 (Leaf.s 69608) Leaf.e)) (Leaf.n 69636 (Leaf.n 69633 (Leaf.s 69630) Leaf.e) (Leaf.s 69645)))) (Leaf.n 69684 (Leaf.n 69666 (Leaf.n 69654 (Leaf.n 69651 (Leaf.s 69650) Leaf.e) (Leaf.n 69660 (Leaf.s 69656) Leaf.e)) (Leaf.n 69680 (Leaf.n 69671 (Leaf.s 69669) Leaf.e) (Leaf.s 69683))) (Leaf.n 69714 (Leaf.n 69698 (Leaf.n 69696 (Leaf.s 69693) Leaf.e) (Leaf.n 69711 (Leaf.s 69704) Leaf.e)) (Leaf.n 69728 (Leaf.n 69720 (Leaf.s 69719) Leaf.e) (Leaf.s 69729))))) (Leaf.n 69831 (Leaf.n 69788 (Leaf.n 69755 (Leaf.n 69743 (Leaf.n 69741 (Leaf.s 69734) Leaf.e) (Leaf.n 69750 (Leaf.s 69746) Leaf.e)) (Leaf.n 69773 (Leaf.n 69768 (Leaf.s 69762) Leaf.e) (Leaf.s 69785))) (Leaf.n 69809 (Leaf.n 69795 (Leaf.n 69794 (Leaf.s 69792) Leaf.e) (Leaf.n 69804 (Leaf.s 69798) Leaf.e)) (Leaf.n 69828 (Leaf.n 69822 (Leaf.s 69813) Leaf.e) (Leaf.s 69830)))) (Leaf.n 69888 (Leaf.n 69864 (Leaf.n 69851 (Leaf.n 69848 (Leaf.s 69840) Leaf.e) (Leaf.n 69860 (Leaf.s 69854) Leaf.e)) (Leaf.n 69876 (Leaf.n 69873 (Leaf.s 69869) Leaf.e) (Leaf.s 69879))) (Leaf.n 69920 (Leaf.n 69906 (Leaf.n 69900 (Leaf.s 69893) Leaf.e) (Leaf.n 69918 (Leaf.s 69915) Leaf.e)) (Leaf.n 69941 (Leaf.n 69935 (Leaf.s 69930) Leaf.e) (Leaf.s 69945))))))
def branch344_13 : Leaf := (Leaf.n 70166 (Leaf.n 70071 (Leaf.n 69993 (Leaf.n 69971 (Leaf.n 69954 (Leaf.n 69953 (Leaf.s 69950) Leaf.e) (Leaf.n 69969 (Leaf.s 69960) Leaf.e)) (Leaf.n 69984 (Leaf.n 69983 (Leaf.s 69972) Leaf.e) (Leaf.s 69990))) (Leaf.n 70034 (Leaf.n 70004 (Leaf.n 69999 (Leaf.s 69995) Leaf.e) (Leaf.n 70028 (Leaf.s 70026) Leaf.e)) (Leaf.n 70056 (Leaf.n 70055 (Leaf.s 70035) Leaf.e) (Leaf.s 70061)))) (Leaf.n 70118 (Leaf.n 70095 (Leaf.n 70083 (Leaf.n 70080 (Leaf.s 70079) Leaf.e) (Leaf.n 70088 (Leaf.s 70085) Leaf.e)) (Leaf.n 70110 (Leaf.n 70103 (Leaf.s 70098) Leaf.e) (Leaf.s 70113))) (Leaf.n 70140 (Leaf.n 70131 (Leaf.n 70128 (Leaf.s 70124) Leaf.e) (Leaf.n 70138 (Leaf.s 70134) Leaf.e)) (Leaf.n 70160 (Leaf.n 70158 (Leaf.s 70148) Leaf.e) (Leaf.s 70162))))) (Leaf.n 70370 (Leaf.n 70205 (Leaf.n 70181 (Leaf.n 70175 (Leaf.n 70170 (Leaf.s 70169) Leaf.e) (Leaf.n 70180 (Leaf.s 70176) Leaf.e)) (Leaf.n 70200 (Leaf.n 70192 (Leaf.s 70190) Leaf.e) (Leaf.s 70203))) (Leaf.n 70278 (Leaf.n 70266 (Leaf.n 70209 (Leaf.s 70208) Leaf.e) (Leaf.n 70274 (Leaf.s 70272) Leaf.e)) (Leaf.n 70313 (Leaf.n 70296 (Leaf.s 70280) Leaf.e) (Leaf.s 70320)))) (Leaf.n 70512 (Leaf.n 70448 (Leaf.n 70398 (Leaf.n 70380 (Leaf.s 70379) Leaf.e) (Leaf.n 70415 (Leaf.s 70410) Leaf.e)) (Leaf.n 70488 (Leaf.n 70454 (Leaf.s 70452) Leaf.e) (Leaf.s 70500))) (Leaf.n 70565 (Leaf.n 70553 (Leaf.n 70520 (Leaf.s 70518) Leaf.e) (Leaf.s 70560)) (Leaf.n 70602 (Leaf.n 70590 (Leaf.s 70580) Leaf.e) (Leaf.s 70604))))))
def branch344_14 : Leaf := (Leaf.n 71096 (Leaf.n 70840 (Leaf.n 70752 (Leaf.n 70680 (Leaf.n 70634 (Leaf.n 70620 (Leaf.s 70616) Leaf.e) (Leaf.n 70668 (Leaf.s 70656) Leaf.e)) (Leaf.n 70704 (Leaf.n 70698 (Leaf.s 70685) Leaf.e) (Leaf.s 70730))) (Leaf.n 70800 (Leaf.n 70784 (Leaf.n 70782 (Leaf.s 70775) Leaf.e) (Leaf.n 70794 (Leaf.s 70792) Leaf.e)) (Leaf.n 70835 (Leaf.n 70814 (Leaf.s 70812) Leaf.e) (Leaf.s 70838)))) (Leaf.n 70992 (Leaf.n 70896 (Leaf.n 70872 (Leaf.n 70848 (Leaf.s 70844) Leaf.e) (Leaf.n 70883 (Leaf.s 70880) Leaf.e)) (Leaf.n 70980 (Leaf.n 70950 (Leaf.s 70938) Leaf.e) (Leaf.s 70985))) (Leaf.n 71048 (Leaf.n 71028 (Leaf.n 71024 (Leaf.s 71003) Leaf.e) (Leaf.n 71040 (Leaf.s 71030) Leaf.e)) (Leaf.n 71082 (Leaf.n 71064 (Leaf.s 71058) Leaf.e) (Leaf.s 71084))))) (Leaf.n 71348 (Leaf.n 71250 (Leaf.n 71192 (Leaf.n 71136 (Leaf.n 71120 (Leaf.s 71108) Leaf.e) (Leaf.n 71184 (Leaf.s 71170) Leaf.e)) (Leaf.n 71232 (Leaf.n 71216 (Leaf.s 71208) Leaf.e) (Leaf.s 71238))) (Leaf.n 71298 (Leaf.n 71279 (Leaf.n 71264 (Leaf.s 71260) Leaf.e) (Leaf.n 71294 (Leaf.s 71280) Leaf.e)) (Leaf.n 71328 (Leaf.n 71309 (Leaf.s 71300) Leaf.e) (Leaf.s 71336)))) (Leaf.n 71478 (Leaf.n 71405 (Leaf.n 71393 (Leaf.n 71386 (Leaf.s 71376) Leaf.e) (Leaf.n 71400 (Leaf.s 71399) Leaf.e)) (Leaf.n 71435 (Leaf.n 71424 (Leaf.s 71416) Leaf.e) (Leaf.s 71448))) (Leaf.n 71562 (Leaf.n 71526 (Leaf.n 71514 (Leaf.s 71490) Leaf.e) (Leaf.s 71532)) (Leaf.n 71610 (Leaf.n 71592 (Leaf.s 71570) Leaf.e) (Leaf.s 71624))))))
def branch344_15 : Leaf := (Leaf.n 72102 (Leaf.n 71820 (Leaf.n 71736 (Leaf.n 71700 (Leaf.n 71678 (Leaf.n 71640 (Leaf.s 71634) Leaf.e) (Leaf.n 71693 (Leaf.s 71688) Leaf.e)) (Leaf.n 71720 (Leaf.n 71712 (Leaf.s 71706) Leaf.e) (Leaf.s 71730))) (Leaf.n 71786 (Leaf.n 71756 (Leaf.n 71744 (Leaf.s 71738) Leaf.e) (Leaf.n 71768 (Leaf.s 71760) Leaf.e)) (Leaf.n 71804 (Leaf.n 71796 (Leaf.s 71790) Leaf.e) (Leaf.s 71808)))) (Leaf.n 71954 (Leaf.n 71866 (Leaf.n 71840 (Leaf.n 71834 (Leaf.s 71825) Leaf.e) (Leaf.n 71864 (Leaf.s 71856) Leaf.e)) (Leaf.n 71928 (Leaf.n 71916 (Leaf.s 71880) Leaf.e) (Leaf.s 71936))) (Leaf.n 72048 (Leaf.n 72000 (Leaf.n 71994 (Leaf.s 71970) Leaf.e) (Leaf.n 72030 (Leaf.s 72006) Leaf.e)) (Leaf.n 72090 (Leaf.n 72080 (Leaf.s 72072) Leaf.e) (Leaf.s 72096))))) (Leaf.n 72360 (Leaf.n 72248 (Leaf.n 72203 (Leaf.n 72168 (Leaf.n 72160 (Leaf.s 72108) Leaf.e) (Leaf.n 72174 (Leaf.s 72170) Leaf.e)) (Leaf.n 72239 (Leaf.n 72216 (Leaf.s 72206) Leaf.e) (Leaf.s 72240))) (Leaf.n 72329 (Leaf.n 72284 (Leaf.n 72270 (Leaf.s 72252) Leaf.e) (Leaf.n 72314 (Leaf.s 72300) Leaf.e)) (Leaf.n 72352 (Leaf.n 72350 (Leaf.s 72336) Leaf.e) (Leaf.s 72359)))) (Leaf.n 72504 (Leaf.n 72458 (Leaf.n 72395 (Leaf.n 72378 (Leaf.s 72372) Leaf.e) (Leaf.n 72450 (Leaf.s 72440) Leaf.e)) (Leaf.n 72492 (Leaf.n 72480 (Leaf.s 72470) Leaf.e) (Leaf.s 72496))) (Leaf.n 72569 (Leaf.n 72558 (Leaf.n 72546 (Leaf.s 72518) Leaf.e) (Leaf.s 72560)) (Leaf.n 72606 (Leaf.n 72600 (Leaf.s 72576) Leaf.e) (Leaf.s 72612))))))
def branch344_16 : Leaf := (Leaf.n 73062 (Leaf.n 72858 (Leaf.n 72744 (Leaf.n 72716 (Leaf.n 72680 (Leaf.n 72666 (Leaf.s 72660) Leaf.e) (Leaf.n 72708 (Leaf.s 72696) Leaf.e)) (Leaf.n 72726 (Leaf.n 72725 (Leaf.s 72720) Leaf.e) (Leaf.s 72732))) (Leaf.n 72798 (Leaf.n 72786 (Leaf.n 72758 (Leaf.s 72750) Leaf.e) (Leaf.n 72794 (Leaf.s 72788) Leaf.e)) (Leaf.n 72830 (Leaf.n 72828 (Leaf.s 72800) Leaf.e) (Leaf.s 72854)))) (Leaf.n 72990 (Leaf.n 72922 (Leaf.n 72878 (Leaf.n 72870 (Leaf.s 72864) Leaf.e) (Leaf.n 72912 (Leaf.s 72888) Leaf.e)) (Leaf.n 72948 (Leaf.n 72936 (Leaf.s 72930) Leaf.e) (Leaf.s 72960))) (Leaf.n 73028 (Leaf.n 73004 (Leaf.n 72996 (Leaf.s 72995) Leaf.e) (Leaf.n 73010 (Leaf.s 73008) Leaf.e)) (Leaf.n 73040 (Leaf.n 73038 (Leaf.s 73034) Leaf.e) (Leaf.s 73046))))) (Leaf.n 73278 (Leaf.n 73158 (Leaf.n 73128 (Leaf.n 73098 (Leaf.n 73080 (Leaf.s 73070) Leaf.e) (Leaf.n 73124 (Leaf.s 73110) Leaf.e)) (Leaf.n 73145 (Leaf.n 73140 (Leaf.s 73136) Leaf.e) (Leaf.s 73154))) (Leaf.n 73212 (Leaf.n 73200 (Leaf.n 73184 (Leaf.s 73176) Leaf.e) (Leaf.n 73208 (Leaf.s 73206) Leaf.e)) (Leaf.n 73256 (Leaf.n 73248 (Leaf.s 73242) Leaf.e) (Leaf.s 73272)))) (Leaf.n 73386 (Leaf.n 73332 (Leaf.n 73304 (Leaf.n 73300 (Leaf.s 73290) Leaf.e) (Leaf.n 73320 (Leaf.s 73308) Leaf.e)) (Leaf.n 73368 (Leaf.n 73340 (Leaf.s 73338) Leaf.e) (Leaf.s 73380))) (Leaf.n 73440 (Leaf.n 73400 (Leaf.n 73392 (Leaf.s 73388) Leaf.e) (Leaf.n 73428 (Leaf.s 73424) Leaf.e)) (Leaf.n 73460 (Leaf.n 73458 (Leaf.s 73445) Leaf.e) (Leaf.s 73493))))))
def branch344_17 : Leaf := (Leaf.n 74112 (Leaf.n 73788 (Leaf.n 73608 (Leaf.n 73572 (Leaf.n 73542 (Leaf.n 73530 (Leaf.s 73523) Leaf.e) (Leaf.n 73568 (Leaf.s 73544) Leaf.e)) (Leaf.n 73602 (Leaf.n 73596 (Leaf.s 73578) Leaf.e) (Leaf.s 73604))) (Leaf.n 73722 (Leaf.n 73676 (Leaf.n 73650 (Leaf.s 73613) Leaf.e) (Leaf.n 73700 (Leaf.s 73692) Leaf.e)) (Leaf.n 73764 (Leaf.n 73728 (Leaf.s 73724) Leaf.e) (Leaf.s 73770)))) (Leaf.n 73920 (Leaf.n 73844 (Leaf.n 73814 (Leaf.n 73800 (Leaf.s 73794) Leaf.e) (Leaf.n 73836 (Leaf.s 73835) Leaf.e)) (Leaf.n 73886 (Leaf.n 73880 (Leaf.s 73848) Leaf.e) (Leaf.s 73913))) (Leaf.n 74046 (Leaf.n 73988 (Leaf.n 73986 (Leaf.s 73944) Leaf.e) (Leaf.n 74039 (Leaf.s 74036) Leaf.e)) (Leaf.n 74088 (Leaf.n 74069 (Leaf.s 74048) Leaf.e) (Leaf.s 74100))))) (Leaf.n 74460 (Leaf.n 74320 (Leaf.n 74180 (Leaf.n 74150 (Leaf.n 74130 (Leaf.s 74114) Leaf.e) (Leaf.n 74178 (Leaf.s 74160) Leaf.e)) (Leaf.n 74256 (Leaf.n 74232 (Leaf.s 74228) Leaf.e) (Leaf.s 74298))) (Leaf.n 74396 (Leaf.n 74376 (Leaf.n 74360 (Leaf.s 74322) Leaf.e) (Leaf.n 74390 (Leaf.s 74382) Leaf.e)) (Leaf.n 74448 (Leaf.n 74429 (Leaf.s 74414) Leaf.e) (Leaf.s 74456)))) (Leaf.n 74549 (Leaf.n 74516 (Leaf.n 74495 (Leaf.n 74474 (Leaf.s 74465) Leaf.e) (Leaf.n 74513 (Leaf.s 74496) Leaf.e)) (Leaf.n 74543 (Leaf.n 74534 (Leaf.s 74520) Leaf.e) (Leaf.s 74544))) (Leaf.n 74610 (Leaf.n 74579 (Leaf.n 74576 (Leaf.s 74568) Leaf.e) (Leaf.s 74592)) (Leaf.n 74648 (Leaf.n 74624 (Leaf.s 74616) Leaf.e) (Leaf.s 74670))))))
def branch344_18 : Leaf := (Leaf.n 75120 (Leaf.n 74888 (Leaf.n 74760 (Leaf.n 74718 (Leaf.n 74700 (Leaf.n 74699 (Leaf.s 74690) Leaf.e) (Leaf.n 74712 (Leaf.s 74705) Leaf.e)) (Leaf.n 74736 (Leaf.n 74730 (Leaf.s 74720) Leaf.e) (Leaf.s 74744))) (Leaf.n 74808 (Leaf.n 74780 (Leaf.n 74778 (Leaf.s 74776) Leaf.e) (Leaf.n 74796 (Leaf.s 74789) Leaf.e)) (Leaf.n 74864 (Leaf.n 74832 (Leaf.s 74820) Leaf.e) (Leaf.s 74880)))) (Leaf.n 75042 (Leaf.n 74984 (Leaf.n 74969 (Leaf.n 74936 (Leaf.s 74930) Leaf.e) (Leaf.n 74976 (Leaf.s 74970) Leaf.e)) (Leaf.n 75020 (Leaf.n 75012 (Leaf.s 75005) Leaf.e) (Leaf.s 75032))) (Leaf.n 75096 (Leaf.n 75060 (Leaf.n 75053 (Leaf.s 75044) Leaf.e) (Leaf.n 75090 (Leaf.s 75072) Leaf.e)) (Leaf.n 75110 (Leaf.n 75108 (Leaf.s 75104) Leaf.e) (Leaf.s 75119))))) (Leaf.n 75389 (Leaf.n 75276 (Leaf.n 75200 (Leaf.n 75168 (Leaf.n 75164 (Leaf.s 75144) Leaf.e) (Leaf.n 75198 (Leaf.s 75188) Leaf.e)) (Leaf.n 75258 (Leaf.n 75240 (Leaf.s 75210) Leaf.e) (Leaf.s 75264))) (Leaf.n 75330 (Leaf.n 75322 (Leaf.n 75293 (Leaf.s 75288) Leaf.e) (Leaf.n 75329 (Leaf.s 75324) Leaf.e)) (Leaf.n 75378 (Leaf.n 75366 (Leaf.s 75360) Leaf.e) (Leaf.s 75384)))) (Leaf.n 75578 (Leaf.n 75494 (Leaf.n 75450 (Leaf.n 75440 (Leaf.s 75420) Leaf.e) (Leaf.n 75486 (Leaf.s 75464) Leaf.e)) (Leaf.n 75560 (Leaf.n 75528 (Leaf.s 75524) Leaf.e) (Leaf.s 75570))) (Leaf.n 75660 (Leaf.n 75623 (Leaf.n 75600 (Leaf.s 75584) Leaf.e) (Leaf.s 75644)) (Leaf.n 75680 (Leaf.n 75670 (Leaf.s 75668) Leaf.e) (Leaf.s 75738))))))
def branch344_19 : Leaf := (Leaf.n 76320 (Leaf.n 76032 (Leaf.n 75870 (Leaf.n 75816 (Leaf.n 75792 (Leaf.n 75772 (Leaf.s 75768) Leaf.e) (Leaf.n 75804 (Leaf.s 75803) Leaf.e)) (Leaf.n 75836 (Leaf.n 75833 (Leaf.s 75818) Leaf.e) (Leaf.s 75852))) (Leaf.n 75950 (Leaf.n 75912 (Leaf.n 75900 (Leaf.s 75882) Leaf.e) (Leaf.n 75936 (Leaf.s 75920) Leaf.e)) (Leaf.n 76013 (Leaf.n 75983 (Leaf.s 75968) Leaf.e) (Leaf.s 76026)))) (Leaf.n 76148 (Leaf.n 76094 (Leaf.n 76050 (Leaf.n 76046 (Leaf.s 76038) Leaf.e) (Leaf.n 76092 (Leaf.s 76055) Leaf.e)) (Leaf.n 76133 (Leaf.n 76124 (Leaf.s 76109) Leaf.e) (Leaf.s 76146))) (Leaf.n 76229 (Leaf.n 76196 (Leaf.n 76190 (Leaf.s 76160) Leaf.e) (Leaf.n 76214 (Leaf.s 76208) Leaf.e)) (Leaf.n 76298 (Leaf.n 76250 (Leaf.s 76230) Leaf.e) (Leaf.s 76314))))) (Leaf.n 76596 (Leaf.n 76398 (Leaf.n 76368 (Leaf.n 76358 (Leaf.n 76350 (Leaf.s 76328) Leaf.e) (Leaf.n 76364 (Leaf.s 76362) Leaf.e)) (Leaf.n 76388 (Leaf.n 76386 (Leaf.s 76376) Leaf.e) (Leaf.s 76392))) (Leaf.n 76538 (Leaf.n 76490 (Leaf.n 76448 (Leaf.s 76416) Leaf.e) (Leaf.n 76536 (Leaf.s 76500) Leaf.e)) (Leaf.n 76556 (Leaf.n 76553 (Leaf.s 76544) Leaf.e) (Leaf.s 76560)))) (Leaf.n 76728 (Leaf.n 76643 (Leaf.n 76634 (Leaf.n 76626 (Leaf.s 76608) Leaf.e) (Leaf.n 76640 (Leaf.s 76638) Leaf.e)) (Leaf.n 76680 (Leaf.n 76679 (Leaf.s 76650) Leaf.e) (Leaf.s 76724))) (Leaf.n 76800 (Leaf.n 76760 (Leaf.n 76754 (Leaf.s 76752) Leaf.e) (Leaf.s 76788)) (Leaf.n 76890 (Leaf.n 76844 (Leaf.s 76820) Leaf.e) (Leaf.s 76926))))))
def branch344_20 : Leaf := (Leaf.n 77652 (Leaf.n 77256 (Leaf.n 77105 (Leaf.n 77033 (Leaf.n 76998 (Leaf.n 76973 (Leaf.s 76956) Leaf.e) (Leaf.n 77010 (Leaf.s 77000) Leaf.e)) (Leaf.n 77048 (Leaf.n 77040 (Leaf.s 77036) Leaf.e) (Leaf.s 77088))) (Leaf.n 77168 (Leaf.n 77136 (Leaf.n 77114 (Leaf.s 77112) Leaf.e) (Leaf.n 77156 (Leaf.s 77138) Leaf.e)) (Leaf.n 77204 (Leaf.n 77190 (Leaf.s 77184) Leaf.e) (Leaf.s 77250)))) (Leaf.n 77472 (Leaf.n 77376 (Leaf.n 77294 (Leaf.n 77286 (Leaf.s 77280) Leaf.e) (Leaf.n 77352 (Leaf.s 77340) Leaf.e)) (Leaf.n 77400 (Leaf.n 77399 (Leaf.s 77384) Leaf.e) (Leaf.s 77420))) (Leaf.n 77532 (Leaf.n 77504 (Leaf.n 77496 (Leaf.s 77495) Leaf.e) (Leaf.n 77520 (Leaf.s 77513) Leaf.e)) (Leaf.n 77580 (Leaf.n 77544 (Leaf.s 77534) Leaf.e) (Leaf.s 77616))))) (Leaf.n 78144 (Leaf.n 77910 (Leaf.n 77768 (Leaf.n 77726 (Leaf.n 77700 (Leaf.s 77693) Leaf.e) (Leaf.n 77760 (Leaf.s 77748) Leaf.e)) (Leaf.n 77850 (Leaf.n 77832 (Leaf.s 77810) Leaf.e) (Leaf.s 77900))) (Leaf.n 78044 (Leaf.n 77960 (Leaf.n 77945 (Leaf.s 77924) Leaf.e) (Leaf.n 78029 (Leaf.s 77970) Leaf.e)) (Leaf.n 78113 (Leaf.n 78080 (Leaf.s 78065) Leaf.e) (Leaf.s 78120)))) (Leaf.n 78374 (Leaf.n 78269 (Leaf.n 78209 (Leaf.n 78176 (Leaf.s 78164) Leaf.e) (Leaf.n 78264 (Leaf.s 78240) Leaf.e)) (Leaf.n 78300 (Leaf.n 78296 (Leaf.s 78288) Leaf.e) (Leaf.s 78353))) (Leaf.n 78503 (Leaf.n 78408 (Leaf.n 78402 (Leaf.s 78396) Leaf.e) (Leaf.n 78456 (Leaf.s 78450) Leaf.e)) (Leaf.n 78546 (Leaf.n 78540 (Leaf.s 78524) Leaf.e) (Leaf.s 78554))))))
def branch344_21 : Leaf := (Leaf.n 79416 (Leaf.n 78953 (Leaf.n 78818 (Leaf.n 78690 (Leaf.n 78648 (Leaf.n 78624 (Leaf.s 78600) Leaf.e) (Leaf.n 78660 (Leaf.s 78653) Leaf.e)) (Leaf.n 78720 (Leaf.n 78716 (Leaf.s 78696) Leaf.e) (Leaf.s 78738))) (Leaf.n 78860 (Leaf.n 78824 (Leaf.n 78822 (Leaf.s 78820) Leaf.e) (Leaf.n 78848 (Leaf.s 78833) Leaf.e)) (Leaf.n 78936 (Leaf.n 78884 (Leaf.s 78869) Leaf.e) (Leaf.s 78944)))) (Leaf.n 79178 (Leaf.n 79094 (Leaf.n 79004 (Leaf.n 79002 (Leaf.s 78960) Leaf.e) (Leaf.n 79090 (Leaf.s 79056) Leaf.e)) (Leaf.n 79128 (Leaf.n 79115 (Leaf.s 79100) Leaf.e) (Leaf.s 79170))) (Leaf.n 79362 (Leaf.n 79259 (Leaf.n 79244 (Leaf.s 79200) Leaf.e) (Leaf.n 79310 (Leaf.s 79296) Leaf.e)) (Leaf.n 79388 (Leaf.n 79379 (Leaf.s 79368) Leaf.e) (Leaf.s 79408))))) (Leaf.n 80036 (Leaf.n 79745 (Leaf.n 79548 (Leaf.n 79508 (Leaf.n 79488 (Leaf.s 79482) Leaf.e) (Leaf.n 79530 (Leaf.s 79529) Leaf.e)) (Leaf.n 79632 (Leaf.n 79616 (Leaf.s 79560) Leaf.e) (Leaf.s 79692))) (Leaf.n 79902 (Leaf.n 79808 (Leaf.n 79800 (Leaf.s 79788) Leaf.e) (Leaf.n 79886 (Leaf.s 79848) Leaf.e)) (Leaf.n 80000 (Leaf.n 79968 (Leaf.s 79920) Leaf.e) (Leaf.s 80024)))) (Leaf.n 80249 (Leaf.n 80159 (Leaf.n 80076 (Leaf.n 80058 (Leaf.s 80040) Leaf.e) (Leaf.n 80136 (Leaf.s 80084) Leaf.e)) (Leaf.n 80204 (Leaf.n 80192 (Leaf.s 80178) Leaf.e) (Leaf.s 80232))) (Leaf.n 80316 (Leaf.n 80280 (Leaf.n 80274 (Leaf.s 80250) Leaf.e) (Leaf.s 80288)) (Leaf.n 80388 (Leaf.n 80348 (Leaf.s 80324) Leaf.e) (Leaf.s 80390))))))
def branch344_22 : Leaf := (Leaf.n 81312 (Leaf.n 80808 (Leaf.n 80580 (Leaf.n 80496 (Leaf.n 80418 (Leaf.n 80414 (Leaf.s 80408) Leaf.e) (Leaf.n 80472 (Leaf.s 80420) Leaf.e)) (Leaf.n 80520 (Leaf.n 80516 (Leaf.s 80498) Leaf.e) (Leaf.s 80570))) (Leaf.n 80712 (Leaf.n 80669 (Leaf.n 80654 (Leaf.s 80640) Leaf.e) (Leaf.n 80705 (Leaf.s 80682) Leaf.e)) (Leaf.n 80782 (Leaf.n 80780 (Leaf.s 80760) Leaf.e) (Leaf.s 80784)))) (Leaf.n 81143 (Leaf.n 80984 (Leaf.n 80868 (Leaf.n 80864 (Leaf.s 80850) Leaf.e) (Leaf.n 80970 (Leaf.s 80960) Leaf.e)) (Leaf.n 81120 (Leaf.n 81090 (Leaf.s 81000) Leaf.e) (Leaf.s 81128))) (Leaf.n 81236 (Leaf.n 81194 (Leaf.n 81180 (Leaf.s 81144) Leaf.e) (Leaf.n 81216 (Leaf.s 81209) Leaf.e)) (Leaf.n 81288 (Leaf.n 81263 (Leaf.s 81258) Leaf.e) (Leaf.s 81305))))) (Leaf.n 81972 (Leaf.n 81596 (Leaf.n 81480 (Leaf.n 81360 (Leaf.n 81330 (Leaf.s 81328) Leaf.e) (Leaf.n 81400 (Leaf.s 81378) Leaf.e)) (Leaf.n 81563 (Leaf.n 81540 (Leaf.s 81536) Leaf.e) (Leaf.s 81588))) (Leaf.n 81750 (Leaf.n 81704 (Leaf.n 81672 (Leaf.s 81648) Leaf.e) (Leaf.n 81740 (Leaf.s 81732) Leaf.e)) (Leaf.n 81900 (Leaf.n 81834 (Leaf.s 81792) Leaf.e) (Leaf.s 81920)))) (Leaf.n 82296 (Leaf.n 82124 (Leaf.n 82080 (Leaf.n 82050 (Leaf.s 82008) Leaf.e) (Leaf.n 82115 (Leaf.s 82100) Leaf.e)) (Leaf.n 82200 (Leaf.n 82170 (Leaf.s 82128) Leaf.e) (Leaf.s 82218))) (Leaf.n 82544 (Leaf.n 82416 (Leaf.n 82368 (Leaf.s 82362) Leaf.e) (Leaf.s 82529)) (Leaf.n 82668 (Leaf.n 82656 (Leaf.s 82592) Leaf.e) (Leaf.s 82680))))))
def branch344_23 : Leaf := (Leaf.n 83808 (Leaf.n 83300 (Leaf.n 83010 (Leaf.n 82880 (Leaf.n 82792 (Leaf.n 82770 (Leaf.s 82734) Leaf.e) (Leaf.n 82874 (Leaf.s 82800) Leaf.e)) (Leaf.n 82944 (Leaf.n 82938 (Leaf.s 82908) Leaf.e) (Leaf.s 82956))) (Leaf.n 83136 (Leaf.n 83084 (Leaf.n 83076 (Leaf.s 83034) Leaf.e) (Leaf.n 83100 (Leaf.s 83088) Leaf.e)) (Leaf.n 83256 (Leaf.n 83160 (Leaf.s 83144) Leaf.e) (Leaf.s 83292)))) (Leaf.n 83525 (Leaf.n 83490 (Leaf.n 83400 (Leaf.n 83316 (Leaf.s 83309) Leaf.e) (Leaf.n 83460 (Leaf.s 83420) Leaf.e)) (Leaf.n 83519 (Leaf.n 83504 (Leaf.s 83496) Leaf.e) (Leaf.s 83520))) (Leaf.n 83658 (Leaf.n 83624 (Leaf.n 83540 (Leaf.s 83538) Leaf.e) (Leaf.n 83634 (Leaf.s 83630) Leaf.e)) (Leaf.n 83768 (Leaf.n 83720 (Leaf.s 83664) Leaf.e) (Leaf.s 83798))))) (Leaf.n 84546 (Leaf.n 84096 (Leaf.n 83880 (Leaf.n 83838 (Leaf.n 83820 (Leaf.s 83810) Leaf.e) (Leaf.n 83864 (Leaf.s 83850) Leaf.e)) (Leaf.n 83976 (Leaf.n 83952 (Leaf.s 83939) Leaf.e) (Leaf.s 84044))) (Leaf.n 84360 (Leaf.n 84168 (Leaf.n 84140 (Leaf.s 84134) Leaf.e) (Leaf.n 84288 (Leaf.s 84180) Leaf.e)) (Leaf.n 84480 (Leaf.n 84449 (Leaf.s 84368) Leaf.e) (Leaf.s 84509)))) (Leaf.n 84864 (Leaf.n 84680 (Leaf.n 84570 (Leaf.n 84560 (Leaf.s 84552) Leaf.e) (Leaf.n 84672 (Leaf.s 84660) Leaf.e)) (Leaf.n 84816 (Leaf.n 84744 (Leaf.s 84728) Leaf.e) (Leaf.s 84824))) (Leaf.n 84968 (Leaf.n 84920 (Leaf.n 84908 (Leaf.s 84884) Leaf.e) (Leaf.s 84944)) (Leaf.n 85124 (Leaf.n 85080 (Leaf.s 85008) Leaf.e) (Leaf.s 85176))))))
def branch344_24 : Leaf := (Leaf.n 86352 (Leaf.n 85890 (Leaf.n 85536 (Leaf.n 85316 (Leaf.n 85248 (Leaf.n 85236 (Leaf.s 85232) Leaf.e) (Leaf.n 85304 (Leaf.s 85289) Leaf.e)) (Leaf.n 85428 (Leaf.n 85400 (Leaf.s 85338) Leaf.e) (Leaf.s 85500))) (Leaf.n 85800 (Leaf.n 85650 (Leaf.n 85648 (Leaf.s 85608) Leaf.e) (Leaf.n 85680 (Leaf.s 85664) Leaf.e)) (Leaf.n 85860 (Leaf.n 85848 (Leaf.s 85829) Leaf.e) (Leaf.s 85880)))) (Leaf.n 86129 (Leaf.n 86016 (Leaf.n 85986 (Leaf.n 85968 (Leaf.s 85925) Leaf.e) (Leaf.n 86010 (Leaf.s 86000) Leaf.e)) (Leaf.n 86058 (Leaf.n 86034 (Leaf.s 86024) Leaf.e) (Leaf.s 86063))) (Leaf.n 86200 (Leaf.n 86152 (Leaf.n 86144 (Leaf.s 86130) Leaf.e) (Leaf.n 86186 (Leaf.s 86178) Leaf.e)) (Leaf.n 86310 (Leaf.n 86276 (Leaf.s 86210) Leaf.e) (Leaf.s 86340))))) (Leaf.n 87048 (Leaf.n 86636 (Leaf.n 86510 (Leaf.n 86424 (Leaf.n 86400 (Leaf.s 86394) Leaf.e) (Leaf.n 86448 (Leaf.s 86436) Leaf.e)) (Leaf.n 86603 (Leaf.n 86592 (Leaf.s 86549) Leaf.e) (Leaf.s 86610))) (Leaf.n 86780 (Leaf.n 86724 (Leaf.n 86670 (Leaf.s 86640) Leaf.e) (Leaf.n 86760 (Leaf.s 86730) Leaf.e)) (Leaf.n 86948 (Leaf.n 86940 (Leaf.s 86864) Leaf.e) (Leaf.s 87000)))) (Leaf.n 87368 (Leaf.n 87215 (Leaf.n 87140 (Leaf.n 87120 (Leaf.s 87068) Leaf.e) (Leaf.n 87192 (Leaf.s 87186) Leaf.e)) (Leaf.n 87300 (Leaf.n 87288 (Leaf.s 87284) Leaf.e) (Leaf.s 87330))) (Leaf.n 87516 (Leaf.n 87464 (Leaf.n 87456 (Leaf.s 87372) Leaf.e) (Leaf.n 87500 (Leaf.s 87480) Leaf.e)) (Leaf.n 87672 (Leaf.n 87648 (Leaf.s 87618) Leaf.e) (Leaf.s 87716))))))
def branch344_25 : Leaf := (Leaf.n 89056 (Leaf.n 88356 (Leaf.n 88128 (Leaf.n 87978 (Leaf.n 87828 (Leaf.n 87824 (Leaf.s 87820) Leaf.e) (Leaf.n 87863 (Leaf.s 87840) Leaf.e)) (Leaf.n 88040 (Leaf.n 88008 (Leaf.s 87995) Leaf.e) (Leaf.s 88103))) (Leaf.n 88268 (Leaf.n 88218 (Leaf.n 88200 (Leaf.s 88166) Leaf.e) (Leaf.n 88244 (Leaf.s 88242) Leaf.e)) (Leaf.n 88352 (Leaf.n 88344 (Leaf.s 88332) Leaf.e) (Leaf.s 88355)))) (Leaf.n 88740 (Leaf.n 88672 (Leaf.n 88440 (Leaf.n 88392 (Leaf.s 88376) Leaf.e) (Leaf.n 88608 (Leaf.s 88458) Leaf.e)) (Leaf.n 88733 (Leaf.n 88704 (Leaf.s 88692) Leaf.e) (Leaf.s 88736))) (Leaf.n 88920 (Leaf.n 88880 (Leaf.n 88872 (Leaf.s 88800) Leaf.e) (Leaf.n 88898 (Leaf.s 88896) Leaf.e)) (Leaf.n 89033 (Leaf.n 89024 (Leaf.s 88968) Leaf.e) (Leaf.s 89040))))) (Leaf.n 89948 (Leaf.n 89388 (Leaf.n 89250 (Leaf.n 89144 (Leaf.n 89136 (Leaf.s 89084) Leaf.e) (Leaf.n 89180 (Leaf.s 89148) Leaf.e)) (Leaf.n 89352 (Leaf.n 89300 (Leaf.s 89280) Leaf.e) (Leaf.s 89376))) (Leaf.n 89778 (Leaf.n 89658 (Leaf.n 89444 (Leaf.s 89426) Leaf.e) (Leaf.n 89670 (Leaf.s 89663) Leaf.e)) (Leaf.n 89856 (Leaf.n 89850 (Leaf.s 89826) Leaf.e) (Leaf.s 89922)))) (Leaf.n 90306 (Leaf.n 90155 (Leaf.n 90012 (Leaf.n 90000 (Leaf.s 89984) Leaf.e) (Leaf.n 90090 (Leaf.s 90035) Leaf.e)) (Leaf.n 90228 (Leaf.n 90216 (Leaf.s 90168) Leaf.e) (Leaf.s 90282))) (Leaf.n 90599 (Leaf.n 90365 (Leaf.n 90312 (Leaf.s 90308) Leaf.e) (Leaf.s 90480)) (Leaf.n 90720 (Leaf.n 90636 (Leaf.s 90600) Leaf.e) (Leaf.s 90862))))))
def branch344_26 : Leaf := (Leaf.n 92250 (Leaf.n 91548 (Leaf.n 91260 (Leaf.n 91064 (Leaf.n 90956 (Leaf.n 90944 (Leaf.s 90918) Leaf.e) (Leaf.n 91038 (Leaf.s 91032) Leaf.e)) (Leaf.n 91208 (Leaf.n 91200 (Leaf.s 91080) Leaf.e) (Leaf.s 91218))) (Leaf.n 91463 (Leaf.n 91289 (Leaf.n 91280 (Leaf.s 91266) Leaf.e) (Leaf.n 91416 (Leaf.s 91392) Leaf.e)) (Leaf.n 91512 (Leaf.n 91488 (Leaf.s 91478) Leaf.e) (Leaf.s 91520)))) (Leaf.n 91985 (Leaf.n 91793 (Leaf.n 91716 (Leaf.n 91608 (Leaf.s 91595) Leaf.e) (Leaf.n 91784 (Leaf.s 91754) Leaf.e)) (Leaf.n 91872 (Leaf.n 91832 (Leaf.s 91800) Leaf.e) (Leaf.s 91936))) (Leaf.n 92099 (Leaf.n 92028 (Leaf.n 92015 (Leaf.s 92010) Leaf.e) (Leaf.n 92040 (Leaf.s 92036) Leaf.e)) (Leaf.n 92208 (Leaf.n 92160 (Leaf.s 92129) Leaf.e) (Leaf.s 92232))))) (Leaf.n 92904 (Leaf.n 92700 (Leaf.n 92472 (Leaf.n 92363 (Leaf.n 92352 (Leaf.s 92324) Leaf.e) (Leaf.n 92450 (Leaf.s 92400) Leaf.e)) (Leaf.n 92576 (Leaf.n 92538 (Leaf.s 92520) Leaf.e) (Leaf.s 92684))) (Leaf.n 92800 (Leaf.n 92760 (Leaf.n 92759 (Leaf.s 92730) Leaf.e) (Leaf.n 92783 (Leaf.s 92765) Leaf.e)) (Leaf.n 92848 (Leaf.n 92810 (Leaf.s 92808) Leaf.e) (Leaf.s 92880)))) (Leaf.n 93240 (Leaf.n 93024 (Leaf.n 92960 (Leaf.n 92936 (Leaf.s 92922) Leaf.e) (Leaf.n 92993 (Leaf.s 92988) Leaf.e)) (Leaf.n 93119 (Leaf.n 93080 (Leaf.s 93060) Leaf.e) (Leaf.s 93188))) (Leaf.n 93479 (Leaf.n 93353 (Leaf.n 93350 (Leaf.s 93344) Leaf.e) (Leaf.s 93450)) (Leaf.n 93608 (Leaf.n 93588 (Leaf.s 93569) Leaf.e) (Leaf.s 93618))))))
def branch344_27 : Leaf := (Leaf.n 95048 (Leaf.n 94505 (Leaf.n 94188 (Leaf.n 93960 (Leaf.n 93744 (Leaf.n 93720 (Leaf.s 93696) Leaf.e) (Leaf.n 93912 (Leaf.s 93840) Leaf.e)) (Leaf.n 94130 (Leaf.n 94079 (Leaf.s 93984) Leaf.e) (Leaf.s 94158))) (Leaf.n 94380 (Leaf.n 94340 (Leaf.n 94304 (Leaf.s 94248) Leaf.e) (Leaf.n 94364 (Leaf.s 94350) Leaf.e)) (Leaf.n 94466 (Leaf.n 94416 (Leaf.s 94392) Leaf.e) (Leaf.s 94500)))) (Leaf.n 94752 (Leaf.n 94632 (Leaf.n 94560 (Leaf.n 94548 (Leaf.s 94520) Leaf.e) (Leaf.n 94628 (Leaf.s 94608) Leaf.e)) (Leaf.n 94736 (Leaf.n 94703 (Leaf.s 94644) Leaf.e) (Leaf.s 94746))) (Leaf.n 94943 (Leaf.n 94896 (Leaf.n 94842 (Leaf.s 94770) Leaf.e) (Leaf.n 94940 (Leaf.s 94898) Leaf.e)) (Leaf.n 95000 (Leaf.n 94980 (Leaf.s 94962) Leaf.e) (Leaf.s 95004))))) (Leaf.n 95844 (Leaf.n 95466 (Leaf.n 95256 (Leaf.n 95130 (Leaf.n 95106 (Leaf.s 95060) Leaf.e) (Leaf.n 95204 (Leaf.s 95165) Leaf.e)) (Leaf.n 95384 (Leaf.n 95360 (Leaf.s 95324) Leaf.e) (Leaf.s 95400))) (Leaf.n 95688 (Leaf.n 95615 (Leaf.n 95592 (Leaf.s 95528) Leaf.e) (Leaf.n 95670 (Leaf.s 95616) Leaf.e)) (Leaf.n 95820 (Leaf.n 95780 (Leaf.s 95720) Leaf.e) (Leaf.s 95832)))) (Leaf.n 96395 (Leaf.n 96186 (Leaf.n 96120 (Leaf.n 95892 (Leaf.s 95862) Leaf.e) (Leaf.n 96168 (Leaf.s 96162) Leaf.e)) (Leaf.n 96264 (Leaf.n 96248 (Leaf.s 96240) Leaf.e) (Leaf.s 96348))) (Leaf.n 96600 (Leaf.n 96570 (Leaf.n 96444 (Leaf.s 96416) Leaf.e) (Leaf.s 96576)) (Leaf.n 96768 (Leaf.n 96720 (Leaf.s 96696) Leaf.e) (Leaf.s 96809))))))
def branch344_28 : Leaf := (Leaf.n 99000 (Leaf.n 98000 (Leaf.n 97580 (Leaf.n 97385 (Leaf.n 97152 (Leaf.n 97020 (Leaf.s 96954) Leaf.e) (Leaf.n 97218 (Leaf.s 97200) Leaf.e)) (Leaf.n 97544 (Leaf.n 97512 (Leaf.s 97410) Leaf.e) (Leaf.s 97565))) (Leaf.n 97860 (Leaf.n 97763 (Leaf.n 97722 (Leaf.s 97650) Leaf.e) (Leaf.n 97799 (Leaf.s 97776) Leaf.e)) (Leaf.n 97895 (Leaf.n 97868 (Leaf.s 97865) Leaf.e) (Leaf.s 97920)))) (Leaf.n 98558 (Leaf.n 98369 (Leaf.n 98189 (Leaf.n 98112 (Leaf.s 98100) Leaf.e) (Leaf.n 98280 (Leaf.s 98250) Leaf.e)) (Leaf.n 98496 (Leaf.n 98490 (Leaf.s 98480) Leaf.e) (Leaf.s 98516))) (Leaf.n 98802 (Leaf.n 98624 (Leaf.n 98580 (Leaf.s 98568) Leaf.e) (Leaf.n 98712 (Leaf.s 98676) Leaf.e)) (Leaf.n 98916 (Leaf.n 98910 (Leaf.s 98898) Leaf.e) (Leaf.s 98978))))) (Leaf.n 100118 (Leaf.n 99524 (Leaf.n 99360 (Leaf.n 99128 (Leaf.n 99120 (Leaf.s 99008) Leaf.e) (Leaf.n 99344 (Leaf.s 99329) Leaf.e)) (Leaf.n 99464 (Leaf.n 99456 (Leaf.s 99380) Leaf.e) (Leaf.s 99488))) (Leaf.n 99840 (Leaf.n 99612 (Leaf.n 99600 (Leaf.s 99575) Leaf.e) (Leaf.n 99800 (Leaf.s 99666) Leaf.e)) (Leaf.n 99980 (Leaf.n 99944 (Leaf.s 99858) Leaf.e) (Leaf.s 100085)))) (Leaf.n 100913 (Leaf.n 100604 (Leaf.n 100212 (Leaf.n 100170 (Leaf.s 100136) Leaf.e) (Leaf.n 100464 (Leaf.s 100320) Leaf.e)) (Leaf.n 100776 (Leaf.n 100664 (Leaf.s 100608) Leaf.e) (Leaf.s 100800))) (Leaf.n 101144 (Leaf.n 101000 (Leaf.n 100968 (Leaf.s 100916) Leaf.e) (Leaf.n 101093 (Leaf.s 101010) Leaf.e)) (Leaf.n 101248 (Leaf.n 101178 (Leaf.s 101160) Leaf.e) (Leaf.s 101250))))))
def branch344_29 : Leaf := (Leaf.n 103700 (Leaf.n 102600 (Leaf.n 102053 (Leaf.n 101568 (Leaf.n 101400 (Leaf.n 101388 (Leaf.s 101370) Leaf.e) (Leaf.n 101556 (Leaf.s 101530) Leaf.e)) (Leaf.n 101948 (Leaf.n 101936 (Leaf.s 101834) Leaf.e) (Leaf.s 101970))) (Leaf.n 102378 (Leaf.n 102120 (Leaf.n 102116 (Leaf.s 102080) Leaf.e) (Leaf.n 102299 (Leaf.s 102188) Leaf.e)) (Leaf.n 102540 (Leaf.n 102509 (Leaf.s 102456) Leaf.e) (Leaf.s 102582)))) (Leaf.n 103230 (Leaf.n 102816 (Leaf.n 102779 (Leaf.n 102762 (Leaf.s 102660) Leaf.e) (Leaf.n 102810 (Leaf.s 102809) Leaf.e)) (Leaf.n 103016 (Leaf.n 102960 (Leaf.s 102834) Leaf.e) (Leaf.s 103223))) (Leaf.n 103500 (Leaf.n 103360 (Leaf.n 103320 (Leaf.s 103296) Leaf.e) (Leaf.n 103452 (Leaf.s 103448) Leaf.e)) (Leaf.n 103634 (Leaf.n 103619 (Leaf.s 103530) Leaf.e) (Leaf.s 103680))))) (Leaf.n 105200 (Leaf.n 104370 (Leaf.n 103998 (Leaf.n 103878 (Leaf.n 103842 (Leaf.s 103840) Leaf.e) (Leaf.n 103992 (Leaf.s 103896) Leaf.e)) (Leaf.n 104192 (Leaf.n 104024 (Leaf.s 104000) Leaf.e) (Leaf.s 104348))) (Leaf.n 104832 (Leaf.n 104682 (Leaf.n 104510 (Leaf.s 104496) Leaf.e) (Leaf.n 104748 (Leaf.s 104730) Leaf.e)) (Leaf.n 105096 (Leaf.n 105090 (Leaf.s 105000) Leaf.e) (Leaf.s 105120)))) (Leaf.n 105600 (Leaf.n 105456 (Leaf.n 105336 (Leaf.n 105330 (Leaf.s 105203) Leaf.e) (Leaf.n 105428 (Leaf.s 105360) Leaf.e)) (Leaf.n 105536 (Leaf.n 105480 (Leaf.s 105464) Leaf.e) (Leaf.s 105593))) (Leaf.n 106092 (Leaf.n 105944 (Leaf.n 105798 (Leaf.s 105690) Leaf.e) (Leaf.s 105989)) (Leaf.n 106272 (Leaf.n 106260 (Leaf.s 106184) Leaf.e) (Leaf.s 106289))))))
def branch344_30 : Leaf := (Leaf.n 109986 (Leaf.n 107723 (Leaf.n 107016 (Leaf.n 106769 (Leaf.n 106560 (Leaf.n 106530 (Leaf.s 106484) Leaf.e) (Leaf.n 106716 (Leaf.s 106604) Leaf.e)) (Leaf.n 106940 (Leaf.n 106860 (Leaf.s 106848) Leaf.e) (Leaf.s 106950))) (Leaf.n 107315 (Leaf.n 107256 (Leaf.n 107250 (Leaf.s 107238) Leaf.e) (Leaf.n 107310 (Leaf.s 107280) Leaf.e)) (Leaf.n 107675 (Leaf.n 107520 (Leaf.s 107448) Leaf.e) (Leaf.s 107696)))) (Leaf.n 109124 (Leaf.n 108528 (Leaf.n 108200 (Leaf.n 108173 (Leaf.s 107880) Leaf.e) (Leaf.n 108432 (Leaf.s 108360) Leaf.e)) (Leaf.n 108830 (Leaf.n 108668 (Leaf.s 108584) Leaf.e) (Leaf.s 109098))) (Leaf.n 109428 (Leaf.n 109368 (Leaf.n 109340 (Leaf.s 109208) Leaf.e) (Leaf.n 109424 (Leaf.s 109409) Leaf.e)) (Leaf.n 109824 (Leaf.n 109655 (Leaf.s 109640) Leaf.e) (Leaf.s 109944))))) (Leaf.n 111488 (Leaf.n 110873 (Leaf.n 110376 (Leaf.n 110108 (Leaf.n 110100 (Leaf.s 110058) Leaf.e) (Leaf.n 110255 (Leaf.s 110220) Leaf.e)) (Leaf.n 110592 (Leaf.n 110579 (Leaf.s 110418) Leaf.e) (Leaf.s 110744))) (Leaf.n 111155 (Leaf.n 110946 (Leaf.n 110936 (Leaf.s 110880) Leaf.e) (Leaf.n 111072 (Leaf.s 111020) Leaf.e)) (Leaf.n 111300 (Leaf.n 111230 (Leaf.s 111173) Leaf.e) (Leaf.s 111476)))) (Leaf.n 112649 (Leaf.n 112140 (Leaf.n 111839 (Leaf.n 111696 (Leaf.s 111665) Leaf.e) (Leaf.n 112128 (Leaf.s 112016) Leaf.e)) (Leaf.n 112484 (Leaf.n 112242 (Leaf.s 112214) Leaf.e) (Leaf.s 112544))) (Leaf.n 113435 (Leaf.n 112998 (Leaf.n 112883 (Leaf.s 112656) Leaf.e) (Leaf.s 113400)) (Leaf.n 113760 (Leaf.n 113750 (Leaf.s 113744) Leaf.e) (Leaf.s 113780))))))
def branch344_31 : Leaf := (Leaf.n 119514 (Leaf.n 115752 (Leaf.n 114720 (Leaf.n 114455 (Leaf.n 114140 (Leaf.n 114048 (Leaf.s 114000) Leaf.e) (Leaf.n 114260 (Leaf.s 114240) Leaf.e)) (Leaf.n 114623 (Leaf.n 114608 (Leaf.s 114480) Leaf.e) (Leaf.s 114636))) (Leaf.n 115184 (Leaf.n 114800 (Leaf.n 114794 (Leaf.s 114756) Leaf.e) (Leaf.n 115128 (Leaf.s 114912) Leaf.e)) (Leaf.n 115362 (Leaf.n 115260 (Leaf.s 115230) Leaf.e) (Leaf.s 115698)))) (Leaf.n 117416 (Leaf.n 116600 (Leaf.n 116226 (Leaf.n 116082 (Leaf.s 116016) Leaf.e) (Leaf.n 116568 (Leaf.s 116358) Leaf.e)) (Leaf.n 116850 (Leaf.n 116820 (Leaf.s 116744) Leaf.e) (Leaf.s 116969))) (Leaf.n 118956 (Leaf.n 118103 (Leaf.n 118064 (Leaf.s 117920) Leaf.e) (Leaf.n 118650 (Leaf.s 118272) Leaf.e)) (Leaf.n 119324 (Leaf.n 119273 (Leaf.s 119009) Leaf.e) (Leaf.s 119328))))) (Leaf.n 129948 (Leaf.n 122808 (Leaf.n 120744 (Leaf.n 120372 (Leaf.n 120156 (Leaf.s 119540) Leaf.e) (Leaf.n 120432 (Leaf.s 120408) Leaf.e)) (Leaf.n 121422 (Leaf.n 121350 (Leaf.s 121196) Leaf.e) (Leaf.s 122708))) (Leaf.n 127320 (Leaf.n 124529 (Leaf.n 124313 (Leaf.s 123158) Leaf.e) (Leaf.n 124938 (Leaf.s 124548) Leaf.e)) (Leaf.n 129798 (Leaf.n 128669 (Leaf.s 128648) Leaf.e) (Leaf.s 129920)))) (Leaf.n 144144 (Leaf.n 136920 (Leaf.n 132449 (Leaf.n 131075 (Leaf.s 129960) Leaf.e) (Leaf.n 136190 (Leaf.s 134264) Leaf.e)) (Leaf.n 141000 (Leaf.n 140760 (Leaf.s 138980) Leaf.e) (Leaf.s 141480))) (Leaf.n 151544 (Leaf.n 149856 (Leaf.n 147960 (Leaf.s 144524) Leaf.e) (Leaf.s 151004)) (Leaf.n 157703 (Leaf.n 157122 (Leaf.s 154244) Leaf.e) (Leaf.s 168000))))))
def leaves344 : Leaf := (Leaf.n 72644 (Leaf.n 68111 (Leaf.n 66689 (Leaf.n 66024 (Leaf.n 65682 branch344_0 branch344_1) (Leaf.n 66344 branch344_2 branch344_3)) (Leaf.n 67396 (Leaf.n 67040 branch344_4 branch344_5) (Leaf.n 67734 branch344_6 branch344_7))) (Leaf.n 69540 (Leaf.n 68796 (Leaf.n 68432 branch344_8 branch344_9) (Leaf.n 69174 branch344_10 branch344_11)) (Leaf.n 70610 (Leaf.n 69948 branch344_12 branch344_13) (Leaf.n 71630 branch344_14 branch344_15)))) (Leaf.n 85220 (Leaf.n 76950 (Leaf.n 74675 (Leaf.n 73505 branch344_16 branch344_17) (Leaf.n 75750 branch344_18 branch344_19)) (Leaf.n 80400 (Leaf.n 78590 branch344_20 branch344_21) (Leaf.n 82698 branch344_22 branch344_23))) (Leaf.n 96824 (Leaf.n 90888 (Leaf.n 87768 branch344_24 branch344_25) (Leaf.n 93668 branch344_26 branch344_27)) (Leaf.n 106392 (Leaf.n 101304 branch344_28 branch344_29) (Leaf.n 113880 branch344_30 branch344_31)))))

def savedTree (i : ℕ) : Leaf := if i > 344 || i%8 != 0 then Leaf.e else (if i < 176 then (if i < 88 then (if i < 48 then (if i < 24 then (if i < 16 then (if i = 8 then leaves8 else Leaf.e) else (if i = 16 then leaves16 else Leaf.e)) else (if i < 32 then (if i = 24 then leaves24 else Leaf.e) else (if i < 40 then (if i = 32 then leaves32 else Leaf.e) else (if i = 40 then leaves40 else Leaf.e)))) else (if i < 64 then (if i < 56 then (if i = 48 then leaves48 else Leaf.e) else (if i = 56 then leaves56 else Leaf.e)) else (if i < 72 then (if i = 64 then leaves64 else Leaf.e) else (if i < 80 then (if i = 72 then leaves72 else Leaf.e) else (if i = 80 then leaves80 else Leaf.e))))) else (if i < 128 then (if i < 104 then (if i < 96 then (if i = 88 then leaves88 else Leaf.e) else (if i = 96 then leaves96 else Leaf.e)) else (if i < 112 then (if i = 104 then leaves104 else Leaf.e) else (if i < 120 then (if i = 112 then leaves112 else Leaf.e) else (if i = 120 then leaves120 else Leaf.e)))) else (if i < 152 then (if i < 136 then (if i = 128 then leaves128 else Leaf.e) else (if i < 144 then (if i = 136 then leaves136 else Leaf.e) else (if i = 144 then leaves144 else Leaf.e))) else (if i < 160 then (if i = 152 then leaves152 else Leaf.e) else (if i < 168 then (if i = 160 then leaves160 else Leaf.e) else (if i = 168 then leaves168 else Leaf.e)))))) else (if i < 264 then (if i < 216 then (if i < 192 then (if i < 184 then (if i = 176 then leaves176 else Leaf.e) else (if i = 184 then leaves184 else Leaf.e)) else (if i < 200 then (if i = 192 then leaves192 else Leaf.e) else (if i < 208 then (if i = 200 then leaves200 else Leaf.e) else (if i = 208 then leaves208 else Leaf.e)))) else (if i < 240 then (if i < 224 then (if i = 216 then leaves216 else Leaf.e) else (if i < 232 then (if i = 224 then leaves224 else Leaf.e) else (if i = 232 then leaves232 else Leaf.e))) else (if i < 248 then (if i = 240 then leaves240 else Leaf.e) else (if i < 256 then (if i = 248 then leaves248 else Leaf.e) else (if i = 256 then leaves256 else Leaf.e))))) else (if i < 304 then (if i < 280 then (if i < 272 then (if i = 264 then leaves264 else Leaf.e) else (if i = 272 then leaves272 else Leaf.e)) else (if i < 288 then (if i = 280 then leaves280 else Leaf.e) else (if i < 296 then (if i = 288 then leaves288 else Leaf.e) else (if i = 296 then leaves296 else Leaf.e)))) else (if i < 328 then (if i < 312 then (if i = 304 then leaves304 else Leaf.e) else (if i < 320 then (if i = 312 then leaves312 else Leaf.e) else (if i = 320 then leaves320 else Leaf.e))) else (if i < 336 then (if i = 328 then leaves328 else Leaf.e) else (if i < 344 then (if i = 336 then leaves336 else Leaf.e) else (if i = 344 then leaves344 else Leaf.e)))))))

end TotientSync

namespace TotientSync

def evaluatedPhi (n : ℕ) : ℕ :=
  if n ≤ 2250000 then A380415Totient.quick 22 n else n.totient

theorem evaluatedPhi_eq (n : ℕ) : evaluatedPhi n = n.totient := by
  unfold evaluatedPhi
  split
  · rename_i h
    exact A380415Totient.quick_correct 22 n h (by norm_num; omega)
  · rfl

def gate (k : ℕ) : Bool := k ≥ 400 || row evaluatedPhi caps savedTree k

theorem closure (blocks : ∀ j < 25, every gate 4 (16*j) = true) :
    OMA.R_oeis_a380415_R1.H2 := by
  apply seeds
  intro x hx
  apply row_sound evaluatedPhi caps savedTree evaluatedPhi_eq 399 _ 399 (by decide) x
  · exact Or.inl (show x < 1000400 by omega)
  · intro k hk
    have h := every_spec 4 (16*(k/16)) k (blocks (k/16) (by omega)) (by omega) (by norm_num; omega)
    rcases Bool.or_eq_true_iff.mp h with skip|ok
    · have := of_decide_eq_true skip
      omega
    · exact ok

end TotientSync

namespace TotientSync

def tile (k b l : ℕ) : Bool :=
  every (fun x => x ≥ caps k || walk evaluatedPhi caps (fun j y => (savedTree j).has y) k x) b l

theorem joinTile (k b l : ℕ) (a : tile k b l = true)
    (c : tile k b (l+2^b) = true) : tile k (b+1) l = true :=
  Bool.and_eq_true_iff.mpr ⟨a,c⟩

theorem checkedRow (k b l : ℕ) (hb : Nat.clog 2 (caps k - start caps k) = b)
    (hl : start caps k = l)
    (hs : (savedTree k).check (walk evaluatedPhi caps (fun j y => (savedTree j).has y) k) = true)
    (tiles : tile k b l = true) : gate k = true := by
  apply Bool.or_eq_true_iff.mpr
  right
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hs,Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
  rw [hb,hl]
  exact tiles

theorem joinGates (b l : ℕ) (a : every gate b l = true)
    (c : every gate b (l+2^b) = true) : every gate (b+1) l = true :=
  Bool.and_eq_true_iff.mpr ⟨a,c⟩

end TotientSync

open TotientSync

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000000 in
theorem OMA.solution : OMA.R_oeis_a380415_R1.H2 := by
  apply TotientSync.closure
  have b0 : TotientSync.every TotientSync.gate 4 0 = true := by
    decide +kernel
  have b1 : TotientSync.every TotientSync.gate 4 16 = true := by
    decide +kernel
  have b2 : TotientSync.every TotientSync.gate 4 32 = true := by
    decide +kernel
  have b3 : TotientSync.every TotientSync.gate 4 48 = true := by
    decide +kernel
  have b4 : TotientSync.every TotientSync.gate 4 64 = true := by
    decide +kernel
  have b5 : TotientSync.every TotientSync.gate 4 80 = true := by
    decide +kernel
  have b6 : TotientSync.every TotientSync.gate 4 96 = true := by
    decide +kernel
  have b7 : TotientSync.every TotientSync.gate 4 112 = true := by
    decide +kernel
  have b8 : TotientSync.every TotientSync.gate 4 128 = true := by
    decide +kernel
  have b9 : TotientSync.every TotientSync.gate 4 144 = true := by
    decide +kernel
  have b10 : TotientSync.every TotientSync.gate 4 160 = true := by
    decide +kernel
  have b11 : TotientSync.every TotientSync.gate 4 176 = true := by
    decide +kernel
  have b12 : TotientSync.every TotientSync.gate 4 192 = true := by
    decide +kernel
  have b13 : TotientSync.every TotientSync.gate 4 208 = true := by
    decide +kernel
  have b14 : TotientSync.every TotientSync.gate 4 224 = true := by
    decide +kernel
  have b15 : TotientSync.every TotientSync.gate 4 240 = true := by
    decide +kernel
  have b16 : TotientSync.every TotientSync.gate 4 256 = true := by
    decide +kernel
  have b17 : TotientSync.every TotientSync.gate 4 272 = true := by
    decide +kernel
  have b18 : TotientSync.every TotientSync.gate 4 288 = true := by
    decide +kernel
  have b19 : TotientSync.every TotientSync.gate 4 304 = true := by
    decide +kernel
  have b20 : TotientSync.every TotientSync.gate 4 320 = true := by
    have r320 : TotientSync.gate 320 = true := by
      decide +kernel
    have r321 : TotientSync.gate 321 = true := by
      decide +kernel
    have r322 : TotientSync.gate 322 = true := by
      decide +kernel
    have r323 : TotientSync.gate 323 = true := by
      decide +kernel
    have r324 : TotientSync.gate 324 = true := by
      decide +kernel
    have r325 : TotientSync.gate 325 = true := by
      decide +kernel
    have r326 : TotientSync.gate 326 = true := by
      decide +kernel
    have r327 : TotientSync.gate 327 = true := by
      decide +kernel
    have r328 : TotientSync.gate 328 = true := by
      decide +kernel
    have r329 : TotientSync.gate 329 = true := by
      decide +kernel
    have r330 : TotientSync.gate 330 = true := by
      decide +kernel
    have r331 : TotientSync.gate 331 = true := by
      decide +kernel
    have r332 : TotientSync.gate 332 = true := by
      decide +kernel
    have r333 : TotientSync.gate 333 = true := by
      apply TotientSync.checkedRow 333 14 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r334 : TotientSync.gate 334 = true := by
      decide +kernel
    have r335 : TotientSync.gate 335 = true := by
      decide +kernel
    exact (TotientSync.joinGates 3 320 (TotientSync.joinGates 2 320 (TotientSync.joinGates 1 320 (TotientSync.joinGates 0 320 r320 r321) (TotientSync.joinGates 0 322 r322 r323)) (TotientSync.joinGates 1 324 (TotientSync.joinGates 0 324 r324 r325) (TotientSync.joinGates 0 326 r326 r327))) (TotientSync.joinGates 2 328 (TotientSync.joinGates 1 328 (TotientSync.joinGates 0 328 r328 r329) (TotientSync.joinGates 0 330 r330 r331)) (TotientSync.joinGates 1 332 (TotientSync.joinGates 0 332 r332 r333) (TotientSync.joinGates 0 334 r334 r335))))
  have b21 : TotientSync.every TotientSync.gate 4 336 = true := by
    have r336 : TotientSync.gate 336 = true := by
      apply TotientSync.checkedRow 336 13 10664 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 3 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r337 : TotientSync.gate 337 = true := by
      apply TotientSync.checkedRow 337 13 15100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 3 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r338 : TotientSync.gate 338 = true := by
      apply TotientSync.checkedRow 338 11 19025 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 1 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r339 : TotientSync.gate 339 = true := by
      apply TotientSync.checkedRow 339 12 20564 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 2 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r340 : TotientSync.gate 340 = true := by
      apply TotientSync.checkedRow 340 14 22687 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r341 : TotientSync.gate 341 = true := by
      apply TotientSync.checkedRow 341 13 33861 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 3 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r342 : TotientSync.gate 342 = true := by
      apply TotientSync.checkedRow 342 13 39692 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 3 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r343 : TotientSync.gate 343 = true := by
      apply TotientSync.checkedRow 343 12 43845 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 2 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r344 : TotientSync.gate 344 = true := by
      apply TotientSync.checkedRow 344 15 47078 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r345 : TotientSync.gate 345 = true := by
      apply TotientSync.checkedRow 345 13 64964 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 3 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r346 : TotientSync.gate 346 = true := by
      apply TotientSync.checkedRow 346 13 69522 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 3 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r347 : TotientSync.gate 347 = true := by
      apply TotientSync.checkedRow 347 13 76043 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 3 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r348 : TotientSync.gate 348 = true := by
      apply TotientSync.checkedRow 348 16 79968 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 6 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r349 : TotientSync.gate 349 = true := by
      apply TotientSync.checkedRow 349 14 114825 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r350 : TotientSync.gate 350 = true := by
      apply TotientSync.checkedRow 350 11 123929 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 1 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r351 : TotientSync.gate 351 = true := by
      decide +kernel
    exact (TotientSync.joinGates 3 336 (TotientSync.joinGates 2 336 (TotientSync.joinGates 1 336 (TotientSync.joinGates 0 336 r336 r337) (TotientSync.joinGates 0 338 r338 r339)) (TotientSync.joinGates 1 340 (TotientSync.joinGates 0 340 r340 r341) (TotientSync.joinGates 0 342 r342 r343))) (TotientSync.joinGates 2 344 (TotientSync.joinGates 1 344 (TotientSync.joinGates 0 344 r344 r345) (TotientSync.joinGates 0 346 r346 r347)) (TotientSync.joinGates 1 348 (TotientSync.joinGates 0 348 r348 r349) (TotientSync.joinGates 0 350 r350 r351))))
  have b22 : TotientSync.every TotientSync.gate 4 352 = true := by
    have r352 : TotientSync.gate 352 = true := by
      apply TotientSync.checkedRow 352 16 125674 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 6 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r353 : TotientSync.gate 353 = true := by
      apply TotientSync.checkedRow 353 12 163790 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 2 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r354 : TotientSync.gate 354 = true := by
      apply TotientSync.checkedRow 354 15 166944 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r355 : TotientSync.gate 355 = true := by
      apply TotientSync.checkedRow 355 14 184947 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r356 : TotientSync.gate 356 = true := by
      apply TotientSync.checkedRow 356 14 196006 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r357 : TotientSync.gate 357 = true := by
      apply TotientSync.checkedRow 357 14 207386 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r358 : TotientSync.gate 358 = true := by
      apply TotientSync.checkedRow 358 14 219087 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r359 : TotientSync.gate 359 = true := by
      apply TotientSync.checkedRow 359 14 231108 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r360 : TotientSync.gate 360 = true := by
      apply TotientSync.checkedRow 360 14 243449 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r361 : TotientSync.gate 361 = true := by
      apply TotientSync.checkedRow 361 14 256112 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r362 : TotientSync.gate 362 = true := by
      apply TotientSync.checkedRow 362 14 269095 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r363 : TotientSync.gate 363 = true := by
      apply TotientSync.checkedRow 363 14 282398 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r364 : TotientSync.gate 364 = true := by
      apply TotientSync.checkedRow 364 14 296022 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r365 : TotientSync.gate 365 = true := by
      apply TotientSync.checkedRow 365 14 309967 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r366 : TotientSync.gate 366 = true := by
      apply TotientSync.checkedRow 366 14 324232 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r367 : TotientSync.gate 367 = true := by
      apply TotientSync.checkedRow 367 14 338818 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    exact (TotientSync.joinGates 3 352 (TotientSync.joinGates 2 352 (TotientSync.joinGates 1 352 (TotientSync.joinGates 0 352 r352 r353) (TotientSync.joinGates 0 354 r354 r355)) (TotientSync.joinGates 1 356 (TotientSync.joinGates 0 356 r356 r357) (TotientSync.joinGates 0 358 r358 r359))) (TotientSync.joinGates 2 360 (TotientSync.joinGates 1 360 (TotientSync.joinGates 0 360 r360 r361) (TotientSync.joinGates 0 362 r362 r363)) (TotientSync.joinGates 1 364 (TotientSync.joinGates 0 364 r364 r365) (TotientSync.joinGates 0 366 r366 r367))))
  have b23 : TotientSync.every TotientSync.gate 4 368 = true := by
    have r368 : TotientSync.gate 368 = true := by
      apply TotientSync.checkedRow 368 14 353724 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r369 : TotientSync.gate 369 = true := by
      apply TotientSync.checkedRow 369 14 368951 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r370 : TotientSync.gate 370 = true := by
      apply TotientSync.checkedRow 370 14 384499 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 4 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r371 : TotientSync.gate 371 = true := by
      apply TotientSync.checkedRow 371 15 400367 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r372 : TotientSync.gate 372 = true := by
      apply TotientSync.checkedRow 372 15 416556 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r373 : TotientSync.gate 373 = true := by
      apply TotientSync.checkedRow 373 15 433065 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r374 : TotientSync.gate 374 = true := by
      apply TotientSync.checkedRow 374 15 449895 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r375 : TotientSync.gate 375 = true := by
      apply TotientSync.checkedRow 375 15 467046 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r376 : TotientSync.gate 376 = true := by
      apply TotientSync.checkedRow 376 15 484517 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r377 : TotientSync.gate 377 = true := by
      apply TotientSync.checkedRow 377 15 502309 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r378 : TotientSync.gate 378 = true := by
      apply TotientSync.checkedRow 378 15 520421 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r379 : TotientSync.gate 379 = true := by
      apply TotientSync.checkedRow 379 15 538854 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r380 : TotientSync.gate 380 = true := by
      apply TotientSync.checkedRow 380 15 557607 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r381 : TotientSync.gate 381 = true := by
      apply TotientSync.checkedRow 381 15 576681 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r382 : TotientSync.gate 382 = true := by
      apply TotientSync.checkedRow 382 15 596076 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r383 : TotientSync.gate 383 = true := by
      apply TotientSync.checkedRow 383 15 615791 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    exact (TotientSync.joinGates 3 368 (TotientSync.joinGates 2 368 (TotientSync.joinGates 1 368 (TotientSync.joinGates 0 368 r368 r369) (TotientSync.joinGates 0 370 r370 r371)) (TotientSync.joinGates 1 372 (TotientSync.joinGates 0 372 r372 r373) (TotientSync.joinGates 0 374 r374 r375))) (TotientSync.joinGates 2 376 (TotientSync.joinGates 1 376 (TotientSync.joinGates 0 376 r376 r377) (TotientSync.joinGates 0 378 r378 r379)) (TotientSync.joinGates 1 380 (TotientSync.joinGates 0 380 r380 r381) (TotientSync.joinGates 0 382 r382 r383))))
  have b24 : TotientSync.every TotientSync.gate 4 384 = true := by
    have r384 : TotientSync.gate 384 = true := by
      apply TotientSync.checkedRow 384 15 635827 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r385 : TotientSync.gate 385 = true := by
      apply TotientSync.checkedRow 385 15 656184 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r386 : TotientSync.gate 386 = true := by
      apply TotientSync.checkedRow 386 15 676861 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r387 : TotientSync.gate 387 = true := by
      apply TotientSync.checkedRow 387 15 697858 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r388 : TotientSync.gate 388 = true := by
      apply TotientSync.checkedRow 388 15 719176 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r389 : TotientSync.gate 389 = true := by
      apply TotientSync.checkedRow 389 15 740815 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r390 : TotientSync.gate 390 = true := by
      apply TotientSync.checkedRow 390 15 762775 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r391 : TotientSync.gate 391 = true := by
      apply TotientSync.checkedRow 391 15 785055 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r392 : TotientSync.gate 392 = true := by
      apply TotientSync.checkedRow 392 15 807655 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r393 : TotientSync.gate 393 = true := by
      apply TotientSync.checkedRow 393 15 830576 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r394 : TotientSync.gate 394 = true := by
      apply TotientSync.checkedRow 394 15 853818 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r395 : TotientSync.gate 395 = true := by
      apply TotientSync.checkedRow 395 15 877380 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r396 : TotientSync.gate 396 = true := by
      apply TotientSync.checkedRow 396 15 901263 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r397 : TotientSync.gate 397 = true := by
      apply TotientSync.checkedRow 397 15 925467 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r398 : TotientSync.gate 398 = true := by
      apply TotientSync.checkedRow 398 15 949991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    have r399 : TotientSync.gate 399 = true := by
      apply TotientSync.checkedRow 399 15 974836 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      iterate 5 (all_goals apply TotientSync.joinTile)
      all_goals decide +kernel
    exact (TotientSync.joinGates 3 384 (TotientSync.joinGates 2 384 (TotientSync.joinGates 1 384 (TotientSync.joinGates 0 384 r384 r385) (TotientSync.joinGates 0 386 r386 r387)) (TotientSync.joinGates 1 388 (TotientSync.joinGates 0 388 r388 r389) (TotientSync.joinGates 0 390 r390 r391))) (TotientSync.joinGates 2 392 (TotientSync.joinGates 1 392 (TotientSync.joinGates 0 392 r392 r393) (TotientSync.joinGates 0 394 r394 r395)) (TotientSync.joinGates 1 396 (TotientSync.joinGates 0 396 r396 r397) (TotientSync.joinGates 0 398 r398 r399))))
  intro j hj
  interval_cases j
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
