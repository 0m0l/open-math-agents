import OMAReductions.R_oeis_a210722_R1

open OMA.S_oeis_a210722

-- In descending order, a divisor can be added once the smaller divisors
-- already represent all values up to one below it.
private def covering : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ∉ ds ∧ d ≤ ds.sum+1) && covering ds

private theorem covers (ds : List ℕ) (h : covering ds = true) (k : ℕ) (hk : k ≤ ds.sum) :
    ∃ s : Finset ℕ, s ⊆ ds.toFinset ∧ ∑ d ∈ s, d = k := by
  induction ds generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    simp only [covering, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hf, hd⟩, hds⟩ := h
    simp only [List.sum_cons] at hk
    rw [List.toFinset_cons]
    by_cases ht : k ≤ ds.sum
    · obtain ⟨s, hs, he⟩ := ih hds k ht
      exact ⟨s, hs.trans (Finset.subset_insert _ _), he⟩
    · obtain ⟨s, hs, he⟩ := ih hds (k-d) (by omega)
      have hn : d ∉ s := fun hm => hf (List.mem_toFinset.mp (hs hm))
      exact ⟨insert d s, Finset.insert_subset_insert _ hs, by rw [Finset.sum_insert hn, he]; omega⟩


private def Complete (S : Finset ℕ) : Prop :=
  ∀ k ≤ ∑ d ∈ S, d, ∃ t : Finset ℕ, t ⊆ S ∧ ∑ d ∈ t, d = k

private theorem grow (A E : Finset ℕ) (ha : Complete A)
    (hb : ∀ d ∈ E, d ≤ (∑ x ∈ A, x)+1) : Complete (E ∪ A) := by
  induction E using Finset.induction_on with
  | empty => simpa using ha
  | @insert d E hd ih =>
    have h := ih (fun x hx => hb x (Finset.mem_insert_of_mem hx))
    rw [Finset.insert_union]
    by_cases hd' : d ∈ E ∪ A
    · simpa only [Finset.insert_eq_of_mem hd'] using h
    intro k hk
    rw [Finset.sum_insert hd'] at hk
    by_cases hk' : k ≤ ∑ x ∈ E ∪ A, x
    · obtain ⟨t, ht, hv⟩ := h k hk'
      exact ⟨t, ht.trans (Finset.subset_insert _ _), hv⟩
    · have hd0 := hb d (Finset.mem_insert_self d E)
      have hs : (∑ x ∈ A, x) ≤ ∑ x ∈ E ∪ A, x :=
        Finset.sum_le_sum_of_subset Finset.subset_union_right
      obtain ⟨t, ht, hv⟩ := h (k-d) (by omega)
      have hdt : d ∉ t := fun hh => hd' (ht hh)
      exact ⟨insert d t, Finset.insert_subset_insert _ ht, by rw [Finset.sum_insert hdt, hv]; omega⟩

private theorem covered_sum {ds : List ℕ} (h : covering ds = true) :
    (∑ d ∈ ds.toFinset, d) = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [covering, Bool.and_eq_true, decide_eq_true_eq] at h
    have hd : d ∉ ds.toFinset := fun hmem => h.1.1 (List.mem_toFinset.mp hmem)
    rw [List.toFinset_cons, Finset.sum_insert hd, List.sum_cons, ih h.2]

private def checkDivs (m : ℕ) (ds : List ℕ) := covering ds &&
  decide (0 < m ∧ m ≤ ds.sum) && ds.all (fun d => decide (d ∣ m))

private theorem practicalOf {m : ℕ} {ds : List ℕ} (h : checkDivs m ds = true) : Practical m := by
  simp only [checkDivs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hc, hm, hsum⟩, hdiv⟩ := h
  have htotal := covered_sum hc
  rw [← htotal] at hsum
  have hsub : ds.toFinset ⊆ m.divisors := fun x hx =>
    Nat.mem_divisors.mpr ⟨hdiv x (List.mem_toFinset.mp hx), hm.ne'⟩
  have hcover : Complete ds.toFinset := fun k hk => covers ds hc k (hk.trans htotal.le)
  have he := grow ds.toFinset m.divisors hcover (fun d hd =>
    (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1).trans (by omega))
  rw [Finset.union_eq_left.mpr hsub] at he
  exact ⟨hm, he⟩


private def MaskSound (P : ℕ → Prop) (v : ℕ) : Prop :=
  ∀ m, v.testBit m = true → P m

private theorem oneBit {P : ℕ → Prop} (n : ℕ) (hn : P n) : MaskSound P (2^n) := by
  intro m hm
  have hh := of_decide_eq_true ((Nat.testBit_two_pow (n:=n) (m:=m)).symm.trans hm)
  exact hh ▸ hn

private theorem joinBits {P : ℕ → Prop} {a b : ℕ} (ha : MaskSound P a) (hb : MaskSound P b) :
    MaskSound P (a ||| b) := by
  intro m hm
  rw [Nat.testBit_or, Bool.or_eq_true] at hm
  exact hm.elim (ha m) (hb m)

private def GoodP (n : ℕ) : Prop := n.Prime ∧ Practical (n-1) ∧ Practical (n+1)
private def GoodQ (n : ℕ) : Prop := (n-1).Prime ∧ (n+1).Prime ∧ Practical n

private def eligible (p : ℕ) : Bool :=
  if p ≤ 54 then decide (p.Prime)
  else decide (p ≤ 3000 ∧ p.gcd (Nat.factorial 54) = 1)

private theorem eligible_sound {p : ℕ} (h : eligible p = true) : p.Prime := by
  unfold eligible at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hp
    obtain ⟨hle, hgcd⟩ : p ≤ 3000 ∧ p.gcd (Nat.factorial 54) = 1 := of_decide_eq_true h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro m htwo hsmall hdvd
    have hs : p.sqrt < 55 := Nat.sqrt_lt.mpr (by omega)
    have hfac : m ∣ Nat.factorial 54 := Nat.dvd_factorial (by omega) (by omega)
    have hdiv := Nat.dvd_gcd hdvd hfac
    rw [hgcd, Nat.dvd_one] at hdiv
    omega

private theorem prime3 : Nat.Prime 3 := eligible_sound (p:=3) (by decide +kernel)
private theorem prime5 : Nat.Prime 5 := eligible_sound (p:=5) (by decide +kernel)
private theorem prime7 : Nat.Prime 7 := eligible_sound (p:=7) (by decide +kernel)
private theorem prime11 : Nat.Prime 11 := eligible_sound (p:=11) (by decide +kernel)
private theorem prime13 : Nat.Prime 13 := eligible_sound (p:=13) (by decide +kernel)
private theorem prime17 : Nat.Prime 17 := eligible_sound (p:=17) (by decide +kernel)
private theorem prime19 : Nat.Prime 19 := eligible_sound (p:=19) (by decide +kernel)
private theorem prime29 : Nat.Prime 29 := eligible_sound (p:=29) (by decide +kernel)
private theorem prime31 : Nat.Prime 31 := eligible_sound (p:=31) (by decide +kernel)
private theorem prime41 : Nat.Prime 41 := eligible_sound (p:=41) (by decide +kernel)
private theorem prime43 : Nat.Prime 43 := eligible_sound (p:=43) (by decide +kernel)
private theorem prime59 : Nat.Prime 59 := eligible_sound (p:=59) (by decide +kernel)
private theorem prime61 : Nat.Prime 61 := eligible_sound (p:=61) (by decide +kernel)
private theorem prime71 : Nat.Prime 71 := eligible_sound (p:=71) (by decide +kernel)
private theorem prime73 : Nat.Prime 73 := eligible_sound (p:=73) (by decide +kernel)
private theorem prime79 : Nat.Prime 79 := eligible_sound (p:=79) (by decide +kernel)
private theorem prime89 : Nat.Prime 89 := eligible_sound (p:=89) (by decide +kernel)
private theorem prime107 : Nat.Prime 107 := eligible_sound (p:=107) (by decide +kernel)
private theorem prime109 : Nat.Prime 109 := eligible_sound (p:=109) (by decide +kernel)
private theorem prime127 : Nat.Prime 127 := eligible_sound (p:=127) (by decide +kernel)
private theorem prime149 : Nat.Prime 149 := eligible_sound (p:=149) (by decide +kernel)
private theorem prime151 : Nat.Prime 151 := eligible_sound (p:=151) (by decide +kernel)
private theorem prime179 : Nat.Prime 179 := eligible_sound (p:=179) (by decide +kernel)
private theorem prime181 : Nat.Prime 181 := eligible_sound (p:=181) (by decide +kernel)
private theorem prime191 : Nat.Prime 191 := eligible_sound (p:=191) (by decide +kernel)
private theorem prime193 : Nat.Prime 193 := eligible_sound (p:=193) (by decide +kernel)
private theorem prime197 : Nat.Prime 197 := eligible_sound (p:=197) (by decide +kernel)
private theorem prime199 : Nat.Prime 199 := eligible_sound (p:=199) (by decide +kernel)
private theorem prime227 : Nat.Prime 227 := eligible_sound (p:=227) (by decide +kernel)
private theorem prime229 : Nat.Prime 229 := eligible_sound (p:=229) (by decide +kernel)
private theorem prime239 : Nat.Prime 239 := eligible_sound (p:=239) (by decide +kernel)
private theorem prime241 : Nat.Prime 241 := eligible_sound (p:=241) (by decide +kernel)
private theorem prime269 : Nat.Prime 269 := eligible_sound (p:=269) (by decide +kernel)
private theorem prime271 : Nat.Prime 271 := eligible_sound (p:=271) (by decide +kernel)
private theorem prime307 : Nat.Prime 307 := eligible_sound (p:=307) (by decide +kernel)
private theorem prime311 : Nat.Prime 311 := eligible_sound (p:=311) (by decide +kernel)
private theorem prime313 : Nat.Prime 313 := eligible_sound (p:=313) (by decide +kernel)
private theorem prime347 : Nat.Prime 347 := eligible_sound (p:=347) (by decide +kernel)
private theorem prime349 : Nat.Prime 349 := eligible_sound (p:=349) (by decide +kernel)
private theorem prime379 : Nat.Prime 379 := eligible_sound (p:=379) (by decide +kernel)
private theorem prime419 : Nat.Prime 419 := eligible_sound (p:=419) (by decide +kernel)
private theorem prime421 : Nat.Prime 421 := eligible_sound (p:=421) (by decide +kernel)
private theorem prime431 : Nat.Prime 431 := eligible_sound (p:=431) (by decide +kernel)
private theorem prime433 : Nat.Prime 433 := eligible_sound (p:=433) (by decide +kernel)
private theorem prime449 : Nat.Prime 449 := eligible_sound (p:=449) (by decide +kernel)
private theorem prime461 : Nat.Prime 461 := eligible_sound (p:=461) (by decide +kernel)
private theorem prime463 : Nat.Prime 463 := eligible_sound (p:=463) (by decide +kernel)
private theorem prime521 : Nat.Prime 521 := eligible_sound (p:=521) (by decide +kernel)
private theorem prime523 : Nat.Prime 523 := eligible_sound (p:=523) (by decide +kernel)
private theorem prime569 : Nat.Prime 569 := eligible_sound (p:=569) (by decide +kernel)
private theorem prime571 : Nat.Prime 571 := eligible_sound (p:=571) (by decide +kernel)
private theorem prime599 : Nat.Prime 599 := eligible_sound (p:=599) (by decide +kernel)
private theorem prime601 : Nat.Prime 601 := eligible_sound (p:=601) (by decide +kernel)
private theorem prime659 : Nat.Prime 659 := eligible_sound (p:=659) (by decide +kernel)
private theorem prime661 : Nat.Prime 661 := eligible_sound (p:=661) (by decide +kernel)
private theorem prime727 : Nat.Prime 727 := eligible_sound (p:=727) (by decide +kernel)
private theorem prime809 : Nat.Prime 809 := eligible_sound (p:=809) (by decide +kernel)
private theorem prime811 : Nat.Prime 811 := eligible_sound (p:=811) (by decide +kernel)
private theorem prime827 : Nat.Prime 827 := eligible_sound (p:=827) (by decide +kernel)
private theorem prime829 : Nat.Prime 829 := eligible_sound (p:=829) (by decide +kernel)
private theorem prime857 : Nat.Prime 857 := eligible_sound (p:=857) (by decide +kernel)
private theorem prime859 : Nat.Prime 859 := eligible_sound (p:=859) (by decide +kernel)
private theorem prime881 : Nat.Prime 881 := eligible_sound (p:=881) (by decide +kernel)
private theorem prime883 : Nat.Prime 883 := eligible_sound (p:=883) (by decide +kernel)
private theorem prime919 : Nat.Prime 919 := eligible_sound (p:=919) (by decide +kernel)
private theorem prime991 : Nat.Prime 991 := eligible_sound (p:=991) (by decide +kernel)
private theorem prime1019 : Nat.Prime 1019 := eligible_sound (p:=1019) (by decide +kernel)
private theorem prime1021 : Nat.Prime 1021 := eligible_sound (p:=1021) (by decide +kernel)
private theorem prime1031 : Nat.Prime 1031 := eligible_sound (p:=1031) (by decide +kernel)
private theorem prime1033 : Nat.Prime 1033 := eligible_sound (p:=1033) (by decide +kernel)
private theorem prime1049 : Nat.Prime 1049 := eligible_sound (p:=1049) (by decide +kernel)
private theorem prime1051 : Nat.Prime 1051 := eligible_sound (p:=1051) (by decide +kernel)
private theorem prime1091 : Nat.Prime 1091 := eligible_sound (p:=1091) (by decide +kernel)
private theorem prime1093 : Nat.Prime 1093 := eligible_sound (p:=1093) (by decide +kernel)
private theorem prime1151 : Nat.Prime 1151 := eligible_sound (p:=1151) (by decide +kernel)
private theorem prime1153 : Nat.Prime 1153 := eligible_sound (p:=1153) (by decide +kernel)
private theorem prime1229 : Nat.Prime 1229 := eligible_sound (p:=1229) (by decide +kernel)
private theorem prime1231 : Nat.Prime 1231 := eligible_sound (p:=1231) (by decide +kernel)
private theorem prime1289 : Nat.Prime 1289 := eligible_sound (p:=1289) (by decide +kernel)
private theorem prime1291 : Nat.Prime 1291 := eligible_sound (p:=1291) (by decide +kernel)
private theorem prime1301 : Nat.Prime 1301 := eligible_sound (p:=1301) (by decide +kernel)
private theorem prime1303 : Nat.Prime 1303 := eligible_sound (p:=1303) (by decide +kernel)
private theorem prime1319 : Nat.Prime 1319 := eligible_sound (p:=1319) (by decide +kernel)
private theorem prime1321 : Nat.Prime 1321 := eligible_sound (p:=1321) (by decide +kernel)
private theorem prime1427 : Nat.Prime 1427 := eligible_sound (p:=1427) (by decide +kernel)
private theorem prime1429 : Nat.Prime 1429 := eligible_sound (p:=1429) (by decide +kernel)
private theorem prime1451 : Nat.Prime 1451 := eligible_sound (p:=1451) (by decide +kernel)
private theorem prime1453 : Nat.Prime 1453 := eligible_sound (p:=1453) (by decide +kernel)
private theorem prime1481 : Nat.Prime 1481 := eligible_sound (p:=1481) (by decide +kernel)
private theorem prime1483 : Nat.Prime 1483 := eligible_sound (p:=1483) (by decide +kernel)
private theorem prime1487 : Nat.Prime 1487 := eligible_sound (p:=1487) (by decide +kernel)
private theorem prime1489 : Nat.Prime 1489 := eligible_sound (p:=1489) (by decide +kernel)
private theorem prime1619 : Nat.Prime 1619 := eligible_sound (p:=1619) (by decide +kernel)
private theorem prime1621 : Nat.Prime 1621 := eligible_sound (p:=1621) (by decide +kernel)
private theorem prime1721 : Nat.Prime 1721 := eligible_sound (p:=1721) (by decide +kernel)
private theorem prime1723 : Nat.Prime 1723 := eligible_sound (p:=1723) (by decide +kernel)
private theorem prime1871 : Nat.Prime 1871 := eligible_sound (p:=1871) (by decide +kernel)
private theorem prime1873 : Nat.Prime 1873 := eligible_sound (p:=1873) (by decide +kernel)
private theorem prime1931 : Nat.Prime 1931 := eligible_sound (p:=1931) (by decide +kernel)
private theorem prime1933 : Nat.Prime 1933 := eligible_sound (p:=1933) (by decide +kernel)
private theorem prime1949 : Nat.Prime 1949 := eligible_sound (p:=1949) (by decide +kernel)
private theorem prime1951 : Nat.Prime 1951 := eligible_sound (p:=1951) (by decide +kernel)
private theorem prime1997 : Nat.Prime 1997 := eligible_sound (p:=1997) (by decide +kernel)
private theorem prime1999 : Nat.Prime 1999 := eligible_sound (p:=1999) (by decide +kernel)
private theorem prime2027 : Nat.Prime 2027 := eligible_sound (p:=2027) (by decide +kernel)
private theorem prime2029 : Nat.Prime 2029 := eligible_sound (p:=2029) (by decide +kernel)
private theorem prime2087 : Nat.Prime 2087 := eligible_sound (p:=2087) (by decide +kernel)
private theorem prime2089 : Nat.Prime 2089 := eligible_sound (p:=2089) (by decide +kernel)
private theorem prime2111 : Nat.Prime 2111 := eligible_sound (p:=2111) (by decide +kernel)
private theorem prime2113 : Nat.Prime 2113 := eligible_sound (p:=2113) (by decide +kernel)
private theorem prime2129 : Nat.Prime 2129 := eligible_sound (p:=2129) (by decide +kernel)
private theorem prime2131 : Nat.Prime 2131 := eligible_sound (p:=2131) (by decide +kernel)
private theorem prime2141 : Nat.Prime 2141 := eligible_sound (p:=2141) (by decide +kernel)
private theorem prime2143 : Nat.Prime 2143 := eligible_sound (p:=2143) (by decide +kernel)
private theorem prime2267 : Nat.Prime 2267 := eligible_sound (p:=2267) (by decide +kernel)
private theorem prime2269 : Nat.Prime 2269 := eligible_sound (p:=2269) (by decide +kernel)
private theorem prime2309 : Nat.Prime 2309 := eligible_sound (p:=2309) (by decide +kernel)
private theorem prime2311 : Nat.Prime 2311 := eligible_sound (p:=2311) (by decide +kernel)
private theorem prime2339 : Nat.Prime 2339 := eligible_sound (p:=2339) (by decide +kernel)
private theorem prime2341 : Nat.Prime 2341 := eligible_sound (p:=2341) (by decide +kernel)
private theorem prime2549 : Nat.Prime 2549 := eligible_sound (p:=2549) (by decide +kernel)
private theorem prime2551 : Nat.Prime 2551 := eligible_sound (p:=2551) (by decide +kernel)
private theorem prime2591 : Nat.Prime 2591 := eligible_sound (p:=2591) (by decide +kernel)
private theorem prime2593 : Nat.Prime 2593 := eligible_sound (p:=2593) (by decide +kernel)
private theorem prime2687 : Nat.Prime 2687 := eligible_sound (p:=2687) (by decide +kernel)
private theorem prime2689 : Nat.Prime 2689 := eligible_sound (p:=2689) (by decide +kernel)
private theorem prime2729 : Nat.Prime 2729 := eligible_sound (p:=2729) (by decide +kernel)
private theorem prime2731 : Nat.Prime 2731 := eligible_sound (p:=2731) (by decide +kernel)
private theorem prime2789 : Nat.Prime 2789 := eligible_sound (p:=2789) (by decide +kernel)
private theorem prime2791 : Nat.Prime 2791 := eligible_sound (p:=2791) (by decide +kernel)
private theorem prime2969 : Nat.Prime 2969 := eligible_sound (p:=2969) (by decide +kernel)
private theorem prime2971 : Nat.Prime 2971 := eligible_sound (p:=2971) (by decide +kernel)
private theorem prat2 : Practical 2 := practicalOf (ds := [2, 1]) (by decide +kernel)
private theorem prat4 : Practical 4 := practicalOf (ds := [4, 2, 1]) (by decide +kernel)
private theorem prat6 : Practical 6 := practicalOf (ds := [6, 3, 2, 1]) (by decide +kernel)
private theorem prat8 : Practical 8 := practicalOf (ds := [8, 4, 2, 1]) (by decide +kernel)
private theorem prat12 : Practical 12 := practicalOf (ds := [12, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat16 : Practical 16 := practicalOf (ds := [16, 8, 4, 2, 1]) (by decide +kernel)
private theorem prat18 : Practical 18 := practicalOf (ds := [18, 9, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat20 : Practical 20 := practicalOf (ds := [20, 10, 5, 4, 2, 1]) (by decide +kernel)
private theorem prat28 : Practical 28 := practicalOf (ds := [28, 14, 7, 4, 2, 1]) (by decide +kernel)
private theorem prat30 : Practical 30 := practicalOf (ds := [30, 15, 10, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat32 : Practical 32 := practicalOf (ds := [32, 16, 8, 4, 2, 1]) (by decide +kernel)
private theorem prat40 : Practical 40 := practicalOf (ds := [40, 20, 10, 8, 5, 4, 2, 1]) (by decide +kernel)
private theorem prat42 : Practical 42 := practicalOf (ds := [42, 21, 14, 7, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat60 : Practical 60 := practicalOf (ds := [60, 30, 20, 15, 12, 10, 6, 5, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat72 : Practical 72 := practicalOf (ds := [72, 36, 24, 18, 12, 9, 8, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat78 : Practical 78 := practicalOf (ds := [78, 39, 26, 13, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat80 : Practical 80 := practicalOf (ds := [80, 40, 20, 16, 10, 8, 5, 4, 2, 1]) (by decide +kernel)
private theorem prat88 : Practical 88 := practicalOf (ds := [88, 44, 22, 11, 8, 4, 2, 1]) (by decide +kernel)
private theorem prat90 : Practical 90 := practicalOf (ds := [90, 45, 30, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat108 : Practical 108 := practicalOf (ds := [108, 54, 36, 27, 18, 12, 9, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat126 : Practical 126 := practicalOf (ds := [126, 63, 42, 21, 18, 14, 9, 7, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat128 : Practical 128 := practicalOf (ds := [128, 64, 32, 16, 8, 4, 2, 1]) (by decide +kernel)
private theorem prat150 : Practical 150 := practicalOf (ds := [150, 75, 50, 30, 25, 15, 10, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat180 : Practical 180 := practicalOf (ds := [180, 90, 60, 45, 36, 30, 20, 18, 15, 12, 10, 9, 6, 5, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat192 : Practical 192 := practicalOf (ds := [192, 96, 64, 48, 32, 24, 16, 12, 8, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat196 : Practical 196 := practicalOf (ds := [196, 98, 49, 28, 14, 7, 4, 2, 1]) (by decide +kernel)
private theorem prat198 : Practical 198 := practicalOf (ds := [198, 99, 66, 33, 22, 18, 11, 9, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat200 : Practical 200 := practicalOf (ds := [200, 100, 50, 40, 25, 20, 10, 8, 5, 4, 2, 1]) (by decide +kernel)
private theorem prat228 : Practical 228 := practicalOf (ds := [228, 114, 76, 57, 38, 19, 12, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat240 : Practical 240 := practicalOf (ds := [240, 120, 80, 60, 48, 40, 30, 24, 20, 16, 15, 12, 10, 8, 6, 5, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat270 : Practical 270 := practicalOf (ds := [270, 135, 90, 54, 45, 30, 27, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat272 : Practical 272 := practicalOf (ds := [272, 136, 68, 34, 17, 16, 8, 4, 2, 1]) (by decide +kernel)
private theorem prat306 : Practical 306 := practicalOf (ds := [306, 153, 102, 51, 34, 18, 17, 9, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat308 : Practical 308 := practicalOf (ds := [308, 154, 77, 44, 28, 22, 14, 11, 7, 4, 2, 1]) (by decide +kernel)
private theorem prat312 : Practical 312 := practicalOf (ds := [312, 156, 104, 78, 52, 39, 26, 24, 13, 12, 8, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat348 : Practical 348 := practicalOf (ds := [348, 174, 116, 87, 58, 29, 12, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat378 : Practical 378 := practicalOf (ds := [378, 189, 126, 63, 54, 42, 27, 21, 18, 14, 9, 7, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat380 : Practical 380 := practicalOf (ds := [380, 190, 95, 76, 38, 20, 19, 10, 5, 4, 2, 1]) (by decide +kernel)
private theorem prat420 : Practical 420 := practicalOf (ds := [420, 210, 140, 105, 84, 70, 60, 42, 35, 30, 28, 21, 20, 15, 14, 12, 10, 7, 6, 5, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat432 : Practical 432 := practicalOf (ds := [432, 216, 144, 108, 72, 54, 48, 36, 27, 24, 18, 16, 12, 9, 8, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat448 : Practical 448 := practicalOf (ds := [448, 224, 112, 64, 56, 32, 28, 16, 14, 8, 7, 4, 2, 1]) (by decide +kernel)
private theorem prat450 : Practical 450 := practicalOf (ds := [450, 225, 150, 90, 75, 50, 45, 30, 25, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat460 : Practical 460 := practicalOf (ds := [460, 230, 115, 92, 46, 23, 20, 10, 5, 4, 2, 1]) (by decide +kernel)
private theorem prat462 : Practical 462 := practicalOf (ds := [462, 231, 154, 77, 66, 42, 33, 22, 21, 14, 11, 7, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat464 : Practical 464 := practicalOf (ds := [464, 232, 116, 58, 29, 16, 8, 4, 2, 1]) (by decide +kernel)
private theorem prat520 : Practical 520 := practicalOf (ds := [520, 260, 130, 104, 65, 52, 40, 26, 20, 13, 10, 8, 5, 4, 2, 1]) (by decide +kernel)
private theorem prat522 : Practical 522 := practicalOf (ds := [522, 261, 174, 87, 58, 29, 18, 9, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat570 : Practical 570 := practicalOf (ds := [570, 285, 190, 114, 95, 57, 38, 30, 19, 15, 10, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat600 : Practical 600 := practicalOf (ds := [600, 300, 200, 150, 120, 100, 75, 60, 50, 40, 30, 25, 24, 20, 15, 12, 10, 8, 6, 5, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat660 : Practical 660 := practicalOf (ds := [660, 330, 220, 165, 132, 110, 66, 60, 55, 44, 33, 30, 22, 20, 15, 12, 11, 10, 6, 5, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat726 : Practical 726 := practicalOf (ds := [726, 363, 242, 121, 66, 33, 22, 11, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat728 : Practical 728 := practicalOf (ds := [728, 364, 182, 104, 91, 56, 52, 28, 26, 14, 13, 8, 7, 4, 2, 1]) (by decide +kernel)
private theorem prat810 : Practical 810 := practicalOf (ds := [810, 405, 270, 162, 135, 90, 81, 54, 45, 30, 27, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat812 : Practical 812 := practicalOf (ds := [812, 406, 203, 116, 58, 29, 28, 14, 7, 4, 2, 1]) (by decide +kernel)
private theorem prat828 : Practical 828 := practicalOf (ds := [828, 414, 276, 207, 138, 92, 69, 46, 36, 23, 18, 12, 9, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat858 : Practical 858 := practicalOf (ds := [858, 429, 286, 143, 78, 66, 39, 33, 26, 22, 13, 11, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat880 : Practical 880 := practicalOf (ds := [880, 440, 220, 176, 110, 88, 80, 55, 44, 40, 22, 20, 16, 11, 10, 8, 5, 4, 2, 1]) (by decide +kernel)
private theorem prat882 : Practical 882 := practicalOf (ds := [882, 441, 294, 147, 126, 98, 63, 49, 42, 21, 18, 14, 9, 7, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat918 : Practical 918 := practicalOf (ds := [918, 459, 306, 153, 102, 54, 51, 34, 27, 18, 17, 9, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat920 : Practical 920 := practicalOf (ds := [920, 460, 230, 184, 115, 92, 46, 40, 23, 20, 10, 8, 5, 4, 2, 1]) (by decide +kernel)
private theorem prat990 : Practical 990 := practicalOf (ds := [990, 495, 330, 198, 165, 110, 99, 90, 66, 55, 45, 33, 30, 22, 18, 15, 11, 10, 9, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat992 : Practical 992 := practicalOf (ds := [992, 496, 248, 124, 62, 32, 31, 16, 8, 4, 2, 1]) (by decide +kernel)
private theorem prat1020 : Practical 1020 := practicalOf (ds := [1020, 510, 340, 255, 204, 170, 102, 85, 68, 60, 51, 34, 30, 20, 17, 15, 12, 10, 6, 5, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat1032 : Practical 1032 := practicalOf (ds := [1032, 516, 344, 258, 172, 129, 86, 43, 24, 12, 8, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat1050 : Practical 1050 := practicalOf (ds := [1050, 525, 350, 210, 175, 150, 105, 75, 70, 50, 42, 35, 30, 25, 21, 15, 14, 10, 7, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat1092 : Practical 1092 := practicalOf (ds := [1092, 546, 364, 273, 182, 156, 91, 84, 78, 52, 42, 39, 28, 26, 21, 14, 13, 12, 7, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat1152 : Practical 1152 := practicalOf (ds := [1152, 576, 384, 288, 192, 144, 128, 96, 72, 64, 48, 36, 32, 24, 18, 16, 12, 9, 8, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat1230 : Practical 1230 := practicalOf (ds := [1230, 615, 410, 246, 205, 123, 82, 41, 30, 15, 10, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat1288 : Practical 1288 := practicalOf (ds := [1288, 644, 322, 184, 161, 92, 56, 46, 28, 23, 14, 8, 7, 4, 2, 1]) (by decide +kernel)
private theorem prat1290 : Practical 1290 := practicalOf (ds := [1290, 645, 430, 258, 215, 129, 86, 43, 30, 15, 10, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat1302 : Practical 1302 := practicalOf (ds := [1302, 651, 434, 217, 186, 93, 62, 42, 31, 21, 14, 7, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat1320 : Practical 1320 := practicalOf (ds := [1320, 660, 440, 330, 264, 220, 165, 132, 120, 110, 88, 66, 60, 55, 44, 40, 33, 30, 24, 22, 20, 15, 12, 11, 10, 8, 6, 5, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat1428 : Practical 1428 := practicalOf (ds := [1428, 714, 476, 357, 238, 204, 119, 102, 84, 68, 51, 42, 34, 28, 21, 17, 14, 12, 7, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat1452 : Practical 1452 := practicalOf (ds := [1452, 726, 484, 363, 242, 132, 121, 66, 44, 33, 22, 12, 11, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat1482 : Practical 1482 := practicalOf (ds := [1482, 741, 494, 247, 114, 78, 57, 39, 38, 26, 19, 13, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat1488 : Practical 1488 := practicalOf (ds := [1488, 744, 496, 372, 248, 186, 124, 93, 62, 48, 31, 24, 16, 12, 8, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat1620 : Practical 1620 := practicalOf (ds := [1620, 810, 540, 405, 324, 270, 180, 162, 135, 108, 90, 81, 60, 54, 45, 36, 30, 27, 20, 18, 15, 12, 10, 9, 6, 5, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat1722 : Practical 1722 := practicalOf (ds := [1722, 861, 574, 287, 246, 123, 82, 42, 41, 21, 14, 7, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat1872 : Practical 1872 := practicalOf (ds := [1872, 936, 624, 468, 312, 234, 208, 156, 144, 117, 104, 78, 72, 52, 48, 39, 36, 26, 24, 18, 16, 13, 12, 9, 8, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat1932 : Practical 1932 := practicalOf (ds := [1932, 966, 644, 483, 322, 276, 161, 138, 92, 84, 69, 46, 42, 28, 23, 21, 14, 12, 7, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat1950 : Practical 1950 := practicalOf (ds := [1950, 975, 650, 390, 325, 195, 150, 130, 78, 75, 65, 50, 39, 30, 26, 25, 15, 13, 10, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat1998 : Practical 1998 := practicalOf (ds := [1998, 999, 666, 333, 222, 111, 74, 54, 37, 27, 18, 9, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat2028 : Practical 2028 := practicalOf (ds := [2028, 1014, 676, 507, 338, 169, 156, 78, 52, 39, 26, 13, 12, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat2088 : Practical 2088 := practicalOf (ds := [2088, 1044, 696, 522, 348, 261, 232, 174, 116, 87, 72, 58, 36, 29, 24, 18, 12, 9, 8, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat2112 : Practical 2112 := practicalOf (ds := [2112, 1056, 704, 528, 352, 264, 192, 176, 132, 96, 88, 66, 64, 48, 44, 33, 32, 24, 22, 16, 12, 11, 8, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat2130 : Practical 2130 := practicalOf (ds := [2130, 1065, 710, 426, 355, 213, 142, 71, 30, 15, 10, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat2142 : Practical 2142 := practicalOf (ds := [2142, 1071, 714, 357, 306, 238, 153, 126, 119, 102, 63, 51, 42, 34, 21, 18, 17, 14, 9, 7, 6, 3, 2, 1]) (by decide +kernel)
private theorem prat2268 : Practical 2268 := practicalOf (ds := [2268, 1134, 756, 567, 378, 324, 252, 189, 162, 126, 108, 84, 81, 63, 54, 42, 36, 28, 27, 21, 18, 14, 12, 9, 7, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat2310 : Practical 2310 := practicalOf (ds := [2310, 1155, 770, 462, 385, 330, 231, 210, 165, 154, 110, 105, 77, 70, 66, 55, 42, 35, 33, 30, 22, 21, 15, 14, 11, 10, 7, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat2340 : Practical 2340 := practicalOf (ds := [2340, 1170, 780, 585, 468, 390, 260, 234, 195, 180, 156, 130, 117, 90, 78, 65, 60, 52, 45, 39, 36, 30, 26, 20, 18, 15, 13, 12, 10, 9, 6, 5, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat2550 : Practical 2550 := practicalOf (ds := [2550, 1275, 850, 510, 425, 255, 170, 150, 102, 85, 75, 51, 50, 34, 30, 25, 17, 15, 10, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat2592 : Practical 2592 := practicalOf (ds := [2592, 1296, 864, 648, 432, 324, 288, 216, 162, 144, 108, 96, 81, 72, 54, 48, 36, 32, 27, 24, 18, 16, 12, 9, 8, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat2688 : Practical 2688 := practicalOf (ds := [2688, 1344, 896, 672, 448, 384, 336, 224, 192, 168, 128, 112, 96, 84, 64, 56, 48, 42, 32, 28, 24, 21, 16, 14, 12, 8, 7, 6, 4, 3, 2, 1]) (by decide +kernel)
private theorem prat2730 : Practical 2730 := practicalOf (ds := [2730, 1365, 910, 546, 455, 390, 273, 210, 195, 182, 130, 105, 91, 78, 70, 65, 42, 39, 35, 30, 26, 21, 15, 14, 13, 10, 7, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat2790 : Practical 2790 := practicalOf (ds := [2790, 1395, 930, 558, 465, 310, 279, 186, 155, 93, 90, 62, 45, 31, 30, 18, 15, 10, 9, 6, 5, 3, 2, 1]) (by decide +kernel)
private theorem prat2970 : Practical 2970 := practicalOf (ds := [2970, 1485, 990, 594, 495, 330, 297, 270, 198, 165, 135, 110, 99, 90, 66, 55, 54, 45, 33, 30, 27, 22, 18, 15, 11, 10, 9, 6, 5, 3, 2, 1]) (by decide +kernel)
private def excluded (n : ℕ) : Bool := decide (n ∈ ({1,2,3,4,5,6,7,8,10,520,689,740} : Finset ℕ))


private theorem shiftBit {P Q : ℕ → Prop} {a d : ℕ} (ha : MaskSound P a)
    (hd : ∀ x, P x → Q (x+d)) : MaskSound Q (a <<< d) := by
  intro m h
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at h
  have hm : d ≤ m := of_decide_eq_true h.1
  simpa only [Nat.sub_add_cancel hm] using hd (m-d) (ha _ h.2)

private def shifted (weight : ℕ → ℕ) (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: ns => (a <<< weight n) ||| shifted weight a ns

private theorem shiftMany {P Q : ℕ → Prop} {a : ℕ} {weight : ℕ → ℕ} {ds : List ℕ}
    (ha : MaskSound P a) (hd : ∀ d ∈ ds, ∀ x, P x → Q (x+weight d)) :
    MaskSound Q (shifted weight a ds) := by
  induction ds with
  | nil => intro m h; simp [shifted] at h
  | cons d ds ih =>
    apply joinBits (shiftBit ha (hd d List.mem_cons_self))
    exact ih (fun n hn => hd n (List.mem_cons_of_mem _ hn))

private def points (ds : List ℕ) := shifted id 1 ds
private theorem pointSound {P : ℕ → Prop} {ds : List ℕ} (h : ∀ m ∈ ds, P m) :
    MaskSound P (points ds) := by
  refine shiftMany (P:=fun x => x=0) (Q:=P) (weight:=id) (a:=1) (ds:=ds) ?_ ?_
  · exact oneBit 0 rfl
  · rintro m hm x rfl
    simpa only [zero_add,id_eq] using h m hm

private theorem consSpec {P : ℕ → Prop} {v : ℕ} {vs : List ℕ}
    (hv : P v) (hvs : ∀ m ∈ vs, P m) : ∀ m ∈ v::vs, P m := by
  intro m hm
  rcases List.mem_cons.mp hm with rfl|h
  · exact hv
  · exact hvs m h

private def pValues : List ℕ := [3, 5, 7, 17, 19, 29, 31, 41, 79, 89, 127, 197, 199, 271, 307, 379, 449, 461, 463, 521, 727, 811, 881, 919, 991, 1289]
private theorem pCert3 : GoodP 3 := ⟨prime3, prat2, prat4⟩
private theorem pCert5 : GoodP 5 := ⟨prime5, prat4, prat6⟩
private theorem pCert7 : GoodP 7 := ⟨prime7, prat6, prat8⟩
private theorem pCert17 : GoodP 17 := ⟨prime17, prat16, prat18⟩
private theorem pCert19 : GoodP 19 := ⟨prime19, prat18, prat20⟩
private theorem pCert29 : GoodP 29 := ⟨prime29, prat28, prat30⟩
private theorem pCert31 : GoodP 31 := ⟨prime31, prat30, prat32⟩
private theorem pCert41 : GoodP 41 := ⟨prime41, prat40, prat42⟩
private theorem pCert79 : GoodP 79 := ⟨prime79, prat78, prat80⟩
private theorem pCert89 : GoodP 89 := ⟨prime89, prat88, prat90⟩
private theorem pCert127 : GoodP 127 := ⟨prime127, prat126, prat128⟩
private theorem pCert197 : GoodP 197 := ⟨prime197, prat196, prat198⟩
private theorem pCert199 : GoodP 199 := ⟨prime199, prat198, prat200⟩
private theorem pCert271 : GoodP 271 := ⟨prime271, prat270, prat272⟩
private theorem pCert307 : GoodP 307 := ⟨prime307, prat306, prat308⟩
private theorem pCert379 : GoodP 379 := ⟨prime379, prat378, prat380⟩
private theorem pCert449 : GoodP 449 := ⟨prime449, prat448, prat450⟩
private theorem pCert461 : GoodP 461 := ⟨prime461, prat460, prat462⟩
private theorem pCert463 : GoodP 463 := ⟨prime463, prat462, prat464⟩
private theorem pCert521 : GoodP 521 := ⟨prime521, prat520, prat522⟩
private theorem pCert727 : GoodP 727 := ⟨prime727, prat726, prat728⟩
private theorem pCert811 : GoodP 811 := ⟨prime811, prat810, prat812⟩
private theorem pCert881 : GoodP 881 := ⟨prime881, prat880, prat882⟩
private theorem pCert919 : GoodP 919 := ⟨prime919, prat918, prat920⟩
private theorem pCert991 : GoodP 991 := ⟨prime991, prat990, prat992⟩
private theorem pCert1289 : GoodP 1289 := ⟨prime1289, prat1288, prat1290⟩
private theorem pSound : ∀ m ∈ pValues, GoodP m :=
  (consSpec pCert3 (consSpec pCert5 (consSpec pCert7 (consSpec pCert17 (consSpec pCert19 (consSpec pCert29 (consSpec pCert31 (consSpec pCert41 (consSpec pCert79 (consSpec pCert89 (consSpec pCert127 (consSpec pCert197 (consSpec pCert199 (consSpec pCert271 (consSpec pCert307 (consSpec pCert379 (consSpec pCert449 (consSpec pCert461 (consSpec pCert463 (consSpec pCert521 (consSpec pCert727 (consSpec pCert811 (consSpec pCert881 (consSpec pCert919 (consSpec pCert991 (consSpec pCert1289 (by simp)))))))))))))))))))))))))))

private def qValues : List ℕ := [4, 6, 12, 18, 30, 42, 60, 72, 108, 150, 180, 192, 198, 228, 240, 270, 312, 348, 420, 432, 462, 522, 570, 600, 660, 810, 828, 858, 882, 1020, 1032, 1050, 1092, 1152, 1230, 1290, 1302, 1320, 1428, 1452, 1482, 1488, 1620, 1722, 1872, 1932, 1950, 1998, 2028, 2088, 2112, 2130, 2142, 2268, 2310, 2340, 2550, 2592, 2688, 2730, 2790, 2970]
private theorem qCert4 : GoodQ 4 := ⟨prime3, prime5, prat4⟩
private theorem qCert6 : GoodQ 6 := ⟨prime5, prime7, prat6⟩
private theorem qCert12 : GoodQ 12 := ⟨prime11, prime13, prat12⟩
private theorem qCert18 : GoodQ 18 := ⟨prime17, prime19, prat18⟩
private theorem qCert30 : GoodQ 30 := ⟨prime29, prime31, prat30⟩
private theorem qCert42 : GoodQ 42 := ⟨prime41, prime43, prat42⟩
private theorem qCert60 : GoodQ 60 := ⟨prime59, prime61, prat60⟩
private theorem qCert72 : GoodQ 72 := ⟨prime71, prime73, prat72⟩
private theorem qCert108 : GoodQ 108 := ⟨prime107, prime109, prat108⟩
private theorem qCert150 : GoodQ 150 := ⟨prime149, prime151, prat150⟩
private theorem qCert180 : GoodQ 180 := ⟨prime179, prime181, prat180⟩
private theorem qCert192 : GoodQ 192 := ⟨prime191, prime193, prat192⟩
private theorem qCert198 : GoodQ 198 := ⟨prime197, prime199, prat198⟩
private theorem qCert228 : GoodQ 228 := ⟨prime227, prime229, prat228⟩
private theorem qCert240 : GoodQ 240 := ⟨prime239, prime241, prat240⟩
private theorem qCert270 : GoodQ 270 := ⟨prime269, prime271, prat270⟩
private theorem qCert312 : GoodQ 312 := ⟨prime311, prime313, prat312⟩
private theorem qCert348 : GoodQ 348 := ⟨prime347, prime349, prat348⟩
private theorem qCert420 : GoodQ 420 := ⟨prime419, prime421, prat420⟩
private theorem qCert432 : GoodQ 432 := ⟨prime431, prime433, prat432⟩
private theorem qCert462 : GoodQ 462 := ⟨prime461, prime463, prat462⟩
private theorem qCert522 : GoodQ 522 := ⟨prime521, prime523, prat522⟩
private theorem qCert570 : GoodQ 570 := ⟨prime569, prime571, prat570⟩
private theorem qCert600 : GoodQ 600 := ⟨prime599, prime601, prat600⟩
private theorem qCert660 : GoodQ 660 := ⟨prime659, prime661, prat660⟩
private theorem qCert810 : GoodQ 810 := ⟨prime809, prime811, prat810⟩
private theorem qCert828 : GoodQ 828 := ⟨prime827, prime829, prat828⟩
private theorem qCert858 : GoodQ 858 := ⟨prime857, prime859, prat858⟩
private theorem qCert882 : GoodQ 882 := ⟨prime881, prime883, prat882⟩
private theorem qCert1020 : GoodQ 1020 := ⟨prime1019, prime1021, prat1020⟩
private theorem qCert1032 : GoodQ 1032 := ⟨prime1031, prime1033, prat1032⟩
private theorem qCert1050 : GoodQ 1050 := ⟨prime1049, prime1051, prat1050⟩
private theorem qCert1092 : GoodQ 1092 := ⟨prime1091, prime1093, prat1092⟩
private theorem qCert1152 : GoodQ 1152 := ⟨prime1151, prime1153, prat1152⟩
private theorem qCert1230 : GoodQ 1230 := ⟨prime1229, prime1231, prat1230⟩
private theorem qCert1290 : GoodQ 1290 := ⟨prime1289, prime1291, prat1290⟩
private theorem qCert1302 : GoodQ 1302 := ⟨prime1301, prime1303, prat1302⟩
private theorem qCert1320 : GoodQ 1320 := ⟨prime1319, prime1321, prat1320⟩
private theorem qCert1428 : GoodQ 1428 := ⟨prime1427, prime1429, prat1428⟩
private theorem qCert1452 : GoodQ 1452 := ⟨prime1451, prime1453, prat1452⟩
private theorem qCert1482 : GoodQ 1482 := ⟨prime1481, prime1483, prat1482⟩
private theorem qCert1488 : GoodQ 1488 := ⟨prime1487, prime1489, prat1488⟩
private theorem qCert1620 : GoodQ 1620 := ⟨prime1619, prime1621, prat1620⟩
private theorem qCert1722 : GoodQ 1722 := ⟨prime1721, prime1723, prat1722⟩
private theorem qCert1872 : GoodQ 1872 := ⟨prime1871, prime1873, prat1872⟩
private theorem qCert1932 : GoodQ 1932 := ⟨prime1931, prime1933, prat1932⟩
private theorem qCert1950 : GoodQ 1950 := ⟨prime1949, prime1951, prat1950⟩
private theorem qCert1998 : GoodQ 1998 := ⟨prime1997, prime1999, prat1998⟩
private theorem qCert2028 : GoodQ 2028 := ⟨prime2027, prime2029, prat2028⟩
private theorem qCert2088 : GoodQ 2088 := ⟨prime2087, prime2089, prat2088⟩
private theorem qCert2112 : GoodQ 2112 := ⟨prime2111, prime2113, prat2112⟩
private theorem qCert2130 : GoodQ 2130 := ⟨prime2129, prime2131, prat2130⟩
private theorem qCert2142 : GoodQ 2142 := ⟨prime2141, prime2143, prat2142⟩
private theorem qCert2268 : GoodQ 2268 := ⟨prime2267, prime2269, prat2268⟩
private theorem qCert2310 : GoodQ 2310 := ⟨prime2309, prime2311, prat2310⟩
private theorem qCert2340 : GoodQ 2340 := ⟨prime2339, prime2341, prat2340⟩
private theorem qCert2550 : GoodQ 2550 := ⟨prime2549, prime2551, prat2550⟩
private theorem qCert2592 : GoodQ 2592 := ⟨prime2591, prime2593, prat2592⟩
private theorem qCert2688 : GoodQ 2688 := ⟨prime2687, prime2689, prat2688⟩
private theorem qCert2730 : GoodQ 2730 := ⟨prime2729, prime2731, prat2730⟩
private theorem qCert2790 : GoodQ 2790 := ⟨prime2789, prime2791, prat2790⟩
private theorem qCert2970 : GoodQ 2970 := ⟨prime2969, prime2971, prat2970⟩
private theorem qSound : ∀ m ∈ qValues, GoodQ m :=
  (consSpec qCert4 (consSpec qCert6 (consSpec qCert12 (consSpec qCert18 (consSpec qCert30 (consSpec qCert42 (consSpec qCert60 (consSpec qCert72 (consSpec qCert108 (consSpec qCert150 (consSpec qCert180 (consSpec qCert192 (consSpec qCert198 (consSpec qCert228 (consSpec qCert240 (consSpec qCert270 (consSpec qCert312 (consSpec qCert348 (consSpec qCert420 (consSpec qCert432 (consSpec qCert462 (consSpec qCert522 (consSpec qCert570 (consSpec qCert600 (consSpec qCert660 (consSpec qCert810 (consSpec qCert828 (consSpec qCert858 (consSpec qCert882 (consSpec qCert1020 (consSpec qCert1032 (consSpec qCert1050 (consSpec qCert1092 (consSpec qCert1152 (consSpec qCert1230 (consSpec qCert1290 (consSpec qCert1302 (consSpec qCert1320 (consSpec qCert1428 (consSpec qCert1452 (consSpec qCert1482 (consSpec qCert1488 (consSpec qCert1620 (consSpec qCert1722 (consSpec qCert1872 (consSpec qCert1932 (consSpec qCert1950 (consSpec qCert1998 (consSpec qCert2028 (consSpec qCert2088 (consSpec qCert2112 (consSpec qCert2130 (consSpec qCert2142 (consSpec qCert2268 (consSpec qCert2310 (consSpec qCert2340 (consSpec qCert2550 (consSpec qCert2592 (consSpec qCert2688 (consSpec qCert2730 (consSpec qCert2790 (consSpec qCert2970 (by simp)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


private def pairBits (t : ℕ) := shifted (fun p => (2-t)*p) (points qValues) pValues
private def allReps (t : ℕ) := shifted (fun k => 2^k) (pairBits t) (List.range 12)

private def HasPair (t n : ℕ) := ∃ p q, GoodP p ∧ GoodQ q ∧ (2-t)*p+q=n
private def HasRep (t n : ℕ) := ∃ p q k, GoodP p ∧ GoodQ q ∧ (2-t)*p+q+2^k=n

private theorem pairSound (t : ℕ) : MaskSound (HasPair t) (pairBits t) := by
  refine shiftMany (P:=GoodQ) (Q:=HasPair t) (weight:=fun p => (2-t)*p) (ds:=pValues) (pointSound qSound) ?_
  intro p hp q hq
  exact ⟨p,q,pSound p hp,hq,Nat.add_comm _ _⟩

private theorem allRepsSound (t : ℕ) : MaskSound (HasRep t) (allReps t) := by
  refine shiftMany (P:=HasPair t) (Q:=HasRep t) (weight:=fun k => 2^k) (ds:=List.range 12) (pairSound t) ?_
  rintro k hk x ⟨p,q,hp,hq,he⟩
  exact ⟨p,q,k,hp,hq,by rw [he]⟩

private def ignoreValues : List ℕ := [0,1,2,3,4,5,6,7,8,10,520,689,740]
private theorem ignoreSound : MaskSound (fun n => n=0 ∨ excluded n = true) (points ignoreValues) := by
  apply pointSound
  intro m hm
  simp only [ignoreValues,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- Eleven doublings produce a mask containing the given parity throughout the interval.
private def everyOther (t : ℕ) : ℕ → ℕ
  | 0 => 2^t
  | i+1 => everyOther t i ||| (everyOther t i <<< (2^(i+1)))

private theorem otherSound (t i : ℕ) : MaskSound (fun n => n%2=t%2) (everyOther t i) := by
  induction i with
  | zero => exact oneBit t rfl
  | succ i ih =>
    apply joinBits ih (shiftBit ih ?_)
    intro n hn
    rw [Nat.pow_succ]
    omega

private def totalBits (t : ℕ) := (allReps t ||| points ignoreValues) ||| everyOther (1-t) 11

set_option maxRecDepth 12000 in
private theorem fullEven : totalBits 0 &&& (2^3001-1) = 2^3001-1 := by decide +kernel
set_option maxRecDepth 12000 in
private theorem fullOdd : totalBits 1 &&& (2^3001-1) = 2^3001-1 := by decide +kernel

private theorem hit (n : ℕ) (hb : n ≤ 3000) : (totalBits (n%2)).testBit n = true := by
  have hh : totalBits (n%2) &&& (2^3001-1) = 2^3001-1 := by
    rcases (show n%2=0 ∨ n%2=1 by omega) with he|he
    · rw [he]; exact fullEven
    · rw [he]; exact fullOdd
  have h := congrArg (fun a : ℕ => a.testBit n) hh
  simpa only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, show n < 3001 by omega,
    decide_true, Bool.and_true] using h

private theorem finiteReps (n : ℕ) : Set.Finite {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2} := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset
  intro ⟨p,q,k⟩ ht
  have he := (show P n p q k from ht).1
  have hp : p ≤ (2-n%2)*p := Nat.le_mul_of_pos_left _ (by omega)
  have hk : k < 2^k := Nat.lt_two_pow_self
  exact ⟨by change p ≤ n; omega, by change q ≤ n; omega, by change k ≤ n; omega⟩


private theorem positive {n : ℕ} (hn : 0<n) (hb : n ≤ 3000) (hok : excluded n = false) : 0 < a n := by
  have h := hit n hb
  simp only [totalBits,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · obtain ⟨p,q,k,⟨hp,ha,hb'⟩,⟨hx,hy,hc⟩,he⟩ := allRepsSound (n%2) n h
    exact (Set.ncard_pos (finiteReps n)).2 ⟨(p,q,k),he,hp,hx,hy,ha,hb',hc⟩
  · rcases ignoreSound n h with he|he
    · omega
    · simp [hok] at he
  · have he := otherSound (1-n%2) 11 n h
    omega

private def missWord (j : ℕ) : ℕ :=
  (if j < 12 then (if j < 6 then (if j < 3 then (if j < 1 then 4722370986469272649728 else (if j < 2 then 5708990770823849665437945712856564556011405312 else 4951760157146024699223867392)) else (if j < 4 then 4722370986483231232000 else (if j < 5 then 5708990792091487456791797844273530208805457920 else 5192296858534836851902537487351808))) else (if j < 9 then (if j < 7 then 18554220005177488594962519428678648746601353216 else (if j < 8 then 4951764879508021565722726400 else 17694688272185658634932331488989425972224)) else (if j < 10 then 11155817117136046586183273130043089052762112 else (if j < 11 then 5444517870739967175571135240007887880192 else 36761867421966343712735034881024)))) else (if j < 18 then (if j < 15 then (if j < 13 then 4722366482869645213696 else (if j < 14 then 4951760157141521103891464192 else 4503599627370496)) else (if j < 16 then 17592186044416 else (if j < 17 then 9223372036854775808 else 9223372036854775808))) else (if j < 21 then (if j < 19 then 18554225449695349188773133016837155681267093504 else (if j < 20 then 21267647932558653966475549667569434624 else 5192296858534836851902533184009216)) else (if j < 22 then 4503599635763200 else (if j < 23 then 0 else 0)))))

private def miss (i : ℕ) := (missWord (i/32) >>> (5*(i%32))) % 32


private def possible (m : ℕ) : Bool :=
  let k := miss m
  decide (k = 0 ∨ m < k ∨ k ≤ ∑ d ∈ (Finset.range (k+1)).filter (fun d => d ∣ m), d)

private theorem possibleOf {m : ℕ} (hp : Practical m) : possible m = true := by
  apply decide_eq_true
  by_cases h : m < miss m
  · exact Or.inr (Or.inl h)
  right
  right
  have hm : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hp.1.ne'⟩
  have hsum : m ≤ ∑ d ∈ m.divisors,d := Finset.single_le_sum (fun d _ => Nat.zero_le d) hm
  obtain ⟨t,hsub,ht⟩ := hp.2 (miss m) (by omega)
  have hsmall : t ⊆ (Finset.range (miss m+1)).filter (fun d => d ∣ m) := by
    intro x hx
    have hle : x ≤ ∑ d ∈ t,d := Finset.single_le_sum (fun d _ => Nat.zero_le d) hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(Nat.mem_divisors.mp (hsub hx)).1⟩
  exact ht.ge.trans (Finset.sum_le_sum_of_subset hsmall)

private def excludedMask : ℕ := 0x414004010040100044044000004000010000000100000000100000004000004004000004000001040440404000014000010044010440004414440100004004010504100040400004444000404004010100000004408
private def primeMask : ℕ := 0x820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

private def flagRow (m : ℕ) :=
  decide (743 ≤ m) || ((decide m.Prime == primeMask.testBit m) &&
    (!excludedMask.testBit m || !possible m))

private def flagsBlock (j : ℕ) := (List.range 50).all (fun i => flagRow (50*j+i))

private theorem flags_0 : flagsBlock 0 = true := by decide +kernel
private theorem flags_1 : flagsBlock 1 = true := by decide +kernel
private theorem flags_2 : flagsBlock 2 = true := by decide +kernel
private theorem flags_3 : flagsBlock 3 = true := by decide +kernel
private theorem flags_4 : flagsBlock 4 = true := by decide +kernel
private theorem flags_5 : flagsBlock 5 = true := by decide +kernel
private theorem flags_6 : flagsBlock 6 = true := by decide +kernel
private theorem flags_7 : flagsBlock 7 = true := by decide +kernel
private theorem flags_8 : flagsBlock 8 = true := by decide +kernel
private theorem flags_9 : flagsBlock 9 = true := by decide +kernel
private theorem flags_10 : flagsBlock 10 = true := by decide +kernel
private theorem flags_11 : flagsBlock 11 = true := by decide +kernel
private theorem flags_12 : flagsBlock 12 = true := by decide +kernel
private theorem flags_13 : flagsBlock 13 = true := by decide +kernel
private theorem flags_14 : flagsBlock 14 = true := by decide +kernel

private theorem flagsBlocks (j : Fin 15) : flagsBlock j.val = true := by
  fin_cases j
  · exact flags_0
  · exact flags_1
  · exact flags_2
  · exact flags_3
  · exact flags_4
  · exact flags_5
  · exact flags_6
  · exact flags_7
  · exact flags_8
  · exact flags_9
  · exact flags_10
  · exact flags_11
  · exact flags_12
  · exact flags_13
  · exact flags_14

private theorem flagsAt (i : ℕ) (hi : i < 750) : flagRow i = true := by
  have h := List.all_eq_true.mp (flagsBlocks ⟨i/50, by omega⟩) (i%50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change flagRow (50*(i/50)+i%50) = true at h
  rwa [show 50*(i/50)+i%50=i by omega] at h

private theorem flagAt (m : ℕ) (hm : m < 743) :
    ((decide m.Prime == primeMask.testBit m) && (!excludedMask.testBit m || !possible m)) = true := by
  have h := flagsAt m (by omega)
  simpa only [flagRow, show ¬743 ≤ m by omega, decide_false, Bool.false_or] using h

private theorem prime_flag {m : ℕ} (hm : m < 743) (hp : m.Prime) :
    primeMask.testBit m = true := by
  have h := (Bool.and_eq_true_iff.mp (flagAt m hm)).1
  have he : decide m.Prime = primeMask.testBit m := eq_of_beq h
  simpa only [hp,decide_true] using he.symm

private theorem practical_flag {m : ℕ} (hm : m < 743) (hp : Practical m) :
    excludedMask.testBit m = false := by
  have h := (Bool.and_eq_true_iff.mp (flagAt m hm)).2
  simpa only [possibleOf hp,Bool.not_true,Bool.or_false,Bool.not_eq_true'] using h

private def forbidden (n p k : ℕ) :=
  let q := n-((2-n%2)*p+2^k)
  !(decide ((2-n%2)*p+q+2^k=n) && primeMask.testBit p && primeMask.testBit (q-1) &&
    primeMask.testBit (q+1) && !excludedMask.testBit (p-1) &&
    !excludedMask.testBit (p+1) && !excludedMask.testBit q)

private def viable (p : ℕ) := primeMask.testBit p &&
  !excludedMask.testBit (p-1) && !excludedMask.testBit (p+1)
private def negativeRow (p : ℕ) := !viable p ||
  [1,2,3,4,5,6,7,8,10,520,689,740].all (fun n =>
    decide (n < p) || (List.range 10).all (fun k => forbidden n p k))

private def excludeChecksBlock (j : ℕ) := (List.range 50).all (fun i => negativeRow (50*j+i))

private theorem excludeChecks_0 : excludeChecksBlock 0 = true := by decide +kernel
private theorem excludeChecks_1 : excludeChecksBlock 1 = true := by decide +kernel
private theorem excludeChecks_2 : excludeChecksBlock 2 = true := by decide +kernel
private theorem excludeChecks_3 : excludeChecksBlock 3 = true := by decide +kernel
private theorem excludeChecks_4 : excludeChecksBlock 4 = true := by decide +kernel
private theorem excludeChecks_5 : excludeChecksBlock 5 = true := by decide +kernel
private theorem excludeChecks_6 : excludeChecksBlock 6 = true := by decide +kernel
private theorem excludeChecks_7 : excludeChecksBlock 7 = true := by decide +kernel
private theorem excludeChecks_8 : excludeChecksBlock 8 = true := by decide +kernel
private theorem excludeChecks_9 : excludeChecksBlock 9 = true := by decide +kernel
private theorem excludeChecks_10 : excludeChecksBlock 10 = true := by decide +kernel
private theorem excludeChecks_11 : excludeChecksBlock 11 = true := by decide +kernel
private theorem excludeChecks_12 : excludeChecksBlock 12 = true := by decide +kernel
private theorem excludeChecks_13 : excludeChecksBlock 13 = true := by decide +kernel
private theorem excludeChecks_14 : excludeChecksBlock 14 = true := by decide +kernel

private theorem excludeChecksBlocks (j : Fin 15) : excludeChecksBlock j.val = true := by
  fin_cases j
  · exact excludeChecks_0
  · exact excludeChecks_1
  · exact excludeChecks_2
  · exact excludeChecks_3
  · exact excludeChecks_4
  · exact excludeChecks_5
  · exact excludeChecks_6
  · exact excludeChecks_7
  · exact excludeChecks_8
  · exact excludeChecks_9
  · exact excludeChecks_10
  · exact excludeChecks_11
  · exact excludeChecks_12
  · exact excludeChecks_13
  · exact excludeChecks_14

private theorem excludeChecksAt (i : ℕ) (hi : i < 750) : negativeRow i = true := by
  have h := List.all_eq_true.mp (excludeChecksBlocks ⟨i/50, by omega⟩) (i%50) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change negativeRow (50*(i/50)+i%50) = true at h
  rwa [show 50*(i/50)+i%50=i by omega] at h

private theorem noReps {n : ℕ} (hm : excluded n = true) : ¬ 0 < a n := by
  have hin : n ∈ [1,2,3,4,5,6,7,8,10,520,689,740] := by
    simpa [excluded] using hm
  have hb : n ≤ 740 := by simp at hin; omega
  intro ha
  obtain ⟨⟨p,q,k⟩,he,hp,hx,hy,ha',hb',hc⟩ := (Set.ncard_pos (finiteReps n)).mp ha
  change (2-n%2)*p+q+2^k=n at he
  have hple : p ≤ (2-n%2)*p := Nat.le_mul_of_pos_left _ (by omega)
  have hsum : (2-n%2)*p+q ≤ n := calc
    (2-n%2)*p+q ≤ (2-n%2)*p+q+2^k := Nat.le_add_right _ _
    _ = n := he
  have pq : q ≤ n := (Nat.le_add_left _ _).trans hsum
  have pp : p ≤ n := hple.trans ((Nat.le_add_right _ _).trans hsum)
  have hk : k < 10 := by
    by_contra! hk
    have hpow : (2:ℕ)^10 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hq : n-((2-n%2)*p+2^k)=q := by omega
  have fp := prime_flag (by omega : p < 743) hp
  have fx := prime_flag (by omega : q-1 < 743) hx
  have fy := prime_flag (by omega : q+1 < 743) hy
  have fa := practical_flag (by omega : p-1 < 743) ha'
  have fb := practical_flag (by omega : p+1 < 743) hb'
  have fc := practical_flag (by omega : q < 743) hc
  have hv : viable p = true := by simp [viable,fp,fa,fb]
  have hh := excludeChecksAt p (by omega)
  simp only [negativeRow,hv,Bool.not_true,Bool.false_or] at hh
  have he2 := List.all_eq_true.mp hh n hin
  simp only [show ¬ n < p by omega, decide_false, Bool.false_or] at he2
  have he3 := List.all_eq_true.mp he2 k (List.mem_range.mpr hk)
  simpa [forbidden,hq,he,fp,fx,fy,fa,fb,fc] using he3

theorem OMA.solution : OMA.R_oeis_a210722_R1.H1 := by
  intro n hn hb
  by_cases h : excluded n = true
  · have he := noReps h
    simp only [excluded,decide_eq_true_eq] at h
    simp [h, he]
  · have hf : excluded n = false := Bool.eq_false_iff.mpr h
    have hp := positive hn hb hf
    simp only [excluded,decide_eq_true_eq] at h
    simp [h,hp]
