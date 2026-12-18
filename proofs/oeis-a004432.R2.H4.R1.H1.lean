import OMAReductions.R_oeis_a004432_R2_H4_R1

-- Credit: @MattGaiser

namespace A004432FactorSieve

def cap (N d e : Nat) : Nat := min 4096 (2^((N/d).log2/e+1))

def allowed (f : Bool) (p : Nat) : Bool :=
  decide ((p%8=1 ∨ p%8=(if f then 3 else 5)) ∧
    (p=3 ∨ p%3≠0) ∧ (p=5 ∨ p%5≠0) ∧ (p=7 ∨ p%7≠0) ∧
    (p=11 ∨ p%11≠0) ∧ (p=13 ∨ p%13≠0)) && decide (2 ≤ p)

/-- Internal nodes use small cofactor ranges; terminal nodes retain the final finite check. -/
def tree (N : Nat) (f : Bool) (leaf : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, d => leaf d
  | r+1, lo, d =>
    if (N-1)/d < 4096 ∧ leaf d = true then true else
    let b := cap N d (r+2)
    decide (N ≤ d*b^(r+2)) &&
      ((List.range' lo (b-lo)).all fun p =>
        if allowed f p && decide (d*p^(r+2)<N) then
          match d*p with
          | 0 => false
          | j+1 => tree N f leaf r (p+1) (j+1)
        else true)

structure Row where
  p : Nat
  depth : Nat
  squares : Nat
  negatives : Nat

def rows : List Row :=
  [⟨3, 18, 2, 4⟩,
   ⟨5, 17, 18, 18⟩,
   ⟨7, 17, 22, 104⟩,
   ⟨11, 16, 570, 1476⟩,
   ⟨13, 16, 5658, 5658⟩,
   ⟨17, 15, 107286, 107286⟩,
   ⟨19, 15, 199410, 324876⟩,
   ⟨23, 15, 340830, 8047776⟩,
   ⟨29, 15, 332473074, 332473074⟩,
   ⟨31, 15, 303908790, 1843574856⟩,
   ⟨37, 14, 96068509338, 96068509338⟩,
   ⟨41, 14, 1870503675702, 1870503675702⟩,
   ⟨43, 14, 3678700564050, 5117392458156⟩,
   ⟨47, 14, 4626135339998, 136111353015328⟩,
   ⟨53, 14, 5310023542746834, 5310023542746834⟩,
   ⟨59, 14, 156326468341437114, 420134283961986372⟩,
   ⟨61, 14, 1662926210933060154, 1662926210933060154⟩,
   ⟨67, 13, 61808106872519771730, 85765845717156641196⟩,
   ⟨71, 13, 20052041432995567486, 2341131200001827039360⟩,
   ⟨73, 13, 9059857384996697084766, 9059857384996697084766⟩,
   ⟨79, 13, 89932533647391829339958, 514530376159922758013128⟩,
   ⟨83, 13, 2911111237809585785085594, 6760295319107447612563812⟩,
   ⟨89, 13, 526807005835216593886842678, 526807005835216593886842678⟩,
   ⟨97, 13, 152076272278209298711361952606, 152076272278209298711361952606⟩,
   ⟨101, 13, 1550432784880709368503235994226, 1550432784880709368503235994226⟩,
   ⟨103, 13, 1760368345969468176824550810518, 8380836455856367035149074832488⟩,
   ⟨107, 13, 50079290986288516948354744811034, 112179985842924846443223265477092⟩,
   ⟨109, 13, 473022961816146413042658758988474, 473022961816146413042658758988474⟩,
   ⟨113, 13, 8586949319576899938239170417650582, 8586949319576899938239170417650582⟩,
   ⟨127, 13, 30790515292689894969866990722818747158, 139350668167779336761820312993065358568⟩,
   ⟨131, 12, 736595995152387833549853625256200223418, 1985662940215119874157143234197945468228⟩]

def keepResidues (r : Row) : Nat := 2^r.p-1-r.squares

def keepNonresidues (r : Row) : Nat := r.squares+1

def pattern (r : Row) (a : Nat) : Nat :=
  if r.negatives.testBit a then keepResidues r else keepNonresidues r

def stripe (p mask k : Nat) : Nat :=
  mask * (((1 <<< (p * k)) - 1) / ((1 <<< p) - 1))

def sieve (d V : Nat) : List Row → Nat → Nat
  | [], b => b
  | _::_, 0 => 0
  | r::rs, b+1 =>
    if d%r.p=0 then sieve d V rs (b+1) else
      let k := V / r.p + 1
      let mask := pattern r (d%r.p)
      if V < r.p*k ∧ mask < 2^r.p then
        sieve d V rs ((b+1) &&& stripe r.p mask k)
      else sieve d V rs (b+1)

def leaf (N d : Nat) : Bool :=
  let V := (N-1)/d
  decide (V < 524288) && decide (sieve d V rows (((1 <<< V)-1) <<< 1) = 0)

def enabled (N : Nat) (f : Bool) (r d p : Nat) : Bool :=
  allowed f p && decide (d*p^(r+2)<N)

def branch (N : Nat) (f : Bool) (r d p : Nat) : Bool :=
  if enabled N f r d p then
    match d*p with
    | 0 => false
    | k+1 => tree N f (leaf N) r (p+1) (k+1)
  else true

abbrev tree_of_children (N : Nat) (f : Bool) (r lo d : Nat) (P : List Nat)
    (guard : decide (N ≤ d*(cap N d (r+2))^(r+2))=true)
    (cover : (List.range' lo (cap N d (r+2)-lo)).all
      (fun p => !(enabled N f r d p) || decide (p ∈ P))=true)
    (children : P.all (branch N f r d)=true) :
    tree N f (leaf N) (r+1) lo d = true := by
  rw [tree]
  split
  · rfl
  · apply Bool.and_eq_true_iff.mpr
    refine ⟨guard,?_⟩
    change (List.range' lo (cap N d (r+2)-lo)).all (branch N f r d)=true
    apply List.all_eq_true.mpr
    intro p hp
    have h := List.all_eq_true.mp cover p hp
    cases he : enabled N f r d p with
    | false => simp [branch,he]
    | true =>
      have hmem : p ∈ P := by simpa [he] using h
      exact List.all_eq_true.mp children p hmem

end A004432FactorSieve

namespace A004432FactorSieve

abbrev branch_of_record (N : Nat) (f : Bool) (r d p lo m : Nat)
    (hl : p + 1 = lo) (hm : d * p = m) (hp : 0 < m)
    (h : tree N f (leaf N) r lo m = true) : branch N f r d p=true := by
  cases m with
  | zero => omega
  | succ m =>
    unfold branch
    split
    · simpa only [hm,hl] using h
    · rfl

abbrev all_cons_of_records {α : Type} {g : α → Bool} {p : α} {ps : List α}
    (h : g p=true) (ht : ps.all g=true) : (p::ps).all g=true := by
  simp only [List.all_cons,h,ht,Bool.true_and]

abbrev tree_of_records (N : Nat) (f : Bool) (r parent lo d : Nat) (P : List Nat)
    (height : r+1=parent)
    (guard : decide (N ≤ d*(cap N d (r+2))^(r+2))=true)
    (cover : (List.range' lo (cap N d (r+2)-lo)).all
      (fun p => !(enabled N f r d p) || decide (p ∈ P))=true)
    (children : P.all (branch N f r d)=true) :
    tree N f (leaf N) parent lo d = true := by
  rw [←height]
  exact tree_of_children N f r lo d P guard cover children

end A004432FactorSieve

namespace A004432FactorSieve

open Finset

private abbrev allowed_prime (f : Bool) (p : ℕ) (hp : p.Prime)
    (hf : p%8=1 ∨ p%8=(if f then 3 else 5)) : allowed f p = true := by
  have test (q : ℕ) (hq : q.Prime) : p=q ∨ p%q≠0 := by
    by_cases he : p=q
    · exact Or.inl he
    · refine Or.inr fun h => he ?_
      exact ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).elim
        (fun e => (hq.ne_one e).elim) Eq.symm
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hf,test 3 (by decide),test 5 (by decide),test 7 (by decide),
       test 11 (by decide),test 13 (by decide)⟩,hp.two_le⟩

/-- Universal interpretation of the finite tree. The last cofactor can be
composite and the selected product need only divide n. -/
private abbrev tree_sound {N n : ℕ} (hn : 0 < n) (hnN : n < N)
    (three : Bool) {P : Prop} (leaf : ℕ → Bool)
    (hleaf : ∀ d, 0 < d → d ∣ n → leaf d = true → P) :
    ∀ (r lo d : ℕ) (s : Finset ℕ),
      0 < d → r+1 ≤ s.card → (∀ p ∈ s, lo ≤ p) →
      (∀ p ∈ s, p.Prime ∧ (p%8=1 ∨ p%8=(if three then 3 else 5))) →
      d * (∏ p ∈ s, p) ∣ n → tree N three leaf r lo d = true → P := by
  intro r
  induction r with
  | zero =>
    intro lo d s hd _ _ _ hdiv hcert
    exact hleaf d hd ((dvd_mul_right d _).trans hdiv) hcert
  | succ r ih =>
    intro lo d s hd hc hlow hfamily hdiv hcert
    by_cases hdleaf : leaf d = true
    · exact hleaf d hd ((dvd_mul_right d _).trans hdiv) hdleaf
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    let p := s.min' hs
    have hp : p ∈ s := s.min'_mem hs
    have hmin (q : ℕ) (hq : q ∈ s) : p ≤ q := s.min'_le q hq
    have hpr := (hfamily p hp).1
    have hsize : p^(r+2) ≤ ∏ q ∈ s, q := by
      calc
        _ ≤ p^s.card := Nat.pow_le_pow_right hpr.pos (by omega)
        _ = ∏ _ ∈ s, p := by simp
        _ ≤ _ := Finset.prod_le_prod' hmin
    have hlt : d*p^(r+2) < N :=
      (Nat.mul_le_mul_left d hsize).trans_lt ((Nat.le_of_dvd hn hdiv).trans_lt hnN)
    have hnot : ¬ ((N-1)/d < 4096 ∧ leaf d = true) := fun h => hdleaf h.2
    simp only [tree,if_neg hnot] at hcert
    obtain ⟨hcut,hall⟩ := Bool.and_eq_true_iff.mp hcert
    let b := cap N d (r+2)
    have hB : N ≤ d*b^(r+2) := of_decide_eq_true hcut
    have hpb : p < b := by
      by_contra! hb
      exact (Nat.not_le_of_gt hlt) (hB.trans
        (Nat.mul_le_mul_left d (Nat.pow_le_pow_left hb _)))
    have hlo := hlow p hp
    have hpIn : p ∈ List.range' lo (b-lo) := List.mem_range'_1.mpr ⟨hlo,by omega⟩
    have hnext := List.all_eq_true.mp hall p hpIn
    have hh := allowed_prime three p hpr (hfamily p hp).2
    simp only [hh,decide_eq_true hlt,Bool.true_and,if_true] at hnext
    have hpos := Nat.mul_pos hd hpr.pos
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hgo : tree N three leaf r (p+1) (d*p) = true := by
      rw [hj] at hnext ⊢
      exact hnext
    apply ih (p+1) (d*p) (s.erase p) (Nat.mul_pos hd hpr.pos) ?_ ?_ ?_ ?_ hgo
    · rw [Finset.card_erase_of_mem hp]
      omega
    · intro q hq
      have h := Finset.mem_erase.mp hq
      have := hmin q h.2
      omega
    · intro q hq
      exact hfamily q (Finset.mem_of_mem_erase hq)
    · rw [Nat.mul_assoc,Finset.mul_prod_erase s (fun q : ℕ => q) hp]
      exact hdiv

end A004432FactorSieve

namespace A004432FactorSieve

/-- The upper bound is uniform across all the finite factor trees. -/
def SplitBelow132 (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t^2 + (n : ZMod p) = 0

/-- Each row records the two possible Euler-criterion signs. Checking one
residue at a time suffices because exponentiation respects multiplication. -/
private def Valid (r : Row) : Prop :=
  r.p.Prime ∧ 2 < r.p ∧ r.p ≤ 131 ∧ 524288 ≤ r.p*2^r.depth ∧
  ∀ a : Fin r.p,
    (0 < a.val → (r.p-a.val)^(r.p/2)%r.p =
      (if r.negatives.testBit a.val then 1 else r.p-1)) ∧
    ((keepResidues r).testBit a.val = false → a.val^(r.p/2)%r.p = 1) ∧
    ((keepNonresidues r).testBit a.val = false → a.val^(r.p/2)%r.p = r.p-1)

private instance (r : Row) : Decidable (Valid r) := by unfold Valid; infer_instance

private abbrev split_of_pair (d v : ℕ) (r : Row) (hr : Valid r) (hd : d%r.p ≠ 0)
    (hb : (pattern r (d%r.p)).testBit (v%r.p) = false) : SplitBelow132 (d*v) := by
  obtain ⟨hp,ho,hpB,_,table⟩ := hr
  let _ : Fact r.p.Prime := ⟨hp⟩
  have hdlt := Nat.mod_lt d hp.pos
  have hvlt := Nat.mod_lt v hp.pos
  have hdrow := (table ⟨d%r.p,hdlt⟩).1 (Nat.pos_of_ne_zero hd)
  have hvrow := (table ⟨v%r.p,hvlt⟩).2
  have ep : r.p/2 ≠ 0 := by omega
  have poweq : (-(d : ZMod r.p) * (v : ZMod r.p))^(r.p/2) = 1 := by
    rw [mul_pow]
    cases he : r.negatives.testBit (d%r.p) with
    | false =>
      simp only [pattern,he,Bool.false_eq_true,if_false] at hb
      have h₁ := congrArg (fun x : ℕ => (x : ZMod r.p)) hdrow
      have h₂ := congrArg (fun x : ℕ => (x : ZMod r.p)) (hvrow.2 hb)
      simp [he,Nat.cast_sub hdlt.le,Nat.cast_sub (show 1 ≤ r.p by omega)] at h₁ h₂
      rw [h₁,h₂]; ring
    | true =>
      simp only [pattern,he,if_true] at hb
      have h₁ := congrArg (fun x : ℕ => (x : ZMod r.p)) hdrow
      have h₂ := congrArg (fun x : ℕ => (x : ZMod r.p)) (hvrow.1 hb)
      simp [he,Nat.cast_sub hdlt.le] at h₁ h₂
      rw [h₁,h₂]; ring
  have hne : -(d : ZMod r.p) * (v : ZMod r.p) ≠ 0 := by
    intro h
    simp [h,zero_pow ep] at poweq
  obtain ⟨t,ht⟩ := (ZMod.euler_criterion r.p hne).mpr poweq
  refine ⟨r.p,hp,ho,hpB,t,?_,?_⟩
  · rintro rfl
    exact hne (by simpa using ht)
  · push_cast
    linear_combination -ht

private def ones (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => B * ones B l + 1

private abbrev ones_id {B : ℕ} (hB : 1 < B) (l : ℕ) :
    (B-1)*ones B l+1 = B^l := by
  induction l with
  | zero => simp [ones]
  | succ l ih =>
    rw [ones,pow_succ',← ih]
    have h : B-1+1=B := by omega
    nlinarith

/-- The geometric series repeats the p-bit mask without expanding a binary
tree of shifts during kernel reduction. -/
private abbrev stripe_keeps {p mask k i : ℕ} (hp : 0 < p) (hm : mask < 2^p)
    (hi : i < p*k) (hb : mask.testBit (i%p) = true) :
    (stripe p mask k).testBit i = true := by
  have hB : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
  have hpos : 0 < 2^p-1 := by omega
  have he := ones_id hB k
  have he' : (2^p)^k-1 = ones (2^p) k * (2^p-1) := by
    rw [Nat.mul_comm]
    omega
  simp only [stripe,Nat.shiftLeft_eq,one_mul,pow_mul,he',Nat.mul_div_cancel _ hpos]
  suffices h : ∀ l i : ℕ, i < p*l → mask.testBit (i%p) = true →
      (mask * ones (2^p) l).testBit i = true from h _ _ hi hb
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    intro i hi hb
    rw [ones,show mask*(2^p*ones (2^p) l+1) =
      2^p*(mask*ones (2^p) l)+mask by ring,Nat.testBit_two_pow_mul_add _ hm]
    split
    · rename_i hlt
      simpa only [Nat.mod_eq_of_lt hlt] using hb
    · rename_i hle
      rw [Nat.mul_succ] at hi
      apply ih (i-p) (by omega)
      have h : ((i-p)+p)%p = i%p := by rw [Nat.sub_add_cancel (by omega)]
      simpa using (show mask.testBit (((i-p)+p)%p) = true by rw [h]; exact hb)

private abbrev sieve_keeps {d V v : ℕ} (hv : v ≤ V) (h : ¬ SplitBelow132 (d*v)) :
    ∀ (rs : List Row), (∀ r ∈ rs, Valid r) → ∀ b : ℕ, b.testBit v = true →
      (sieve d V rs b).testBit v = true := by
  intro rs
  induction rs with
  | nil => intro _ b hb; exact hb
  | cons r rs ih =>
    intro hall b hb
    have hr := hall r (by simp)
    have ht (q) (hq : q ∈ rs) := hall q (by simp [hq])
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
    rw [sieve]
    split
    · exact ih ht _ hb
    · rename_i ha
      dsimp only
      split
      · rename_i hc
        have he : (pattern r (d%r.p)).testBit (v%r.p) = true := by
          cases eh : (pattern r (d%r.p)).testBit (v%r.p) with
          | true => rfl
          | false => exact (h (split_of_pair d v r hr ha eh)).elim
        have hh := stripe_keeps hr.1.pos hc.2 (hv.trans_lt hc.1) he
        exact ih ht _ (by simp only [Nat.testBit_and,hb,hh,Bool.true_and])
      · exact ih ht _ hb

private abbrev leaf_sound {N n : ℕ} (hn : 0 < n) (hnN : n < N)
    (hr : ∀ r ∈ rows, Valid r) {d : ℕ} (hd : 0 < d) (hdn : d ∣ n)
    (hc : leaf N d = true) : SplitBelow132 n := by
  obtain ⟨v,rfl⟩ := hdn
  let V := (N-1)/d
  have hv0 : 0 < v := by by_contra! hz; simp [show v=0 by omega] at hn
  have hv : v ≤ V := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
  obtain ⟨_,hzero⟩ := Bool.and_eq_true_iff.mp hc
  have hZ : sieve d V rows (((1 <<< V)-1) <<< 1) = 0 := of_decide_eq_true hzero
  by_contra h
  have hb : (((1 <<< V)-1) <<< 1).testBit v = true := by
    rw [show (1 <<< V : ℕ) = 2^V by simp [Nat.shiftLeft_eq]]
    simp [Nat.testBit_shiftLeft,show 1≤v by omega,show v-1<V by omega]
  have he := sieve_keeps hv h rows hr _ hb
  simp [hZ] at he

end A004432FactorSieve

namespace A004432FactorSieve

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev masks_checked : rows.all (fun r => decide (Valid r)) = true := by
  decide +kernel

end A004432FactorSieve

namespace A004432FactorSieve

open Finset

private theorem split_of_certificate {N n r : ℕ} (hn : 0 < n) (hu : n < N)
    (hc : r + 1 ≤ (n.primeFactors.erase 2).card)
    (hf : ∀ p ∈ n.primeFactors.erase 2, p % 8 = 1 ∨ p % 8 = 3)
    (certificate : tree N true (leaf N) r 0 1 = true) : SplitBelow132 n := by
  let factors := n.primeFactors.erase 2
  have hprod : 1 * (∏ p ∈ factors, p) ∣ n := by
    rw [one_mul]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)).trans
      n.prod_primeFactors_dvd
  exact tree_sound hn hu true (leaf N)
    (fun _ hd hdn hleaf => leaf_sound hn hu (fun row hrow =>
      of_decide_eq_true (List.all_eq_true.mp masks_checked row hrow)) hd hdn hleaf)
    r 0 1 factors (by decide) hc (fun _ _ => Nat.zero_le _)
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), hf p hp⟩)
    hprod certificate

end A004432FactorSieve

namespace A004432FactorSieve

abbrev all_cons_of_child {N r d : Nat} {f : Bool} (p : Nat) {ps : List Nat}
    (ht : ps.all (branch N f r d) = true) (hp : 0 < d*p := by decide)
    (h : tree N f (leaf N) r (p+1) (d*p) = true := by decide +kernel) :
    (p::ps).all (branch N f r d) = true :=
  all_cons_of_records (branch_of_record N f r d p (p+1) (d*p) rfl rfl hp h) ht

def Children_1_0_1_18_561 : List Nat := [19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 289, 307, 313, 323, 331, 337, 347, 353, 361, 379, 401, 409, 419, 433, 443, 449, 457, 467, 491, 499, 521, 523, 529, 547, 563, 569, 571, 577, 587, 593, 601, 617, 619, 641, 643, 659, 667, 673, 683, 691, 697, 713, 731, 739, 761, 769, 779, 787, 809, 811, 817, 827, 841, 851, 857, 859, 881, 883, 899, 907, 929, 937, 947, 953, 961, 971, 977, 1003, 1009, 1019, 1033, 1049, 1051, 1073, 1081, 1091, 1097, 1121, 1123, 1129, 1139, 1147, 1153, 1163, 1171, 1187, 1193, 1201, 1217, 1219, 1241, 1249, 1259, 1273, 1283, 1289, 1291, 1297, 1307, 1321, 1361, 1363, 1369, 1387, 1403, 1409, 1411, 1427, 1433, 1451, 1457, 1459, 1481, 1483, 1489, 1499, 1513, 1523, 1531, 1537, 1553, 1571, 1577, 1579, 1601, 1609, 1619, 1627, 1633, 1643, 1649, 1657, 1667, 1681, 1691, 1697, 1699, 1721, 1723, 1739, 1747, 1753, 1763, 1769, 1777, 1787, 1801, 1811, 1817, 1819, 1843, 1849, 1867, 1873, 1889, 1891, 1907, 1913, 1921, 1931, 1961, 1979, 1987, 1993, 2003, 2011, 2017, 2027, 2033, 2059, 2081, 2083, 2089, 2099, 2113, 2129, 2131, 2137, 2147, 2153, 2161, 2179, 2201, 2203, 2209, 2227, 2243, 2251, 2257, 2267, 2273, 2281, 2291, 2297, 2323, 2329, 2339, 2347, 2363, 2369, 2371, 2377, 2393, 2411, 2417, 2419, 2441, 2449, 2459, 2467, 2473, 2489, 2491, 2507, 2521, 2531, 2537, 2539, 2579, 2593, 2603, 2609, 2617, 2627, 2633, 2641, 2657, 2659, 2683, 2689, 2699, 2707, 2713, 2729, 2731, 2747, 2753]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_18_561 : tree 4294967296 true (leaf 4294967296) 1 18 561 = true := by
  exact tree_of_records 4294967296 true 0 1 18 561 Children_1_0_1_18_561
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 19
      (all_cons_of_child 41
      (all_cons_of_child 43
      (all_cons_of_child 59
      (all_cons_of_child 67
      (all_cons_of_child 73
      (all_cons_of_child 83
      (all_cons_of_child 89
      (all_cons_of_child 97
      (all_cons_of_child 107
      (all_cons_of_child 113
      (all_cons_of_child 131
      (all_cons_of_child 137
      (all_cons_of_child 139
      (all_cons_of_child 163
      (all_cons_of_child 179
      (all_cons_of_child 193
      (all_cons_of_child 211
      (all_cons_of_child 227
      (all_cons_of_child 233
      (all_cons_of_child 241
      (all_cons_of_child 251
      (all_cons_of_child 257
      (all_cons_of_child 281
      (all_cons_of_child 283
      (all_cons_of_child 289
      (all_cons_of_child 307
      (all_cons_of_child 313
      (all_cons_of_child 323
      (all_cons_of_child 331
      (all_cons_of_child 337
      (all_cons_of_child 347
      (all_cons_of_child 353
      (all_cons_of_child 361
      (all_cons_of_child 379
      (all_cons_of_child 401
      (all_cons_of_child 409
      (all_cons_of_child 419
      (all_cons_of_child 433
      (all_cons_of_child 443
      (all_cons_of_child 449
      (all_cons_of_child 457
      (all_cons_of_child 467
      (all_cons_of_child 491
      (all_cons_of_child 499
      (all_cons_of_child 521
      (all_cons_of_child 523
      (all_cons_of_child 529
      (all_cons_of_child 547
      (all_cons_of_child 563
      (all_cons_of_child 569
      (all_cons_of_child 571
      (all_cons_of_child 577
      (all_cons_of_child 587
      (all_cons_of_child 593
      (all_cons_of_child 601
      (all_cons_of_child 617
      (all_cons_of_child 619
      (all_cons_of_child 641
      (all_cons_of_child 643
      (all_cons_of_child 659
      (all_cons_of_child 667
      (all_cons_of_child 673
      (all_cons_of_child 683
      (all_cons_of_child 691
      (all_cons_of_child 697
      (all_cons_of_child 713
      (all_cons_of_child 731
      (all_cons_of_child 739
      (all_cons_of_child 761
      (all_cons_of_child 769
      (all_cons_of_child 779
      (all_cons_of_child 787
      (all_cons_of_child 809
      (all_cons_of_child 811
      (all_cons_of_child 817
      (all_cons_of_child 827
      (all_cons_of_child 841
      (all_cons_of_child 851
      (all_cons_of_child 857
      (all_cons_of_child 859
      (all_cons_of_child 881
      (all_cons_of_child 883
      (all_cons_of_child 899
      (all_cons_of_child 907
      (all_cons_of_child 929
      (all_cons_of_child 937
      (all_cons_of_child 947
      (all_cons_of_child 953
      (all_cons_of_child 961
      (all_cons_of_child 971
      (all_cons_of_child 977
      (all_cons_of_child 1003
      (all_cons_of_child 1009
      (all_cons_of_child 1019
      (all_cons_of_child 1033
      (all_cons_of_child 1049
      (all_cons_of_child 1051
      (all_cons_of_child 1073
      (all_cons_of_child 1081
      (all_cons_of_child 1091
      (all_cons_of_child 1097
      (all_cons_of_child 1121
      (all_cons_of_child 1123
      (all_cons_of_child 1129
      (all_cons_of_child 1139
      (all_cons_of_child 1147
      (all_cons_of_child 1153
      (all_cons_of_child 1163
      (all_cons_of_child 1171
      (all_cons_of_child 1187
      (all_cons_of_child 1193
      (all_cons_of_child 1201
      (all_cons_of_child 1217
      (all_cons_of_child 1219
      (all_cons_of_child 1241
      (all_cons_of_child 1249
      (all_cons_of_child 1259
      (all_cons_of_child 1273
      (all_cons_of_child 1283
      (all_cons_of_child 1289
      (all_cons_of_child 1291
      (all_cons_of_child 1297
      (all_cons_of_child 1307
      (all_cons_of_child 1321
      (all_cons_of_child 1361
      (all_cons_of_child 1363
      (all_cons_of_child 1369
      (all_cons_of_child 1387
      (all_cons_of_child 1403
      (all_cons_of_child 1409
      (all_cons_of_child 1411
      (all_cons_of_child 1427
      (all_cons_of_child 1433
      (all_cons_of_child 1451
      (all_cons_of_child 1457
      (all_cons_of_child 1459
      (all_cons_of_child 1481
      (all_cons_of_child 1483
      (all_cons_of_child 1489
      (all_cons_of_child 1499
      (all_cons_of_child 1513
      (all_cons_of_child 1523
      (all_cons_of_child 1531
      (all_cons_of_child 1537
      (all_cons_of_child 1553
      (all_cons_of_child 1571
      (all_cons_of_child 1577
      (all_cons_of_child 1579
      (all_cons_of_child 1601
      (all_cons_of_child 1609
      (all_cons_of_child 1619
      (all_cons_of_child 1627
      (all_cons_of_child 1633
      (all_cons_of_child 1643
      (all_cons_of_child 1649
      (all_cons_of_child 1657
      (all_cons_of_child 1667
      (all_cons_of_child 1681
      (all_cons_of_child 1691
      (all_cons_of_child 1697
      (all_cons_of_child 1699
      (all_cons_of_child 1721
      (all_cons_of_child 1723
      (all_cons_of_child 1739
      (all_cons_of_child 1747
      (all_cons_of_child 1753
      (all_cons_of_child 1763
      (all_cons_of_child 1769
      (all_cons_of_child 1777
      (all_cons_of_child 1787
      (all_cons_of_child 1801
      (all_cons_of_child 1811
      (all_cons_of_child 1817
      (all_cons_of_child 1819
      (all_cons_of_child 1843
      (all_cons_of_child 1849
      (all_cons_of_child 1867
      (all_cons_of_child 1873
      (all_cons_of_child 1889
      (all_cons_of_child 1891
      (all_cons_of_child 1907
      (all_cons_of_child 1913
      (all_cons_of_child 1921
      (all_cons_of_child 1931
      (all_cons_of_child 1961
      (all_cons_of_child 1979
      (all_cons_of_child 1987
      (all_cons_of_child 1993
      (all_cons_of_child 2003
      (all_cons_of_child 2011
      (all_cons_of_child 2017
      (all_cons_of_child 2027
      (all_cons_of_child 2033
      (all_cons_of_child 2059
      (all_cons_of_child 2081
      (all_cons_of_child 2083
      (all_cons_of_child 2089
      (all_cons_of_child 2099
      (all_cons_of_child 2113
      (all_cons_of_child 2129
      (all_cons_of_child 2131
      (all_cons_of_child 2137
      (all_cons_of_child 2147
      (all_cons_of_child 2153
      (all_cons_of_child 2161
      (all_cons_of_child 2179
      (all_cons_of_child 2201
      (all_cons_of_child 2203
      (all_cons_of_child 2209
      (all_cons_of_child 2227
      (all_cons_of_child 2243
      (all_cons_of_child 2251
      (all_cons_of_child 2257
      (all_cons_of_child 2267
      (all_cons_of_child 2273
      (all_cons_of_child 2281
      (all_cons_of_child 2291
      (all_cons_of_child 2297
      (all_cons_of_child 2323
      (all_cons_of_child 2329
      (all_cons_of_child 2339
      (all_cons_of_child 2347
      (all_cons_of_child 2363
      (all_cons_of_child 2369
      (all_cons_of_child 2371
      (all_cons_of_child 2377
      (all_cons_of_child 2393
      (all_cons_of_child 2411
      (all_cons_of_child 2417
      (all_cons_of_child 2419
      (all_cons_of_child 2441
      (all_cons_of_child 2449
      (all_cons_of_child 2459
      (all_cons_of_child 2467
      (all_cons_of_child 2473
      (all_cons_of_child 2489
      (all_cons_of_child 2491
      (all_cons_of_child 2507
      (all_cons_of_child 2521
      (all_cons_of_child 2531
      (all_cons_of_child 2537
      (all_cons_of_child 2539
      (all_cons_of_child 2579
      (all_cons_of_child 2593
      (all_cons_of_child 2603
      (all_cons_of_child 2609
      (all_cons_of_child 2617
      (all_cons_of_child 2627
      (all_cons_of_child 2633
      (all_cons_of_child 2641
      (all_cons_of_child 2657
      (all_cons_of_child 2659
      (all_cons_of_child 2683
      (all_cons_of_child 2689
      (all_cons_of_child 2699
      (all_cons_of_child 2707
      (all_cons_of_child 2713
      (all_cons_of_child 2729
      (all_cons_of_child 2731
      (all_cons_of_child 2747
      (all_cons_of_child 2753
      rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def Children_1_0_1_20_627 : List Nat := [41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 289, 307, 313, 323, 331, 337, 347, 353, 361, 379, 401, 409, 419, 433, 443, 449, 457, 467, 491, 499, 521, 523, 529, 547, 563, 569, 571, 577, 587, 593, 601, 617, 619, 641, 643, 659, 667, 673, 683, 691, 697, 713, 731, 739, 761, 769, 779, 787, 809, 811, 817, 827, 841, 851, 857, 859, 881, 883, 899, 907, 929, 937, 947, 953, 961, 971, 977, 1003, 1009, 1019, 1033, 1049, 1051, 1073, 1081, 1091, 1097, 1121, 1123, 1129, 1139, 1147, 1153, 1163, 1171, 1187, 1193, 1201, 1217, 1219, 1241, 1249, 1259, 1273, 1283, 1289, 1291, 1297, 1307, 1321, 1361, 1363, 1369, 1387, 1403, 1409, 1411, 1427, 1433, 1451, 1457, 1459, 1481, 1483, 1489, 1499, 1513, 1523, 1531, 1537, 1553, 1571, 1577, 1579, 1601, 1609, 1619, 1627, 1633, 1643, 1649, 1657, 1667, 1681, 1691, 1697, 1699, 1721, 1723, 1739, 1747, 1753, 1763, 1769, 1777, 1787, 1801, 1811, 1817, 1819, 1843, 1849, 1867, 1873, 1889, 1891, 1907, 1913, 1921, 1931, 1961, 1979, 1987, 1993, 2003, 2011, 2017, 2027, 2033, 2059, 2081, 2083, 2089, 2099, 2113, 2129, 2131, 2137, 2147, 2153, 2161, 2179, 2201, 2203, 2209, 2227, 2243, 2251, 2257, 2267, 2273, 2281, 2291, 2297, 2323, 2329, 2339, 2347, 2363, 2369, 2371, 2377, 2393, 2411, 2417, 2419, 2441, 2449, 2459, 2467, 2473, 2489, 2491, 2507, 2521, 2531, 2537, 2539, 2579, 2593, 2603, 2609, 2617]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_1_20_627 : tree 4294967296 true (leaf 4294967296) 1 20 627 = true := by
  exact tree_of_records 4294967296 true 0 1 20 627 Children_1_0_1_20_627
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 41
      (all_cons_of_child 43
      (all_cons_of_child 59
      (all_cons_of_child 67
      (all_cons_of_child 73
      (all_cons_of_child 83
      (all_cons_of_child 89
      (all_cons_of_child 97
      (all_cons_of_child 107
      (all_cons_of_child 113
      (all_cons_of_child 131
      (all_cons_of_child 137
      (all_cons_of_child 139
      (all_cons_of_child 163
      (all_cons_of_child 179
      (all_cons_of_child 193
      (all_cons_of_child 211
      (all_cons_of_child 227
      (all_cons_of_child 233
      (all_cons_of_child 241
      (all_cons_of_child 251
      (all_cons_of_child 257
      (all_cons_of_child 281
      (all_cons_of_child 283
      (all_cons_of_child 289
      (all_cons_of_child 307
      (all_cons_of_child 313
      (all_cons_of_child 323
      (all_cons_of_child 331
      (all_cons_of_child 337
      (all_cons_of_child 347
      (all_cons_of_child 353
      (all_cons_of_child 361
      (all_cons_of_child 379
      (all_cons_of_child 401
      (all_cons_of_child 409
      (all_cons_of_child 419
      (all_cons_of_child 433
      (all_cons_of_child 443
      (all_cons_of_child 449
      (all_cons_of_child 457
      (all_cons_of_child 467
      (all_cons_of_child 491
      (all_cons_of_child 499
      (all_cons_of_child 521
      (all_cons_of_child 523
      (all_cons_of_child 529
      (all_cons_of_child 547
      (all_cons_of_child 563
      (all_cons_of_child 569
      (all_cons_of_child 571
      (all_cons_of_child 577
      (all_cons_of_child 587
      (all_cons_of_child 593
      (all_cons_of_child 601
      (all_cons_of_child 617
      (all_cons_of_child 619
      (all_cons_of_child 641
      (all_cons_of_child 643
      (all_cons_of_child 659
      (all_cons_of_child 667
      (all_cons_of_child 673
      (all_cons_of_child 683
      (all_cons_of_child 691
      (all_cons_of_child 697
      (all_cons_of_child 713
      (all_cons_of_child 731
      (all_cons_of_child 739
      (all_cons_of_child 761
      (all_cons_of_child 769
      (all_cons_of_child 779
      (all_cons_of_child 787
      (all_cons_of_child 809
      (all_cons_of_child 811
      (all_cons_of_child 817
      (all_cons_of_child 827
      (all_cons_of_child 841
      (all_cons_of_child 851
      (all_cons_of_child 857
      (all_cons_of_child 859
      (all_cons_of_child 881
      (all_cons_of_child 883
      (all_cons_of_child 899
      (all_cons_of_child 907
      (all_cons_of_child 929
      (all_cons_of_child 937
      (all_cons_of_child 947
      (all_cons_of_child 953
      (all_cons_of_child 961
      (all_cons_of_child 971
      (all_cons_of_child 977
      (all_cons_of_child 1003
      (all_cons_of_child 1009
      (all_cons_of_child 1019
      (all_cons_of_child 1033
      (all_cons_of_child 1049
      (all_cons_of_child 1051
      (all_cons_of_child 1073
      (all_cons_of_child 1081
      (all_cons_of_child 1091
      (all_cons_of_child 1097
      (all_cons_of_child 1121
      (all_cons_of_child 1123
      (all_cons_of_child 1129
      (all_cons_of_child 1139
      (all_cons_of_child 1147
      (all_cons_of_child 1153
      (all_cons_of_child 1163
      (all_cons_of_child 1171
      (all_cons_of_child 1187
      (all_cons_of_child 1193
      (all_cons_of_child 1201
      (all_cons_of_child 1217
      (all_cons_of_child 1219
      (all_cons_of_child 1241
      (all_cons_of_child 1249
      (all_cons_of_child 1259
      (all_cons_of_child 1273
      (all_cons_of_child 1283
      (all_cons_of_child 1289
      (all_cons_of_child 1291
      (all_cons_of_child 1297
      (all_cons_of_child 1307
      (all_cons_of_child 1321
      (all_cons_of_child 1361
      (all_cons_of_child 1363
      (all_cons_of_child 1369
      (all_cons_of_child 1387
      (all_cons_of_child 1403
      (all_cons_of_child 1409
      (all_cons_of_child 1411
      (all_cons_of_child 1427
      (all_cons_of_child 1433
      (all_cons_of_child 1451
      (all_cons_of_child 1457
      (all_cons_of_child 1459
      (all_cons_of_child 1481
      (all_cons_of_child 1483
      (all_cons_of_child 1489
      (all_cons_of_child 1499
      (all_cons_of_child 1513
      (all_cons_of_child 1523
      (all_cons_of_child 1531
      (all_cons_of_child 1537
      (all_cons_of_child 1553
      (all_cons_of_child 1571
      (all_cons_of_child 1577
      (all_cons_of_child 1579
      (all_cons_of_child 1601
      (all_cons_of_child 1609
      (all_cons_of_child 1619
      (all_cons_of_child 1627
      (all_cons_of_child 1633
      (all_cons_of_child 1643
      (all_cons_of_child 1649
      (all_cons_of_child 1657
      (all_cons_of_child 1667
      (all_cons_of_child 1681
      (all_cons_of_child 1691
      (all_cons_of_child 1697
      (all_cons_of_child 1699
      (all_cons_of_child 1721
      (all_cons_of_child 1723
      (all_cons_of_child 1739
      (all_cons_of_child 1747
      (all_cons_of_child 1753
      (all_cons_of_child 1763
      (all_cons_of_child 1769
      (all_cons_of_child 1777
      (all_cons_of_child 1787
      (all_cons_of_child 1801
      (all_cons_of_child 1811
      (all_cons_of_child 1817
      (all_cons_of_child 1819
      (all_cons_of_child 1843
      (all_cons_of_child 1849
      (all_cons_of_child 1867
      (all_cons_of_child 1873
      (all_cons_of_child 1889
      (all_cons_of_child 1891
      (all_cons_of_child 1907
      (all_cons_of_child 1913
      (all_cons_of_child 1921
      (all_cons_of_child 1931
      (all_cons_of_child 1961
      (all_cons_of_child 1979
      (all_cons_of_child 1987
      (all_cons_of_child 1993
      (all_cons_of_child 2003
      (all_cons_of_child 2011
      (all_cons_of_child 2017
      (all_cons_of_child 2027
      (all_cons_of_child 2033
      (all_cons_of_child 2059
      (all_cons_of_child 2081
      (all_cons_of_child 2083
      (all_cons_of_child 2089
      (all_cons_of_child 2099
      (all_cons_of_child 2113
      (all_cons_of_child 2129
      (all_cons_of_child 2131
      (all_cons_of_child 2137
      (all_cons_of_child 2147
      (all_cons_of_child 2153
      (all_cons_of_child 2161
      (all_cons_of_child 2179
      (all_cons_of_child 2201
      (all_cons_of_child 2203
      (all_cons_of_child 2209
      (all_cons_of_child 2227
      (all_cons_of_child 2243
      (all_cons_of_child 2251
      (all_cons_of_child 2257
      (all_cons_of_child 2267
      (all_cons_of_child 2273
      (all_cons_of_child 2281
      (all_cons_of_child 2291
      (all_cons_of_child 2297
      (all_cons_of_child 2323
      (all_cons_of_child 2329
      (all_cons_of_child 2339
      (all_cons_of_child 2347
      (all_cons_of_child 2363
      (all_cons_of_child 2369
      (all_cons_of_child 2371
      (all_cons_of_child 2377
      (all_cons_of_child 2393
      (all_cons_of_child 2411
      (all_cons_of_child 2417
      (all_cons_of_child 2419
      (all_cons_of_child 2441
      (all_cons_of_child 2449
      (all_cons_of_child 2459
      (all_cons_of_child 2467
      (all_cons_of_child 2473
      (all_cons_of_child 2489
      (all_cons_of_child 2491
      (all_cons_of_child 2507
      (all_cons_of_child 2521
      (all_cons_of_child 2531
      (all_cons_of_child 2537
      (all_cons_of_child 2539
      (all_cons_of_child 2579
      (all_cons_of_child 2593
      (all_cons_of_child 2603
      (all_cons_of_child 2609
      (all_cons_of_child 2617
      rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def Children_1_0_2_12_33 : List Nat := [17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 289, 307, 313, 323, 331, 337, 347, 353, 361, 379, 401, 409, 419, 433, 443, 449, 457, 467, 491, 499]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_12_33 : tree 4294967296 true (leaf 4294967296) 2 12 33 = true := by
  exact tree_of_records 4294967296 true 1 2 12 33 Children_1_0_2_12_33
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 17 (h := TreeCert_1_0_1_18_561)
      (all_cons_of_child 19 (h := TreeCert_1_0_1_20_627)
      (all_cons_of_child 41
      (all_cons_of_child 43
      (all_cons_of_child 59
      (all_cons_of_child 67
      (all_cons_of_child 73
      (all_cons_of_child 83
      (all_cons_of_child 89
      (all_cons_of_child 97
      (all_cons_of_child 107
      (all_cons_of_child 113
      (all_cons_of_child 131
      (all_cons_of_child 137
      (all_cons_of_child 139
      (all_cons_of_child 163
      (all_cons_of_child 179
      (all_cons_of_child 193
      (all_cons_of_child 211
      (all_cons_of_child 227
      (all_cons_of_child 233
      (all_cons_of_child 241
      (all_cons_of_child 251
      (all_cons_of_child 257
      (all_cons_of_child 281
      (all_cons_of_child 283
      (all_cons_of_child 289
      (all_cons_of_child 307
      (all_cons_of_child 313
      (all_cons_of_child 323
      (all_cons_of_child 331
      (all_cons_of_child 337
      (all_cons_of_child 347
      (all_cons_of_child 353
      (all_cons_of_child 361
      (all_cons_of_child 379
      (all_cons_of_child 401
      (all_cons_of_child 409
      (all_cons_of_child 419
      (all_cons_of_child 433
      (all_cons_of_child 443
      (all_cons_of_child 449
      (all_cons_of_child 457
      (all_cons_of_child 467
      (all_cons_of_child 491
      (all_cons_of_child 499
      rfl))))))))))))))))))))))))))))))))))))))))))))))

def Children_1_0_2_18_51 : List Nat := [19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 289, 307, 313, 323, 331, 337, 347, 353, 361, 379, 401, 409, 419, 433]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_18_51 : tree 4294967296 true (leaf 4294967296) 2 18 51 = true := by
  exact tree_of_records 4294967296 true 1 2 18 51 Children_1_0_2_18_51
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 19
      (all_cons_of_child 41
      (all_cons_of_child 43
      (all_cons_of_child 59
      (all_cons_of_child 67
      (all_cons_of_child 73
      (all_cons_of_child 83
      (all_cons_of_child 89
      (all_cons_of_child 97
      (all_cons_of_child 107
      (all_cons_of_child 113
      (all_cons_of_child 131
      (all_cons_of_child 137
      (all_cons_of_child 139
      (all_cons_of_child 163
      (all_cons_of_child 179
      (all_cons_of_child 193
      (all_cons_of_child 211
      (all_cons_of_child 227
      (all_cons_of_child 233
      (all_cons_of_child 241
      (all_cons_of_child 251
      (all_cons_of_child 257
      (all_cons_of_child 281
      (all_cons_of_child 283
      (all_cons_of_child 289
      (all_cons_of_child 307
      (all_cons_of_child 313
      (all_cons_of_child 323
      (all_cons_of_child 331
      (all_cons_of_child 337
      (all_cons_of_child 347
      (all_cons_of_child 353
      (all_cons_of_child 361
      (all_cons_of_child 379
      (all_cons_of_child 401
      (all_cons_of_child 409
      (all_cons_of_child 419
      (all_cons_of_child 433
      rfl)))))))))))))))))))))))))))))))))))))))

def Children_1_0_2_20_57 : List Nat := [41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193, 211, 227, 233, 241, 251, 257, 281, 283, 289, 307, 313, 323, 331, 337, 347, 353, 361, 379, 401, 409, 419]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_2_20_57 : tree 4294967296 true (leaf 4294967296) 2 20 57 = true := by
  exact tree_of_records 4294967296 true 1 2 20 57 Children_1_0_2_20_57
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 41
      (all_cons_of_child 43
      (all_cons_of_child 59
      (all_cons_of_child 67
      (all_cons_of_child 73
      (all_cons_of_child 83
      (all_cons_of_child 89
      (all_cons_of_child 97
      (all_cons_of_child 107
      (all_cons_of_child 113
      (all_cons_of_child 131
      (all_cons_of_child 137
      (all_cons_of_child 139
      (all_cons_of_child 163
      (all_cons_of_child 179
      (all_cons_of_child 193
      (all_cons_of_child 211
      (all_cons_of_child 227
      (all_cons_of_child 233
      (all_cons_of_child 241
      (all_cons_of_child 251
      (all_cons_of_child 257
      (all_cons_of_child 281
      (all_cons_of_child 283
      (all_cons_of_child 289
      (all_cons_of_child 307
      (all_cons_of_child 313
      (all_cons_of_child 323
      (all_cons_of_child 331
      (all_cons_of_child 337
      (all_cons_of_child 347
      (all_cons_of_child 353
      (all_cons_of_child 361
      (all_cons_of_child 379
      (all_cons_of_child 401
      (all_cons_of_child 409
      (all_cons_of_child 419
      rfl)))))))))))))))))))))))))))))))))))))

def Children_1_0_3_4_3 : List Nat := [11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137, 139, 163, 179, 193]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_3_4_3 : tree 4294967296 true (leaf 4294967296) 3 4 3 = true := by
  exact tree_of_records 4294967296 true 2 3 4 3 Children_1_0_3_4_3
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 11 (h := TreeCert_1_0_2_12_33)
      (all_cons_of_child 17 (h := TreeCert_1_0_2_18_51)
      (all_cons_of_child 19 (h := TreeCert_1_0_2_20_57)
      (all_cons_of_child 41
      (all_cons_of_child 43
      (all_cons_of_child 59
      (all_cons_of_child 67
      (all_cons_of_child 73
      (all_cons_of_child 83
      (all_cons_of_child 89
      (all_cons_of_child 97
      (all_cons_of_child 107
      (all_cons_of_child 113
      (all_cons_of_child 131
      (all_cons_of_child 137
      (all_cons_of_child 139
      (all_cons_of_child 163
      (all_cons_of_child 179
      (all_cons_of_child 193
      rfl)))))))))))))))))))

def Children_1_0_4_0_1 : List Nat := [3, 11, 17, 19, 41, 43, 59, 67, 73, 83]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_1_0_4_0_1 : tree 4294967296 true (leaf 4294967296) 4 0 1 = true := by
  exact tree_of_records 4294967296 true 3 4 0 1 Children_1_0_4_0_1
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 3 (h := TreeCert_1_0_3_4_3)
      (all_cons_of_child 11
      (all_cons_of_child 17
      (all_cons_of_child 19
      (all_cons_of_child 41
      (all_cons_of_child 43
      (all_cons_of_child 59
      (all_cons_of_child 67
      (all_cons_of_child 73
      (all_cons_of_child 83
      rfl))))))))))

private theorem certificate : tree 4294967296 true (leaf 4294967296) 4 0 1 = true := TreeCert_1_0_4_0_1

private theorem coverage : OMA.R_oeis_a004432_R2_H4_R1.H1 := by
  intro n hn hu hc hf
  exact split_of_certificate (N := 4294967296) (r := 4) hn hu hc hf certificate

end A004432FactorSieve

theorem OMA.solution : OMA.R_oeis_a004432_R2_H4_R1.H1 := A004432FactorSieve.coverage
