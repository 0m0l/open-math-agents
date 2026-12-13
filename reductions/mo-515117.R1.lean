import OMAStatements.S_mo_515117

/-!
# Four distinct prime-quadruplet members

Source: https://mathoverflow.net/questions/515117
Credit: @i-qedaudit

Theorem `finite_window` certifies the full bounded hypothesis using exact
subset sums and 512 certified primes. Above the bound it suffices to write
each normalized target as a sum of four different quadruplet starts. Theorem `finite_sieve` constructs four distinct
starts that pass any fixed divisibility sieve M as soon as k is at least 9M.
-/

namespace OMA.R_mo_515117_R1

/-- The source's bounded range, with the original six- and four-member limits. -/
def H1 : Prop := ∀ n : ℕ, 1560 < n → n ≤ 12000060 →
    (∃ s ∈ ({0, 2, 6, 8} : Finset ℕ), n % 30 = (22 + s) % 30 ∧
      (n - s) % 7 ∈ ({4, 5, 6, 0, 1} : Finset ℕ)) →
    ∃ T : Finset ℕ, T.card ≤ (if n ≤ 53370 then 6 else 4) ∧
      (∀ t ∈ T, ∃ p : ℕ, 11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧
        (p+8).Prime ∧ (t=p ∨ t=p+2 ∨ t=p+6 ∨ t=p+8)) ∧ T.sum id = n

/-- Four distinct normalized starts, with no residue restriction on the target index. -/
def H2 : Prop := ∀ k : ℕ, 400000 < k →
    ∃ T : Finset ℕ, T.card = 4 ∧
      (∀ b ∈ T, (30*b+11).Prime ∧ (30*b+13).Prime ∧
        (30*b+17).Prime ∧ (30*b+19).Prime) ∧ T.sum id = k

theorem lift_starts {k s : ℕ} (hs : s ∈ ({0,2,6,8} : Finset ℕ))
    {T : Finset ℕ} (hc : T.card = 4)
    (ht : ∀ b ∈ T, (30*b+11).Prime ∧ (30*b+13).Prime ∧
      (30*b+17).Prime ∧ (30*b+19).Prime) (hsum : T.sum id = k) :
    ∃ U : Finset ℕ, U.card = 4 ∧
      (∀ t ∈ U, ∃ p : ℕ, 11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧
        (p+8).Prime ∧ (t=p ∨ t=p+2 ∨ t=p+6 ∨ t=p+8)) ∧
      U.sum id = 30*k + 52 + s := by
  classical
  let e : Fin 4 ≃ ↥T := Fintype.equivOfCardEq (by simpa using hc.symm)
  let shift : Fin 4 → ℕ := ![0,0,s,8]
  have hoff (i : Fin 4) : shift i ∈ ({0,2,6,8} : Finset ℕ) := by
    fin_cases i <;> (simp [shift]; first | simpa using hs | done)
  have hs8 (i : Fin 4) : shift i ≤ 8 := by
    have h := hoff i
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  let f (i : Fin 4) := 30 * (e i : ℕ) + 11 + shift i
  have hdecode (i : Fin 4) : f i / 30 = (e i : ℕ) := by
    dsimp only [f]
    have := hs8 i
    omega
  have hf : Function.Injective f := by
    intro i j h
    apply e.injective
    exact Subtype.ext <| (hdecode i).symm.trans ((congrArg (· / 30) h).trans (hdecode j))
  refine ⟨Finset.univ.image f, by simp [Finset.card_image_of_injective _ hf], ?_, ?_⟩
  · intro t ht'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨h0,h2,h6,h8⟩ := ht _ (e i).property
    refine ⟨30*(e i : ℕ)+11, by omega, h0, h2, h6, h8, ?_⟩
    have h := hoff i
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    dsimp only [f]
    omega
  · have he : (∑ i : Fin 4, (e i : ℕ)) = k := by
      calc
        _ = ∑ z : ↥T, (z : ℕ) := e.sum_comp (fun z => (z : ℕ))
        _ = k := (Finset.sum_attach T id).trans hsum
    have hsh : (∑ i : Fin 4, shift i) = s+8 := by simp [Fin.sum_univ_four, shift]
    rw [Finset.sum_image (by intro a ha b hb hab; exact hf hab)]
    change (∑ i : Fin 4, (30 * (e i : ℕ) + 11 + shift i)) = _
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, he, hsh]
    simp
    omega

theorem subsetBits_sound {weight : ℕ → ℕ} {mask : ℕ} {xs : List ℕ}
    (hn : xs.Nodup) (i : ℕ) (h : (xs.foldr (fun a tail => mask &&& (tail ||| (tail <<< weight a))) 1).testBit i = true) :
    ∃ t : Finset ℕ, (∀ x ∈ t, x ∈ xs) ∧ ∑ x ∈ t, weight x = i := by
  induction xs generalizing i with
  | nil =>
    have hbit : (2 ^ 0 : ℕ).testBit i = true := by simpa [List.foldr_nil] using h
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hbit
    have hi : i = 0 := by omega
    exact ⟨∅, by simp, by simp [hi]⟩
  | cons a xs ih =>
    have ha := List.nodup_cons.mp hn
    simp only [List.foldr_cons, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h.2 with h | ⟨hle, h⟩
    · obtain ⟨t, ht, hs⟩ := ih ha.2 _ h
      exact ⟨t, fun x hx => List.mem_cons_of_mem _ (ht _ hx), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih ha.2 _ h
      have hnmem : a ∉ t := fun hat => ha.1 (ht _ hat)
      refine ⟨insert a t, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ht _ hx)
      · rw [Finset.sum_insert hnmem, hs]
        omega

theorem unpack {xs : List ℕ} (hn : xs.Nodup) {mask stride k n B : ℕ}
    (hb : ∀ x ∈ xs, x ≤ B) (hst : k * B < stride) (hnst : n < stride)
    (h : (xs.foldr (fun a tail => mask &&& (tail ||| (tail <<< (stride+a)))) 1).testBit (stride * k + n) = true) :
    ∃ t : Finset ℕ, (∀ x ∈ t, x ∈ xs) ∧ t.card = k ∧ t.sum id = n := by
  obtain ⟨t, ht, hs⟩ := subsetBits_sound hn _ h
  have he : t.card * stride + t.sum id = k * stride + n := by
    change (∑ x ∈ t, (stride + x)) = stride * k + n at hs
    rw [Finset.sum_add_distrib] at hs
    simpa [Nat.mul_comm] using hs
  have hc : t.card ≤ k := by
    by_contra! hh
    have hlt := Nat.mul_le_mul_right stride hh
    simp only [Nat.succ_mul] at hlt
    omega
  have hsmall : t.sum id < stride := calc
    t.sum id ≤ ∑ _ ∈ t, B := Finset.sum_le_sum (fun x hx => hb _ (ht _ hx))
    _ = t.card * B := by simp
    _ ≤ k * B := Nat.mul_le_mul_right _ hc
    _ < stride := hst
  have hm := congrArg (· % stride) he
  have hm' : t.sum id % stride = n % stride := by
    simpa only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod] using hm
  have hs' : t.sum id = n := by rwa [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt hnst] at hm'
  have hc' : t.card = k := by
    have e : t.card * stride = k * stride := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) e
  exact ⟨t, ht, hc', hs'⟩


lemma period_lookup {bits m span : ℕ} (hm : 0 < m)
    (he : (bits / 2 ^ m) % 2 ^ span = bits % 2 ^ span)
    (i : ℕ) (hi : i < span) : bits.testBit i = bits.testBit (i % m) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hlt : i < m
    · rw [Nat.mod_eq_of_lt hlt]
    have hj : i - m + m = i := by omega
    have hstep := congrArg (fun v : ℕ => v.testBit (i - m)) he
    have his : i - m < span := by omega
    change ((bits / 2 ^ m) % 2 ^ span).testBit (i - m) = _ at hstep
    simp only [Nat.testBit_mod_two_pow, decide_eq_true his, Bool.true_and] at hstep
    have hh : bits.testBit i = bits.testBit (i - m) := by
      calc bits.testBit i = bits.testBit ((i - m) + m) := congrArg _ hj.symm
           _ = _ := (Nat.testBit_add _ _ _).trans hstep
    have hmod : (i - m) % m = i % m := by conv_rhs => rw [← hj, Nat.add_mod_right]
    exact hh.trans ((ih (i - m) (by omega) his).trans (congrArg _ hmod))

theorem full_interval {v lo hi n : ℕ} (hl : lo ≤ n) (hh : n ≤ hi)
    (h : (v >>> lo) % 2^(hi+1-lo) = 2^(hi+1-lo)-1) : v.testBit n = true := by
  have hb := congrArg (fun z : ℕ => z.testBit (n-lo)) h
  have hlt : n-lo < hi+1-lo := by omega
  change ((v >>> lo) % 2^(hi+1-lo)).testBit (n-lo) = _ at hb
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hlt, Bool.true_and, show lo+(n-lo)=n by omega,
    show n-lo+lo=n by omega] using hb

theorem prime_of_factorial {p b : ℕ} (h : 2 ≤ p) (hb : p < (b+1)^2)
    (hg : p.Coprime b.factorial) : p.Prime := by
  by_contra hh
  have hf := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hg
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hh
  have hl := Nat.pow_le_pow_left (by omega : b+1 ≤ p.minFac) 2
  omega

theorem factor_in_product {a : ℕ} {xs : List ℕ} (ha : a ∈ xs) : a ∣ xs.prod := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
/-- Exact subset-sum certificate for every admissible target through 12,000,060. -/
theorem finite_window : H1 := by
  let smallStarts : List ℕ := [11, 101, 191, 821, 1481, 1871, 2081, 3251, 3461, 5651, 9431, 13001, 15641, 15731, 16061, 18041, 18911, 19421, 21011, 22271, 25301, 31721, 34841, 43781, 51341, 55331, 62981, 67211, 69491, 72221, 77261, 79691, 81041, 82721, 88811, 97841, 99131, 101111, 109841, 116531, 119291, 122201, 135461]

  let bigBases : List ℕ := [0, 3, 6, 27, 49, 62, 69, 108, 115, 188, 314, 433, 521, 524, 535, 601, 630, 647, 700, 742, 843, 1057, 1161, 1459, 1711, 1844, 2099, 2240, 2316, 2407, 2575, 2656, 2701, 2757, 2960, 3261, 3304, 3661, 3884, 3976, 4073, 4515, 5242, 5705, 6495, 6524, 7511, 8680, 8889, 9862, 11364, 12040, 13075, 14028, 14811, 15448, 18305, 19088, 21069, 21916, 22036, 22676, 27902, 29200, 29382, 30246, 31555, 33543, 33845, 34131, 40362, 44086, 45359, 55685, 58316, 59954, 61922, 69579, 71924, 75211, 76334, 78092, 81955, 83601, 84503, 84874, 86498, 87135, 90951, 91056, 93505, 95844, 98489, 101580, 104320, 105119, 106960, 107191, 111362, 113340, 117068, 117102, 119783, 121764, 123017, 124505, 127260, 128470, 130640, 135282, 139153, 139530, 141917, 142190, 144213, 144536, 145669, 145922, 152509, 153202, 154909, 155841, 156456, 156880, 156932, 158021, 159869]

  let smallMembers : List ℕ := smallStarts.flatMap (fun p => [p,p+2,p+6,p+8])

  let goodStart (p : ℕ) : Prop :=
    11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧ (p+8).Prime

  let allStarts : List ℕ := smallStarts ++ bigBases.map (fun b => 30*b+11)
  let allMembers : List ℕ := allStarts.flatMap (fun p => [p,p+2,p+6,p+8])

  let excluded : ℕ := 1201989655160173746490489678670947896779269338812122404118069246 * ((2^(210*675)-1)/(2^210-1))

  let smallStride : ℕ := 848161
  let bigStride : ℕ := 639477
  let smallPacked : ℕ := smallMembers.foldr (fun a tail => (2^(6*smallStride+141361)-1) &&& (tail ||| (tail <<< (smallStride+a)))) 1
  let bigPacked : ℕ := bigBases.foldr (fun a tail => (2^(4*bigStride+400001)-1) &&& (tail ||| (tail <<< (bigStride+a)))) 1
  let lowFour : ℕ := excluded ||| (smallPacked >>> (2*smallStride)) ||| (smallPacked >>> (4*smallStride))
  let lowSix : ℕ := lowFour ||| (smallPacked >>> (6*smallStride))

  have middle_gcd :
      (allMembers.filter (fun p => decide (100 < p ∧ p ≤ 10000))).prod.Coprime (Nat.factorial 100) := by
    decide +kernel

  have upper_gcd :
      (allMembers.filter (fun p => decide (10000 < p))).prod.Coprime (Nat.factorial 2200) := by
    decide +kernel

  have listed_prime {p : ℕ} (hp : p ∈ allMembers) : p.Prime := by
    have ranges : ∀ q ∈ allMembers, 2 ≤ q ∧ q < 2201^2 ∧
        (q ≤ 100 → q ∈ ([11,13,17,19] : List ℕ)) := by decide +kernel
    obtain ⟨hl,hu,ht⟩ := ranges p hp
    by_cases hsmall : p ≤ 100
    · exact (show ∀ q ∈ ([11,13,17,19] : List ℕ), Nat.Prime q by decide) _ (ht hsmall)
    by_cases hmid : p ≤ 10000
    · exact prime_of_factorial (b:=100) hl (by omega) (middle_gcd.coprime_dvd_left
        (factor_in_product (List.mem_filter.mpr ⟨hp, by simp [hmid]; omega⟩)))
    · exact prime_of_factorial (b:=2200) hl hu (upper_gcd.coprime_dvd_left
        (factor_in_product (List.mem_filter.mpr ⟨hp, by simp; omega⟩)))

  have all_start_good {p : ℕ} (hp : p ∈ allStarts) : goodStart p := by
    have h11 : ∀ v ∈ allStarts, 11 ≤ v := by decide +kernel
    have block (q : ℕ) (hq : q ∈ [p,p+2,p+6,p+8]) : q.Prime :=
      listed_prime (List.mem_flatMap.mpr ⟨p,hp,hq⟩)
    exact ⟨h11 _ hp, block _ (by simp), block _ (by simp), block _ (by simp), block _ (by simp)⟩

  have small_seeds {p : ℕ} (hp : p ∈ smallStarts) : goodStart p :=
    all_start_good (List.mem_append_left _ hp)

  have big_seeds {b : ℕ} (hb : b ∈ bigBases) : goodStart (30*b+11) :=
    all_start_good (List.mem_append_right _ (List.mem_map.mpr ⟨b,hb,rfl⟩))

  have small_valid {x : ℕ} (hx : x ∈ smallMembers) :
      ∃ p : ℕ, 11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧
          (p+8).Prime ∧ (x=p ∨ x=p+2 ∨ x=p+6 ∨ x=p+8) := by
    obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨h,h0,h2,h6,h8⟩ := small_seeds hp
    exact ⟨p,h,h0,h2,h6,h8,by simpa using hx⟩


  have allowed_bit {n s : ℕ} (hn : 1560 < n) (hb : n ≤ 141360)
      (hs : s ∈ ({0,2,6,8} : Finset ℕ)) (h30 : n%30=(22+s)%30)
      (h7 : (n-s)%7 ∈ ({4,5,6,0,1} : Finset ℕ)) : excluded.testBit n = false := by
    have per : (excluded / 2^210) % 2^141361 = excluded % 2^141361 := by decide +kernel
    have table : ∀ r : Fin 210, ∀ j ∈ ([0,2,6,8] : List ℕ),
        r.val % 30 = (22+j)%30 → (r.val+14-j)%7 ∈ ({4,5,6,0,1} : Finset ℕ) →
        excluded.testBit r.val = false := by decide +kernel
    rw [period_lookup (by decide : 0 < 210) per n (by omega)]
    apply table ⟨n%210,Nat.mod_lt _ (by decide)⟩ s (by simpa using hs)
    · change n%210%30 = _
      omega
    · change (n%210+14-s)%7 ∈ _
      have e : (n%210+14-s)%7 = (n-s)%7 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> omega
      rwa [e]

  have six_mask : (lowSix >>> 1561) % 2^(53370+1-1561) = 2^(53370+1-1561)-1 := by decide +kernel

  have four_mask : (lowFour >>> 53371) % 2^(141360+1-53371) = 2^(141360+1-53371)-1 := by decide +kernel

  have normalized_mask : (bigPacked >>> (4*bigStride+4711)) % 2^(400000+1-4711) =
      2^(400000+1-4711)-1 := by decide +kernel


  have normalized_cover {k : ℕ} (hl : 4711 ≤ k) (hu : k ≤ 400000) :
      ∃ T : Finset ℕ, T.card = 4 ∧
        (∀ b ∈ T, (30*b+11).Prime ∧ (30*b+13).Prime ∧
          (30*b+17).Prime ∧ (30*b+19).Prime) ∧ T.sum id = k := by
    have he := full_interval (v:=bigPacked) (lo:=4*bigStride+4711)
      (hi:=4*bigStride+400000) (n:=4*bigStride+k) (by omega) (by omega) (by
        rw [show 4*bigStride+400000+1-(4*bigStride+4711) = 400000+1-4711 by omega]
        exact normalized_mask)
    have he' : bigPacked.testBit (bigStride*4+k) = true := by simpa only [Nat.mul_comm] using he
    obtain ⟨T,ht,hc,hv⟩ := unpack (xs:=bigBases) (by decide +kernel)
      (stride:=bigStride) (k:=4) (n:=k) (B:=159869) (by decide +kernel) (by decide)
      (by dsimp only [bigStride]; omega) he'
    refine ⟨T,hc,?_,hv⟩
    intro b hb
    exact (big_seeds (ht b hb)).2

  have small_cover {n s : ℕ} (hn : 1560 < n) (hb : n ≤ 141360)
      (hs : s ∈ ({0,2,6,8} : Finset ℕ)) (h30 : n%30=(22+s)%30)
      (h7 : (n-s)%7 ∈ ({4,5,6,0,1} : Finset ℕ)) :
      ∃ T : Finset ℕ, T.card ≤ (if n ≤ 53370 then 6 else 4) ∧
        (∀ t ∈ T, ∃ p : ℕ, 11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧
          (p+8).Prime ∧ (t=p ∨ t=p+2 ∨ t=p+6 ∨ t=p+8)) ∧ T.sum id = n := by
    have hx := allowed_bit hn hb hs h30 h7
    have select (j : ℕ) (hj : j ≤ if n ≤ 53370 then 6 else 4)
        (hbit : (smallPacked >>> (j*smallStride)).testBit n = true) :
        ∃ T : Finset ℕ, T.card ≤ (if n ≤ 53370 then 6 else 4) ∧
          (∀ t ∈ T, ∃ p : ℕ, 11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧
            (p+8).Prime ∧ (t=p ∨ t=p+2 ∨ t=p+6 ∨ t=p+8)) ∧ T.sum id = n := by
      have j6 : j ≤ 6 := by split at hj <;> omega
      have hpacked : smallPacked.testBit (smallStride*j+n) = true := by
        simpa only [Nat.testBit_shiftRight, Nat.mul_comm, Nat.add_comm] using hbit
      obtain ⟨T,ht,hc,hv⟩ := unpack (xs:=smallMembers) (by decide +kernel)
        (stride:=smallStride) (k:=j) (n:=n) (B:=141360) (by decide +kernel)
        (by dsimp only [smallStride]; omega) (by dsimp only [smallStride]; omega) hpacked
      exact ⟨T,hc.le.trans hj,fun t hm => small_valid (ht t hm),hv⟩
    by_cases hlow : n ≤ 53370
    · have h := full_interval (n:=n) (by omega) hlow six_mask
      simp only [lowSix, lowFour, Nat.testBit_or, Bool.or_eq_true, hx, Bool.false_eq_true,
        false_or] at h
      rcases h with (hh | hh) | hh
      · exact select 2 (by simp [hlow]) hh
      · exact select 4 (by simp [hlow]) hh
      · exact select 6 (by simp [hlow]) hh
    · have h := full_interval (n:=n) (by omega) hb four_mask
      simp only [lowFour, Nat.testBit_or, Bool.or_eq_true, hx, Bool.false_eq_true,
        false_or] at h
      rcases h with hh | hh
      · exact select 2 (by simp [hlow]) hh
      · exact select 4 (by simp [hlow]) hh
  intro n hn hu ha
  obtain ⟨s,hs,hr,h7⟩ := ha
  by_cases hb : n ≤ 141360
  · exact small_cover hn hb hs hr h7
  · let k := (n-(52+s))/30
    have he : 30*k+52+s = n ∧ 4711 ≤ k ∧ k ≤ 400000 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> dsimp [k] <;> omega
    obtain ⟨T,hc,ht,hv⟩ := normalized_cover he.2.1 he.2.2
    obtain ⟨U,hu',hp,hw⟩ := lift_starts hs hc ht hv
    exact ⟨U,by rw [hu']; split <;> decide,hp,hw.trans he.1⟩

/-- Every fixed finite sieve allows four distinct starts for each k ≥ 9M. -/
theorem finite_sieve (M k : ℕ) (hM : 0 < M) (hk : 9*M ≤ k) :
    ∃ a b c d : ℕ, a<b ∧ b<c ∧ c<d ∧ a+b+c+d=k ∧
      ∀ x ∈ [a,b,c,d], ∀ t ∈ ([11,13,17,19] : List ℕ), (30*x+t).Coprime M := by
  classical
  let offsets (p : ℕ) : Finset (ZMod p) := {11,13,17,19}

  let allowed (p : ℕ) [NeZero p] (k : ZMod p) : Finset (ZMod p) :=
    Finset.univ.filter (fun r => ∀ t ∈ offsets p, 30*r+t ≠ 0 ∧ 30*(k-3*r)+t ≠ 0)

  have large_count (p : ℕ) [Fact p.Prime] (hp : 7 < p) (k : ZMod p) :
      p ≤ (allowed p k).card + 8 := by
    classical
    have hn (u : ℕ) (hu : 0 < u) (hs : u < p) : (u : ZMod p) ≠ 0 :=
      fun h => (Nat.not_dvd_of_pos_of_lt hu hs) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have h2 : (2 : ZMod p) ≠ 0 := hn 2 (by decide) (by omega)
    have h3 : (3 : ZMod p) ≠ 0 := hn 3 (by decide) (by omega)
    have h5 : (5 : ZMod p) ≠ 0 := hn 5 (by decide) (by omega)
    have h30 : (30 : ZMod p) ≠ 0 := by
      convert mul_ne_zero (mul_ne_zero h2 h3) h5 using 1 <;> norm_num
    have h90 : (90 : ZMod p) ≠ 0 := by
      convert mul_ne_zero h30 h3 using 1 <;> norm_num
    let bad := (offsets p).image (fun t => -t/30) ∪
      (offsets p).image (fun t => (30*k+t)/90)
    have hinc : Finset.univ ⊆ allowed p k ∪ bad := by
      intro r _
      by_cases h : r ∈ allowed p k
      · exact Finset.mem_union_left _ h
      · refine Finset.mem_union_right _ ?_
        simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and] at h
        push Not at h
        obtain ⟨t,ht,h⟩ := h
        by_cases e : 30*r+t = 0
        · apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨t,ht,?_⟩
          apply (div_eq_iff h30).mpr
          linear_combination -e
        · apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨t,ht,?_⟩
          apply (div_eq_iff h90).mpr
          linear_combination h e
    have hoc : (offsets p).card ≤ 4 := by
      unfold offsets
      calc
        _ ≤ ((({13,17,19} : Finset (ZMod p)).card)+1) := Finset.card_insert_le _ _
        _ ≤ ((({17,19} : Finset (ZMod p)).card)+1)+1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ((({19} : Finset (ZMod p)).card)+1)+1+1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    have hbad : bad.card ≤ 8 := calc
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (offsets p).card+(offsets p).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 8 := by omega
    have hcard := (Finset.card_le_card hinc).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ, ZMod.card] at hcard
    omega

  have local_exists (p : ℕ) [hp : Fact p.Prime] (k : ZMod p) :
      (allowed p k).Nonempty := by
    by_cases hl : 7 < p
    · exact Finset.card_pos.mp (by
        have h := large_count p hl k
        have h9 : 8 < p := by
          by_contra! hc
          have h8 : p = 8 := by omega
          have hp' := hp.out
          rw [h8] at hp'
          exact (by decide : ¬ Nat.Prime 8) hp'
        omega)
    · have cases : p=2 ∨ p=3 ∨ p=5 ∨ p=7 :=
        (show ∀ v : Fin 8, Nat.Prime v.val → v.val=2 ∨ v.val=3 ∨ v.val=5 ∨ v.val=7 by decide)
          ⟨p,by omega⟩ hp.out
      rcases cases with rfl | rfl | rfl | rfl
      · exact (show ∀ j : ZMod 2, (allowed 2 j).Nonempty by decide +kernel) k
      · exact (show ∀ j : ZMod 3, (allowed 3 j).Nonempty by decide +kernel) k
      · exact (show ∀ j : ZMod 5, (allowed 5 j).Nonempty by decide +kernel) k
      · exact (show ∀ j : ZMod 7, (allowed 7 j).Nonempty by decide +kernel) k
  have chooseR (p : ℕ) : ∃ r : ℕ, p.Prime →
      ∀ t ∈ ([11,13,17,19] : List ℕ),
        30*(r : ZMod p)+(t : ZMod p) ≠ 0 ∧
        30*((k : ZMod p)-3*(r : ZMod p))+(t : ZMod p) ≠ 0 := by
    by_cases hp : p.Prime
    · let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨r,hr⟩ := local_exists p (k : ZMod p)
      refine ⟨r.val, fun _ t ht => ?_⟩
      have hm : (t : ZMod p) ∈ offsets p := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> simp [offsets]
      simpa only [ZMod.natCast_zmod_val] using (Finset.mem_filter.mp hr).2 _ hm
    · exact ⟨0, fun h => (hp h).elim⟩
  choose g hg using chooseR
  let sol := Nat.chineseRemainderOfFinset g id M.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp q hq hne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  let a := sol.val % M
  let d := k-(3*a+3*M)
  have ha : a<M := Nat.mod_lt _ hM
  have hd : d+(3*a+3*M)=k := by dsimp [d]; omega
  refine ⟨a,a+M,a+2*M,d,by omega,by omega,by omega,by omega,?_⟩
  intro x hx t ht
  by_contra hn
  obtain ⟨p,hp,hpx,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hmem := (Nat.mem_primeFactors.mpr ⟨hp,hpm,hM.ne'⟩)
  have hm : (M: ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpm
  have hres : (a : ZMod p) = (g p : ZMod p) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    exact ((Nat.mod_modEq sol.val M).of_dvd hpm).trans (sol.property _ hmem)
  have he := congrArg (fun v : ℕ => (v : ZMod p)) hd
  push_cast at he
  rw [hm,hres] at he
  have hed : (d : ZMod p) = (k : ZMod p)-3*(g p : ZMod p) := by linear_combination he
  have prohibited := (ZMod.natCast_eq_zero_iff _ _).mpr hpx
  push_cast at prohibited
  obtain ⟨h1,h2⟩ := hg p hp t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact h1 (by simpa only [hres] using prohibited)
  · exact h1 (by simpa [Nat.cast_add, hm, hres] using prohibited)
  · exact h1 (by simpa [Nat.cast_add, Nat.cast_mul, hm, hres] using prohibited)
  · exact h2 (by simpa only [hed] using prohibited)

theorem main : H1 → H2 → type_of% @OMA.S_mo_515117.main := by
  intro small tail Q hQ A hA
  have solve (n : ℕ) (hn : 1560 < n) (ha : A n) :
      ∃ T : Finset ℕ, T.card ≤ (if n ≤ 53370 then 6 else 4) ∧
        (∀ t ∈ T, Q t) ∧ T.sum id = n := by
    have h := (hA n).mp ha
    obtain ⟨s, hs, hr, h7⟩ : ∃ s ∈ ({0,2,6,8} : Finset ℕ), n % 30 = (22+s)%30 ∧
        (n-s)%7 ∈ ({4,5,6,0,1} : Finset ℕ) := by
      rcases h with ⟨h,t⟩ | ⟨h,t⟩ | ⟨h,t⟩ | ⟨h,t⟩
      · exact ⟨0, by decide, h, by simpa using t⟩
      · exact ⟨2, by decide, h, t⟩
      · exact ⟨6, by decide, h, t⟩
      · exact ⟨8, by decide, h, t⟩
    by_cases hb : n ≤ 12000060
    · obtain ⟨T,hc,ht,hv⟩ := small n hn hb ⟨s,hs,hr,h7⟩
      exact ⟨T,hc,fun t hm => (hQ t).mpr (ht _ hm),hv⟩
    · let k := (n-(52+s))/30
      have he : 30*k+52+s = n ∧ 400000 < k := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> dsimp [k] <;> omega
      obtain ⟨T,hc,ht,hv⟩ := tail k he.2
      obtain ⟨U,hu,hp,hw⟩ := lift_starts hs hc ht hv
      refine ⟨U, by rw [hu]; split <;> decide, fun t hm => (hQ t).mpr (hp _ hm), hw.trans he.1⟩
  constructor
  · intro n hn ha
    obtain ⟨T,hc,ht,hv⟩ := solve n hn ha
    exact ⟨T, by split at hc <;> omega, ht, hv⟩
  · intro n hn ha
    obtain ⟨T,hc,ht,hv⟩ := solve n (by omega) ha
    exact ⟨T, by simpa [if_neg (by omega : ¬ n ≤ 53370)] using hc, ht, hv⟩

end OMA.R_mo_515117_R1

