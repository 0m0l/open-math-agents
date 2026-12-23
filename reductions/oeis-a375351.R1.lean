import OMAStatements.S_oeis_a375351

/-!
# A finite search at each fixed support size for A375351

For a remaining rational target x > 1 and r remaining factors, the least prime p
in any representation satisfies p + 4 ≤ 2r/(1-1/x). Indeed, the deficit of a
product of reciprocals from 1 is at most the sum of their individual deficits.
The search therefore tries finitely many possible next primes, in increasing
order. Its correctness below applies to arbitrary positive rational targets.

The finite cases through 74 use the [OEIS table](https://oeis.org/A375351/b375351.txt).
The certificate for 75 appears in [MathOverflow 476951](https://mathoverflow.net/q/476951).
The certificates for 76 through 112 give upper bounds on the least witnesses.
To find a final pair q,t for a residual fraction A/B, write g=A-B. Clearing
denominators gives (g(q+2)-2B)(g(t+2)-2B)=4AB. The table is checked below
directly against the original rational products.
-/

namespace OMA.R_oeis_a375351_R1

open Finset

private theorem productGap (lo : ℕ) (s : Finset ℕ) (flo : ∀ p ∈ s, lo ≤ p) :
    ((lo : ℚ) + 4) * (1 - (∏ p ∈ s, (((p : ℚ)+4)/(p+2)))⁻¹) ≤ 2*s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have h := ih (fun q hq => flo q (mem_insert_of_mem hq))
    have hlo : (lo : ℚ) ≤ p := by exact_mod_cast flo p (mem_insert_self _ _)
    have h0 : 0 ≤ ((p : ℚ)+2)/(p+4) := by positivity
    have h1 : ((p : ℚ)+2)/(p+4) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h2 : ((lo : ℚ)+4) * (1-((p:ℚ)+2)/(p+4)) ≤ 2 := by
      field_simp
      linarith
    rw [prod_insert hp, card_insert_of_notMem hp, mul_inv, inv_div]
    push_cast
    calc
      _ = ((lo:ℚ)+4)*(1-((p:ℚ)+2)/(p+4)) +
          (((p:ℚ)+2)/(p+4))*(((lo:ℚ)+4)*(1-(∏ q ∈ s, (((q:ℚ)+4)/(q+2)))⁻¹)) := by ring
      _ ≤ 2 + (((p:ℚ)+2)/(p+4))*(2*s.card) := add_le_add h2 (mul_le_mul_of_nonneg_left h h0)
      _ ≤ 2 + 1*(2*s.card) := by gcongr
      _ = _ := by ring

/-- Every fixed-size rational factor search is finite, and finds precisely its representations. -/
theorem search_iff (scan : ℕ → ℕ → ℚ → Bool)
    (zero : ∀ lo x, scan 0 lo x = decide (x=1))
    (step : ∀ r lo x, scan (r+1) lo x =
      ((List.range (⌈2*(r+1 : ℚ)/(1-x⁻¹)⌉₊+1)).any fun p =>
        decide (1<x ∧ lo≤p ∧ p.Prime) && scan r (p+1) (x/(((p:ℚ)+4)/(p+2)))))
    (r lo : ℕ) (x : ℚ) :
    scan r lo x = true ↔ ∃ s : Finset ℕ, s.card = r ∧
      (∀ p ∈ s, lo ≤ p ∧ p.Prime) ∧ (∏ p ∈ s, (((p:ℚ)+4)/(p+2))) = x := by
  let w (p : ℕ) : ℚ := ((p:ℚ)+4)/(p+2)
  have hw (p : ℕ) : 1 < w p := (one_lt_div (by positivity)).2 (by linarith)
  induction r generalizing lo x with
  | zero =>
    rw [zero, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨∅, by simp⟩
    · rintro ⟨s,hs,-,hx⟩
      rw [card_eq_zero.mp hs,prod_empty] at hx
      exact hx.symm
  | succ r ih =>
    rw [step]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨p,-,⟨-,hlo,hp⟩,h⟩
      obtain ⟨s,hc,hs,hx⟩ := (ih _ _).mp h
      have hnot : p ∉ s := fun hmem => by have := (hs _ hmem).1; omega
      refine ⟨insert p s, by simp [hnot,hc], ?_, ?_⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact ⟨hlo,hp⟩
        · obtain ⟨hlo',hq'⟩ := hs q hq
          exact ⟨by omega,hq'⟩
      · rw [prod_insert hnot,hx]
        change w p * (x / w p) = x
        field_simp [ne_of_gt (lt_trans zero_lt_one (hw p))]
    · rintro ⟨s,hc,hs,hx⟩
      have hne : s.Nonempty := card_pos.mp (by omega)
      let p := s.min' hne
      have hp : p ∈ s := min'_mem _ _
      let t := s.erase p
      have ht : insert p t = s := insert_erase hp
      have hn : p ∉ t := notMem_erase _ _
      have hct : t.card = r := by
        dsimp [t]; rw [card_erase_of_mem hp, hc]; omega
      have hpmin (q) (hq : q ∈ s) : p ≤ q := min'_le _ _ hq
      have prodGe : (1:ℚ) ≤ ∏ q ∈ t, w q := one_le_prod fun q _ => (hw q).le
      have he : w p * (∏ q ∈ t, w q) = x := by
        rw [← prod_insert hn,ht]; exact hx
      have hgt : 1 < x := by nlinarith [hw p, mul_nonneg (le_of_lt (by linarith [hw p] : 0 < w p)) (sub_nonneg.mpr prodGe)]
      have hgap := productGap p s hpmin
      rw [hx,hc] at hgap
      have hden : 0 < 1-x⁻¹ := by rw [sub_pos,inv_lt_one₀ (by linarith)]; exact hgt
      have hb : (p : ℚ) ≤ 2*(r+1 : ℚ)/(1-x⁻¹) := by
        apply (le_div_iff₀ hden).2
        push_cast at hgap
        nlinarith
      have hnat : p ≤ ⌈2*(r+1 : ℚ)/(1-x⁻¹)⌉₊ := by
        exact_mod_cast hb.trans (Nat.le_ceil _)
      refine ⟨p,by omega,⟨hgt,(hs _ hp).1,(hs _ hp).2⟩,(ih _ _).mpr ⟨t,hct,?_,?_⟩⟩
      · intro q hq
        obtain ⟨hne',hq'⟩ := mem_erase.mp hq
        exact ⟨by have := hpmin q hq'; omega,(hs _ hq').2⟩
      · change (∏ q ∈ t, w q) = x / w p
        apply (eq_div_iff (ne_of_gt (lt_trans zero_lt_one (hw p)))).2
        rwa [mul_comm]

private theorem assemble (s : Finset ℕ) (hs : s.Nonempty) (hp : ∀ p ∈ s, p.Prime) (x : ℚ)
    (hx : (∏ p ∈ s, (((p:ℚ)+4)/(p+2))) = x) :
    ∃ m : ℕ, 1 < m ∧ Squarefree m ∧ (∏ p ∈ m.primeFactors, (((p:ℚ)+4)/(p+2))) = x := by
  refine ⟨∏ p ∈ s, p, ?_, ?_, by rwa [Nat.primeFactors_prod hp]⟩
  · obtain ⟨p,hp'⟩ := hs
    exact (hp p hp').one_lt.trans_le (Nat.le_of_dvd (prod_pos (fun p h => (hp p h).pos))
      (dvd_prod_of_mem _ hp'))
  · apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p h₁ q h₂ hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp _ h₁) (hp _ h₂)).2 hne)
    · exact fun p h => (hp p h).squarefree

set_option maxRecDepth 8192 in
/-- Every certificate in the initial interval is verified here. -/
theorem first_cases (n : ℕ) (hn : 0<n) (hb : n≤112) : ∃ s : Finset ℕ,
    s.Nonempty ∧ (∀ p ∈ s, p.Prime) ∧
      (∏ p ∈ s, (((p:ℚ)+4)/(p+2))) = (2*(n:ℚ)+1)/(2*n-1) := by
  let tab : List (List ℕ) := [[3, 5, 7, 11, 23, 31, 61],
    [5, 7, 31],
    [3],
    [5],
    [7],
    [23, 31, 61],
    [11],
    [13],
    [29, 53, 151],
    [17],
    [19],
    [41, 67, 211],
    [23],
    [47, 83, 241],
    [43, 89, 1361],
    [29],
    [31],
    [61, 89, 773],
    [61, 113, 479],
    [37],
    [113, 157, 271, 367, 383],
    [41],
    [43],
    [73, 139, 1571],
    [47],
    [61, 367, 1103],
    [113, 157, 271],
    [53],
    [131, 173, 241],
    [79, 293, 911],
    [59],
    [61],
    [89, 331, 773],
    [131, 199, 433],
    [67],
    [127, 211, 653],
    [71],
    [73],
    [137, 233, 691],
    [113, 401, 709],
    [79],
    [131, 241, 2903],
    [83],
    [131, 433, 619],
    [107, 977, 997],
    [89],
    [113, 661, 1951],
    [131, 373, 3391],
    [139, 419, 1259],
    [97],
    [113, 1129, 3331],
    [101],
    [103],
    [127, 653, 23431],
    [107],
    [109],
    [157, 563, 1321],
    [113],
    [241, 401, 523],
    [271, 373, 491],
    [251, 283, 1307],
    [251, 271, 2089],
    [193, 373, 5711],
    [241, 383, 887],
    [127],
    [241, 509, 653],
    [131],
    [241, 313, 11093],
    [293, 409, 691],
    [137],
    [139],
    [251, 479, 1069],
    [283, 433, 941],
    [271, 443, 1153],
    [449, 557, 727, 1103, 2531],
    [149],
    [151],
    [331, 467, 773],
    [283, 367, 7691],
    [157],
    [251, 593, 1789],
    [293, 487, 1471],
    [163],
    [191, 1733, 4507],
    [167],
    [241, 929, 1553],
    [241, 887, 1901],
    [173],
    [293, 691, 1249],
    [421, 607, 1373, 1987, 3041],
    [179],
    [181],
    [401, 523, 997],
    [389, 479, 1439],
    [313, 569, 2851],
    [293, 571, 11383],
    [191],
    [193],
    [421, 593, 983],
    [197],
    [199],
    [491, 523, 1021],
    [401, 523, 2089],
    [491, 547, 1033],
    [293, 1051, 2297],
    [379, 631, 1913],
    [211],
    [331, 773, 2879],
    [401, 653, 1699],
    [421, 607, 1823],
    [397, 661, 2003],
    [271, 1571, 5573]]
  have cert : ∀ i : Fin 112, let s := (tab.getD i.val []).toFinset
      s.Nonempty ∧ (∀ p ∈ s, 2≤p ∧ (List.range (p.sqrt+1)).all
        (fun d => decide (d<2 ∨ p%d≠0)) = true) ∧
        (∏ p ∈ s, (p+4))*(2*i.val+1) = (2*i.val+3)*(∏ p ∈ s, (p+2)) := by
    decide +kernel
  let i : Fin 112 := ⟨n-1,by omega⟩
  obtain ⟨hs,hp,hx⟩ := cert i
  have he : (i.val:ℚ)+1 = n := by exact_mod_cast (show i.val+1=n by dsimp [i]; omega)
  have hr := congrArg (fun z : ℕ => (z:ℚ)) hx
  push_cast at hr
  have primes (p) (hm : p ∈ (tab.getD i.val []).toFinset) : p.Prime := by
    obtain ⟨h₂,trial⟩ := hp p hm
    refine Nat.prime_def_le_sqrt.mpr ⟨h₂,fun d hd hsq hdiv => ?_⟩
    have neq := List.all_eq_true.mp trial d (List.mem_range.mpr (by omega))
    have := of_decide_eq_true neq
    exact (this.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd hdiv)
  refine ⟨_,hs,primes,?_⟩
  rw [prod_div_distrib]
  have hd : (0:ℚ)<2*(n:ℚ)-1 := by exact_mod_cast (show (0:ℤ)<2*(n:ℤ)-1 by omega)
  apply (div_eq_div_iff (prod_ne_zero_iff.mpr (fun p _ => by positivity))
    hd.ne').2
  rw [show (2*(n:ℚ)-1) = 2*i.val+1 by linarith,show (2*(n:ℚ)+1) = 2*i.val+3 by linarith]
  exact hr

/-- The product equation cleared of its rational denominators. -/
private theorem cross (n : ℕ) (hn : 0<n) (s : Finset ℕ)
    (h : (∏ p ∈ s, (((p:ℚ)+4)/(p+2))) = (2*(n:ℚ)+1)/(2*n-1)) :
    (∏ p ∈ s, (p+4))*(2*n-1) = (2*n+1)*(∏ p ∈ s, (p+2)) := by
  have nz : (∏ p ∈ s, ((p:ℚ)+2)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => by positivity
  have nh : 0 < 2*(n:ℚ)-1 := by exact_mod_cast (show (0:ℤ)<2*(n:ℤ)-1 by omega)
  rw [prod_div_distrib] at h
  have e := (div_eq_div_iff nz nh.ne').mp h
  have t : ((2*n-1:ℕ):ℚ)=2*(n:ℚ)-1 := by push_cast [Nat.cast_sub (show 1≤2*n by omega)]; ring
  rw [← t] at e
  exact_mod_cast e

/-- In the ring modulo four, each odd-prime factor negates one unit. -/
private theorem residue (s : Finset ℕ) (h : ∀ p ∈ s, Odd p) :
    let a := ∏ p ∈ s, ((p:ZMod 4)+4)
    let b := ∏ p ∈ s, ((p:ZMod 4)+2)
    a = (-1)^s.card*b ∧ b*b = 1 := by
  dsimp only
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    obtain ⟨eq',unit⟩ := ih (fun q hq => h q (mem_insert_of_mem hq))
    obtain ⟨k,hk⟩ := h p (mem_insert_self _ _)
    have loc : ∀ z : ZMod 4, (2*z+1)+4 = -((2*z+1)+2) ∧ ((2*z+1)+2)*((2*z+1)+2)=1 := by decide
    have cast : (p:ZMod 4) = 2*(k:ZMod 4)+1 := by
      simpa using congrArg (fun z : ℕ => (z:ZMod 4)) hk
    obtain ⟨a,b⟩ := loc (k:ZMod 4)
    rw [← cast] at a b
    rw [prod_insert hp,prod_insert hp,card_insert_of_notMem hp,pow_succ,eq',a]
    constructor
    · ring
    · calc
        _ = (((p:ZMod 4)+2)*((p:ZMod 4)+2))*
              ((∏ q ∈ s, ((q:ZMod 4)+2))*(∏ q ∈ s, ((q:ZMod 4)+2))) := by ring
        _ = _ := by rw [b,unit,one_mul]

/-- Every representation consists of an odd number of odd primes (Sun, MO 476951). -/
theorem odd_support (n : ℕ) (hn : 0<n) (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime)
    (h : (∏ p ∈ s, (((p:ℚ)+4)/(p+2))) = (2*(n:ℚ)+1)/(2*n-1)) :
    2 ∉ s ∧ Odd s.card := by
  have e := congrArg (fun z : ℕ => (z:ZMod 4)) (cross n hn s h)
  have lle : 1 ≤ 2*n := by omega
  push_cast [Nat.cast_sub lle] at e
  have ho : ∀ p ∈ s.erase 2, Odd p := by
    intro p hp'
    obtain ⟨hne,hp'⟩ := mem_erase.mp hp'
    exact (hp p hp').odd_of_ne_two hne
  have htwo : 2 ∉ s := by
    intro hh
    have er := insert_erase hh
    rw [← er,prod_insert (notMem_erase _ _), prod_insert (notMem_erase _ _)] at e
    obtain ⟨eq',unit⟩ := residue _ ho
    rw [eq'] at e
    have test : ∀ u v z : ZMod 4, v*v=1 → (u=1 ∨ u= -1) →
        ¬((2+4)*(u*v)*(2*z-1) = (2*z+1)*((2+2)*v)) := by decide
    exact test _ _ _ unit (neg_one_pow_eq_or (ZMod 4) _) e
  refine ⟨htwo,?_⟩
  obtain ⟨eq',unit⟩ := residue s (fun p hmem => (hp p hmem).odd_of_ne_two (by rintro rfl; exact htwo hmem))
  by_contra he
  have even := Nat.not_odd_iff_even.mp he
  rw [eq',even.neg_one_pow,one_mul] at e
  have test : ∀ v z : ZMod 4, v*v=1 → ¬(v*(2*z-1)=(2*z+1)*v) := by decide
  exact test _ _ unit e



/-- A singleton support is possible exactly when the shift 2n−3 is prime. -/
theorem singleton_iff (n : ℕ) (hn : 3≤n) :
    (∃ p : ℕ, p.Prime ∧ ((p:ℚ)+4)/(p+2)=(2*(n:ℚ)+1)/(2*n-1)) ↔ (2*n-3).Prime := by
  have hd : (0:ℚ)<2*(n:ℚ)-1 := by exact_mod_cast (show (0:ℤ)<2*(n:ℤ)-1 by omega)
  constructor
  · rintro ⟨p,hp,h⟩
    have eqn := (div_eq_div_iff (by positivity) hd.ne').mp h
    have e : (p:ℚ)+3=2*n := by nlinarith
    have e' : p+3=2*n := by exact_mod_cast e
    rwa [show 2*n-3=p by omega]
  · intro h
    refine ⟨2*n-3,h,?_⟩
    push_cast [Nat.cast_sub (show 3≤2*n by omega)]
    ring_nf

/-- Every unresolved representation has an odd support of at least three primes. -/
theorem residual_rank (n : ℕ) (hn : 3≤n) (bad : ¬(2*n-3).Prime) (s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime)
    (h : (∏ p ∈ s, (((p:ℚ)+4)/(p+2))) = (2*(n:ℚ)+1)/(2*n-1)) :
    (∀ p ∈ s, 3≤p) ∧ ∃ k, s.card=2*k+3 := by
  obtain ⟨h2,ho⟩ := odd_support n (by omega) s hp h
  have size (p) (hm : p ∈ s) : 3≤p := by
    have := (hp p hm).two_le
    have hne : p≠2 := by rintro rfl; exact h2 hm
    omega
  refine ⟨size,?_⟩
  have hcard : s.card≠1 := by
    intro hc
    obtain ⟨p,rfl⟩ := card_eq_one.mp hc
    exact bad ((singleton_iff n hn).mp ⟨p,hp p (mem_singleton_self _),by simpa using h⟩)
  obtain ⟨k,hk⟩ := ho
  exact ⟨k-1,by omega⟩


/-- Finite prime certificates for the first 112 indices. -/
def H1 : Prop := ∀ n : ℕ, 0<n → n≤112 → ∃ s : Finset ℕ,
  s.Nonempty ∧ (∀ p ∈ s, p.Prime) ∧
    (∏ p ∈ s, (((p:ℚ)+4)/(p+2))) = (2*(n:ℚ)+1)/(2*n-1)

/-- The remaining problem is whether a finite search ever succeeds on the composite shifts. -/
def H2 : Prop :=
  let search : ℕ → ℕ → ℚ → Bool := Nat.rec (fun _ x => decide (x=1)) (fun r prev lo x =>
    (List.range (⌈2*(r+1 : ℚ)/(1-x⁻¹)⌉₊+1)).any fun p =>
      decide (1<x ∧ lo≤p ∧ p.Prime) && prev (p+1) (x/(((p:ℚ)+4)/(p+2))))
  ∀ n : ℕ, 112<n → ¬(2*n-3).Prime → ∃ k, search (2*k+3) 3 ((2*(n:ℚ)+1)/(2*n-1)) = true

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375351.main := by
  intro finite h n hn
  by_cases small : n ≤ 112
  · obtain ⟨s,hs,hp,hx⟩ := finite n hn small
    exact assemble s hs hp _ hx
  by_cases prime : (2*n-3).Prime
  · obtain ⟨p,hp,eqn⟩ := (singleton_iff n (by omega)).mpr prime
    exact assemble {p} (singleton_nonempty _) (by simpa using hp) _ (by simpa using eqn)
  · obtain ⟨r,hr⟩ := h n (by omega) prime
    let search : ℕ → ℕ → ℚ → Bool := Nat.rec (fun _ x => decide (x=1)) (fun k prev lo x =>
      (List.range (⌈2*(k+1 : ℚ)/(1-x⁻¹)⌉₊+1)).any fun p =>
        decide (1<x ∧ lo≤p ∧ p.Prime) && prev (p+1) (x/(((p:ℚ)+4)/(p+2))))
    obtain ⟨s,-,hs,eqn⟩ := (search_iff search (fun _ _ => rfl) (fun _ _ _ => rfl) (2*r+3) 3 _).mp hr
    apply assemble s _ (fun p hp => (hs p hp).2) _ eqn
    by_contra! empty
    simp [empty] at eqn
    have hd : (0:ℚ) < 2*(n:ℚ)-1 := by exact_mod_cast (show (0:ℤ)<2*(n:ℤ)-1 by omega)
    have := (one_lt_div hd).mpr (by linarith : 2*(n:ℚ)-1<2*n+1)
    linarith

end OMA.R_oeis_a375351_R1
