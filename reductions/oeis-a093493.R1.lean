import OMAStatements.S_oeis_a093493

/-!
# Periodic blocks with arbitrarily many symmetric divisor pairs

In Amarnath Murthy's A093493, registered in Lean by @trnorga, a(n) counts
positive radii r<n for which n-r and n+r have the same number of divisors.

For any k, L and any arithmetic progression of starting centers, there is
a whole subprogression whose members start L consecutive centers all having
at least k such radii. In particular these levels occur arbitrarily late
and can fill arbitrarily long consecutive intervals.

The endpoints are scaled distinct primes t*p,t*q with t coprime to p*q.
To add a new radius, choose p,q larger than the previous smaller primes
and both congruent to 1 modulo twice the previous modulus. The midpoint
s=(p+q)/2 and the new modulus s*p*q are then coprime to the previous
modulus. A center congruent to s modulo s*p*q has the required endpoints.
Their gcd recovers t, making the new smaller prime determine a genuinely
new radius. The Chinese remainder theorem preserves all earlier witnesses.

The argument leaves open whether positive counts persist at every center
after 3 and whether each fixed level is eventually exceeded everywhere.
Their remaining conditions are stated using adjacent upward crossings.
Source https://oeis.org/A093493 .
-/

namespace OMA.TotalDivisorSymmetry
open OMA.S_oeis_a093493

/-- A pair obtained by multiplying two distinct ordered primes by the same coprime factor. -/
theorem mem_radii {B n r : ℕ} : r ∈ (fun (B n : ℕ) => @Finset.filter ℕ ((fun (B n r : ℕ) => 0 < r ∧ r < n ∧ ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ B ∧ t.Coprime (p*q) ∧ n-r = t*p ∧ n+r = t*q) B n) (fun _ => Classical.propDecidable _) (Finset.range n)) B n ↔ (fun (B n r : ℕ) => 0 < r ∧ r < n ∧ ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ B ∧ t.Coprime (p*q) ∧ n-r = t*p ∧ n+r = t*q) B n r := by
  let Certified : ℕ → ℕ → ℕ → Prop := fun (B n r : ℕ) => 0 < r ∧ r < n ∧ ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ B ∧ t.Coprime (p*q) ∧ n-r = t*p ∧ n+r = t*q
  let radii : ℕ → ℕ → Finset ℕ := fun (B n : ℕ) => @Finset.filter ℕ (Certified B n) (fun _ => Classical.propDecidable _) (Finset.range n)
  change r ∈ radii B n ↔ Certified B n r
  classical
  simp only [radii, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨h.2.1,h⟩⟩

theorem radii_mono {B C n : ℕ} (h : B ≤ C) : (fun (B n : ℕ) => @Finset.filter ℕ ((fun (B n r : ℕ) => 0 < r ∧ r < n ∧ ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ B ∧ t.Coprime (p*q) ∧ n-r = t*p ∧ n+r = t*q) B n) (fun _ => Classical.propDecidable _) (Finset.range n)) B n ⊆ (fun (B n : ℕ) => @Finset.filter ℕ ((fun (B n r : ℕ) => 0 < r ∧ r < n ∧ ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ B ∧ t.Coprime (p*q) ∧ n-r = t*p ∧ n+r = t*q) B n) (fun _ => Classical.propDecidable _) (Finset.range n)) C n := by
  let Certified : ℕ → ℕ → ℕ → Prop := fun (B n r : ℕ) => 0 < r ∧ r < n ∧ ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ B ∧ t.Coprime (p*q) ∧ n-r = t*p ∧ n+r = t*q
  let radii : ℕ → ℕ → Finset ℕ := fun (B n : ℕ) => @Finset.filter ℕ (Certified B n) (fun _ => Classical.propDecidable _) (Finset.range n)
  change radii B n ⊆ radii C n
  intro r hr
  obtain ⟨hr,hn,p,q,t,hp,hq,lt,hB,ht,e,f⟩ := mem_radii.mp hr
  exact mem_radii.mpr ⟨hr,hn,p,q,t,hp,hq,lt,hB.trans h,ht,e,f⟩

theorem radii_le_total (B n : ℕ) : ((fun (B n : ℕ) => @Finset.filter ℕ ((fun (B n r : ℕ) => 0 < r ∧ r < n ∧ ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ B ∧ t.Coprime (p*q) ∧ n-r = t*p ∧ n+r = t*q) B n) (fun _ => Classical.propDecidable _) (Finset.range n)) B n).card ≤ a n := by
  let Certified : ℕ → ℕ → ℕ → Prop := fun (B n r : ℕ) => 0 < r ∧ r < n ∧ ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ B ∧ t.Coprime (p*q) ∧ n-r = t*p ∧ n+r = t*q
  let radii : ℕ → ℕ → Finset ℕ := fun (B n : ℕ) => @Finset.filter ℕ (Certified B n) (fun _ => Classical.propDecidable _) (Finset.range n)
  change (radii B n).card ≤ a n
  classical
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard (t := {r : ℕ | 1 ≤ r ∧ r < n ∧
    (n-r).divisors.card = (n+r).divisors.card}) ?_ ?_
  · intro r hr
    obtain ⟨hr,hn,p,q,t,hp,hq,_,_,ht,e,f⟩ := mem_radii.mp hr
    refine ⟨hr,hn,?_⟩
    obtain ⟨h1,h2⟩ := Nat.coprime_mul_iff_right.mp ht
    rw [e,f,h1.card_divisors_mul,h2.card_divisors_mul,hp.divisors,hq.divisors]
    simp [hp.ne_one.symm,hq.ne_one.symm]
  · exact (Set.finite_lt_nat n).subset (fun _ h => h.2.1)

theorem small_prime_unique {n r t u p q P Q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h : p < q)
    (hP : P.Prime) (hQ : Q.Prime) (H : P < Q)
    (ht : 0 < t) (e : n-r = t*p) (f : n+r = t*q)
    (E : n-r = u*P) (F : n+r = u*Q) : p = P := by
  have cmp := congrArg₂ Nat.gcd (e.symm.trans E) (f.symm.trans F)
  rw [Nat.gcd_mul_left,Nat.gcd_mul_left,
    (Nat.coprime_primes hp hq).mpr h.ne |>.gcd_eq_one,
    (Nat.coprime_primes hP hQ).mpr H.ne |>.gcd_eq_one,mul_one,mul_one] at cmp
  subst u
  exact Nat.eq_of_mul_eq_mul_left ht (e.symm.trans E)

end OMA.TotalDivisorSymmetry

namespace OMA.TotalDivisorSymmetry

theorem prime_midpoint {m : ℕ} (hm : 0 < m) (B : ℕ) :
    ∃ p q s : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ p < q ∧
      2*s = p+q ∧ (s*(p*q)).Coprime m := by
  obtain ⟨p,hp,hBp,hp1⟩ := Nat.exists_prime_gt_modEq_one (k:=2*m) B (by positivity)
  obtain ⟨q,hq,hpq,hq1⟩ := Nat.exists_prime_gt_modEq_one (k:=2*m) p (by positivity)
  obtain ⟨i,hi⟩ := hp1.symm.dvd'
  obtain ⟨j,hj⟩ := hq1.symm.dvd'
  have hp' := hp.pos
  have hq' := hq.pos
  let s := m*(i+j)+1
  have F : 2*s = p+q := by dsimp [s]; nlinarith [Nat.sub_add_cancel hp',Nat.sub_add_cancel hq']
  have S : s ≡ 1 [MOD m] := Nat.ModEq.modulus_mul_add
  have P := hp1.of_dvd (show m ∣ 2*m by simp)
  have Q := hq1.of_dvd (show m ∣ 2*m by simp)
  have D : s*(p*q) ≡ 1 [MOD m] := by simpa using S.mul (P.mul Q)
  exact ⟨p,q,s,hp,hq,hBp,hpq,F,Nat.coprime_of_mul_modEq_one 1 (by simpa using D)⟩

theorem prime_pair_at_center {p q s n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hs : 2*s = p+q) (hn : n ≡ s [MOD s*(p*q)]) :
    ∃ r t : ℕ, (fun (B n r : ℕ) => 0 < r ∧ r < n ∧ ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ B ∧ t.Coprime (p*q) ∧ n-r = t*p ∧ n+r = t*q) p n r ∧ 0 < t ∧ n-r = t*p ∧ n+r = t*q := by
  let Certified : ℕ → ℕ → ℕ → Prop := fun (B n r : ℕ) => 0 < r ∧ r < n ∧ ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ B ∧ t.Coprime (p*q) ∧ n-r = t*p ∧ n+r = t*q
  change ∃ r t : ℕ, Certified p n r ∧ 0 < t ∧ n-r = t*p ∧ n+r = t*q
  have sp : p < s := by omega
  have s0 : 0 < s := by omega
  have hn0 : n ≡ 0 [MOD s] :=
    (hn.of_dvd (dvd_mul_right s (p*q))).trans (by simp [Nat.ModEq])
  obtain ⟨t,nt⟩ := Nat.modEq_zero_iff_dvd.mp hn0
  have tc : t ≡ 1 [MOD p*q] := Nat.ModEq.mul_left_cancel' s0.ne' (by simpa [← nt] using hn)
  have cop : t.Coprime (p*q) := Nat.coprime_of_mul_modEq_one 1 (by simpa using tc)
  have t0 : 0 < t := by
    by_contra! z
    have eq : t = 0 := by omega
    simp only [eq,Nat.coprime_zero_left] at cop
    have p2 := hp.two_le
    have q2 := hq.two_le
    nlinarith
  have tl : t*p < n := by rw [nt,mul_comm s t]; exact Nat.mul_lt_mul_of_pos_left sp t0
  have tp0 := Nat.mul_pos t0 hp.pos
  let r := n-t*p
  have e : n-r = t*p := by dsimp [r]; omega
  have f : n+r = t*q := by
    dsimp [r]
    have ds := Nat.sub_add_cancel tl.le
    nlinarith [congrArg (fun x : ℕ => t*x) hs]
  have R : Certified p n r := ⟨by dsimp [r]; omega,by dsimp [r]; omega,
    p,q,t,hp,hq,hpq,le_rfl,cop,e,f⟩
  exact ⟨r,t,R,t0,e,f⟩

theorem refine_radii_progression (k m v : ℕ) (hm : 0 < m) :
    ∃ M w B : ℕ, 0 < M ∧ ∀ n : ℕ, n ≡ w [MOD M] →
      n ≡ v [MOD m] ∧ k ≤ ((fun (B n : ℕ) => @Finset.filter ℕ ((fun (B n r : ℕ) => 0 < r ∧ r < n ∧ ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ B ∧ t.Coprime (p*q) ∧ n-r = t*p ∧ n+r = t*q) B n) (fun _ => Classical.propDecidable _) (Finset.range n)) B n).card := by
  let Certified : ℕ → ℕ → ℕ → Prop := fun (B n r : ℕ) => 0 < r ∧ r < n ∧ ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ B ∧ t.Coprime (p*q) ∧ n-r = t*p ∧ n+r = t*q
  let radii : ℕ → ℕ → Finset ℕ := fun (B n : ℕ) => @Finset.filter ℕ (Certified B n) (fun _ => Classical.propDecidable _) (Finset.range n)
  change ∃ M w B : ℕ, 0 < M ∧ ∀ n : ℕ, n ≡ w [MOD M] →
          n ≡ v [MOD m] ∧ k ≤ (radii B n).card
  induction k with
  | zero => exact ⟨m,v,0,hm,fun _ h => ⟨h,Nat.zero_le _⟩⟩
  | succ k ih =>
    obtain ⟨M,w,B,hM,prev⟩ := ih
    obtain ⟨p,q,s,hp,hq,hB,hpq,hs,co⟩ := prime_midpoint hM B
    let D := s*(p*q)
    have dpos : 0 < D := by
      dsimp [D]
      have hsp : 0 < s := by have := hp.pos; omega
      exact Nat.mul_pos hsp (Nat.mul_pos hp.pos hq.pos)
    let w' := Nat.chineseRemainder co.symm w s
    refine ⟨M*D,w'.val,p,Nat.mul_pos hM dpos,?_⟩
    intro n h
    obtain ⟨old,kB⟩ := prev n ((h.of_dvd (dvd_mul_right M D)).trans w'.property.1)
    obtain ⟨r,t,R,t0,e,f⟩ := prime_pair_at_center hp hq hpq hs
      ((h.of_dvd (dvd_mul_left D M)).trans w'.property.2)
    have fresh : r ∉ radii B n := by
      intro hr
      obtain ⟨_,_,P,Q,u,hP,hQ,lt,PB,_,E,F⟩ := mem_radii.mp hr
      have same := small_prime_unique hp hq hpq hP hQ lt t0 e f E F
      omega
    have incl : insert r (radii B n) ⊆ radii p n :=
      Finset.insert_subset (mem_radii.mpr R) (radii_mono hB.le)
    have size := Finset.card_le_card incl
    rw [Finset.card_insert_of_notMem fresh] at size
    exact ⟨old,by omega⟩

end OMA.TotalDivisorSymmetry

namespace OMA.TotalDivisorSymmetry
open OMA.S_oeis_a093493

/-- In any prescribed congruence class of starting centers, some full subprogression
starts blocks of L consecutive centers with at least k symmetric equal-divisor pairs. -/
theorem blocks_in_each_progression (k L m u : ℕ) (hm : 0 < m) :
    ∃ M w : ℕ, 0 < M ∧ ∀ n : ℕ, n ≡ w [MOD M] →
      n ≡ u [MOD m] ∧ ∀ i < L, k ≤ a (n+i) := by
  induction L with
  | zero => exact ⟨m,u,hm,fun _ h => ⟨h,fun i hi => by omega⟩⟩
  | succ L ih =>
    obtain ⟨M,w,hM,prev⟩ := ih
    obtain ⟨D,v,B,hD,next⟩ := refine_radii_progression k M (w+L) hM
    let b := D*(L+1)+v-L
    have enough : L ≤ D*(L+1)+v := by nlinarith
    have bcong : b+L ≡ v [MOD D] := by
      dsimp [b]
      rw [Nat.sub_add_cancel enough]
      exact Nat.ModEq.modulus_mul_add
    refine ⟨D,b,hD,?_⟩
    intro n hn
    obtain ⟨near,last⟩ := next (n+L) ((hn.add_right L).trans bcong)
    obtain ⟨old,early⟩ := prev n (near.add_right_cancel' L)
    refine ⟨old,?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (show i ≤ L by omega) with lt | rfl
    · exact early i lt
    · exact last.trans (radii_le_total B _)

theorem large_after (k N : ℕ) : ∃ n : ℕ, N ≤ n ∧ k < a n := by
  obtain ⟨M,w,hM,H⟩ := blocks_in_each_progression (k+1) 1 1 0 (by decide)
  let n := M*N+w
  have hn : n ≡ w [MOD M] := Nat.ModEq.modulus_mul_add
  have h := (H n hn).2 0 (by decide)
  refine ⟨n,?_,by simpa using h⟩
  dsimp [n]
  nlinarith

theorem next_upcrossing {k n : ℕ} (low : a n ≤ k) :
    ∃ j : ℕ, n ≤ j ∧ a j ≤ k ∧ k < a (j+1) := by
  classical
  obtain ⟨m,nm,high⟩ := large_after k n
  have ex : ∃ d : ℕ, k < a (n+d) := ⟨m-n,by rwa [Nat.add_sub_of_le nm]⟩
  have spec := Nat.find_spec ex
  generalize eq : Nat.find ex = d at spec
  cases d with
  | zero => simp only [Nat.add_zero] at spec; omega
  | succ d =>
    have pre : ¬ k < a (n+d) := Nat.find_min ex (by omega : d < Nat.find ex)
    exact ⟨n+d,by omega,by omega,by simpa [Nat.add_assoc] using spec⟩

end OMA.TotalDivisorSymmetry

namespace OMA.R_oeis_a093493_R1
open OMA.S_oeis_a093493 OMA.TotalDivisorSymmetry

/-- There is no upward crossing out of zero after the three initial zero values. -/
def H1 : Prop := ∀ j : ℕ, 3 < j → 0 < a (j+1) → 0 < a j

/-- For each height k only finitely many adjacent pairs cross strictly upward through k. -/
def H2 : Prop := ∀ k : ℕ, {j : ℕ | a j ≤ k ∧ k < a (j+1)}.Finite

theorem necessary (h : type_of% @OMA.S_oeis_a093493.main) : H1 ∧ H2 := by
  constructor
  · intro j hj _
    exact Nat.pos_of_ne_zero (h.1 j hj)
  · intro k
    have small : (⋃ t ∈ Finset.range (k+1), {j : ℕ | a j = t}).Finite :=
      (Finset.range (k+1)).finite_toSet.biUnion (fun t _ => h.2 t)
    apply small.subset
    intro j hj
    exact Set.mem_iUnion.mpr ⟨a j,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by exact Nat.lt_succ_of_le hj.1),rfl⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a093493.main := by
  intro h1 h2
  constructor
  · intro n hn zero
    obtain ⟨j,nj,low,high⟩ := next_upcrossing (k:=0) (by omega : a n ≤ 0)
    have pos := h1 j (by omega) high
    omega
  · intro k
    obtain ⟨B,hB⟩ := (h2 k).bddAbove
    apply (Set.finite_Iic B).subset
    intro n hn
    obtain ⟨j,nj,low,high⟩ := next_upcrossing (show a n ≤ k from hn.le)
    exact nj.trans (hB (show j ∈ {i : ℕ | a i ≤ k ∧ k < a (i+1)} from ⟨low,high⟩))

end OMA.R_oeis_a093493_R1
