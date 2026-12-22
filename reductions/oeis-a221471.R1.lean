import OMAStatements.S_oeis_a221471

/-!
# Perfect squares that are differences of two Lucas numbers

OEIS A221471 asks for the ordered list of nonnegative m such that
m² = L_i - L_j. The proposed list consists of the odd-indexed Lucas
numbers and the seven additional values 0, 2, 3, 5, 6, 14 and 57.

We verify that all proposed values occur and exhaust every upper index
i < 18. For i = 2k, k ≥ 6 and 3j+6 ≤ 4k, all solutions have j = 0
and m = L_k with k odd. In the part j ≤ k the only square close enough
to L_k² is L_k². For j = k+d with 1 ≤ d and 3d+6 ≤ k, the difference
between 4(L_(2k)-L_(k+d)) and (2L_k-L_d)² is nonzero but too small
to reach an adjacent square. The estimates follow from the Lucas
product identity and use no parity assumption on j.

This leaves the classification of large odd upper indices and the upper
portion of the even-index region. Under just those two hypotheses we
recover the ordered sequence via Nat.nth, prove its recurrence, and
derive its full formal power series identity coefficient by coefficient.

Colin Barker conjectured the recurrence and generating function. The
paper "On perfect powers which are sum or difference of two Lucas numbers"
gives prior classifications for indices of the same parity. The sector
proved here also treats lower indices of opposite parity.
Sources: https://oeis.org/A221471 and
https://mat76.mat.uni-miskolc.hu/mnotes/article/2852 .
Catalog formalization by Sudharsan Rajendiran.
-/


namespace LucasDifferences
open OMA.S_oeis_a221471
open scoped goldenRatio

theorem closed (n : ℕ) : (L n : ℝ) = φ^n + ψ^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [L]
  | one => simp [L, Real.goldenRatio_add_goldenConj]
  | more n ih ih1 =>
    rw [L, Int.cast_add, ih1, ih, pow_add φ n 2, pow_add ψ n 2,
      Real.goldenRatio_sq, Real.goldenConj_sq, pow_succ, pow_succ]
    ring

theorem product_identity (r d : ℕ) :
    L (r+2*d) = L (r+d)*L d - (-1:ℤ)^d*L r := by
  have factor : φ^d*ψ^d = (-1:ℝ)^d := by rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  have h : (L (r+2*d) : ℝ) = (L (r+d) : ℝ)*(L d : ℝ) - (-1:ℝ)^d*(L r : ℝ) := by
    rw [closed,closed,closed,closed,←factor, show 2*d=d+d by omega]
    simp only [pow_add]
    ring
  exact_mod_cast h

theorem twice (k : ℕ) : L (2*k) = L k ^ 2 - 2 * (-1:ℤ)^k := by
  simpa [L, sq, mul_comm] using product_identity 0 k

theorem positive (n : ℕ) : 0 < L n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih ih1 => rw [L]; omega

theorem increasing : StrictMono (fun n => L (n+1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change L (n+1) < L (n+2)
  rw [L]; have := positive n; omega

theorem monotone {i j : ℕ} (hi : 1 ≤ i) (hij : i≤j) : L i ≤ L j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  exact increasing.monotone (by omega : a≤b)

theorem twice_le (r : ℕ) (hr : 2≤r) : 2*L r ≤ L (r+2) := by
  have h := monotone (i:=r) (j:=r+1) (by omega) (by omega)
  rw [L]; omega

theorem three_halves (r : ℕ) (hr : 3≤r) : 3*L r ≤ 2*L (r+1) := by
  obtain ⟨t,rfl⟩ : ∃ t, r=t+2 := ⟨r-2,by omega⟩
  have h := monotone (i:=t) (j:=t+1) (by omega) (by omega)
  change 3*L (t+2) ≤ 2*L ((t+1)+2)
  change 3*(L (t+1)+L t) ≤ 2*((L (t+1)+L t)+L (t+1))
  omega

theorem sign_cases (k : ℕ) : (-1:ℤ)^k=1 ∨ (-1:ℤ)^k= -1 := by
  rcases Nat.even_or_odd k with h|h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem square_gap {x b : ℤ} (hx : 0≤x) (hb : 1≤b)
    (lo : -(2*b-1)<x^2-b^2) (hi : x^2-b^2<2*b-1) : x=b := by
  rcases lt_trichotomy x b with h|h|h
  · have g : x^2 ≤ (b-1)^2 := sq_le_sq' (by omega) (by omega)
    nlinarith
  · exact h
  · have g : (b+1)^2 ≤ x^2 := sq_le_sq' (by omega) (by omega)
    nlinarith

theorem small_index {k j m : ℕ} (hk : 6≤k) (hj : j≤k)
    (hs : (m:ℤ)^2=L (2*k)-L j) : (m:ℤ)=L k ∧ j=0 := by
  have base := monotone (i:=6) (j:=k) (by decide) hk
  have minA : 18≤L k := by simpa only [show L 6=18 by decide] using base
  have hjk : L j ≤ L k := by
    by_cases h : j=0
    · subst j; change 2≤L k; omega
    · exact monotone (by omega) hj
  have p := positive j
  rw [twice] at hs
  have near : (m:ℤ)=L k := by
    apply square_gap (by positivity) (by omega)
    all_goals rcases sign_cases k with h|h <;> rw [h] at hs <;> linarith
  refine ⟨near,?_⟩
  rw [near] at hs
  have val : L j=2 := by rcases sign_cases k with h|h <;> rw [h] at hs <;> linarith
  by_contra h
  have hj2 : 2≤j := by
    by_contra! hj1
    have hjone : j=1 := by omega
    subst j; contradiction
  have lim := monotone (i:=2) (j:=j) (by decide) hj2
  change 3≤L j at lim
  omega

/-- The error in the Lucas product identity is too large for equality and
too small to reach either adjacent square. All comparisons are integral. -/
theorem no_offset_square {a d e m s t : ℤ} (hm : 0 ≤ m) (hd : 0<d)
    (large : d^2+2*d+10 ≤ e) (ratio : 3*e≤2*a)
    (signS : s=1 ∨ s= -1) (signT : t=1 ∨ t= -1)
    (eq : m^2=a^2-2*t-(a*d-s*e)) : False := by
  have disc : (2*m)^2-(2*a-d)^2=4*s*e-8*t-d^2 := by nlinarith
  have bound : 2*m=2*a-d := by
    apply square_gap (by omega) (by nlinarith [sq_nonneg d])
    all_goals rcases signS with rfl|rfl <;> rcases signT with rfl|rfl <;> nlinarith [sq_nonneg d]
  rw [bound,sub_self] at disc
  rcases signS with rfl|rfl <;> rcases signT with rfl|rfl <;> nlinarith [sq_nonneg d]

theorem middle_index {k d m : ℕ} (hd : 1≤d) (hk : 3*d+6≤k) :
    (m:ℤ)^2 ≠ L (2*k)-L (k+d) := by
  let r := k-d
  have rk : r+d=k := by dsimp [r]; omega
  have rbig : 2*d+6≤r := by dsimp [r]; omega
  have ld := positive d
  have le1 := monotone hd (j:=2*d) (by omega)
  have ld2 := twice d
  have p2 : 3 ≤ L (2*d) := by
    have h := monotone (i:=2) (j:=2*d) (by decide) (by omega)
    exact h
  have g1 := twice_le (2*d) (by omega)
  have g2 := twice_le (2*d+2) (by omega)
  have g3 := twice_le (2*d+4) (by omega)
  have g4 := monotone (i:=2*d+6) (j:=r) (by omega) rbig
  have large : L d^2+2*L d+10 ≤ L r := by
    rcases sign_cases d with h|h <;> rw [h] at ld2 <;> linarith
  have ratio := three_halves r (by omega)
  have le2 := monotone (i:=r+1) (j:=k) (by omega) (by omega)
  have add := product_identity r d
  rw [show r+2*d=k+d by omega,rk] at add
  intro eq
  rw [twice,add] at eq
  exact no_offset_square (by positivity) ld large (by omega) (sign_cases d) (sign_cases k) eq

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem odd_witness (t : ℕ) : L (2*t+1)^2=L (2*(2*t+1))-L 0 := by
  have odd : Odd (2*t+1) := ⟨t,by omega⟩
  rw [twice,odd.neg_one_pow]
  change _ = _ - 2
  ring

theorem in_sector {i j m k : ℕ} (hi : i=2*k) (hk : 6≤k)
    (bound : 3*j+6 ≤ 4*k) (eq : (m:ℤ)^2=L i-L j) :
    ∃ t : ℕ, (m:ℤ)=L (2*t+1) := by
  subst i
  by_cases hj : j≤k
  · obtain ⟨hm,rfl⟩ := small_index hk hj eq
    rcases Nat.even_or_odd k with even|⟨t,ht⟩
    · rw [hm,twice,even.neg_one_pow] at eq
      change _ = _ - 2 at eq
      linarith
    · exact ⟨t,by rwa [← ht]⟩
  · let d := j-k
    have hd : 1≤d := by dsimp [d]; omega
    have kd : 3*d+6≤k := by dsimp [d]; omega
    have off : j=k+d := by dsimp [d]; omega
    exact False.elim (middle_index hd kd (off ▸ eq))

theorem expected_witness {m : ℕ}
    (h : m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1)) :
    ∃ i j : ℕ, (m:ℤ)^2=L i-L j := by
  rcases h with mem|⟨t,h⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,0,by decide⟩
    · exact ⟨4,2,by decide⟩
    · exact ⟨5,0,by decide⟩
    · exact ⟨7,3,by decide⟩
    · exact ⟨8,5,by decide⟩
    · exact ⟨11,2,by decide⟩
    · exact ⟨17,12,by decide⟩
  · exact ⟨2*(2*t+1),0,by rw [h,odd_witness]⟩

theorem enumerate (upper : ∀ m : ℕ, (∃ i j : ℕ, (m:ℤ)^2=L i-L j) →
    m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1)) :
    ∀ n, a (n+1) = if n<12 then [0,1,2,3,4,5,6,11,14,29,57,76].getD n 0
      else (L (2*(n-12)+11)).toNat := by
  let f (n : ℕ) : ℕ := if n<12 then [0,1,2,3,4,5,6,11,14,29,57,76].getD n 0
    else (L (2*(n-12)+11)).toNat
  have tail (n : ℕ) (h : 12≤n) : (f n:ℤ)=L (2*(n-12)+11) := by
    simp [f,show ¬n<12 by omega,Int.toNat_of_nonneg (positive _).le]
  have mono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    by_cases hn : n<12
    · interval_cases n <;> decide
    · have h := increasing (a:=2*(n-12)+10) (b:=2*(n+1-12)+10) (by omega)
      change L (2*(n-12)+11)<L (2*(n+1-12)+11) at h
      rw [← tail n (by omega),← tail (n+1) (by omega)] at h
      exact_mod_cast h
  let p (m : ℕ) := ∃ i j : ℕ, (m:ℤ)^2=L i-L j
  have onto (m : ℕ) (mem : p m) : ∃ n, f n=m := by
    rcases upper m mem with mem|⟨t,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exacts [⟨0,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩,⟨5,rfl⟩,⟨6,rfl⟩,⟨8,rfl⟩,⟨10,rfl⟩]
    · by_cases ht : t<5
      · interval_cases t <;> norm_num [L] at h
        exacts [⟨1,by change 1=m; omega⟩,⟨4,by change 4=m; omega⟩,⟨7,by change 11=m; omega⟩,⟨9,by change 29=m; omega⟩,⟨11,by change 76=m; omega⟩]
      · refine ⟨t+7,?_⟩
        have id := tail (t+7) (by omega)
        rw [show 2*(t+7-12)+11=2*t+1 by omega,←h] at id
        exact_mod_cast id
  have into (n : ℕ) : p (f n) := by
    by_cases hn : n<12
    · interval_cases n
      exacts [⟨0,0,by decide⟩,⟨0,1,by decide⟩,⟨4,2,by decide⟩,⟨5,0,by decide⟩,
        ⟨6,0,by decide⟩,⟨7,3,by decide⟩,⟨8,5,by decide⟩,⟨10,0,by decide⟩,
        ⟨11,2,by decide⟩,⟨14,0,by decide⟩,⟨17,12,by decide⟩,⟨18,0,by decide⟩]
    · apply expected_witness
      exact Or.inr ⟨n-12+5,by rw [tail n (by omega),show 2*(n-12+5)+1=2*(n-12)+11 by omega]⟩
  have inf : (Set.ofPred p).Infinite := by
    apply (Set.infinite_range_of_injective mono.injective).mono
    rintro m ⟨n,rfl⟩
    exact into n
  intro n
  change Nat.nth p n=f n
  symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p:=p) f _ (fun _ _ => into _) (mono.strictMonoOn _) (fun hf => (inf hf).elim)
  intro m hm
  obtain ⟨n,hn⟩ := onto m hm
  exact ⟨n,fun hf => (inf hf).elim,hn⟩

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem step_four (j : ℕ) : L (j+4)=3*L (j+2)-L j := by
  change (L (j+2)+L (j+1))+L (j+2) = 3*L (j+2)-L j
  change ((L (j+1)+L j)+L (j+1))+(L (j+1)+L j) = 3*(L (j+1)+L j)-L j
  ring

open PowerSeries in
theorem from_enumeration (value : ∀ n : ℕ, a (n+1) = if n<12 then
    [0,1,2,3,4,5,6,11,14,29,57,76].getD n 0 else (L (2*(n-12)+11)).toNat) :
    type_of% @OMA.S_oeis_a221471.main := by
  have tail (t : ℕ) : (a (t+13):ℤ)=L (2*t+11) := by
    rw [show t+13=(t+12)+1 by omega,value,if_neg (by omega),
      show t+12-12=t by omega,Int.toNat_of_nonneg (positive _).le]
  have av (n : ℕ) (h : 1≤n) : a n = if n-1<12 then
      [0,1,2,3,4,5,6,11,14,29,57,76].getD (n-1) 0 else (L (2*(n-1-12)+11)).toNat := by
    simpa only [Nat.sub_add_cancel h] using value (n-1)
  have recur (n : ℕ) (hn : 13<n) : (a n:ℤ)=3*a (n-1)-a (n-2) := by
    by_cases h : n=14
    · subst n
      norm_num [av 14 (by decide),av 13 (by decide),av 12 (by decide),L]
    · obtain ⟨t,rfl⟩ : ∃ t,n=t+15 := ⟨n-15,by omega⟩
      rw [show t+15=(t+2)+13 by omega,show t+2+13-1=(t+1)+13 by omega,
        show t+2+13-2=t+13 by omega,tail,tail,tail]
      rw [show 2*(t+2)+11=(2*t+11)+4 by omega,show 2*(t+1)+11=(2*t+11)+2 by omega]
      exact step_four _
  refine ⟨recur,?_,?_⟩
  · intro n hn
    obtain ⟨t,rfl⟩ : ∃ t,n=t+13 := ⟨n-13,by omega⟩
    rw [tail,show 2*(t+13-8)+1=2*t+11 by omega]
  · let F : PowerSeries ℚ := PowerSeries.mk fun n => if n=0 then 0 else (a n:ℚ)
    change F*(X^2-3*X+1) = _
    rw [show F*(X^2-3*X+1)=F*X^2-C (3:ℚ)*(F*X)+F by simp only [map_ofNat]; ring]
    rw [show X ^ 2 * (28 * X ^ 11 - 66 * X ^ 10 - 16 * X ^ 9 - 2 * X ^ 8 - 13 * X ^ 7 - 2 * X ^ 6 -
        5 * X ^ 5 - 4 * X ^ 4 - 3 * X ^ 3 - 2 * X ^ 2 - X + 1) =
        (C (28:ℚ) * X^13) + (C (-66:ℚ) * X^12) + (C (-16:ℚ) * X^11) + (C (-2:ℚ) * X^10) + (C (-13:ℚ) * X^9) + (C (-2:ℚ) * X^8) + (C (-5:ℚ) * X^7) + (C (-4:ℚ) * X^6) + (C (-3:ℚ) * X^5) + (C (-2:ℚ) * X^4) + (C (-1:ℚ) * X^3) + (C (1:ℚ) * X^2) by simp only [map_ofNat,map_neg,map_one]; ring]
    ext n
    have one := coeff_mul_X_pow' F 1 n
    simp only [pow_one] at one
    simp only [map_add,map_sub,coeff_C_mul_X_pow]
    simp only [coeff_C_mul,coeff_mul_X_pow',one,
      F,coeff_mk]
    by_cases hn : n≤13
    · interval_cases n <;> norm_num [av, L,Int.toNat]
    · have eq := recur n (by omega)
      simp only [if_pos (show 2≤n by omega),if_pos (show 1≤n by omega),
        if_neg (show n-2≠0 by omega),if_neg (show n-1≠0 by omega),if_neg (show n≠0 by omega)]
      simp only [if_neg (show n≠2 by omega), if_neg (show n≠3 by omega), if_neg (show n≠4 by omega), if_neg (show n≠5 by omega), if_neg (show n≠6 by omega), if_neg (show n≠7 by omega), if_neg (show n≠8 by omega), if_neg (show n≠9 by omega), if_neg (show n≠10 by omega), if_neg (show n≠11 by omega), if_neg (show n≠12 by omega), if_neg (show n≠13 by omega),add_zero]
      exact_mod_cast (show (a (n-2):ℤ)-3*a (n-1)+a n=0 by linarith)

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem small_initial {i j m : ℕ} (hi : i<18) (eq : (m:ℤ)^2=L i-L j) :
    m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1) := by
  have bound : L i≤L 17 := by
    by_cases z : i=0
    · subst i; decide
    · exact monotone (by omega) (by omega)
  have hj : j<18 := by
    by_contra! h
    have gt := increasing (a:=16) (b:=j-1) (by omega)
    change L 17 < L (j-1+1) at gt
    rw [show j-1+1=j by omega] at gt
    nlinarith [sq_nonneg (m:ℤ)]
  have hm60 : m<60 := by
    change L i≤3571 at bound
    have pos:=positive j
    by_contra! h
    have ge : (60:ℤ) ≤ m := by exact_mod_cast h
    nlinarith [sq_le_sq' (show -(m:ℤ)≤60 by omega) ge]
  let tbl : List ℤ := [2,1,3,4,7,11,18,29,47,76,123,199,322,521,843,1364,2207,3571]
  have vals : ∀ n : Fin 18, L n.val=tbl.getD n.val 0 := by decide
  have table : ∀ k l : Fin 18, ∀ u : Fin 60, (u.val:ℤ)^2=tbl.getD k.val 0-tbl.getD l.val 0 →
      u.val ∈ ([0,1,2,3,4,5,6,11,14,29,57] : List ℕ) := by decide
  rw [vals ⟨i,hi⟩,vals ⟨j,hj⟩] at eq
  have hm := table ⟨i,hi⟩ ⟨j,hj⟩ ⟨m,hm60⟩ eq
  change m ∈ ([0,1,2,3,4,5,6,11,14,29,57] : List ℕ) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact Or.inl (by decide) | exact Or.inr ⟨0,by decide⟩ |
    exact Or.inr ⟨1,by decide⟩ | exact Or.inr ⟨2,by decide⟩ | exact Or.inr ⟨3,by decide⟩

end LucasDifferences

namespace OMA.R_oeis_a221471_R1
open OMA.S_oeis_a221471 LucasDifferences

/-- The outstanding classification for large odd upper indices. -/
def H1 : Prop := ∀ k j m : ℕ, 9≤k → (m:ℤ)^2=L (2*k+1)-L j →
    m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1)

/-- The outstanding upper portion of the even-index region. -/
def H2 : Prop := ∀ k j m : ℕ, 9≤k → 4*k<3*j+6 → (m:ℤ)^2=L (2*k)-L j →
    m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a221471.main := by
  intro odd even
  apply from_enumeration
  apply enumerate
  rintro m ⟨i,j,eq⟩
  by_cases hi : i<18
  · exact small_initial hi eq
  · rcases Nat.even_or_odd i with ⟨k,hk⟩|⟨k,hk⟩
    · have id : i=2*k := by omega
      by_cases far : 4*k<3*j+6
      · exact even k j m (by omega) far (id ▸ eq)
      · exact Or.inr (in_sector id (by omega) (by omega) eq)
    · exact odd k j m (by omega) (hk ▸ eq)

end OMA.R_oeis_a221471_R1
