import OMAStatements.S_oeis_a186265

/-!
# Cloitre’s gcd-subtraction sequence

Benoît Cloitre conjectured in arXiv:1101.4274 and OEIS A186265 that
the zero indices from rank seven onward start twin prime pairs.
Sudharsan Rajendiran formalized the original statement. A desk note
by @perturbedmuffin pointed out the implication for twin primes.
The current reduction is independent of the rank-parity split in
@josephabickel’s PR #128264.

During a run of unit decrements the sum C of position and value stays
fixed. A departure can occur only at an even predecessor divisible by a
prime factor of C, or an odd predecessor whose value as an index plus
two is divisible by a prime factor of C+2. This gives an exact
acceleration and a prime-pair certificate for the next zero.

The zeros exist at all ranks. Consecutive zeros x<y beyond the initial
even zero satisfy y+3 ≤ 2^(y−x) and y ≤ 2x+3. These bounds give zero
natural density and existence of a nonnegative limit of a(n)/2^n. For
a zero z≥107, a composite z forces a departure from unit descent in
the final floor(sqrt z) positions. A composite z+2 forces one in the
final 2*floor(sqrt(z+2)) positions.

There is also a test involving only consecutive zero indices x<y.
Put D=2x+3−y. If y is not a twin-prime start, every constant endpoint
encounters a nonunit gcd within 2*floor(sqrt(2x+5))+1 steps. Each
such event consumes at least two units of D. In particular
64*(D+2)^2 ≤ x guarantees that y and y+2 are prime.

Sources:
* https://arxiv.org/abs/1101.4274
* https://oeis.org/A186265
* https://github.com/lefttosolve2/open-math-agents/pull/128264

Further proofs by @vick33.
-/

namespace Cloitre
open OMA.S_oeis_a186265

private theorem u_nonneg (n : ℕ) : 0 ≤ u n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => decide
    | succ n => exact abs_nonneg _

private theorem cast_v (n : ℕ) : ((u n).natAbs:ℤ)=u n := by
  simp [abs_of_nonneg (u_nonneg n)]

private theorem shift_cast {n : ℕ} (hn : 0<n) : (((if Even n then n+1 else n-1):ℕ):ℤ)=(n:ℤ)+f n := by
  unfold f
  split_ifs with h
  · simp [h.neg_one_pow]
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]
    omega

private theorem v_step {n : ℕ} (hn : 0<n) :
    (u (n+1)).natAbs= if (u n).natAbs=0 then (if Even (n+1) then (n+1)+1 else (n+1)-1) else (u n).natAbs - ((u n).natAbs).gcd ((if Even (n+1) then (n+1)+1 else (n+1)-1)) := by
  have hrec : u (n+1)=|u n - (Int.gcd (u n) (↑(n+1)+f (n+1)) : ℤ)| := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rfl
  let S := if Even (n+1) then (n+1)+1 else (n+1)-1
  have hsc : (S:ℤ)=↑(n+1)+f (n+1) := shift_cast (n:=n+1) (by omega)
  calc
    _ = (|((u n).natAbs:ℤ) - ((u n).natAbs.gcd S:ℤ)|).natAbs := by
      apply congrArg Int.natAbs
      rw [hrec]
      congr 1
      rw [cast_v n,←hsc]
      congr 1
    _ = _ := by
      change _ = if (u n).natAbs=0 then S else (u n).natAbs-(u n).natAbs.gcd S
      by_cases h : (u n).natAbs=0
      · simp [h]
      · have hb := Nat.gcd_le_left S (Nat.pos_of_ne_zero h)
        have hz : (0:ℤ) ≤ ↑((u n).natAbs) - ↑((u n).natAbs.gcd S) := by omega
        rw [if_neg h,abs_of_nonneg hz]
        omega

theorem descent {n : ℕ} (hn : 0<n) (h : 0<(u n).natAbs) : (u (n+1)).natAbs<(u n).natAbs := by
  rw [v_step hn,if_neg (Nat.ne_of_gt h)]
  have := Nat.gcd_pos_of_pos_left ((if Even (n+1) then (n+1)+1 else (n+1)-1)) h
  omega

theorem zero_in_interval (n : ℕ) (hn : 0<n) :
    ∃ z : ℕ, n ≤ z ∧ z ≤ n+(u n).natAbs ∧ (u z).natAbs=0 := by
  generalize he : (u n).natAbs = d
  induction d using Nat.strong_induction_on generalizing n with
  | _ d ih =>
    by_cases h0 : (u n).natAbs=0
    · exact ⟨n,by omega,by omega,h0⟩
    have hd := descent hn (Nat.pos_of_ne_zero h0)
    obtain ⟨z,hz,hb,ht⟩ := ih ((u (n+1)).natAbs) (by omega) (n+1) (by omega) rfl
    exact ⟨z,by omega,by omega,ht⟩

theorem zeros_infinite : Set.Infinite {n : ℕ | 1≤n ∧ u n=0} := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨z,hz,_,h⟩ := zero_in_interval (n+1) (by omega)
  have h' := cast_v z
  exact ⟨z,⟨by omega,by omega⟩,by omega⟩

private theorem first_zero {n : ℕ} (hn : 0<n) (h : (u n).natAbs=0) :
    ∃ z : ℕ, n<z ∧ z≤2*n+3 ∧ (u z).natAbs=0 := by
  obtain ⟨z,hz,hb,ht⟩ := zero_in_interval (n+1) (by omega)
  rw [v_step hn,if_pos h] at hb
  split_ifs at hb <;> exact ⟨z,by omega,by omega,ht⟩

/- The fixed sum governing the odd or even next step. -/

private theorem gcd_at {n C : ℕ} (hn : 0<n) (hC : n+(u n).natAbs=C) :
    ((u n).natAbs).gcd ((if Even (n+1) then (n+1)+1 else (n+1)-1)) = ((if Even (n+1) then C+2 else C)).gcd ((if Even (n+1) then (n+1)+1 else (n+1)-1)) := by
  have he : (if Even (n+1) then C+2 else C)=(u n).natAbs+(if Even (n+1) then (n+1)+1 else (n+1)-1) := by
    split_ifs <;> omega
  rw [he,Nat.gcd_add_self_left]

/-- Between resets the sum of the index and the value decreases by exactly
one less than the gcd. This identifies all changes in a linear segment. -/
theorem endpoint_step {n : ℕ} (hn : 0<n) (hv : 0<(u n).natAbs) :
    ((n+1)+(u (n+1)).natAbs) + ((if Even (n+1) then ((n+(u n).natAbs))+2 else ((n+(u n).natAbs)))).gcd ((if Even (n+1) then (n+1)+1 else (n+1)-1)) = (n+(u n).natAbs)+1 := by
  rw [←gcd_at hn (show n+(u n).natAbs=(n+(u n).natAbs) by rfl)]
  have hh := Nat.gcd_le_left ((if Even (n+1) then (n+1)+1 else (n+1)-1)) hv
  rw [v_step hn,if_neg (Nat.ne_of_gt hv)]
  omega

private theorem along {n z stop : ℕ} (hn : 0<n) (hsz : stop ≤ z) (hw : (n+(u n).natAbs)=z)
    (hcop : ∀ k, n ≤ k → k < stop → Nat.Coprime ((if Even (k+1) then z+2 else z)) ((if Even (k+1) then (k+1)+1 else (k+1)-1))) :
    ∀ k, n ≤ k → k ≤ stop → (u k).natAbs=z-k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro h;omega
  | succ k hk ih =>
    intro h
    have hy := ih (by omega)
    have hp : 0<(u k).natAbs := by omega
    have hg := gcd_at (by omega : 0<k) (by omega : k+(u k).natAbs=z)
    have hh := hcop k hk (by omega)
    change ((if Even (k+1) then z+2 else z)).gcd ((if Even (k+1) then (k+1)+1 else (k+1)-1))=1 at hh
    rw [v_step (by omega),if_neg (Nat.ne_of_gt hp),hg,hh]
    omega

/-- A prime pair reached as the current index plus current value predicts
the next zero without evaluating the intermediate recurrence. -/
theorem prime_certificate {n z : ℕ} (hn : 0<n) (hv : 0<(u n).natAbs) (hw : n+(u n).natAbs=z)
    (hp : z.Prime) (hp' : (z+2).Prime) :
    (u z).natAbs=0 ∧ ∀ k, n≤k → k<z → 0<(u k).natAbs := by
  have ha := along hn (le_refl z) (show (n+(u n).natAbs)=z from hw) (by
    intro k hk hz
    split_ifs with h
    · apply hp'.coprime_iff_not_dvd.mpr
      intro hd
      have := Nat.le_of_dvd (by omega : 0<k+1+1) hd
      omega
    · apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have := Nat.le_of_dvd (by omega : 0<k+1-1) hd
      omega)
  refine ⟨by simpa using ha z (by omega) (by omega),?_⟩
  intro k hk hz
  rw [ha k hk (by omega)]
  omega

private theorem endpoint_odd {n : ℕ} (hn : 3≤n) : Odd (n+(u n).natAbs) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    simp only [Nat.odd_iff] at ih ⊢
    rw [v_step (by omega)]
    by_cases hh : (u n).natAbs=0
    · rw [if_pos hh]
      split_ifs <;> omega
    · rw [if_neg hh]
      have hb := Nat.gcd_le_left ((if Even (n+1) then (n+1)+1 else (n+1)-1)) (Nat.pos_of_ne_zero hh)
      have ho : (((u n).natAbs).gcd ((if Even (n+1) then (n+1)+1 else (n+1)-1)))%2=1 := by
        by_contra! h
        have he : 2∣((u n).natAbs).gcd ((if Even (n+1) then (n+1)+1 else (n+1)-1)) := by omega
        have h1 := (Nat.dvd_gcd_iff.mp he).1
        have h2 := (Nat.dvd_gcd_iff.mp he).2
        split_ifs at h2 <;> omega
      omega

/- An even predecessor tests a prime factor of `C` against its own
index. An odd predecessor tests a prime factor of `C+2` against its
index plus two. Thus the nonunit steps lie on arithmetic progressions. -/

private theorem hit_iff (C j : ℕ) : ((Even j ∧ ∃ p : ℕ, p.Prime ∧ p∣C ∧ p∣j) ∨ (Odd j ∧ ∃ p : ℕ, p.Prime ∧ p∣C+2 ∧ p∣j+2)) ↔ ¬Nat.Coprime ((if Even (j+1) then C+2 else C)) ((if Even (j+1) then (j+1)+1 else (j+1)-1)) := by
  rw [Nat.Prime.not_coprime_iff_dvd]
  split_ifs with h
  · have ho : Odd j := by simpa [Nat.even_add_one] using h
    simp [ho,Nat.not_even_iff_odd.mpr ho]
  · have he : Even j := by rw [Nat.even_iff] at *;omega
    simp [he,Nat.not_odd_iff_even.mpr he]

/-- Between successive hits of these progressions all intermediate values
of the original recurrence are known explicitly. -/
theorem skip {n z stop : ℕ} (hn : 0<n) (hns : n ≤ stop) (hsz : stop≤z) (h : n+(u n).natAbs=z)
    (nohits : ∀ j, n≤j → j<stop → ¬((Even j ∧ ∃ p : ℕ, p.Prime ∧ p∣z ∧ p∣j) ∨ (Odd j ∧ ∃ p : ℕ, p.Prime ∧ p∣z+2 ∧ p∣j+2))) :
    (u stop).natAbs=z-stop ∧ ∀ j, n≤j → j<stop → 0<(u j).natAbs := by
  have ha := along hn hsz (show (n+(u n).natAbs)=z from h) (by
    intro j hj hs
    by_contra hh
    exact nohits j hj hs ((hit_iff z j).mpr hh))
  exact ⟨ha stop hns le_rfl,fun j hj hj' => by have := ha j hj hj'.le;omega⟩

/- A step in the final `L` positions where the value does not decrease by one. -/

private theorem constant_endpoint {z L k : ℕ} (hz : (u z).natAbs=0) (hn : ¬(∃ j0, j0<z ∧ z≤j0+L ∧ (u j0).natAbs≠(u (j0+1)).natAbs+1))
    (hk : k≤z) (hl : z≤k+L) : (k+(u k).natAbs)=z := by
  have hc (j : ℕ) (hj : k≤j) : j≤z → (k+(u k).natAbs)=(j+(u j).natAbs) := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      intro h
      have he : (u j).natAbs=(u (j+1)).natAbs+1 := by
        by_contra hh
        exact hn ⟨j,by omega,by omega,hh⟩
      exact (ih (by omega)).trans (by omega)
  simpa [hz] using hc z hk (by omega)

private theorem regular_coprime {z L k : ℕ} (hz : (u z).natAbs=0) (hn : ¬(∃ j0, j0<z ∧ z≤j0+L ∧ (u j0).natAbs≠(u (j0+1)).natAbs+1))
    (hk : 0<k) (hk' : k<z) (hl : z≤k+L) :
    Nat.Coprime ((if Even (k+1) then z+2 else z)) ((if Even (k+1) then (k+1)+1 else (k+1)-1)) := by
  have a := constant_endpoint hz hn hk'.le hl
  have b := constant_endpoint hz hn (by omega : k+1≤z) (by omega)
  have hv : 0<(u k).natAbs := by omega
  have h := endpoint_step hk hv
  rw [a,b] at h
  change _=1
  omega

/-- A composite odd zero forces a departure from unit descent in its
last `sqrt z` positions. -/
theorem prime_or_disturbed {z : ℕ} (hz : (u z).natAbs=0) (h7 : 7≤z) :
    z.Prime ∨ (∃ j0, j0<z ∧ z≤j0+z.sqrt ∧ (u j0).natAbs≠(u (j0+1)).natAbs+1) := by
  by_cases hn : z.Prime
  · exact Or.inl hn
  right
  by_contra hd
  let d := z.minFac
  have hp : d.Prime := Nat.minFac_prime (by omega)
  have hdiv : d∣z := Nat.minFac_dvd _
  have hsq : d^2≤z := Nat.minFac_sq_le_self (by omega) hn
  have hds : d≤z.sqrt := Nat.le_sqrt.mpr (by simpa [sq] using hsq)
  have hod := endpoint_odd (n:=z) (by omega)
  rw [hz,add_zero,Nat.odd_iff] at hod
  have hd0 := hp.two_le
  have hdo : d%2=1 := by
    by_contra hh
    have ha : 2∣d := by omega
    have := ha.trans hdiv
    omega
  let j := z-d
  have hle : 2*d ≤ z := by nlinarith [Nat.mul_le_mul_right d hd0]
  have hj : j+d=z := by dsimp [j]; omega
  have hjp : 0<j := by omega
  have hcop := regular_coprime hz hd hjp (by omega) (by omega)
  have hpar : ¬Even (j+1) := by rw [Nat.even_iff];omega
  simp only [if_neg hpar,Nat.add_sub_cancel] at hcop
  have hdj : d∣j := by
    have h' : d∣j+d := hj.symm ▸ hdiv
    exact (Nat.dvd_add_iff_left (dvd_refl d)).mpr h'
  have hdg := Nat.dvd_gcd hdiv hdj
  rw [show z.gcd j=1 from hcop] at hdg
  have := Nat.le_of_dvd (by decide : 0<1) hdg
  omega

/-- If the upper member is composite, a departure from unit descent lies
among the last `2*sqrt(z+2)` steps. -/
theorem upper_prime_or_disturbed {z : ℕ} (hz : (u z).natAbs=0) (h7 : 7≤z) :
    (z+2).Prime ∨ (∃ j0, j0<z ∧ z≤j0+(2*(z+2).sqrt) ∧ (u j0).natAbs≠(u (j0+1)).natAbs+1) := by
  by_cases hn : (z+2).Prime
  · exact Or.inl hn
  right
  by_contra hd
  let d := (z+2).minFac
  have hp : d.Prime := Nat.minFac_prime (by omega)
  have hdiv : d∣z+2 := Nat.minFac_dvd _
  have hsq : d^2≤z+2 := Nat.minFac_sq_le_self (by omega) hn
  have hds : d≤(z+2).sqrt := Nat.le_sqrt.mpr (by simpa [sq] using hsq)
  have hod := endpoint_odd (n:=z) (by omega)
  rw [hz,add_zero,Nat.odd_iff] at hod
  have hd0 := hp.two_le
  have hdo : d%2=1 := by
    by_contra hh
    have ha : 2∣d := by omega
    have := ha.trans hdiv
    omega
  have hd3 : 3≤d := by omega
  have hsmall : 2*d<z := by nlinarith [Nat.mul_self_le_mul_self hd3]
  let j := z-2*d
  have hj : j+2*d=z := by dsimp [j];omega
  have hcop := regular_coprime hz hd (k:=j) (by omega) (by omega) (by omega)
  have hpar : Even (j+1) := by rw [Nat.even_iff];omega
  simp only [if_pos hpar] at hcop
  have hdj : d∣j+1+1 := by
    have h' : d∣(j+1+1)+2*d := by convert hdiv using 1;omega
    exact (Nat.dvd_add_iff_left (dvd_mul_left d 2)).mpr h'
  have hdg := Nat.dvd_gcd hdiv hdj
  rw [show (z+2).gcd (j+1+1)=1 from hcop] at hdg
  have := Nat.le_of_dvd (by decide : 0<1) hdg
  omega

private theorem mem_zeros (k : ℕ) : 1≤(Nat.nth (fun j => 1≤j ∧ u j=0) k) ∧ (u ((Nat.nth (fun j => 1≤j ∧ u j=0) k))).natAbs=0 := by
  obtain ⟨h1,h2⟩ := Nat.nth_mem_of_infinite (p:=fun j => 1≤j ∧ u j=0) zeros_infinite k
  exact ⟨h1,by simp [h2]⟩

private theorem mono_zeros : StrictMono (Nat.nth (fun j => 1≤j ∧ u j=0)) :=
  Nat.nth_strictMono (p:=fun j => 1≤j ∧ u j=0) zeros_infinite

/-- Every next zero is at most twice its predecessor plus three. -/
theorem next_zero_bound (k : ℕ) : (Nat.nth (fun j => 1≤j ∧ u j=0) (k+1)) ≤ 2*(Nat.nth (fun j => 1≤j ∧ u j=0) k)+3 := by
  obtain ⟨hp,h0⟩ := mem_zeros k
  obtain ⟨z,hl,hu,hz⟩ := first_zero hp h0
  have hmem : 1≤z ∧ u z=0 := ⟨by omega,by have := cast_v z;omega⟩
  obtain ⟨j,_,hj⟩ := Nat.exists_lt_card_nth_eq (p:=fun j => 1≤j ∧ u j=0) hmem
  change (Nat.nth (fun j => 1≤j ∧ u j=0) j)=z at hj
  have hlt : k<j := mono_zeros.lt_iff_lt.mp (by omega)
  have hle := mono_zeros.monotone (show k+1≤j by omega)
  omega

/-- The scaled zero indices always converge. Positivity of the limit is
the remaining issue in Cloitre's companion asymptotic conjecture. -/
private theorem normalized_zero_limit : ∃ c : ℝ, 0≤c ∧
    Filter.Tendsto (fun k : ℕ => ((Nat.nth (fun j => 1≤j ∧ u j=0) k):ℝ)/2^k) Filter.atTop (nhds c) := by
  let F (k : ℕ) : ℝ := (((Nat.nth (fun j => 1≤j ∧ u j=0) k):ℝ)+3)/2^k
  have hmono : Antitone F := antitone_nat_of_succ_le (fun k => by
    have hb : ((Nat.nth (fun j => 1≤j ∧ u j=0) (k+1)):ℝ)≤2*((Nat.nth (fun j => 1≤j ∧ u j=0) k):ℝ)+3 := by exact_mod_cast next_zero_bound k
    dsimp [F];rw [pow_succ];apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hb (show (0:ℝ)≤2^k by positivity)])
  have hpos (k : ℕ) : 0≤F k := by dsimp [F];positivity
  have hbb : BddBelow (Set.range F) := ⟨0,by rintro _ ⟨k,rfl⟩;exact hpos k⟩
  have ht := tendsto_atTop_ciInf hmono hbb
  have h3 : Filter.Tendsto (fun k : ℕ => (3:ℝ)/2^k) Filter.atTop (nhds 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num : (2:ℝ)⁻¹<1)).const_mul 3
    simpa [div_eq_mul_inv] using hh
  refine ⟨⨅k,F k,le_ciInf hpos,?_⟩
  convert ht.sub h3 using 1
  · funext k;dsimp [F];ring
  · simp

theorem a_zero_large {i : ℕ} (hi : 7 ≤ i) : (u (a i)).natAbs=0 ∧ 7≤a i := by
  have h := mem_zeros (i-1)
  have hl := mono_zeros.id_le (i-1)
  change i-1≤(Nat.nth (fun j => 1≤j ∧ u j=0) (i-1)) at hl
  change (u ((Nat.nth (fun j => 1≤j ∧ u j=0) (i-1)))).natAbs=0 ∧ 7≤(Nat.nth (fun j => 1≤j ∧ u j=0) (i-1))
  have h6 : 6≤(Nat.nth (fun j => 1≤j ∧ u j=0) (i-1)) := by omega
  have hh := endpoint_odd (n:=(Nat.nth (fun j => 1≤j ∧ u j=0) (i-1))) (by omega)
  rw [h.2,add_zero,Nat.odd_iff] at hh
  exact ⟨h.2,by omega⟩

private theorem upper_value {n : ℕ} (hn : 1≤n) : (u n).natAbs≤n+1 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [v_step hn]
    split_ifs <;> omega

/-- Near a reset, the excess of the index over the value bounds the gcd.
The invariant that the index and value have opposite parity prevents the
two arguments of the gcd from being equal. -/
private theorem gcd_gap {n : ℕ} (hn : 3≤n) :
    ((u n).natAbs).gcd ((if Even (n+1) then (n+1)+1 else (n+1)-1)) ≤ n+2-(u n).natAbs := by
  have hub := upper_value (n:=n) (by omega)
  have hpar := endpoint_odd (n:=n) hn
  rw [Nat.odd_iff] at hpar
  have hleft := Nat.gcd_dvd_left ((u n).natAbs) ((if Even (n+1) then (n+1)+1 else (n+1)-1))
  have hright := Nat.gcd_dvd_right ((u n).natAbs) ((if Even (n+1) then (n+1)+1 else (n+1)-1))
  split_ifs at * with h
  · have hd := Nat.dvd_sub hright hleft
    exact Nat.le_of_dvd (by omega) hd
  · by_cases hh : (u n).natAbs ≤ n
    · have hne : (u n).natAbs<n := by omega
      have hd := Nat.dvd_sub hright hleft
      have hl := Nat.le_of_dvd (show 0<n+1-1-(u n).natAbs by omega) hd
      omega
    · have he : (u n).natAbs=n+1 := by omega
      have hg : (n+1).gcd n=1 := by rw [Nat.add_comm,Nat.gcd_add_self_left];simp
      simp [he,hg]

private theorem deficit_step {n : ℕ} (hn : 3≤n) : ((n+1)+3-(u (n+1)).natAbs)≤2*(n+3-(u n).natAbs) := by
  have hu := upper_value (n:=n) (by omega)
  have hg := gcd_gap hn
  rw [v_step (by omega)]
  split_ifs at * <;> omega

/-- Distinct zero indices beyond the initial even zero have a logarithmic
separation. In particular, bounded gaps cannot persist. -/
theorem zero_gap {z y : ℕ} (hz3 : 3≤z) (hz : (u z).natAbs=0) (hy : (u y).natAbs=0) (hzy : z<y) :
    y+3 ≤ 2^(y-z) := by
  have hodd := endpoint_odd hz3
  rw [hz,add_zero,Nat.odd_iff] at hodd
  have hstart : ((z+1)+3-(u (z+1)).natAbs)=2 := by
    rw [v_step (by omega),if_pos hz]
    have he : Even (z+1) := by rw [Nat.even_iff];omega
    simp [he]
  have hi (n : ℕ) : ((z+1+n)+3-(u (z+1+n)).natAbs)≤2^(n+1) := by
    induction n with
    | zero => simpa using hstart.le
    | succ n ih =>
      have h := deficit_step (n:=z+1+n) (by omega)
      rw [pow_succ]
      simpa [Nat.add_assoc,Nat.mul_comm] using h.trans (Nat.mul_le_mul_left 2 ih)
  have h := hi (y-(z+1))
  rw [show z+1+(y-(z+1))=y by omega,show y-(z+1)+1=y-z by omega] at h
  simpa [hy] using h

/-- The gaps between the enumerated zero indices tend to infinity. -/
theorem gaps_tend_to_infinity :
    Filter.Tendsto (fun k : ℕ => (Nat.nth (fun j => 1≤j ∧ u j=0) (k+1))-(Nat.nth (fun j => 1≤j ∧ u j=0) k)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  rw [Filter.eventually_atTop]
  refine ⟨max 3 (2^B),?_⟩
  intro k hk
  have hZ := mono_zeros.id_le k
  have hY := mono_zeros.id_le (k+1)
  change k≤(Nat.nth (fun j => 1≤j ∧ u j=0) k) at hZ
  change k+1≤(Nat.nth (fun j => 1≤j ∧ u j=0) (k+1)) at hY
  have hlt := mono_zeros (show k<k+1 by omega)
  have h := zero_gap (by omega : 3≤(Nat.nth (fun j => 1≤j ∧ u j=0) k)) (mem_zeros k).2 (mem_zeros (k+1)).2 hlt
  by_contra! hsmall
  have hp := Nat.pow_le_pow_right (by decide : 0<2) (show (Nat.nth (fun j => 1≤j ∧ u j=0) (k+1))-(Nat.nth (fun j => 1≤j ∧ u j=0) k)≤B by omega)
  omega

private theorem count_bound (B : ℕ) : ∃ K : ℕ, ∀ N : ℕ, B*(Nat.count (fun j => 1≤j ∧ u j=0) N)≤N+B*(K+1) := by
  obtain ⟨K,hK⟩ := (Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp gaps_tend_to_infinity) B))
  refine ⟨K,?_⟩
  have hg (j : ℕ) : B*j≤(Nat.nth (fun j => 1≤j ∧ u j=0) (K+j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := hK (K+j) (by omega)
      have hm : (Nat.nth (fun j => 1≤j ∧ u j=0) (K+j))<(Nat.nth (fun j => 1≤j ∧ u j=0) (K+j+1)) := mono_zeros (by omega)
      rw [Nat.mul_succ,←Nat.add_assoc]
      omega
  intro N
  by_cases hh : (Nat.count (fun j => 1≤j ∧ u j=0) N) ≤ K+1
  · exact (Nat.mul_le_mul_left B hh).trans (by omega)
  have hl := Nat.nth_lt_of_lt_count (p:=fun j => 1≤j ∧ u j=0)
    (n:=N) (k:=(Nat.count (fun j => 1≤j ∧ u j=0) N)-1) (show (Nat.count (fun j => 1≤j ∧ u j=0) N)-1<(Nat.count (fun j => 1≤j ∧ u j=0) N) by omega)
  change (Nat.nth (fun j => 1≤j ∧ u j=0) ((Nat.count (fun j => 1≤j ∧ u j=0) N)-1))<N at hl
  have hb := hg ((Nat.count (fun j => 1≤j ∧ u j=0) N)-1-K)
  rw [show K+((Nat.count (fun j => 1≤j ∧ u j=0) N)-1-K)=(Nat.count (fun j => 1≤j ∧ u j=0) N)-1 by omega] at hb
  have he : B*((Nat.count (fun j => 1≤j ∧ u j=0) N)-1-K)+B*(K+1)=B*(Nat.count (fun j => 1≤j ∧ u j=0) N) := by rw [←Nat.mul_add];congr 1;omega
  omega

/-- The unconditional density of zeros of the original gcd recurrence is zero. -/
theorem zero_density : Filter.Tendsto (fun N : ℕ => ((Nat.count (fun j => 1≤j ∧ u j=0) N):ℝ)/N) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B,hB⟩ := exists_nat_gt (2/ε)
  have hB' : (2:ℝ)<ε*B := by rw [div_lt_iff₀ hε] at hB;linarith
  have hBp : (0:ℝ)<B := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hε.le h]
  obtain ⟨K,hK⟩ := count_bound B
  rw [Filter.eventually_atTop]
  refine ⟨max 1 (B*(K+1)),?_⟩
  intro N hN
  have hpN : 0<N := by omega
  have hpR : (0:ℝ)<N := by exact_mod_cast hpN
  have hh : B*(Nat.count (fun j => 1≤j ∧ u j=0) N)≤2*N := by have := hK N;omega
  have hr : (B:ℝ)*((Nat.count (fun j => 1≤j ∧ u j=0) N):ℝ)≤2*N := by exact_mod_cast hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ hpR]
  have h := mul_lt_mul_of_pos_right hB' hpR
  nlinarith only [hr,h,mul_pos hBp hpR,hBp]

theorem source_scaled_limit : ∃ c : ℝ, 0 ≤ c ∧
    Filter.Tendsto (fun k : ℕ => (a k:ℝ)/2^k) Filter.atTop (nhds c) := by
  obtain ⟨c,hc,ht⟩ := normalized_zero_limit
  refine ⟨c/2,by positivity,(Filter.tendsto_add_atTop_iff_nat 1).1 ?_⟩
  convert ht.div_const 2 using 1
  funext k
  simp [a,pow_succ]
  ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem seventh : a 7=107 := by
  let P := fun j : ℕ => 1≤j ∧ u j=0
  have hz : P 107 := by decide
  have hc : Nat.count P 107=6 := by decide
  change Nat.nth P 6=107
  rw [←hc]
  exact Nat.nth_count hz

theorem seventh_lower {i : ℕ} (hi : 7 ≤ i) : 107≤a i := by
  rw [←seventh]
  exact mono_zeros.monotone (show 7-1 ≤ i-1 by omega)

private theorem shifted_multiple (d k b : ℕ) (hd : 0 < d) :
    ∃ j, k < j ∧ j ≤ k+2*d ∧ 2*d∣j+b := by
  let m := 2*d
  let q := (k+b)/m
  have hm : 0 < m := by dsimp [m];omega
  have he := Nat.mod_add_div (k+b) m
  have hr := Nat.mod_lt (k+b) hm
  change (k+b)%m+m*q=k+b at he
  let t := m*(q+1)
  have ht : t=m*q+m := by dsimp [t];ring
  refine ⟨t-b,by omega,?_,?_⟩
  · change t-b ≤ k+m;omega
  · exact ⟨q+1,by change t-b+b=t;omega⟩

/-- Every non-twin odd endpoint has a prospective nonunit step in any
interval of this length. -/
private theorem short_hit {C : ℕ} (hC : 7 ≤ C) (ho : Odd C)
    (hbad : ¬(C.Prime ∧ (C+2).Prime)) (k : ℕ) :
    ∃ j, k < j ∧ j ≤ k+2*(C+2).sqrt ∧ ((Even j ∧ ∃ p : ℕ, p.Prime ∧ p∣C ∧ p∣j) ∨ (Odd j ∧ ∃ p : ℕ, p.Prime ∧ p∣C+2 ∧ p∣j+2)) := by
  by_cases hp : C.Prime
  · have hn : ¬(C+2).Prime := fun hh => hbad ⟨hp,hh⟩
    let d := (C+2).minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hdiv : d∣C+2 := Nat.minFac_dvd _
    have hsq : d ≤ (C+2).sqrt := Nat.le_sqrt.mpr (by simpa [sq] using (Nat.minFac_sq_le_self (by omega : 0 < C+2) hn))
    have oddC := Nat.odd_iff.mp ho
    have oddd : d%2=1 := by
      by_contra hh
      have h2 : 2∣d := by omega
      have := h2.trans hdiv
      omega
    obtain ⟨j,hl,hu,hm⟩ := shifted_multiple d k (d+2) hd.pos
    have he : 2∣j+(d+2) := (dvd_mul_right 2 d).trans hm
    have hdd : d∣j+(d+2) := (dvd_mul_left d 2).trans hm
    have hdj : d∣j+2 := (Nat.dvd_add_iff_left (dvd_refl d)).mpr (by simpa [Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using hdd)
    exact ⟨j,hl,by omega,Or.inr ⟨Nat.odd_iff.mpr (by omega),d,hd,hdiv,hdj⟩⟩
  · let d := C.minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hdiv : d∣C := Nat.minFac_dvd _
    have hsq0 : d ≤ C.sqrt := Nat.le_sqrt.mpr (by simpa [sq] using (Nat.minFac_sq_le_self (by omega : 0 < C) hp))
    have hsq := hsq0.trans (Nat.sqrt_le_sqrt (by omega : C ≤ C+2))
    obtain ⟨j,hl,hu,hm⟩ := shifted_multiple d k 0 hd.pos
    simp only [Nat.add_zero] at hm
    have h2 := (dvd_mul_right 2 d).trans hm
    have hdd := (dvd_mul_left d 2).trans hm
    exact ⟨j,hl,by omega,Or.inl ⟨Nat.even_iff.mpr (by omega),d,hd,hdiv,hdd⟩⟩

private theorem endpoint_anti {s y : ℕ} (hs : 0 < s)
    (hpos : ∀ j, s ≤ j → j < y → 0 < (u j).natAbs) {a b : ℕ} (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ y) :
    (b+(u b).natAbs)  ≤  (a+(u a).natAbs) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have hv := hpos j (by omega) (by omega)
    have h := endpoint_step (by omega : 0 < j) hv
    have h0 := Nat.gcd_pos_of_pos_right ((if Even (j+1) then ((j+(u j).natAbs))+2 else ((j+(u j).natAbs)))) (show 0 < (if Even (j+1) then (j+1)+1 else (j+1)-1) by
      split_ifs <;> omega)
    have hle := ih (by omega)
    omega

private theorem block_drop {s y C₀ : ℕ} (hs : 3 ≤ s) (hy : (u y).natAbs=0) (hy7 : 7 ≤ y)
    (hpos : ∀ j, s ≤ j → j < y → 0 < (u j).natAbs) (hC : (s+(u s).natAbs) ≤ C₀)
    (hbad : ¬(y.Prime ∧ (y+2).Prime)) (hend : s+(2*(C₀+2).sqrt+1) ≤ y) :
    ((s+(2*(C₀+2).sqrt+1))+(u (s+(2*(C₀+2).sqrt+1))).natAbs)+2  ≤  (s+(u s).natAbs) := by
  let W := 2*(C₀+2).sqrt+1
  let C := (s+(u s).natAbs)
  have hw : 0 < W := by dsimp [W];omega
  have hend' : s+W ≤ y := hend
  have hry : (y+(u y).natAbs)=y := by simp [hy]
  have hys := endpoint_anti (by omega : 0 < s) hpos le_rfl (show s ≤ y by omega) le_rfl
  rw [hry] at hys
  have hnot : ¬(C.Prime ∧ (C+2).Prime) := by
    intro ⟨hp,hp'⟩
    obtain ⟨_,hpre⟩ := prime_certificate (n:=s) (z:=C) (by omega) (hpos s le_rfl (by omega))
      (show s+(u s).natAbs=C from rfl) hp hp'
    have he : C=y := by
      by_contra! hh
      have ht := hpre y (by omega) (by change y < (s+(u s).natAbs);omega)
      omega
    exact hbad (he ▸ ⟨hp,hp'⟩)
  have hco := endpoint_odd hs
  change Odd C at hco
  obtain ⟨j,hl,hu,hreal⟩ := short_hit (C:=C) (by change 7 ≤ (s+(u s).natAbs);omega) hco hnot s
  have hsqrt := Nat.sqrt_le_sqrt (Nat.add_le_add_right hC 2)
  have hj : j < s+W := by dsimp [C,W] at *;omega
  have ha := endpoint_anti (by omega : 0 < s) hpos le_rfl (show s ≤ s+W by omega) hend'
  have ho := endpoint_odd (n:=s+W) (by omega)
  change Odd (((s+W)+(u (s+W)).natAbs)) at ho
  rw [Nat.odd_iff] at ho hco
  change ((s+W)+(u (s+W)).natAbs)+2  ≤  C
  by_contra! hlt
  have hEq : ((s+W)+(u (s+W)).natAbs)=C := by change ((s+W)+(u (s+W)).natAbs) ≤ C at ha;omega
  have h1a := endpoint_anti (by omega : 0 < s) hpos le_rfl (show s ≤ j by omega) (by omega)
  have h1b := endpoint_anti (by omega : 0 < s) hpos (a:=j) (by omega) (b:=s+W) (by omega) hend'
  have h2a := endpoint_anti (by omega : 0 < s) hpos le_rfl (show s ≤ j+1 by omega) (by omega)
  have h2b := endpoint_anti (by omega : 0 < s) hpos (a:=j+1) (by omega) (b:=s+W) (by omega) hend'
  change (j+(u j).natAbs) ≤ C at h1a
  change ((j+1)+(u (j+1)).natAbs) ≤ C at h2a
  have he1 : (j+(u j).natAbs)=C := by omega
  have he2 : ((j+1)+(u (j+1)).natAbs)=C := by omega
  have h := endpoint_step (by omega : 0 < j) (hpos j (by omega) (by omega))
  rw [he1,he2] at h
  apply (hit_iff C j).mp hreal
  change _=1
  omega

/-- If a pair of consecutive zeros ends at a non-twin, the available
doubling error pays for every full block with no twin endpoint. -/
theorem bad_gap_bound {x y : ℕ} (hx : 3 ≤ x) (hxy : x < y) (hy7 : 7 ≤ y)
    (hx0 : (u x).natAbs=0) (hy0 : (u y).natAbs=0) (hpos : ∀ j, x < j → j < y → 0 < (u j).natAbs)
    (hbad : ¬(y.Prime ∧ (y+2).Prime)) :
    y-(x+1) < ((2*x+3-y)/2+1)*(2*(2*x+5).sqrt+1) := by
  let s := x+1
  let C := 2*x+3
  let W := 2*(C+2).sqrt+1
  have hs : 3 ≤ s := by dsimp [s];omega
  have hw : 0 < W := by dsimp [W];omega
  have hsy : s ≤ y := by dsimp [s];omega
  have hreg : ∀ j, s ≤ j → j < y → 0 < (u j).natAbs := fun j hj hy => hpos j (by dsimp [s] at hj;omega) hy
  have hyw : (y+(u y).natAbs)=y := by simp [hy0]
  have hsC : (s+(u s).natAbs)=C := by
    have ho := endpoint_odd hx
    rw [hx0,add_zero,Nat.odd_iff] at ho
    have he : Even (x+1) := by rw [Nat.even_iff];omega
    simp [s,C,v_step (by omega : 0 < x),hx0,he]
    omega
  have hys := endpoint_anti (by omega : 0 < s) hreg le_rfl hsy le_rfl
  rw [hyw,hsC] at hys
  have hc (t : ℕ) (ht : s+t*W ≤ y) : ((s+t*W)+(u (s+t*W)).natAbs)+2*t ≤ C := by
    induction t with
    | zero => simpa using hsC.le
    | succ t ih =>
      have he : s+(t+1)*W=s+t*W+W := by ring
      have hnow : s+t*W ≤ y := by omega
      have hprev := ih hnow
      have he' := block_drop (s:=s+t*W) (y:=y) (C₀:=C) (by omega) hy0 hy7
        (fun j hj h => hreg j (by omega) h) (by omega) hbad (by change s+t*W+W ≤ y;omega)
      change ((s+t*W+W)+(u (s+t*W+W)).natAbs)+2 ≤ ((s+t*W)+(u (s+t*W)).natAbs) at he'
      rw [he]
      omega
  let r := (C-y)/2+1
  have hfin : y-s < r*W := by
    by_contra! hh
    have hr : s+r*W ≤ y := by omega
    have hlow := endpoint_anti (by omega : 0 < s) hreg (a:=s+r*W) (by omega) hr le_rfl
    rw [hyw] at hlow
    have hhi := hc r hr
    have hcost : C-y < 2*r := by dsimp [r];omega
    omega
  simpa [r,W,C,s,show 2*x+3+2=2*x+5 by omega] using hfin

/-- An explicit square-root-scale certificate using only two consecutive
zero indices. -/
theorem twin_of_small_error {x y : ℕ} (hx : 3 ≤ x) (hxy : x < y) (hy7 : 7 ≤ y)
    (hx0 : (u x).natAbs=0) (hy0 : (u y).natAbs=0) (hpos : ∀ j, x < j → j < y → 0 < (u j).natAbs)
    (hclose : 64*(2*x+3-y+2)^2 ≤ x) : y.Prime ∧ (y+2).Prime := by
  by_contra bad
  have hb := bad_gap_bound hx hxy hy7 hx0 hy0 hpos bad
  let d := 2*x+3-y
  let m := d/2+1
  let R := (2*x+5).sqrt
  let W := 2*R+1
  change 64*(d+2)^2 ≤ x at hclose
  change y-(x+1) < m*W at hb
  have hx0' : 256 ≤ x := by
    have hh := Nat.pow_le_pow_left (show 2 ≤ d+2 by omega) 2
    norm_num at hh
    omega
  have hdx : 4*d ≤ x := by nlinarith [sq_nonneg d]
  have hld : 3*x ≤ 4*(y-(x+1)) := by dsimp [d] at hdx;omega
  have hR := Nat.sqrt_le (2*x+5)
  change R*R ≤ 2*x+5 at hR
  have hW : W^2 ≤ 32*x := by
    have hR' : 2*R ≤ R^2+1 := by nlinarith [sq_nonneg ((R:ℤ)-1)]
    dsimp [W]
    nlinarith only [hR,hR',hx0']
  have hms : m^2 ≤ (d+2)^2 := by
    apply Nat.pow_le_pow_left
    dsimp [m];omega
  have hM : 64*m^2 ≤ x := by omega
  have hprod := Nat.mul_le_mul hW hM
  have hstrict : 3*x < 4*(m*W) := by omega
  have hs := Nat.pow_lt_pow_left hstrict (by decide : 2≠0)
  nlinarith only [hprod,hs]

private theorem adjacent_pair {i : ℕ} (hi : 7 ≤ i) :
    ∃ x, 3 ≤ x ∧ x < a i ∧ (u x).natAbs=0 ∧ ∀ j, x < j → j < a i → 0 < (u j).natAbs := by
  let k := i-2
  have hki : i-1=k+1 := by dsimp [k];omega
  have hy : a i=(Nat.nth (fun j => 1≤j ∧ u j=0) (k+1)) := by dsimp [a];rw [hki]
  have hk := mono_zeros.id_le k
  change k ≤ (Nat.nth (fun j => 1≤j ∧ u j=0) k) at hk
  have hk3 : 3 ≤ k := by dsimp [k];omega
  refine ⟨(Nat.nth (fun j => 1≤j ∧ u j=0) k),by omega,by rw [hy];exact mono_zeros (by omega),
    (mem_zeros k).2,?_⟩
  intro j hl hu
  by_contra! hn
  have hmem : 1 ≤ j ∧ u j=0 := ⟨by omega,by have := cast_v j;omega⟩
  obtain ⟨m,_,hm⟩ := Nat.exists_lt_card_nth_eq (p:=fun j => 1≤j ∧ u j=0) hmem
  change (Nat.nth (fun j => 1≤j ∧ u j=0) m)=j at hm
  rw [←hm] at hl hu
  rw [hy] at hu
  have h1 := mono_zeros.lt_iff_lt.mp hl
  have h2 := mono_zeros.lt_iff_lt.mp hu
  omega


end Cloitre

namespace OMA.R_oeis_a186265_R2
open OMA.S_oeis_a186265 Cloitre

/-- The lower member in the remaining long-error, short-terminal-run cases. -/
def H1 : Prop :=
  ∀ x y : ℕ, 3 ≤ x → 107 ≤ y → x < y → u x = 0 → u y = 0 →
    (∀ j, x < j → j < y → u j ≠ 0) →
    y-(x+1) < ((2*x+3-y)/2+1)*(2*(2*x+5).sqrt+1) →
    (∃ j, j < y ∧ y ≤ j + y.sqrt ∧ (u j).natAbs ≠ (u (j+1)).natAbs + 1) →
    y.Prime

/-- The upper member in the remaining long-error, short-terminal-run cases. -/
def H2 : Prop :=
  ∀ x y : ℕ, 3 ≤ x → 107 ≤ y → x < y → u x = 0 → u y = 0 →
    (∀ j, x < j → j < y → u j ≠ 0) →
    y-(x+1) < ((2*x+3-y)/2+1)*(2*(2*x+5).sqrt+1) →
    (∃ j, j < y ∧ y ≤ j + 2*(y+2).sqrt ∧ (u j).natAbs ≠ (u (j+1)).natAbs + 1) →
    (y+2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186265.main := by
  intro lower upper i hi
  obtain ⟨hy,h7⟩ := a_zero_large hi
  have h107 := seventh_lower hi
  have h0 : u (a i)=0 := by simpa using hy
  obtain ⟨x,hx,hxy,hx0,hpos⟩ := Cloitre.adjacent_pair hi
  have hx' : u x=0 := by simpa using hx0
  have hpos' : ∀ j, x < j → j < a i → u j ≠ 0 := by
    intro j hj hy h0'
    simpa [h0'] using hpos j hj hy
  by_cases good : (a i).Prime ∧ (a i+2).Prime
  · exact good
  have error := bad_gap_bound hx hxy h7 hx0 hy hpos good
  exact ⟨(prime_or_disturbed hy h7).elim id (lower x (a i) hx h107 hxy hx' h0 hpos' error),
    (upper_prime_or_disturbed hy h7).elim id (upper x (a i) hx h107 hxy hx' h0 hpos' error)⟩

end OMA.R_oeis_a186265_R2
