import OMAReductions.R_oeis_a216468_R1

/-!
Seven prime terms force the starting term to be seven or the difference to be
a multiple of 210. In the latter case we sieve the six terms simultaneously.
The wheel with primes 11, 13, 17 and 19 has 5005 admissible residues per 46189.
In the interior a rejected step counts once, at its least prime factor.
-/

namespace OMA.R_oeis_a216468_R1_H2_R1
open Finset

/-- Complete-period wheel density for any set of primes greater than seven. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (b : ℕ), (∀ l ∈ S, l.Prime ∧ 7 < l ∧ ¬ l ∣ b) →
    ((range (∏ l ∈ S, l)).filter (fun t => ∀ l ∈ S, ∀ i : Fin 6,
      ¬ (210*(i.val+1)*t ≡ b [MOD l]))).card = ∏ l ∈ S, (l-6)

/-- Unless a boundary progression suffices, the least prime factors above 19
must account for fewer steps than the explicitly counted wheel survivors. -/
def H2 : Prop :=
  ∀ p : ℕ, 198702899 < p → p.Prime →
    let X := (p-(p.sqrt+1))/1260
    let K (j : ℕ) := (∏ i : Fin 6, (p-(i.val+1)*(210*(j+1)))).minFac
    let good (t : ℕ) := ∀ l ∈ ({11,13,17,19} : Finset ℕ), ∀ i : Fin 6,
      ¬ (210*(i.val+1)*t ≡ p [MOD l])
    (p%180 = 7 ∧ ∀ i : Fin 6, (p-(i.val+1)*(30*(p/180))).Prime) ∨
    (∃ u ∈ Icc (X+1) (p/1260), ∀ i : Fin 6, (p-(i.val+1)*(210*u)).Prime) ∨
    (∑ l ∈ (Nat.primesLE p.sqrt).filter (19 < ·), ((range X).filter (fun j => K j = l)).card) <
       X/46189*5005+((range (X%46189)).filter (fun j => good (j+1))).card

/-- The exceptional progression for a step not divisible by seven must start at seven. -/
theorem seven_divides_or_starts {p t : ℕ} (hp : p.Prime) (large : 7 < p)
    (bound : 180*t ≤ p) (pr : ∀ i ∈ Icc 1 6, (p-i*(30*t)).Prime) : 7 ∣ t ∨ p = 180*t+7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_contra! h
  obtain ⟨ht7, start⟩ := h
  have bp : (p : ZMod 7) ≠ 0 := by
    intro z
    have eq := (hp.eq_one_or_self_of_dvd _ ((ZMod.natCast_eq_zero_iff ..).mp z)).resolve_left (by decide)
    omega
  have dt : (30*(t : ZMod 7)) ≠ 0 := mul_ne_zero (by decide) (fun z => ht7 ((ZMod.natCast_eq_zero_iff ..).mp z))
  let x : ZMod 7 := (p : ZMod 7)/(30*(t : ZMod 7))
  have lt7 := ZMod.val_lt x
  have positive : 0 < x.val := by
    by_contra! e
    exact (div_ne_zero bp dt) ((ZMod.val_eq_zero _).mp (by omega : x.val = 0))
  have xb : x.val*(30*t) ≤ p := (Nat.mul_le_mul_right _ (show x.val ≤ 6 by omega)).trans (by omega)
  have d : 7 ∣ p-x.val*(30*t) := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_sub xb, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show x*(30*t) = (p : ZMod 7) from div_mul_cancel₀ _ dt, sub_self]
  have eq := ((pr x.val (mem_Icc.mpr ⟨positive,by omega⟩)).eq_one_or_self_of_dvd _ d).resolve_left (by decide)
  by_cases last : x.val = 6
  · rw [last] at eq; omega
  · have next := Nat.mul_le_mul_right (30*t) (show x.val+1 ≤ 6 by omega)
    rw [Nat.add_mul,one_mul] at next
    omega

theorem seven_form {p : ℕ} (hp : p.Prime) (big : 7 < p) :
    (∃ t ∈ Icc 1 (p/180), ∀ i ∈ Icc 1 6, (p-i*(30*t)).Prime) ↔
    (p%180 = 7 ∧ ∀ i : Fin 6, (p-(i.val+1)*(30*(p/180))).Prime) ∨
    ∃ u ∈ Icc 1 (p/1260), ∀ i : Fin 6, (p-(i.val+1)*(210*u)).Prime := by
  have indices (d : ℕ) : (∀ i ∈ Icc 1 6, (p-i*d).Prime) ↔ ∀ i : Fin 6, (p-(i.val+1)*d).Prime := by
    constructor
    · intro h i; exact h _ (mem_Icc.mpr ⟨by omega, by omega⟩)
    · intro h i hi
      obtain ⟨h1,h6⟩ := mem_Icc.mp hi
      simpa [show i-1+1=i by omega] using h ⟨i-1,by omega⟩
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨t0,thi⟩ := mem_Icc.mp ht
    rcases seven_divides_or_starts hp (by omega) (by omega) h with ⟨u,rfl⟩ | endpt
    · right; exact ⟨u, mem_Icc.mpr ⟨by omega,by omega⟩, by simpa [← Nat.mul_assoc] using (indices _).mp h⟩
    · left; exact ⟨by omega, by simpa [show p/180=t by omega] using (indices _).mp h⟩
  · rintro (⟨rem,term⟩ | ⟨u,hu,term⟩)
    · exact ⟨p/180, mem_Icc.mpr ⟨by omega,le_rfl⟩,(indices _).mpr term⟩
    · obtain ⟨u0,ub⟩ := mem_Icc.mp hu
      exact ⟨7*u, mem_Icc.mpr ⟨by omega,by omega⟩,(indices _).mpr (by simpa [← Nat.mul_assoc] using term)⟩

/-- Positive representatives of a periodic predicate in a truncated interval. -/
theorem periodic_count (P : ℕ → Prop) [DecidablePred P] (W X : ℕ)
    (period : ∀ t, P (t+W) ↔ P t) :
    ((range X).filter fun j => P (j+1)).card = (X/W)*((range W).filter P).card +
      ((range (X%W)).filter fun j => P (j+1)).card := by
  let f (t : ℕ) : ℕ := if P t then 1 else 0
  have periodic (t : ℕ) : f (t+W) = f t := by simp only [f, period t]
  have shifted : (∑ j ∈ range W, f (j+1)) = ∑ j ∈ range W, f j := by
    have e := Finset.sum_range_succ' f W
    rw [Finset.sum_range_succ] at e
    have zero := periodic 0
    simp only [zero_add] at zero
    omega
  have blocks (a r : ℕ) : (∑ j ∈ range (a*W+r), f (j+1)) =
      a*(∑ j ∈ range W, f j) + ∑ j ∈ range r, f (j+1) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show (a+1)*W+r = W+(a*W+r) by ring,Finset.sum_range_add,shifted]
      simp_rw [show ∀ j, W+j+1 = (j+1)+W by intro; omega, periodic, ih, Nat.succ_mul]
      omega
  have toCard (n : ℕ) : (∑ j ∈ range n, f (j+1)) = ((range n).filter fun j => P (j+1)).card := by simp [f,Finset.sum_boole]
  have toPeriod : (∑ j ∈ range W, f j) = ((range W).filter P).card := by simp [f,Finset.sum_boole]
  have h := blocks (X/W) (X%W)
  rw [Nat.div_add_mod' X W,toCard,toPeriod,toCard] at h
  exact h

/-- In the interior all six terms exceed √p. Their least prime divisor
identifies both the small wheel and full simultaneous primality. -/
theorem first_factor {p u : ℕ} (hp : p.Prime) (big : 19 < p)
    (ub : u ≤ (p-(p.sqrt+1))/1260) :
    let T (i : Fin 6) := p-(i.val+1)*(210*u)
    let K := (∏ i, T i).minFac
    ((∀ l ∈ ({11,13,17,19} : Finset ℕ), ∀ i : Fin 6, ¬ (210*(i.val+1)*u ≡ p [MOD l])) ↔ 19 < K) ∧
    ((∀ i, (T i).Prime) ↔ p.sqrt < K) ∧ K.Prime := by
  let T (i : Fin 6) := p-(i.val+1)*(210*u)
  let K := (∏ i, T i).minFac
  let S : Finset ℕ := {11,13,17,19}
  have ps := Nat.sqrt_lt_self (by omega : 1 < p)
  have ps1 : 1 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have sz (i : Fin 6) : (i.val+1)*(210*u) ≤ 1260*u := by
    calc _ ≤ 6*(210*u) := Nat.mul_le_mul_right _ (by omega)
         _ = _ := by ring
  have interior (i : Fin 6) : p.sqrt < T i := by dsimp [T]; have := sz i; omega
  have one : (∏ i, T i) ≠ 1 := by
    intro h
    have d := dvd_prod_of_mem T (mem_univ (0 : Fin 6))
    rw [h,Nat.dvd_one] at d
    have := interior 0
    omega
  have primeK : K.Prime := Nat.minFac_prime one
  have detect (l : ℕ) (i : Fin 6) : (210*(i.val+1)*u ≡ p [MOD l]) ↔ l ∣ T i := by
    rw [show 210*(i.val+1)*u = (i.val+1)*(210*u) by ring]
    exact Nat.modEq_iff_dvd' (by have := sz i; omega)
  have sift (z : ℕ) : z < K ↔ ∀ l ∈ Nat.primesLE z, ∀ i : Fin 6, ¬ (210*(i.val+1)*u ≡ p [MOD l]) := by
    constructor
    · intro large l hl i hit
      obtain ⟨lz,pl⟩ := Nat.mem_primesLE.mp hl
      have dv := ((detect l i).mp hit).trans (dvd_prod_of_mem T (mem_univ i))
      exact (not_lt_of_ge (Nat.minFac_le_of_dvd pl.two_le dv)) (lz.trans_lt large)
    · intro avoid
      by_contra! e
      have div : K ∣ ∏ i, T i := Nat.minFac_dvd _
      obtain ⟨i,_,hit⟩ := (Nat.prime_iff.mp primeK).exists_mem_finset_dvd div
      exact avoid _ (Nat.mem_primesLE.mpr ⟨e,primeK⟩) i ((detect _ i).mpr hit)
  have small (l : ℕ) (h : l ≤ 19) (hl : l.Prime) : l ∣ 210 ∨ l ∈ S :=
    (show ∀ i : Fin 20, i.val.Prime → i.val ∣ 210 ∨ i.val ∈ ({11,13,17,19}:Finset ℕ) by decide) ⟨l,by omega⟩ hl
  have sPrime : ∀ l ∈ S, l.Prime ∧ l ≤ 19 := by decide
  refine ⟨?_, ?_, primeK⟩
  · rw [sift]
    constructor
    · intro good l hl i
      obtain ⟨h,pl⟩ := Nat.mem_primesLE.mp hl
      rcases small l h pl with d | ls
      · intro hit
        have dv : l ∣ 210*(i.val+1)*u := (d.mul_right _).trans (dvd_mul_right _ _)
        have lp := Nat.modEq_zero_iff_dvd.mp (hit.symm.trans (Nat.modEq_zero_iff_dvd.mpr dv))
        have := (hp.eq_one_or_self_of_dvd _ lp).resolve_left pl.ne_one
        omega
      · exact good l ls i
    · intro good l hl i
      exact good l (Nat.mem_primesLE.mpr ⟨(sPrime l hl).2,(sPrime l hl).1⟩) i
  · change (∀ i, (T i).Prime) ↔ p.sqrt < K
    rw [sift]
    constructor
    · intro allPrime l hl i hit
      obtain ⟨lz,pl⟩ := Nat.mem_primesLE.mp hl
      have eq := ((allPrime i).eq_one_or_self_of_dvd _ ((detect l i).mp hit)).resolve_left pl.ne_one
      have := interior i
      omega
    · intro avoid i
      by_contra bad
      have := interior i
      have pr := Nat.minFac_prime (show T i ≠ 1 by omega)
      have sq := Nat.minFac_sq_le_self (n := T i) ((Nat.zero_le _).trans_lt (interior i)) bad
      have bnd : (T i).minFac ≤ p.sqrt := Nat.le_sqrt'.mpr (sq.trans (Nat.sub_le _ _))
      exact avoid _ (Nat.mem_primesLE.mpr ⟨bnd,pr⟩) i ((detect _ i).mpr (Nat.minFac_dvd _))

/-- Count the complete periods and the final partial period of the four-prime wheel. -/
theorem wheel_interval (density : H1) {p : ℕ} (hp : p.Prime) (big : 19 < p) (X : ℕ) :
    let good (t : ℕ) := ∀ l ∈ ({11,13,17,19} : Finset ℕ), ∀ i : Fin 6,
      ¬ (210*(i.val+1)*t ≡ p [MOD l])
    ((range X).filter (fun j => good (j+1))).card = X/46189*5005+
      ((range (X%46189)).filter (fun j => good (j+1))).card := by
  let S : Finset ℕ := {11,13,17,19}
  let P (t : ℕ) := ∀ l ∈ S, ∀ i : Fin 6, ¬ (210*(i.val+1)*t ≡ p [MOD l])
  have entries : ∀ l ∈ S, l.Prime ∧ 7 < l ∧ l ≤ 19 ∧ l ∣ 46189 := by decide
  have cert := density S p (by
    intro l hl
    obtain ⟨pr,seven,nineteen,_⟩ := entries l hl
    refine ⟨pr,seven,fun d => ?_⟩
    have := (hp.eq_one_or_self_of_dvd _ d).resolve_left pr.ne_one
    omega)
  have modulus : ∏ l ∈ S, l = 46189 := by decide
  have count : ∏ l ∈ S, (l-6) = 5005 := by decide
  rw [modulus,count] at cert
  have step (t : ℕ) (l : ℕ) (hl : l ∈ S) (i : Fin 6) :
      210*(i.val+1)*(t+46189) ≡ 210*(i.val+1)*t [MOD l] := by
    apply Nat.ModEq.mul_left
    simpa using (Nat.modEq_zero_iff_dvd.mpr (entries l hl).2.2.2).add_left t
  have period (t : ℕ) : P (t+46189) ↔ P t := by
    constructor <;> intro h l hl i forbidden
    · exact h l hl i ((step t l hl i).trans forbidden)
    · exact h l hl i ((step t l hl i).symm.trans forbidden)
  change ((range X).filter (fun j => P (j+1))).card = _
  rw [periodic_count P 46189 X period]
  rw [show ((range 46189).filter P).card = 5005 from cert]

/-- Every prime above the proposed limit has at least 15015 interior steps
passing every prime through 19. -/
theorem survivors_lower (density : H1) {p : ℕ} (hp : p.Prime) (big : 198702899 < p) :
    let X := (p-(p.sqrt+1))/1260
    15015 ≤ ((range X).filter (fun j => ∀ l ∈ ({11,13,17,19} : Finset ℕ), ∀ i : Fin 6,
      ¬ (210*(i.val+1)*(j+1) ≡ p [MOD l]))).card := by
  have total := wheel_interval density hp (by omega) ((p-(p.sqrt+1))/1260)
  dsimp only at total ⊢
  have s : 16*p.sqrt ≤ p := by
    by_cases h : 16 ≤ p.sqrt
    · exact (Nat.mul_le_mul_right p.sqrt h).trans (Nat.sqrt_le p)
    · omega
  omega

/-- Exact partition into six-prime progressions and failures, classified by
their first bad prime. No failure is charged to two different primes. -/
theorem interior_count (density : H1) {p : ℕ} (hp : p.Prime) (big : 361 ≤ p) :
    let X := (p-(p.sqrt+1))/1260
    let T (j : ℕ) (i : Fin 6) := p-(i.val+1)*(210*(j+1))
    let K (j : ℕ) := (∏ i, T j i).minFac
    let good (t : ℕ) := ∀ l ∈ ({11,13,17,19} : Finset ℕ), ∀ i : Fin 6,
      ¬ (210*(i.val+1)*t ≡ p [MOD l])
    ((range X).filter (fun j => ∀ i, (T j i).Prime)).card +
      (∑ l ∈ (Nat.primesLE p.sqrt).filter (19 < ·), ((range X).filter (fun j => K j = l)).card) =
      X/46189*5005 + ((range (X%46189)).filter (fun j => good (j+1))).card := by
  classical
  let X := (p-(p.sqrt+1))/1260
  let T (j : ℕ) (i : Fin 6) := p-(i.val+1)*(210*(j+1))
  let K (j : ℕ) := (∏ i, T j i).minFac
  let P (t : ℕ) := ∀ l ∈ ({11,13,17,19} : Finset ℕ), ∀ i : Fin 6, ¬ (210*(i.val+1)*t ≡ p [MOD l])
  let L := (Nat.primesLE p.sqrt).filter (19 < ·)
  change ((range X).filter (fun j => ∀ i, (T j i).Prime)).card +
    (∑ l ∈ L, ((range X).filter (fun j => K j = l)).card) = _
  rw [sum_card_fiberwise_eq_card_filter, ← wheel_interval density hp (by omega) X]
  change _ + _ = ((range X).filter (fun j => P (j+1))).card
  have cards (f : ℕ → Prop) [DecidablePred f] : ((range X).filter f).card =
      ∑ j ∈ range X, (if f j then 1 else 0) := by simp [Finset.sum_boole]
  rw [cards, cards, cards, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have uj : j+1 ≤ (p-(p.sqrt+1))/1260 := mem_range.mp hj
  obtain ⟨small,full,primeK⟩ := first_factor hp (by omega) uj
  change P (j+1) ↔ 19 < K j at small
  change (∀ i, (T j i).Prime) ↔ p.sqrt < K j at full
  change (K j).Prime at primeK
  have memL : K j ∈ L ↔ K j ≤ p.sqrt ∧ 19 < K j := by simp [L,Nat.mem_primesLE,primeK]
  have threshold : 19 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  simp only [full,memL,small]
  split_ifs <;> omega

/-- Every original covering witness satisfies one of the three alternatives,
including the truncated interval at the upper end. -/
theorem residual_of_coverage (density : H1) (cover : OMA.R_oeis_a216468_R1.H2) : H2 := by
  intro p big hp
  rcases (seven_form hp (by omega)).mp (cover p big hp) with exceptional | ⟨u,hu,terms⟩
  · exact Or.inl exceptional
  · obtain ⟨u0,ub⟩ := mem_Icc.mp hu
    let X := (p-(p.sqrt+1))/1260
    by_cases past : X < u
    · exact Or.inr (Or.inl ⟨u,mem_Icc.mpr ⟨past,ub⟩,terms⟩)
    · right; right
      let T (j : ℕ) (i : Fin 6) := p-(i.val+1)*(210*(j+1))
      have pos : 0 < ((range X).filter (fun j => ∀ i, (T j i).Prime)).card := by
        apply Finset.card_pos.mpr
        refine ⟨u-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
        simpa only [T,show u-1+1=u by omega] using terms
      have id := interior_count density hp (by omega)
      dsimp only [X,T] at pos
      dsimp only at id ⊢
      omega

theorem main : H1 → H2 → OMA.R_oeis_a216468_R1.H2 := by
  intro density residual p big hp
  apply (seven_form hp (by omega)).mpr
  rcases residual p big hp with exceptional | ⟨u,hu,good⟩ | bound
  · exact Or.inl exceptional
  · exact Or.inr ⟨u,mem_Icc.mpr ⟨by have := (mem_Icc.mp hu).1; omega,(mem_Icc.mp hu).2⟩,good⟩
  · let X := (p-(p.sqrt+1))/1260
    let T (j : ℕ) (i : Fin 6) := p-(i.val+1)*(210*(j+1))
    have id := interior_count density hp (by omega)
    dsimp only at bound id
    have positive : 0 < ((range X).filter (fun j => ∀ i, (T j i).Prime)).card := by
      dsimp only [X,T]; omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp positive
    obtain ⟨jb,good⟩ := mem_filter.mp hj
    have h := mem_range.mp jb
    have lim : X ≤ p/1260 := Nat.div_le_div_right (Nat.sub_le _ _)
    exact Or.inr ⟨j+1,mem_Icc.mpr ⟨by omega,by omega⟩,good⟩

end OMA.R_oeis_a216468_R1_H2_R1
