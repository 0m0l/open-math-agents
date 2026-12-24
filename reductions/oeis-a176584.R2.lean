import OMAStatements.S_oeis_a176584

-- Reduction oeis-a176584.R2 of A176584: Primes of the form p = k^3 + (largest square <= k^3).
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a176584_R2

open Polynomial

lemma no_small {F : Type} [Field F] (h5 : (5:F) = 0) (x : F)
    (hx : 128*x^6+96*x^4+21*x^2+1 = 0) (hp : x^24=1 ∨ x^124=1) : False := by
  let y := x^2
  have eq : 3*y^3+y^2+y+1 = 0 := by
    dsimp [y]
    linear_combination hx - (25*x^6+19*x^4+4*x^2)*h5
  have h3 : y^3 = (-2 - 2*y^1 - 2*y^2) := by
    linear_combination (2)*eq + (-1*y^3)*h5
  have h6 : y^6 = (-1 - 1*y^2) := by
    linear_combination y^3*h3 + (-2 - 2*y^1 - 2*y^2)*h3 + (-2*y^1)*eq + (1 + 2*y^1 + 3*y^2 + 2*y^3 + 2*y^4)*h5
  have h12 : y^12 = (2*y^1 - 1*y^2) := by
    linear_combination y^6*h6 + (-1 - 1*y^2)*h6 + (1 + 2*y^1)*eq + (-1*y^1 - 1*y^3 - 1*y^4)*h5
  have h15 : y^15 = (2 - 1*y^1 + 1*y^2) := by
    linear_combination y^3*h12 + (2*y^1 - 1*y^2)*h3 + (-2 - 1*y^1)*eq + (1*y^3 + 1*y^4)*h5
  have h30 : y^30 = (2 + 2*y^1 + 1*y^2) := by
    linear_combination y^15*h15 + (2 - 1*y^1 + 1*y^2)*h15 + (2 + 2*y^1)*eq + (-2*y^1 - 2*y^3 - 1*y^4)*h5
  have h31 : y^31 = (-2) := by
    linear_combination y^1*h30 + (2)*eq + (-1*y^3)*h5
  rcases hp with h|h
  · have hy : y^12 = 1 := by rw [show y^12 = x^24 by dsimp [y];ring,h]
    have he : (y-1)^2 = 0 := by linear_combination h12-hy
    have h1 : y = 1 := sub_eq_zero.mp (by simpa using he)
    rw [h1] at eq
    have : (1:F) = 0 := by linear_combination eq-h5
    exact one_ne_zero this
  · have hy : y^62 = 1 := by rw [show y^62 = x^124 by dsimp [y];ring,h]
    have h4 : (4:F) = 1 := by linear_combination hy-(y^31-2)*h31
    have : (1:F) = 0 := by linear_combination 2*h4-h5
    exact one_ne_zero this

lemma mod5 : Irreducible (128 * X^6 + 96 * X^4 + 21 * X^2 + 1 : (ZMod 5)[X]) := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P := (128 * X^6 + 96 * X^4 + 21 * X^2 + 1 : (ZMod 5)[X])
  have hd : P.natDegree = 6 := by
    dsimp [P]
    compute_degree!
  have hp : P ≠ 0 := fun e => by simp [e] at hd
  have hn : ¬ IsUnit P := fun e => by have := natDegree_eq_zero_of_isUnit e;omega
  apply (irreducible_iff_lt_natDegree_lt hp hn).mpr
  intro q hq hqd hdiv
  obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hqd
  obtain ⟨g,hg,hdg⟩ := exists_irreducible_of_natDegree_pos lo
  have ge : 0 < g.natDegree := by
    by_contra! he
    obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp (by omega : g.natDegree = 0)
    exact hg.not_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc => hg.ne_zero (by simp [hc]))))
  have le := natDegree_le_of_dvd hdg hq.ne_zero
  let _ : Fact (Irreducible g) := ⟨hg⟩
  let B := AdjoinRoot.powerBasis hg.ne_zero
  let _ : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ B.basis.equivFun.toEquiv.symm
  have hc : Fintype.card (AdjoinRoot g) = 5 ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K:=ZMod 5),ZMod.card,B.finrank,AdjoinRoot.powerBasis_dim]
  let x := AdjoinRoot.root g
  have hx : 128*x^6+96*x^4+21*x^2+1 = 0 := by
    have h := AdjoinRoot.mk_eq_zero.mpr (hdg.trans hdiv)
    change AdjoinRoot.mk g P = 0 at h
    simp only [P,map_add,map_mul,map_pow,map_one,map_ofNat] at h
    exact h
  have nx : x ≠ 0 := by
    intro e
    simp [e] at hx
  have h5 : (5:AdjoinRoot g) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of g) (show (5:ZMod 5) = 0 by decide)
  apply no_small h5 x hx
  have ht := FiniteField.pow_card_sub_one_eq_one x nx
  rw [hc] at ht
  have : g.natDegree = 1 ∨ g.natDegree = 2 ∨ g.natDegree = 3 := by omega
  rcases this with h|h|h <;> rw [h] at ht
  · left;rw [show 24 = 4*6 by decide,pow_mul,show x^4 = 1 from ht,one_pow]
  · exact Or.inl ht
  · exact Or.inr ht
lemma irred : Irreducible (128 * X^6 + 96 * X^4 + 21 * X^2 + 1 : ℤ[X]) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P := (128 * X^6 + 96 * X^4 + 21 * X^2 + 1 : ℤ[X])
  let φ := Int.castRingHom (ZMod 5)
  have em : P.map φ = 128 * X^6 + 96 * X^4 + 21 * X^2 + 1 := by simp [P]
  have hm : Irreducible (P.map φ) := em.symm ▸ mod5
  have hd : P.natDegree = 6 := by dsimp [P];compute_degree!
  have hmd : (P.map φ).natDegree = 6 := by rw [em];compute_degree!
  have h0 : P.eval 0 = 1 := by simp [P]
  change Irreducible P
  refine ⟨fun h => by have := natDegree_eq_zero_of_isUnit h;omega,?_⟩
  intro a b e
  have hab : P.map φ = a.map φ*b.map φ := by rw [e,Polynomial.map_mul]
  have hne : a.map φ*b.map φ ≠ 0 := hab ▸ hm.ne_zero
  have hn : a*b ≠ 0 := fun h => hm.ne_zero (by rw [e,h,Polynomial.map_zero])
  have nd := natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)
  have nd' := natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  have hla : (a.map φ).natDegree ≤ a.natDegree := natDegree_map_le
  have hlb : (b.map φ).natDegree ≤ b.natDegree := natDegree_map_le
  rw [e,nd'] at hd
  rw [e,eval_mul] at h0
  rw [hab,nd] at hmd
  rcases hm.isUnit_or_isUnit hab with ha|hb
  · have := natDegree_eq_zero_of_isUnit ha
    obtain ⟨z,rfl⟩ := natDegree_eq_zero.mp (by omega : a.natDegree = 0)
    rw [eval_C] at h0
    exact .inl (isUnit_C.mpr (IsUnit.of_mul_eq_one _ h0))
  · have := natDegree_eq_zero_of_isUnit hb
    obtain ⟨z,rfl⟩ := natDegree_eq_zero.mp (by omega : b.natDegree = 0)
    rw [eval_C,mul_comm] at h0
    exact .inr (isUnit_C.mpr (IsUnit.of_mul_eq_one _ h0))
lemma criterion (x n : ℕ) (hn : n % 5 = 3) (hl : n < (7*x^2)^3)
    (hr : ∀ p : ℕ, p.Prime → p ∣ n → 7*x^2 < p)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p%5 ≠ 1 ∧ p%5 ≠ 4) : n.Prime := by
  by_contra nc
  let p := n.minFac
  obtain ⟨t,ht⟩ := Nat.minFac_dvd n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have ht1 : t ≠ 1 := by
    intro e
    rw [e,mul_one] at ht
    exact nc (ht.symm ▸ hp)
  have hdt : t ∣ n := ht.symm ▸ dvd_mul_left _ _
  have hdp : p ∣ n := Nat.minFac_dvd n
  have tp : t.Prime := by
    by_contra hn'
    have hq := hr t.minFac (Nat.minFac_prime ht1) ((Nat.minFac_dvd t).trans hdt)
    have ht2 := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at ht;omega : t ≠ 0)) hn'
    have h3 : (7*x^2)^3 ≤ n := by
      rw [ht,pow_succ',show n.minFac = p from rfl]
      exact Nat.mul_le_mul (hr p hp hdp).le ((Nat.pow_le_pow_left hq.le 2).trans ht2)
    omega
  obtain ⟨a,b⟩ := hs p hp hdp
  obtain ⟨c,d⟩ := hs t tp hdt
  change n = p*t at ht
  rw [ht,Nat.mul_mod] at hn
  have i := Nat.mod_lt p (by decide : 0 < 5)
  have j := Nat.mod_lt t (by decide : 0 < 5)
  interval_cases p%5 <;> interval_cases t%5 <;> omega

lemma res (x : ℕ) (hx : x%5=2) :
    (128*x^6+96*x^4+21*x^2+1)%5=3 := by
  simp only [Nat.add_mod _ _ 5,Nat.mul_mod _ _ 5,Nat.pow_mod _ _ 5,Nat.mod_mod,hx]
lemma admissible (p : ℕ) (hp : p.Prime) :
    ∃ x : ℕ, x%5=2 ∧ ¬ p ∣ 128*x^6+96*x^4+21*x^2+1 := by
  by_cases h : p=5
  · subst p
    exact ⟨2,rfl,by decide⟩
  have hn : p%5 ≠ 0 := fun e => h ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
    (Nat.dvd_of_mod_eq_zero e)).symm
  let x := 2*p^4
  have hx : p ∣ x := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 4 ≠ 0)) _
  refine ⟨x,?_,?_⟩
  · rw [show x=2*p^4 from rfl,Nat.mul_mod,Nat.pow_mod]
    have := Nat.mod_lt p (by decide : 0 < 5)
    interval_cases p%5 <;> first | rfl | contradiction
  · have hd : p ∣ 128*x^6+96*x^4+21*x^2 := by
      rw [show 128*x^6+96*x^4+21*x^2 = x*(128*x^5+96*x^3+21*x) by ring]
      exact dvd_mul_of_dvd_left hx _
    exact fun e => hp.not_dvd_one ((Nat.dvd_add_right hd).mp e)

lemma bound (x : ℕ) (hx : 1 ≤ x) :
    128*x^6+96*x^4+21*x^2+1 < (7*x^2)^3 := by
  have h1 : 1 ≤ x^6 := Nat.one_le_pow _ _ hx
  have h2 := Nat.pow_le_pow_right hx (by decide : 2 ≤ 6)
  have h4 := Nat.pow_le_pow_right hx (by decide : 4 ≤ 6)
  linarith
lemma sq (x : ℕ) (hx : 1 ≤ x) :
    128*x^6+96*x^4+21*x^2+1 = (4*x^2+1)^3 + Nat.sqrt ((4*x^2+1)^3)^2 := by
  have e : Nat.sqrt ((4*x^2+1)^3) = 8*x^3+3*x := by
    symm
    refine le_antisymm (Nat.le_sqrt'.mpr ?_) (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr ?_))
    · nlinarith
    · have := Nat.pow_le_pow_right hx (by decide : 2 ≤ 3)
      nlinarith
  rw [e]
  ring

-- A lower sieve problem on admissible progressions.
def H1 : Prop :=
  ∀ f : ℤ[X], Irreducible f → f.natDegree = 6 →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, x%5=2 ∧ ¬ p ∣ (f.eval (x : ℤ)).natAbs) →
    ∀ B : ℕ, ∃ x : ℕ, B < x ∧ x%5=2 ∧
      ∀ p : ℕ, p.Prime → p ∣ (f.eval (x : ℤ)).natAbs → 7*x^2 < p

-- An upper bound on incidences with square residue prime divisors.
open scoped Classical in
def H2 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, B < N →
    let f := fun x : ℕ => 128*x^6+96*x^4+21*x^2+1
    let S := (Finset.Ico N (2*N)).filter fun x =>
      x%5=2 ∧ ∀ p : ℕ, p.Prime → p ∣ f x → 7*x^2 < p
    3 * (∑ x ∈ S, ((f x).primeFactors.filter fun p => p%5=1 ∨ p%5=4).card) ≤ 2*S.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176584.main := by
  classical
  intro rough losses
  let P := (128 * X^6 + 96 * X^4 + 21 * X^2 + 1 : ℤ[X])
  let f := fun x : ℕ => 128*x^6+96*x^4+21*x^2+1
  have he (x : ℕ) : (P.eval (x : ℤ)).natAbs = f x := by
    have : P.eval (x : ℤ) = (f x : ℤ) := by simp [P,f]
    rw [this,Int.natAbs_natCast]
  have hd : P.natDegree = 6 := by dsimp [P];compute_degree!
  have ha : ∀ p : ℕ, p.Prime → ∃ x : ℕ, x%5=2 ∧ ¬ p ∣ (P.eval (x : ℤ)).natAbs := by
    simp only [he]
    exact admissible
  obtain ⟨B,hB⟩ := losses
  intro hfin
  obtain ⟨M,hM⟩ := hfin.bddAbove
  obtain ⟨N,hN,hN5,hNf⟩ := rough P irred hd ha (M+B)
  rw [he] at hNf
  let S := (Finset.Ico N (2*N)).filter fun x =>
    x%5=2 ∧ ∀ p : ℕ, p.Prime → p ∣ f x → 7*x^2 < p
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨N,Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩,hN5,hNf⟩⟩
  let g := fun x => ((f x).primeFactors.filter fun p => p%5=1 ∨ p%5=4).card
  have hb : 3 * (∑ x ∈ S, g x) ≤ 2*S.card := hB N (by omega)
  have hc : S.card ≤ ∑ x ∈ S, g x := by
    calc
      S.card = ∑ _x ∈ S, (1:ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨hi,h5,hr⟩ := Finset.mem_filter.mp hx
        have hn := (Finset.mem_Ico.mp hi).1
        have hx1 : 1 ≤ x := by omega
        have h0 : f x ≠ 0 := by dsimp [f];omega
        by_contra! h
        have hp : (f x).Prime := by
          apply criterion x _ (res x h5) (bound x hx1) hr
          intro p pp dp
          have ne : ¬(p%5=1 ∨ p%5=4) := fun e =>
            (Nat.not_le.mpr h) (Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr
              ⟨(Nat.mem_primeFactors_of_ne_zero h0).mpr ⟨pp,dp⟩,e⟩⟩)
          exact not_or.mp ne
        have hm : f x ≤ M := hM (show f x ∈ {p : ℕ | p.Prime ∧ ∃ k : ℕ,
          p = k ^ 3 + Nat.sqrt (k ^ 3) ^ 2} from ⟨hp,4*x^2+1,sq x hx1⟩)
        have hx2 := Nat.le_self_pow (by decide : 2 ≠ 0) x
        dsimp [f] at hm
        omega
  omega
end OMA.R_oeis_a176584_R2
