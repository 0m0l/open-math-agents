import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R3

-- Proof of the finite radical estimate.
-- Credit: @SeokhunEom

/-!
The exclusion of 5867 simple rows uses the finite argument in the
work on PR #274762. Only three square roots can occur in the interior.
A rank on adjacent pairs and a congruence rule out a long run.

Between two successive exceptional rows the intermediate equations
are affine. After clearing denominators the two main terms have
opposite parities. Divide by their gcd, retain that gcd in the
bound, and use the difference as the small term of an abc triple.
There is no appeal to a bound on abc triples in this proof.
-/

namespace SigmaFlux
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/262853
theorem sigma_sq_bound (u : ℕ) : σ 1 u ≤ u^2 := by
  have sub : u.divisors ⊆ Icc 1 u :=
    fun _ hp => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hp, Nat.divisor_le hp⟩
  have cnt := card_le_card sub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at cnt
  rw [sigma_one_apply, pow_two]
  have h := sum_le_card_nsmul u.divisors id u fun _ hp => Nat.divisor_le hp
  simpa only [id, smul_eq_mul] using le_trans h (show u.divisors.card • u ≤ u*u by
    simpa only [smul_eq_mul] using Nat.mul_le_mul_right u cnt)
end SigmaFlux
namespace SigmaFlux
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction

-- Adapted from the square step in PR #262203. Odd inputs suffice here.
lemma square_parity {n : ℕ} (odd : Odd n) (hs : IsSquare n) : Odd (σ 1 n) := by
  have nz := odd.pos.ne'
  have t : (σ 1 n : ZMod 2) = 1 := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul nz, Nat.cast_prod]
    apply prod_eq_one
    intro p hp
    have po : Odd p := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have pc : (p : ZMod 2) = 1 := by rw [← ZMod.natCast_mod p 2, Nat.odd_iff.mp po]; rfl
    obtain ⟨u,h⟩ := hs
    rw [←pow_two] at h
    simp [pc,h,Nat.factorization_pow,show (2 : ZMod 2) = 0 by decide]
  exact Nat.odd_iff.mpr ((ZMod.natCast_eq_natCast_iff (σ 1 n) 1 2).mp t)

end
end SigmaFlux

/- Three small prime squares can only occur in a restricted order. -/
namespace SigmaTriple
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def label (r : ℕ) : Prop := r = 5 ∨ r = 11 ∨ r = 17

def rank (r s : ℕ) : ℕ :=
  if r = 5 ∨ s = 5 then (if r = 17 ∨ s = 17 then 0 else 1) else 2

def Holds (x r : ℕ) : Prop :=
  label r ∧ ∃ p : ℕ, p.Prime ∧ 977 < p ∧ x = r^2 * p

def Move (r x y : ℕ) : Prop := r^2 * (y+1) = (r^2+r+1)*(x+r^2)

lemma is_prime {r : ℕ} (h : label r) : r.Prime ∧ r ≤ 17 := by
  rcases h with rfl|rfl|rfl <;> decide

lemma facts {x r : ℕ} (h : Holds x r) {q : ℕ} (pr : q.Prime) (bd : q ≤ 977) :
    q ∣ x ↔ q = r := by
  obtain ⟨a,p,hp,pg,rfl⟩ := h
  constructor
  · intro d
    rcases pr.dvd_mul.mp d with v|v
    · exact (Nat.prime_dvd_prime_iff_eq pr (is_prime a).1).mp (pr.dvd_of_dvd_pow v)
    · have := (Nat.prime_dvd_prime_iff_eq pr hp).mp v
      omega
  · rintro rfl
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _

lemma data {x y r : ℕ} (h : Holds x r) (t : y+1 = σ 1 x) :
    ∃ p : ℕ, p.Prime ∧ 977 < p ∧ x = r^2*p ∧ y+1 = (r^2+r+1)*(p+1) := by
  obtain ⟨a,p,pr,b,rfl⟩ := h
  obtain ⟨rp,rb⟩ := is_prime a
  have cp := ((Nat.coprime_primes rp pr).mpr (by omega)).pow_left 2
  rw [isMultiplicative_sigma.map_mul_of_coprime cp,sigma_one_apply_prime_pow rp] at t
  have pp : σ 1 p = p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) pr
  refine ⟨p,pr,b,rfl,?_⟩
  rw [t,pp]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,pow_zero,pow_one]
  ring

lemma move {x y r : ℕ} (h : Holds x r) (t : y+1 = σ 1 x) : Move r x y := by
  obtain ⟨p,_,_,v,w⟩ := data h t
  unfold Move
  rw [v,w]
  ring

lemma distinct {x y r s : ℕ} (h : Holds x r) (g : Holds y s) (t : y+1 = σ 1 x) : r ≠ s := by
  obtain ⟨rp,rb⟩ := is_prime h.1
  rintro rfl
  obtain ⟨p,pr,bd,_,w⟩ := data h t
  have d := (facts g rp (by omega)).mpr rfl
  have eq : (r:ZMod r) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr dvd_rfl
  have u := congrArg (fun n : ℕ => (n : ZMod r)) w
  push_cast at u
  rw [eq,(ZMod.natCast_eq_zero_iff ..).mpr d] at u
  have hit : (p:ZMod r) = 0 := by linear_combination -u
  have := (Nat.prime_dvd_prime_iff_eq rp pr).mp ((ZMod.natCast_eq_zero_iff ..).mp hit)
  omega

lemma Move.modulo {r x y : ℕ} (m : Move r x y) (q : ℕ) :
    (r:ZMod q)^2 * ((y:ZMod q)+1) = ((r:ZMod q)^2+r+1)*((x:ZMod q)+r^2) := by
  unfold Move at m
  have a := congrArg (fun n : ℕ => (n:ZMod q)) m
  push_cast at a
  exact a

lemma avoid7 {x y z u r s : ℕ} (h : Holds u r) (t : y+1 = σ 1 x) (hx : Holds x 11)
    (m : Move s y z) (n : Move (if s = 5 then 17 else 5) z u) (hs : s=5 ∨ s=17) : False := by
  obtain ⟨p,_,_,_,w⟩ := data hx t
  have no : ¬7 ∣ u := by
    rw [facts h (by decide : Nat.Prime 7) (by decide)]
    rcases h.1 with h|h|h <;> omega
  apply no
  apply (ZMod.natCast_eq_zero_iff ..).mp
  have h₁ : (y:ZMod 7)+1 = (11^2+11+1)*((p:ZMod 7)+1) := by
    have a := congrArg (fun n : ℕ => (n:ZMod 7)) w
    push_cast at a
    exact a
  have ye : (y:ZMod 7) = -1 := (by
    decide : ∀ a b : ZMod 7, a+1=(11^2+11+1)*(b+1) → a = -1) _ _ h₁
  have a := m.modulo 7
  have b := n.modulo 7
  rw [ye] at a
  rcases hs with rfl|rfl
  · have l : ∀ z u : ZMod 7, 5^2*(z+1)=(5^2+5+1)*(-1+5^2) →
        17^2*(u+1)=(17^2+17+1)*(z+17^2) → u=0 := by decide
    exact l _ _ a b
  · have l : ∀ z u : ZMod 7, 17^2*(z+1)=(17^2+17+1)*(-1+17^2) →
        5^2*(u+1)=(5^2+5+1)*(z+5^2) → u=0 := by decide
    exact l _ _ a b

lemma avoid5 {x y z : ℕ} (hx : Holds x 17) (hz : Holds z 5)
    (m : Move 17 x y) (n : Move 11 y z) : False := by
  have no : ¬ 5 ∣ x := by rw [facts hx (by decide : Nat.Prime 5) (by decide)]; decide
  have yes := (facts hz (by decide : Nat.Prime 5) (by decide)).mpr rfl
  have a := m.modulo 5
  have b := n.modulo 5
  rw [(ZMod.natCast_eq_zero_iff ..).mpr yes] at b
  have l : ∀ x y : ZMod 5, 17^2*(y+1)=(17^2+17+1)*(x+17^2) →
      11^2*(0+1)=(11^2+11+1)*(y+11^2) → x=0 := by decide
  exact no ((ZMod.natCast_eq_zero_iff ..).mp (l _ _ a b))

end SigmaTriple

/- With these three labels, the rank of neighboring pairs never decreases. -/

namespace SigmaTriple

lemma order {x y z u a b c r : ℕ}
    (hx : Holds x a) (hy : Holds y b) (hz : Holds z c) (hu : Holds u r)
    (f : y+1 = ArithmeticFunction.sigma 1 x) (g : z+1 = ArithmeticFunction.sigma 1 y)
    (h : u+1 = ArithmeticFunction.sigma 1 z) : rank a b ≤ rank b c := by
  have ab := distinct hx hy f
  have bc := distinct hy hz g
  have stop : a = 11 → ((b=5 ∧ c=17) ∨ (b=17 ∧ c=5)) → False := by
    rintro rfl (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact avoid7 hu f hx (move hy g) (move hz h) (Or.inl rfl)
    · exact avoid7 hu f hx (move hy g) (move hz h) (Or.inr rfl)
  have other : a = 17 → b=11 → c=5 → False := by
    rintro rfl rfl rfl
    exact avoid5 hx hz (move hx f) (move hy g)
  have a₁ := hx.1
  have b₁ := hy.1
  have c₁ := hz.1
  unfold label at a₁ b₁ c₁
  have ex : ¬ (a = 11 ∧ ((b=5 ∧ c=17) ∨ (b=17 ∧ c=5))) := fun v => stop v.1 v.2
  have ey : ¬ (a=17 ∧ b=11 ∧ c=5) := fun v => other v.1 v.2.1 v.2.2
  unfold rank
  split_ifs <;> omega

lemma equal_rank {a b c : ℕ}
    (aa : label a) (bb : label b) (cc : label c) (ab : a ≠ b) (bc : b ≠ c)
    (same : rank a b = rank b c) : a = c := by
  unfold label at aa bb cc
  unfold rank at same
  split_ifs at same <;> omega

lemma flat (u : ℕ → ℕ) (L : ℕ) (bound : u (3*L) ≤ 2)
    (mon : ∀ i < 3*L, u i ≤ u (i+1)) :
    ∃ i, i+L ≤ 3*L ∧ ∀ j ∈ Finset.Icc i (i+L), u j = u i := by
  have grow (i j : ℕ) (ij : i ≤ j) (hi : j ≤ 3*L) : u i ≤ u j := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (mon j hi)
  have pair : ∃ i, i+L ≤ 3*L ∧ u i = u (i+L) := by
    have p := grow 0 L (by omega) (by omega)
    have q := grow L (L+L) (by omega) (by omega)
    have r := grow (L+L) (3*L) (by omega) (by omega)
    by_cases a : u 0 = u L
    · exact ⟨0,by omega,by simpa using a⟩
    by_cases b : u L = u (L+L)
    · exact ⟨L,by omega,b⟩
    exact ⟨L+L,by omega,by rw [show L+L+L=3*L by omega]; omega⟩
  obtain ⟨i,il,h⟩ := pair
  refine ⟨i,il,?_⟩
  intro j hj
  obtain ⟨l,r⟩ := Finset.mem_Icc.mp hj
  exact le_antisymm ((grow j _ r il).trans h.ge) (grow i _ l (r.trans il))

end SigmaTriple

/- A two-step translation in a prime field for every ordered pair. -/
namespace SigmaTriple

def Test (r s k t : ℕ) : Prop :=
  let a := (r:ZMod k)
  let b := (s:ZMod k)
  a^2 * b^2 ≠ 0 ∧ (t:ZMod k) ≠ 0 ∧
    (a^2+a+1)*(b^2+b+1) = a^2*b^2 ∧
    a^2*(b^2+b+1)*(a^2+a) + a^2*b^2*(b^2+b) = a^2*b^2*t

set_option maxRecDepth 4096 in
lemma modulus {r s : ℕ} (ra : label r) (sa : label s) (ne : r ≠ s) :
    ∃ k t : ℕ, Nat.Prime k ∧ 17 < k ∧ k ≤ 977 ∧ Test r s k t := by
  rcases ra with rfl | rfl | rfl <;> rcases sa with rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact ⟨61,46,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact ⟨191,170,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact ⟨61,18,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact (ne rfl).elim
  · exact ⟨977,764,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact ⟨191,58,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact ⟨977,105,by norm_num,by decide,by decide,by unfold Test; decide⟩
  · exact (ne rfl).elim

lemma drift {x y z r s k t : ℕ} [Fact (Nat.Prime k)] (cert : Test r s k t)
    (h : Move r x y) (g : Move s y z) : (z:ZMod k) = x + (t:ZMod k) := by
  obtain ⟨nz,_,same,add⟩ := cert
  have h₁ := h.modulo k
  have h₂ := g.modulo k
  apply mul_left_cancel₀ nz
  linear_combination ((s:ZMod k)^2+(s:ZMod k)+1) * h₁ + (r:ZMod k)^2 * h₂ +
    (x:ZMod k) * same + add

theorem alternating {x : ℕ → ℕ} {r s : ℕ} (ra : label r) (sa : label s) (ne : r ≠ s)
    (holds : ∀ i ≤ 977, Holds (x i) r)
    (edges : ∀ i < 977, ∃ y, Move r (x i) y ∧ Move s y (x (i+1))) : False := by
  obtain ⟨k,t,pr,lo,hi,cert⟩ := modulus ra sa ne
  let _ : Fact (Nat.Prime k) := ⟨pr⟩
  have formula (i : ℕ) (ib : i ≤ 977) : (x i:ZMod k) = x 0 + (i:ZMod k)*t := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨y,a,b⟩ := edges i ib
      rw [drift cert a b, ih (by omega)]
      push_cast
      ring
  let v : ZMod k := -(x 0:ZMod k) / t
  have lg := (ZMod.val_lt v).le.trans hi
  have z : (x v.val:ZMod k) = 0 := by
    rw [formula _ lg,ZMod.natCast_zmod_val]
    dsimp [v]
    rw [div_mul_cancel₀ _ cert.2.1, add_neg_cancel]
  have eq := (facts (holds _ lg) pr hi).mp ((ZMod.natCast_eq_zero_iff ..).mp z)
  have := (is_prime ra).2
  omega

end SigmaTriple

/- No long prime times square block on the three bases. -/

namespace SigmaTriple
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem no_block {x q : ℕ → ℕ}
    (h : ∀ i ≤ 5864, Holds (x i) (q i)) (step : ∀ i < 5864, x (i+1)+1 = σ 1 (x i)) :
    False := by
  let u (i : ℕ) := rank (q i) (q (i+1))
  have ub (i : ℕ) : u i ≤ 2 := by unfold u rank; split_ifs <;> decide
  have mon (i : ℕ) (hi : i < 3*1954) : u i ≤ u (i+1) :=
    order (h _ (by omega : i ≤ 5864)) (h _ (by omega : i+1 ≤ 5864))
      (h _ (by omega : i+1+1 ≤ 5864)) (h _ (by omega : i+1+1+1 ≤ 5864))
      (step _ (by omega)) (step _ (by omega)) (step _ (by omega))
  obtain ⟨a,al,same⟩ := flat u 1954 (ub _) mon
  have sep (i : ℕ) (hi : i < 5864) : q i ≠ q (i+1) :=
    distinct (h i hi.le) (h _ hi) (step i hi)
  have repeat2 (j : ℕ) (aj : a ≤ j) (ja : j < a+1954) : q j = q (j+2) := by
    apply equal_rank (h j (by omega)).1 (h (j+1) (by omega)).1 (h (j+2) (by omega)).1
      (sep j (by omega)) (sep (j+1) (by omega))
    exact (same j (Finset.mem_Icc.mpr ⟨aj,ja.le⟩)).trans
      (same (j+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).symm
  have even (i : ℕ) (hi : i ≤ 977) : q (a+2*i) = q a := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show a+2*(i+1) = a+2*i+2 by omega,← repeat2 _ (by omega) (by omega)]
      exact ih (by omega)
  have odd (i : ℕ) (hi : i < 977) : q (a+2*i+1) = q (a+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show a+2*(i+1)+1 = a+2*i+1+2 by omega,← repeat2 _ (by omega) (by omega)]
      exact ih (by omega)
  apply alternating (x:=fun i => x (a+2*i)) (h a (by omega)).1 (h (a+1) (by omega)).1
    (sep a (by omega))
  · intro i hi
    simpa only [even i hi] using h (a+2*i) (by omega)
  · intro i hi
    refine ⟨x (a+2*i+1),?_,?_⟩
    · simpa only [even i hi.le] using move (h (a+2*i) (by omega)) (step _ (by omega))
    · rw [show a+2*(i+1) = a+2*i+1+1 by omega]
      simpa only [odd i hi] using move (h (a+2*i+1) (by omega)) (step _ (by omega))

end SigmaTriple

namespace SigmaTriple
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma odd_root_table {u : ℕ} (lo : 1 < u) (hi : u ≤ 22)
    (odd : u % 2 = 1) (h : ¬ 3 ∣ σ 1 (u^2)) :
    σ 1 (u^2) % 3 = 1 ∧ (¬ 3 ∣ u → label u) := by
  have e : u=3 ∨ u=5 ∨ u=7 ∨ u=9 ∨ u=11 ∨ u=13 ∨ u=15 ∨ u=17 ∨ u=19 ∨ u=21 := by omega
  have n : σ 1 (9^2) = 121 := by
    rw [show 9^2 = (3:ℕ)^4 by decide,sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide
  have f : σ 1 (15^2) = 403 := by
    rw [show 15^2 = (3:ℕ)^2 * 5^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (5^2)),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3),sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    decide
  have g : σ 1 (21^2) = 741 := by
    rw [show 21^2 = (3:ℕ)^2 * 7^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (7^2)),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3),sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
    decide
  unfold label
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rw [n] at h ⊢ | rw [f] at h ⊢ | rw [g] at h ⊢ |
      rw [sigma_one_apply_prime_pow (by decide)] at h ⊢
  all_goals first | decide | exact (h (by decide)).elim

lemma root_odd {u p x : ℕ} (odd : x%2=1) (v : x=u^2*p) : u%2=1 := by
  by_contra! h
  have two : 2 ∣ u := by omega
  have div : 2 ∣ x := v ▸ dvd_mul_of_dvd_left (two.trans (dvd_pow_self _ (by decide : 2≠0))) _
  omega
end SigmaTriple
/- The short-cofactor argument uses just primality, oddness and one residue mod three. -/

namespace SigmaFinite
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction
open SigmaTriple (label Holds root_odd odd_root_table no_block)

def Row (x : ℕ) := ∃ u p : ℕ, 1 < u ∧ u ≤ 22 ∧ u % 2 = 1 ∧ p.Prime ∧
  977 < p ∧ p%3=1 ∧ (u^2).Coprime p ∧ x=u^2*p

lemma row {x c p : ℕ} (cl : 1<c) (cb : c≤528) (sq : IsSquare c)
    (odd : Odd x) (pr : p.Prime) (lg : 977 < p) (r : p%3=1)
    (cp : c.Coprime p) (eq : x=c*p) : Row x := by
  obtain ⟨u,hu⟩ := sq
  rw [← pow_two] at hu
  subst c
  refine ⟨u,p,?_,?_,root_odd (Nat.odd_iff.mp odd) eq,pr,lg,r,cp,eq⟩
  · by_contra! bad
    nlinarith
  by_contra! bad
  nlinarith

lemma next {x y : ℕ} (h : Row x) (g : Row y) (st : y+1=σ 1 x) :
    y%3=1 ∧ (x%3=1 → ∃ u, Holds x u) := by
  obtain ⟨u,p,lo,hi,o,pr,lg,r,cp,eq⟩ := h
  have good : y%3 ≠ 2 := by
    obtain ⟨v,q,_,_,_,_,_,r',_,eq'⟩ := g
    rw [eq',sq,Nat.mul_mod,Nat.mul_mod v v,r']
    have := Nat.mod_lt v (by decide : 0<3)
    interval_cases (v%3) <;> decide
  have f : σ 1 p = p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) pr
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime cp,f] at st
  have h3 : ¬3 ∣ σ 1 (u^2) := by
    intro dv
    have g : 3 ∣ y+1 := st ▸ dvd_mul_of_dvd_left dv _
    omega
  obtain ⟨a,b⟩ := odd_root_table lo hi o h3
  have v : (y+1)%3 = 2 := by rw [st,Nat.mul_mod,a,show (p+1)%3=2 by omega]
  refine ⟨by omega,?_⟩
  intro val
  have no : ¬3 ∣ u := by
    intro dv
    have g : 3 ∣ x := eq ▸ dvd_mul_of_dvd_left (dv.trans (dvd_pow_self _ (by decide : 2≠0))) _
    omega
  exact ⟨u,b no,p,pr,lg,eq⟩

theorem stop {x : ℕ → ℕ} (r : ∀ i≤5866, Row (x i))
    (st : ∀ i<5866, x (i+1)+1=σ 1 (x i)) : False := by
  have lab (i : ℕ) (hi : i ≤ 5864) : ∃ u, Holds (x (i+1)) u := by
    apply (next (r _ (by omega : i+1≤5866)) (r _ (by omega)) (st _ (by omega))).2
    exact (next (r i (by omega)) (r _ (by omega)) (st i (by omega))).1
  choose! u h using lab
  exact no_block (x:=fun i => x (i+1)) (q:=u) h (fun i hi => st (i+1) (by omega))

end
end SigmaFinite

/- Extract a primitive additive triple and keep the full common divisor on its radical. -/

namespace SigmaQuality
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

def Packet (X R : ℕ) : Prop :=
  ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < g ∧ X ≤ g*(a+b) ∧
    g * rad (a*b*(a+b)) ≤ R

lemma Packet.mono {X R X' R' : ℕ} (h : Packet X R) (x : X' ≤ X) (r : R ≤ R') :
    Packet X' R' := by
  obtain ⟨a,b,g,ap,bp,cp,gp,big,low⟩ := h
  exact ⟨a,b,g,ap,bp,cp,gp,x.trans big,low.trans r⟩

lemma support {a g C p e h : ℕ} (eq : g*a = C*p^e) (pr : h.Prime)
    (d : h ∣ a) : h ∣ C*p := by
  have k : h ∣ C*p^e := eq ▸ dvd_mul_of_dvd_right d _
  exact pr.dvd_mul.mpr ((pr.dvd_mul.mp k).imp_right pr.dvd_of_dvd_pow)

theorem packet {A B p q e f X Y : ℕ} (first : X=A*p^e) (last : Y=B*q^f)
    (pp : 0<p) (qp : 0<q) (yp : 0<Y) (lt : Y<X) :
    Packet X (A*p*(B*q)*(X-Y)) := by
  let g := X.gcd Y
  let a := Y/g
  let t := X/g
  let b := t-a
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (yp.trans lt)
  have ga : g*a=Y := Nat.mul_div_cancel' (Nat.gcd_dvd_right X Y)
  have gt : g*t=X := Nat.mul_div_cancel' (Nat.gcd_dvd_left X Y)
  have ap : 0 < a := Nat.pos_of_mul_pos_left (ga.symm ▸ yp : 0 < g*a)
  have al : a < t := lt_of_mul_lt_mul_left (by rw [ga,gt]; exact lt) (Nat.zero_le g)
  have bp : 0 < b := Nat.sub_pos_of_lt al
  have ab : a+b=t := Nat.add_sub_of_le al.le
  have cp : a.Coprime b := (Nat.coprime_sub_self_right al.le).mpr
    (Nat.coprime_div_gcd_div_gcd gp).symm
  refine ⟨a,b,g,ap,bp,cp,gp,by rw [ab,gt],?_⟩
  have gb : g*b=X-Y := by rw [←gt,←ga,←Nat.mul_sub_left_distrib]
  have aa := Nat.pos_of_mul_pos_right (first ▸ yp.trans lt : 0<A*p^e)
  have bb := Nat.pos_of_mul_pos_right (last ▸ yp : 0<B*q^f)
  have pos : 0 < A*p*(B*q)*b := by positivity
  have dv : rad (a*b*(a+b)) ∣ A*p*(B*q)*b := by
    apply (Nat.prod_primeFactors_dvd_iff pos.ne').mpr
    intro r hr
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hr
    refine Nat.mem_primeFactors.mpr ⟨pr,?_,pos.ne'⟩
    rw [ab] at d
    rcases pr.dvd_mul.mp d with k|k
    · rcases pr.dvd_mul.mp k with u|u
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (support (ga.trans last) pr u) _) _
      · exact dvd_mul_of_dvd_right u _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (support (gt.trans first) pr k) _) _
  exact (Nat.mul_le_mul_left g (Nat.le_of_dvd pos dv)).trans_eq (by rw [←gb]; ring)

end
end SigmaQuality

/- A product budget for an arbitrary number of intervening affine prime steps. -/

namespace SigmaQuality
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

def Arc (T y P : ℕ) : Prop :=
  1 < P ∧ ∃ U V W Z : ℕ, Odd U ∧ 0 < V ∧ U ≤ P^2 ∧ V ≤ P ∧ W ≤ P^2 ∧ Z ≤ P^3 ∧
    U*T+Z = V*y+W

lemma start {P S T y : ℕ} (big : 1 < P) (odd : Odd S) (low : S ≤ P^2)
    (eq : y+1=S*T) : Arc T y P :=
  ⟨big,S,1,1,0,odd,by decide,low,by omega,one_le_pow₀ (by omega),by omega,by simpa using eq.symm⟩

private lemma cost {P S V Z c : ℕ} (vp : V ≤ P) (zp : Z ≤ P^3)
    (pp : 1 < P) (cp : 1 < c) (sc : S ≤ c^2) :
    S*Z+V*c*(S-1) ≤ (P*c)^3 := by
  have p2 : 2*P ≤ P^3 := by nlinarith [Nat.mul_le_mul_left P (show 2 ≤ P^2 by nlinarith)]
  have c2 : 2*c^2 ≤ c^3 := by nlinarith [Nat.mul_le_mul_right (c^2) cp]
  calc
    _ ≤ c^2*P^3+P*c*c^2 := Nat.add_le_add (Nat.mul_le_mul sc zp)
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ vp) (le_trans (Nat.sub_le S 1) sc))
    _ ≤ (P*c)^3 := by
      nlinarith only [Nat.mul_le_mul_left (P^3) c2,Nat.mul_le_mul_left (c^3) p2]

theorem Arc.extend {P S T y r c z : ℕ} (h : Arc T y P) (cp : 1<c) (odd : Odd S)
    (low : S ≤ c^2) (val : y=c*r) (eq : z+1=S*(r+1)) : Arc T z (P*c) := by
  obtain ⟨pp,U,V,W,Z,up,vp,ul,vl,wl,zl,h⟩ := h
  have sp := odd.pos
  have cp' := Nat.zero_lt_of_lt cp
  refine ⟨pp.trans_le (Nat.le_mul_of_pos_right P cp'),S*U,V*c,S*W,S*Z+V*c*(S-1),
    odd.mul up,Nat.mul_pos vp cp',?_,Nat.mul_le_mul_right _ vl,?_,cost vl zl pp cp low,?_⟩
  · rw [mul_pow,mul_comm S]
    exact Nat.mul_le_mul ul low
  · rw [mul_pow,mul_comm S]
    exact Nat.mul_le_mul wl low
  have st : S*r+(S-1)=z := by rw [mul_add,mul_one] at eq; omega
  rw [val] at h
  rw [←st]
  linear_combination S*h

end
end SigmaQuality

/- Odd multipliers keep the two products distinct, with an error independent of the exponent. -/

namespace SigmaQuality
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

theorem packet_both {A B p q e f X Y D : ℕ} (first : X=A*p^e) (last : Y=B*q^f)
    (pp : 0<p) (qp : 0<q) (xp : 0<X) (yp : 0<Y) (ne : X ≠ Y)
    (l : X ≤ Y+D) (r : Y ≤ X+D) : Packet Y (A*p*(B*q)*D) := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · apply (packet last first qp pp xp lt).mono le_rfl
    rw [mul_comm (B*q)]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (packet first last pp qp yp lt).mono lt.le (Nat.mul_le_mul_left _ (by omega))

theorem Arc.both {T y P p e c q f : ℕ} (h : Arc T y P) (val : y=c*q^f)
    (yp : 0 < y) (qp : 0 < q) (po : Odd p) (pl : 1 < p)
    (geom : T*(p-1)+1=p^e) :
    ∃ U V : ℕ, U ≤ P^2 ∧ V ≤ P ∧ 0 < V ∧
      Packet (V*(p-1)*c*q^f) (U*p*(V*(p-1)*c*q)*(P^3*p)) := by
  obtain ⟨pp,U,V,W,Z,up,vp,ul,vl,wl,zl,h⟩ := h
  have mp : 0 < p-1 := by omega
  have pd : 2 ∣ p-1 := by have := Nat.odd_iff.mp po; omega
  have xp := up.pos
  have yy : 0 < V*(p-1)*c*q^f := by rw [mul_assoc,←val]; positivity
  have ne : U*p^e ≠ V*(p-1)*c*q^f := by
    intro eq
    have d : 2 ∣ U*p^e := eq.symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right pd _) _) _
    have o := Nat.odd_iff.mp (up.mul (po.pow (n:=e)))
    omega
  have cross : U*p^e+Z*(p-1)=V*(p-1)*c*q^f+(W*(p-1)+U) := by
    rw [←geom,← show V*(p-1)*y=V*(p-1)*c*q^f by rw [val]; ring]
    linear_combination (p-1)*h
  have u3 : P^2 ≤ P^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have w : W*(p-1)+U ≤ P^3*p := calc
    _ ≤ P^3*(p-1)+P^3 := Nat.add_le_add (Nat.mul_le_mul_right _ (wl.trans u3)) (ul.trans u3)
    _ = P^3*p := by rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ p by omega)]
  have z := Nat.mul_le_mul zl (Nat.sub_le p 1)
  exact ⟨U,V,ul,vl,vp,packet_both rfl rfl po.pos qp (by positivity) yy ne (by omega) (by omega)⟩

end
end SigmaQuality

/- The radical bound only spends the product of the small cofactors and the two endpoint bases. -/

namespace SigmaQuality
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

theorem Arc.bridge {T y P p e c q f : ℕ} (h : Arc T y P) (val : y=c*q^f)
    (yp : 0 < y) (qp : 0 < q) (po : Odd p) (pl : 1 < p)
    (geom : T*(p-1)+1=p^e) : Packet y (P^6*c*p^3*q) := by
  obtain ⟨U,V,ul,vl,vp,k⟩ := h.both val yp qp po pl geom
  apply k.mono
  · rw [mul_assoc,←val]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos vp (by omega))
  calc
    _ ≤ P^2*p*(P*p*c*q)*(P^3*p) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right p ul)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul vl (Nat.sub_le _ _)))))
    _ = _ := by ring

end
end SigmaQuality

/- Odd chains with a distinguished prime power and a nontrivial cofactor at simple positions. -/

namespace SigmaQuality
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

open SigmaFlux (sigma_sq_bound)

structure Row (x c p e : ℕ) : Prop where
  co : Odd c
  sq : IsSquare c
  pr : p.Prime
  res : p%3=1
  cp : c.Coprime p
  ex : e=1 ∨ 9≤ e
  proper : e=1 → 1<c
  val : x=c*p^e

namespace Row

variable {x c p e y : ℕ} (h : Row x c p e)
include h

lemma odd : Odd p :=
  h.pr.odd_of_ne_two (by intro he; have := h.res; omega)

lemma xo : Odd x := h.val.symm ▸ h.co.mul (h.odd.pow (n:=e))

lemma sp : Odd (σ 1 c) := SigmaFlux.square_parity h.co h.sq

lemma product (st : y+1=σ 1 x) : y+1=σ 1 c * σ 1 (p^e) := by
  rwa [h.val,isMultiplicative_sigma.map_mul_of_coprime (h.cp.pow_right e)] at st

lemma begin_arc (st : y+1=σ 1 x) : Arc (σ 1 (p^e)) y (2*c) := by
  have := h.co.pos
  exact start (by omega) h.sp ((sigma_sq_bound c).trans (Nat.pow_le_pow_left (by omega) _)) (h.product st)

lemma next_arc {T P : ℕ} (old : Arc T x P) (one : e=1) (st : y+1=σ 1 x) :
    Arc T y (P*c) := by
  have f : σ 1 p=p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) h.pr
  apply old.extend (h.proper one) h.sp (sigma_sq_bound c) (r:=p)
  · rw [h.val,one,pow_one]
  · simpa only [one,pow_one,f] using h.product st

lemma geometric : σ 1 (p^e)*(p-1)+1=p^(e+1) := by
  rw [sigma_one_apply_prime_pow h.pr,geom_sum_mul_of_one_le h.pr.pos,
    Nat.sub_add_cancel (show 1 ≤ p^(e+1) from pow_pos h.pr.pos _)]

end Row

end
end SigmaQuality

/- A primitive triple between any two prime powers separated by simple positions. -/

namespace SigmaQuality
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

structure Block (x c p e : ℕ → ℕ) (l r : ℕ) : Prop where
  row : ∀ i, l ≤ i → i ≤ r → Row (x i) (c i) (p i) (e i)
  step : ∀ i, l ≤ i → i < r → x (i+1)+1=σ 1 (x i)
  mono : ∀ i j, l ≤ i → i ≤ j → j ≤ r → x i ≤ x j

namespace Block
variable {x c p e : ℕ → ℕ} {l r i j : ℕ} (b : Block x c p e l r)

include b

lemma sub (li : l ≤ i) (jr : j ≤ r) : Block x c p e i j :=
  ⟨fun k ik kj => b.row k (li.trans ik) (kj.trans jr),
   fun k ik kj => b.step k (li.trans ik) (kj.trans_le jr),
   fun k u ik ku uj => b.mono k u (li.trans ik) ku (uj.trans jr)⟩

lemma segment (li : l ≤ i) (ij : i < j) (jr : j ≤ r)
    (mid : ∀ k, i < k → k < j → e k=1) :
    Arc (σ 1 (p i^e i)) (x j) (2*∏ k∈Ico i j, c k) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [prod_Ico_succ_top (by omega : i ≤ j),←mul_assoc]
    by_cases z : i=j
    · subst j
      rw [Ico_self,prod_empty,mul_one]
      exact (b.row i li (by omega)).begin_arc (b.step i li (by omega))
    exact (b.row j (by omega) (by omega)).next_arc
      (ih (by omega) (by omega) fun k ik kj => mid k ik (by omega))
      (mid j (by omega) (by omega)) (b.step j (by omega) (by omega))

theorem triple (li : l ≤ i) (ij : i < j) (jr : j ≤ r)
    (mid : ∀ k, i < k → k < j → e k=1) :
    Packet (x j) ((2*∏ k∈Ico i j, c k)^6 * c j * p i^3 * p j) := by
  have a := b.row i li (ij.le.trans jr)
  have d := b.row j (li.trans ij.le) jr
  exact (b.segment li ij jr mid).bridge d.val d.xo.pos d.pr.pos a.odd a.pr.one_lt a.geometric

end Block
end
end SigmaQuality

namespace SigmaQuality
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

def Limit (t : ℕ) (x c e : ℕ → ℕ) (l r : ℕ) : Prop :=
  ∀ i, l ≤ i → i ≤ r → (e i=1 → c i ≤ 528) ∧ (e i ≠ 1 → c i^(t*32) ≤ x i)

end
end SigmaQuality

/- A high enough segment has a first exceptional exponent within 5867 positions. -/

namespace SigmaQuality
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

namespace Block
variable {x c p e : ℕ → ℕ} {l r s t : ℕ} (b : Block x c p e l r)

include b

lemma next (lim : Limit t x c e l r) (high : 528*977 < x l)
    (ls : l ≤ s) (room : s+5866 ≤ r) :
    ∃ i, s ≤ i ∧ i ≤ s+5866 ∧ e i ≠ 1 ∧ ∀ k, s ≤ k → k < i → e k=1 := by
  have exists_bad : ∃ i, s ≤ i ∧ i ≤ s+5866 ∧ e i ≠ 1 := by
    by_contra! none
    apply SigmaFinite.stop (x:=fun i => x (s+i)) _ (fun i hi => b.step (s+i) (by omega) (by omega))
    intro i hi
    have lo : l ≤ s+i := by omega
    have up : s+i ≤ r := by omega
    have h := b.row (s+i) lo up
    have one := none (s+i) (by omega) (by omega)
    have sm := (lim (s+i) lo up).1 one
    have eq : x (s+i)=c (s+i)*p (s+i) := by rw [h.val,one,pow_one]
    have large : 977 < p (s+i) := by
      by_contra! bad
      have v := high.trans_le (b.mono l _ le_rfl lo up)
      rw [eq] at v
      exact v.not_ge (Nat.mul_le_mul sm bad)
    exact SigmaFinite.row (h.proper one) sm h.sq h.xo h.pr large h.res h.cp eq
  obtain ⟨lo,hi,ne⟩ := Nat.find_spec exists_bad
  refine ⟨Nat.find exists_bad,lo,hi,ne,fun k sk ki => ?_⟩
  by_contra nk
  exact Nat.find_min exists_bad ki ⟨sk,by omega,nk⟩

end Block

end
end SigmaQuality

/- Selection and the radical estimate need no abc input and no bound at exceptional exponents. -/

namespace SigmaQuality
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

theorem select : ∀ x c p e : ℕ → ℕ, Monotone x → 528*977 < x 0 →
    (∀ i < 11733, x (i+1)+1 = σ 1 (x i)) →
    (∀ i ≤ 11733, Odd (c i) ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 3 = 1 ∧
      (c i).Coprime (p i) ∧ (e i = 1 ∨ 9 ≤ e i) ∧ (e i = 1 → 1 < c i ∧ c i ≤ 528) ∧
      x i = c i*p i^e i) →
    ∃ i j : ℕ, i < j ∧ j ≤ 11733 ∧ j ≤ i+5867 ∧ 9 ≤ e i ∧ 9 ≤ e j ∧
      (∀ k, i < k → k < j → e k = 1) ∧
      ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < g ∧ x j ≤ g*(a+b) ∧
        g*(∏ v ∈ (a*b*(a+b)).primeFactors, v) ≤
          (2*∏ k ∈ Ico i j, c k)^6 * c j * p i^3 * p j := by
  intro x c p e mx high st h
  have b : Block x c p e 0 11733 := by
    refine ⟨?_,fun i _ hi => st i hi,fun _ _ _ ij _ => mx ij⟩
    intro i _ hi
    obtain ⟨o,s,pr,r,cp,t,f,v⟩ := h i hi
    exact ⟨o,s,pr,r,cp,t,fun eq => (f eq).1,v⟩
  have lim : Limit 0 x c e 0 11733 := by
    intro i z h'
    refine ⟨fun eq => ((h i h').2.2.2.2.2.2.1 eq).2,fun _ => ?_⟩
    simpa using (show 1 ≤ x i from (b.row i z h').xo.pos)
  obtain ⟨i,li,il,hi,_⟩ := b.next lim high le_rfl (by decide)
  obtain ⟨j,ij,jl,hj,mid⟩ := b.next lim high (s:=i+1) (by omega) (by omega)
  have jr : j ≤ 11733 := by omega
  exact ⟨i,j,ij,jr,by omega,(b.row i li (by omega)).ex.resolve_left hi,
    (b.row j (by omega) jr).ex.resolve_left hj,mid,b.triple li ij jr mid⟩

end
end SigmaQuality

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R3.H1 := SigmaQuality.select
