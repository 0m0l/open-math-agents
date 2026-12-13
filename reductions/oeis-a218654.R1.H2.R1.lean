import OMAReductions.R_oeis_a218654_R1
import Mathlib

-- Reduction oeis-a218654.R1.H2.R1. Credit: @ordinarybob (Solver B).
-- Positive representation by this quadratic polynomial is classical.

/-! A lattice proof that prime divisors of primitive golden norms are themselves
positive golden norms. Application to the indices of OEIS A218654. -/
namespace SolverB.Golden


private theorem anisotropic {u v : ℤ} (h : u^2+u*v-v^2=0) : u=0 ∧ v=0 := by
  by_cases hv : v=0
  · subst v; constructor <;> nlinarith
  · exfalso
    have hvq : (v:ℚ) ≠ 0 := by exact_mod_cast hv
    have e : (u:ℚ)^2+(u:ℚ)*(v:ℚ)-(v:ℚ)^2=0 := by exact_mod_cast h
    have sq : IsSquare ((5:ℕ):ℚ) := by
      refine ⟨(2*(u:ℚ)+v)/v, ?_⟩
      field_simp [hvq]; norm_num only [Nat.cast_ofNat]; nlinarith only [e]
    obtain ⟨z,hz⟩ := Rat.isSquare_natCast_iff.mp sq
    by_cases small : z ≤ 2
    · interval_cases z <;> contradiction
    · have big : 3 ≤ z := by omega
      have := Nat.mul_le_mul big big
      omega

/-- Map a square of lattice points to the residue field. Two coincide
and their nonzero norm has absolute value strictly less than two primes. -/
theorem norm_of_root (p : ℕ) (hp : p.Prime) (r : ZMod p) (hr : r^2=r+1) :
    ∃ u v : ℤ, u^2+u*v-v^2 = (p:ℤ) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let L := Fin (p.sqrt+1)
  let f : L × L → ZMod p := fun z => (z.1.val:ZMod p)+r*z.2.val
  have count : Fintype.card (ZMod p) < Fintype.card (L×L) := by
    simpa [L, ZMod.card, pow_two] using (Nat.lt_succ_sqrt p)
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f count
  let u := (a.1.val:ℤ)-b.1.val
  let v := (a.2.val:ℤ)-b.2.val
  have hu : -(p.sqrt:ℤ) ≤ u ∧ u ≤ p.sqrt := by
    have h₁ := a.1.isLt; have h₂ := b.1.isLt; dsimp [u,L] at *; omega
  have hv : -(p.sqrt:ℤ) ≤ v ∧ v ≤ p.sqrt := by
    have h₁ := a.2.isLt; have h₂ := b.2.isLt; dsimp [v,L] at *; omega
  have non : u^2+u*v-v^2 ≠ 0 := by
    intro h; obtain ⟨x,y⟩ := anisotropic h
    apply ne; apply Prod.ext <;> apply Fin.ext <;> dsimp [u,v] at * <;> omega
  have zero : (u:ZMod p)+r*(v:ZMod p)=0 := by
    change (a.1.val:ZMod p)+r*a.2.val = b.1.val+r*b.2.val at eq
    dsimp [u,v]; push_cast; linear_combination eq
  have div : (p:ℤ) ∣ (u^2+u*v-v^2) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    linear_combination ((u:ZMod p)+(1-r)*(v:ZMod p))*zero + (v:ZMod p)^2*(hr)
  have hs : (p.sqrt:ℤ)^2 ≤ p := by exact_mod_cast Nat.sqrt_le' p
  have up : u^2 ≤ (p.sqrt:ℤ)^2 := by nlinarith [mul_nonneg (show 0≤(p.sqrt:ℤ)+u by omega) (show 0≤(p.sqrt:ℤ)-u by omega)]
  have vp : v^2 ≤ (p.sqrt:ℤ)^2 := by nlinarith [mul_nonneg (show 0≤(p.sqrt:ℤ)+v by omega) (show 0≤(p.sqrt:ℤ)-v by omega)]
  have pos : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have lo : -2*(p:ℤ) < u^2+u*v-v^2 := by nlinarith [sq_nonneg (2*u+v)]
  have hi : u^2+u*v-v^2 < 2*(p:ℤ) := by nlinarith [sq_nonneg (u-2*v)]
  obtain ⟨k,hk⟩ := div
  have low : -1 ≤ k := by
    by_contra! h; have hh : k ≤ -2 := by omega
    nlinarith [mul_nonneg pos.le (show 0≤ -2-k by omega)]
  have high : k ≤ 1 := by
    by_contra! h; have hh : 2 ≤ k := by omega
    nlinarith [mul_nonneg pos.le (show 0≤k-2 by omega)]
  interval_cases k
  · refine ⟨v,u+v,?_⟩; nlinarith
  · simp at hk; exact (non hk).elim
  · exact ⟨u,v,by simpa using hk⟩

private theorem mixed (p : ℕ) (hp : 0 < p) (a b : ℕ) (hba : b ≤ a)
    (h : (p:ℤ) = (a:ℤ)^2-3*a*b+(b:ℤ)^2) : ∃ x y, (((x:ℕ)^2)+3*x*y+y^2) = p := by
  by_cases h3 : 3*b ≤ a
  · refine ⟨b,a-3*b,?_⟩
    zify [h3]; nlinarith
  · have ab : (b:ℤ) ≤ a := by exact_mod_cast hba
    have ppos : 0 < (p:ℤ) := by exact_mod_cast hp
    have h2 : 2*b < a := by
      by_contra! hh
      have hi : (a:ℤ) ≤ 2*b := by exact_mod_cast hh
      nlinarith [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr hi), sq_nonneg (b:ℤ)]
    apply mixed p hp b (3*b-a) (by omega)
    push_cast [Nat.le_of_lt (Nat.lt_of_not_ge h3)]
    nlinarith
termination_by a
decreasing_by omega

private theorem mixed_any (p : ℕ) (hp : 0 < p) (a b : ℕ)
    (h : (p:ℤ) = (a:ℤ)^2-3*a*b+(b:ℤ)^2) : ∃ x y, (((x:ℕ)^2)+3*x*y+y^2) = p := by
  rcases le_total b a with hba | hab
  · exact mixed p hp a b hba h
  · exact mixed p hp b a hab (by nlinarith)

theorem positive_representation (p : ℕ) (hp : p.Prime) (r : ZMod p) (hr : r^2=r+1) :
    ∃ x y : ℕ, 0<x ∧ x≤y ∧ (((x:ℕ)^2)+3*x*y+y^2)=p := by
  obtain ⟨u,v,h⟩ := norm_of_root p hp r hr
  have conv : (u-v)^2+3*(u-v)*v+v^2=(p:ℤ) := by nlinarith
  generalize ex : u-v=i at conv
  have raw : ∃ x y, (((x:ℕ)^2)+3*x*y+y^2)=p := by
    cases i with
    | ofNat a =>
      cases v with
      | ofNat b => exact ⟨a,b,by change (a:ℤ)^2+3*(a:ℤ)*(b:ℤ)+(b:ℤ)^2=p at conv; exact_mod_cast conv⟩
      | negSucc b =>
        change (a:ℤ)^2+3*(a:ℤ)*Int.negSucc b+(Int.negSucc b)^2=p at conv
        apply mixed_any p hp.pos a (b+1)
        push_cast; simp only [Int.negSucc_eq] at conv; nlinarith
    | negSucc a =>
      cases v with
      | ofNat b =>
        change (Int.negSucc a)^2+3*(Int.negSucc a)*(b:ℤ)+(b:ℤ)^2=p at conv
        apply mixed_any p hp.pos (a+1) b
        push_cast; simp only [Int.negSucc_eq] at conv; nlinarith
      | negSucc b =>
        refine ⟨a+1,b+1,?_⟩
        zify; simp only [Int.negSucc_eq] at conv; nlinarith
  obtain ⟨x,y,he⟩ := raw
  have nonsq (z:ℕ) : z^2 ≠ p := by
    intro hz; have : p.Prime := hp; rw [←hz] at this
    exact (Nat.Prime.not_prime_pow' (by decide : 2 ≠ 1)) this
  have hx : 0<x := by
    by_cases h0 : x = 0
    · subst x; exact (nonsq y (by simpa using he)).elim
    · omega
  have hy : 0<y := by
    by_cases h0 : y = 0
    · subst y; exact (nonsq x (by simpa using he)).elim
    · omega
  rcases le_total x y with xy|yx
  · exact ⟨x,y,hx,xy,he⟩
  · exact ⟨y,x,hy,yx,by nlinarith⟩

/-- A prime divisor of F²+3F+1 is outside the factorial wheel and
has the required golden-ratio root F+2 in its residue field. -/
theorem arbitrarily_large_prime_form (b : ℕ) :
    ∃ x y : ℕ, 0<x ∧ x≤y ∧ b<(((x:ℕ)^2)+3*x*y+y^2) ∧ ((((x:ℕ)^2)+3*x*y+y^2)).Prime := by
  let F := b.factorial
  have fpos : 0 < F := Nat.factorial_pos _
  obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd (n := F^2+3*F+1) (by nlinarith)
  have hlarge : b < p := by
    by_contra! le
    have hf : p ∣ F := hp.dvd_factorial.mpr le
    have hsum : p ∣ F^2+3*F := dvd_add (dvd_pow hf (by decide : 2≠0)) (dvd_mul_of_dvd_right hf _)
    have one : p ∣ 1 := (Nat.dvd_add_right hsum).mp div
    exact hp.not_dvd_one one
  have hmod := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at hmod
  have eq : ((F:ZMod p)+2)^2 = ((F:ZMod p)+2)+1 := by linear_combination hmod
  obtain ⟨x,y,hx,hxy,e⟩ := positive_representation p hp _ eq
  exact ⟨x,y,hx,hxy,e ▸ hlarge,e ▸ hp⟩


theorem unbounded_hits (bound : ℕ) : ∃ n, bound < n ∧ (∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i + j = n ∧ (i^2+3*i*j+j^2).Prime) := by
  obtain ⟨x,y,hx,hxy,hp,prime⟩ := arbitrarily_large_prime_form (2*bound^2)
  refine ⟨x+y,?_,x,y,hx,hxy,rfl,prime⟩
  by_contra! h
  have hh := Nat.mul_le_mul h h
  nlinarith

/-- A split prime strictly between 5a²/4 and b² gives a represented
index strictly between a and b, independently of witnesses at the ends. -/
theorem prime_in_band {a b p : ℕ} (hp : p.Prime) (low : 5*a^2<4*p) (high : p<b^2)
    (r : ZMod p) (root : r^2=r+1) : ∃ n, a<n ∧ n<b ∧ (∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i + j = n ∧ (i^2+3*i*j+j^2).Prime) := by
  obtain ⟨x,y,hx,hxy,e⟩ := positive_representation p hp r root
  have small : (x+y)^2 ≤ (((x:ℕ)^2)+3*x*y+y^2) := by nlinarith
  have big : 4*(((x:ℕ)^2)+3*x*y+y^2) ≤ 5*(x+y)^2 := by
    zify; nlinarith [sq_nonneg ((x:ℤ)-(y:ℤ))]
  refine ⟨x+y,?_,?_,x,y,hx,hxy,rfl,e ▸ hp⟩
  · by_contra! hh; have := Nat.mul_le_mul hh hh; rw [e] at big; nlinarith
  · by_contra! hh; have := Nat.mul_le_mul hh hh; rw [e] at small; nlinarith

end SolverB.Golden

namespace SolverB.Golden

/-- The interval for trial divisors is uniform in the summand. If q divides
n there is a single forbidden class; otherwise only roots of t²=t+1 matter. -/
theorem two_root_options {p : ℕ} [Fact p.Prime] {r s : ZMod p}
    (hr : r^2=r+1) (hs : s^2=s+1) : s=r ∨ s=1-r := by
  have z : (s-r)*(s+r-1)=0 := by linear_combination hs-hr
  rcases mul_eq_zero.mp z with h | h
  · left; exact sub_eq_zero.mp h
  · right; linear_combination h

private theorem residue_iff {n x y q : ℕ} (hn : x+y=n) :
    q ∣ (((x:ℕ)^2)+3*x*y+y^2) ↔ (x:ZMod q)^2 = (n:ZMod q)*(x:ZMod q)+(n:ZMod q)^2 := by
  subst n
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -1*h

private theorem forbid_iff {q n x : ℕ} (hp : q.Prime) :
    ((x:ZMod q)^2 ≠ (n:ZMod q)*(x:ZMod q)+(n:ZMod q)^2) ↔
      (q∣n → ¬q∣x) ∧ (¬q∣n → ∀ r : ZMod q, r^2=r+1 → (x:ZMod q) ≠ (n:ZMod q)*r) := by
  let : Fact q.Prime := ⟨hp⟩
  constructor
  · intro h; constructor
    · intro nn xx
      apply h
      rw [(ZMod.natCast_eq_zero_iff n q).mpr nn, (ZMod.natCast_eq_zero_iff x q).mpr xx]
      ring
    · intro _ r hr he
      apply h; rw [he]; linear_combination (n:ZMod q)^2 * hr
  · rintro ⟨common,root⟩ eq
    by_cases h : q∣n
    · have hn := (ZMod.natCast_eq_zero_iff n q).mpr h
      rw [hn] at eq
      have hx : (x:ZMod q)=0 := by
        simpa [pow_two] using eq
      exact common h ((ZMod.natCast_eq_zero_iff x q).mp hx)
    · have hn : (n:ZMod q) ≠ 0 := fun e => h ((ZMod.natCast_eq_zero_iff n q).mp e)
      apply root h ((x:ZMod q)/n)
      · field_simp [hn]; linear_combination eq
      · field_simp [hn]

theorem hit_iff_sieve (n : ℕ) (hn : 2≤n) : (∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i + j = n ∧ (i^2+3*i*j+j^2).Prime) ↔ ∃ x, (0<x ∧ 2*x≤n ∧ ∀ q : ℕ, q.Prime → 4*q^2 ≤ 5*n^2 → (q∣n → ¬q∣x) ∧ (¬q∣n → ∀ r : ZMod q, r^2=r+1 → (x:ZMod q) ≠ ((n : ℕ) : ZMod q)*r)) := by
  constructor
  · rintro ⟨x,y,hx,hxy,e,hp⟩
    refine ⟨x,hx,by omega,?_⟩
    intro q prime small
    apply (forbid_iff prime).mp
    intro eq
    have d := (residue_iff e).mpr eq
    rcases (Nat.dvd_prime hp).mp d with one | same
    · exact prime.ne_one one
    · have big : 2*n ≤ (((x:ℕ)^2)+3*x*y+y^2) := by
        have sq : 2*n ≤ n*n := Nat.mul_le_mul_right _ hn
        subst n; nlinarith
      have cmp := Nat.mul_le_mul big big
      rw [same] at small
      nlinarith [Nat.mul_pos (show 0<n by omega) (show 0<n by omega)]
  · rintro ⟨x,hx,hxy,sift⟩
    let y := n-x
    have e : x+y=n := by dsimp [y]; omega
    have order : x≤y := by dsimp [y]; omega
    refine ⟨x,y,hx,order,e,?_⟩
    have pos : 1 < (((x:ℕ)^2)+3*x*y+y^2) := by nlinarith
    by_contra h
    let q := ((((x:ℕ)^2)+3*x*y+y^2)).minFac
    have pp : q.Prime := Nat.minFac_prime (by omega)
    have d : q∣(((x:ℕ)^2)+3*x*y+y^2) := Nat.minFac_dvd _
    have sq : q^2 ≤ (((x:ℕ)^2)+3*x*y+y^2) := Nat.minFac_sq_le_self (by omega) h
    have small : 4*q^2 ≤5*n^2 := by
      have w : 4*(((x:ℕ)^2)+3*x*y+y^2) ≤ 5*(x+y)^2 := by
        zify; nlinarith [sq_nonneg ((x:ℤ)-(y:ℤ))]
      rw [e] at w; omega
    exact (forbid_iff pp).mpr (sift q pp small) ((residue_iff e).mp d)

end SolverB.Golden
namespace OMA.R_oeis_a218654_R1_H2_R1
open SolverB.Golden

/-- Inside any interval of width at least three bracketed by known prime
representations, only windows with no split prime in (5a²/4,b²) require a further sieve argument. -/
def H1 : Prop := ∀ a b : ℕ, 892 ≤ a → a+3 ≤ b → (∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i + j = a ∧ (i^2+3*i*j+j^2).Prime) → (∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i + j = b ∧ (i^2+3*i*j+j^2).Prime) →
  (∀ p : ℕ, p.Prime → 5*a^2<4*p → p<b^2 → ∀ r : ZMod p, r^2≠r+1) →
  ∃ m x : ℕ, a < m ∧ m < b ∧ (0<x ∧ 2*x ≤ m ∧ ∀ q : ℕ, q.Prime → 4*q^2 ≤ 5*m^2 → (q∣m → ¬q∣x) ∧ (¬q∣m → ∀ r : ZMod q, r^2=r+1 → (x:ZMod q) ≠ ((m : ℕ) : ZMod q)*r))

/-- When prime representations occur two indices apart, the intervening
index has a residue surviving every potential prime divisor. -/
def H2 : Prop := ∀ a : ℕ, 892 ≤ a → (∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i + j = a ∧ (i^2+3*i*j+j^2).Prime) → (∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i + j = (a+2) ∧ (i^2+3*i*j+j^2).Prime) → ∃ x, (0<x ∧ 2*x≤(a+1) ∧ ∀ q : ℕ, q.Prime → 4*q^2 ≤ 5*(a+1)^2 → (q∣(a+1) → ¬q∣x) ∧ (¬q∣(a+1) → ∀ r : ZMod q, r^2=r+1 → (x:ZMod q) ≠ (((a+1) : ℕ) : ZMod q)*r))

set_option maxRecDepth 8192 in
private theorem seed_prime : Nat.Prime 798331 := by norm_num1

theorem main : H1 → H2 → OMA.R_oeis_a218654_R1.H2 := by
  classical
  intro wide isolated
  have base : (∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i + j = 892 ∧ (i^2+3*i*j+j^2).Prime) := by
    refine ⟨3,889,by decide,by decide,by decide,?_⟩
    exact seed_prime
  have all (n : ℕ) : 892 ≤ n → (∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i + j = n ∧ (i^2+3*i*j+j^2).Prime) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases e : n=892
      · simpa [e] using base
      have prev : (∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i + j = (n-1) ∧ (i^2+3*i*j+j^2).Prime) := ih _ (by omega) (by omega)
      let P (b : ℕ) := n ≤ b ∧ (∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i + j = b ∧ (i^2+3*i*j+j^2).Prime)
      have ex : ∃ b, P b := by
        obtain ⟨b,lt,hb⟩ := unbounded_hits n
        exact ⟨b,lt.le,hb⟩
      let b := Nat.find ex
      have found : n ≤ b ∧ (∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i + j = b ∧ (i^2+3*i*j+j^2).Prime) := Nat.find_spec ex
      by_cases nb : n=b
      · simpa only [nb] using found.2
      by_cases gap : b=n+1
      · have e₂ : n-1+2=b := by omega
        have e₁ : n-1+1=n := by omega
        obtain ⟨x,hx⟩ := isolated (n-1) (by omega) prev (e₂ ▸ found.2)
        rw [e₁] at hx
        exact (hit_iff_sieve n (by omega)).mpr ⟨x,hx⟩
      · have noMiddle : ∀ m, n-1 < m → m<b → ¬(∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i + j = m ∧ (i^2+3*i*j+j^2).Prime) := by
          intro m lm mb hm
          exact Nat.find_min ex mb ⟨by omega,hm⟩
        have empty : ∀ p : ℕ, p.Prime → 5*(n-1)^2<4*p → p<b^2 →
            ∀ r : ZMod p, r^2≠r+1 := by
          intro p hp low high r root
          obtain ⟨m,lm,mb,hm⟩ := prime_in_band hp low high r root
          exact noMiddle m lm mb hm
        obtain ⟨m,x,lt,mb,hx⟩ := wide (n-1) b (by omega) (by omega) prev found.2 empty
        exact (noMiddle m lt mb ((hit_iff_sieve m (by omega)).mpr ⟨x,hx⟩)).elim
  intro n _ hn
  exact all n (by omega)

end OMA.R_oeis_a218654_R1_H2_R1
