import OMAReductions.R_oeis_a082607_R1
/-!
A082607, resolution into arithmetic, first encounters and exceptional returns.
Credit: qtyan0721. Following the finite-hit lemma of RiverMint78 and
shika198610 (#181102), we focus on tests by numbers with at most two
root pairs. The bypass theorem isolates the only slope at which a small
fresh candidate can be skipped, using the previous greedy step. H1 is a
special case of R. J. Lemke Oliver, Almost-primes represented by quadratic
polynomials, Theorem 1 (not imported here). All three inputs are open in
this file. This argument is independent of the CRT counting reduction.
-/
namespace OMA.R_oeis_a082607_R1_H2_R3
open OMA.S_oeis_a082607

theorem sign_choice {p x u v : ℕ} (hp : p.Prime) (hx : p ∣ x)
    (hu : x ∣ u^2+1) (hv : x ∣ v^2+1) (lt : u < v) :
    p ∣ v-u ∨ p ∣ v+u := by
  have h := Nat.dvd_sub (hx.trans hv) (hx.trans hu)
  have e : (v^2+1)-(u^2+1)=(v-u)*(v+u) := by
    have a := Nat.sub_add_cancel lt.le
    have b := Nat.sub_add_cancel (show u^2+1≤v^2+1 by nlinarith)
    nlinarith [congrArg (fun n => n*(v+u)) a]
  exact hp.dvd_mul.mp (e ▸ h : p ∣ (v-u)*(v+u))

theorem opposite_signs {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime) (neq : p ≠ q)
    (hu : p*q ∣ u^2+1) (hv : p*q ∣ v^2+1) (lt : u<v) (sm : u+v<p*q) :
    (p ∣ v-u ∧ q ∣ v+u) ∨ (q ∣ v-u ∧ p ∣ v+u) := by
  have co := (Nat.coprime_primes hp hq).mpr neq
  rcases sign_choice hp (dvd_mul_right p q) hu hv lt with h|h <;>
    rcases sign_choice hq (dvd_mul_left q p) hu hv lt with k|k
  · have := Nat.le_of_dvd (by omega : 0<v-u) (co.mul_dvd_of_dvd_of_dvd h k)
    omega
  · exact .inl ⟨h,k⟩
  · exact .inr ⟨k,h⟩
  · have := Nat.le_of_dvd (by omega : 0<v+u) (co.mul_dvd_of_dvd_of_dvd h k)
    omega

theorem triple_impossible {p q u v w : ℕ} (hp : p.Prime) (hq : q.Prime) (neq : p ≠ q)
    (hu : p*q ∣ u^2+1) (hv : p*q ∣ v^2+1) (hw : p*q ∣ w^2+1)
    (lt : u<v) (lt' : v<w) (sm : v+w<p*q) : False := by
  have co := (Nat.coprime_primes hp hq).mpr neq
  have neg : ¬p*q ∣ w-v := fun h => by
    have := Nat.le_of_dvd (by omega : 0<w-v) h
    omega
  have pos : ¬p*q ∣ w+v := fun h => by
    have := Nat.le_of_dvd (by omega : 0<w+v) h
    omega
  rcases opposite_signs hp hq neq hu hv lt (by omega) with ⟨h,k⟩|⟨h,k⟩ <;>
    rcases opposite_signs hp hq neq hu hw (by omega) (by omega) with ⟨l,m⟩|⟨l,m⟩
  · exact neg (co.mul_dvd_of_dvd_of_dvd
      (by simpa only [show w-u-(v-u)=w-v by omega] using Nat.dvd_sub l h)
      (by simpa only [show w+u-(v+u)=w-v by omega] using Nat.dvd_sub m k))
  · exact pos (co.mul_dvd_of_dvd_of_dvd
      (by simpa only [show v-u+(w+u)=w+v by omega] using dvd_add h m)
      (by simpa only [show v+u+(w-u)=w+v by omega] using dvd_add k l))
  · exact pos (co.mul_dvd_of_dvd_of_dvd
      (by simpa only [show v+u+(w-u)=w+v by omega] using dvd_add k l)
      (by simpa only [show v-u+(w+u)=w+v by omega] using dvd_add h m))
  · exact neg (co.mul_dvd_of_dvd_of_dvd
      (by simpa only [show w+u-(v+u)=w-v by omega] using Nat.dvd_sub m k)
      (by simpa only [show w-u-(v-u)=w-v by omega] using Nat.dvd_sub l h))

theorem two_roots {p q u v d : ℕ} (hp : p.Prime) (hq : q.Prime) (neq : p ≠ q)
    (hu : p*q ∣ u^2+1) (hv : p*q ∣ v^2+1) (hd : p*q ∣ d^2+1)
    (lt : u<v) (sm : 2*v<p*q) (lo : d+v<p*q) : d=u ∨ d=v := by
  by_contra! bad
  rcases lt_or_gt_of_ne bad.1 with h|h
  · exact triple_impossible hp hq neq hd hu hv h lt (by omega)
  rcases lt_or_gt_of_ne bad.2 with k|k
  · exact triple_impossible hp hq neq hu hd hv h k lo
  · exact triple_impossible hp hq neq hu hv hd lt k (by omega)

theorem folded_edge {x z s m d : ℕ} (hx : 0<x) (hz : z*x=s^2+1)
    (hm : m*x=d^2+1) (h : s+d=x ∨ x+d=s) : ∃ r : ℕ, m*z=r^2+1 := by
  have e : m+2*s=z+x := by
    apply Nat.eq_of_mul_eq_mul_right hx
    rcases h with h|h
    · rw [← h] at hz hm ⊢
      nlinarith
    · rw [← h] at hz ⊢
      nlinarith
  have id : m*z+2*s*z=z^2+s^2+1 := by
    nlinarith [congrArg (fun i => i*z) e]
  rcases le_total s z with k|k
  · refine ⟨z-s,?_⟩
    have := Nat.sub_add_cancel k
    nlinarith [congrArg (fun i => i*i) this, congrArg (fun i => i*s) this]
  · refine ⟨s-z,?_⟩
    have := Nat.sub_add_cancel k
    nlinarith [congrArg (fun i => i*i) this, congrArg (fun i => i*z) this]

theorem fold_root {z x s v : ℕ} (hz : z*x=s^2+1) (h : v<s) (hi : s+v<2*x) :
    ∃ d : ℕ, x ∣ d^2+1 ∧ d+v<x ∧ (s+d=x ∨ x+d=s) := by
  rcases le_total s x with k|k
  · refine ⟨x-s,⟨z+x-2*s,?_⟩,by omega,.inl (by omega)⟩
    have h0 : 2*s≤z+x := by nlinarith [sq_nonneg ((x:ℤ)-z)]
    have e := Nat.sub_add_cancel h0
    have f := Nat.sub_add_cancel k
    nlinarith [congrArg (fun i => i*x) e,congrArg (fun i => i*i) f,
        congrArg (fun i => i*s) f]
  · refine ⟨s-x,⟨z+x-2*s,?_⟩,by omega,.inr (by omega)⟩
    have h0 : 2*s≤z+x := by nlinarith [sq_nonneg ((x:ℤ)-z)]
    have e := Nat.sub_add_cancel h0
    have f := Nat.sub_add_cancel k
    nlinarith [congrArg (fun i => i*x) e,congrArg (fun i => i*i) f,
        congrArg (fun i => i*x) f]

/-- Skipping a fresh small neighbor requires two distinct prime factors
and a sharp lower bound on the incoming square root. -/
theorem bypass {a : ℕ → ℕ} (ha : IsA082607 a) {i b v s : ℕ}
    (typeX : (a (i+1)).Prime ∨
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ a (i+1)=p*q)
    (hb : b*a (i+1)=v^2+1) (small : 4*b<a (i+1))
    (fresh : ∀ j ≤ i+1, a j ≠ b) (skip : a (i+2)<b)
    (hz : a i*a (i+1)=s^2+1) :
    ¬ (a (i+1)).Prime ∧ 2*a (i+1) ≤ s+v ∧ 9*a (i+1)<4*a i := by
  set x := a (i+1)
  obtain ⟨u,hu⟩ := (ha.2 (i+1)).1.2
  change a (i+2)*x=u^2+1 at hu
  have ux : x ∣ u^2+1 := ⟨a (i+2),by rw [← hu,mul_comm]⟩
  have vx : x ∣ v^2+1 := ⟨b,by rw [← hb,mul_comm]⟩
  have xp : 0<x := by omega
  have uv : u<v := by nlinarith [Nat.mul_lt_mul_of_pos_right skip xp]
  have sm : 2*v<x := by nlinarith [Nat.mul_lt_mul_of_pos_right small xp]
  have np : ¬ x.Prime := by
    intro pr
    rcases sign_choice pr dvd_rfl ux vx uv with h|h
    · have := Nat.le_of_dvd (by omega : 0<v-u) h
      omega
    · have := Nat.le_of_dvd (by omega : 0<v+u) h
      omega
  obtain ⟨p,q,hp,hq,ne,eq⟩ := typeX.resolve_left np
  change x=p*q at eq
  have only (d : ℕ) (hd : x ∣ d^2+1) (hs : d+v<x) : d=u ∨ d=v := by
    rw [eq] at ux vx hd sm hs
    exact two_roots hp hq ne ux vx hd uv sm hs
  have fc : ∀ j ≤ i+1, a j ≠ a (i+2) := (ha.2 (i+1)).1.1
  have big : 2*x ≤ s+v := by
    by_contra! hi
    have vs : v<s := by
      by_contra! h
      have sx : x ∣ s^2+1 := ⟨a i,by rw [←hz,mul_comm]⟩
      rcases only s sx (by omega) with H|H
      · exact fc i (by omega) (Nat.eq_of_mul_eq_mul_right xp (by rw [hz,hu,H]))
      · exact fresh i (by omega) (Nat.eq_of_mul_eq_mul_right xp (by rw [hz,hb,H]))
    obtain ⟨d,hd,low,h⟩ := fold_root hz vs hi
    rcases only d hd low with rfl|rfl
    · have := (ha.2 i).2 (show a (i+2) ∈ {k : ℕ | (∀ j ≤ i, a j ≠ k) ∧
          ∃ r : ℕ, k*a i=r^2+1} from
          ⟨fun j hj => fc j (by omega), folded_edge xp hz hu h⟩)
      change x≤a (i+2) at this
      omega
    · have := (ha.2 i).2 (show b ∈ {k : ℕ | (∀ j ≤ i, a j ≠ k) ∧
          ∃ r : ℕ, k*a i=r^2+1} from
          ⟨fun j hj => fresh j (by omega), folded_edge xp hz hb h⟩)
      change x≤b at this
      omega
  refine ⟨np,big,?_⟩
  have H : 3*x < 2*s := by omega
  by_contra! bad
  nlinarith [Nat.mul_self_lt_mul_self H,Nat.mul_le_mul_right x bad]

/-- An omitted number has only finitely many opportunities (RiverMint78,
formalized in the sibling reduction R1.H2.R1, PR #181102). -/
theorem last_bound {a : ℕ → ℕ} (ha : IsA082607 a) {b : ℕ} (miss : ∀ n, a n ≠ b) :
    ∃ B : ℕ, ∀ n t : ℕ, b*a n=t^2+1 → n<B := by
  have inj : Function.Injective a := by
    intro i j eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
      exact (ha.2 m).1.1 _ (by omega) eq
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
      exact (ha.2 m).1.1 _ (by omega) eq.symm
  have st : Function.Injective (fun i => a (i+1)) := fun i j h => Nat.succ.inj (inj h)
  obtain ⟨B,hB⟩ := ((Set.finite_Iic b).preimage st.injOn).bddAbove
  refine ⟨B+1,fun n t he => Nat.lt_succ_of_le (hB ?_)⟩
  exact (ha.2 n).2 ⟨fun j _ => miss j,t,he⟩

/-- Arithmetic input. Arbitrarily large odd squarefree almost-prime
neighbors. Informally Lemke Oliver's quadratic P2 theorem suffices. -/
def H1 : Prop := ∀ v : ℕ, InA008784 v → ∀ B : ℕ, ∃ b r : ℕ,
  B<b ∧ v*b=r^2+1 ∧ Odd b ∧
  (b.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ b=p*q)

/-- First opportunity. It suffices to reach one large prime or
semiprime neighbor per sufficiently large odd squarefree P2 target. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA082607 a → ∃ B : ℕ, ∀ b : ℕ,
  B<b → Odd b → (b.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ b=p*q) →
  (∃ r : ℕ, b ∣ r^2+1) →
  ∃ i v : ℕ, 4*b<a (i+1) ∧ b*a (i+1)=v^2+1 ∧
    ((a (i+1)).Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ a (i+1)=p*q)

/-- Return only after an exceptional double descent through a product
of two distinct primes. A later opportunity suffices, with no deadline. -/
def H3 : Prop := ∀ a : ℕ → ℕ, IsA082607 a → ∀ b i s v : ℕ,
  Odd b → (b.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ b=p*q) →
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ a (i+1)=p*q) →
  a i*a (i+1)=s^2+1 → b*a (i+1)=v^2+1 →
  4*b<a (i+1) → 2*a (i+1) ≤ s+v → 9*a (i+1)<4*a i →
  (∀ j ≤ i+1, a j ≠ b) → a (i+2)<b →
  ∃ j w : ℕ, i<j ∧ 4*b<a (j+1) ∧ b*a (j+1)=w^2+1 ∧
    ((a (j+1)).Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ a (j+1)=p*q)

theorem cover_P2 (first : H2) (again : H3) {a : ℕ → ℕ} (ha : IsA082607 a) :
    ∃ B : ℕ, ∀ b : ℕ, B<b → Odd b →
    (b.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ b=p*q) →
    (∃ r : ℕ, b ∣ r^2+1) → ∃ n, a n=b := by
  obtain ⟨B,hit⟩ := first a ha
  refine ⟨B,?_⟩
  intro b large odd typ root
  by_contra! miss
  have recur (k : ℕ) : ∃ i v : ℕ, k ≤ i ∧ 4*b<a (i+1) ∧ b*a (i+1)=v^2+1 ∧
      ((a (i+1)).Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ a (i+1)=p*q) := by
    induction k with
    | zero =>
      obtain ⟨i,v,l,e,t⟩ := hit b large odd typ root
      exact ⟨i,v,Nat.zero_le _,l,e,t⟩
    | succ k ih =>
      obtain ⟨i,v,ki,l,e,t⟩ := ih
      obtain ⟨s,hs⟩ := (ha.2 i).1.2
      rw [mul_comm] at hs
      have fresh : ∀ j ≤ i+1, a j ≠ b := fun j _ => miss j
      have skip : a (i+2)<b := lt_of_le_of_ne ((ha.2 (i+1)).2 ⟨fresh,v,e⟩) (miss _)
      obtain ⟨np,sharp,drop⟩ := bypass ha t e l fresh skip hs
      obtain ⟨j,w,ij,hj⟩ := again a ha b i s v odd typ (t.resolve_left np)
        hs e l sharp drop fresh skip
      exact ⟨j,w,by omega,hj⟩
  obtain ⟨K,hK⟩ := last_bound ha miss
  obtain ⟨i,v,ki,_,e,_⟩ := recur K
  have := hK _ _ e
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a082607_R1.H2 := by
  intro arithmetic first again a ha v hv
  obtain ⟨B,cover⟩ := cover_P2 first again ha
  by_contra! miss
  obtain ⟨K,bound⟩ := last_bound ha miss
  obtain ⟨b,r,lg,e,odd,typ⟩ := arithmetic v hv
    (B + ∑ n ∈ Finset.range K, a n)
  obtain ⟨i,hi⟩ := cover b (by omega) odd typ ⟨r,v,by rw [←e,mul_comm]⟩
  have ik := bound i r (by rw [hi,e])
  have le : a i ≤ ∑ n ∈ Finset.range K, a n :=
    Finset.single_le_sum (f:=a) (fun n _ => Nat.zero_le _) (Finset.mem_range.mpr ik)
  omega

end OMA.R_oeis_a082607_R1_H2_R3
