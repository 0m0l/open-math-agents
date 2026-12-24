import OMAStatements.S_oeis_a241927

/-!
# Progressions on which Fermi–Dirac Goldbach is ordinary Goldbach

On 26 even residue classes modulo 2730, every representation is by two
ordinary primes, with the sole non-ordinary exception 16=9+7 (up to order).
The result includes the entire progression 16 modulo 210. The local
obstructions are verified by modular squaring and a small finite table.
-/
namespace OMA.R_oeis_a241927_R3
open OMA.S_oeis_a241927

private def classes : List ℕ := [16,226,256,436,562,646,802,856,1036,1066,
  1276,1348,1426,1486,1654,1696,1816,1894,1906,2116,2200,2206,2326,2440,2536,2596]

private def threePower (k : ℕ) := 3^(2^k)

private theorem fd_prime {p : ℕ} (hp : p.Prime) : IsFermiDiracPrime p :=
  ⟨p,0,hp,by simp⟩

private theorem prime_or_sq {x : ℕ} (hx : IsFermiDiracPrime x) :
    x.Prime ∨ ∃ t : ℕ, x = t^2 := by
  rcases hx with ⟨p,i,hp,rfl⟩
  cases i with
  | zero => exact Or.inl (by simpa using hp)
  | succ i => exact Or.inr ⟨_,by rw [pow_succ 2 i,pow_mul]⟩

private theorem fd_three {x : ℕ} (hx : IsFermiDiracPrime x) (h3 : 3 ∣ x) :
    ∃ i, x = threePower i := by
  obtain ⟨p,i,hp,rfl⟩ := hx
  have h := Nat.prime_three.dvd_of_dvd_pow h3
  have e := (Nat.dvd_prime hp).mp h
  rcases e with h|h
  · omega
  · exact ⟨i,by simp [threePower,h]⟩

private theorem square_mod_three (t : ℕ) : t^2%3 = 0 ∨ t^2%3 = 1 := by
  rw [Nat.pow_mod t]
  have := Nat.mod_lt t (by decide : 0 < 3)
  interval_cases h : t%3 <;> decide

/-- A sum in residue class one with a composite FD summand must contain a
power of three. The other summand remains a Fermi–Dirac prime. -/
theorem exceptional_representation {a b : ℕ} (ha : IsFermiDiracPrime a)
    (hb : IsFermiDiracPrime b) (hn : (a+b)%3 = 1) (hc : ¬ (a.Prime ∧ b.Prime)) :
    (∃ i, a = threePower i) ∨ (∃ i, b = threePower i) := by
  suffices split : ∀ x y : ℕ, (x+y)%3=1 → ¬ x.Prime → IsFermiDiracPrime x →
      IsFermiDiracPrime y → (∃ i, x=threePower i) ∨ (∃ i, y=threePower i) by
    by_cases h : a.Prime
    · exact (split b a (by simpa [Nat.add_comm] using hn) (by tauto) hb ha).symm
    · exact split a b hn h ha hb
  intro x y h ns hx hy
  obtain hp | ⟨t,rfl⟩ := prime_or_sq hx
  · contradiction
  rcases square_mod_three t with ht|ht
  · exact Or.inl (fd_three hx (Nat.dvd_of_mod_eq_zero ht))
  · rw [Nat.add_mod] at h
    exact Or.inr (fd_three hy (Nat.dvd_of_mod_eq_zero (by omega)))



private def residues : List ℕ := [2,3,4,5,7,9,13,16,25,49,81,169,235,256,625,
  1101,1261,1771,2401]

private theorem sq_mem (x : ℕ) (h : x%2730 ∈ residues) : x^2%2730 ∈ residues := by
  have tab : ∀ r ∈ residues, r^2%2730 ∈ residues := by decide +kernel
  rw [Nat.pow_mod]
  exact tab _ h

private theorem allowed {x : ℕ} (h : IsFermiDiracPrime x) :
    (x%2730).Coprime 2730 ∨ x%2730 ∈ residues := by
  obtain ⟨p,k,hp,rfl⟩ := h
  by_cases cop : p.Coprime 2730
  · left
    have g := (cop.pow_left (2^k)).gcd_eq_one
    change _ = 1
    rw [← Nat.gcd_rec 2730 _,Nat.gcd_comm]
    exact g
  · right
    have div : p ∣ 2730 := of_not_not ((hp.coprime_iff_not_dvd).not.mp cop)
    have base : p%2730 ∈ residues := by
      have fac : p ∣ 2*3*5*7*13 := div
      simp only [hp.dvd_mul] at fac
      rcases fac with (((u|u)|u)|u)|u
      all_goals
        first | have e := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp u
              | have e := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp u
              | have e := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp u
              | have e := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp u
              | have e := (Nat.dvd_prime (by decide : Nat.Prime 13)).mp u
        rcases e with h|rfl
        · exact (hp.ne_one h).elim
        · decide
    induction k with
    | zero => simpa using base
    | succ k ih =>
      rw [pow_succ,pow_mul]
      exact sq_mem _ ih

private theorem deep (k : ℕ) : threePower (k+2)%2730 ∈ [81,1101] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have sq : threePower (k+1+2) = (threePower (k+2))^2 := by
      unfold threePower; rw [show k+1+2 = (k+2)+1 by omega,pow_succ,pow_mul]
    rw [sq,Nat.pow_mod]
    have t : ∀ r ∈ [81,1101], r^2%2730 ∈ [81,1101] := by decide
    exact t _ ih

private theorem table_square (j : Fin 2730) : (3+j.val^2)%2730 ∉ classes := by
  intro h
  have t : ∀ r ∈ classes, ∃ q ∈ [2,3,5,7,13], ∀ u : Fin 13,
      (3+u.val^2)%q ≠ r%q := by decide +kernel
  obtain ⟨q,mem,miss⟩ := t _ h
  have pos : 0 < q := by simp_all; omega
  have small : q ≤ 13 := by simp_all; omega
  have dvd : q ∣ 2730 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> decide
  apply miss ⟨j.val%q, (Nat.mod_lt _ pos).trans_le small⟩
  change (3+(j.val%q)^2)%q = ((3+j.val^2)%2730)%q
  rw [Nat.mod_mod_of_dvd _ dvd]
  conv_rhs => rw [Nat.add_mod, Nat.pow_mod]
  exact Nat.add_mod _ _ _

private theorem candidate (z y : ℕ) (hz : z < 2730) (hy : y < 2730) :
    (((z+y)%2730 + 2730 - z)%2730) = y := by omega

private theorem table_nine (j : Fin 2730) (h : j.val.Coprime 2730 ∨ j.val ∈ residues)
    (good : (9+j.val)%2730 ∈ classes) : j.val=7 := by
  have t : ∀ r ∈ classes, let y := (r+2730-9)%2730
      y.Coprime 2730 ∨ y ∈ residues → y=7 := by decide +kernel
  have eq := candidate 9 j.val (by decide) j.isLt
  exact eq ▸ t _ good (eq.symm ▸ h)

private theorem table_deep (z : ℕ) (hz : z ∈ [81,1101]) (j : Fin 2730)
    (h : j.val.Coprime 2730 ∨ j.val ∈ residues) : (z+j.val)%2730 ∉ classes := by
  intro g
  have t : ∀ r ∈ classes, ∀ z ∈ [81,1101], let y := (r+2730-z)%2730
      ¬ (y.Coprime 2730 ∨ y ∈ residues) := by decide +kernel
  have eq := candidate z j.val (by simp_all; omega) j.isLt
  exact t _ g _ hz (eq.symm ▸ h)

private theorem impossible {a b : ℕ} (ha : IsFermiDiracPrime a) (hb : IsFermiDiracPrime b)
    (hc : (a+b)%2730 ∈ classes) (non : ¬(a.Prime ∧ b.Prime)) : a+b=16 := by
  have cls : ∀ c ∈ classes, c%3=1 := by decide
  have tri : (a+b)%3=1 := by have h := cls _ hc; omega
  suffices oneSide : ∀ k y, IsFermiDiracPrime y → (threePower k + y)%2730 ∈ classes →
      ¬((threePower k).Prime ∧ y.Prime) → threePower k+y=16 by
    rcases exceptional_representation ha hb tri non with ⟨k,rfl⟩|⟨k,rfl⟩
    · exact oneSide k b hb hc non
    · simpa only [Nat.add_comm] using oneSide k a ha (by simpa only [Nat.add_comm] using hc)
        (fun h => non h.symm)
  intro k y fd good notBoth
  let u : Fin 2730 := ⟨y%2730,Nat.mod_lt _ (by decide)⟩
  have pass : u.val.Coprime 2730 ∨ u.val ∈ residues := allowed fd
  match k with
  | 0 =>
    change (3+y)%2730 ∈ classes at good
    have bad : ¬y.Prime := fun p => notBoth ⟨by decide,p⟩
    obtain p|⟨s,rfl⟩ := prime_or_sq fd
    · exact (bad p).elim
    · have eq : (3+s^2)%2730 = (3+(s%2730)^2)%2730 := by
        rw [Nat.add_mod 3 (s^2),Nat.pow_mod s 2]
        exact (Nat.add_mod 3 ((s%2730)^2) 2730).symm
      rw [eq] at good
      exact (table_square ⟨s%2730,Nat.mod_lt _ (by decide)⟩ good).elim
  | 1 =>
    change (9+y)%2730 ∈ classes at good
    have hy := table_nine u pass (by simpa only [u,Nat.add_mod_mod] using good)
    have y7 : 7 ∣ y := Nat.dvd_of_mod_eq_zero (by dsimp [u] at hy; omega)
    obtain ⟨p,j,hp,rfl⟩ := fd
    have pp : p=7 := by
      rcases (Nat.dvd_prime hp).mp (Nat.prime_seven.dvd_of_dvd_pow y7) with h|h <;> omega
    subst p
    cases j with
    | zero => rfl
    | succ j =>
      have hh : ∀ v : Fin 5, v.val^2%5 ≠ 2 := by decide
      have e : (7^(2^(j+1)))%5=2 := by dsimp [u] at hy; omega
      rw [pow_succ 2 j,pow_mul,Nat.pow_mod] at e
      exact (hh ⟨(7^(2^j))%5,Nat.mod_lt _ (by decide)⟩ e).elim
  | k+2 =>
    exact (table_deep _ (deep k) u pass (by simpa only [Nat.add_mod, u, Nat.mod_mod] using good)).elim

/-- The exceptional value really does have the nonordinary decomposition 9+7. -/
theorem sharp_exception : IsFermiDiracPrime 9 ∧ IsFermiDiracPrime 7 ∧ ¬Nat.Prime 9 :=
  ⟨⟨3,1,by decide,rfl⟩,fd_prime (by decide),by decide⟩

/-- On the certified classes, the Goldbach and FD-Goldbach existence claims agree. -/
theorem ordinary_iff {n : ℕ} (h : n%2730 ∈ classes) :
    (∃ a b, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n=a+b) ↔
    (∃ p q, p.Prime ∧ q.Prime ∧ n=p+q) := by
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    by_cases both : a.Prime ∧ b.Prime
    · exact ⟨a,b,both.1,both.2,rfl⟩
    · exact ⟨3,13,by decide,by decide,impossible ha hb h both⟩
  · rintro ⟨p,q,hp,hq,e⟩
    exact ⟨p,q,fd_prime hp,fd_prime hq,e⟩

/-- Every even number congruent to 16 mod 210 falls in the transfer set. -/
theorem progression (n : ℕ) (h : n%210=16) : n%2730 ∈ classes := by
  have eq : n%2730 = 16+210*((n%2730)/210) := by omega
  have t : ∀ u : Fin 13, 16+210*u.val ∈ classes := by decide
  rw [eq]
  exact t ⟨(n%2730)/210,by omega⟩

/-- The positive-density transfer family contains sums of arbitrarily large
ordinary primes, independently of any Goldbach conjecture. -/
theorem arbitrarily_large_summands (B : ℕ) : ∃ p q : ℕ,
    B < p ∧ B < q ∧ p.Prime ∧ q.Prime ∧ (p+q)%210=16 := by
  obtain ⟨p,hp,pp,ep⟩ := Nat.forall_exists_prime_gt_and_modEq B (q:=210) (a:=17) (by decide) (by decide)
  obtain ⟨q,hq,pq,eq⟩ := Nat.forall_exists_prime_gt_and_modEq B (q:=210) (a:=209) (by decide) (by decide)
  refine ⟨p,q,hp,hq,pp,pq,?_⟩
  change p%210=17%210 at ep
  change q%210=209%210 at eq
  omega

theorem classify_pair {a b : ℕ} (ha : IsFermiDiracPrime a) (hb : IsFermiDiracPrime b)
    (h : (a+b)%2730 ∈ classes) : (a.Prime ∧ b.Prime) ∨ (a=7 ∧ b=9) ∨ (a=9 ∧ b=7) := by
  by_cases both : a.Prime ∧ b.Prime
  · exact Or.inl both
  have eq := impossible ha hb h both
  have spec {x : ℕ} (hx : IsFermiDiracPrime x) : 2 ≤ x ∧ (x.Prime ∨ Nat.sqrt x ^ 2 = x) := by
    refine ⟨?_,?_⟩
    · obtain ⟨p,i,pr,rfl⟩ := hx
      exact pr.two_le.trans (Nat.le_self_pow (by positivity) p)
    · obtain pr|⟨t,rfl⟩ := prime_or_sq hx
      · exact Or.inl pr
      · exact Or.inr (by simp)
  have test : ∀ a b : Fin 17, a.val+b.val=16 →
      2 ≤ a.val ∧ (a.val.Prime ∨ Nat.sqrt a.val ^ 2 = a.val) →
      2 ≤ b.val ∧ (b.val.Prime ∨ Nat.sqrt b.val ^ 2 = b.val) →
      (a.val.Prime ∧ b.val.Prime) ∨ (a.val=7 ∧ b.val=9) ∨ (a.val=9 ∧ b.val=7) := by decide +kernel
  exact test ⟨a,by omega⟩ ⟨b,by omega⟩ eq (spec ha) (spec hb)

/-- Ordinary Goldbach on the certified even congruence classes. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n%2730 ∈ classes →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p+q

/-- Fermi–Dirac Goldbach outside those classes. -/
def H2 : Prop := ∀ n : ℕ, Even n → 4 ≤ n → n%2730 ∉ classes →
    ∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n=a+b


theorem necessary (root : type_of% @OMA.S_oeis_a241927.main) : H1 ∧ H2 := by
  refine ⟨?_,fun n ev big _ => root n ev big⟩
  intro n big cls
  apply (ordinary_iff cls).mp
  have t : ∀ c ∈ classes, c%2=0 := by decide
  apply root n _ big
  exact Nat.even_iff.mpr (by have := t _ cls; omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241927.main := by
  intro ordinary rest n even big
  by_cases h : n%2730 ∈ classes
  · exact (ordinary_iff h).mpr (ordinary n big h)
  · exact rest n even big h

end OMA.R_oeis_a241927_R3
