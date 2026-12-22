import OMAReductions.R_OeisA236511_conjecture_R1_H2_R1

-- Credit: @William7743
-- The odd-part totient identity follows @Alewawa in the imported reduction.
-- A kernel certificate for the five-center hypothesis is available in the contributor archive.

namespace OMA.R_OeisA236511_conjecture_R1_H2_R1_H2_R1

private def primesAt (t : ℕ) : Prop :=
  (30*t+11).Prime ∧ (30*t+13).Prime ∧ (30*t+17).Prime ∧ (30*t+19).Prime

private def hasSplit (n : ℕ) : Prop :=
  ∃ x y t : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧ 3*x.totient+y.totient=30*t+12 ∧ primesAt t

private def oddParts (n : ℕ) : Prop :=
  ∃ u v i j : ℕ, Odd u ∧ Odd v ∧ (i=0 ↔ j=0) ∧ 2^i*u + 2^j*v = n ∧
    ∃ t : ℕ, 3*(2^(i-1)*u.totient) + 2^(j-1)*v.totient=30*t+12 ∧ primesAt t

-- Source: @Alewawa, OeisA236511.conjecture.R1.H2.R1, totient_pow_two_mul.
theorem totient_dyadic {u : ℕ} (hu : Odd u) (i : ℕ) :
    (2^i*u).totient = 2^(i-1)*u.totient := by
  cases i with
  | zero => simp
  | succ e =>
    have hc : (2:ℕ).Coprime u :=
      (Nat.coprime_or_dvd_of_prime Nat.prime_two u).resolve_right hu.not_two_dvd_nat
    rw [Nat.totient_mul (hc.pow_left _), Nat.totient_prime_pow_succ Nat.prime_two]
    simp

private theorem mod_two {u : ℕ} (hu : Odd u) (i : ℕ) :
    (2^i*u)%2 = if i=0 then 1 else 0 := by
  cases i with
  | zero => simp [Nat.odd_iff.mp hu]
  | succ e => simp [pow_succ, Nat.mul_mod]

theorem to_oddParts {n : ℕ} (hn : Even n) (h : hasSplit n) : oddParts n := by
  obtain ⟨x,y,t,hx,hy,hs,hq,hp⟩ := h
  obtain ⟨i,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  obtain ⟨j,v,hv,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hy.ne'
  refine ⟨u,v,i,j,hu,hv,?_,hs,t,?_,hp⟩
  · have hpar := congrArg (fun k : ℕ => k%2) hs
    change (2^i*u+2^j*v)%2 = n%2 at hpar
    rw [Nat.add_mod, mod_two hu, mod_two hv, Nat.even_iff.mp hn] at hpar
    split at hpar <;> split at hpar <;> simp_all
  · simpa only [totient_dyadic hu,totient_dyadic hv] using hq

theorem of_oddParts {n : ℕ} (h : oddParts n) : hasSplit n := by
  obtain ⟨u,v,i,j,hu,hv,_,hs,t,hq,hp⟩ := h
  refine ⟨2^i*u,2^j*v,t,Nat.mul_pos (by positivity) hu.pos,
    Nat.mul_pos (by positivity) hv.pos,hs,?_,hp⟩
  simpa only [totient_dyadic hu,totient_dyadic hv] using hq

theorem three_dvd_totient_iff {m : ℕ} (hm : 0 < m) :
    3 ∣ m.totient ↔ 9 ∣ m ∨ ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 1 := by
  have h3 : Nat.Prime 3 := by decide
  have mod_sub_one {p : ℕ} (hp : p.Prime) : 3 ∣ p - 1 ↔ p % 3 = 1 := by
    have hp' := hp.two_le
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  constructor
  · revert hm
    refine Nat.recOnPrimeCoprime (motive := fun n => 0 < n → 3 ∣ n.totient →
      9 ∣ n ∨ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 3 = 1) ?_ ?_ ?_ m
    · omega
    · intro p n hp _ ht
      cases n with
      | zero => simp at ht
      | succ n =>
        rw [Nat.totient_prime_pow_succ hp, h3.dvd_mul] at ht
        rcases ht with ht | ht
        · have h := (Nat.dvd_prime hp).mp (h3.dvd_of_dvd_pow ht)
          have hEq : p = 3 := by omega
          subst p
          have hn : 0 < n := by
            by_contra! hn
            have : n = 0 := by omega
            subst n
            norm_num at ht
          left
          change 3 ^ 2 ∣ 3 ^ (n + 1)
          exact pow_dvd_pow 3 (by omega)
        · exact Or.inr ⟨p, hp, dvd_pow_self p (by omega), (mod_sub_one hp).mp ht⟩
    · intro a b ha hb hc iha ihb _ ht
      have lift {x : ℕ} (hx : x ∣ a * b)
          (h : 9 ∣ x ∨ ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ q % 3 = 1) :
          9 ∣ a * b ∨ ∃ q : ℕ, q.Prime ∧ q ∣ a * b ∧ q % 3 = 1 := by
        rcases h with h | ⟨q, hq, hqx, hmod⟩
        · exact Or.inl (h.trans hx)
        · exact Or.inr ⟨q, hq, hqx.trans hx, hmod⟩
      rw [Nat.totient_mul hc, h3.dvd_mul] at ht
      rcases ht with ht | ht
      · exact lift (dvd_mul_right a b) (iha (by omega) ht)
      · exact lift (dvd_mul_left b a) (ihb (by omega) ht)
  · rintro (h | ⟨q, hq, hqm, hmod⟩)
    · exact (by decide : 3 ∣ Nat.totient 9).trans (Nat.totient_dvd_of_dvd h)
    · have hh : 3 ∣ q.totient := by
        rw [Nat.totient_prime hq]
        exact (mod_sub_one hq).mpr hmod
      exact hh.trans (Nat.totient_dvd_of_dvd hqm)

/-- Primes that can divide a positive integer with totient `d`. -/
private def candidatePrimes (d : ℕ) : Finset ℕ :=
  (Finset.range (d + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ d)

/-- A common multiple of every positive integer with totient `d`. -/
private def E (d : ℕ) : ℕ :=
  d * ∏ p ∈ candidatePrimes d, p

theorem E_pos {d : ℕ} (hd : 0 < d) : 0 < E d := by
  unfold E
  exact Nat.mul_pos hd (Finset.prod_pos fun p hp =>
    (Finset.mem_filter.mp hp).2.1.pos)

/-- Every positive integer divides the envelope of its totient. -/
theorem dvd_E_totient {n : ℕ} (hn : 0 < n) : n ∣ E n.totient := by
  have hsub : n.primeFactors ⊆ candidatePrimes n.totient := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime hprime] at hdvd
    have hle := Nat.le_of_dvd (Nat.totient_pos.mpr hn) hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime, hdvd⟩
  have hprod := Finset.prod_dvd_prod_of_subset _ _ id hsub
  unfold E
  refine dvd_trans ?_ (Nat.mul_dvd_mul_left _ hprod)
  change n ∣ n.totient * ∏ p ∈ n.primeFactors, p
  rw [Nat.totient_mul_prod_primeFactors]
  exact dvd_mul_right _ _

/-- The finite fiber of the totient function on positive integers. -/
private def fiber (d : ℕ) : Finset ℕ :=
  (E d).divisors.filter (fun x => x.totient = d)

theorem mem_fiber {d x : ℕ} (hd : 0 < d) :
    x ∈ fiber d ↔ 0 < x ∧ x.totient = d := by
  simp only [fiber, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdiv, hne⟩, htot⟩
    exact ⟨Nat.pos_of_ne_zero fun hx => hne (by simpa [hx] using hdiv), htot⟩
  · rintro ⟨hx, htot⟩
    exact ⟨⟨htot ▸ dvd_E_totient hx, (E_pos hd).ne'⟩, htot⟩

private def admissible (y : ℕ) : Prop :=
  9 ∣ y ∨ (y.primeFactors.filter (fun p => p%3=1)).Nonempty

theorem admissible_iff {y : ℕ} (hy : 0 < y) : admissible y ↔ 3 ∣ y.totient := by
  rw [three_dvd_totient_iff hy]
  simp only [admissible, Finset.Nonempty, Finset.mem_filter, Nat.mem_primeFactors,
    hy.ne', ne_eq, not_false_eq_true, and_true]
  aesop

private def valuesAt (s : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((s-1)/3)).biUnion fun d =>
    ((fiber d).product ((fiber (s-3*d)).filter fun y => 9 ∣ y ∨ (y.primeFactors.filter (fun p => p%3=1)).Nonempty)).image (fun v => v.1+v.2)

theorem valuesAt_iff {s n : ℕ} (hs : 3 ∣ s) :
    n ∈ valuesAt s ↔ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧ 3*x.totient+y.totient=s := by
  constructor
  · intro h
    obtain ⟨d,hd,hxy⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨x,y⟩,hxy,he⟩ := Finset.mem_image.mp hxy
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨hd₁,hd₂⟩ := Finset.mem_Icc.mp hd
    have hsp : 0 < s-3*d := by omega
    obtain ⟨hxp,hxt⟩ := (mem_fiber hd₁).mp hx
    obtain ⟨hyp,hyt⟩ := (mem_fiber hsp).mp (Finset.mem_filter.mp hy).1
    change x.totient = d at hxt
    change y.totient = s-3*d at hyt
    exact ⟨x,y,hxp,hyp,he,by omega⟩
  · rintro ⟨x,y,hx,hy,hxy,he⟩
    have hx' := Nat.totient_pos.mpr hx
    have hy' := Nat.totient_pos.mpr hy
    have hdiv : 3 ∣ y.totient := by omega
    have hdiff : s-3*x.totient = y.totient := by omega
    apply Finset.mem_biUnion.mpr
    refine ⟨x.totient,Finset.mem_Icc.mpr ⟨hx',by omega⟩,Finset.mem_image.mpr ⟨(x,y),?_,hxy⟩⟩
    apply Finset.mem_product.mpr
    rw [hdiff]
    exact ⟨(mem_fiber hx').mpr ⟨hx,rfl⟩,Finset.mem_filter.mpr
      ⟨(mem_fiber hy').mpr ⟨hy,rfl⟩,(admissible_iff hy).mpr hdiv⟩⟩

theorem split_iff_cover {n : ℕ} :
    hasSplit n ↔ ∃ t : ℕ, 30*t+12 ≤ 3*n ∧ primesAt t ∧ n ∈ valuesAt (30*t+12) := by
  constructor
  · rintro ⟨x,y,t,hx,hy,hxy,he,hp⟩
    have hl := Nat.totient_le x
    have hr := Nat.totient_le y
    exact ⟨t,by omega,hp,(valuesAt_iff (by omega)).mpr ⟨x,y,hx,hy,hxy,he⟩⟩
  · rintro ⟨t,_,hp,hm⟩
    obtain ⟨x,y,hx,hy,hxy,he⟩ := (valuesAt_iff (by omega)).mp hm
    exact ⟨x,y,t,hx,hy,hxy,he,hp⟩

/-- Only these five quadruplet centers are required throughout the first 25,000 even cases. -/
def H1 : Prop := ∀ n : ℕ, 50000 < n → n ≤ 100000 → Even n →
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧ ∃ t : ℕ,
    3*x.totient+y.totient=30*t+12 ∧
    (30*t+11).Prime ∧ (30*t+13).Prime ∧ (30*t+17).Prime ∧ (30*t+19).Prime ∧
    30*t+12 ∈ ([34842,55332,67212,69492,79692] : List ℕ)

/-- For each prime quadruplet, assemble the integers it covers from finite inverse totient fibers. -/
def H2 : Prop := ∀ n : ℕ, 100000 < n → Even n →
  let E := fun d : ℕ => d * ∏ p ∈ (Finset.range (d+2)).filter
      (fun p => p.Prime ∧ (p-1) ∣ d), p
  let F := fun d : ℕ => (E d).divisors.filter (fun x => x.totient=d)
  ∃ t : ℕ, let s := 30*t+12
           s ≤ 3*n ∧ (30*t+11).Prime ∧ (30*t+13).Prime ∧
           (30*t+17).Prime ∧ (30*t+19).Prime ∧
           n ∈ (Finset.Icc 1 ((s-1)/3)).biUnion (fun d =>
             ((F d).product ((F (s-3*d)).filter (fun y =>
              9 ∣ y ∨ (y.primeFactors.filter (fun p => p%3=1)).Nonempty))).image
                (fun v => v.1+v.2))

theorem main : H1 → H2 → OMA.R_OeisA236511_conjecture_R1_H2_R1.H2 := by
  intro small tail n hn he
  apply to_oddParts he
  by_cases h : n ≤ 100000
  · obtain ⟨x,y,hx,hy,hs,t,hq,h₁,h₂,h₃,h₄,_⟩ := small n hn h he
    exact ⟨x,y,t,hx,hy,hs,hq,h₁,h₂,h₃,h₄⟩
  · obtain ⟨t,ht,h₁,h₂,h₃,h₄,hm⟩ := tail n (by omega) he
    exact split_iff_cover.mpr ⟨t,ht,⟨h₁,h₂,h₃,h₄⟩,hm⟩

end OMA.R_OeisA236511_conjecture_R1_H2_R1_H2_R1
