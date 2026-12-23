import OMAStatements.S_oeis_a100570

-- Reduction oeis-a100570.R2 of A100570: Numbers that are not the sum of a square and a semiprime.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a100570_R2

-- Square case inspired by the discussion in OEIS A241922. Keep the unit factor.

lemma factors {a b p q : ℕ} (ha : 1 < a) (hb : 1 < b) (hp : p.Prime) (hq : q.Prime)
    (h : a*b=p*q) : a.Prime ∧ b.Prime := by
  have aux : ∀ a b : ℕ, 1 < b → a*b=p*q → p ∣ a → a.Prime ∧ b.Prime := by
    rintro a b h1 h2 ⟨d,rfl⟩
    rw [mul_assoc] at h2
    have e := Nat.mul_left_cancel hp.pos h2
    have eq := ((Nat.dvd_prime hq).mp (show b ∣ q from ⟨d,by rw [← e,mul_comm]⟩)).resolve_left (by omega)
    subst b
    have hd := Nat.mul_right_cancel hq.pos (e.trans (one_mul q).symm)
    rw [hd,mul_one]
    exact ⟨hp,hq⟩
  rcases hp.dvd_mul.mp (show p ∣ a*b by rw [h]; exact dvd_mul_right _ _) with l|r
  · exact aux a b hb h l
  · exact (aux b a ha (by rwa [mul_comm b]) r).symm

lemma square_parts {m k p q : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (hq : q.Prime)
    (h : m^2=k^2+p*q) : (k=m-1 ∧ 2*m-1=p*q) ∨
      (k+2 ≤ m ∧ (m-k).Prime ∧ (m+k).Prime) := by
  have hk : k < m := by nlinarith [mul_pos hp.pos hq.pos]
  have e : (m-k)*(m+k)=p*q := by
    rw [Nat.sub_mul]
    exact Nat.sub_eq_of_eq_add (by nlinarith)
  by_cases he : k=m-1
  · rw [show m-k=1 by omega,one_mul] at e
    exact Or.inl ⟨he,by omega⟩
  exact Or.inr ⟨by omega,factors (by omega) (by omega) hp hq e⟩

lemma gb_make {m : ℕ} (h : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m=p+q) :
    ∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ m^2=k^2+p*q ∧ k+2 ≤ m := by
  obtain ⟨p,q,hp,hq,e⟩ := h
  have h1 := hp.two_le
  have h2 := hq.two_le
  rcases le_total p m with hl|hr
  · exact ⟨m-p,p,q,hp,hq,by nlinarith [Nat.sub_add_cancel hl],by omega⟩
  · exact ⟨p-m,p,q,hp,hq,by nlinarith [Nat.sub_add_cancel hr],by omega⟩

lemma interior_iff {m : ℕ} (hm : 2 ≤ m) :
    (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ m^2=k^2+p*q ∧ k+2 ≤ m) ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m=p+q := by
  refine ⟨?_,gb_make⟩
  rintro ⟨k,p,q,hp,hq,h,hk⟩
  obtain ⟨_,ha,hb⟩ := (square_parts hm hp hq h).resolve_left (by omega)
  exact ⟨_,_,ha,hb,by omega⟩

lemma square_iff {m : ℕ} (hm : 2 ≤ m) :
    (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ m^2=k^2+p*q) ↔
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m-1=p*q) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m=p+q) := by
  constructor
  · rintro ⟨k,p,q,hp,hq,h⟩
    rcases square_parts hm hp hq h with ⟨_,he⟩|⟨_,ha,hb⟩
    · exact Or.inl ⟨p,q,hp,hq,he⟩
    · exact Or.inr ⟨_,_,ha,hb,by omega⟩
  · rintro (⟨p,q,hp,hq,h⟩|g)
    · refine ⟨m-1,p,q,hp,hq,?_⟩
      have : p*q+1=2*m := by omega
      nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    · obtain ⟨k,p,q,hp,hq,e,_⟩ := gb_make g
      exact ⟨k,p,q,hp,hq,e⟩


lemma two_roots {n p k r : ℕ} (hp : p.Prime)
    (hk : k^2 ≡ n [MOD p]) (hr : r^2 ≡ n [MOD p]) :
    k ≡ r [MOD p] ∨ p ∣ k+r := by
  have : Fact p.Prime := ⟨hp⟩
  have he := (ZMod.natCast_eq_natCast_iff ..).mpr (hk.trans hr.symm)
  rw [Nat.cast_pow,Nat.cast_pow,sq_eq_sq_iff_eq_or_eq_neg] at he
  rcases he with h|h
  · exact Or.inl ((ZMod.natCast_eq_natCast_iff ..).mp h)
  · right
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,h,neg_add_cancel]

lemma ordered_primes {n k p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (e : n=k^2+p*q) :
    p ≤ n.sqrt ∧ ¬p^2 ∣ n ∧ k ≤ (n-p*(p+1)).sqrt ∧
      k^2 ≡ n [MOD p] ∧ ((n-k^2)/p).Prime := by
  have hpp := Nat.mul_le_mul_left p hlt
  have hd : n-k^2=p*q := by omega
  have hc : k^2 ≡ n [MOD p] := by
    rw [Nat.modEq_iff_dvd' (by omega),hd]
    exact dvd_mul_right _ _
  refine ⟨Nat.le_sqrt.mpr (by nlinarith),?_,Nat.le_sqrt.mpr ?_,hc,?_⟩
  · intro hn
    have hn' : p ∣ n := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hn
    have hk : p ∣ k := hp.dvd_of_dvd_pow (show p ∣ k^2 from by
      rw [← Nat.dvd_add_left (dvd_mul_right p q),← e]
      exact hn')
    have hdiv := Nat.dvd_sub hn (pow_dvd_pow_of_dvd hk 2)
    rw [hd,pow_two] at hdiv
    have ht := (Nat.dvd_prime hq).mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hdiv)
    have := hp.two_le
    omega
  · rw [mul_add,mul_one]
    rw [Nat.le_sub_iff_add_le (by nlinarith)]
    nlinarith
  · rwa [hd,Nat.mul_div_cancel_left _ hp.pos]

lemma sieve {n : ℕ} (hs : ¬ ∃ k p : ℕ, p.Prime ∧ n=k^2+p^2) :
    (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n=k^2+p*q) ↔
      ∃ p : ℕ, p.Prime ∧ p ≤ n.sqrt ∧ ¬p^2 ∣ n ∧
        (∃ r : ℕ, r^2 ≡ n [MOD p]) ∧
        ∀ r : ℕ, r^2 ≡ n [MOD p] → ∃ k : ℕ, k ≤ (n-p*(p+1)).sqrt ∧
          (k ≡ r [MOD p] ∨ p ∣ k+r) ∧ ((n-k^2)/p).Prime := by
  constructor
  · rintro ⟨k,p,q,hp,hq,e⟩
    have f : ∀ a b : ℕ, a.Prime → b.Prime → a < b → n=k^2+a*b →
        a ≤ n.sqrt ∧ ¬a^2 ∣ n ∧ (∃ r : ℕ, r^2 ≡ n [MOD a]) ∧
        ∀ r : ℕ, r^2 ≡ n [MOD a] → ∃ j : ℕ, j ≤ (n-a*(a+1)).sqrt ∧
          (j ≡ r [MOD a] ∨ a ∣ j+r) ∧ ((n-j^2)/a).Prime := by
      intro a b ha hb lt he
      obtain ⟨hu,hd,hk,hc,ht⟩ := ordered_primes ha hb lt he
      exact ⟨hu,hd,⟨k,hc⟩,fun r hr => ⟨k,hk,two_roots ha hc hr,ht⟩⟩
    rcases lt_trichotomy p q with l|rfl|g
    · exact ⟨p,hp,f p q hp hq l e⟩
    · exact False.elim (hs ⟨k,p,hp,by rw [pow_two p]; exact e⟩)
    · exact ⟨q,hq,f q p hq hp g (by rwa [mul_comm q])⟩
  · rintro ⟨p,hp,_,_,⟨r,hr⟩,h⟩
    obtain ⟨k,hk,hkr,hq⟩ := h r hr
    have hk' : k^2 ≤ n := by
      rw [pow_two]
      exact (Nat.le_sqrt.mp hk).trans (Nat.sub_le ..)
    have hc : k^2 ≡ n [MOD p] := by
      apply Nat.ModEq.trans _ hr
      rcases hkr with h1|h1
      · exact h1.pow 2
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow]
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add] at h1
      rw [eq_neg_of_add_eq_zero_left h1,neg_sq]
    refine ⟨k,p,_,hp,hq,?_⟩
    rw [Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hk').mp hc)]
    omega


/-- The endpoint k=m-1 gives the entire extra alternative to binary Goldbach. -/
def H1 : Prop := ∀ m : ℕ, 32 ≤ m →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m-1=p*q) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m=p+q

/-- Search up to two progressions per prime, omitting primes whose squares divide n. -/
def H2 : Prop := ∀ n : ℕ, 1024 ≤ n → (¬ ∃ m : ℕ, n=m^2) →
    (¬ ∃ k p : ℕ, p.Prime ∧ n=k^2+p^2) →
      ∃ p : ℕ, p.Prime ∧ p ≤ n.sqrt ∧ ¬p^2 ∣ n ∧
        (∃ r : ℕ, r^2 ≡ n [MOD p]) ∧
        ∀ r : ℕ, r^2 ≡ n [MOD p] → ∃ k : ℕ, k ≤ (n-p*(p+1)).sqrt ∧
          (k ≡ r [MOD p] ∨ p ∣ k+r) ∧ ((n-k^2)/p).Prime

theorem necessary (h : type_of% @OMA.S_oeis_a100570.main) : H1 ∧ H2 := by
  have all : ∀ n : ℕ, 1024 ≤ n → ∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n=k^2+p*q := by
    intro n hn
    by_contra he
    have mem : n ∈ {m : ℕ | 0 < m ∧ ¬ ∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ m=k^2+p*q} :=
      ⟨by omega,he⟩
    rw [h] at mem
    simp at mem
    omega
  constructor
  · intro m hm he
    exact ((square_iff (by omega : 2 ≤ m)).mp (all (m^2) (by nlinarith))).resolve_left he
  · intro n hn _ he
    exact (sieve he).mp (all n hn)

lemma large (h1 : H1) (h2 : H2) (n : ℕ) (hn : 1024 ≤ n) :
    ∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n=k^2+p*q := by
  by_cases sq : ∃ m : ℕ, n=m^2
  · obtain ⟨m,rfl⟩ := sq
    have hm : 32 ≤ m := by nlinarith
    exact (square_iff (by omega : 2 ≤ m)).mpr (or_iff_not_imp_left.mpr (h1 m hm))
  by_cases dup : ∃ k p : ℕ, p.Prime ∧ n=k^2+p^2
  · obtain ⟨k,p,hp,h⟩ := dup
    exact ⟨k,p,p,hp,hp,by rwa [← pow_two p]⟩
  exact (sieve dup).mpr (h2 n hn sq dup)

-- Finite certificates and set extensionality argument adapted from @thatoneguy006, A100570.R1.
private theorem sound {n k p : ℕ} (h : decide (let q := (n-k^2)/p; Nat.Prime p ∧ q.Prime ∧ n = k^2+p*q) = true) : (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  simp only [decide_eq_true_eq] at h
  exact ⟨k,p,_,h⟩

private theorem bad {n : ℕ} (hn : n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ)) : ¬ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  have bound : n ≤ 657 := by
    simp at hn
    omega
  have noPair : ∀ k p : Fin 26, decide (let q := (n-k.val^2)/p.val; Nat.Prime p.val ∧ q.Prime ∧ n = k.val^2+p.val*q) = false := by
    simp at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  have ordered (k p q : ℕ) (hp : p.Prime) (hq : q.Prime) (le : p ≤ q)
      (eqn : n = k^2+p*q) : False := by
    have hp0 := hp.pos
    have hmul := Nat.mul_le_mul_left p le
    have ks : k < 26 := by nlinarith only [eqn,bound,Nat.zero_le (p*q)]
    have ps : p < 26 := by nlinarith only [eqn,bound,hmul,Nat.zero_le (k^2)]
    have div : (n-k^2)/p = q := by simp [eqn,Nat.mul_div_cancel_left _ hp0]
    have yes : decide (let q := (n-k^2)/p; Nat.Prime p ∧ q.Prime ∧ n = k^2+p*q) = true := by
      apply decide_eq_true
      dsimp only
      rw [div]
      exact ⟨hp,hq,eqn⟩
    exact Bool.noConfusion (yes.symm.trans (noPair ⟨k,ks⟩ ⟨p,ps⟩))
  rintro ⟨k,p,q,hp,hq,eqn⟩
  rcases le_total p q with h|h
  · exact ordered k p q hp hq h eqn
  · exact ordered k q p hq hp h (by simpa [Nat.mul_comm] using eqn)

private theorem block0 (i : Fin 32) : let n := 0+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(0,0), (0,0), (0,0), (0,0), (0,2), (1,2), (0,2), (1,2), (2,2), (0,3), (0,2), (1,2), (0,0), (2,3), (0,2), (0,3), (1,3), (0,0), (2,2), (2,3), (4,2), (0,3), (0,2), (1,2), (3,3), (0,5), (0,2), (1,2), (0,0), (2,5), (2,2), (3,2)]
  have cert : ∀ j : Fin 32, let n := 0+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block1 (i : Fin 32) : let n := 32+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(0,0), (0,3), (0,2), (0,5), (1,5), (2,3), (0,2), (0,3), (1,3), (4,5), (2,2), (2,3), (3,5), (6,3), (0,2), (1,2), (3,3), (0,7), (1,7), (0,3), (1,3), (2,7), (4,2), (0,5), (1,5), (0,3), (0,2), (1,2), (3,3), (2,3), (0,2), (1,2)]
  have cert : ∀ j : Fin 32, let n := 32+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block2 (i : Fin 32) : let n := 64+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(3,5), (0,5), (1,5), (3,2), (8,2), (0,3), (1,3), (3,2), (0,0), (2,3), (0,2), (1,2), (5,3), (0,7), (1,7), (8,3), (5,5), (2,7), (0,2), (1,2), (7,5), (0,5), (0,2), (0,3), (1,3), (2,5), (2,2), (0,7), (1,7), (0,3), (0,2), (0,5)]
  have cert : ∀ j : Fin 32, let n := 64+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block3 (i : Fin 32) : let n := 96+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,5), (2,3), (2,2), (2,5), (3,7), (4,5), (3,3), (3,2), (3,5), (6,3), (0,2), (1,2), (0,0), (4,3), (2,2), (0,3), (1,3), (6,7), (7,5), (0,5), (1,5), (0,0), (0,2), (0,7), (1,7), (0,11), (0,2), (0,3), (1,3), (2,11), (2,2), (2,3)]
  have cert : ∀ j : Fin 32, let n := 96+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block4 (i : Fin 32) : let n := 128+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(3,7), (0,3), (1,3), (3,2), (3,3), (0,7), (0,2), (1,2), (5,3), (2,7), (2,2), (4,3), (5,5), (0,3), (0,2), (0,11), (1,11), (0,5), (0,2), (1,2), (5,3), (2,5), (2,2), (3,2), (3,11), (12,3), (3,5), (0,5), (1,5), (4,3), (0,2), (0,3)]
  have cert : ∀ j : Fin 32, let n := 128+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block5 (i : Fin 32) : let n := 160+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,3), (0,7), (1,7), (2,3), (3,5), (2,7), (0,2), (1,2), (3,3), (0,13), (1,13), (4,5), (7,3), (2,13), (4,2), (3,2), (9,5), (0,3), (0,2), (1,2), (5,5), (2,3), (2,2), (0,3), (1,3), (0,5), (1,5), (0,11), (1,11), (2,5), (7,3), (2,11)]
  have cert : ∀ j : Fin 32, let n := 160+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block6 (i : Fin 32) : let n := 192+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(3,3), (4,3), (0,2), (1,2), (3,11), (6,7), (2,2), (4,3), (9,7), (0,3), (0,2), (0,7), (1,7), (0,5), (0,2), (1,2), (5,3), (0,11), (1,11), (3,2), (3,7), (0,3), (0,2), (0,5), (1,5), (0,7), (0,2), (0,3), (1,3), (0,13), (1,13), (2,3)]
  have cert : ∀ j : Fin 32, let n := 192+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block7 (i : Fin 32) : let n := 224+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(3,5), (2,13), (0,2), (1,2), (3,3), (4,3), (2,2), (4,5), (7,3), (4,7), (4,2), (0,5), (1,5), (0,3), (1,3), (2,5), (5,5), (2,3), (4,2), (5,2), (3,5), (6,11), (3,3), (0,13), (1,13), (0,3), (1,3), (2,13), (7,7), (0,11), (0,2), (1,2)]
  have cert : ∀ j : Fin 32, let n := 224+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block8 (i : Fin 32) : let n := 256+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(3,13), (2,11), (2,2), (0,7), (1,7), (10,7), (0,2), (1,2), (7,5), (0,5), (1,5), (0,3), (1,3), (2,5), (4,2), (2,3), (5,13), (6,3), (0,2), (1,2), (3,3), (8,3), (0,2), (1,2), (11,3), (4,5), (2,2), (3,2), (5,7), (6,3), (7,3), (0,7)]
  have cert : ∀ j : Fin 32, let n := 256+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block9 (i : Fin 32) : let n := 288+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,7), (0,17), (1,17), (0,3), (1,3), (2,17), (4,2), (0,5), (1,5), (0,0), (0,2), (0,13), (1,13), (0,7), (0,2), (0,3), (1,3), (0,5), (1,5), (2,3), (3,13), (0,3), (1,3), (3,2), (3,3), (2,3), (0,2), (1,2), (5,3), (4,7), (2,2), (0,11)]
  have cert : ∀ j : Fin 32, let n := 288+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block10 (i : Fin 32) : let n := 320+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,11), (0,3), (1,3), (0,17), (1,17), (2,3), (0,2), (0,3), (1,3), (0,7), (1,7), (2,3), (3,17), (2,7), (0,2), (0,5), (1,5), (4,3), (2,2), (0,3), (1,3), (0,11), (1,11), (2,3), (3,5), (2,11), (0,2), (1,2), (3,3), (10,3), (2,2), (4,5)]
  have cert : ∀ j : Fin 32, let n := 320+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block11 (i : Fin 32) : let n := 352+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(5,3), (8,17), (5,7), (0,5), (1,5), (4,11), (0,2), (1,2), (5,5), (0,19), (0,2), (1,2), (3,5), (0,5), (1,5), (3,2), (7,11), (2,5), (3,19), (0,7), (1,7), (8,3), (3,5), (2,7), (7,3), (0,13), (1,13), (9,2), (3,7), (0,3), (0,2), (1,2)]
  have cert : ∀ j : Fin 32, let n := 352+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block12 (i : Fin 32) : let n := 384+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(7,5), (2,3), (0,2), (1,2), (7,3), (10,17), (2,2), (0,17), (1,17), (0,3), (0,2), (0,5), (1,5), (2,3), (0,2), (1,2), (3,17), (6,5), (2,2), (0,13), (1,13), (8,11), (5,3), (0,11), (1,11), (4,3), (4,2), (0,3), (1,3), (0,7), (1,7), (0,5)]
  have cert : ∀ j : Fin 32, let n := 384+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block13 (i : Fin 32) : let n := 416+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,5), (0,3), (1,3), (2,5), (3,3), (2,3), (0,2), (1,2), (3,5), (8,19), (2,2), (0,7), (1,7), (4,7), (6,2), (2,7), (5,11), (4,3), (6,2), (7,2), (3,7), (0,19), (1,19), (6,13), (5,5), (2,19), (5,3), (4,7), (7,5), (0,5), (0,2), (0,3)]
  have cert : ∀ j : Fin 32, let n := 416+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block14 (i : Fin 32) : let n := 448+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,3), (2,5), (2,2), (0,11), (1,11), (0,3), (0,2), (1,2), (3,3), (2,3), (0,2), (1,2), (3,11), (4,5), (2,2), (3,2), (7,5), (10,5), (0,2), (1,2), (13,13), (0,7), (1,7), (0,3), (1,3), (0,11), (1,11), (2,3), (5,11), (2,11), (0,2), (1,2)]
  have cert : ∀ j : Fin 32, let n := 448+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block15 (i : Fin 32) : let n := 480+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(3,3), (0,13), (0,2), (1,2), (9,13), (0,5), (1,5), (3,2), (9,11), (0,3), (1,3), (3,2), (9,3), (0,17), (1,17), (7,2), (5,3), (0,7), (1,7), (12,5), (7,11), (0,3), (0,2), (1,2), (13,5), (0,5), (1,5), (5,2), (9,7), (2,5), (3,3), (0,7)]
  have cert : ∀ j : Fin 32, let n := 480+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block16 (i : Fin 32) : let n := 512+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,7), (4,7), (0,2), (0,5), (1,5), (0,11), (1,11), (0,3), (1,3), (2,11), (5,7), (2,3), (3,5), (6,3), (0,2), (0,17), (1,17), (0,23), (1,23), (2,17), (9,11), (0,13), (1,13), (0,5), (1,5), (0,3), (0,2), (1,2), (5,5), (2,3), (0,2), (0,3)]
  have cert : ∀ j : Fin 32, let n := 512+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block17 (i : Fin 32) : let n := 544+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,3), (0,5), (1,5), (2,3), (11,7), (2,5), (6,2), (0,19), (1,19), (0,7), (0,2), (1,2), (17,3), (2,7), (2,2), (0,13), (1,13), (4,5), (0,2), (1,2), (7,5), (0,5), (0,2), (1,2), (3,13), (2,5), (2,2), (3,2), (11,11), (0,3), (1,3), (3,2)]
  have cert : ∀ j : Fin 32, let n := 544+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block18 (i : Fin 32) : let n := 576+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(5,19), (2,3), (4,2), (0,3), (1,3), (0,7), (1,7), (0,11), (1,11), (2,7), (0,2), (1,2), (3,3), (0,19), (1,19), (0,3), (1,3), (2,19), (7,5), (2,3), (9,5), (0,3), (1,3), (4,11), (3,3), (2,3), (4,2), (7,2), (5,3), (4,19), (3,3), (4,3)]
  have cert : ∀ j : Fin 32, let n := 576+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block19 (i : Fin 32) : let n := 608+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(5,11), (6,3), (9,23), (0,13), (1,13), (4,3), (0,2), (1,2), (5,3), (6,7), (2,2), (6,11), (3,13), (16,5), (0,2), (0,7), (1,7), (6,19), (0,2), (1,2), (7,3), (0,17), (1,17), (3,2), (3,7), (0,3), (0,2), (0,5), (1,5), (2,3), (2,2), (2,5)]
  have cert : ∀ j : Fin 32, let n := 608+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block20 (i : Fin 32) : let n := 640+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(7,3), (12,7), (3,3), (3,2), (3,5), (4,17), (7,3), (5,2), (5,7), (0,11), (1,11), (4,5), (15,7), (2,11), (5,17), (0,5), (1,5), (0,0), (3,11), (2,5), (5,5), (8,3), (0,2), (1,2), (3,5), (4,11), (2,2), (0,23), (1,23), (0,3), (1,3), (0,11)]
  have cert : ∀ j : Fin 32, let n := 640+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block21 (i : Fin 32) : let n := 672+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,11), (2,3), (0,2), (1,2), (3,23), (12,13), (2,2), (0,7), (1,7), (0,3), (1,3), (2,7), (7,5), (0,5), (1,5), (0,3), (1,3), (0,13), (1,13), (2,3), (5,23), (2,13), (0,2), (0,5), (1,5), (0,17), (0,2), (0,3), (1,3), (2,17), (2,2), (0,19)]
  have cert : ∀ j : Fin 32, let n := 672+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block22 (i : Fin 32) : let n := 704+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,19), (4,13), (0,2), (0,7), (1,7), (12,5), (2,2), (2,7), (3,19), (0,23), (1,23), (3,2), (3,7), (0,3), (0,2), (1,2), (5,5), (0,7), (1,7), (0,3), (1,3), (2,7), (3,3), (2,3), (5,19), (4,23), (3,7), (0,17), (1,17), (4,3), (0,2), (1,2)]
  have cert : ∀ j : Fin 32, let n := 704+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block23 (i : Fin 32) : let n := 736+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(7,3), (0,11), (1,11), (4,3), (3,17), (2,11), (5,3), (3,2), (7,5), (0,5), (0,2), (1,2), (5,3), (0,7), (1,7), (8,3), (7,19), (0,3), (1,3), (0,5), (1,5), (2,3), (0,2), (1,2), (9,7), (4,5), (2,2), (0,7), (1,7), (4,7), (0,2), (0,13)]
  have cert : ∀ j : Fin 32, let n := 736+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block24 (i : Fin 32) : let n := 768+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,13), (4,3), (2,2), (0,3), (1,3), (6,11), (4,2), (2,3), (3,13), (8,23), (0,2), (0,19), (1,19), (0,11), (1,11), (2,19), (9,19), (0,5), (1,5), (3,2), (3,19), (0,3), (1,3), (0,7), (1,7), (0,13), (0,2), (1,2), (5,3), (2,13), (2,2), (0,17)]
  have cert : ∀ j : Fin 32, let n := 768+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block25 (i : Fin 32) : let n := 800+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,17), (4,5), (0,2), (0,11), (1,11), (4,3), (2,2), (0,3), (1,3), (4,13), (4,2), (2,3), (3,11), (0,3), (1,3), (0,5), (1,5), (0,19), (0,2), (1,2), (7,3), (2,19), (2,2), (4,3), (3,5), (6,3), (3,19), (3,2), (5,11), (4,3), (6,2), (0,3)]
  have cert : ∀ j : Fin 32, let n := 800+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block26 (i : Fin 32) : let n := 832+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,3), (4,19), (4,2), (0,5), (1,5), (10,11), (0,2), (1,2), (3,3), (0,29), (0,2), (0,3), (1,3), (2,29), (2,2), (2,3), (7,17), (0,3), (1,3), (0,23), (1,23), (2,3), (4,2), (2,23), (5,3), (4,29), (3,3), (4,3), (3,23), (12,3), (0,2), (1,2)]
  have cert : ∀ j : Fin 32, let n := 832+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block27 (i : Fin 32) : let n := 864+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(7,5), (0,5), (0,2), (1,2), (5,3), (0,11), (1,11), (0,13), (1,13), (2,11), (3,5), (2,13), (5,23), (6,29), (0,2), (0,3), (1,3), (4,5), (2,2), (2,3), (7,5), (4,11), (0,2), (1,2), (3,3), (0,7), (1,7), (5,2), (7,3), (0,19), (1,19), (0,5)]
  have cert : ∀ j : Fin 32, let n := 864+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block28 (i : Fin 32) : let n := 896+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,5), (2,19), (0,2), (0,29), (1,29), (0,17), (1,17), (2,29), (3,5), (0,5), (1,5), (3,2), (3,29), (2,5), (3,17), (4,5), (9,3), (0,11), (0,2), (1,2), (9,5), (0,7), (1,7), (9,2), (5,5), (0,3), (0,2), (0,13), (1,13), (2,3), (0,2), (1,2)]
  have cert : ∀ j : Fin 32, let n := 896+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block29 (i : Fin 32) : let n := 928+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(7,3), (4,11), (2,2), (3,2), (3,13), (0,3), (0,2), (1,2), (11,5), (2,3), (2,2), (0,3), (1,3), (6,5), (3,3), (0,23), (1,23), (14,7), (5,3), (2,23), (3,3), (0,13), (1,13), (0,3), (1,3), (2,13), (7,5), (0,5), (1,5), (6,3), (0,2), (0,7)]
  have cert : ∀ j : Fin 32, let n := 928+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block30 (i : Fin 32) : let n := 960+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(1,7), (0,31), (1,31), (2,7), (3,5), (0,5), (1,5), (3,2), (3,7), (2,5), (3,31), (4,5), (7,13), (0,7), (0,2), (1,2), (5,3), (2,7), (2,2), (0,11), (1,11), (4,5), (0,2), (1,2), (5,7), (0,5), (1,5), (6,3), (3,11), (0,23), (1,23), (3,2)]
  have cert : ∀ j : Fin 32, let n := 960+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem block31 (i : Fin 32) : let n := 992+i.val; n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let witnesses : List (ℕ × ℕ) := [(7,23), (0,3), (1,3), (0,5), (1,5), (2,3), (0,2), (1,2), (7,3), (4,5), (2,2), (0,17), (1,17), (4,23), (0,2), (0,19), (1,19), (4,3), (2,2), (0,3), (1,3), (8,13), (4,2), (2,3), (3,19), (10,7), (0,2), (1,2), (3,3), (6,5), (2,2), (4,19)]
  have cert : ∀ j : Fin 32, let n := 992+j.val; let w := witnesses.getD j.val (0,0);
    n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ decide (let q := (n-w.1^2)/w.2; Nat.Prime w.2 ∧ q.Prime ∧ n = w.1^2+w.2*q) = true := by decide +kernel
  exact (cert i).imp_right (Or.imp_right sound)

private theorem smallCases (n : ℕ) (hb : n < 1024) : n = 0 ∨ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ) ∨ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q) := by
  let i : Fin 32 := ⟨n%32, by omega⟩
  have h : n = (n/32)*32+i.val := by dsimp [i]; omega
  generalize he : n/32 = b at h
  have : b < 32 := by omega
  interval_cases b <;> rw [h] <;> first
    | exact block0 i
    | exact block1 i
    | exact block2 i
    | exact block3 i
    | exact block4 i
    | exact block5 i
    | exact block6 i
    | exact block7 i
    | exact block8 i
    | exact block9 i
    | exact block10 i
    | exact block11 i
    | exact block12 i
    | exact block13 i
    | exact block14 i
    | exact block15 i
    | exact block16 i
    | exact block17 i
    | exact block18 i
    | exact block19 i
    | exact block20 i
    | exact block21 i
    | exact block22 i
    | exact block23 i
    | exact block24 i
    | exact block25 i
    | exact block26 i
    | exact block27 i
    | exact block28 i
    | exact block29 i
    | exact block30 i
    | exact block31 i
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100570.main := by
  intro h1 h2
  ext n
  change (0 < n ∧ ¬ (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ n = k^2+p*q)) ↔ n ∈ ({1,2,3,12,17,28,32,72,108,117,297,657} : Finset ℕ)
  constructor
  · rintro ⟨pos,neg⟩
    by_cases small : n < 1024
    · rcases smallCases n small with z|ex|rep
      · omega
      · exact ex
      · exact (neg rep).elim
    · exfalso
      apply neg
      exact large h1 h2 n (by omega)
  · intro hn
    refine ⟨?_,bad hn⟩
    simp at hn
    omega

end OMA.R_oeis_a100570_R2
