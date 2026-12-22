import OMAReductions.R_Erdos396_erdos_396_R30_H2_R1

/-! Fixed-prime exceptions via counting base-p extensions. -/

open Finset

namespace FixedCarry

def carries (p n : ℕ) : Finset ℕ :=
  (Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
    p ^ i ≤ n % p ^ i + n % p ^ i

lemma memC {p n i : ℕ} (hp : 1 < p) :
    i ∈ carries p n ↔ 1 ≤ i ∧ p ^ i ≤ n % p ^ i + n % p ^ i := by
  simp only [carries, mem_filter, mem_Ico]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Nat.lt_succ_of_le
    (Nat.le_log_of_pow_le hp (h.2.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))))⟩, h.2⟩⟩

lemma reduceC {p : ℕ} (hp : 1 < p) (n t : ℕ) :
    carries p (n % p ^ t) ⊆ carries p n ∧ t + 1 ∉ carries p (n % p ^ t) := by
  have bound : ∀ i ∈ carries p (n % p ^ t), i ≤ t := by
    intro i hi
    have h := ((memC hp).mp hi).2.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))
    by_contra! he
    have hpow := Nat.pow_le_pow_right (by omega : 0 < p) he
    have hm := Nat.mod_lt n (by positivity : 0 < p ^ t)
    have heq : p ^ (t + 1) = p ^ t * p := pow_succ _ _
    rw [pow_succ] at hpow
    nlinarith [Nat.mul_le_mul_left (p^t) (show 2 ≤ p by omega)]
  refine ⟨?_, fun h => Nat.not_succ_le_self t (bound _ h)⟩
  intro i hi
  have h := (memC hp).mp hi
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (bound i hi))] at h
  exact (memC hp).mpr h

def bad (p t c : ℕ) := (range (p ^ t)).filter fun n => #(carries p n) < c

lemma countMod {m q : ℕ} (_hm : 0 < m) (S A : Finset ℕ)
    (ha : ∀ n ∈ S, n % m ∈ A) (hq : ∀ n ∈ S, n / m < q) :
    #S ≤ q * #A := by
  rw [← card_range q, ← card_product]
  apply card_le_card_of_injOn (fun n => (n / m, n % m))
  · intro n hn
    exact mem_product.mpr ⟨mem_range.mpr (hq n hn), ha n hn⟩
  · intro n _ a _ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have e := Nat.div_add_mod n m
    rw [h₁,h₂,Nat.div_add_mod] at e
    exact e.symm

/-- The highest digit p-1 forces one additional carry. -/
lemma step {p : ℕ} (hp : 1 < p) (t c : ℕ) :
    #(bad p (t+1) (c+1)) ≤ (p-1) * #(bad p t (c+1)) + #(bad p t c) := by
  let S := bad p (t+1) (c+1)
  let P := fun n : ℕ => n / p^t < p-1
  have hm : 0 < p^t := by positivity
  have aux : ∀ n ∈ S, n / p^t < p ∧ n < p^(t+1) ∧ #(carries p n) < c+1 := by
    intro n hn
    obtain ⟨hn,hc⟩ := mem_filter.mp hn
    have h := mem_range.mp hn
    exact ⟨(Nat.div_lt_iff_lt_mul hm).mpr (by rwa [mul_comm, ← pow_succ]), h, hc⟩
  rw [← card_filter_add_card_filter_not (s := S) P]
  apply Nat.add_le_add
  · apply countMod hm
    · intro n hn
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),
        lt_of_le_of_lt (card_le_card (reduceC hp n t).1) (aux n (mem_filter.mp hn).1).2.2⟩
    · exact fun n hn => (mem_filter.mp hn).2
  · apply card_le_card_of_injOn (fun n => n % p^t)
    · intro n hn
      obtain ⟨hs,hq⟩ := mem_filter.mp hn
      obtain ⟨hlt,hn',hc⟩ := aux n hs
      change ¬ n / p^t < p-1 at hq
      have hit : t+1 ∈ carries p n := by
        rw [memC hp, Nat.mod_eq_of_lt hn', pow_succ]
        have e := Nat.div_mul_le_self n (p^t)
        have h : p ≤ n / p^t + n / p^t := by omega
        exact ⟨by omega, by nlinarith [Nat.mul_le_mul_right (p^t) h]⟩
      obtain ⟨sub,miss⟩ := reduceC hp n t
      have h := card_lt_card (show carries p (n % p^t) ⊂ carries p n from
        ⟨sub, fun rev => miss (rev hit)⟩)
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), h.trans_le (Nat.le_of_lt_succ hc)⟩
    · intro n hn a ha h
      have eq : ∀ b ∈ S.filter (fun x => ¬ P x), b / p^t = p-1 := by
        intro b hb
        obtain ⟨hs,hq⟩ := mem_filter.mp hb
        change ¬ b / p^t < p-1 at hq
        have := (aux b hs).1
        omega
      have e := Nat.div_add_mod n (p^t)
      change n % p^t = a % p^t at h
      rw [eq n hn, ← eq a ha, h, Nat.div_add_mod] at e
      exact e.symm

lemma rare {p : ℕ} (hp : 1 < p) (c d : ℕ) :
    ∃ N, ∀ t ≥ N, d * #(bad p t c) ≤ p^t := by
  induction c generalizing d with
  | zero => exact ⟨0, fun t _ => by simp [bad]⟩
  | succ c ih =>
    obtain ⟨N,hN⟩ := ih (2*(d+1))
    -- After N digits the lower threshold is rare. Each further digit
    -- decreases the upper bound for the fraction by 1 / (2*(d+1)*p).
    have drop (i : ℕ) (hi : i ≤ 2*d*p) (t : ℕ) (ht : N+i ≤ t) :
        2*(d+1)*p * #(bad p t (c+1)) + i*p^t ≤ 2*(d+1)*p * p^t := by
      induction i generalizing t with
      | zero =>
        rw [zero_mul, add_zero]
        exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (card_range _).le)
      | succ i prev =>
        cases t with
        | zero => omega
        | succ t =>
          have a := Nat.mul_le_mul_left (p-1) (prev (by omega) t (by omega))
          have b := Nat.mul_le_mul_left p (hN t (by omega))
          have e := Nat.mul_le_mul_left (2*(d+1)*p) (step hp t c)
          have f := Nat.mul_le_mul_right (p^t) (show i ≤ 2*d*p by omega)
          rw [pow_succ]
          have g := congrArg (fun x => x * (2*(d+1)*p * p^t)) (Nat.sub_add_cancel hp.le)
          have j := congrArg (fun x => x * (i * p^t)) (Nat.sub_add_cancel hp.le)
          linarith only [a,b,e,f,g,j, Nat.zero_le (p*p^t)]
    refine ⟨N+2*d*p, fun t ht => ?_⟩
    have a := drop (2*d*p) le_rfl t ht
    apply (Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*p))
    linarith only [a, Nat.zero_le (p * #(bad p t (c+1)))]

lemma valuation {p : ℕ} (hp : p.Prime) (n t k : ℕ) (h : k ≤ n % p^t) :
    (n.descFactorial k).factorization p ≤ k*t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.succ_mul]
    have hn : n-k ≠ 0 := by have := Nat.mod_le n (p^t); omega
    by_cases hz : n.descFactorial k = 0
    · simp [hz]
    rw [Nat.factorization_mul hn hz, Finsupp.add_apply, add_comm]
    apply Nat.add_le_add (ih (by omega))
    by_contra! he
    have hd := (hp.pow_dvd_iff_le_factorization hn).mpr he.le
    have e : n = k + (n-k) := by omega
    have hk := Nat.mod_lt n (pow_pos hp.pos t)
    have em : n % p^t = k := by
      conv => lhs; arg 1; rw [e]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]
    omega

def Small (d : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ N : ℕ, ∀ X ≥ N, ∀ S : Finset ℕ, S ⊆ range X →
    (∀ n ∈ S, P n) → d * #S < X

def Sparse (P : ℕ → Prop) := ∀ d, Small d P

lemma combineAt {d : ℕ} {P Q R : ℕ → Prop} (a : Small (2*d) P) (b : Small (2*d) Q)
    (h : ∀ n, R n → P n ∨ Q n) : Small d R := by
  classical
  obtain ⟨N,u⟩ := a
  obtain ⟨M,v⟩ := b
  refine ⟨max N M, fun X hx S hs hr => ?_⟩
  obtain ⟨hn,hm⟩ := max_le_iff.mp hx
  have f := u X hn (S.filter P) ((filter_subset _ _).trans hs)
    (fun _ hi => (mem_filter.mp hi).2)
  have g := v X hm (S.filter fun n => ¬ P n) ((filter_subset _ _).trans hs)
    (fun n hi => (h n (hr n (mem_filter.mp hi).1)).resolve_left (mem_filter.mp hi).2)
  rw [← card_filter_add_card_filter_not (s := S) P]
  linarith

lemma combine {P Q R : ℕ → Prop} (a : Sparse P) (b : Sparse Q)
    (h : ∀ n, R n → P n ∨ Q n) : Sparse R :=
  fun _ => combineAt (a _) (b _) h

lemma periodic {P : ℕ → Prop} {d m : ℕ} (A : Finset ℕ)
    (ha : 2*d * #A < m) (hA : ∀ n, P n → n % m ∈ A) : Small d P := by
  have hm : 0 < m := by omega
  refine ⟨m, fun X hx S hs hS => ?_⟩
  have e := countMod (q := X/m+1) hm S A (fun n hn => hA n (hS n hn))
    (fun n hn => Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hs hn)).le))
  have f := Nat.mul_lt_mul_of_pos_left ha (Nat.succ_pos (X/m))
  linarith only [Nat.mul_le_mul_left d e, f, Nat.div_mul_le_self X m, hx]

lemma fixed (p k : ℕ) (hp : p.Prime) :
    Sparse fun n => #(carries p n) < (n.descFactorial k).factorization p := by
  -- Choose the valuation cutoff separately for each requested density.
  intro d
  let t := 4*d*k
  have a : Small (2*d) (fun n => n % p^t < k) := by
    apply periodic (m := p^t) (range k)
    · rw [card_range, ← mul_assoc, show 2*2 = 4 by rfl]
      exact Nat.lt_pow_self hp.one_lt
    · exact fun _ h => mem_range.mpr h
  have b : Small (2*d) (fun n => #(carries p n) < k*t) := by
    obtain ⟨u,hu⟩ := rare hp.one_lt (k*t) (2*(2*d)+1)
    apply periodic (m := p^u) (bad p u (k*t))
    · have h := hu u le_rfl
      rw [Nat.succ_mul] at h
      by_cases hz : #(bad p u (k*t)) = 0
      · rw [hz, mul_zero]
        exact pow_pos hp.pos _
      omega
    · exact fun n hn => mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)),
         lt_of_le_of_lt (card_le_card (reduceC hp.one_lt n u).1) hn⟩
  exact combineAt a b fun n hn => or_iff_not_imp_left.mpr fun h =>
    hn.trans_le (valuation hp n t k (le_of_not_gt h))

end FixedCarry

open FixedCarry

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R30_H2_R1.H1 := by
  intro k
  have aux (m : ℕ) : Sparse fun n => ∃ p : ℕ, p.Prime ∧ p ≤ m ∧
      #(carries p n) < (n.descFactorial (k+1)).factorization p := by
    induction m with
    | zero =>
      intro d
      refine ⟨1, fun X hx S _ h => ?_⟩
      have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn => by
        obtain ⟨p,hp,hle,_⟩ := h n hn
        exact hp.pos.not_ge hle
      simpa [e] using (show 0 < X from hx)
    | succ m ih =>
      by_cases hp : (m+1).Prime
      · apply combine ih (fixed (m+1) (k+1) hp)
        rintro n ⟨p,hp',hle,h⟩
        rcases Nat.eq_or_lt_of_le hle with rfl | lt
        · exact Or.inr h
        · exact Or.inl ⟨p,hp',Nat.le_of_lt_succ lt,h⟩
      · apply combine ih ih
        rintro n ⟨p,hp',hle,h⟩
        exact Or.inl ⟨p,hp',Nat.le_of_lt_succ (lt_of_le_of_ne hle
          (fun e => hp (by rw [e] at hp'; exact hp'))),h⟩
  exact aux k
