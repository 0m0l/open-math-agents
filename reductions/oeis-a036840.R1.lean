import OMAStatements.S_oeis_a036840

/-!
# Prime support and smooth divisors in the phi/sigma iteration

On the odd subsequence m, a step is φ(σ(m)). Split m into coprime parts
a b, with b supported on large primes. A bound on the number of distinct
primes makes σ(b) ≤ 3b/2. In the next split, choose the cutoff so high
that the rough part divides φ(σ(b)). Evenness saves another factor two.
Iterating this estimate forces arbitrarily many distinct small primes at
late records unless the sequence is bounded. Both hypotheses are open.
-/

namespace OMA.R_oeis_a036840_R1
open OMA.S_oeis_a036840 Finset

/-- A seed-dependent bound on the number of distinct primes at odd times. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ K : ℕ, ∀ i : ℕ, (T n (2*i+1)).primeFactors.card ≤ K

/-- For each fixed cutoff, the divisors supported below that cutoff are
uniformly bounded along the odd subsequence. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ P : ℕ, ∃ C : ℕ, ∀ i d : ℕ, d ∣ T n (2*i+1) →
    (∀ p : ℕ, p.Prime → p ∣ d → p ≤ P) → d ≤ C

lemma splitAt (P m : ℕ) (hm : 0 < m) :
    ∃ a b : ℕ, a*b=m ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ≤ P) ∧
      (∀ p : ℕ, p.Prime → p ∣ b → P < p) ∧ a.Coprime b := by
  classical
  let s := m.divisors.filter fun d => ∀ p : ℕ, p.Prime → p ∣ d → p ≤ P
  have ne : s.Nonempty := ⟨1,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩,
    fun _ hp hd => (hp.not_dvd_one hd).elim⟩⟩
  let a := s.max' ne
  obtain ⟨da,small⟩ := mem_filter.mp (s.max'_mem ne)
  obtain ⟨b,eq⟩ := (Nat.mem_divisors.mp da).1
  change m = a*b at eq
  have ap : 0 < a := Nat.pos_of_dvd_of_pos ⟨b,eq⟩ hm
  have large (p : ℕ) (hp : p.Prime) (h : p ∣ b) : P < p := by
    by_contra! le
    have hmem : a*p ∈ s := mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨eq.symm ▸ Nat.mul_dvd_mul_left a h,hm.ne'⟩,by
        intro q hq hqa
        rcases hq.dvd_mul.mp hqa with ha|hb
        · exact small q hq ha
        · exact (Nat.le_of_dvd hp.pos hb).trans le⟩
    have bad : a*p ≤ a := le_max' s _ hmem
    nlinarith [hp.two_le]
  exact ⟨a,b,eq.symm,small,large,Nat.coprime_of_dvd fun p hp ha hb =>
    (large p hp hb).not_ge (small p hp ha)⟩

lemma sigmaPos {m : ℕ} (hm : 0 < m) : 0 < sigma m := by
  exact sum_pos (fun _ hd => Nat.pos_of_mem_divisors hd)
    ⟨m,Nat.mem_divisors.mpr ⟨dvd_rfl,hm.ne'⟩⟩

lemma sigmaMul {a b : ℕ} (co : a.Coprime b) : sigma (a*b) = sigma a * sigma b := by
  simpa [ArithmeticFunction.sigma_apply,sigma] using
    (ArithmeticFunction.isMultiplicative_sigma (k:=1)).map_mul_of_coprime co

lemma phiBound (a b : ℕ) : (a*b).totient ≤ a*b.totient := by
  induction a using Nat.recOnMul generalizing b with
  | zero => simp
  | one => simp
  | prime p hp =>
    by_cases h : p ∣ b
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
  | mul i j hi hj =>
    rw [mul_assoc,mul_assoc]
    exact (hi _).trans (Nat.mul_le_mul_left i (hj _))

lemma roughSum {m K : ℕ} (hm : 0 < m) (count : m.primeFactors.card ≤ K)
    (big : ∀ p : ℕ, p.Prime → p ∣ m → 3*(K+1) < p) : 2*sigma m ≤ 3*m := by
  let f := fun p d : ℕ => if p*d ∣ m then p*d else 0
  have col (p : ℕ) (hp : p ∈ m.primeFactors) : ∑ d ∈ m.divisors, f p d ≤ sigma m := by
    have pp := (Nat.mem_primeFactors.mp hp).1
    dsimp [f,sigma]
    rw [← sum_filter]
    let u := m.divisors.filter fun d => p*d ∣ m
    have sub : u.image (fun d => p*d) ⊆ m.divisors := by
      intro y hy
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hm.ne'⟩
    have z := sum_le_sum_of_subset (f:=fun d => d) sub
    rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left pp.pos h)] at z
    exact z
  have row (d : ℕ) (hd : d ∈ m.divisors.erase m) :
      3*(K+1)*d ≤ ∑ p ∈ m.primeFactors, f p d := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hd
    obtain ⟨c,eq⟩ := (Nat.mem_divisors.mp mem).1
    obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by
      rintro rfl; simp at eq; exact ne eq.symm)
    have dv : p*d ∣ m := by rw [eq,mul_comm d c]; exact Nat.mul_dvd_mul_right hpc d
    have pm := dvd_trans (dvd_mul_right p d) dv
    have a := single_le_sum (f:=fun p => f p d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_primeFactors.mpr ⟨hp,pm,hm.ne'⟩)
    simpa [f,dv] using (Nat.mul_le_mul_right d (big p hp pm).le).trans
      (show p*d ≤ ∑ p ∈ m.primeFactors, f p d by simpa [f,dv] using a)
  have bound := sum_le_sum row
  rw [← mul_sum,sum_comm] at bound
  have upper : (∑ p ∈ m.primeFactors, ∑ d ∈ m.divisors.erase m, f p d) ≤ K * sigma m := by
    refine (sum_le_sum fun p hp => (sum_le_sum_of_subset (erase_subset m m.divisors)).trans
      (col p hp)).trans ?_
    simpa using Nat.mul_le_mul_right (sigma m) count
  have e : (∑ d ∈ m.divisors.erase m, d) + m = sigma m :=
    sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl,hm.ne'⟩)
  have c := bound.trans upper
  by_contra! bad
  nlinarith only [c,congrArg (fun z : ℕ => 3*(K+1)*z) e,
    Nat.mul_lt_mul_of_pos_left bad (Nat.succ_pos K),Nat.zero_le (sigma m)]

lemma contract {a b B K : ℕ} (ha : 0 < a) (hb : 0 < b)
    (count : b.primeFactors.card ≤ K)
    (rough : ∀ p : ℕ, p.Prime → p ∣ b → 3*(K+1) < p)
    (bv : B ∣ (sigma a * sigma b).totient)
    (large : ∀ p : ℕ, p.Prime → p ∣ B → sigma a < p ∧ 2 < p) :
    B = 1 ∨ 4*B ≤ 3*b := by
  by_cases one : B = 1
  · exact Or.inl one
  right
  have pos := sigmaPos hb
  have pt := Nat.totient_pos.mpr pos
  obtain ⟨k,hk⟩ := Nat.totient_dvd_of_dvd (dvd_mul_left (sigma b) (sigma a))
  have kp : 0 < k := Nat.pos_of_dvd_of_pos (show k ∣ (sigma a * sigma b).totient by
    rw [hk]; exact dvd_mul_left _ _) (Nat.totient_pos.mpr (Nat.mul_pos (sigmaPos ha) pos))
  have le : k ≤ sigma a := by
    apply Nat.le_of_mul_le_mul_left _ pt
    rw [← hk,mul_comm (sigma b).totient]
    exact phiBound _ _
  have co : B.Coprime k := Nat.coprime_of_dvd fun p hp dv pk =>
    (large p hp dv).1.not_ge ((Nat.le_of_dvd kp pk).trans le)
  rw [hk,mul_comm] at bv
  have db := co.dvd_of_dvd_mul_left bv
  obtain ⟨p,hp,pb⟩ := Nat.exists_prime_and_dvd one
  have gt := (large p hp pb).2.trans_le
    ((Nat.le_of_dvd pt (dvd_trans pb db)).trans (Nat.totient_le _))
  have co2 : B.Coprime 2 := Nat.coprime_of_dvd fun p hp dv pk =>
    (large p hp dv).2.not_ge (Nat.le_of_dvd (by decide) pk)
  have bound := (Nat.le_of_dvd pt (co2.mul_dvd_of_dvd_of_dvd db
    (even_iff_two_dvd.mp (Nat.totient_even gt)))).trans (Nat.totient_le _)
  have := roughSum hb count rough
  omega

lemma window (m : ℕ → ℕ) (pos : ∀ i, 0 < m i)
    (step : ∀ i, m (i+1) = (sigma (m i)).totient)
    (K : ℕ) (support : ∀ i, (m i).primeFactors.card ≤ K)
    (smooth : ∀ P : ℕ, ∃ C : ℕ, ∀ i d : ℕ, d ∣ m i →
      (∀ p : ℕ, p.Prime → p ∣ d → p ≤ P) → d ≤ C) (L : ℕ) :
    ∃ C : ℕ, ∀ i : ℕ, ∃ a b : ℕ, a*b=m (i+L) ∧ a ≤ C ∧ a.Coprime b ∧
      (∀ p : ℕ, p.Prime → p ∣ b → 3*(K+1) < p) ∧
      (b=1 ∨ (L+3)*b ≤ 3*m i) := by
  induction L with
  | zero =>
    obtain ⟨C,hC⟩ := smooth (3*(K+1))
    refine ⟨C,fun i => ?_⟩
    obtain ⟨a,b,e,sm,lg,co⟩ := splitAt (3*(K+1)) (m i) (pos i)
    exact ⟨a,b,e,hC i a ⟨b,e.symm⟩ sm,co,lg,Or.inr (Nat.mul_le_mul_left 3
      (Nat.le_of_dvd (pos i) (by rw [← e]; exact dvd_mul_left _ _)))⟩
  | succ L ih =>
    obtain ⟨C,hC⟩ := ih
    let P := 3*(K+1) + (range (C+1)).sum sigma
    obtain ⟨D,hD⟩ := smooth P
    refine ⟨D,fun i => ?_⟩
    obtain ⟨a,b,e,ac,co,lg,bound⟩ := hC i
    have ha := Nat.pos_of_dvd_of_pos (show a ∣ m (i+L) from ⟨b,e.symm⟩) (pos _)
    have db : b ∣ m (i+L) := by rw [← e]; exact dvd_mul_left _ _
    have hb := Nat.pos_of_dvd_of_pos db (pos _)
    have sa : sigma a ≤ (range (C+1)).sum sigma :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    obtain ⟨A,B,h,sm,large,c⟩ := splitAt P _ (pos (i+L+1))
    refine ⟨A,B,h,hD _ _ ⟨B,h.symm⟩ sm,c,fun p hp dv => ?_,?_⟩
    · have := large p hp dv; unfold P at this; omega
    have bv : B ∣ (sigma a * sigma b).totient := by
      rw [← sigmaMul co,e,← step,← h]
      exact dvd_mul_left _ _
    have sup := (card_le_card (Nat.primeFactors_mono db (pos _).ne')).trans (support _)
    rcases contract ha hb sup lg bv (by
      intro p hp dv; have := large p hp dv; unfold P at this; omega) with one|less
    · exact Or.inl one
    have bp := Nat.pos_of_dvd_of_pos bv (Nat.totient_pos.mpr
      (Nat.mul_pos (sigmaPos ha) (sigmaPos hb)))
    rcases bound with one|bound
    · omega
    right
    nlinarith only [bound,less,Nat.mul_le_mul_left L (show B ≤ b by omega)]

lemma records (m : ℕ → ℕ) (pos : ∀ i, 0 < m i)
    (step : ∀ i, m (i+1) = (sigma (m i)).totient)
    (K : ℕ) (support : ∀ i, (m i).primeFactors.card ≤ K)
    (smooth : ∀ P : ℕ, ∃ C : ℕ, ∀ i d : ℕ, d ∣ m i →
      (∀ p : ℕ, p.Prime → p ∣ d → p ≤ P) → d ≤ C) (j : ℕ) :
    ∃ D P : ℕ, ∀ i : ℕ, D < m i → (∀ t ≤ i, m t ≤ m i) →
      j ≤ ((m i).primeFactors.filter (fun p => p ≤ P)).card := by
  induction j with
  | zero => exact ⟨0,0,fun _ _ _ => Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨D,P,ih⟩ := ih
    obtain ⟨C,hC⟩ := smooth P
    let L := 3*C+1
    obtain ⟨E,hE⟩ := window m pos step K support smooth L
    refine ⟨D+C+(range L).sum m,P+E,fun i hi record => ?_⟩
    have il : L ≤ i := by
      by_contra! lt
      have z : m i ≤ (range L).sum m := single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr lt)
      omega
    obtain ⟨a,b,ab,ae,_,_,tail⟩ := hE (i-L)
    rw [Nat.sub_add_cancel il] at ab
    have dv : a ∣ m i := ⟨b,ab.symm⟩
    have ca : C < a := by
      rcases tail with one|le
      · rw [one,mul_one] at ab; omega
      have z := le.trans (Nat.mul_le_mul_left 3 (record (i-L) (Nat.sub_le ..)))
      rw [← ab] at z
      have bp : 0 < b := Nat.pos_of_dvd_of_pos (show b ∣ m i by rw [← ab]; exact dvd_mul_left _ _) (pos i)
      rw [← mul_assoc] at z
      have := Nat.le_of_mul_le_mul_right z bp
      unfold L at this; omega
    have ns : ¬ ∀ p : ℕ, p.Prime → p ∣ a → p ≤ P := fun sm => ca.not_ge (hC i a dv sm)
    push Not at ns
    obtain ⟨p,hp,pa,pp⟩ := ns
    have pe := (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos dv (pos i)) pa).trans ae
    have old := ih i (by omega) record
    apply lt_of_le_of_lt old
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro q hq
      obtain ⟨mem,le⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem,by omega⟩
    intro h
    have mem : p ∈ (m i).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,dvd_trans pa dv,(pos i).ne'⟩
    exact pp.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨mem,by omega⟩))).2

lemma repeatOdd {n i j : ℕ} (lt : i < j) (e : T n (2*i+1) = T n (2*j+1)) :
    ∃ N P : ℕ, 0 < P ∧ ∀ k, N ≤ k → T n (k + P) = T n k := by
  refine ⟨2*i+1,2*(j-i),by omega,?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [show 2*i+1+2*(j-i) = 2*j+1 by omega]; exact e.symm
  | succ k hk ih =>
    have h : Even (k+2*(j-i)) ↔ Even k := by rw [Nat.even_iff,Nat.even_iff]; omega
    rw [Nat.succ_add,T,T,ih]
    simp only [h]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a036840.main := by
  intro h1 h2 n hn
  let m := fun i : ℕ => T n (2*i+1)
  have step (i : ℕ) : m (i+1) = (sigma (m i)).totient := by
    unfold m
    rw [show 2*(i+1)+1 = (2*i+1+1)+1 by omega,T,if_pos (by rw [Nat.even_iff]; omega),
      T,if_neg (by rw [Nat.even_iff]; omega)]
  have pos (i : ℕ) : 0 < m i := by
    induction i with
    | zero => simpa [m,T] using (Nat.totient_pos.mpr (show 0 < n from hn))
    | succ i ih => rw [step]; exact Nat.totient_pos.mpr (sigmaPos ih)
  obtain ⟨K,support⟩ := h1 n hn
  obtain ⟨D,P,h⟩ := records m pos step K support (h2 n hn) (K+1)
  have bd (i : ℕ) : m i ≤ D := by
    obtain ⟨j,hj,mx⟩ := exists_max_image (range (i+1)) m ⟨i,mem_range.mpr (by omega)⟩
    apply (mx i (mem_range.mpr (by omega))).trans
    by_contra! bad
    have a := h j bad (fun t ht => mx t (mem_range.mpr (ht.trans_lt (mem_range.mp hj))))
    exact Nat.not_succ_le_self K (a.trans ((card_filter_le ..).trans (support j)))
  have fail : ¬ Function.Injective m := by
    intro inj
    exact (Set.finite_Iic D).not_infinite ((Set.infinite_range_of_injective inj).mono
      (by rintro _ ⟨i,rfl⟩; exact bd i))
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨i,j,eq,ne⟩ := fail
  rcases ne.lt_or_gt with lt|gt
  · exact repeatOdd lt eq
  · exact repeatOdd gt eq.symm

end OMA.R_oeis_a036840_R1
