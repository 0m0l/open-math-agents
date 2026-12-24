import OMAStatements.S_oeis_a356851

/-!
# A356851 and runs of multiples of primes

A triple of even numbers starts the argument. Recurrence and growth
of runs for 2 force all even numbers, hence late multiples of every
prime. Each prime is then forced into the sequence, producing a triple
of its own. Conversely, prime powers require long runs of multiples.
-/

namespace OMA.R_oeis_a356851_R2

open OMA.S_oeis_a356851 ArithmeticFunction Filter

/-- A triple of multiples of a prime entails arbitrarily late pairs. -/
def H1 : Prop := ∀ p : ℕ, p.Prime →
    (∃ t : ℕ, ∀ x ∈ (terms t).take 3, p ∣ x) →
    ∀ N : ℕ, ∃ t ≥ N, ∀ x ∈ (terms t).take 2, p ∣ x

/-- Recurring pairs of multiples of a prime entail runs of every length. -/
def H2 : Prop := ∀ p : ℕ, p.Prime →
    (∀ N : ℕ, ∃ t ≥ N, ∀ x ∈ (terms t).take 2, p ∣ x) →
    ∀ k : ℕ, ∃ t : ℕ, ∀ x ∈ (terms t).take k, p ∣ x

lemma shares {p m x : ℕ} (hp : p.Prime) (hm : 0 < m) (d : p ∣ m) (e : p ∣ x) :
    1 < Nat.gcd m x :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x hm) (Nat.dvd_gcd d e))

lemma two_factors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p*q).primeFactorsList.length = 2 := by
  rw [← cardFactors_apply, cardFactors_mul hp.ne_zero hq.ne_zero,
      cardFactors_apply_prime hp, cardFactors_apply_prime hq]

lemma absent {l : List ℕ} {p q : ℕ} (hp : 0 < p) (h : l.sum < q) : p*q ∉ l := by
  intro mem
  have le : p*q ≤ l.sum := by
    clear h
    induction l with
    | nil => simp at mem
    | cons a l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp mem with e | m
      · omega
      · exact (ih m).trans (Nat.le_add_left _ _)
  exact h.not_ge ((Nat.le_mul_of_pos_left q hp).trans le)

lemma seed (t : ℕ) : 1 ∈ terms t := by
  induction t with
  | zero => simp [terms]
  | succ t ih => exact List.mem_cons_of_mem _ ih

lemma admissible (l : List ℕ) (pair : ∃ x y r, l = x::y::r ∧ 1 < Nat.gcd x y) :
    0 < «next» l ∧ «next» l ∉ l ∧
      ∀ x ∈ l.take («next» l).primeFactorsList.length, 1 < Nat.gcd («next» l) x := by
  let S := {m : ℕ | 0 < m ∧ m ∉ l ∧
      ∀ x ∈ l.take m.primeFactorsList.length, 1 < Nat.gcd m x}
  change sInf S ∈ S
  apply Nat.sInf_mem
  obtain ⟨x,y,r,e,h⟩ := pair
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  obtain ⟨q,b,hq⟩ := Nat.exists_infinite_primes (l.sum+1)
  have pos := Nat.mul_pos hp.pos hq.pos
  refine ⟨p*q,pos,absent hp.pos b,?_⟩
  rw [two_factors hp hq, e]
  intro z hz
  apply shares hp pos (dvd_mul_right _ _)
  simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
    or_false] at hz
  rcases hz with rfl | rfl
  · exact d.trans (Nat.gcd_dvd_left _ _)
  · exact d.trans (Nat.gcd_dvd_right _ _)

lemma adjacent (t : ℕ) : ∃ x y r, terms t = x::y::r ∧ 1 < Nat.gcd x y := by
  induction t with
  | zero => exact ⟨4,2,[1],rfl,by decide⟩
  | succ t ih =>
    obtain ⟨pos,fresh,rule⟩ := admissible _ ih
    obtain ⟨x,y,r,e,_⟩ := ih
    refine ⟨«next» (terms t),x,y::r,?_,rule x ?_⟩
    · exact congrArg (List.cons («next» (terms t))) e
    have ne : «next» (terms t) ≠ 1 := fun eq => fresh (eq.symm ▸ seed t)
    have nz := (Nat.primeFactorsList_ne_nil _).mpr (show 1 < «next» (terms t) by omega)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr nz).ne'
    rw [hk,e,List.take_succ_cons]
    exact List.mem_cons_self

lemma valid (t : ℕ) :
    0 < «next» (terms t) ∧ «next» (terms t) ∉ terms t ∧
    ∀ x ∈ (terms t).take («next» (terms t)).primeFactorsList.length,
      1 < Nat.gcd («next» (terms t)) x := admissible _ (adjacent t)

lemma extends_list {i j : ℕ} (le : i ≤ j) :
    (terms i).reverse <+: (terms j).reverse := by
  induction j, le using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j _ ih =>
    apply ih.trans
    rw [terms,List.reverse_cons]
    exact ⟨_,rfl⟩

lemma persists {i j m : ℕ} (le : i ≤ j) (h : m ∈ terms i) : m ∈ terms j :=
  List.mem_reverse.mp ((extends_list le).subset (List.mem_reverse.mpr h))

lemma len (t : ℕ) : (terms t).length = t + 3 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [terms,List.length_cons,ih]

lemma read_at (t i : ℕ) (hi : i < (terms t).reverse.length) :
    a (i+1) = (terms t).reverse[i] := by
  have bound : i < (terms (i+1)).reverse.length := by rw [List.length_reverse,len]; omega
  rw [a,if_neg (by omega),Nat.add_sub_cancel,List.getD_eq_getElem _ _ bound]
  rcases le_total (i+1) t with le | le
  · exact (extends_list le).getElem bound
  · exact ((extends_list le).getElem hi).symm

lemma positive (t : ℕ) : ∀ m ∈ terms t, 0 < m := by
  induction t with
  | zero => simp [terms]
  | succ t ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | mem
    · exact (valid t).1
    · exact ih _ mem

lemma into : Set.MapsTo a (Set.Ici 1) (Set.Ici 1) := by
  rintro (_ | i) hi
  · exact False.elim (Nat.not_succ_le_zero _ hi)
  rw [read_at (i+1) i (by rw [List.length_reverse,len]; omega)]
  exact positive _ _ (List.mem_reverse.mp (List.getElem_mem _))

lemma injects : Set.InjOn a (Set.Ici 1) := by
  have distinct (t : ℕ) : (terms t).Nodup := by
    induction t with
    | zero => simp [terms]
    | succ t ih => exact ih.cons (valid t).2.1
  intro i hi j hj eq
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (show 0 < i from hi))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (show 0 < j from hj))
  rw [read_at (i+j) i (by rw [List.length_reverse,len]; omega),
      read_at (i+j) j (by rw [List.length_reverse,len]; omega)] at eq
  exact congrArg Nat.succ ((List.nodup_reverse.mpr (distinct (i+j))).getElem_inj_iff.mp eq)

lemma new_after {m N t : ℕ} (h : m ∈ terms t) (miss : m ∉ terms N) :
    ∃ j ≥ N, «next» (terms j) = m := by
  induction t with
  | zero => exact (miss (persists (Nat.zero_le _) h)).elim
  | succ t ih =>
    have lt : N < t+1 := lt_of_not_ge (fun le => miss (persists le h))
    rcases List.mem_cons.mp h with e | mem
    · exact ⟨t,by omega,e.symm⟩
    · exact ih mem

/-- If a number satisfies the gcd test arbitrarily late, it must occur.
Eventually the selected numbers all exceed any fixed candidate. -/
lemma forces (m : ℕ) (pos : 0 < m)
    (late : ∀ N : ℕ, ∃ t ≥ N, ∀ x ∈ (terms t).take m.primeFactorsList.length,
      1 < Nat.gcd m x) : ∃ t, m ∈ terms t := by
  let g := fun t => «next» (terms t)
  have diff {i j : ℕ} (h : i < j) : g i ≠ g j := by
    intro e
    have mem : g i ∈ terms (i+1) := List.mem_cons_self
    have memj : g j ∈ terms j := e ▸ persists h mem
    exact (valid j).2.1 memj
  have inj : Function.Injective g := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => diff h e.symm) (le_of_not_gt fun h => diff h e)
  have lim : Tendsto g atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (eventually_gt_atTop m))
  obtain ⟨t,le,rule⟩ := late N
  refine ⟨t,?_⟩
  by_contra miss
  apply (hN t le).not_ge
  unfold g «next»
  exact Nat.sInf_le ⟨pos,miss,rule⟩

/-- No run of multiples of a prime can reach the initial 1. -/
lemma late_runs {p : ℕ} (hp : p.Prime)
    (runs : ∀ k : ℕ, ∃ t, ∀ x ∈ (terms t).take k, p ∣ x) (k N : ℕ) :
    ∃ t ≥ N, ∀ x ∈ (terms t).take k, p ∣ x := by
  obtain ⟨t,h⟩ := runs (k+N+3)
  refine ⟨t,?_,fun x hx => h x ((List.take_prefix_take_left (by omega : k ≤ k+N+3)).subset hx)⟩
  by_contra! lt
  rw [List.take_of_length_le (by rw [len]; omega)] at h
  exact hp.not_dvd_one (h 1 (seed t))

lemma all_multiples {p : ℕ} (hp : p.Prime)
    (runs : ∀ k : ℕ, ∃ t, ∀ x ∈ (terms t).take k, p ∣ x)
    (m : ℕ) (pos : 0 < m) (d : p ∣ m) : ∃ t, m ∈ terms t := by
  apply forces m pos
  intro N
  obtain ⟨t,le,h⟩ := late_runs hp runs m.primeFactorsList.length N
  exact ⟨t,le,fun x hx => shares hp pos d (h x hx)⟩

/-- Even one prime with arbitrarily long runs forces every prime entry. -/
lemma primes_occur {q : ℕ} (hq : q.Prime)
    (runs : ∀ k : ℕ, ∃ t, ∀ x ∈ (terms t).take k, q ∣ x)
    {p : ℕ} (hp : p.Prime) : ∃ t, p ∈ terms t := by
  apply forces p hp.pos
  rw [← cardFactors_apply, cardFactors_apply_prime hp]
  intro N
  let r := (terms N).sum+1
  have b : (terms N).sum < q^r :=
    (show (terms N).sum < r from Nat.lt_succ_self _).trans
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq.two_le _))
  have dq : q ∣ p*q^r := dvd_mul_of_dvd_right (dvd_pow_self q (Nat.succ_ne_zero _)) _
  obtain ⟨t,mem⟩ := all_multiples hq runs (p*q^r)
    (Nat.mul_pos hp.pos (pow_pos hq.pos _)) dq
  obtain ⟨j,le,e⟩ := new_after mem (absent hp.pos b)
  refine ⟨j+1,by omega,?_⟩
  rw [terms,e]
  simpa using shares hp hp.pos (dvd_refl p) (dvd_mul_right p (q^r))

lemma power_test {p k x : ℕ} (hp : p.Prime) (h : 1 < Nat.gcd (p^k) x) : p ∣ x := by
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow (d.trans (Nat.gcd_dvd_left _ _)))
  exact e ▸ d.trans (Nat.gcd_dvd_right _ _)

lemma pair_gcd {t x y : ℕ} {l : List ℕ} (e : terms t = x::y::l) : 1 < Nat.gcd x y := by
  obtain ⟨a,b,r,h,g⟩ := adjacent t
  rw [e] at h
  simp only [List.cons.injEq] at h
  rw [h.1,h.2.1]
  exact g

lemma even_triple : ∃ t, ∀ x ∈ (terms t).take 3, 2 ∣ x := by
  have g : 1 < Nat.gcd («next» (terms 0)) 4 :=
    pair_gcd (t := 1) (l := [2,1]) rfl
  rw [Nat.gcd_comm] at g
  have d := power_test (k := 2) Nat.prime_two g
  refine ⟨1,?_⟩
  change ∀ x ∈ [«next» (terms 0),4,2], 2 ∣ x
  simp [d]

lemma triple {p : ℕ} (hp : p.Prime) (hit : ∃ t, p ∈ terms t) :
    ∃ t, ∀ x ∈ (terms t).take 3, p ∣ x := by
  by_cases init : p ∈ terms 0
  · simp [terms] at init
    rcases init with rfl | rfl | rfl
    · exact absurd hp (by decide)
    · exact even_triple
    · exact absurd hp (by decide)
  obtain ⟨t,mem⟩ := hit
  obtain ⟨j,_,e⟩ := new_after mem init
  obtain ⟨x,y,r,h,_⟩ := adjacent j
  have first : terms (j+1) = p::x::y::r := by rw [terms,e,h]
  have second : terms (j+2) = «next» (terms (j+1))::p::x::y::r :=
    congrArg (List.cons _) first
  have left := pair_gcd first
  have right := pair_gcd second
  rw [Nat.gcd_comm] at right
  have dx : p ∣ x := power_test (k := 1) hp (by simpa using left)
  have dz : p ∣ «next» (terms (j+1)) := power_test (k := 1) hp (by simpa using right)
  exact ⟨j+2,by rw [second]; simp [dx,dz]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356851.main := by
  intro recur grow
  have evens := grow 2 Nat.prime_two (recur 2 Nat.prime_two even_triple)
  have runs (p : ℕ) (hp : p.Prime) :=
    grow p hp (recur p hp (triple hp (primes_occur Nat.prime_two evens hp)))
  refine ⟨into,injects,?_⟩
  intro m hm
  change 0 < m at hm
  have hit : ∃ t, m ∈ terms t := by
    by_cases one : m = 1
    · exact ⟨0,one.symm ▸ seed 0⟩
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd one
    exact all_multiples hp (runs p hp) m hm d
  obtain ⟨t,mem⟩ := hit
  obtain ⟨i,h,e⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr mem)
  exact ⟨i+1,Nat.succ_pos _,(read_at t i h).trans e⟩

/-- The predecessor test at p^(k+3) forces at least k multiples in a row. -/
lemma necessary (perm : type_of% @OMA.S_oeis_a356851.main)
    (p : ℕ) (hp : p.Prime) (k : ℕ) : ∃ t, ∀ x ∈ (terms t).take k, p ∣ x := by
  have big : 4 < p^(k+3) := by
    have le : 2^3 ≤ p^(k+3) :=
      (Nat.pow_le_pow_left hp.two_le 3).trans (Nat.pow_le_pow_right hp.pos (by omega))
    omega
  obtain ⟨i,hi,e⟩ := perm.2.2 (show 1 ≤ p^(k+3) by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (show 0 < i from hi))
  rw [read_at (i+1) i (by rw [List.length_reverse,len]; omega)] at e
  have mem : p^(k+3) ∈ terms (i+1) :=
    List.mem_reverse.mp (List.mem_iff_getElem.mpr ⟨i,_,e⟩)
  have outside (n : ℕ) (h : 4 < n) : n ∉ terms 0 := by
    change n ∉ [4,2,1]
    simp
    omega
  have miss := outside _ big
  obtain ⟨t,_,eq⟩ := new_after mem miss
  have rule := (valid t).2.2
  rw [eq,← cardFactors_apply,cardFactors_apply_prime_pow hp] at rule
  exact ⟨t,fun x hx => power_test hp
    (rule x ((List.take_prefix_take_left (by omega : k ≤ k+3)).subset hx))⟩

theorem criterion : (type_of% @OMA.S_oeis_a356851.main) ↔ H1 ∧ H2 := by
  constructor
  · intro perm
    exact ⟨fun p hp _ => late_runs hp (necessary perm p hp) 2,
      fun p hp _ => necessary perm p hp⟩
  · exact fun h => main h.1 h.2

end OMA.R_oeis_a356851_R2
