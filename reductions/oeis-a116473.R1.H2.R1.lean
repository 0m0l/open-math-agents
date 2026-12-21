import OMAReductions.R_oeis_a116473_R1

-- Reduction oeis-a116473.R1.H2.R1 of step oeis-a116473.R1.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a116473_R1_H2_R1
open Finset Filter
open scoped Classical

/- Write m = n-1. The b = 1 construction alone proves the desired
conclusion outside a set of upper Banach density zero (uniform_success).
Using b = 2 and t = 2 as well confines persistent failures to simultaneous
bounded divisor counts at m, 2m-1 and 4m+3. Select a recurring divisor
of maximal divisor count at each form. After factoring these three fixed
cores out, all remaining least prime factors go to infinity. -/

/-- Three prime cofactors in the three linear forms. -/
def H1 : Prop := ∀ K a b c : ℕ, 0 < a → 0 < b → 0 < c → ∃ B : ℕ, ∀ m : ℕ, B < m →
    a ∣ m → b ∣ 2*m-1 → c ∣ 4*m+3 →
    m.divisors.card ≤ K → (2*m-1).divisors.card ≤ 2*K+3 → (4*m+3).divisors.card ≤ 2*K+3 →
    (m/a).Prime → ((2*m-1)/b).Prime → ((4*m+3)/c).Prime →
    ∃ f : Fin K → ℕ × ℕ, Function.Injective f ∧ ∀ i,
      let x := (f i).1
      let t := (f i).2
      0 < x ∧ 0 < t ∧ ∃ y : ℕ, x < y ∧ Odd (x+y) ∧ x+y+t*x*y=2*m+1

/-- At least one composite cofactor, with every prime factor above B. -/
def H2 : Prop := ∀ K a b c : ℕ, 0 < a → 0 < b → 0 < c → ∃ B : ℕ, ∀ m : ℕ, B < m →
    a ∣ m → b ∣ 2*m-1 → c ∣ 4*m+3 →
    m.divisors.card ≤ K → (2*m-1).divisors.card ≤ 2*K+3 → (4*m+3).divisors.card ≤ 2*K+3 →
    B < (m/a).minFac → B < ((2*m-1)/b).minFac → B < ((4*m+3)/c).minFac →
    ¬ ((m/a).Prime ∧ ((2*m-1)/b).Prime ∧ ((4*m+3)/c).Prime) →
    ∃ f : Fin K → ℕ × ℕ, Function.Injective f ∧ ∀ i,
      let x := (f i).1
      let t := (f i).2
      0 < x ∧ 0 < t ∧ ∃ y : ℕ, x < y ∧ Odd (x+y) ∧ x+y+t*x*y=2*m+1

lemma many_primes (R : ℝ) : ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ R < ∑ p ∈ S, (1:ℝ)/p := by
  by_contra! bad
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c := R)
  · intro i
    simp only [Pi.zero_apply, Set.indicator,Set.mem_ofPred_eq]
    split <;> positivity
  · intro S
    simpa only [Finset.sum_filter,Set.indicator,Set.mem_ofPred_eq] using
      bad (S.filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2)

lemma multiple_sum (x M d : ℕ) (hd : 0 < d) (dvd : d ∣ M) :
    (∑ i ∈ Ioc x (x+M), if d ∣ i then (1:ℝ) else 0) = M * (1/(d:ℝ)) := by
  obtain ⟨k,rfl⟩ := dvd
  have e := Nat.Ioc_filter_modEq_card x (x+d*k) hd 0
  simp only [Nat.modEq_zero_iff_dvd, Nat.cast_zero,sub_zero,Nat.cast_add,Nat.cast_mul] at e
  have rat : ((x:ℚ)+d*k)/d=x/(d:ℚ)+(k:ℚ) := by
    have : (d:ℚ) ≠ 0 := by positivity
    field_simp
  rw [rat,Int.floor_add_natCast] at e
  have eq : ((Ioc x (x+d*k)).filter (fun i => d ∣ i)).card = k := by omega
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,eq]
  push_cast
  field_simp

lemma variance_bound (x M : ℕ) (S : Finset ℕ)
    (pr : ∀ p ∈ S, Nat.Prime p) (dm : ∀ p ∈ S, p ∣ M) :
    let μ := ∑ p ∈ S, (1:ℝ)/p
    let score := fun i => ∑ p ∈ S, if p ∣ i then (1:ℝ) else 0
    ∑ i ∈ Ioc x (x+M), (score i - μ)^2 ≤ M * μ := by
  let I := Ioc x (x+M)
  let f := fun (p i : ℕ) => if p ∣ i then (1:ℝ) else 0
  let w := fun p : ℕ => (1:ℝ)/p
  intro μ score
  have first (p : ℕ) (hp : p ∈ S) : ∑ i ∈ I, f p i = M * w p :=
    multiple_sum x M p (pr p hp).pos (dm p hp)
  have avg : ∑ i ∈ I, score i = M*μ := by
    unfold score μ
    rw [sum_comm,mul_sum]
    exact sum_congr rfl first
  have second (p q : ℕ) (hp : p ∈ S) (hq : q ∈ S) :
      ∑ i ∈ I, f p i * f q i ≤ M*w p*w q + if p=q then M*w p else 0 := by
    by_cases eq : p=q
    · subst q
      rw [if_pos rfl,show (∑ i ∈ I, f p i * f p i) = ∑ i ∈ I, f p i by
        apply sum_congr rfl
        intro i _
        simp [f],first p hp]
      unfold w
      exact le_add_of_nonneg_left (by positivity)
    have cop := (Nat.coprime_primes (pr p hp) (pr q hq)).mpr eq
    have mul (i : ℕ) : f p i * f q i = f (p*q) i := by
      have dvd : p*q ∣ i ↔ p ∣ i ∧ q ∣ i :=
        ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
          fun h => cop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases hp : p ∣ i <;> simp [f,dvd,hp]
    simp_rw [mul]
    rw [if_neg eq,add_zero,multiple_sum x M _ (Nat.mul_pos (pr p hp).pos (pr q hq).pos)
        (cop.mul_dvd_of_dvd_of_dvd (dm p hp) (dm q hq))]
    unfold w
    rw [Nat.cast_mul]
    simp only [one_div,mul_inv_rev]
    exact le_of_eq (by ring)
  have total : ∑ i ∈ I, (score i)^2 ≤ M*μ*μ + M*μ := by
    calc
      _ = ∑ p ∈ S, ∑ q ∈ S, ∑ i ∈ I, f p i * f q i := by
        change (∑ i ∈ I, (∑ p ∈ S, f p i)^2) = _
        simp only [sq,sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
      _ ≤ ∑ p ∈ S, ∑ q ∈ S, (M*w p*w q + if p=q then M*w p else 0) :=
        sum_le_sum fun p hp => sum_le_sum fun q hq => second p q hp hq
      _ = M*μ*μ + M*μ := by
        simp only [sum_add_distrib,← mul_sum,sum_ite_eq]
        rw [sum_congr (s₁:=S) (s₂:=S) (f:=fun p => if p ∈ S then (M:ℝ)*w p else 0)
          (g:=fun p => (M:ℝ)*w p) rfl (fun p hp => if_pos hp)]
        simp only [← sum_mul,← mul_sum]
        change (M:ℝ)*μ*μ+M*μ=_
        rfl
  have card : I.card=M := by simp [I]
  change ∑ i ∈ I, (score i - μ)^2 ≤ _
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,nsmul_eq_mul,card,avg]
  nlinarith

theorem few_primes (K R : ℕ) : ∃ D : ℕ, 0 < D ∧ ∀ x M : ℕ, D ∣ M →
    R * ((Ioc x (x+M)).filter (fun n => n.primeFactors.card < K)).card ≤ M := by
  obtain ⟨S,pr,large⟩ := many_primes (2*K+4*R+1)
  let D := ∏ p ∈ S, p
  refine ⟨D,Finset.prod_pos (fun p hp => (pr p hp).pos),?_⟩
  intro x M hM
  let μ := ∑ p ∈ S, (1:ℝ)/p
  let f := fun i : ℕ => ∑ p ∈ S, if p ∣ i then (1:ℝ) else 0
  let E := (Ioc x (x+M)).filter (fun n => n.primeFactors.card < K)
  change 2*(K:ℝ)+4*R+1 < μ at large
  have mu : 0 < μ := by linarith
  have bound (i : ℕ) (hi : i ∈ E) : (R:ℝ)*μ ≤ (f i - μ)^2 := by
    obtain ⟨hI,small⟩ := mem_filter.mp hi
    have pos := (mem_Ioc.mp hI).1
    have sub : S.filter (fun p => p ∣ i) ⊆ i.primeFactors := by
      intro p hp
      obtain ⟨hs,hp⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨pr _ hs,hp,by omega⟩
    have lt : f i < K := by
      unfold f
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (card_le_card sub).trans_lt small
    have sq : (μ/2)^2 ≤ (μ-f i)^2 := by
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    nlinarith [mul_le_mul_of_nonneg_right (show (R:ℝ) ≤ μ/4 by linarith) mu.le]
  have tot : ((R:ℝ)*E.card)*μ ≤ M*μ := by
    calc
      _ = ∑ _i ∈ E, (R:ℝ)*μ := by rw [sum_const,nsmul_eq_mul];ring
      _ ≤ ∑ i ∈ E, (f i - μ)^2 := sum_le_sum bound
      _ ≤ ∑ i ∈ Ioc x (x+M), (f i - μ)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ M*μ := variance_bound x M S pr (fun p hp => (dvd_prod_of_mem id hp).trans hM)
  exact_mod_cast (le_of_mul_le_mul_right tot mu)

lemma via_divisors (K m : ℕ) (hm : 0 < m) (h : K < m.divisors.card) :
    ∃ f : Fin K → ℕ × ℕ, Function.Injective f ∧ ∀ i,
      let b := (f i).1
      let t := (f i).2
      0 < b ∧ 0 < t ∧ ∃ c : ℕ, b < c ∧ Odd (b+c) ∧
        (t*b+1)*(t*c+1)+t=2*t*(m+1)+1 := by
  let S := m.divisors.erase 1
  have card : K ≤ Fintype.card S := by
    rw [Fintype.card_coe,show S=m.divisors.erase 1 from rfl,
      card_erase_of_mem (Nat.one_mem_divisors.mpr hm.ne')]
    omega
  let g := (Fin.castLEEmb card).trans (Fintype.equivFin S).symm.toEmbedding
  have spec (i : Fin K) : 1 < (g i).val ∧ (g i).val ∣ m := by
    obtain ⟨ne,mem⟩ := mem_erase.mp (g i).property
    have pos := Nat.pos_of_mem_divisors mem
    exact ⟨by omega,(Nat.mem_divisors.mp mem).1⟩
  refine ⟨fun i => (1,(g i).val-1),?_,?_⟩
  · intro i j he
    have := congrArg Prod.snd he
    change (g i).val-1=(g j).val-1 at this
    apply g.injective
    apply Subtype.ext
    have := (spec i).1
    have := (spec j).1
    omega
  · intro i
    obtain ⟨hi,r,d⟩ := spec i
    have hr : 0 < r := Nat.pos_of_ne_zero (by intro zero;rw [zero,mul_zero] at d;omega)
    refine ⟨Nat.zero_lt_one,by dsimp;omega,2*r,by dsimp;omega,⟨r,by dsimp;omega⟩,?_⟩
    dsimp
    rw [d,show (g i).val=((g i).val-1)+1 from by omega]
    simp only [Nat.add_sub_cancel]
    ring

theorem uniform_density (K R : ℕ) : ∃ D : ℕ, 0 < D ∧ ∀ x M : ℕ, D ∣ M →
    R * ((Ioc x (x+M)).filter (fun n => n.divisors.card ≤ K)).card ≤ M := by
  obtain ⟨D,dp,hD⟩ := few_primes (K+1) R
  refine ⟨D,dp,fun x M hm => le_trans (Nat.mul_le_mul_left R (card_le_card ?_)) (hD x M hm)⟩
  intro n hn
  obtain ⟨hi,lo⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hi,Nat.lt_succ_of_le ((card_le_card (show n.primeFactors ⊆ n.divisors from
    fun p hp => Nat.mem_divisors.mpr (Nat.mem_primeFactors.mp hp).2)).trans lo)⟩

lemma pairs (m K : ℕ) (hm : 0 < m) (many : 2*K+3 < m.divisors.card) :
    ∃ g : Fin K ↪ ℕ, ∀ i, 1 < g i ∧ ∃ d, g i < d ∧ g i * d = m := by
  let S := m.divisors.filter (fun x => 1 < x ∧ x*x < m)
  have mem (x y : ℕ) (pos : 1 < x) (lt : x < y) (eq : x*y=m) : x ∈ S :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨y,eq.symm⟩,hm.ne'⟩,pos,
      (Nat.mul_lt_mul_of_pos_left lt (by omega : 0 < x)).trans_eq eq⟩
  have sub : m.divisors ⊆ insert 1 (insert m (insert m.sqrt (S ∪ S.image (m / ·)))) := by
    intro x hx
    have xp := Nat.pos_of_mem_divisors hx
    obtain ⟨y,eq⟩ := (Nat.mem_divisors.mp hx).1
    have yp : 0 < y := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at eq;omega)
    simp only [mem_insert,mem_union,mem_image]
    by_cases h1 : x=1
    · exact .inl h1
    by_cases h2 : y=1
    · exact .inr (.inl (by rw [eq,h2,mul_one]))
    right;right
    rcases lt_trichotomy x y with h|h|h
    · exact .inr (.inl (mem x y (by omega) h eq.symm))
    · exact .inl (by rw [eq,h,Nat.sqrt_eq])
    · exact .inr (.inr ⟨y,mem y x (by omega) h (by rw [mul_comm,←eq]),
        by rw [eq,Nat.mul_div_cancel _ yp]⟩)
  have card : K ≤ S.card := by
    have h := card_le_card sub
    have h1 := card_insert_le 1 (insert m (insert m.sqrt (S ∪ S.image (m / ·))))
    have h2 := card_insert_le m (insert m.sqrt (S ∪ S.image (m / ·)))
    have h3 := card_insert_le m.sqrt (S ∪ S.image (m / ·))
    have h4 := card_union_le S (S.image (m / ·))
    have h5 : (S.image (m / ·)).card ≤ S.card := card_image_le
    omega
  let f := (Fin.castLEEmb (show K ≤ Fintype.card S by simpa using card)).trans
    (Fintype.equivFin S).symm.toEmbedding
  refine ⟨f.trans (Function.Embedding.subtype _),?_⟩
  intro i
  change 1 < (f i).val ∧ ∃ d, (f i).val < d ∧ (f i).val*d=m
  obtain ⟨hd,hp,hl⟩ := mem_filter.mp (f i).property
  obtain ⟨d,eq⟩ := (Nat.mem_divisors.mp hd).1
  rw [eq] at hl
  exact ⟨hp,d,lt_of_mul_lt_mul_left hl (Nat.zero_le _),eq.symm⟩

lemma odd_pair {q x y : ℕ} (ho : Odd q) (eq : x*y=q) :
    x=2*(x/2)+1 ∧ y=2*(y/2)+1 := by
  rw [←eq,Nat.odd_mul] at ho
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ho
  omega

lemma via_pairs (K m : ℕ) (hm : 1 ≤ m)
    (h : 2*K+3 < (2*m-1).divisors.card ∨ 2*K+3 < (4*m+3).divisors.card) :
    ∃ f : Fin K → ℕ × ℕ, Function.Injective f ∧ ∀ i,
      let b := (f i).1
      let t := (f i).2
      0 < b ∧ 0 < t ∧ ∃ c : ℕ, b < c ∧ Odd (b+c) ∧
        (t*b+1)*(t*c+1)+t=2*t*(m+1)+1 := by
  rcases h with h|h
  · obtain ⟨g,hg⟩ := pairs _ K (by omega) h
    have spec (i : Fin K) : g i=2*(g i/2)+1 ∧ 0 < g i/2 ∧
        ∃ d, 2 < d ∧ Odd d ∧ g i*d+1=2*m := by
      obtain ⟨p,d,lt,e⟩ := hg i
      obtain ⟨a,b⟩ := odd_pair (show Odd (2*m-1) from ⟨m-1,by omega⟩) e
      exact ⟨a,by omega,d,by omega,⟨d/2,b⟩,by omega⟩
    refine ⟨fun i => (2,g i/2),?_,?_⟩
    · intro i j e
      have he : g i/2 = g j/2 := congrArg Prod.snd e
      apply g.injective
      have := (spec i).1
      have := (spec j).1
      omega
    · intro i
      obtain ⟨a,p,d,lt,⟨z,hz⟩,eq⟩ := spec i
      refine ⟨by norm_num,p,d,lt,⟨z+1,by dsimp;omega⟩,?_⟩
      dsimp
      rw [a] at eq
      linear_combination (g i/2)*eq
  · obtain ⟨g,hg⟩ := pairs _ K (by omega) h
    have spec (i : Fin K) : g i=2*(g i/2)+1 ∧ 0 < g i/2 ∧
        ∃ c, g i/2 < c ∧ g i*(2*c+1)=4*m+3 := by
      obtain ⟨p,d,lt,e⟩ := hg i
      obtain ⟨a,b⟩ := odd_pair (show Odd (4*m+3) from ⟨2*m+1,by omega⟩) e
      exact ⟨a,by omega,d/2,by omega,by rwa [←b]⟩
    refine ⟨fun i => (g i/2,2),?_,?_⟩
    · intro i j e
      have he : g i/2 = g j/2 := congrArg Prod.fst e
      apply g.injective
      have := (spec i).1
      have := (spec j).1
      omega
    · intro i
      obtain ⟨a,p,c,lt,eq⟩ := spec i
      refine ⟨p,by norm_num,c,lt,?_,?_⟩
      · dsimp
        rw [a] at eq
        have e : 4*(g i/2*c)+2*(g i/2+c)+1=4*m+3 := by linarith
        rw [Nat.odd_iff]
        omega
      · dsimp
        rw [←a,eq]
        ring

lemma extract_core (P : ℕ → Prop) (F : ℕ → ℕ) (L : ℕ)
    (often : ∃ᶠ n in atTop, P n)
    (bound : ∀ n, P n → 0 < F n ∧ (F n).divisors.card ≤ L) :
    ∃ d : ℕ, 0 < d ∧ (∃ᶠ n in atTop, P n ∧ d ∣ F n) ∧
      ∀ B : ℕ, ∀ᶠ n in atTop, P n → d ∣ F n →
        ∀ e : ℕ, 1 < e → e ≤ B → ¬ e ∣ F n / d := by
  let A := fun k : ℕ => ∃ d : ℕ, 0 < d ∧ d.divisors.card = k ∧ (∃ᶠ n in atTop, P n ∧ d ∣ F n)
  have small (k : ℕ) (h : A k) : k ≤ L := by
    obtain ⟨d,_,rfl,h⟩ := h
    obtain ⟨n,hn,dv⟩ := h.exists
    obtain ⟨pos,le⟩ := bound n hn
    exact (card_le_card (Nat.divisors_subset_of_dvd pos.ne' dv)).trans le
  have start : A (Nat.divisors 1).card :=
    ⟨1,by decide,rfl,often.mono fun n hn => ⟨hn,one_dvd _⟩⟩
  obtain ⟨d,pos,count,freq⟩ := Nat.findGreatest_spec (small _ start) start
  refine ⟨d,pos,freq,?_⟩
  intro B
  have h (e : ℕ) (ee : 1 < e) : ∀ᶠ n in atTop, ¬ (P n ∧ d*e ∣ F n) := by
    apply not_frequently.mp
    intro more
    have de := Nat.mul_pos pos (by omega : 0 < e)
    have new : A (d*e).divisors.card := ⟨_,de,rfl,more⟩
    have strict : d.divisors ⊂ (d*e).divisors := by
      refine ⟨Nat.divisors_subset_of_dvd de.ne' (dvd_mul_right _ _),?_⟩
      intro incl
      have le := Nat.le_of_dvd pos (Nat.mem_divisors.mp (incl (Nat.mem_divisors_self _ de.ne'))).1
      nlinarith
    exact Nat.findGreatest_is_greatest (count ▸ card_lt_card strict) (small _ new) new
  have tail : ∀ᶠ n in atTop, ∀ e ∈ Ioc 1 B, ¬ (P n ∧ d*e ∣ F n) :=
    (eventually_all_finset _).mpr (fun e he => h e (mem_Ioc.mp he).1)
  exact tail.mono fun n hn pn dv e ee le hd =>
    hn e (mem_Ioc.mpr ⟨ee,le⟩) ⟨pn,(Nat.dvd_div_iff_mul_dvd dv).mp hd⟩

lemma rough {d n B : ℕ} (_pos : 0 < d) (dv : d ∣ n) (large : d < n)
    (no : ∀ e : ℕ, 1 < e → e ≤ B → ¬ e ∣ n / d) :
    B < (n/d).minFac := by
  have one : n/d ≠ 1 := by
    intro h
    have eq := Nat.div_mul_cancel dv
    rw [h,one_mul] at eq
    omega
  exact lt_of_not_ge fun le => no _ (Nat.minFac_prime one).one_lt le (Nat.minFac_dvd _)

/-- Unconditional uniform density estimate. For any requested factor count
K and any R, in every shifted block of length a multiple of D, at most a
fraction 1/R of the m fail to provide K witnesses for n=m+1. -/
theorem uniform_success (K R : ℕ) : ∃ D : ℕ, 0 < D ∧ ∀ x M : ℕ, D ∣ M →
    R * ((Ioc x (x+M)).filter (fun m =>
      ¬ ∃ f : Fin K → ℕ × ℕ, Function.Injective f ∧ ∀ i,
        let b := (f i).1
        let t := (f i).2
        0 < b ∧ 0 < t ∧ ∃ c : ℕ, b < c ∧ Odd (b+c) ∧
          (t*b+1)*(t*c+1)+t=2*t*(m+1)+1)).card ≤ M := by
  obtain ⟨D,dp,hD⟩ := uniform_density K R
  refine ⟨D,dp,fun x M hm => le_trans (Nat.mul_le_mul_left R (card_le_card ?_)) (hD x M hm)⟩
  intro m he
  obtain ⟨hi,no⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hi,le_of_not_gt fun h =>
    no (via_divisors K m (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1) h)⟩

theorem main : H1 → H2 → OMA.R_oeis_a116473_R1.H2 := by
  intro prime composite K
  let ok := fun n : ℕ => ∃ f : Fin K → ℕ × ℕ, Function.Injective f ∧ ∀ i,
    let b := (f i).1
    let t := (f i).2
    0 < b ∧ 0 < t ∧ ∃ c : ℕ, b < c ∧ Odd (b+c) ∧
      (t*b+1)*(t*c+1)+t=2*t*n+1
  change ∀ᶠ n in atTop, ok n
  by_contra no
  have bad : ∃ᶠ m in atTop, 0 < m ∧ ¬ ok (m+1) := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n,hn,fail⟩ := frequently_atTop.mp (not_eventually.mp no) (N+2)
    refine ⟨n-1,by omega,by omega,?_⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  let P := fun m : ℕ => 0 < m ∧ ¬ ok (m+1)
  have few (m : ℕ) (h : P m) :
      m.divisors.card ≤ K ∧ (2*m-1).divisors.card ≤ 2*K+3 ∧ (4*m+3).divisors.card ≤ 2*K+3 :=
    ⟨le_of_not_gt fun l => h.2 (via_divisors _ _ h.1 l),
     le_of_not_gt fun l => h.2 (via_pairs _ _ h.1 (.inl l)),
     le_of_not_gt fun l => h.2 (via_pairs _ _ h.1 (.inr l))⟩
  obtain ⟨a,pa,fa,ra⟩ := extract_core P id K bad
    (fun m h => ⟨h.1,(few m h).1⟩)
  obtain ⟨b,pb,fb,rb⟩ := extract_core _ (fun m => 2*m-1) (2*K+3) fa
    (fun m h => ⟨by have := h.1.1; omega,(few m h.1).2.1⟩)
  obtain ⟨c,pc,fc,rc⟩ := extract_core _ (fun m => 4*m+3) (2*K+3) fb
    (fun m h => ⟨by omega,(few m h.1.1).2.2⟩)
  obtain ⟨U,hu⟩ := prime K a b c pa pb pc
  obtain ⟨V,hv⟩ := composite K a b c pa pb pc
  obtain ⟨m,⟨⟨⟨pm,da⟩,db⟩,dc⟩,la,lb,lc,big⟩ :=
    (fc.and_eventually ((ra V).and ((rb V).and ((rc V).and
      (eventually_ge_atTop (U+V+a+b+c+2)))))).exists
  obtain ⟨ma,mb,mc⟩ := few m pm
  have result : ∃ f : Fin K → ℕ × ℕ, Function.Injective f ∧ ∀ i,
      let x := (f i).1
      let t := (f i).2
      0 < x ∧ 0 < t ∧ ∃ y : ℕ, x < y ∧ Odd (x+y) ∧ x+y+t*x*y=2*m+1 := by
    by_cases pr : (m/a).Prime ∧ ((2*m-1)/b).Prime ∧ ((4*m+3)/c).Prime
    · exact hu m (by omega) da db dc ma mb mc pr.1 pr.2.1 pr.2.2
    · exact hv m (by omega) da db dc ma mb mc
        (rough pa da (by omega) (la pm da))
        (rough pb db (by omega) (lb ⟨pm,da⟩ db))
        (rough pc dc (by omega) (lc ⟨⟨pm,da⟩,db⟩ dc)) pr
  obtain ⟨f,inj,good⟩ := result
  apply pm.2
  refine ⟨f,inj,?_⟩
  intro i
  obtain ⟨pos,t,y,lt,o,eq⟩ := good i
  exact ⟨pos,t,y,lt,o,by linear_combination (f i).2 * eq⟩
end OMA.R_oeis_a116473_R1_H2_R1
