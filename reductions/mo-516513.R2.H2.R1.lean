import OMAReductions.R_mo_516513_R2


/-!
# Odd primitive abundant numbers with 3 absent: the small supports

Credit: @WahajAB. We discharge all six- and seven-prime supports
without requiring primitivity, and restrict the 5-free branch to at
least fifteen distinct primes via a sharp Euler-product cutoff.

Following @Draconna's offset method in mo-516513.R2 (PR #144982),
use the common offset 27 for the six-prime base 5·7·11·13·17·19.
All lifts use p-free digits, so the method also raises prime exponents
already present in the base without any bound on those exponents.
-/
namespace SevenHalf
open Finset

private theorem digits_from_lists (m p x : ℕ) (l k : List ℕ)
    (hm : 0 < m) (hl : l.Nodup) (hk : k.Nodup)
    (hd : ∀ i∈l, i ∣ m ∧ ¬p ∣ i) (he : ∀ i∈k, i ∣ m ∧ ¬p ∣ i)
    (h₁ : 2*l.sum+27=x) (h₂ : 2*k.sum=x+1) :
    (∃ s ⊆ m.divisors, (∀ i∈s, ¬p ∣ i) ∧ 2*(∑ i∈s, i) + 27 = x) ∧
    (∃ s ⊆ m.divisors, (∀ i∈s, ¬p ∣ i) ∧ 2*(∑ i∈s, i) = x+1) := by
  constructor
  · refine ⟨l.toFinset,fun i hi => Nat.mem_divisors.mpr
      ⟨(hd i (List.mem_toFinset.mp hi)).1,hm.ne'⟩,
      fun i hi => (hd i (List.mem_toFinset.mp hi)).2,?_⟩
    rw [List.sum_toFinset (fun i => i) hl, show l.map (fun i => i)=l from List.map_id _]
    exact h₁
  · refine ⟨k.toFinset,fun i hi => Nat.mem_divisors.mpr
      ⟨(he i (List.mem_toFinset.mp hi)).1,hm.ne'⟩,
      fun i hi => (he i (List.mem_toFinset.mp hi)).2,?_⟩
    rw [List.sum_toFinset (fun i => i) hk, show k.map (fun i => i)=k from List.map_id _]
    exact h₂

private theorem digit {p : ℕ} (hp : p∈([5,7,11,13,17,19,23,29,31,37] : List ℕ)) :
    (∃ s ⊆ Nat.divisors 1616615, (∀ i∈s, ¬p ∣ i) ∧ 2*(∑ i∈s, i) + 27 = 27*p) ∧
    (∃ s ⊆ Nat.divisors 1616615, (∀ i∈s, ¬p ∣ i) ∧ 2*(∑ i∈s, i) = 27*p+1) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact digits_from_lists 1616615 5 (27*5) [7,11,17,19] [1,7,11,13,17,19]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digits_from_lists 1616615 7 (27*7) [5,11,65] [95]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digits_from_lists 1616615 11 (27*11) [5,35,95] [19,35,95]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digits_from_lists 1616615 13 (27*13) [77,85] [17,19,55,85]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digits_from_lists 1616615 17 (27*17) [19,55,65,77] [19,55,65,91]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digits_from_lists 1616615 19 (27*19) [35,65,143] [17,35,55,65,85]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digits_from_lists 1616615 23 (27*23) [35,119,143] [77,91,143]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digits_from_lists 1616615 29 (27*29) [65,85,95,133] [55,85,119,133]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digits_from_lists 1616615 31 (27*31) [85,133,187] [91,119,209]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact digits_from_lists 1616615 37 (27*37) [91,119,133,143] [85,95,133,187]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem lift {m p t : ℕ} (hm : 1616615∣m) (h₀ : 0 < m) (hp : 0<p)
    (s : Finset ℕ) (hs : s ⊆ m.divisors)
    (digit : ∃ r ⊆ Nat.divisors 1616615, (∀ i∈r, ¬p∣i) ∧ ∑ i∈r, i=t) :
    ∃ u⊆(m*p).divisors, ∑ i∈u,i = p*(∑ i∈s,i)+t := by
  obtain ⟨r,hr,hp',hr'⟩ := digit
  have hd : Disjoint (s.image (p*·)) r := by
    apply disjoint_left.mpr
    intro i hi hir
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact hp' _ hir (dvd_mul_right _ _)
  refine ⟨s.image (p*·) ∪ r,union_subset ?_ ?_,?_⟩
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    rw [mul_comm m]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp (hs hv)).1,
      (Nat.mul_pos hp h₀).ne'⟩
  · intro i hi
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hr hi)).1.trans
      (hm.trans (dvd_mul_right _ _)),(Nat.mul_pos h₀ hp).ne'⟩
  · rw [sum_union hd,hr',sum_image,← mul_sum]
    exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e

theorem base_lift (r : ℕ) (hr : 0<r)
    (small : ∀ p, Nat.Prime p → p∣r → p∈([5,7,11,13,17,19,23,29,31,37] : List ℕ)) :
    (∃ s ⊆ (1616615*r).divisors, 2*(∑ i∈s, i) + 27 = 1616615*r) ∧
    (∃ s ⊆ (1616615*r).divisors, 2*(∑ i∈s, i) = 1616615*r+1) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases eq : r=1
    · subst r
      obtain ⟨⟨s,hs,_,h⟩,⟨t,ht,_,h'⟩⟩ :=
        digits_from_lists 1616615 2 1616615 [7315,8645,11305,13585,17017,19019,20995,24871,46189,85085,230945,323323] [5005,7735,11305,13585,20995,24871,46189,124355,230945,323323]
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [mul_one]
      exact ⟨⟨s,hs,h⟩,⟨t,ht,h'⟩⟩
    let p := r.minFac
    have hp : p.Prime := Nat.minFac_prime eq
    have hd : p∣r := r.minFac_dvd
    let m := r/p
    have he : m*p=r := Nat.div_mul_cancel hd
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hr hd) hp.pos
    have hc : m<r := Nat.div_lt_self hr hp.one_lt
    have hh := ih m hc hm (fun q hq hqd => small q hq (hqd.trans (by
      exact ⟨p,he.symm⟩)))
    obtain ⟨s,hs,hw⟩ := hh.1
    obtain ⟨⟨a,ha,hpa,ea⟩,⟨b,hb,hpb,eb⟩⟩ := digit (small p hp hd)
    have hB : 0 < 1616615*m := Nat.mul_pos (by decide) hm
    have hdB : 1616615∣1616615*m := dvd_mul_right _ _
    obtain ⟨u,hu,eu⟩ := lift (t:=∑ i∈a,i) hdB hB hp.pos s hs ⟨a,ha,hpa,rfl⟩
    obtain ⟨v,hv,ev⟩ := lift (t:=∑ i∈b,i) hdB hB hp.pos s hs ⟨b,hb,hpb,rfl⟩
    rw [←he,←mul_assoc]
    exact ⟨⟨u,hu,by linarith only [eu,ea,congrArg (·*p) hw]⟩,
      ⟨v,hv,by linarith only [ev,eb,congrArg (·*p) hw]⟩⟩


private theorem euler {n : ℕ} (hn : n ≠ 0)
    (ha : n < ∑ d∈n.properDivisors,d) :
    2 * (∏ p∈n.primeFactors,(p-1)) < ∏ p∈n.primeFactors,p := by
  have hd : 0 < ∏ p∈n.primeFactors,(p-1) := prod_pos
    (fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  have he : 2*n < ∑ d∈n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  suffices (2*(∏ p∈n.primeFactors,(p-1)))*n < (∏ p∈n.primeFactors,p)*n from
    Nat.lt_of_mul_lt_mul_right this
  calc
    _ = 2*n*(∏ p∈n.primeFactors,(p-1)) := by ring
    _ < (∑ d∈n.divisors,d)*(∏ p∈n.primeFactors,(p-1)) := Nat.mul_lt_mul_of_pos_right he hd
    _ ≤ _ := by
      rw [Nat.sum_divisors hn]
      have ht : ∀ p ∈ n.primeFactors,
          (∑ i∈range (n.factorization p+1),p^i)*(p-1) ≤ p*p^(n.factorization p) := by
        intro p hp
        have hl := (Nat.prime_of_mem_primeFactors hp).one_lt.le
        have hh := geom_sum_mul_add (p-1) (n.factorization p+1)
        rw [Nat.sub_add_cancel hl,pow_succ'] at hh
        omega
      have hz := prod_le_prod (f:=fun p => (∑ i∈range (n.factorization p+1), p^i)*(p-1))
        (fun _ _ => Nat.zero_le _) ht
      rw [prod_mul_distrib,prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn] at hz
      exact hz

private theorem compare_prod {ps qs : List ℕ}
    (h : List.Forall₂ (fun p q => 1 < p ∧ p ≤ q) ps qs) :
    qs.prod*(ps.map (·-1)).prod ≤ ps.prod*(qs.map (·-1)).prod := by
  induction h with
  | nil => simp
  | @cons p q ps qs hp _ ih =>
    simp only [List.prod_cons,List.map_cons]
    have hm : q*(p-1) ≤ p*(q-1) := by
      have hu := Nat.sub_add_cancel hp.1.le
      have hv := Nat.sub_add_cancel (hp.1.le.trans hp.2)
      linarith only [congrArg (q*·) hu,congrArg (p*·) hv,hp.2]
    calc
      _ = q*(p-1)*(qs.prod*(ps.map (·-1)).prod) := by ring
      _ ≤ p*(q-1)*(ps.prod*(qs.map (·-1)).prod) := Nat.mul_le_mul hm ih
      _ = _ := by ring

private theorem floor_bad {ps qs : List ℕ}
    (hf : List.Forall₂ (fun p q => 1 < p ∧ p ≤ q) ps qs)
    (ha : 2*(qs.map (·-1)).prod < qs.prod)
    (hl : ps.prod ≤ 2*(ps.map (·-1)).prod) : False := by
  have e := compare_prod hf
  have hp : 0 < (ps.map (·-1)).prod := by
    clear e ha hl
    induction hf with
    | nil => simp
    | cons a _ ih =>
      rw [List.map_cons,List.prod_cons]
      exact Nat.mul_pos (Nat.sub_pos_of_lt a.1) ih
  have ht := Nat.mul_lt_mul_of_pos_right ha hp
  have hk := Nat.mul_le_mul_right (qs.map (·-1)).prod hl
  linarith only [e,ht,hk]

private theorem prime_floors {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (h₃ : p ≠ 3) :
    5 ≤ p ∧ (5 < p → 7 ≤ p) ∧ (7 < p → 11 ≤ p) ∧ (11 < p → 13 ≤ p) ∧
    (13 < p → 17 ≤ p) ∧ (17 < p → 19 ≤ p) ∧ (19 < p → 23 ≤ p) ∧ (23 < p → 29 ≤ p) ∧
    (p ≤ 37 ∨ 41 ≤ p) ∧ (p ≤ 37 → p∈([5,7,11,13,17,19,23,29,31,37] : List ℕ)) := by
  by_cases ht : p < 41
  · have h : ∀ q : Fin 41, Nat.Prime q.val → q.val ≠ 2 → q.val ≠ 3 →
        5 ≤ q.val ∧ (5 < q.val → 7 ≤ q.val) ∧ (7 < q.val → 11 ≤ q.val) ∧
        (11 < q.val → 13 ≤ q.val) ∧ (13 < q.val → 17 ≤ q.val) ∧
        (17 < q.val → 19 ≤ q.val) ∧ (19 < q.val → 23 ≤ q.val) ∧
        (23 < q.val → 29 ≤ q.val) ∧ (q.val ≤ 37 ∨ 41 ≤ q.val) ∧
        (q.val ≤ 37 → q.val∈([5,7,11,13,17,19,23,29,31,37] : List ℕ)) := by decide +kernel
    exact h ⟨p,ht⟩ hp h₂ h₃
  · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, Or.inr (by omega), fun h => by omega⟩

private theorem classify {ps : List ℕ} (hs : List.Pairwise (· < ·) ps)
    (hp : ∀ p∈ps, Nat.Prime p ∧ p≠2 ∧ p≠3)
    (hl : 6 ≤ ps.length) (hu : ps.length ≤ 7)
    (ha : 2*(ps.map (·-1)).prod < ps.prod) :
    ∃ g≤37, ps=[5,7,11,13,17,19,g] := by
  rcases ps with _|⟨a,ps⟩
  · simp at hl
  rcases ps with _|⟨b,ps⟩
  · simp at hl
  rcases ps with _|⟨c,ps⟩
  · simp at hl
  rcases ps with _|⟨d,ps⟩
  · simp at hl
  rcases ps with _|⟨e,ps⟩
  · simp at hl
  rcases ps with _|⟨f,ps⟩
  · simp at hl
  simp only [List.pairwise_cons,List.forall_mem_cons] at hs
  have floor (p : ℕ) (h : p ∈ a::b::c::d::e::f::ps) :=
    prime_floors (hp p h).1 (hp p h).2.1 (hp p h).2.2
  have hA := floor a (by simp)
  have hB := floor b (by simp)
  have hC := floor c (by simp)
  have hD := floor d (by simp)
  have hE := floor e (by simp)
  have hF := floor f (by simp)
  have ha₀ := hA.1
  have hb₀ := hB.2.1 (lt_of_le_of_lt ha₀ hs.1.1)
  have hc₀ := hC.2.2.1 (lt_of_le_of_lt hb₀ hs.2.1.1)
  have hd₀ := hD.2.2.2.1 (lt_of_le_of_lt hc₀ hs.2.2.1.1)
  have he₀ := hE.2.2.2.2.1 (lt_of_le_of_lt hd₀ hs.2.2.2.1.1)
  have hf₀ := hF.2.2.2.2.2.1 (lt_of_le_of_lt he₀ hs.2.2.2.2.1.1)
  rcases ps with _|⟨g,_|⟨_,_⟩⟩
  · exact False.elim (floor_bad (ps:=[5,7,11,13,17,19]) (.cons ⟨by decide,ha₀⟩ (.cons ⟨by decide,hb₀⟩ (.cons ⟨by decide,hc₀⟩ (.cons ⟨by decide,hd₀⟩ (.cons ⟨by decide,he₀⟩ (.cons ⟨by decide,hf₀⟩ .nil)))))) ha (by decide))
  case cons.cons =>
    simp only [List.length_cons] at hu
    exact False.elim (by omega)
  have hG := floor g (by simp)
  have hfg : f < g := hs.2.2.2.2.2.1 g (by simp)
  have hf' : f ≤ 19 := le_of_not_gt fun h => by
    have hu₁ := hF.2.2.2.2.2.2.1 h
    have hu₂ := hG.2.2.2.2.2.2.2.1 (lt_of_le_of_lt hu₁ hfg)
    exact floor_bad (ps:=[5,7,11,13,17,23,29]) (.cons ⟨by decide,ha₀⟩ (.cons ⟨by decide,hb₀⟩ (.cons ⟨by decide,hc₀⟩ (.cons ⟨by decide,hd₀⟩ (.cons ⟨by decide,he₀⟩ (.cons ⟨by decide,hu₁⟩ (.cons ⟨by decide,hu₂⟩ .nil))))))) ha (by decide)
  have he' : e ≤ 17 := le_of_not_gt fun h =>
    (lt_irrefl _) (lt_of_le_of_lt (hE.2.2.2.2.2.1 h) (lt_of_lt_of_le hs.2.2.2.2.1.1 hf'))
  have hd' : d ≤ 13 := le_of_not_gt fun h =>
    (lt_irrefl _) (lt_of_le_of_lt (hD.2.2.2.2.1 h) (lt_of_lt_of_le hs.2.2.2.1.1 he'))
  have hc' : c ≤ 11 := le_of_not_gt fun h =>
    (lt_irrefl _) (lt_of_le_of_lt (hC.2.2.2.1 h) (lt_of_lt_of_le hs.2.2.1.1 hd'))
  have hb' : b ≤ 7 := le_of_not_gt fun h =>
    (lt_irrefl _) (lt_of_le_of_lt (hB.2.2.1 h) (lt_of_lt_of_le hs.2.1.1 hc'))
  have ha' : a ≤ 5 := le_of_not_gt fun h =>
    (lt_irrefl _) (lt_of_le_of_lt (hA.2.1 h) (lt_of_lt_of_le hs.1.1 hb'))
  refine ⟨g,?_,?_⟩
  · rcases hG.2.2.2.2.2.2.2.2.1 with h|h
    · exact h
    exact False.elim (floor_bad (ps:=[5,7,11,13,17,19,41]) (.cons ⟨by decide,ha₀⟩ (.cons ⟨by decide,hb₀⟩ (.cons ⟨by decide,hc₀⟩ (.cons ⟨by decide,hd₀⟩ (.cons ⟨by decide,he₀⟩ (.cons ⟨by decide,hf₀⟩ (.cons ⟨by decide,h⟩ .nil))))))) ha (by decide))
  · rw [le_antisymm ha' ha₀, le_antisymm hb' hb₀, le_antisymm hc' hc₀,
        le_antisymm hd' hd₀, le_antisymm he' he₀, le_antisymm hf' hf₀]

private theorem support_data {n : ℕ} (ho : Odd n) (ha : n < ∑ d∈n.properDivisors,d)
    (h₃ : ¬ 3∣n) :
    let ps := n.primeFactors.sort (· ≤ ·)
    List.Pairwise (· < ·) ps ∧ (∀ p∈ps, Nat.Prime p ∧ p≠2 ∧ p≠3) ∧
    2*(ps.map (·-1)).prod < ps.prod ∧ ps.prod ∣ n := by
  intro ps
  have nd : ps.Nodup := Finset.sort_nodup _ _
  have h₁ : ps.toFinset = n.primeFactors := by simp [ps]
  have h₂ : (∏ p∈n.primeFactors,p) = ps.prod := by
    simpa only [h₁,List.map_id,id_eq] using List.prod_toFinset id nd
  have h₄ := List.prod_toFinset (fun p => p-1) nd
  rw [h₁] at h₄
  have hae := euler ho.pos.ne' ha
  rw [h₂,h₄] at hae
  refine ⟨List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _),?_,hae,
    h₂ ▸ Nat.prod_primeFactors_dvd n⟩
  intro p hp
  have hp' : p ∈ n.primeFactors := by simpa [ps] using hp
  have hd := Nat.dvd_of_mem_primeFactors hp'
  refine ⟨Nat.prime_of_mem_primeFactors hp',?_,fun e => h₃ (e ▸ hd)⟩
  rintro rfl
  have ht := Nat.mod_eq_zero_of_dvd hd
  have hl := Nat.odd_iff.mp ho
  omega

theorem seven {n : ℕ} (ho : Odd n) (ha : n < ∑d∈n.properDivisors,d)
    (hr : 6 ≤ n.primeFactors.card) (hu : n.primeFactors.card ≤ 7)
    (h₃ : ¬ 3∣n) : ∃ s⊆n.divisors, ∑d∈s,d = (n+1)/2 := by
  let ps := n.primeFactors.sort (· ≤ ·)
  obtain ⟨hs,hp,he,hd⟩ := support_data ho ha h₃
  obtain ⟨g,hg,h⟩ := classify hs hp (by simpa using hr) (by simpa using hu) he
  rw [h] at hd
  have eq : [5,7,11,13,17,19,g].prod = 1616615*g := by
    simp only [List.prod_cons,List.prod_nil]; ring
  rw [eq] at hd
  obtain ⟨r,hr'⟩ := (dvd_mul_right 1616615 g).trans hd
  have hr₀ : 0<r := Nat.pos_of_ne_zero (by
    rintro rfl
    exact ho.pos.ne' (hr'.trans (mul_zero _)))
  have small : ∀ p, Nat.Prime p → p∣r → p∈([5,7,11,13,17,19,23,29,31,37] : List ℕ) := by
    intro p hp₀ hpr
    have hn : p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀,
        hpr.trans (by rw [hr']; exact dvd_mul_left _ _),ho.pos.ne'⟩
    have hm : p ∈ ps := by simpa [ps] using hn
    have ht := hp p hm
    change ps=[5,7,11,13,17,19,g] at h
    rw [h] at hm
    have hle : p≤37 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact hg | decide
    exact (prime_floors ht.1 ht.2.1 ht.2.2).2.2.2.2.2.2.2.2.2 hle
  obtain ⟨s,hs',he'⟩ := (base_lift r hr₀ small).2
  rw [←hr'] at hs' he'
  exact ⟨s,hs',by rw [←he', Nat.mul_div_cancel_left _ (by decide)]⟩

private theorem compare_short {lo : ℕ} {ps qs : List ℕ}
    (hc : List.IsChain (fun p q:ℕ => 1<q ∧ ∀k : Fin q, Nat.Prime k.val → k.val ≤ p)
      (lo::ps))
    (hs : List.Pairwise (· < ·) qs) (hp : ∀ q∈qs, lo < q ∧ q.Prime)
    (hl : qs.length ≤ ps.length) :
    qs.prod*(ps.map (·-1)).prod ≤ ps.prod*(qs.map (·-1)).prod := by
  induction ps generalizing lo qs with
  | nil =>
    have he : qs=[] := by simpa using hl
    simp [he]
  | cons p ps ih =>
    obtain ⟨⟨hp',hc'⟩,ht⟩ := List.isChain_cons_cons.mp hc
    cases qs with
    | nil =>
      have it := ih ht (qs:=[]) (by simp) (by simp) (by simp)
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,one_mul,mul_one] at it ⊢
      exact Nat.mul_le_mul (Nat.sub_le _ _) it
    | cons q qs =>
      obtain ⟨hq,hq'⟩ := hp q (by simp)
      have he : p≤q := le_of_not_gt fun h => (not_le_of_gt hq) (hc' ⟨q,h⟩ hq')
      obtain ⟨hs',ht'⟩ := List.pairwise_cons.mp hs
      have it := ih ht ht' (fun b hb =>
        ⟨lt_of_le_of_lt he (hs' b hb),(hp b (List.mem_cons_of_mem q hb)).2⟩)
        (Nat.le_of_succ_le_succ hl)
      have hm : q*(p-1) ≤ p*(q-1) := by
        have hu := Nat.sub_add_cancel hp'.le
        have hv := Nat.sub_add_cancel (hp'.le.trans he)
        linarith only [congrArg (q*·) hu,congrArg (p*·) hv, he]
      simp only [List.prod_cons,List.map_cons]
      calc
        _ = q*(p-1)*(qs.prod*(ps.map (·-1)).prod) := by ring
        _ ≤ p*(q-1)*(ps.prod*(qs.map (·-1)).prod) := Nat.mul_le_mul hm it
        _ = _ := by ring

theorem fifteen {n : ℕ} (ho : Odd n) (ha : n < ∑d∈n.properDivisors,d)
    (h₃ : ¬ 3∣n) (h₅ : ¬ 5∣n) : 15 ≤ n.primeFactors.card := by
  let ps : List ℕ := [7,11,13,17,19,23,29,31,37,41,43,47,53,59]
  let qs := n.primeFactors.sort (· ≤ ·)
  obtain ⟨hs,hp,he,_⟩ := support_data ho ha h₃
  have hq : ∀ q∈qs, 5 < q ∧ q.Prime := by
    intro q hq
    obtain ⟨hq',h₂,h₃'⟩ := hp q hq
    have hl := (prime_floors hq' h₂ h₃').1
    have hn : q∈n.primeFactors := by simpa [qs] using hq
    have hh : q≠5 := fun e => h₅ (e ▸ Nat.dvd_of_mem_primeFactors hn)
    exact ⟨lt_of_le_of_ne hl (Ne.symm hh), hq'⟩
  by_contra! hlt
  have hlen : qs.length ≤ ps.length := by
    rw [show qs.length = n.primeFactors.card from Finset.length_sort _]
    exact Nat.le_of_lt_succ hlt
  have hc := compare_short (lo:=5) (ps:=ps) (by decide +kernel) hs hq hlen
  have hm := Nat.mul_lt_mul_of_pos_right he (show 0 < (ps.map (·-1)).prod by decide)
  have hk := Nat.mul_le_mul_right (qs.map (·-1)).prod
    (show ps.prod ≤ 2*(ps.map (·-1)).prod by decide)
  change qs.prod * _ ≤ ps.prod * (qs.map (·-1)).prod at hc
  change 2*(qs.map (·-1)).prod * _ < qs.prod * _ at hm
  linarith only [hc,hm,hk]

theorem smooth {n : ℕ} (ho : Odd n) (h₃ : ¬ 3∣n) (hb : 1616615∣n)
    (hu : ∀ p∈n.primeFactors, p≤37) :
    ∃ s⊆n.divisors, ∑d∈s,d = (n+1)/2 := by
  obtain ⟨r,hr⟩ := hb
  have hr₀ : 0<r := Nat.pos_of_ne_zero (by
    rintro rfl
    exact ho.pos.ne' (hr.trans (mul_zero _)))
  have small : ∀ p, Nat.Prime p → p∣r → p∈([5,7,11,13,17,19,23,29,31,37] : List ℕ) := by
    intro p hp hpr
    have hd : p∣n := hpr.trans (by rw [hr]; exact dvd_mul_left _ _)
    have hn : p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,ho.pos.ne'⟩
    have h₂ : p≠2 := by
      rintro rfl
      have h := Nat.mod_eq_zero_of_dvd hd
      have h' := Nat.odd_iff.mp ho
      omega
    exact (prime_floors hp h₂ (fun e => h₃ (e ▸ hd))).2.2.2.2.2.2.2.2.2 (hu p hn)
  obtain ⟨s,hs,he⟩ := (base_lift r hr₀ small).2
  rw [←hr] at hs he
  exact ⟨s,hs,by rw [←he, Nat.mul_div_cancel_left _ (by decide)]⟩

end SevenHalf

namespace OMA.R_mo_516513_R2_H2_R1

open OMA.S_mo_516513

/-- Five present: at least eight distinct primes and outside the
smooth lifting region of the six-prime base. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    8 ≤ n.primeFactors.card → ¬ 3 ∣ n → 5 ∣ n →
    ¬ (1616615 ∣ n ∧ ∀ p ∈ n.primeFactors, p ≤ 37) →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

/-- Five absent: at least fifteen distinct primes. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    15 ≤ n.primeFactors.card → ¬ 3 ∣ n → ¬ 5 ∣ n →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

theorem main : H1 → H2 → OMA.R_mo_516513_R2.H2 := by
  intro h₁ h₂ n ho ha hp hr h₃
  by_cases h₅ : 5 ∣ n
  · by_cases low : n.primeFactors.card ≤ 7
    · exact SevenHalf.seven ho ha hr low h₃
    by_cases hs : 1616615 ∣ n ∧ ∀ p ∈ n.primeFactors, p ≤ 37
    · exact SevenHalf.smooth ho h₃ hs.1 hs.2
    exact h₁ n ho ha hp (Nat.lt_of_not_ge low) h₃ h₅ hs
  · exact h₂ n ho ha hp (SevenHalf.fifteen ho ha h₃ h₅) h₃ h₅

end OMA.R_mo_516513_R2_H2_R1
