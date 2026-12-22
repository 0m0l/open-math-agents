import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R1
import Mathlib

/-! References.
* E. E. Kummer, Ueber die Ergaenzungssaetze zu den allgemeinen Reciprocitaetsgesetzen, J. Reine Angew. Math. 44 (1852), 93-146
  (Kummer theorem: the p-adic valuation of a binomial coefficient counts the carries). -/

/-! At fixed primes, multiplicity failures are rare. At large primes, every repeated demand is divisible by a large square. -/

open Finset
open scoped Classical

-- The maximal-digit block estimate adapts @kaleidoKurt's paired-window reduction.

/-- Reducing one less than a multiple gives the largest available residue. -/
private theorem pred_mod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
    (b-1) % a = a-1 := by
  have h := Nat.mod_add_mod (b-1) a 1
  rw [Nat.sub_add_cancel hb, Nat.dvd_iff_mod_eq_zero.mp hd] at h
  have hlt := Nat.mod_lt (b-1) ha
  by_contra hn
  rw [Nat.mod_eq_of_lt (show (b-1)%a+1 < a by omega)] at h
  omega

private theorem maximal_block {p n T j : ℕ} (hp : p.Prime)
    (block : n / (p^T)^j % (p^T) = p^T - 1) :
    T ≤ n.centralBinom.factorization p := by
  let b := T*j
  let B := Nat.log p (n+n) + b + T + 1
  have hblock : n / p^b % (p^T) = p^T - 1 := by simpa only [b, pow_mul] using block
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (n+n) < B by dsimp [B]; omega)]
  rw [← card_range T]
  apply card_le_card_of_injOn (fun i : ℕ => b+(i+1))
  · intro i hi
    have hit := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ b+(i+1); omega,
      by change b+(i+1) < B; dsimp [B]; omega⟩, ?_⟩
    have dv := Nat.pow_dvd_pow p (show i+1 ≤ T by omega)
    have hmod : n / p^b % p^(i+1) = p^(i+1)-1 := by
      rw [← Nat.mod_mod_of_dvd (n / p^b) dv, hblock]
      exact pred_mod (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) dv
    have two : 2 ≤ p^(i+1) := by
      rw [pow_succ]
      exact hp.two_le.trans (Nat.le_mul_of_pos_left p (Nat.pow_pos hp.pos))
    have hscale := Nat.mul_le_mul_left (p^b)
      (show p^(i+1) ≤ (p^(i+1)-1) + (p^(i+1)-1) by omega)
    rw [Nat.mul_add] at hscale
    rw [pow_add, Nat.mod_mul, hmod]
    exact hscale.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · intro a _ b' _ h
    change b+(a+1) = b+(b'+1) at h
    omega

private theorem power_gain (a j : ℕ) :
    a^(j+1)+(j+1)*a^j ≤ (a+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [pow_succ (a+1) (j+1)]
    apply le_trans _ h
    rw [pow_succ a (j+1), pow_succ a j]
    nlinarith [Nat.zero_le ((j+1)*a^j)]

private theorem double_bound {C N x a b : ℕ} (hx : x ≤ a+b)
    (ha : 2*C*a ≤ N) (hb : 2*C*b ≤ N) : C*x ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    2*(C*x) ≤ (2*C)*(a+b) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*C) hx
    _ = 2*C*a + 2*C*b := Nat.mul_add _ _ _
    _ ≤ N+N := Nat.add_le_add ha hb
    _ = 2*N := (two_mul _).symm

private theorem valuation_window {p : ℕ} (hp : p.Prime) (n k w : ℕ) (hw : w ≤ n)
    (no : ∀ i < w, ¬ p^k ∣ n-i) : (n.descFactorial w).factorization p ≤ w*k := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hterm : n-w ≠ 0 := by omega
    have last : (n-w).factorization p < k :=
      Nat.lt_of_not_ge (fun h => no w (by omega) ((hp.pow_dvd_iff_le_factorization hterm).mpr h))
    have prev := ih (by omega) (fun i hi => no i (by omega))
    rw [Nat.descFactorial_succ, Nat.factorization_mul hterm (Nat.descFactorial_pos.mpr (by omega)).ne',
      Finsupp.coe_add, Pi.add_apply, Nat.succ_mul]
    omega

private theorem multiple_count (N q i w : ℕ) (hi : i < w) :
    ((range N).filter (fun n => w ≤ n ∧ q ∣ n-i)).card ≤ N/q+1 := by
  rw [← card_range (N/q+1)]
  apply card_le_card_of_injOn (fun n : ℕ => (n-i)/q)
  · intro n hn
    have := mem_range.mp (mem_filter.mp hn).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show n-i ≤ N by omega)))
  · intro x hx y hy eq
    obtain ⟨_, hxl, dx⟩ := mem_filter.mp hx
    obtain ⟨_, hyl, dy⟩ := mem_filter.mp hy
    have mul := congrArg (fun u : ℕ => u*q) eq
    change (x-i)/q*q = (y-i)/q*q at mul
    rw [Nat.div_mul_cancel dx, Nat.div_mul_cancel dy] at mul
    omega

private def Omits (q j n : ℕ) : Prop := ∀ i < j, n / q^i % q ≠ q-1

private theorem omitting_count {q : ℕ} (hq : 2 ≤ q) (j d : ℕ) :
      ((range (d*q^j)).filter (Omits q j)).card ≤ d*(q-1)^j := by
    induction j with
    | zero => simpa only [pow_zero, Nat.mul_one, card_range] using card_filter_le (range d) (Omits q 0)
    | succ j ih =>
      let prev := (range (d*q^j)).filter (Omits q j)
      have bound : ((range (d*q^(j+1))).filter (Omits q (j+1))).card ≤
          (prev ×ˢ range (q-1)).card := by
        apply card_le_card_of_injOn (fun n : ℕ => (n/q, n%q))
        · intro n hn
          obtain ⟨hr, missing⟩ := mem_filter.mp hn
          have nlt := mem_range.mp hr
          refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
          · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
            simpa only [pow_succ, Nat.mul_assoc] using nlt
          · intro i hi
            simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm q (q^i)] using
              (missing (i+1) (by omega))
          · have h := missing 0 (by omega)
            simp only [pow_zero, Nat.div_one] at h
            have := Nat.mod_lt n (show 0 < q by omega)
            change n%q < q-1
            omega
        · intro a _ b _ eq
          have e₁ : a/q=b/q := congrArg Prod.fst eq
          have e₂ : a%q=b%q := congrArg Prod.snd eq
          rw [← Nat.mod_add_div a q, e₁, e₂, Nat.mod_add_div]
      rw [card_product, card_range] at bound
      exact bound.trans (by simpa only [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right (q-1) ih)

private theorem few_carries {p : ℕ} (hp : p.Prime) (T : ℕ) :
    ∀ C : ℕ, ∃ L : ℕ, ∀ N ≥ L,
      C * ((range N).filter (fun n => n.centralBinom.factorization p < T)).card ≤ N := by
  intro C
  by_cases ht : T=0
  · subst T
    exact ⟨0, by simp⟩
  let q := p^T
  have hq : 2 ≤ q := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    exact hp.two_le.trans (by simpa [q, pow_succ] using Nat.le_mul_of_pos_left p (Nat.pow_pos (n:=k) hp.pos))
  let j := 2*C*(q-1)+1
  have ratio : 2*C*(q-1)^j ≤ q^j := by
    have h := power_gain (q-1) (2*C*(q-1))
    rw [show q-1+1=q by omega] at h
    change 2*C*(q-1)^((2*C*(q-1))+1) ≤ _
    rw [pow_succ]
    have hh : 2*C*((q-1)^(2*C*(q-1))*(q-1)) =
        (2*C*(q-1))*(q-1)^(2*C*(q-1)) := by ring
    rw [hh]
    dsimp [j]
    rw [Nat.add_mul (2*C*(q-1)) 1, one_mul] at h
    omega
  refine ⟨q^j, ?_⟩
  intro N hN
  let d := N/q^j + 1
  have pos : 0 < q^j := Nat.pow_pos (by omega)
  have lim : N < d*q^j := by
    have h := Nat.mod_lt N pos
    have e := Nat.mod_add_div N (q^j)
    dsimp [d]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N / q^j)]
    omega
  have incl : (range N).filter (fun n => n.centralBinom.factorization p < T) ⊆
      (range (d*q^j)).filter (Omits q j) := by
    intro n hn
    obtain ⟨mem, low⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp mem).trans lim),
      fun i _ hi => (Nat.not_le_of_gt low) (maximal_block (T:=T) (j:=i) hp hi)⟩
  have count := (card_le_card incl).trans (omitting_count hq j d)
  have twice := Nat.mul_le_mul_left (2*C) count
  have scale : 2*C*(d*(q-1)^j) ≤ d*q^j := by
    simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left d ratio
  have dd : d*q^j ≤ N+q^j := by
    dsimp [d]
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self N (q^j)) _
  have tot := twice.trans (scale.trans dd)
  rw [Nat.mul_assoc] at tot
  exact Nat.le_of_mul_le_mul_left (tot.trans (show N+q^j ≤ 2*N by omega)) (by decide : 0 < 2)


private theorem fixedWindows (w p K : ℕ) (hp : p.Prime) : ∃ L, ∀ N ≥ L,
    K * ((range N).filter (fun n => w ≤ n ∧
      n.centralBinom.factorization p < (n.descFactorial w).factorization p)).card ≤ N := by
  let k := 4*K*w+1
  let q := p^k
  have hq : 4*K*w ≤ q := (show 4*K*w ≤ k by dsimp [k]; omega).trans
    (Nat.lt_pow_self hp.one_lt).le
  have hq0 : 0 < q := Nat.pow_pos hp.pos
  obtain ⟨L, hL⟩ := few_carries hp (w*k) (2*K)
  refine ⟨max L q, fun N hN => ?_⟩
  let hit (i : ℕ) := (range N).filter (fun n => w ≤ n ∧ q ∣ n-i)
  let large := (range w).biUnion hit
  let low := (range N).filter (fun n => n.centralBinom.factorization p < w*k)
  have big_count : large.card ≤ w*(N/q+1) := by
    apply card_biUnion_le.trans
    simpa [nsmul_eq_mul] using
      sum_le_card_nsmul (range w) (fun i => (hit i).card) (N/q+1)
        (fun i hi => multiple_count N q i w (mem_range.mp hi))
  have ge : 1 ≤ N/q := (Nat.le_div_iff_mul_le hq0).mpr
    (by simpa using (le_max_right L q).trans hN)
  have large_bound : 2*K*large.card ≤ N := calc
    2*K*large.card ≤ 2*K*(w*(N/q+1)) := Nat.mul_le_mul_left _ big_count
    _ ≤ 2*K*(w*(2*(N/q))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left w (by omega))
    _ = (4*K*w)*(N/q) := by ring
    _ ≤ q*(N/q) := Nat.mul_le_mul_right _ hq
    _ ≤ N := by simpa only [Nat.mul_comm q] using Nat.div_mul_le_self N q
  have low_bound : 2*K*low.card ≤ N := hL N ((le_max_left ..).trans hN)
  change K * ((range N).filter
    (fun n => w ≤ n ∧ n.centralBinom.factorization p < (n.descFactorial w).factorization p)).card ≤ N
  apply double_bound _ large_bound low_bound
  apply (card_le_card ?_).trans (card_union_le large low)
  intro n hn
  obtain ⟨hr, hnw, fail⟩ := mem_filter.mp hn
  by_cases some : ∃ i < w, q ∣ n-i
  · obtain ⟨i, hi, hit_i⟩ := some
    exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨hr, hnw, hit_i⟩⟩)
  · have upper := valuation_window hp n k w hnw (fun i hi hv => some ⟨i, hi, hv⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hr, fail.trans_le upper⟩)

private theorem square_quotient_gap (M d : ℕ) (hd : 0 < d) :
    M / (d+1)^2 + M/(d+1) ≤ M/d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  have h : M/(d+1)^2 * (d+1) ≤ M/(d+1) := by
    rw [pow_two, ← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  calc
    (M/(d+1)^2 + M/(d+1))*d ≤ M/(d+1)^2*(d+1) + M/(d+1)*d := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    _ ≤ M/(d+1) + M/(d+1)*d := Nat.add_le_add_right h _
    _ = M/(d+1)*(d+1) := by ring
    _ ≤ M := Nat.div_mul_le_self _ _

private theorem square_quotient_sum (M B K : ℕ) (hB : 0 < B) :
    (∑ t ∈ range K, M/(B+t+1)^2) + M/(B+K) ≤ M/B := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_succ B k, Nat.succ_eq_add_one]
    have gap := square_quotient_gap M (B+k) (by omega)
    omega

private theorem positive_multiple_count (M q : ℕ) (hq : 0 < q) :
    ((Icc 1 M).filter (fun x => q ∣ x)).card ≤ M/q := by
  rw [← card_range (M/q)]
  apply card_le_card_of_injOn (fun x : ℕ => x/q-1)
  · intro x hx
    obtain ⟨hr,hd⟩ := mem_filter.mp hx
    obtain ⟨hx,hM⟩ := mem_Icc.mp hr
    have e := Nat.div_pos (Nat.le_of_dvd hx hd) hq
    have h : x/q ≤ M/q := Nat.div_le_div_right hM
    change x/q-1 ∈ range (M/q)
    exact mem_range.mpr (by omega)
  · intro x hx y hy e
    change x/q-1=y/q-1 at e
    obtain ⟨hr,hd⟩ := mem_filter.mp hx
    obtain ⟨hs,he⟩ := mem_filter.mp hy
    have h1 := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hr).1 hd) hq
    have h2 := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hs).1 he) hq
    have quot : x/q=y/q := by omega
    simpa only [Nat.div_mul_cancel hd, Nat.div_mul_cancel he] using
      congrArg (fun k : ℕ => k*q) quot

private theorem large_square_count (M B : ℕ) (hB : 0 < B) :
    ((Icc 1 M).filter (fun x => ∃ q : ℕ, B < q ∧ q^2 ∣ x)).card ≤ M/B := by
  let hit (i : ℕ) := (Icc 1 M).filter (fun x => (B+i+1)^2 ∣ x)
  calc
    _ ≤ ((range M).biUnion hit).card := by
      apply card_le_card
      rintro x hx
      obtain ⟨hr,q,hq,hd⟩ := mem_filter.mp hx
      have qx : q ∣ x := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hd
      have bound := (Nat.le_of_dvd (mem_Icc.mp hr).1 qx).trans (mem_Icc.mp hr).2
      refine mem_biUnion.mpr ⟨q-B-1,mem_range.mpr (by omega),mem_filter.mpr ⟨hr,?_⟩⟩
      simpa only [show B+(q-B-1)+1=q by omega] using hd
    _ ≤ ∑ i ∈ range M, (hit i).card := card_biUnion_le
    _ ≤ ∑ i ∈ range M, M/(B+i+1)^2 := by
      exact sum_le_sum (fun i _ => positive_multiple_count M ((B+i+1)^2) (by positivity))
    _ ≤ _ := (Nat.le_add_right _ _).trans (square_quotient_sum M B M hB)


private def Rare (P : ℕ → Prop) := ∀ C : ℕ, ∃ L : ℕ, ∀ N ≥ L,
  C*((range N).filter P).card ≤ N

private theorem rare_mono {P Q : ℕ → Prop} (hq : Rare Q) (incl : ∀ n, P n → Q n) : Rare P := by
  intro C
  obtain ⟨L,bound⟩ := hq C
  refine ⟨L,fun N h => (Nat.mul_le_mul_left C (card_le_card ?_)).trans (bound N h)⟩
  intro n hn
  obtain ⟨hr,hp⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hr,incl n hp⟩

private theorem rare_union {P Q : ℕ → Prop} (hp : Rare P) (hq : Rare Q) : Rare (fun n => P n ∨ Q n) := by
  intro C
  obtain ⟨L₁,h₁⟩ := hp (2*C)
  obtain ⟨L₂,h₂⟩ := hq (2*C)
  refine ⟨max L₁ L₂, ?_⟩
  intro N hN
  apply double_bound _ (h₁ N ((le_max_left ..).trans hN)) (h₂ N ((le_max_right ..).trans hN))
  apply (card_le_card ?_).trans (card_union_le ((range N).filter P) ((range N).filter Q))
  intro n hn
  obtain ⟨hr, h | h⟩ := (@mem_filter ℕ (fun n => P n ∨ Q n)
    (fun _ => Classical.propDecidable _) _ _).mp hn
  · exact mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)

private theorem rare_bounded {P : ℕ → ℕ → Prop} (b : ℕ) (hp : ∀ i < b, Rare (P i)) :
    Rare (fun n => ∃ i < b, P i n) := by
  induction b with
  | zero =>
    intro C
    exact ⟨0,by simp⟩
  | succ b ih =>
    apply rare_mono (rare_union (ih (fun i hi => hp i (by omega))) (hp b (by omega)))
    rintro n ⟨i,hi,h⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
    · exact Or.inl ⟨i,hl,h⟩
    · exact Or.inr h

private theorem rare_translate {P : ℕ → Prop} (hp : Rare P) (a : ℕ) : Rare (fun n => P (n+a)) := by
  intro C
  obtain ⟨L,hL⟩ := hp (2*C)
  refine ⟨max a L,fun N hN => ?_⟩
  have c : ((range N).filter (fun n => P (n+a))).card ≤ ((range (N+a)).filter P).card := by
    apply card_le_card_of_injOn (fun n => n+a)
    · intro n hn
      obtain ⟨hr,h⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_right (mem_range.mp hr) a),h⟩
    · intro x _ y _ eq
      exact Nat.add_right_cancel eq
  have hh := (Nat.mul_le_mul_left (2*C) c).trans (hL (N+a) (by omega))
  rw [Nat.mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_left (hh.trans (show N+a ≤ 2*N by omega)) (by decide : 0 < 2)

private theorem repeatedSingleRare : Rare (fun n => ∃ p : ℕ, p.Prime ∧
    2 ≤ n.factorization p ∧ n.centralBinom.factorization p < n.factorization p) := by
  intro C
  let T := 4*C+1
  have hT : 0 < T := by dsimp [T]; omega
  let Small (n : ℕ) := ∃ p < T+1, p.Prime ∧ 1 ≤ n ∧
    n.centralBinom.factorization p < (n.descFactorial 1).factorization p
  have hsmall : Rare Small := by
    apply rare_bounded
    intro p _
    intro D
    by_cases hp : p.Prime
    · have h := fixedWindows 1 p D hp
      simpa only [true_and,hp] using h
    · exact ⟨0,by simp [hp]⟩
  obtain ⟨L,hl⟩ := hsmall (2*C)
  refine ⟨L,fun N hN => ?_⟩
  let SmallSet := @Finset.filter ℕ Small (fun _ => Classical.propDecidable _) (range N)
  let Large := (Icc 1 N).filter (fun x => ∃ q : ℕ, T < q ∧ q^2 ∣ x)
  have hbig : 2*C*Large.card ≤ N := calc
    _ ≤ (2*C)*(N/T) := Nat.mul_le_mul_left _ (large_square_count N T hT)
    _ ≤ T*(N/T) := Nat.mul_le_mul_right _ (by dsimp [T]; omega)
    _ ≤ N := by simpa [Nat.mul_comm] using (Nat.div_mul_le_self N T)
  apply double_bound _ (hl N hN) hbig
  apply (card_le_card ?_).trans (card_union_le SmallSet Large)
  intro n hn
  obtain ⟨hr,p,hp,hm,hfail⟩ := mem_filter.mp hn
  have hn0 : n ≠ 0 := by rintro rfl; simp at hm
  by_cases ht : p ≤ T
  · apply mem_union_left
    exact (@mem_filter ℕ Small (fun _ => Classical.propDecidable _) _ _).mpr
      ⟨hr,p,by omega,hp,by omega,by simpa [Nat.descFactorial_succ] using hfail⟩
  · apply mem_union_right
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,(mem_range.mp hr).le⟩,
      p,by omega,(hp.pow_dvd_iff_le_factorization hn0).mpr hm⟩

private theorem repeatedOffsetsRare (w : ℕ) :
    Rare (fun n => ∃ i < w, ∃ p : ℕ, p.Prime ∧ 2 ≤ (n+i+1).factorization p ∧
      (n+i+1).centralBinom.factorization p < (n+i+1).factorization p) := by
  apply rare_bounded
  intro i _
  simpa only [Nat.add_assoc] using rare_translate repeatedSingleRare (i+1)


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H2_R1.H2 := by
  intro L K
  apply rare_mono (repeatedOffsetsRare L) _ K
  rintro m ⟨j,j0,jL,p,hp,_,hm,hfail⟩
  refine ⟨j-1,by omega,p,hp,?_,?_⟩ <;> simpa only [show m+(j-1)+1=m+j by omega] using ‹_›
