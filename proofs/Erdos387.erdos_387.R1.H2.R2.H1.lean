import OMAReductions.R_Erdos387_erdos_387_R1_H2_R2
-- Step Erdos387.erdos_387.R1.H2.R2.H1
-- Credit: @minimumnz. Euler product formulation by @Narden91, following BNPZ, Section 6.

/-!
A direct fundamental lemma for k consecutive forbidden classes.

When the sieve bound is T and the progression length Y is at least T^m,
we bound the relative error by 2^(D+1-m) times the inverse cube of the
Euler product for primes in (√T,T]. Removing one such prime reduces m
by one on each of k subprogressions. The cube pays for this change.
Passing to √T doubles m, which pays for a whole new block of primes.
-/
namespace ConsecutiveSieve
noncomputable section
open Finset
open scoped Classical

lemma block_mass {T : ℕ} (ht : 2 ≤ T) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ T.sqrt < p ∧ p ≤ T) :
    ∑ p ∈ S, 1/(p : ℝ) ≤ 2 := by
  let F := fun p : ℕ => (Ioc 0 T).filter (p ∣ ·)
  have hd : (S : Set ℕ).PairwiseDisjoint F := by
    intro p hp q hq hne
    apply disjoint_left.mpr
    intro n hn hn'
    obtain ⟨hn,hpn⟩ := mem_filter.mp hn
    obtain ⟨npos,hle⟩ := mem_Ioc.mp hn
    have hqn := (mem_filter.mp hn').2
    obtain ⟨pp,lp,_⟩ := hs p hp
    obtain ⟨pq,lq,_⟩ := hs q hq
    have le := (Nat.le_of_dvd npos (((Nat.coprime_primes pp pq).mpr hne).mul_dvd_of_dvd_of_dvd hpn hqn)).trans hle
    rcases le_total p q with h|h
    · exact (Nat.sqrt_lt.mp lp).not_ge ((Nat.mul_le_mul_left p h).trans le)
    · exact (Nat.sqrt_lt.mp lq).not_ge ((Nat.mul_le_mul_right q h).trans le)
  have hsize : ∑ p ∈ S, (F p).card ≤ T := by
    rw [← card_biUnion hd]
    have sub : S.biUnion F ⊆ Ioc 0 T := by
      intro i hi
      obtain ⟨p,_,h⟩ := mem_biUnion.mp hi
      exact (mem_filter.mp h).1
    simpa using card_le_card sub
  have tp : (0:ℝ) < T := by positivity
  apply le_of_mul_le_mul_right _ tp
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ S, 2*((F p).card : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨pp,_,le⟩ := hs p hp
      have hpos := pp.pos
      have hdiv : T/p ≤ (F p).card := by
        have hh : (Ioc 0 (T/p)).card ≤ (F p).card := by
          apply card_le_card_of_injOn (fun i => p*i)
          · intro i hi
            obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
            exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hpos h1,
              (Nat.mul_le_mul_left p h2).trans (Nat.mul_div_le _ _)⟩,dvd_mul_right _ _⟩
          · exact fun i _ j _ he => Nat.eq_of_mul_eq_mul_left hpos he
        simpa using hh
      have h1 : 1 ≤ T/p := Nat.div_pos le hpos
      have hle : T ≤ 2 * (F p).card * p := by
        have hh := Nat.mul_le_mul_left p (show T/p+1 ≤ 2*(F p).card by omega)
        nlinarith only [hh,Nat.lt_mul_div_succ T hpos]
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity : (0:ℝ)<p)]
      exact_mod_cast hle
    _ ≤ _ := by rw [← mul_sum]; gcongr; exact_mod_cast hsize

def dens (k : ℕ) (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1-(k:ℝ)/p)

lemma factor_pos {k p : ℕ} (h : k < p) : 0 < 1-(k:ℝ)/p := by
  have hp : (0:ℝ)<p := by exact_mod_cast (show 0 < p by omega)
  rw [sub_pos,div_lt_iff₀ hp,one_mul]
  exact_mod_cast h

lemma dens_pos {k : ℕ} {S : Finset ℕ} (hs : ∀ p ∈ S, k < p) :
    0 < dens k S := prod_pos fun p h => factor_pos (hs p h)

lemma dens_le_one (k : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, k < p) :
    dens k S ≤ 1 := by
  apply prod_le_one (fun p h => (factor_pos (hs p h)).le)
  intro p _
  exact sub_le_self _ (by positivity)

lemma inv_factor {p k : ℕ} (h : k < p) :
    (1-(k:ℝ)/p)⁻¹ ≤ Real.exp ((k:ℝ)*(k+1)*(1/p)) := by
  have hp : (0:ℝ)<p := by exact_mod_cast (show 0 < p by omega)
  have hle : (k:ℝ)+1 ≤ p := by exact_mod_cast h
  apply le_trans _ (Real.add_one_le_exp _)
  rw [inv_le_iff_one_le_mul₀ (factor_pos h)]
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (k:ℝ)) (sub_nonneg.mpr hle)]

lemma block_cost {T k : ℕ} (ht : 2 ≤ T) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ T.sqrt < p ∧ p ≤ T ∧ k < p) :
    (dens k S)⁻¹ ≤ (2:ℝ)^(4*(k*(k+1))) := by
  let f := fun p : ℕ => (k:ℝ)*(k+1)*(1/p)
  calc
    _ = ∏ p ∈ S, (1-(k:ℝ)/p)⁻¹ := by rw [prod_inv_distrib,dens]
    _ ≤ ∏ p ∈ S, Real.exp (f p) := prod_le_prod
      (fun p h => (inv_pos.mpr (factor_pos (hs p h).2.2.2)).le)
      (fun p h => inv_factor (hs p h).2.2.2)
    _ = Real.exp (∑ p ∈ S, f p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (↑(2*(k*(k+1)) : ℕ)*1) := by
      apply Real.exp_le_exp.mpr
      dsimp [f]
      rw [← mul_sum]
      have h := block_mass ht S (fun p h => ⟨(hs p h).1,(hs p h).2.1,(hs p h).2.2.1⟩)
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k:ℝ)*(k+1))]
    _ ≤ _ := by
      rw [Real.exp_nat_mul,show 4*(k*(k+1))=2*(2*(k*(k+1))) by omega,pow_mul (2:ℝ) 2]
      gcongr
      linarith [Real.exp_one_lt_d9]

def vals (k X M a : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Ioc X (2*X)).filter fun n => n ≡ a [MOD M] ∧ ∀ p ∈ S, k ≤ n%p

def num (k X M a : ℕ) (S : Finset ℕ) : ℝ := (vals k X M a S).card

lemma empty_error (k X M a : ℕ) (hm : 0 < M) :
    |num k X M a ∅ - (X:ℝ)/M| ≤ 1 := by
  have hrat : |((vals k X M a ∅).card : ℚ) - (X:ℚ)/M| ≤ 1 := by
    have hc := Nat.Ioc_filter_modEq_card X (2*X) hm a
    have h : (vals k X M a ∅) = (Ioc X (2*X)).filter fun n => n ≡ a [MOD M] := by
      simp [vals]
    rw [h]
    push_cast at hc
    let u := (2*(X:ℚ)-a)/M
    let v := ((X:ℚ)-a)/M
    have hle : v ≤ u := div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hle))] at hc
    have he := congrArg (Int.cast : ℤ → ℚ) hc
    push_cast at he
    change _ = (⌊u⌋:ℚ) - ⌊v⌋ at he
    rw [he,show (X:ℚ)/M=u-v by dsimp [u,v]; ring]
    rw [abs_le]
    constructor <;> linarith [Int.floor_le u,Int.floor_le v,Int.lt_floor_add_one u,Int.lt_floor_add_one v]
  unfold num
  have h := (Rat.cast_le (K:=ℝ)).mpr hrat
  push_cast at h
  exact h

lemma num_mono {k X M a : ℕ} {S R : Finset ℕ} (h : R ⊆ S) :
    num k X M a S ≤ num k X M a R := by
  unfold num
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hi,hc,hs⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hi,hc, fun p hp => hs p (h hp)⟩

lemma count_step (k X M a p : ℕ) (S : Finset ℕ) (hp : k < p) (co : M.Coprime p) :
    num k X M a (insert p S) = num k X M a S -
      ∑ i ∈ range k, num k X (M*p) (Nat.chineseRemainder co a i).val S := by
  let V := vals k X M a S
  let F := fun i => V.filter fun n => n%p=i
  have hcrt : ∀ i ∈ range k, vals k X (M*p) (Nat.chineseRemainder co a i).val S = F i := by
    intro i hi
    let b := Nat.chineseRemainder co a i
    have hi' := (mem_range.mp hi).trans hp
    have hiff : ∀ n, n ≡ b.val [MOD M*p] ↔ n ≡ a [MOD M] ∧ n%p=i := by
      intro n
      rw [← Nat.modEq_and_modEq_iff_modEq_mul co]
      have hn : n%p=i ↔ n ≡ i [MOD p] := by simp only [Nat.ModEq,Nat.mod_eq_of_lt hi']
      rw [hn]
      exact ⟨fun z => ⟨z.1.trans b.property.1,z.2.trans b.property.2⟩,
        fun z => ⟨z.1.trans b.property.1.symm,z.2.trans b.property.2.symm⟩⟩
    ext n
    change n ∈ vals k X (M*p) b.val S ↔ _
    simp only [vals,F,V,mem_filter,hiff]
    tauto
  have hd : (range k : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hne
    exact disjoint_left.mpr fun n h h' => hne ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)
  have he : (range k).biUnion F = V.filter fun n => ¬ k ≤ n%p := by
    ext n
    simp [F,and_comm]
  have hnew : vals k X M a (insert p S) = V.filter fun n => k ≤ n%p := by
    ext n
    simp only [vals,V,mem_filter,forall_mem_insert]
    tauto
  have hc := card_filter_add_card_filter_not (s:=V) (fun n => k ≤ n%p)
  rw [← he,card_biUnion hd,← hnew] at hc
  unfold num
  rw [eq_sub_iff_add_eq]
  rw [sum_congr (s₂:=range k) (g:= fun i => ((F i).card:ℝ)) rfl (fun i hi => by rw [hcrt i hi])]
  exact_mod_cast hc

def D (k : ℕ) := 16*(k*(k+1))

def low (T : ℕ) (S : Finset ℕ) := S.filter fun p => p ≤ T.sqrt
def high (T : ℕ) (S : Finset ℕ) := S.filter fun p => ¬ p ≤ T.sqrt

def cost (k T : ℕ) (S : Finset ℕ) : ℝ :=
  2^(D k+1) * dens k (low T S) * ((dens k (high T S))⁻¹)^2

def Good (k T : ℕ) (S : Finset ℕ) := ∀ p ∈ S, p.Prime ∧ k < p ∧ p ≤ T

lemma dens_split (k T : ℕ) (S : Finset ℕ) :
    dens k (low T S)*dens k (high T S) = dens k S :=
  prod_filter_mul_prod_filter_not S (fun p => p ≤ T.sqrt) _

lemma cost_pos {k T : ℕ} {S : Finset ℕ} (hs : Good k T S) : 0 < cost k T S := by
  have hl := dens_pos (k:=k) (S:=low T S) fun p h => (hs p (mem_filter.mp h).1).2.1
  have hh := dens_pos (k:=k) (S:=high T S) fun p h => (hs p (mem_filter.mp h).1).2.1
  unfold cost
  positivity

lemma cost_upper {k T : ℕ} {S : Finset ℕ} (hk : 3 ≤ k) (ht : 2 ≤ T) (hs : Good k T S) :
    2 * cost k T S ≤ 2^(2*D k) * dens k S := by
  have hh := dens_pos (k:=k) (S:=high T S) fun p h => (hs p (mem_filter.mp h).1).2.1
  have ha := dens_pos (k:=k) (S:=S) fun p h => (hs p h).2.1
  have hb := block_cost (k:=k) ht (high T S) (by
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    obtain ⟨h1,h2,h3⟩ := hs p hp1
    exact ⟨h1,lt_of_not_ge hp2,h3,h2⟩)
  calc
    _ = 2^(D k+2)*((dens k (high T S))⁻¹)^3*dens k S := by
      unfold cost
      rw [← dens_split k T S,pow_succ (2:ℝ) (D k+1)]
      field_simp
    _ ≤ 2^(D k+2)*((2:ℝ)^(4*(k*(k+1))))^3*dens k S := by gcongr
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      apply mul_le_mul_of_nonneg_right _ ha.le
      apply pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      unfold D
      have : 1 ≤ k*(k+1) := by nlinarith
      omega

lemma coarse_cost {k T : ℕ} {S : Finset ℕ} (hs : Good k T S) :
    2^(D k+1) * dens k (low T S) ≤ cost k T S := by
  have hl := dens_pos (k:=k) (S:=low T S) fun p h => (hs p (mem_filter.mp h).1).2.1
  have hh : ∀ p ∈ high T S, k < p := fun p h => (hs p (mem_filter.mp h).1).2.1
  have h1 := (one_le_inv₀ (dens_pos hh)).mpr (dens_le_one k _ hh)
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)

lemma cost_step {k T p : ℕ} {S : Finset ℕ} (hs : Good k T S) (hp : k < p)
    (hhi : T.sqrt < p) (hnot : p ∉ S) :
    cost k T S * (1 + 2*((k:ℝ)/p)) ≤ cost k T (insert p S) := by
  have hlow : low T (insert p S) = low T S := by simp [low,filter_insert,hhi.not_ge]
  have hhigh : high T (insert p S) = insert p (high T S) := by simp [high,filter_insert,hhi.not_ge]
  have hd : dens k (high T (insert p S)) = (1-(k:ℝ)/p)*dens k (high T S) := by
    rw [hhigh,dens,dens,prod_insert (by simp [high,hnot])]
  have ce : cost k T (insert p S) = cost k T S * ((1-(k:ℝ)/p)⁻¹)^2 := by
    simp only [cost,hlow,hd,mul_inv_rev,mul_pow,mul_assoc]
  rw [ce]
  apply mul_le_mul_of_nonneg_left _ (cost_pos hs).le
  have hn : 0 ≤ (k:ℝ)/p := by positivity
  have h1 : 1+(k:ℝ)/p ≤ (1-(k:ℝ)/p)⁻¹ := by
    rw [← one_div,le_div_iff₀ (factor_pos hp)]
    nlinarith [sq_nonneg ((k:ℝ)/p)]
  nlinarith only [sq_nonneg ((k:ℝ)/p),pow_le_pow_left₀ (by positivity) h1 2]

def Estimate (k T : ℕ) (S : Finset ℕ) : Prop :=
  ∀ m X M a : ℕ, D k ≤ m → 0 < M → (∀ p ∈ S, M.Coprime p) →
    (T:ℝ)^m ≤ (X:ℝ)/M →
    2^m * |num k X M a S - (X:ℝ)/M * dens k S| ≤ cost k T S * ((X:ℝ)/M)

lemma step_error {k T p : ℕ} {S : Finset ℕ} (hs : Good k T S) (pk : k < p)
    (ppt : p.Prime) (pt : p ≤ T) (hi : T.sqrt < p) (hn : p ∉ S)
    (ih : Estimate k T S) (m X M a : ℕ) (hd : D k ≤ m) (hm : 0 < M)
    (hc : ∀ q ∈ insert p S, M.Coprime q) (hx : (T:ℝ)^(m+1) ≤ (X:ℝ)/M) :
    2^(m+1)*|num k X M a (insert p S) - (X:ℝ)/M*dens k (insert p S)| ≤
      cost k T (insert p S)*((X:ℝ)/M) := by
  have pp := ppt.pos
  have pp' : (0:ℝ)<p := by positivity
  have hmp := hc p (mem_insert_self ..)
  have hcs : ∀ q ∈ S, M.Coprime q := fun q hq => hc q (mem_insert_of_mem hq)
  have hcp : ∀ q ∈ S, (M*p).Coprime q := by
    intro q hq
    exact (hcs q hq).mul_left ((Nat.coprime_primes ppt (hs q hq).1).mpr (by rintro rfl; contradiction))
  have hx' : (T:ℝ)^m ≤ (X:ℝ)/↑(M*p) := by
    rw [Nat.cast_mul,div_mul_eq_div_div, le_div_iff₀ pp']
    rw [pow_succ] at hx
    exact le_trans (by gcongr) hx
  let Y := (X:ℝ)/M
  have yp : 0 ≤ Y := by unfold Y; positivity
  let b := fun i => (Nat.chineseRemainder hmp a i).val
  let E := fun i => num k X (M*p) (b i) S - Y/p * dens k S
  have he (i : ℕ) : 2^(m+1) * |E i| ≤ 2 * (cost k T S * (Y/p)) := by
    have h := ih m X (M*p) (b i) hd (Nat.mul_pos hm pp) hcp hx'
    rw [Nat.cast_mul,div_mul_eq_div_div] at h
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hsum : 2^(m+1)*|∑ i ∈ range k, E i| ≤
      (k:ℝ) * (2 * (cost k T S * (Y/p))) := by
    calc
      _ ≤ 2^(m+1)*(∑ i ∈ range k, |E i|) :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)
      _ ≤ _ := by
        rw [mul_sum]
        simpa using sum_le_card_nsmul (range k) (fun i => (2:ℝ)^(m+1) * |E i|)
          (2 * (cost k T S * (Y/p))) (fun i _ => he i)
  have hmain := ih (m+1) X M a (by omega) hm hcs hx
  have hsplit : num k X M a (insert p S) - Y * dens k (insert p S) =
      (num k X M a S - Y * dens k S) - ∑ i ∈ range k, E i := by
    rw [count_step k X M a p S pk hmp]
    have hds : dens k (insert p S) = (1-(k:ℝ)/p)*dens k S := by rw [dens,prod_insert hn,dens]
    rw [hds]
    unfold E b
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    ring
  rw [hsplit]
  calc
    _ ≤ 2^(m+1)*(|num k X M a S-Y*dens k S|+|∑ i ∈ range k, E i|) :=
      mul_le_mul_of_nonneg_left (abs_sub ..) (by positivity)
    _ ≤ cost k T S * Y + (k:ℝ) * (2 * (cost k T S * (Y/p))) := by
      rw [mul_add]
      exact add_le_add hmain hsum
    _ = cost k T S * (1+2*((k:ℝ)/p)) * Y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (cost_step hs pk hi hn) yp

lemma empty_estimate (k T : ℕ) (ht : 2 ≤ T) : Estimate k T ∅ := by
  intro m X M a hd hm hc hx
  have h2 : (2:ℝ)^m ≤ (X:ℝ)/M :=
    (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ T by exact_mod_cast ht) m).trans hx
  have hge : (1:ℝ) ≤ 2^(D k+1) := one_le_pow₀ (by norm_num)
  simp only [cost,low,high,filter_empty,dens,prod_empty,inv_one,one_pow,mul_one]
  exact (mul_le_of_le_one_right (by positivity) (empty_error k X M a hm)).trans
    (h2.trans (le_mul_of_one_le_left (by positivity) hge))

lemma low_error {k T : ℕ} {S : Finset ℕ} (hk : 3 ≤ k) (ht : 2 ≤ T.sqrt)
    (hs : Good k T S) (ih : Estimate k T.sqrt (low T S))
    (m X M a : ℕ) (hd : D k ≤ m) (hm : 0 < M) (hc : ∀ p ∈ S, M.Coprime p)
    (hx : (T:ℝ)^m ≤ (X:ℝ)/M) :
    2^m * |num k X M a (low T S) - (X:ℝ)/M * dens k (low T S)| ≤
      2^(D k) * dens k (low T S) * ((X:ℝ)/M) := by
  have hl : Good k T.sqrt (low T S) := by
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    exact ⟨(hs p hp1).1,(hs p hp1).2.1,hp2⟩
  have hy : (T.sqrt:ℝ)^(2*m) ≤ (X:ℝ)/M := by
    rw [pow_mul]
    have hh : (T.sqrt:ℝ)^2 ≤ T := by rw [sq]; exact_mod_cast Nat.sqrt_le T
    exact (pow_le_pow_left₀ (by positivity) hh m).trans hx
  have h := ih (2*m) X M a (by omega) hm (fun p hp => hc p (mem_filter.mp hp).1) hy
  have hcost := (show cost k T.sqrt (low T S) ≤ 2 * cost k T.sqrt (low T S) by
      linarith [cost_pos hl]).trans (cost_upper hk ht hl)
  have hp := (dens_pos (k:=k) (S:=low T S) fun p h => (hl p h).2.1).le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^m)
  rw [← mul_assoc,← pow_add,← two_mul]
  refine h.trans ?_
  calc
    _ ≤ 2^(2*D k) * dens k (low T S) * ((X:ℝ)/M) := by gcongr
    _ ≤ 2^m * (2^(D k) * dens k (low T S) * ((X:ℝ)/M)) := by
      rw [← mul_assoc,← mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)) hp) (by positivity)

lemma coarse {k T : ℕ} {S : Finset ℕ} (hs : Good k T S) (m X M a : ℕ)
    (hlow : 2^m * |num k X M a (low T S) - (X:ℝ)/M * dens k (low T S)| ≤
      2^(D k) * dens k (low T S) * ((X:ℝ)/M))
    (hcase : m = D k ∨ low T S = S) :
    2^m * |num k X M a S - (X:ℝ)/M * dens k S| ≤ cost k T S * ((X:ℝ)/M) := by
  have lpos := dens_pos (k:=k) (S:=low T S) fun p h => (hs p (mem_filter.mp h).1).2.1
  have spos := dens_pos (k:=k) (S:=S) fun p h => (hs p h).2.1
  have hle : dens k S ≤ dens k (low T S) := by
    rw [← dens_split k T S]
    exact mul_le_of_le_one_right lpos.le (dens_le_one k _ fun p h => (hs p (mem_filter.mp h).1).2.1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (coarse_cost hs) (by positivity : (0:ℝ)≤X/M))
  rcases hcase with rfl|he
  · rw [pow_succ]
    have hbound : |num k X M a (low T S) - (X:ℝ)/M * dens k (low T S)| ≤
        (X:ℝ)/M * dens k (low T S) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(D k))
      exact hlow.trans_eq (by ring)
    have hmono : num k X M a S ≤ num k X M a (low T S) := num_mono (filter_subset ..)
    have nn : 0 ≤ num k X M a S := Nat.cast_nonneg _
    have hy : 0 ≤ (X:ℝ)/M := by positivity
    rw [show (2:ℝ)^(D k)*2*dens k (low T S)*(X/M) =
      2^(D k)*(2*(X/M)*dens k (low T S)) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [abs_le]
    have hu := (abs_le.mp hbound).2
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hle hy]
  · rw [he] at hlow ⊢
    exact hlow.trans (by gcongr <;> norm_num)

theorem estimate (k T : ℕ) (hk : 3 ≤ k) (ht : 2 ≤ T) (S : Finset ℕ)
    (hs : Good k T S) : Estimate k T S := by
  induction T using Nat.strong_induction_on generalizing S with
  | h T outer =>
    induction S using Finset.strongInductionOn with
    | _ S inner =>
      rcases S.eq_empty_or_nonempty with hzero|hne
      · subst S
        exact empty_estimate k T ht
      obtain ⟨q,hq⟩ := hne
      have h4 : 4 ≤ T := by have := hs q hq; omega
      have hu : 2 ≤ T.sqrt := Nat.le_sqrt.mpr h4
      have hl : Good k T.sqrt (low T S) := by
        intro p hp
        obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
        exact ⟨(hs p hp1).1,(hs p hp1).2.1,hp2⟩
      have hi := outer T.sqrt (Nat.sqrt_lt_self ht) hu (low T S) hl
      intro m X M a hd hm hc hx
      by_cases hcase : m = D k ∨ low T S = S
      · exact coarse hs m X M a (low_error hk hu hs hi m X M a hd hm hc hx) hcase
      have hbig : ∃ p ∈ S, T.sqrt < p := by
        by_contra! hall
        exact hcase (.inr (filter_true_of_mem hall))
      obtain ⟨p,hp,hhi⟩ := hbig
      obtain ⟨pp,pk,pt⟩ := hs p hp
      have he : Good k T (S.erase p) := fun r hr => hs r (mem_of_mem_erase hr)
      have hin := inner (S.erase p) (erase_ssubset hp) he
      have hne : m ≠ D k := fun h => hcase (.inl h)
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      rw [← insert_erase hp] at hc ⊢
      exact step_error he pk pp pt hhi (notMem_erase _ _) hin m X M a (by omega) hm hc hx

theorem lower (k T X M a : ℕ) (hk : 3 ≤ k) (ht : 2 ≤ T) (S : Finset ℕ)
    (hs : Good k T S) (hm : 0 < M) (hc : ∀ p ∈ S, M.Coprime p)
    (hx : (T:ℝ)^(2*D k) ≤ (X:ℝ)/M) :
    (X:ℝ)/M * dens k S / 2 ≤ num k X M a S := by
  have h := estimate k T hk ht S hs (2*D k) X M a (by omega) hm hc hx
  have hu := mul_le_mul_of_nonneg_right (cost_upper hk ht hs) (by positivity : (0:ℝ)≤X/M)
  have hh := (abs_le.mp (show |num k X M a S - (X:ℝ)/M * dens k S| ≤ (X:ℝ)/M * dens k S / 2 by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(2*D k))
    exact h.trans (by linarith only [hu]))).1
  linarith only [hh]

lemma safe {n k p : ℕ} (hn : k ≤ n) (hp : p.Prime) (hk : k < p) (hr : k ≤ n%p) :
    ¬ p ∣ n.choose k := by
  intro h
  have hd : p ∣ n.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right h _
  rw [Nat.descFactorial_eq_prod_range] at hd
  obtain ⟨i,hi,hh⟩ := (hp.prime.dvd_finset_prod_iff _).mp hd
  have hl := mem_range.mp hi
  have he : i ≡ n [MOD p] := (Nat.modEq_iff_dvd' (by omega : i ≤ n)).mpr hh
  change i%p=n%p at he
  rw [Nat.mod_eq_of_lt (hl.trans hk)] at he
  omega

end
end ConsecutiveSieve

open ConsecutiveSieve Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos387_erdos_387_R1_H2_R2.H1 := by
  intro B hB
  refine ⟨3, ?_⟩
  intro k hk a g M _ _ hsmall
  have hk3 : 3 ≤ k := by omega
  have hm : 0 < M := by
    apply prod_pos
    intro q hq
    exact pow_pos (mem_filter.mp hq).2.pos _
  refine ⟨M, ?_⟩
  intro t ht X L S
  let P := (Ioo k t).filter Nat.Prime
  have ht2 : 2 ≤ t := by omega
  have hgood : Good k t P := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    exact ⟨hp',(mem_Ioo.mp h).1,(mem_Ioo.mp h).2.le⟩
  have hc : ∀ p ∈ P, M.Coprime p := by
    intro p hp
    obtain ⟨pp,pk,_⟩ := hgood p hp
    apply Nat.Coprime.symm
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hq,qp⟩ := mem_filter.mp hq
    exact ((Nat.coprime_primes pp qp).mpr (by have := mem_range.mp hq; omega)).pow_right _
  have hdeg : 2*D k+1 ≤ 600*k^100 := by
    have hh := Nat.pow_le_pow_right (show 0 < k by omega) (by decide : 2 ≤ 100)
    unfold D
    nlinarith
  have hx : (t:ℝ)^(2*D k) ≤ (X:ℝ)/M := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<M)]
    have h : t^(2*D k)*M ≤ X := calc
      _ ≤ t^(2*D k)*t := Nat.mul_le_mul_left _ (by omega)
      _ = t^(2*D k+1) := (pow_succ ..).symm
      _ ≤ X := Nat.pow_le_pow_right (by omega) hdeg
    exact_mod_cast h
  refine (lower k t X M a hk3 ht2 P hgood hm hc hx).trans ?_
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn,ha,havoid⟩ := mem_filter.mp hn
  have hn' := (mem_Ioc.mp hn).1
  have htx : t ≤ X := Nat.le_self_pow (by omega : 600*k^100 ≠ 0) _
  have hkn : k < n := by omega
  refine mem_filter.mpr ⟨hn,ha,?_⟩
  intro p pp hd
  by_contra! hpt
  by_cases hpk : p ≤ k
  · exact (hsmall n hkn ha).2 p pp hpk hd
  · have hkp := lt_of_not_ge hpk
    exact safe hkn.le pp hkp (havoid p (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hkp,hpt⟩,pp⟩)) hd
