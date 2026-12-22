import OMAStatements.S_mo_184712
import Mathlib
-- Credit: @Oceanswave
-- The Gram matrix is a rank-one perturbation of a positive diagonal matrix.
-- For a prime p in the upper half of the relevant binary range, the bits of
-- p−1 select the unique subset whose regression denominator is divisible by p.
-- That prime survives both the sum over equal-size subsets and division by
-- their number. A polynomial bound on all output lengths would put only
-- polynomially many primes in each dyadic interval, contrary to divergence
-- of the series of reciprocal primes.
open OMA.S_mo_184712
open scoped BigOperators
namespace SubsetRegression

private theorem diagonal (i : ℕ) : (diagEntry i false)^2+(diagEntry i true)^2 = 1/(2:ℚ)^i := by
  rcases Nat.even_or_odd i with ⟨k,rfl⟩|⟨k,rfl⟩
  · have mod : (k+k)%2=0 := by omega
    have div : (k+k+1)/2=k := by omega
    simp [diagEntry,mod,div,pow_add]
    ring
  · have mod : (2*k+1)%2=1 := by omega
    have div : (2*k+1+1)/2=k+1 := by omega
    simp only [diagEntry,mod,div,or_true,if_true]
    rw [show 2*k+1=k+k+1 by omega]
    simp [pow_add]
    ring

private theorem gram_value {m} (i j : Fin m) :
    gram i j = 1 + if i=j then 1/(2:ℚ)^i.val else 0 := by
  classical
  unfold gram
  rw [Fintype.sum_option]
  simp only [design,one_mul,Fintype.sum_prod_type,Fintype.sum_bool]
  by_cases h : i=j
  · subst j
    simp only [if_true,ite_mul,zero_mul,mul_ite,mul_zero]
    conv_rhs => rw [←diagonal]
    simp [← sq,Finset.sum_add_distrib,add_comm,← ite_and]
  · simp [h]
    apply Finset.sum_eq_zero
    intro a _
    by_cases hi : a=i <;> by_cases hj : a=j <;> simp_all

private theorem rhs_value {m} (i : Fin m) : rhs i=1 := by
  unfold rhs
  rw [Fintype.sum_option]
  simp [design,response]

private theorem mass_pos {m} (S : Finset (Fin m)) : 0 < 1+mass S := by
  unfold mass
  positivity

private theorem equations {m} (S : Finset (Fin m)) (b : Fin m → ℚ) :
    NormalEq S b ↔ b = candidate S := by
  classical
  have pos := mass_pos S
  let total := ∑ j ∈ S, b j
  have row (i : Fin m) (hi : i∈S) :
      (∑ j ∈ S, gram i j*b j) = total + b i/(2:ℚ)^i.val := by
    simp only [gram_value,add_mul,one_mul,Finset.sum_add_distrib,total]
    congr 1
    simp [hi,div_eq_mul_inv,mul_comm]
  constructor
  · rintro ⟨off,on⟩
    have entry (i : Fin m) (hi : i∈S) : b i=(1-total)*(2:ℚ)^i.val := by
      have e := on i hi
      rw [row i hi,rhs_value] at e
      apply (div_eq_iff (by positivity : (2:ℚ)^i.val ≠ 0)).mp
      linarith
    have sum : total=(1-total)*mass S := by
      unfold mass
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl entry
    have rem : (1-total)*(1+mass S)=1 := by nlinarith only [sum]
    funext i
    by_cases hi : i∈S
    · rw [candidate,if_pos hi,entry i hi]
      apply (eq_div_iff pos.ne').mpr
      linear_combination (2:ℚ)^i.val*rem
    · simp [candidate,hi,off i hi]
  · rintro rfl
    refine ⟨fun i hi => by simp [candidate,hi],fun i hi => ?_⟩
    rw [row i hi,rhs_value]
    have sum : (∑ j ∈ S, candidate S j)=mass S/(1+mass S) := by
      unfold mass
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      simp [candidate,hj,mass]
    change (∑ j ∈ S, candidate S j) + candidate S i / (2:ℚ)^i.val = 1
    rw [sum,candidate,if_pos hi]
    field_simp
    ring
end SubsetRegression
open Finset
namespace SubsetRegression
def mask {n} (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, 2^i.val
private theorem allbits (n : ℕ) : (∑ i : Fin n, 2^i.val)+1=2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,pow_succ]
    omega
theorem mask_lt {n} (S : Finset (Fin n)) : mask S < 2^n := by
  have h := Finset.sum_le_sum_of_subset (f:=fun i : Fin n => 2^i.val) (Finset.subset_univ S)
  have := allbits n
  unfold mask;omega
theorem mask_inj {n} : Function.Injective (mask (n:=n)) := by
  intro S T eq
  let E : Fin n ↪ ℕ := Fin.valEmbedding
  have e : (S.map E)=(T.map E) := by
    apply Finset.geomSum_injective (show 2 ≤ 2 by decide)
    simpa [Finset.sum_map,E,mask] using eq
  exact Finset.map_injective _ e
theorem exists_mask (m q : ℕ) (hq : q < 2^m) : ∃ S : Finset (Fin m), mask S=q := by
  let f (S : Finset (Fin m)) : Fin (2^m) := ⟨mask S,mask_lt S⟩
  have inj : Function.Injective f := fun _ _ e => mask_inj (congrArg Fin.val e)
  have hsur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp⟩).2
  obtain ⟨S,hS⟩ := hsur ⟨q,hq⟩
  exact ⟨S,congrArg Fin.val hS⟩
theorem last_mem {m} (S : Finset (Fin (m+1))) (h : 2^m ≤ mask S) : Fin.last m ∈ S := by
  by_contra missing
  have sub : S ⊆ (Finset.univ : Finset (Fin (m+1))).erase (Fin.last m) := by
    intro i hi;exact Finset.mem_erase.mpr ⟨fun e => missing (e ▸ hi),Finset.mem_univ _⟩
  have b := Finset.sum_le_sum_of_subset (f:=fun i : Fin (m+1) => 2^i.val) sub
  have e := Finset.sum_erase_add (s:=Finset.univ) (fun i : Fin (m+1) => 2^i.val) (Finset.mem_univ (Fin.last m))
  have a := allbits (m+1)
  simp only [pow_succ,Fin.val_last] at a e
  unfold mask at h
  omega
end SubsetRegression
open OMA.S_mo_184712 Finset
namespace SubsetRegression
private theorem clean_sum {α : Type} (q : ℕ) (hq : q.Prime) (s : Finset α) (f : α → ℚ)
    (h : ∀ a ∈ s, ¬ q ∣ (f a).den) : ¬ q ∣ (∑ a ∈ s, f a).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hq.not_dvd_one
  | @insert a s ha ih =>
    rw [sum_insert ha]
    intro bad
    rcases hq.dvd_mul.mp (bad.trans (Rat.add_den_dvd _ _)) with l|r
    · exact h a (mem_insert_self ..) l
    · exact ih (fun b hb => h b (mem_insert_of_mem hb)) r

private theorem mass_mask {n} (S : Finset (Fin n)) : mass S = (mask S:ℚ) := by
  simp [mass,mask]
private theorem candidate_den_dvd {n} (S : Finset (Fin n)) (i : Fin n) :
    (candidate S i).den ∣ 1+mask S := by
  by_cases hi : i∈S
  · rw [candidate,if_pos hi,mass_mask]
    have e := Rat.den_dvd (((2:ℕ)^i.val:ℕ):ℤ) ((1+mask S:ℕ):ℤ)
    rw [Rat.divInt_eq_div] at e
    apply Int.natCast_dvd_natCast.mp
    push_cast at e ⊢
    exact e
  · simp [candidate,hi]

-- A large prime can occur in exactly one denominator in its cardinality class.
theorem prime_survives (m p : ℕ) (hp : p.Prime) (lower : 2^m < p) (high : p < 2^(m+1)) (two : 2<p) :
    ∃ k, 1 ≤ k ∧ k ≤ m+1 ∧ p ∣ (coordinateAverage k (Fin.last m)).den := by
  classical
  obtain ⟨S,hs⟩ := exists_mask (m+1) (p-1) (by omega)
  have last : Fin.last m ∈ S := last_mem _ (by omega)
  let k := S.card
  let A := allOfSize (m+1) k
  let f := fun T : Finset (Fin (m+1)) => candidate T (Fin.last m)
  have hS : S ∈ A := by simp [A,allOfSize,k]
  have unique {T : Finset (Fin (m+1))} (ht : T≠S) : ¬ p ∣ (f T).den := by
    intro bad
    have dvd := bad.trans (candidate_den_dvd T (Fin.last m))
    obtain ⟨a,ha⟩ := dvd
    have small := mask_lt T
    rw [pow_succ] at small
    have ap : a≤1 := by
      by_contra! too
      have e := Nat.mul_le_mul_left p (show 2≤a by omega)
      omega
    have ao : a=1 := by
      rcases Nat.eq_zero_or_pos a with z|z
      · simp [z] at ha
      · omega
    apply ht
    apply mask_inj
    rw [ao,mul_one] at ha
    omega
  have own : (f S).den=p := by
    have den : ((1:ℚ)+mass S)=p := by rw [mass_mask,hs,Nat.cast_sub (by omega : 1≤p)];push_cast;ring
    have cp : Nat.Coprime (2^m) p := by
      apply Nat.Coprime.pow_left
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) two)).symm
    have rat := Rat.den_div_eq_of_coprime (a:=((2^m:ℕ):ℤ)) (b:=(p:ℤ)) (by exact_mod_cast hp.pos)
      (by simpa using cp)
    dsimp [f]
    rw [candidate,if_pos last,den,Fin.val_last]
    apply Int.natCast_inj.mp
    push_cast at rat ⊢
    exact rat
  have dirty : p ∣ (∑ T ∈ A, f T).den := by
    by_contra clean
    have others := clean_sum p hp (A.erase S) f fun a ha => unique (mem_erase.mp ha).1
    have eqn : f S = (∑ T ∈ A, f T) - ∑ T ∈ A.erase S, f T := by
      have e:=Finset.sum_erase_add (s:=A) f hS; linarith
    have dvd : p ∣ (f S).den := by rw [own]
    rw [eqn] at dvd
    exact (hp.dvd_mul.mp (dvd.trans (Rat.sub_den_dvd _ _))).elim clean others
  have nonzero : (A.card:ℚ)≠0 := by exact_mod_cast (card_pos.mpr ⟨S,hS⟩).ne'
  have eqn : (∑ T ∈ A, f T) = coordinateAverage k (Fin.last m) * A.card := by
    change _ = ((∑ T ∈ A,f T) / (A.card:ℚ))*A.card
    field_simp
  rw [eqn] at dirty
  have dvd := dirty.trans (Rat.mul_den_dvd _ _)
  refine ⟨k,show 0<S.card from card_pos.mpr ⟨_,last⟩,?_,?_⟩
  · simpa [k] using card_le_univ S
  · simpa using dvd
end SubsetRegression
open Finset Filter
open scoped Topology
namespace SubsetRegression
def block (m : ℕ) : Finset ℕ := (range (2^(m+1))).filter (fun q => 2^m ≤ q ∧ Nat.Prime q)

private noncomputable def weight (a : Σ m, ↥(block m)) : ℝ := 1/(a.2.val:ℝ)

private theorem local_bound (m C d : ℕ) (hm1 : 1 ≤ m) (bound : (block m).card ≤ C*(m+2)^d) :
    ‖∑' a : ↥(block m), weight ⟨m,a⟩‖ ≤ (C*3^d:ℝ) * ((m:ℝ)^d*(1/2:ℝ)^m) := by
  have small (a : ↥(block m)) : 1/(a.val:ℝ) ≤ (1/2:ℝ)^m := by
    have ha := (mem_filter.mp a.property).2.1
    rw [one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast ha
  rw [tsum_fintype,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by dsimp [weight];positivity)]
  calc
    _ ≤ ∑ _ : ↥(block m), (1/2:ℝ)^m := Finset.sum_le_sum fun a _ => small a
    _ = ((block m).card:ℝ)*(1/2:ℝ)^m := by simp
    _ ≤ ((C:ℝ)*(m+2)^d)*(1/2:ℝ)^m := by gcongr;exact_mod_cast bound
    _ ≤ ((C:ℝ)*((3:ℝ)*m)^d)*(1/2:ℝ)^m := by gcongr; exact_mod_cast (show m+2 ≤ 3*m by omega)
    _ = _ := by rw [mul_pow];ring

private theorem summable_weights (C d N : ℕ) (h : ∀ m ≥ N, (block m).card ≤ C*(m+2)^d) :
    Summable weight := by
  apply (summable_sigma_of_nonneg (f:=weight) (fun a => by dsimp [weight]; positivity)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  have geo := (summable_pow_mul_geometric_of_norm_lt_one d (r:=(1/2:ℝ)) (by norm_num)).mul_left (C*3^d:ℝ)
  apply Summable.of_norm_bounded_eventually geo
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (max N 1)] with m hm
  exact local_bound m C d (by omega) (h m (by omega))

private def primeIndex (p : Nat.Primes) : Σ m, ↥(block m) :=
    ⟨Nat.log 2 p.val,p.val,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_pow_succ_log_self (by norm_num) _),
      Nat.pow_log_le_self _ p.property.ne_zero,p.property⟩⟩
private theorem primeIndex_inj : Function.Injective primeIndex := by
  intro p q e
  exact Subtype.ext (congrArg (fun a : Σ m, ↥(block m) => a.2.val) e)
theorem dense_blocks (C d N : ℕ) : ∃ m ≥ N, C*(m+2)^d < (block m).card := by
  by_contra! h
  have hs := (summable_weights C d N h).comp_injective primeIndex_inj
  apply Nat.Primes.not_summable_one_div
  exact hs
end SubsetRegression
open OMA.S_mo_184712 Finset
namespace SubsetRegression
private theorem prime_factor_count (a : ℕ) (ha : a≠0) : a.primeFactors.card ≤ a.log2 := by
  rw [Nat.log2_eq_log_two,Nat.le_log_iff_pow_le (by norm_num) ha]
  calc
    _ = ∏ _ ∈ a.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ a.primeFactors,p := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) a.prod_primeFactors_dvd

theorem output_growth (C d N : ℕ) : ∃ m ≥ N, ∃ k, 1 ≤ k ∧ k ≤ m+1 ∧
    C*(m+2)^d < Nat.log2 (coordinateAverage k (Fin.last m)).den+1 := by
  classical
  obtain ⟨m,hm,many⟩ := dense_blocks C (d+1) (max N 2)
  let den := fun k => (coordinateAverage k (Fin.last m)).den
  have hm2 : 2 ≤ m := by omega
  have big : 2 < 2^m := lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) hm2)
  have cover : block m ⊆ (Finset.Icc 1 (m+1)).biUnion (fun k => (den k).primeFactors) := by
    intro p hp
    obtain ⟨high,low,prime⟩ := Finset.mem_filter.mp hp
    have strict : 2^m < p := by
      refine lt_of_le_of_ne low ?_
      rintro rfl
      have d2 : 2 ∣ 2^m := dvd_pow_self 2 (by omega)
      exact (prime.eq_one_or_self_of_dvd 2 d2).elim (by omega) (by omega)
    obtain ⟨k,k1,k2,dvd⟩ := prime_survives m p prime strict (mem_range.mp high) (by omega)
    exact mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨k1,k2⟩,Nat.mem_primeFactors.mpr ⟨prime,dvd,Rat.den_ne_zero _⟩⟩
  refine ⟨m,by omega,?_⟩
  by_contra! small
  have count : (block m).card ≤ (m+1)*(C*(m+2)^d) := by
    calc
      _ ≤ _ := Finset.card_le_card cover
      _ ≤ ∑ k ∈ Icc 1 (m+1), (den k).primeFactors.card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Icc 1 (m+1), C*(m+2)^d := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨lo,hi⟩ := mem_Icc.mp hk
        have bd := small k lo hi
        have pc := prime_factor_count (den k) (Rat.den_ne_zero _)
        change (den k).log2+1 ≤ _ at bd
        omega
      _ = _ := by simp
  have bound : (m+1)*(C*(m+2)^d) ≤ C*(m+2)^(d+1) := by
    rw [pow_succ]
    nlinarith [Nat.zero_le (C*(m+2)^d)]
  omega
end SubsetRegression
theorem OMA.solution : type_of% @OMA.S_mo_184712.main :=
  ⟨fun _ => SubsetRegression.equations,SubsetRegression.output_growth⟩
