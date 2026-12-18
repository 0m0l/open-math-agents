-- Credit: @MBimrose
import OMAStatements.S_oeis_a375281

open Nat
open OMA.S_oeis_a375281

namespace OMA.R_oeis_a375281_R1

/-- Every prime dividing a term has all smaller primes already appearing as terms. -/
private def LeadBound (a : ℕ → ℕ) : Prop :=
  ∀ n r, r ∈ (a n).primeFactors → ∀ p, p.Prime → p < r → ∃ i ≤ n, a i = p

/-- Every positive integer is adjacent to terms arbitrarily far out (and smaller than them). -/
private def AdjRecurs (a : ℕ → ℕ) : Prop :=
  ∀ m, 1 ≤ m → ∀ N, ∃ j, N ≤ j ∧ m < a j ∧ Adj (a j) m

def H1 : Prop := ∀ a, IsLexEarliest a → LeadBound a
def H2 : Prop := ∀ a, IsLexEarliest a → AdjRecurs a

lemma primeFactors_two : (2 : ℕ).primeFactors = {2} := Nat.prime_two.primeFactors

lemma prime_mem_self {p : ℕ} (hp : p.Prime) : p ∈ p.primeFactors := by
  rw [Nat.mem_primeFactors]
  refine ⟨hp, dvd_rfl, ?_⟩
  have := hp.two_le
  omega

lemma rad_mul_of_union {x y P : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.primeFactors ∪ y.primeFactors = P.primesLE) :
    rad (x * y) = primorial P := by
  unfold rad
  rw [Nat.primeFactors_mul hx hy, h]
  exact (primorial_eq_prod_primesLE P).symm

lemma primeFactors_primorial_mul_pow_two {P e : ℕ} (hP : P.Prime) (he : e ≠ 0) :
    (primorial P * 2 ^ e).primeFactors = P.primesLE := by
  rw [Nat.primeFactors_mul (primorial_ne_zero P) (pow_ne_zero e (by norm_num)),
    primeFactors_primorial, Nat.primeFactors_pow 2 he, primeFactors_two]
  have h2mem : 2 ∈ P.primesLE := (Nat.mem_primesLE).2 ⟨hP.two_le, Nat.prime_two⟩
  exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.2 h2mem)

lemma primeFactors_pow_two {e : ℕ} (he : e ≠ 0) :
    (2 ^ e).primeFactors = {2} := by
  rw [Nat.primeFactors_pow 2 he, primeFactors_two]

/-- Any finite valid prefix extends to a valid infinite sequence. -/
lemma exists_valid_extension (k : ℕ) (x : ℕ → ℕ)
    (hpos : ∀ i, i ≤ k → 0 < x i)
    (hinj : ∀ i j, i ≤ k → j ≤ k → x i = x j → i = j)
    (hadj : ∀ i, i < k → Adj (x i) (x (i + 1))) :
    ∃ f : ℕ → ℕ, Valid f ∧ ∀ i, i ≤ k → f i = x i := by
  let M : ℕ := (∑ i ∈ Finset.range (k + 1), x i) + 2
  have hxleM : ∀ i, i ≤ k → x i ≤ M := by
    intro i hi
    have hmem : i ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
    have hle : x i ≤ ∑ j ∈ Finset.range (k + 1), x j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) hmem
    dsimp [M]
    omega
  rcases Nat.exists_infinite_primes (M + 1) with ⟨P, hPge, hPprime⟩
  have hPgtM : M < P := by omega
  have hPgt2 : 2 < P := by
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), x i := Nat.zero_le _
    have hPge1 : M < P := hPgtM
    dsimp [M] at hPge1
    omega
  have hPmem : P ∈ P.primesLE := (Nat.mem_primesLE).2 ⟨le_rfl, hPprime⟩
  have h2mem : 2 ∈ P.primesLE := (Nat.mem_primesLE).2 ⟨hPprime.two_le, Nat.prime_two⟩
  have hpl_card : 2 ≤ (P.primesLE).card := by
    have hpairsub : ({2, P} : Finset ℕ) ⊆ P.primesLE := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact h2mem
      · exact hPmem
    have hcardle := Finset.card_le_card hpairsub
    have h2card : ({2, P} : Finset ℕ).card = 2 := by
      exact Finset.card_pair (show (2 : ℕ) ≠ P by omega)
    omega
  have hprim_pos : 0 < primorial P := primorial_pos P
  have hprim_ne : primorial P ≠ 0 := (primorial_ne_zero P)
  let E : ℕ := M + 1
  have hpow_gt : M < 2 ^ E := by
    dsimp [E]
    exact lt_trans (Nat.lt_succ_self M) (Nat.lt_two_pow_self (n := M + 1))
  have hpow_mono : ∀ t, 2 ^ E ≤ 2 ^ (E + t) := by
    intro t
    exact pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (Nat.le_add_right E t)
  let U : ℕ → ℕ := fun t => 2 ^ (E + t)
  let V : ℕ → ℕ := fun t => primorial P * 2 ^ (E + t)
  have hexp_ne : ∀ t, E + t ≠ 0 := by intro t; omega
  have hU_gt : ∀ t, M < U t := by
    intro t
    exact lt_of_lt_of_le hpow_gt (hpow_mono t)
  have hV_gt : ∀ t, M < V t := by
    intro t
    have hle : U t ≤ V t := by
      dsimp [U, V]
      exact Nat.le_mul_of_pos_left _ hprim_pos
    exact lt_of_lt_of_le (hU_gt t) hle
  have hU_pos : ∀ t, 0 < U t := by intro t; exact pow_pos (by norm_num) _
  have hV_pos : ∀ t, 0 < V t := by
    intro t; dsimp [V]; positivity
  have hV_ne : ∀ t, V t ≠ 0 := by intro t; exact (hV_pos t).ne'
  have hU_ne : ∀ t, U t ≠ 0 := by intro t; exact (hU_pos t).ne'
  have hV_supp : ∀ t, (V t).primeFactors = P.primesLE := by
    intro t
    exact primeFactors_primorial_mul_pow_two hPprime (hexp_ne t)
  have hU_supp : ∀ t, (U t).primeFactors = {2} := by
    intro t
    exact primeFactors_pow_two (hexp_ne t)
  have hzpos : 0 < x k := hpos k le_rfl
  have hzleM : x k ≤ M := hxleM k le_rfl
  have hz_sub : (x k).primeFactors ⊆ P.primesLE := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr
    rcases hr with ⟨hrprime, hrdvd, _⟩
    have hrle : r ≤ x k := Nat.le_of_dvd hzpos hrdvd
    exact (Nat.mem_primesLE).2 ⟨by omega, hrprime⟩
  have hP_not_z : P ∉ (x k).primeFactors := by
    intro hmem
    rw [Nat.mem_primeFactors] at hmem
    rcases hmem with ⟨_, hPdvd, _⟩
    have hPle : P ≤ x k := Nat.le_of_dvd hzpos hPdvd
    omega
  have hssub : (x k).primeFactors ⊂ P.primesLE := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hz_sub, ?_⟩
    intro heq
    exact hP_not_z (by rw [heq]; exact hPmem)
  have hAdj_z_V0 : Adj (x k) (V 0) := by
    constructor
    · have hlt : (x k).primeFactors.card < (V 0).primeFactors.card := by
        rw [hV_supp 0]
        exact Finset.card_lt_card hssub
      omega
    · refine ⟨P, ?_⟩
      have hunion : (x k).primeFactors ∪ (V 0).primeFactors = P.primesLE := by
        rw [hV_supp 0]
        exact Finset.union_eq_right.mpr hz_sub
      exact rad_mul_of_union hzpos.ne' (hV_ne 0) hunion
  have hAdj_VU : ∀ t, Adj (V t) (U t) := by
    intro t
    constructor
    · rw [hV_supp t, hU_supp t, Finset.card_singleton]
      omega
    · refine ⟨P, ?_⟩
      have hunion : (V t).primeFactors ∪ (U t).primeFactors = P.primesLE := by
        rw [hV_supp t, hU_supp t]
        exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.2 h2mem)
      exact rad_mul_of_union (hV_ne t) (hU_ne t) hunion
  have hAdj_UV : ∀ t, Adj (U t) (V (t + 1)) := by
    intro t
    constructor
    · rw [hU_supp t, hV_supp (t + 1), Finset.card_singleton]
      omega
    · refine ⟨P, ?_⟩
      have hunion : (U t).primeFactors ∪ (V (t + 1)).primeFactors = P.primesLE := by
        rw [hU_supp t, hV_supp (t + 1)]
        exact Finset.union_eq_right.mpr (Finset.singleton_subset_iff.2 h2mem)
      exact rad_mul_of_union (hU_ne t) (hV_ne (t + 1)) hunion
  let tail : ℕ → ℕ := fun d => if d % 2 = 0 then V (d / 2) else U (d / 2)
  have htail_gt : ∀ d, M < tail d := by
    intro d
    dsimp [tail]
    split_ifs
    · exact hV_gt _
    · exact hU_gt _
  have hpow_inj : Function.Injective (fun n : ℕ => 2 ^ n) :=
    Nat.pow_right_injective (a := 2) (by norm_num)
  have hV_inj : Function.Injective V := by
    intro t s h
    dsimp [V] at h
    have h' := mul_left_cancel₀ hprim_ne h
    have heq : E + t = E + s := hpow_inj h'
    omega
  have hU_inj : Function.Injective U := by
    intro t s h
    dsimp [U] at h
    have heq : E + t = E + s := hpow_inj h
    omega
  have hVU_ne : ∀ t s, V t ≠ U s := by
    intro t s h
    have hsupp : P.primesLE = ({2} : Finset ℕ) := by
      rw [← hV_supp t, h, hU_supp s]
    have : P ∈ ({2} : Finset ℕ) := by
      rw [← hsupp]; exact hPmem
    simp at this
    omega
  have htail_adj : ∀ d, Adj (tail d) (tail (d + 1)) := by
    intro d
    have hmod : d % 2 = 0 ∨ d % 2 = 1 := Nat.mod_two_eq_zero_or_one d
    rcases hmod with h0 | h1
    · have hd_eq : d = 2 * (d / 2) := by
        have := Nat.div_add_mod d 2
        omega
      have hnext1 : (d + 1) % 2 = 1 := by omega
      have htaild : tail d = V (d / 2) := by
        dsimp [tail]; rw [if_pos h0]
      have hnext_ne : (d + 1) % 2 ≠ 0 := by omega
      have htailnext : tail (d + 1) = U (d / 2) := by
        dsimp [tail]; rw [if_neg hnext_ne]
        congr 1
        omega
      rw [htaild, htailnext]
      exact hAdj_VU (d / 2)
    · have hd_eq : d = 2 * (d / 2) + 1 := by
        have := Nat.div_add_mod d 2
        omega
      have hnext0 : (d + 1) % 2 = 0 := by omega
      have hne : d % 2 ≠ 0 := by omega
      have htaild : tail d = U (d / 2) := by
        dsimp [tail]; rw [if_neg hne]
      have htailnext : tail (d + 1) = V (d / 2 + 1) := by
        dsimp [tail]; rw [if_pos hnext0]
        congr 1
        omega
      rw [htaild, htailnext]
      exact hAdj_UV (d / 2)
  let f : ℕ → ℕ := fun i => if i ≤ k then x i else tail (i - (k + 1))
  have hf_prefix : ∀ i, i ≤ k → f i = x i := by
    intro i hi
    dsimp [f]
    rw [if_pos hi]
  have hf_pos : ∀ i, 0 < f i := by
    intro i
    dsimp [f]
    split_ifs with hi
    · exact hpos i hi
    · exact lt_of_le_of_lt (Nat.zero_le M) (htail_gt (i - (k + 1)))
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hi : i ≤ k
    · by_cases hj : j ≤ k
      · have hxeq : x i = x j := by
          rw [← hf_prefix i hi, ← hf_prefix j hj]; exact hij
        exact hinj i j hi hj hxeq
      · exfalso
        have hi_val : f i = x i := hf_prefix i hi
        have hj_val : f j = tail (j - (k + 1)) := by dsimp [f]; rw [if_neg hj]
        have hxM : x i ≤ M := hxleM i hi
        have htM : M < tail (j - (k + 1)) := htail_gt _
        omega -- hij gives x i = tail...
    · by_cases hj : j ≤ k
      · exfalso
        have hi_val : f i = tail (i - (k + 1)) := by dsimp [f]; rw [if_neg hi]
        have hj_val : f j = x j := hf_prefix j hj
        have hxM : x j ≤ M := hxleM j hj
        have htM : M < tail (i - (k + 1)) := htail_gt _
        omega
      · have hi_val : f i = tail (i - (k + 1)) := by dsimp [f]; rw [if_neg hi]
        have hj_val : f j = tail (j - (k + 1)) := by dsimp [f]; rw [if_neg hj]
        have htail_eq : tail (i - (k + 1)) = tail (j - (k + 1)) := by
          rw [← hi_val, ← hj_val]; exact hij
        set di := i - (k + 1)
        set dj := j - (k + 1)
        have hdi : k + 1 ≤ i := by omega
        have hdj : k + 1 ≤ j := by omega
        have hdi_mod : di = i - (k + 1) := rfl
        have hdj_mod : dj = j - (k + 1) := rfl
        -- split parities of di,dj
        have hmi : di % 2 = 0 ∨ di % 2 = 1 := Nat.mod_two_eq_zero_or_one di
        have hmj : dj % 2 = 0 ∨ dj % 2 = 1 := Nat.mod_two_eq_zero_or_one dj
        rcases hmi with hi0 | hi1
        · rcases hmj with hj0 | hj1
          · have hVe : V (di / 2) = V (dj / 2) := by
              simpa [tail, hi0, hj0] using htail_eq
            have hdiv := hV_inj hVe
            have hdi_eq : di = 2 * (di / 2) := by
              have := Nat.div_add_mod di 2; omega
            have hdj_eq : dj = 2 * (dj / 2) := by
              have := Nat.div_add_mod dj 2; omega
            omega
          · have hEq : V (di / 2) = U (dj / 2) := by
              simpa [tail, hi0, hj1] using htail_eq
            exact absurd hEq (hVU_ne _ _)
        · rcases hmj with hj0 | hj1
          · have hEq : U (di / 2) = V (dj / 2) := by
              simpa [tail, hi1, hj0] using htail_eq
            exact absurd hEq.symm (hVU_ne _ _)
          · have hUe : U (di / 2) = U (dj / 2) := by
              simpa [tail, hi1, hj1] using htail_eq
            have hdiv := hU_inj hUe
            have hdi_eq : di = 2 * (di / 2) + 1 := by
              have := Nat.div_add_mod di 2; omega
            have hdj_eq : dj = 2 * (dj / 2) + 1 := by
              have := Nat.div_add_mod dj 2; omega
            omega
  have hf_adj : ∀ i, Adj (f i) (f (i + 1)) := by
    intro i
    by_cases hik : i < k
    · have hi_le : i ≤ k := by omega
      have hi1_le : i + 1 ≤ k := by omega
      rw [hf_prefix i hi_le, hf_prefix (i + 1) hi1_le]
      exact hadj i hik
    · by_cases hik_eq : i = k
      · subst i
        have hk_le : k ≤ k := le_rfl
        have hk1_not : ¬ (k + 1 ≤ k) := by omega
        have hfk : f k = x k := hf_prefix k hk_le
        have hfk1 : f (k + 1) = V 0 := by
          dsimp [f]
          rw [if_neg hk1_not]
          have hsub : k + 1 - (k + 1) = 0 := by omega
          rw [hsub]
          dsimp [tail]
        rw [hfk, hfk1]
        exact hAdj_z_V0
      · have hik_gt : k < i := by omega
        have hi_not : ¬ (i ≤ k) := by omega
        have hi1_not : ¬ (i + 1 ≤ k) := by omega
        have hfi : f i = tail (i - (k + 1)) := by dsimp [f]; rw [if_neg hi_not]
        have hfi1 : f (i + 1) = tail (i + 1 - (k + 1)) := by
          dsimp [f]; rw [if_neg hi1_not]
        have hsub : i + 1 - (k + 1) = (i - (k + 1)) + 1 := by omega
        rw [hfi, hfi1, hsub]
        exact htail_adj (i - (k + 1))
  refine ⟨f, ⟨hf_pos, hf_inj, hf_adj⟩, hf_prefix⟩

/-- Greedy minimality: any unused positive adjacent candidate bounds the next term. -/
lemma next_le_of_adj_unused {a : ℕ → ℕ} (ha : IsLexEarliest a) {n m : ℕ}
    (hm : 0 < m) (hadj : Adj (a n) m) (hunused : ∀ i ≤ n, a i ≠ m) :
    a (n + 1) ≤ m := by
  let x : ℕ → ℕ := fun i => if i = n + 1 then m else a i
  have hx_pos : ∀ i, i ≤ n + 1 → 0 < x i := by
    intro i hi
    dsimp [x]
    split_ifs with heq
    · exact hm
    · exact ha.1.1 i
  have hx_inj : ∀ i j, i ≤ n + 1 → j ≤ n + 1 → x i = x j → i = j := by
    intro i j hi hj hEq
    dsimp [x] at hEq
    by_cases hin : i = n + 1
    · subst i
      by_cases hjn : j = n + 1
      · subst j; rfl
      · rw [if_pos rfl, if_neg hjn] at hEq
        have hjle : j ≤ n := by omega
        exact absurd hEq.symm (hunused j hjle)
    · by_cases hjn : j = n + 1
      · subst j
        rw [if_neg hin, if_pos rfl] at hEq
        have hile : i ≤ n := by omega
        exact absurd hEq (hunused i hile)
      · rw [if_neg hin, if_neg hjn] at hEq
        exact ha.1.2.1 hEq
  have hx_adj : ∀ i, i < n + 1 → Adj (x i) (x (i + 1)) := by
    intro i hi
    by_cases hlast : i = n
    · subst i
      have hx_n : x n = a n := by dsimp [x]; rw [if_neg (by omega)]
      have hx_n1 : x (n + 1) = m := by dsimp [x]; rw [if_pos rfl]
      rw [hx_n, hx_n1]; exact hadj
    · have hx_i : x i = a i := by dsimp [x]; rw [if_neg (by omega)]
      have hx_i1 : x (i + 1) = a (i + 1) := by dsimp [x]; rw [if_neg (by omega)]
      rw [hx_i, hx_i1]
      exact ha.1.2.2 i
  obtain ⟨f, hfvalid, hfx⟩ := exists_valid_extension (n + 1) x hx_pos hx_inj hx_adj
  have hm_mem : m ∈ {v | ∃ f, Valid f ∧ (∀ i < n + 1, f i = a i) ∧ f (n + 1) = v} := by
    refine ⟨f, hfvalid, ?_, ?_⟩
    · intro i hi
      have hle : i ≤ n + 1 := by omega
      rw [hfx i hle]
      dsimp [x]
      rw [if_neg (by omega)]
    · rw [hfx (n + 1) le_rfl]
      dsimp [x]
      rw [if_pos rfl]
  have hmin := ha.2 (n + 1)
  have hle : sInf {v | ∃ f, Valid f ∧ (∀ i < n + 1, f i = a i) ∧ f (n + 1) = v} ≤ m :=
    Nat.sInf_le hm_mem
  omega

/-- LeadBound gives the "primes appear in increasing order" half. -/
lemma order_of_lead {a : ℕ → ℕ} (ha : IsLexEarliest a) (hlead : LeadBound a) :
    ∀ i j, (a i).Prime → (a j).Prime → a i < a j → i < j := by
  intro i j hpi hpj hlt
  have hmem : a j ∈ (a j).primeFactors := prime_mem_self hpj
  obtain ⟨i', hi'le, hi'eq⟩ := hlead j (a j) hmem (a i) hpi hlt
  have hii' : i' = i := ha.1.2.1 hi'eq
  rw [hii'] at hi'le
  have hne : i ≠ j := by
    intro hEq
    subst j
    omega
  omega

/-- AdjRecurs gives the surjectivity/permutation half. -/
lemma surj_of_adjrecurs {a : ℕ → ℕ} (ha : IsLexEarliest a) (hrec : AdjRecurs a) :
    ∀ m, 1 ≤ m → ∃ i, a i = m := by
  intro m hm
  by_contra hno
  push_neg at hno
  have hstep : ∀ N, ∃ j, N ≤ j ∧ m < a j ∧ Adj (a j) m := fun N => hrec m hm N
  let step : ℕ → ℕ := fun N => Classical.choose (hstep N)
  have hstep_spec : ∀ N, N ≤ step N ∧ m < a (step N) ∧ Adj (a (step N)) m := by
    intro N
    dsimp [step]
    exact Classical.choose_spec (hstep N)
  let j : ℕ → ℕ := fun t => Nat.rec (step 0) (fun _ prev => step (prev + 1)) t
  have hj_succ : ∀ t, j (t + 1) = step (j t + 1) := by intro t; rfl
  have hj_strict : StrictMono j := by
    apply strictMono_nat_of_lt_succ
    intro t
    rw [hj_succ]
    have := (hstep_spec (j t + 1)).1
    omega
  have hj_spec : ∀ t, m < a (j t) ∧ Adj (a (j t)) m := by
    intro t
    induction t with
    | zero =>
        have := hstep_spec 0
        exact ⟨this.2.1, this.2.2⟩
    | succ t ih =>
        rw [hj_succ]
        have := hstep_spec (j t + 1)
        exact ⟨this.2.1, this.2.2⟩
  let b : ℕ → ℕ := fun t => a (j t + 1)
  have hb_mem : ∀ t ∈ Finset.range m, b t ∈ Finset.Ico 1 m := by
    intro t ht
    have ht_lt : t < m := Finset.mem_range.1 ht
    have hpos : 0 < b t := ha.1.1 _
    have hadj_t : Adj (a (j t)) m := (hj_spec t).2
    have hunused : ∀ i ≤ j t, a i ≠ m := fun i _ => hno i
    have hle : a (j t + 1) ≤ m := next_le_of_adj_unused ha (by omega) hadj_t hunused
    have hne : a (j t + 1) ≠ m := hno (j t + 1)
    have hlt : b t < m := by dsimp [b]; omega
    exact Finset.mem_Ico.2 ⟨by omega, hlt⟩
  have hb_inj : Set.InjOn b (Finset.range m) := by
    intro t ht s hs hEq
    have h1 : j t + 1 = j s + 1 := ha.1.2.1 hEq
    have h2 : j t = j s := by omega
    exact hj_strict.injective h2
  have hcard_img : ((Finset.range m).image b).card = m := by
    rw [Finset.card_image_of_injOn hb_inj]
    simp
  have hsub_img : (Finset.range m).image b ⊆ Finset.Ico 1 m := by
    intro v hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨t, ht, rfl⟩
    exact hb_mem t ht
  have hcard_le : m ≤ (Finset.Ico 1 m).card := by
    have h0 : ((Finset.range m).image b).card ≤ (Finset.Ico 1 m).card :=
      Finset.card_le_card hsub_img
    rwa [hcard_img] at h0
  have hcard_ico : (Finset.Ico 1 m).card = m - 1 := by
    rw [Nat.card_Ico]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375281.main := by
  intro h1 h2 a ha
  exact ⟨surj_of_adjrecurs ha (h2 a ha), order_of_lead ha (h1 a ha)⟩

end OMA.R_oeis_a375281_R1
