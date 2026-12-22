import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H3.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H3.R1.H1
-- Credit: @Falcury

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H3_R1_H1_R2

/- The harmonic envelope below strengthens an earlier convolution estimate.
Use the compulsory factor two *together* with a repeated odd divisor.
This pays for working in the branch containing 3. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c42791cfa93119b3cbf8759080a63b497537a761/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R3.H2.R1.H2.R1.H2.lean#L86-L409 (via LTS Wiki)
/- Reciprocal sums of finite sets of smooth integers with prescribed divisors. -/

namespace SmoothSum
open Finset

private theorem convolution {T S W : Finset ℕ}
    (cover : ∀ n∈T, ∃ z∈S, ∃ w∈W, z*w=n) :
    (∑ n∈T, 1/(n:ℚ)) ≤ (∑ z∈S, 1/(z:ℚ)) * (∑ w∈W, 1/(w:ℚ)) := by
  let multiply (a : ℕ × ℕ) := a.1*a.2
  have sub : T ⊆ (S ×ˢ W).image multiply := by
    intro n hn
    obtain ⟨z,hz,w,hw,eq⟩ := cover n hn
    exact mem_image.mpr ⟨(z,w), mem_product.mpr ⟨hz,hw⟩,eq⟩
  calc
    _ ≤ ∑ n∈(S ×ˢ W).image multiply, 1/(n:ℚ) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ a∈S ×ˢ W, 1/(multiply a:ℚ) :=
      sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = _ := by simp only [sum_product, multiply,Nat.cast_mul,one_div,mul_inv_rev]
                rw [sum_mul]
                apply sum_congr rfl
                intro z _
                rw [mul_sum]
                apply sum_congr rfl
                intro w _
                ring

private theorem cofactor {n z N : ℕ} {G : Finset ℕ} (hn : 0<n) (hN : n≤N)
    (sm : n.primeFactors ⊆ G) (dvd : z∣n) :
    ∃ w ∈ (Icc 1 N).filter (fun k : ℕ => k.primeFactors ⊆ G), z*w=n := by
  obtain ⟨w,hw⟩ := dvd
  have wp : 0<w := by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at hw; omega
  have wd : w∣n := hw ▸ dvd_mul_left w z
  exact ⟨w,mem_filter.mpr ⟨mem_Icc.mpr ⟨wp,(Nat.le_of_dvd hn wd).trans hN⟩,
    (Nat.primeFactors_mono wd hn.ne').trans sm⟩,hw.symm⟩

theorem envelope (G : Finset ℕ) (N : ℕ) (hg : (∑ z∈G, 1/(z:ℚ)) ≤ 7/13) :
    (∑ n∈(Icc 1 N).filter (fun n : ℕ => n.primeFactors ⊆ G), 1/(n:ℚ)) ≤ 13/6 := by
  let W := (Icc 1 N).filter (fun n : ℕ => n.primeFactors ⊆ G)
  change (∑ n∈W, 1/(n:ℚ)) ≤ _
  have unwound : (∑ n∈W.erase 1, 1/(n:ℚ)) ≤ (∑ z∈G, 1/(z:ℚ))*(∑ n∈W,1/(n:ℚ)) := by
    apply convolution
    intro n hn
    obtain ⟨ne,mem⟩ := mem_erase.mp hn
    obtain ⟨bounds,sm⟩ := mem_filter.mp mem
    obtain ⟨pos,le⟩ := mem_Icc.mp bounds
    have divisor := Nat.minFac_dvd n
    exact ⟨n.minFac,sm ((Nat.minFac_prime ne).mem_primeFactors divisor (by omega)),
      cofactor pos le sm divisor⟩
  have incl : (∑n∈W,1/(n:ℚ)) ≤ 1+(∑n∈W.erase 1,1/(n:ℚ)) := by
    by_cases contains : 1 ∈ W
    · rw [← add_sum_erase W (fun n : ℕ => 1/(n:ℚ)) contains]
      norm_num
    · rw [erase_eq_of_notMem contains]; linarith
  have upper := unwound.trans (mul_le_mul_of_nonneg_right hg (sum_nonneg (fun _ _ => by positivity)))
  linarith

/-- Each integer in the sum has at least one divisor in the smaller set.
The generator set can include 2, and the estimate is uniform in the
largest element of the finite support. -/
theorem charged_sum {G S T : Finset ℕ} (hg : (∑ z∈G, 1/(z:ℚ)) ≤ 7/13)
    (hs : (∑ z∈S, 1/(z:ℚ)) ≤ 1/52) (pos : ∀ n∈T, 0<n)
    (smooth : ∀ n∈T, n.primeFactors ⊆ G) (hit : ∀ n∈T, ∃ z∈S, z∣n) :
    (∑ n∈T, 1/(n:ℚ)) ≤ 1/24 := by
  let N := T.sup id
  let W := (Icc 1 N).filter (fun n : ℕ => n.primeFactors ⊆ G)
  have factors : (∑ n∈T, 1/(n:ℚ)) ≤ (∑ z∈S, 1/(z:ℚ)) * (∑ w∈W, 1/(w:ℚ)) := by
    apply convolution
    intro n hn
    obtain ⟨z,hz,dvd⟩ := hit n hn
    exact ⟨z,hz,cofactor (pos n hn) (le_sup (f:=id) hn) (smooth n hn) dvd⟩
  have cap : (∑ w∈W, 1/(w:ℚ)) ≤ 13/6 := envelope G N hg
  exact factors.trans ((mul_le_mul hs cap (sum_nonneg (fun _ _ => by positivity))
    (by norm_num)).trans (by norm_num))

end SmoothSum

namespace LeafBounds

open Finset

private theorem product_lower (L : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ p ∈ L, 0 ≤ f p ∧ f p ≤ 1) :
    1 - ∑ p ∈ L, f p ≤ ∏ p ∈ L, (1 - f p) := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert p L hp ih =>
    have hp' := hf p (mem_insert_self _ _)
    have hL (q) (hq : q ∈ L) := hf q (mem_insert_of_mem hq)
    have hsum : 0 ≤ ∑ q ∈ L, f q := sum_nonneg (fun q hq ↦ (hL q hq).1)
    rw [sum_insert hp, prod_insert hp]
    calc
      _ ≤ (1 - f p) * (1 - ∑ q ∈ L, f q) := by nlinarith [mul_nonneg hp'.1 hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hL) (by linarith)

theorem leaves {S L : Finset ℕ} (nos2 : 2 ∉ S)
    (small : (∑ z ∈ S, (1 : ℚ) / z) ≤ 1 / 26)
    (pr : ∀ p ∈ L, p.Prime ∧ p ≠ 2)
    (leaf : ∀ p ∈ L, ∀ c, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ S)
    (charged : ∀ p ∈ L, (p+1) / 2^(p+1).factorization 2 ≠ 1) :
    (∏ p ∈ L, (((p : ℚ) + 1) / ((p : ℚ) - 1))) ≤ 12 / 11 := by
  classical
  let T := L.image (fun p ↦ p + 1)
  have hg : (∑ z ∈ insert 2 S, (1 : ℚ)/z) ≤ 7 / 13 := by
    rw [sum_insert nos2]
    norm_num [one_div] at small ⊢
    linarith
  have mass : (∑ n ∈ T, 1/(n : ℚ)) ≤ 1/24 := by
    have doubled : (∑ z ∈ S.image (fun r => (2*r : ℕ)), (1:ℚ)/(z:ℚ)) ≤ 1/52 := by
      rw [sum_image (fun x _ y _ h => by omega)]
      have e : (∑ r ∈ S, (1:ℚ)/↑(2*r)) = (1/2:ℚ) * (∑ r ∈ S, (1:ℚ)/r) := by
        rw [mul_sum]
        refine sum_congr rfl fun r _ => ?_
        push_cast
        ring
      rw [e]
      linarith
    apply SmoothSum.charged_sum hg doubled
    · intro n hn
      obtain ⟨p, _, rfl⟩ := mem_image.mp hn
      omega
    · intro n hn c hc
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      obtain ⟨cprime, dvd, _⟩ := Nat.mem_primeFactors.mp hc
      by_cases h : c = 2
      · simp [h]
      · exact mem_insert_of_mem (leaf p hp c cprime h dvd)
    · intro n hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      let u := (p+1) / 2^(p+1).factorization 2
      have hu : u ≠ 1 := charged p hp
      have hdiv : u.minFac ∣ p+1 := (Nat.minFac_dvd u).trans (Nat.ordCompl_dvd _ _)
      have hodd : u.minFac ≠ 2 := by
        intro h
        have bad : 2 ∣ u := by simpa only [h] using Nat.minFac_dvd u
        exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p) bad
      have htwo : 2 ∣ p+1 := by
        rcases (pr p hp).1.eq_two_or_odd with h | h
        · exact ((pr p hp).2 h).elim
        · omega
      have cop := (Nat.coprime_primes Nat.prime_two (Nat.minFac_prime hu)).mpr (Ne.symm hodd)
      exact ⟨2*u.minFac, mem_image.mpr ⟨u.minFac,
        leaf p hp _ (Nat.minFac_prime hu) hodd hdiv, rfl⟩, cop.mul_dvd_of_dvd_of_dvd htwo hdiv⟩
  have hmass : (∑ p ∈ L, 1/((p:ℚ)+1)) ≤ 1/24 := by
    dsimp [T] at mass
    rw [sum_image (fun x _ y _ h ↦ by omega)] at mass
    simpa using mass
  let f (p : ℕ) : ℚ := 2 / ((p:ℚ)+1)
  have hsum : (∑ p ∈ L, f p) ≤ 1/12 := by
    have h : (∑ p ∈ L, f p) = 2 * ∑ p ∈ L, 1/((p:ℚ)+1) := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ ↦ by dsimp [f]; ring
    linarith
  have hpgt (p) (hp : p ∈ L) : 1 < (p : ℚ) := by exact_mod_cast (pr p hp).1.one_lt
  have hlo := product_lower L f (fun p hp ↦ ⟨by dsimp [f]; positivity, by
    dsimp [f]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [hpgt p hp]⟩)
  have h19 : (11/12 : ℚ) ≤ ∏ p ∈ L, (1-f p) := by linarith
  have hnon : 0 ≤ ∏ p ∈ L, (((p : ℚ)+1)/((p : ℚ)-1)) :=
    prod_nonneg fun p hp ↦ div_nonneg (by positivity) (by linarith [hpgt p hp])
  have hmul := mul_le_mul_of_nonneg_left h19 hnon
  rw [← prod_mul_distrib] at hmul
  have cancel (p) (hp : p ∈ L) : (((p : ℚ)+1)/((p : ℚ)-1)) * (1-f p) = 1 := by
    dsimp [f]
    field_simp [ne_of_gt (show 0 < (p:ℚ)-1 by linarith [hpgt p hp])]
    ring
  rw [prod_eq_one cancel] at hmul
  linarith

end LeafBounds

namespace UnitaryBalance
open Finset

private theorem product_estimate (S : Finset ℕ) (f : ℕ → ℚ)
    (pos : ∀ z ∈ S, 0 ≤ f z) :
    (∏ z ∈ S,(1+f z)) * (1-∑ z ∈ S,f z) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have p (z : ℕ) (hz : z∈S) := pos z (mem_insert_of_mem hz)
    have fa := pos a (mem_insert_self _ _)
    have P : 0 ≤ ∏ z ∈ S,(1+f z) := prod_nonneg fun z hz => by linarith [p z hz]
    have A := sum_nonneg p
    rw [prod_insert ha,sum_insert ha]
    have unscaled : (1+f a)*(1-(f a+∑ z ∈ S,f z)) ≤ 1-∑ z ∈ S,f z := by
      nlinarith [mul_nonneg fa A, sq_nonneg (f a)]
    have scaled := mul_le_mul_of_nonneg_left unscaled P
    calc
      _ = (∏ z ∈ S,(1+f z))*((1+f a)*(1-(f a+∑ z ∈ S,f z))) := by ring
      _ ≤ _ := scaled.trans (ih p)

private theorem repeated_product {S : Finset ℕ}
    (small : (∑ z∈S, (1:ℚ)/z) ≤ 1/26) :
    (∏ z∈S,(1+1/(z:ℚ)^2)) ≤ 676/675 := by
  have sq : (∑ z∈S, (1:ℚ)/(z:ℚ)^2) ≤ 1/676 := by
    calc
      _ ≤ ∑ z∈S, (1:ℚ)/z * (1/26) := by
        refine sum_le_sum fun z hz => ?_
        have h : (1:ℚ)/z ≤ 1/26 :=
          (single_le_sum (f := fun i : ℕ => (1:ℚ)/i) (fun _ _ => by positivity) hz).trans small
        rw [show (1:ℚ)/(z:ℚ)^2 = (1:ℚ)/z * (1/z) by ring]
        exact mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ 1/676 := by rw [← sum_mul]; linarith
  have bounded := product_estimate S (fun z => (1:ℚ)/z^2) (fun _ _ => by positivity)
  have nonneg : 0 ≤ ∏ z∈S,(1+1/(z:ℚ)^2) := prod_nonneg fun _ _ => by positivity
  have scaled := mul_le_mul_of_nonneg_left
    (show (675:ℚ)/676 ≤ 1-∑ z∈S,(1:ℚ)/z^2 by linarith) nonneg
  linarith

private theorem pressure_with_smooth {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (small : (∑ z∈S,(1:ℚ)/z) ≤ 1/26)
    (hm : 10 ≤ n.factorization 2)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S →
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ∀ c ∈ n.primeFactors, c ≠ 2 → c ∉ S →
      c ∣ p + 1 → β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    (2:ℚ) ≤ 1025/1024*(676/675)*((12/11)*((β 3*β 7*β 31*β 127)*(2048/2047))) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  -- the balance equation with kernel supported on S
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos : 0 < n.factorization r :=
      hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hs
  obtain ⟨P, hPd⟩ : ∃ P : Finset ℕ,
      P = (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S) := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M : Finset ℕ,
      M = (n.primeFactors.erase 2).filter (fun r => r ∈ S) := ⟨_, rfl⟩
  rw [← hPd, ← hMd] at E
  have memP : ∀ p, p ∈ P ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S := by
    intro p
    rw [hPd, Finset.mem_filter, Finset.mem_erase]
    tauto
  have memM : ∀ z, z ∈ M ↔ z ∈ n.primeFactors ∧ z ≠ 2 ∧ z ∈ S := by
    intro z
    rw [hMd, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors ((memP p).mp hp).1, ((memP p).mp hp).2.1⟩
  have hMmem : ∀ z ∈ M, z.Prime ∧ z ∈ S ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨hzpf, -, hzS⟩ := (memM z).mp hz
    exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzS,
      (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hzpf)⟩
  obtain ⟨K, hKd⟩ : ∃ K : ℕ, K = ∏ z ∈ M, z ^ n.factorization z := ⟨_, rfl⟩
  obtain ⟨K', hK'd⟩ : ∃ K' : ℕ, K' = ∏ z ∈ M, (1 + z ^ n.factorization z) := ⟨_, rfl⟩
  rw [← hKd, ← hK'd] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S := fun c hc hd => by
    rw [hKd] at hd
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hK0 : 0 < K := by
    rw [hKd]
    exact Finset.prod_pos fun z hz => pow_pos (hMmem z hz).1.pos _
  have hB' : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => by
      obtain ⟨a1, a2, a3⟩ := (memP p).mp hp
      exact hB p a1 a2 a3
  have h4' : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c :=
    fun p hp c hc hcp _ hne => by
      obtain ⟨a1, a2, a3⟩ := (memP p).mp hp
      obtain ⟨b1, b2, b3⟩ := (memP c).mp hc
      exact h4 p a1 a2 a3 c b1 b2 b3 hcp hne
  obtain ⟨L, hLP, hLleaf, hpress⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen hP hK hK0 E β hB' h4'
  -- the leaves
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB' p hp).1]
  have hsplit := Finset.prod_filter_mul_prod_filter_not L
    (fun x => (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ x ∈ L.filter (fun x => (x+1)/2^(x+1).factorization 2 ≠ 1), β x ≤ 12/11 := by
    let C := L.filter (fun x => (x+1)/2^(x+1).factorization 2 ≠ 1)
    have incl : C⊆L := filter_subset _ _
    have no2 : 2∉S := fun h => ((hS 2).mp h).2.1 rfl
    change (∏ x ∈ C, β x) ≤ _
    exact (prod_le_prod (fun x hx => (hβpos x (hLP (incl hx))).le)
      (fun x hx => (hB' x (hLP (incl hx))).2)).trans
      (LeafBounds.leaves no2 small (fun x hx => hP x (hLP (incl hx)))
        (fun x hx => hLleaf x (incl hx)) (fun x hx => (mem_filter.mp hx).2))
  have hmleaves : ∏ x ∈ L.filter (fun x => ¬ (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.mersenne_bound β _
      (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => ?_)
      (fun x hx => ⟨hβpos x (hLP (Finset.mem_filter.mp hx).1),
        (hB' x (hLP (Finset.mem_filter.mp hx).1)).2⟩) h1
    obtain ⟨hxL, hzd⟩ := Finset.mem_filter.mp hx
    have h1' : (x + 1) / 2 ^ (x + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (x + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(x + 1).factorization 2, hmul.symm⟩
  have hprodL : ∏ x ∈ L, β x ≤ (12/11)*((β 3*β 7*β 31*β 127)*(2048/2047)) := by
    rw [←hsplit]
    exact mul_le_mul hzleaves hmleaves
      (prod_nonneg (fun x hx => (hβpos x (hLP (mem_filter.mp hx).1)).le)) (by norm_num)
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hX0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hratio : (K' : ℚ) / K ≤ ∏ z ∈ S, (1 + 1 / (z : ℚ)^2) := by
    rw [hKd, hK'd]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
      (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
        (fun z _ => by positivity)
        (fun z _ _ => by
          have : (0 : ℚ) ≤ 1 / (z : ℚ)^2 := by positivity
          linarith))
    · positivity
    · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
      have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
      have he2 := (hzp.pow_dvd_iff_le_factorization hn0).mp ((hS z).mp hzN).2.2
      have hpow : (z : ℚ)^2 ≤ (z : ℚ)^n.factorization z := pow_le_pow_right₀ hz1 he2
      have hzpos : (0 : ℚ) < z := by linarith
      rw [div_le_iff₀ (by positivity)]
      have : 1 / (z : ℚ)^2 * (z : ℚ)^n.factorization z ≥ 1 := by
        rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      nlinarith
  have hT : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have h2' : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1 / (2 : ℚ) ^ 10 :=
      one_div_le_one_div_of_le (by positivity) h2'
    norm_num at this ⊢
    linarith
  exact hpress.trans (mul_le_mul
    (mul_le_mul hT (hratio.trans (repeated_product small)) hX0 (by norm_num))
    hprodL (prod_nonneg fun x hx => (hβpos x (hLP hx)).le) (by norm_num))

end UnitaryBalance

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti one_add_le_B)

/-- The first three odd candidates for a source of 13 are 25, 51, 77. -/
lemma source13 {p : ℕ} (h : Nat.Prime p) (h2 : p ≠ 2) (hd : 13 ∣ p+1) :
    103 ≤ p := by
  have odd := h.eq_two_or_odd.resolve_left h2
  have e : p ≠ 25 := fun t => (by decide : ¬ Nat.Prime 25) (t ▸ h)
  have f : p ≠ 51 := fun t => (by decide : ¬ Nat.Prime 51) (t ▸ h)
  have g : p ≠ 77 := fun t => (by decide : ¬ Nat.Prime 77) (t ▸ h)
  omega

/- At 3 the only possible simple source is 257. At 7, a source below
27 must be 13. The gain at 13 therefore propagates down to 7. -/
set_option maxHeartbeats 1400000 in
lemma mass257 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hu : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 257)
    (hm : 10 ≤ n.factorization 2) :
    (1:ℚ)/26 < ∑ z ∈ S, (1:ℚ)/z := by
  by_contra! hsmall
  let β (p : ℕ) : ℚ := if p = 3 then 4/3 * (258/256) else
    if p = 7 then 8/7 * (14/13 * (104/102)) else
    if p = 13 then 14/13 * (104/102) else ((p:ℚ)+1)/((p:ℚ)-1)
  have bounds (p) (hp : p ∈ n.primeFactors) :
      1 + 1 / (p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h3 : p = 3
    · norm_num [β,h3]
    by_cases h7 : p = 7
    · norm_num [β,h7]
    by_cases h13 : p = 13
    · norm_num [β,h13]
    simp only [β, if_neg h3, if_neg h7, if_neg h13]
    exact ⟨one_add_le_B (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩
  have pressure := UnitaryBalance.pressure_with_smooth hn hS hsmall hm β
    (fun p hp _ _ => bounds p hp) (by
      intro p hp hp2 hpS c _ _ _ hd hne
      have pr := Nat.prime_of_mem_primeFactors hp
      have odd := pr.eq_two_or_odd.resolve_left hp2
      by_cases h3 : c = 3
      · subst c
        have hpos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
        have hlt : ¬ 2 ≤ n.factorization p := fun h =>
          hpS ((hS p).mpr ⟨pr,hp2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
        have eq := hu p hp (by omega) (by omega)
        norm_num [eq, β]
      by_cases h7 : c = 7
      · subst c
        by_cases he : p = 13
        · norm_num [β,he]
        have hl : 27 ≤ p := by omega
        have hb := (bounds p hp).2.trans (B_anti (a:=27) (by decide) hl)
        have hc : β 7 = 8/7 * (14/13 * (104/102)) := by norm_num [β]
        rw [hc]
        norm_num at hb ⊢
        linarith
      by_cases h13 : c = 13
      · subst c
        have hb := (bounds p hp).2.trans (B_anti (a:=103) (by decide) (source13 pr hp2 hd))
        have hc : β 13 = 14/13 * (104/102) := by norm_num [β]
        rw [hc]
        norm_num at hb ⊢
        linarith
      exact (hne (by simp [β,h3,h7,h13])).elim)
    (by norm_num [β])
  norm_num [β] at pressure

/-- Even after ignoring primes above 144 times the number of repeated
odd primes, more than 1/32 of reciprocal mass remains. -/
lemma local_mass {S : Finset ℕ} (h : (1:ℚ)/26 < ∑ z ∈ S, (1:ℚ)/z) :
    (1:ℚ)/32 < ∑ z ∈ S.filter (fun z => z ≤ 144 * S.card), (1:ℚ)/z := by
  have hc : 0 < S.card := by
    by_contra! he
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero he)] at h
    norm_num at h
  have hpos : (0:ℚ) < S.card := by exact_mod_cast hc
  let T := S.filter fun z => ¬ z ≤ 144 * S.card
  have ht : (∑ z ∈ T, (1:ℚ)/z) ≤ 1/144 := by
    calc
      _ ≤ ∑ _z ∈ T, (1:ℚ)/(144*S.card) := by
        refine sum_le_sum fun z hz => one_div_le_one_div_of_le (by positivity) ?_
        have hz' : 144 * S.card ≤ z := le_of_lt (not_le.mp (mem_filter.mp hz).2)
        exact_mod_cast hz'
      _ ≤ 1/144 := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_div_iff₀
          (by positivity) (by norm_num)]
        have he : (T.card : ℚ) ≤ S.card := by exact_mod_cast card_filter_le _ _
        linarith
  have he := sum_filter_add_sum_filter_not S (fun z => z ≤ 144 * S.card) (fun z => (1:ℚ)/z)
  unfold T at ht
  linarith

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      q = 257) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 16 = 8 →
    n.primeFactors.card % 2 = 1 → ¬ 257 ∣ padicValNat 2 n → 257 ∉ S →
    (∀ c, c.Prime → c % 3 = 2 → c ≠ 257 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) →
    (1:ℚ)/64 < ∑ z ∈ (S.filter fun z => z ≤ 144 * S.card).filter
      (fun z => z % 3 = 2), (1:ℚ)/z →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      q = 257) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 16 = 8 →
    n.primeFactors.card % 2 = 1 → ¬ 257 ∣ padicValNat 2 n → 257 ∉ S →
    (∀ c, c.Prime → c % 3 = 2 → c ≠ 257 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) →
    (1:ℚ)/64 < ∑ z ∈ (S.filter fun z => z ≤ 144 * S.card).filter
      (fun z => ¬ z % 3 = 2), (1:ℚ)/z →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H3_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 9 (max A B), ?_⟩
  intro n hn S hS hc hnsp h3 he hq hsrc hr ht h16 hpar h257 hns hrest
  by_cases small : padicValNat 2 n ≤ 9
  · omega
  have hm : 10 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; omega
  have mass := local_mass (mass257 hn hS (by
    obtain ⟨q, _, _, _, _, hu, _, _, _, _, rfl⟩ := hq
    exact hu) hm)
  let T := S.filter fun z => z ≤ 144*S.card
  have split := sum_filter_add_sum_filter_not T (fun z => z % 3 = 2) (fun z => (1:ℚ)/z)
  by_cases h : (1:ℚ)/64 < ∑ z ∈ T.filter (fun z => z % 3 = 2), (1:ℚ)/z
  · have := hA n hn S hS hc hnsp h3 he hq hsrc hr ht h16 hpar h257 hns hrest h
    omega
  · have hm' : (1:ℚ)/64 < ∑ z ∈ T.filter (fun z => ¬ z % 3 = 2), (1:ℚ)/z := by
      change (1:ℚ)/32 < ∑ z ∈ T, (1:ℚ)/z at mass
      linarith
    have := hB n hn S hS hc hnsp h3 he hq hsrc hr ht h16 hpar h257 hns hrest hm'
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H3_R1_H1_R2

