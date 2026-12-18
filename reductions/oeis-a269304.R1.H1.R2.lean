import OMAReductions.R_oeis_a269304_R1
import Mathlib.Tactic

-- Reduction oeis-a269304.R1.H1.R2 of step oeis-a269304.R1.H1
-- Credit: @6711335312
-- Source: https://oeis.org/A269304
-- A uniform window contains a term with both factors arbitrarily large.
-- This removes any finite range of small cofactors and smooth starts
-- at the same time, including orbits alternating between the two regimes.

namespace OMA.R_oeis_a269304_R1_H1_R2

open OMA.S_oeis_a269304

lemma split_step (n : ℕ) : step n = n + (n / (max 1 (n.primeFactors.sup id))) + 1 := rfl

lemma factors {n : ℕ} (hn : 1 < n) : ((max 1 (n.primeFactors.sup id))).Prime ∧ (max 1 (n.primeFactors.sup id)) * (n / (max 1 (n.primeFactors.sup id))) = n := by
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have h := Nat.prime_of_mem_primeFactors hp
  rw [he, max_eq_right h.one_le]
  exact ⟨h,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)⟩

lemma lower {x : ℕ → ℕ} (hs : ∀ i, x (i+1) = step (x i)) (i : ℕ) :
    x 0 + i ≤ x i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [hs, split_step]
    exact Nat.succ_le_succ (ih.trans (Nat.le_add_right _ _))

/-- A number with two factors exceeding K also has a cofactor above K. -/
lemma big_product {n a b K : ℕ} (ha : K < a) (hb : K < b) (h : n = a*b)
    (hn : 1 < n) : K < (n / (max 1 (n.primeFactors.sup id))) := by
  obtain ⟨hp,he⟩ := factors hn
  have hd : (max 1 (n.primeFactors.sup id)) ∣ a*b := ⟨(n / (max 1 (n.primeFactors.sup id))), h.symm.trans he.symm⟩
  by_contra! hle
  rcases hp.dvd_mul.mp hd with hda | hdb
  · have h1 := Nat.le_of_dvd (by omega : 0 < a) hda
    have h2 := Nat.mul_le_mul h1 hle
    have h3 := Nat.mul_lt_mul_of_pos_left hb (by omega : 0 < a)
    omega
  · have h1 := Nat.le_of_dvd (by omega : 0 < b) hdb
    have h2 := Nat.mul_le_mul h1 hle
    have h3 := Nat.mul_lt_mul_of_pos_left ha (by omega : 0 < b)
    rw [mul_comm b a] at h3
    omega

/-- A run of small jumps must encounter a block of consecutive integers
each having two large factors. -/
theorem large_jump (x : ℕ → ℕ) (hs : ∀ i, x (i+1) = step (x i))
    (K : ℕ) (hx : (2*K+1)*(K+1) < x 0) :
    ∃ i < ((2*K+1).factorial + K + 2), K < ((x i) / (max 1 ((x i).primeFactors.sup id))) := by
  classical
  let T := (2*K+1).factorial
  have ht : 0 < T := Nat.factorial_pos _
  let m := T * (x 0 / T + 1)
  have hm : x 0 < m ∧ m ≤ x 0 + T := by
    have := Nat.mod_add_div (x 0) T
    have := Nat.mod_lt (x 0) ht
    unfold m
    rw [mul_add,mul_one]
    omega
  have hex : ∃ i, m+K+1 ≤ x i := by
    refine ⟨T+K+1,?_⟩
    have := lower hs (T+K+1)
    omega
  let i := Nat.find hex
  have hi : m+K+1 ≤ x i := Nat.find_spec hex
  have bound : i ≤ T+K+1 :=
    Nat.find_min' hex (by have := lower hs (T+K+1); omega : m+K+1 ≤ x (T+K+1))
  have hw : i < ((2*K+1).factorial + K + 2) := by change i < T+K+2; omega
  by_contra! small
  obtain ⟨j,hj⟩ : ∃ j, i = j+1 := by
    have : i ≠ 0 := by intro e; rw [e] at hi; omega
    exact ⟨i-1,by omega⟩
  have prev : ¬ m+K+1 ≤ x j := Nat.find_min hex (show j < i by omega)
  have hstep : x i = x j + ((x j) / (max 1 ((x j).primeFactors.sup id))) + 1 := by rw [hj,hs,split_step]
  have sj := small j (by omega)
  let r := x i - m
  have hr : K < r ∧ r ≤ 2*K+1 := by unfold r; omega
  have rd : r ∣ T := Nat.dvd_factorial (by omega) hr.2
  have rm : r ∣ m := dvd_mul_of_dvd_left rd _
  have eq : x i = m + r := by unfold r; omega
  obtain ⟨b,eb⟩ := dvd_add rm (dvd_refl r)
  have hb : K < b := by
    by_contra! h
    have := Nat.mul_le_mul hr.2 (show b ≤ K+1 by omega)
    omega
  have hx' := lower hs i
  have h1 : 1 ≤ (2*K+1)*(K+1) := Nat.mul_pos (by omega) (by omega)
  exact (not_lt_of_ge (small i hw)) (big_product hr.1 hb (eq.trans eb) (by omega))

/-- A large smooth number has a large prime power with small base. -/
lemma heavy_power {n K B : ℕ} (hn : 1 < n) (hK : (max 1 (n.primeFactors.sup id)) ≤ K)
    (hB : 0 < B) (hbig : B^(K+1) < n) :
    ∃ p ≤ K, ∃ e : ℕ, B < p^e ∧ p^e ∣ n := by
  have sub : n.primeFactors ⊆ Finset.range (K+1) := by
    intro p hp
    have hle : p ≤ n.primeFactors.sup id := Finset.le_sup (f := id) hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hle.trans ((le_max_right _ _).trans hK)))
  by_contra! bad
  have le (p : ℕ) (hp : p ∈ n.primeFactors) : p ^ n.factorization p ≤ B := by
    by_contra! hm
    exact bad p (Nat.le_of_lt_succ (Finset.mem_range.mp (sub hp))) _ hm
      (Nat.ordProj_dvd n p)
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self (by omega)
  have size := Finset.card_le_card sub
  rw [Finset.card_range] at size
  apply (not_le_of_gt hbig)
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hprod.symm
    _ ≤ ∏ _ ∈ n.primeFactors, B := Finset.prod_le_prod' le
    _ = B ^ n.primeFactors.card := Finset.prod_const _
    _ ≤ B^(K+1) := Nat.pow_le_pow_right hB size

/-- When one of the two factors is small, the step is one of finitely
many affine maps with positive constant term. -/
lemma affine {n K : ℕ} (hn : 1 < n) (h : (max 1 (n.primeFactors.sup id)) ≤ K ∨ (n / (max 1 (n.primeFactors.sup id))) ≤ K) :
    ∃ r s u : ℕ, 0 < r ∧ 0 < u ∧ r+u ≤ 2*K+3 ∧ s ≤ 2*K+3 ∧
      r * step n = s*n + u := by
  rcases h with h|h
  · obtain ⟨hp,he⟩ := factors hn
    have := hp.pos
    refine ⟨(max 1 (n.primeFactors.sup id)),(max 1 (n.primeFactors.sup id))+1,(max 1 (n.primeFactors.sup id)),by omega,by omega,by omega,by omega,?_⟩
    rw [split_step, mul_add, mul_add, he, mul_one,add_mul,one_mul]
  · exact ⟨1,1,(n / (max 1 (n.primeFactors.sup id)))+1,by omega,Nat.succ_pos _,by omega,by omega,by rw [split_step]; ring⟩

lemma compose_steps {x : ℕ → ℕ} {K W : ℕ} (hs : ∀ i, x (i+1) = step (x i))
    (hx : 1 < x 0) (small : ∀ i < W, (max 1 ((x i).primeFactors.sup id)) ≤ K ∨ ((x i) / (max 1 ((x i).primeFactors.sup id))) ≤ K)
    (i t : ℕ) (hi : i+t ≤ W) :
    ∃ a b e : ℕ, 0 < a ∧ (0 < t → 0 < e) ∧ a+e ≤ (2*K+3)^t ∧
      a * x (i+t) = b * x i + e := by
  induction t with
  | zero => exact ⟨1,1,0,by decide,by simp,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨a,b,e,ha,_,hbound,he⟩ := ih (by omega)
    have hlow := lower hs (i+t)
    obtain ⟨r,s,u,hr,hu,hru,hsm,hm⟩ :=
      affine (by omega : 1 < x (i+t)) (small (i+t) (by omega))
    refine ⟨a*r,b*s,e*s+a*u,Nat.mul_pos ha hr,fun _ =>
      lt_of_lt_of_le (Nat.mul_pos ha hu) (Nat.le_add_left _ _),?_,?_⟩
    · calc
        _ = a*(r+u)+e*s := by ring
        _ ≤ a*(2*K+3)+e*(2*K+3) := Nat.add_le_add (Nat.mul_le_mul_left _ hru)
          (Nat.mul_le_mul_left _ hsm)
        _ ≤ _ := by rw [← add_mul, pow_succ]; exact Nat.mul_le_mul_right _ hbound
    · rw [← Nat.add_assoc, hs, mul_assoc, hm]
      calc
        _ = s*(a*x (i+t))+a*u := by ring
        _ = _ := by rw [he]; ring

/-- A common divisor must divide the nonzero intercept. -/
theorem common_divisor_bound {x : ℕ → ℕ} {K W : ℕ}
    (hs : ∀ i, x (i+1) = step (x i))
    (hx : 1 < x 0) (small : ∀ i < W, (max 1 ((x i).primeFactors.sup id)) ≤ K ∨ ((x i) / (max 1 ((x i).primeFactors.sup id))) ≤ K)
    {i j d : ℕ} (hij : i < j) (hj : j ≤ W) (di : d ∣ x i) (dj : d ∣ x j) :
    d ≤ (2*K+3)^W := by
  obtain ⟨a,b,e,_,he,hle,eq⟩ := compose_steps hs hx small i (j-i) (by omega)
  rw [Nat.add_sub_of_le hij.le] at eq
  have hd : d ∣ e := by
    have hd1 := dvd_mul_of_dvd_right dj a
    rw [eq] at hd1
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right di b)).mpr hd1
  have h := Nat.le_of_dvd (he (by omega)) hd
  exact (show d ≤ (2*K+3)^(j-i) by omega).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem mixed_window {x : ℕ → ℕ} (hs : ∀ i, x (i+1) = step (x i))
    (K : ℕ) (hx : ((2*K+1)*(K+1) + ((2*K+3)^((K+2)*((2*K+1).factorial + K + 2)))^(K+1) + 2) ≤ x 0) :
    ∃ i < ((K+2)*((2*K+1).factorial + K + 2)), K < (max 1 ((x i).primeFactors.sup id)) ∧ K < ((x i) / (max 1 ((x i).primeFactors.sup id))) := by
  classical
  let W := ((K+2)*((2*K+1).factorial + K + 2))
  let B := (2*K+3)^W
  have hb : 0 < B := pow_pos (by omega) _
  have hx0 : (2*K+1)*(K+1) + B^(K+1) + 2 ≤ x 0 := hx
  by_contra! h
  have small : ∀ i < W, (max 1 ((x i).primeFactors.sup id)) ≤ K ∨ ((x i) / (max 1 ((x i).primeFactors.sup id))) ≤ K := by
    intro i hi
    exact or_iff_not_imp_left.mpr (fun hn => h i hi (by omega))
  have block (r : ℕ) (hr : r < K+2) :
      ∃ i p e : ℕ, r*((2*K+1).factorial + K + 2) ≤ i ∧ i < (r+1)*((2*K+1).factorial + K + 2) ∧ p ≤ K ∧
        B < p^e ∧ p^e ∣ x i := by
    let t := r*((2*K+1).factorial + K + 2)
    have lo := lower hs t
    obtain ⟨j,hj,hc⟩ := large_jump (fun u => x (t+u))
      (fun u => by simpa only [Nat.add_assoc] using hs (t+u)) K
      (by simp only [Nat.add_zero]; omega)
    have htop : t+j < (r+1)*((2*K+1).factorial + K + 2) := by rw [add_mul,one_mul]; unfold t; omega
    have hle : (r+1)*((2*K+1).factorial + K + 2) ≤ W := Nat.mul_le_mul_right _ hr
    have hp : (max 1 ((x (t+j)).primeFactors.sup id)) ≤ K := (small _ (htop.trans_le hle)).resolve_right (not_le.mpr hc)
    have lt := lower hs (t+j)
    obtain ⟨p,hl,e,hpow,hd⟩ := heavy_power (by omega : 1 < x (t+j)) hp hb (by omega)
    exact ⟨t+j,p,e,Nat.le_add_right _ _,htop,hl,hpow,hd⟩
  choose! i p e h1 h2 h3 h4 h5 using block
  have inject {u v : ℕ} (hu : u < K+2) (hv : v < K+2)
      (huv : u < v) (heq : p u = p v) : False := by
    have lt : i u < i v := (h2 u hu).trans_le
      ((Nat.mul_le_mul_right (((2*K+1).factorial + K + 2)) huv).trans (h1 v hv))
    have le : i v ≤ W := (h2 v hv).le.trans (Nat.mul_le_mul_right _ hv)
    have bound (d : ℕ) := common_divisor_bound (d := d) hs (by omega) small lt le
    rcases le_total (e u) (e v) with hle|hle
    · have hd : (p u)^(e u) ∣ x (i v) := by
        rw [heq]
        exact (pow_dvd_pow _ hle).trans (h5 v hv)
      exact (h4 u hu).not_ge (bound _ (h5 u hu) hd)
    · have hd : (p v)^(e v) ∣ x (i u) := by
        rw [← heq]
        exact (pow_dvd_pow _ hle).trans (h5 u hu)
      exact (h4 v hv).not_ge (bound _ hd (h5 v hv))
  have card : (Finset.range (K+1)).card < (Finset.range (K+2)).card := by simp
  obtain ⟨u,hu,v,hv,ne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card
    (f := p) (by
      intro r hr
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h3 r (Finset.mem_range.mp hr))))
  have hu' := Finset.mem_range.mp hu
  have hv' := Finset.mem_range.mp hv
  rcases lt_or_gt_of_ne ne with hlt|hlt
  · exact inject hu' hv' hlt he
  · exact inject hv' hu' hlt he.symm

/-- Under permanent confinement, the prime and its cofactor have fixed
residues. This lemma also identifies the smoothness condition. -/
lemma residues {n : ℕ} (hn : n % 6 = 5) (hs : step n % 6 = 5) :
    (max 1 (n.primeFactors.sup id)) % 6 = 1 ∧ (n / (max 1 (n.primeFactors.sup id))) % 6 = 5 ∧ ∀ q ∈ ((n / (max 1 (n.primeFactors.sup id)))).primeFactors, q ≤ (max 1 (n.primeFactors.sup id)) := by
  obtain ⟨hp,he⟩ := factors (by omega : 1 < n)
  rw [split_step] at hs
  have hk : (n / (max 1 (n.primeFactors.sup id))) % 6 = 5 := by omega
  have hm : (max 1 (n.primeFactors.sup id)) * (n / (max 1 (n.primeFactors.sup id))) % 6 = 5 := by rw [he]; exact hn
  rw [Nat.mul_mod, hk] at hm
  have h6 : (max 1 (n.primeFactors.sup id)) % 6 = 1 := by omega
  refine ⟨h6,hk,?_⟩
  intro q hq
  have hd : q ∣ n := (Nat.dvd_of_mem_primeFactors hq).trans ⟨(max 1 (n.primeFactors.sup id)),by rw [mul_comm,he]⟩
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,hd,by omega⟩
  have hle : q ≤ n.primeFactors.sup id := Finset.le_sup (f := id) hmem
  exact hle.trans (le_max_right _ _)

/-- Large cofactor below the largest prime. No smoothness test is needed. -/
def H1 : Prop := ∃ B : ℕ, ∀ p k : ℕ, p.Prime → p % 6 = 1 → k % 6 = 5 →
  B < k → k < p → ∃ i : ℕ, (step^[i]) ((p+1)*k+1) % 6 ≠ 5

/-- For large primes below the cofactor, it is enough to transfer to
a prime-dominant term with a prescribed lower bound on the cofactor. -/
def H2 : Prop := ∀ B : ℕ, ∃ C : ℕ, ∀ p k : ℕ, p.Prime → p % 6 = 1 → k % 6 = 5 →
  C < p → p < k → (∀ q ∈ k.primeFactors, q ≤ p) →
  ∃ i : ℕ, let y := (step^[i]) ((p+1)*k+1)
           let q := max 1 (y.primeFactors.sup id)
           y % 6 ≠ 5 ∨ (B < y/q ∧ y/q < q)

theorem main : H1 → H2 → OMA.R_oeis_a269304_R1.H1 := by
  rintro ⟨B,hdom⟩ htrans a ha
  obtain ⟨C,htr⟩ := htrans B
  let x (i : ℕ) := (step^[i]) a
  have hs (i : ℕ) : x (i+1) = step (x i) := Function.iterate_succ_apply' _ _ _
  by_contra hno
  have trap (i : ℕ) : x i % 6 = 5 := by
    cases i with
    | zero => exact ha
    | succ i =>
      have h0 : x 0 % 6 = 5 := ha
      have hlow := lower hs i
      have odd := OMA.R_oeis_a269304_R1.odd_next (by omega : 2 < x i)
      rw [← hs] at odd
      have grows := hs i
      rw [split_step] at grows
      have hpos : 0 < ((x i) / (max 1 ((x i).primeFactors.sup id))) := by
        have he := (factors (by omega : 1 < x i)).2
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h,mul_zero] at he
        omega
      by_contra hh
      apply hno
      refine ⟨i+1,?_⟩
      change 7 ≤ x (i+1) ∧ (x (i+1) % 6 = 1 ∨ x (i+1) % 6 = 3)
      omega
  have res (i : ℕ) := residues (trap i) (by rw [← hs]; exact trap (i+1))
  have at_next (t j : ℕ) :
      (step^[j]) (((max 1 ((x t).primeFactors.sup id))+1)*((x t) / (max 1 ((x t).primeFactors.sup id)))+1) % 6 = 5 := by
    have hxt := trap t
    have he := (factors (by omega : 1 < x t)).2
    rw [add_mul,one_mul,he,← split_step,← hs]
    change (step^[j]) ((step^[t+1]) a) % 6 = 5
    rw [← Function.iterate_add_apply]
    exact trap _
  have nodom (t : ℕ) (hlarge : B < ((x t) / (max 1 ((x t).primeFactors.sup id)))) : (max 1 ((x t).primeFactors.sup id)) < ((x t) / (max 1 ((x t).primeFactors.sup id))) := by
    obtain ⟨hp,hk,_⟩ := res t
    have hxt := trap t
    have pp := (factors (by omega : 1 < x t)).1
    by_contra! h
    obtain ⟨j,hj⟩ := hdom _ _ pp hp hk hlarge (by omega)
    exact hj (at_next t j)
  let K := max B C
  let N := ((2*K+1)*(K+1) + ((2*K+3)^((K+2)*((2*K+1).factorial + K + 2)))^(K+1) + 2)
  have hstart : N ≤ x (N+0) := by
    rw [Nat.add_zero]
    exact (Nat.le_add_left _ _).trans (lower hs N)
  obtain ⟨i,_,hp,hk⟩ := mixed_window (x := fun j => x (N+j))
    (fun j => by simpa only [Nat.add_assoc] using hs (N+j)) K hstart
  let t := N+i
  have hp' : C < (max 1 ((x t).primeFactors.sup id)) := (le_max_right B C).trans_lt hp
  have hk' : B < ((x t) / (max 1 ((x t).primeFactors.sup id))) := (le_max_left B C).trans_lt hk
  obtain ⟨hp6,hk6,hsm⟩ := res t
  have hx := trap t
  have pp := (factors (by omega : 1 < x t)).1
  obtain ⟨j,hj⟩ := htr _ _ pp hp6 hk6 hp' (nodom t hk') hsm
  have he := (factors (by omega : 1 < x t)).2
  dsimp only at hj
  rw [add_mul,one_mul,he,← split_step,← hs] at hj
  have eq : (step^[j]) (x (t+1)) = x (j+(t+1)) :=
    (Function.iterate_add_apply step j (t+1) a).symm
  rw [eq] at hj
  obtain ⟨hl,hu⟩ := hj.resolve_left (not_not.mpr (trap _))
  exact (nodom _ hl).not_ge hu.le

end OMA.R_oeis_a269304_R1_H1_R2
