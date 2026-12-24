import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1

/-!
# Excluding the supplier 121633 when the binary exponent is at least 20

The weighted support bound requires 487. Since both 487 and 121633 would
supply the prime 61, the balance makes 121633 impossible in this branch.

Credit: @manolosake.
-/

namespace OddFourSmallest997Proof

open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def potential (p : ℕ) : ℚ := if 2 < p then (p:ℚ)/((p:ℚ)-1) else 1

def abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q

def terminalFactor (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

theorem potential_ge_one (p : ℕ) : 1 ≤ potential p := by
  unfold potential
  split
  · have hx : 2 < (p:ℚ) := by exact_mod_cast (show 2 < p by assumption)
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  · rfl

theorem charge_eq {q : ℕ} (h : 2 < q) :
    abundance q * potential q = terminalFactor q := by
  have hq : (2:ℚ) < q := by exact_mod_cast h
  simp only [abundance, potential, if_pos h, terminalFactor]
  field_simp

theorem child_size {q p : ℕ} (pr : q.Prime) (hodd : q ≠ 2) (pp : p.Prime)
    (hp : p ≠ 2) (hdiv : p ∣ 1+q) : 2*p ≤ 1+q := by
  obtain ⟨x,hx⟩ := pr.odd_of_ne_two hodd
  have heven : 2 ∣ 1+q := ⟨x+1, by omega⟩
  obtain ⟨k,hk⟩ := hdiv
  have h0 : k ≠ 0 := by rintro rfl; simp at hk
  have h1 : k ≠ 1 := by
    rintro rfl
    simp only [mul_one] at hk
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp (hk ▸ heven)
    exact hp h.symm
  rw [hk]
  exact (Nat.mul_le_mul_right p (show 2 ≤ k by omega)).trans_eq (Nat.mul_comm k p)

def maxList (base : ℚ) : List ℚ → ℚ
  | [] => base
  | x :: xs => max x (maxList base xs)

private theorem maxList_base (b : ℚ) (xs : List ℚ) : b ≤ maxList b xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (le_max_right ..)

private theorem le_maxList_of_mem {x b : ℚ} {xs : List ℚ} (h : x ∈ xs) :
    x ≤ maxList b xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hy
    · exact le_max_left ..
    · exact (ih hy).trans (le_max_right ..)

def primeParent (r i : ℕ) : ℕ := 2*(i+1)*r-1

def parentTail (K r : ℕ) : ℚ :=
  let n := (2*((K:ℚ)+1)*r)
  n/(n-2)

def windowValue (permitted : ℕ → Bool) (K : ℕ) (w : ℕ → ℚ) (r : ℕ) : ℚ :=
  maxList (parentTail K r) ((List.range K).map fun i =>
    let q := primeParent r i
    if permitted q then abundance q * w q else 1)

theorem charge_le_at_floor {q r : ℕ} (hq : 2 < q) (hr : 2 < r)
    (hqr : 2*r ≤ 1+q) : abundance q*potential q ≤ potential r := by
  have hq' : (2:ℚ)<q := by exact_mod_cast hq
  have hr' : (2:ℚ)<r := by exact_mod_cast hr
  have hqr' : 2*(r:ℚ)≤1+q := by exact_mod_cast hqr
  simp only [abundance, potential, if_pos hq, if_pos hr]
  have hz : (q:ℚ)≠0 := by linarith
  field_simp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private theorem parent_form {q r : ℕ} (pq : q.Prime) (hq : q ≠ 2) (pr : r.Prime)
    (hr : r ≠ 2) (hd : r ∣ 1+q) : ∃ t : ℕ, 0 < t ∧ 1+q = 2*t*r := by
  obtain ⟨u,hu⟩ := pq.odd_of_ne_two hq
  have he : 2 ∣ 1+q := ⟨u+1, by omega⟩
  obtain ⟨k,hk⟩ := hd
  rw [hk] at he
  have hnr : ¬ 2 ∣ r := fun h => hr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp h).symm
  obtain ⟨t,ht⟩ := (Nat.prime_two.dvd_mul.mp he).resolve_left hnr
  refine ⟨t, ?_, by rw [hk, ht]; ring⟩
  by_contra! ht0
  simp [show t=0 by omega] at ht
  simp [ht] at hk

private theorem tail_dominates {q r K : ℕ} (hq : 2<q) (hr : 2<r)
    (h : 2*(K+1)*r ≤ 1+q) : abundance q*potential q ≤ parentTail K r := by
  have hq' : (2:ℚ)<q := by exact_mod_cast hq
  have hr' : (2:ℚ)<r := by exact_mod_cast hr
  have he : 2*((K:ℚ)+1)*r ≤ 1+q := by exact_mod_cast h
  have hk : 0 ≤ (K:ℚ)*r := by positivity
  have hz : (q:ℚ)≠0 := by linarith
  have id : abundance q*potential q = ((q:ℚ)+1)/((q:ℚ)-1) := by
    simp only [abundance, potential, if_pos hq]
    field_simp
  rw [id, parentTail]
  apply (div_le_div_iff₀ (by linarith) (by nlinarith)).mpr
  nlinarith

theorem parent_window_bound (P : ℕ → Bool) (K : ℕ) (w : ℕ → ℚ)
    (hle : ∀ n, w n ≤ potential n) {q r : ℕ}
    (pq : q.Prime) (oq : q ≠ 2) (pr : r.Prime) (orr : r ≠ 2)
    (hd : r ∣ 1+q) (hp : P q = true) : abundance q*w q ≤ windowValue P K w r := by
  have q2 : 2 < q := by have h := pq.two_le; omega
  have r2 : 2 < r := by have h := pr.two_le; omega
  obtain ⟨t,ht,he⟩ := parent_form pq oq pr orr hd
  by_cases h : t ≤ K
  · have hi : t-1 < K := by omega
    have he' : primeParent r (t-1) = q := by
      rw [primeParent, show t-1+1=t by omega]
      omega
    apply le_maxList_of_mem
    apply List.mem_map.mpr
    refine ⟨t-1, List.mem_range.mpr hi, ?_⟩
    simp only [he', hp, if_true]
  · apply (mul_le_mul_of_nonneg_left (hle q) (by unfold abundance; positivity)).trans
    apply (tail_dominates q2 r2 (K := K) ?_).trans (maxList_base ..)
    rw [he]
    exact Nat.mul_le_mul_right r (by omega)

structure ParentWeight where
  prime : ℕ
  width : ℕ
  cap : ℚ
deriving Repr

def profileWeight (rows : List ParentWeight) (p : ℕ) : ℚ :=
  match rows.find? (fun e => e.prime == p) with
  | some e => e.cap
  | none => potential p

def seededProfileOK (seeded : Finset ℕ) (P : ℕ → Bool) (rows : List ParentWeight) : Bool :=
  rows.all fun e => decide (1 ≤ e.cap ∧ e.cap ≤ potential e.prime ∧
    (e.prime ∉ seeded → windowValue P e.width (profileWeight rows) e.prime ≤ e.cap))

theorem seededProfile_bounds {seeded : Finset ℕ} {P : ℕ → Bool} {rows : List ParentWeight}
    (h : seededProfileOK seeded P rows = true) (p : ℕ) :
    1 ≤ profileWeight rows p ∧ profileWeight rows p ≤ potential p := by
  unfold profileWeight
  cases he : rows.find? (fun e => e.prime == p) with
  | none => exact ⟨potential_ge_one _,le_rfl⟩
  | some e =>
    have eq : e.prime = p := by
      simpa using List.find?_some (p := fun e : ParentWeight => e.prime == p) he
    have hv := List.all_eq_true.mp h e (List.mem_of_find?_eq_some he)
    simp only [decide_eq_true_eq] at hv
    exact ⟨hv.1,eq ▸ hv.2.1⟩

def permittedParent (c : ℕ) (D : Finset ℕ) (q : ℕ) : Bool :=
  decide (¬q ∣ c ∧ q ∉ D) &&
    (List.range 31).all (fun i => decide (q ≤ i+2 ∨ ¬(i+2) ∣ q))

theorem permittedParent_of_prime {q c : ℕ} {D : Finset ℕ} (hp : q.Prime)
    (hc : ¬q ∣ c) (hD : q ∉ D) : permittedParent c D q = true := by
  simp only [permittedParent, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hc, hD⟩, ?_⟩
  intro i _
  by_cases hi : q ≤ i+2
  · exact Or.inl hi
  · refine Or.inr fun hd => ?_
    rcases (Nat.dvd_prime hp).mp hd with e | e <;> omega

section

def directedProfileOK (special : Finset ℕ) (edge : ℕ → ℕ → Bool) (rows : List ParentWeight) : Bool :=
  rows.all fun row => decide (1 ≤ row.cap ∧ row.cap ≤ potential row.prime ∧
    (row.prime ∉ special → windowValue (edge row.prime) row.width (profileWeight rows) row.prime ≤ row.cap))

theorem directed_profile_ranges {special : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows : List ParentWeight}
    (checked : directedProfileOK special edge rows = true) :
    seededProfileOK (rows.map ParentWeight.prime).toFinset (fun _ => false) rows = true := by
  apply List.all_eq_true.mpr
  intro row mem
  have cert := of_decide_eq_true (List.all_eq_true.mp checked row mem)
  apply decide_eq_true
  refine ⟨cert.1,cert.2.1,?_⟩
  intro absent
  exact (absent (List.mem_toFinset.mpr (List.mem_map.mpr ⟨row,mem,rfl⟩))).elim

theorem directed_profile_child {special : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows : List ParentWeight}
    (checked : directedProfileOK special edge rows = true) {p r : ℕ}
    (pp : p.Prime) (p2 : p≠2) (pr : r.Prime) (r2 : r≠2) (div : r∣1+p)
    (ok : edge r p = true) (ordinary : r∉special) :
    abundance p*profileWeight rows p ≤ profileWeight rows r := by
  have range (q : ℕ) := (seededProfile_bounds (directed_profile_ranges checked) q).2
  cases found : rows.find? (fun row => row.prime == r) with
  | none =>
    rw [show profileWeight rows r=potential r by simp only [profileWeight,found]]
    apply (mul_le_mul_of_nonneg_left (range p) (by unfold abundance; positivity)).trans
    apply charge_le_at_floor (by have := pp.two_le; omega) (by have := pr.two_le; omega)
    exact child_size pp p2 pr r2 div
  | some row =>
    have hr : row.prime=r := by
      simpa using List.find?_some (p := fun e : ParentWeight => e.prime == r) found
    have data := of_decide_eq_true (List.all_eq_true.mp checked row (List.mem_of_find?_eq_some found))
    have small := parent_window_bound (edge r) row.width (profileWeight rows) range pp p2 pr r2 div ok
    rw [show profileWeight rows r=row.cap by simp only [profileWeight,found]]
    exact small.trans (hr ▸ data.2.2 (fun h => ordinary (hr ▸ h)))

private theorem abundance_reciprocal {p : ℕ} (pos : 0<p) :
    abundance p = 1+1/(p:ℚ) := by
  unfold abundance
  rw [add_div,div_self (by exact_mod_cast pos.ne')]

theorem five_directed_weighted_leaves {special : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows : List ParentWeight}
    (checked : directedProfileOK special edge rows = true)
    {a e : ℕ} {P : Finset ℕ} (prime : ∀ p ∈ P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (permitted : ∀ p∈P, ∀ r∈P, r∣1+p →
      (∀ c : ℕ, c.Prime → c≠2 → c≠5 → c∣1+p → r≤c) → edge r p=true)
    (exception : ∀ p∈P, ∀ r∈P, r∈special → r∣1+p →
      abundance p*profileWeight rows p ≤ profileWeight rows r) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c=5) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((1+(5:ℚ)^e)/(5:ℚ)^e)*
        ∏ q ∈ L, abundance q*profileWeight rows q := by
  let β (p : ℕ) := abundance p*profileWeight rows p
  have hB (p : ℕ) (hp : p∈P) : 1+1/(p:ℚ) ≤ β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    have bounds := seededProfile_bounds (directed_profile_ranges checked) p
    have p2 : 2<p := by have := (prime p hp).1.two_le; have := (prime p hp).2; omega
    have nonneg : 0≤abundance p := by unfold abundance; positivity
    constructor
    · rw [← abundance_reciprocal (prime p hp).1.pos]
      exact le_mul_of_one_le_right nonneg bounds.1
    · change abundance p*profileWeight rows p ≤ terminalFactor p
      rw [← charge_eq p2]
      exact mul_le_mul_of_nonneg_left bounds.2 nonneg
  have hK (c : ℕ) (cp : c.Prime) (dc : c∣5^e) : c∈({5}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_five).mp (cp.dvd_of_dvd_pow dc))
  obtain ⟨L,sub,leaves,lower⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen prime hK (by positivity) balance β hB
      (fun p hp r hr div minimal _ => by
        have d : r∣1+p := by simpa only [Nat.add_comm 1 p] using div
        have edgeStep : abundance p*profileWeight rows p ≤ profileWeight rows r := by
          by_cases h : r∈special
          · exact exception p hp r hr h d
          · have min' : ∀ c : ℕ, c.Prime → c≠2 → c≠5 → c∣1+p → r≤c :=
              fun c cp c2 c5 hd => minimal c cp c2 (fun h => c5 (Finset.mem_singleton.mp h))
                (by simpa only [Nat.add_comm 1 p] using hd)
            exact directed_profile_child checked (prime p hp).1 (prime p hp).2
              (prime r hr).1 (prime r hr).2 d (permitted p hp r hr d min') h
        have nonneg : 0≤abundance r := by unfold abundance; positivity
        simpa only [β,abundance_reciprocal (prime r hr).1.pos] using
          (mul_le_mul_of_nonneg_left edgeStep nonneg))
  refine ⟨L,sub,fun q hq c cp c2 div => Finset.mem_singleton.mp (leaves q hq c cp c2 div),?_⟩
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,β] using lower

end

section

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def directedRootTailLoss : ℚ := 4*(5/(4*(2:ℚ)^20)+1/(4*(5:ℚ)^8))

private abbrev rootWeight (rows : List ParentWeight) (q : ℕ) : ℚ :=
  abundance q * profileWeight rows q

def directedRootFactor (rows : List ParentWeight) (i j : ℕ) : ℚ :=
  let p := 2^i*5^j-1
  if Odd (i+j) then
    if p≤30000 then
      if p.Prime then rootWeight rows p else 1
    else if permittedParent 1 ∅ p then terminalFactor p else 1
  else 1

def directedRootUnfilteredRectangle (rows : List ParentWeight) : ℚ :=
  ∏ i ∈ Finset.Icc 1 20, ∏ j ∈ Finset.range 9, directedRootFactor rows i j

/-- The root rectangle after excluding indices whose corresponding prime is absent. -/
def directedRootFilteredFactor (keep : ℕ → Bool) (rows : List ParentWeight) (i j : ℕ) : ℚ :=
  if keep (2^i*5^j-1) then directedRootFactor rows i j else 1

def directedRootRectangle (keep : ℕ → Bool) (rows : List ParentWeight) : ℚ :=
  ∏ i ∈ Finset.Icc 1 20, ∏ j ∈ Finset.range 9, directedRootFilteredFactor keep rows i j

variable {seeded : Finset ℕ} {allowed keep : ℕ → Bool} {rows : List ParentWeight}

private theorem rootWeight_nonneg (checked : seededProfileOK seeded allowed rows = true) (q : ℕ) : 0 ≤ rootWeight rows q :=
  mul_nonneg (by unfold abundance; positivity)
    (zero_le_one.trans (seededProfile_bounds checked q).1)

private theorem rootWeight_one (checked : seededProfileOK seeded allowed rows = true) {q : ℕ} (hq : 0 < q) : 1 ≤ rootWeight rows q := by
  have pos : (0 : ℚ) < q := by exact_mod_cast hq
  apply one_le_mul_of_one_le_of_one_le _ (seededProfile_bounds checked q).1
  unfold abundance
  exact (one_le_div pos).mpr (by linarith)

private theorem rootWeight_le (checked : seededProfileOK seeded allowed rows = true) {q : ℕ} (hq : 2 < q) : rootWeight rows q ≤ terminalFactor q := by
  rw [← charge_eq hq]
  exact mul_le_mul_of_nonneg_left (seededProfile_bounds checked q).2
    (by unfold abundance; positivity)

private theorem root_index_form {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (leaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    ∃ k j : ℕ, 1 ≤ k ∧ Odd (k+j) ∧ q+1 = 2^k*5^j := by
  obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : q+1 ≠ 0) leaf
  refine ⟨k, j, ?_, ?_, he⟩
  · by_contra h
    have hk : k = 0 := by omega
    have ho := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have hf := Nat.odd_iff.mp ((by decide : Odd (5 : ℕ)).pow (n := j))
    simp only [hk, pow_zero, one_mul] at he
    omega
  · by_contra h
    have heven : Even (k+j) := Nat.not_odd_iff_even.mp h
    obtain ⟨m, hm⟩ := heven
    have modEq : q+1 ≡ 1 [MOD 3] := calc
      q+1 = 2^k*5^j := he
      _ ≡ 2^k*2^j [MOD 3] := (Nat.ModEq.refl _).mul ((by decide : 5 ≡ 2 [MOD 3]).pow j)
      _ = 2^(k+j) := (pow_add _ _ _).symm
      _ = (2^2)^m := by rw [hm, ← pow_mul]; congr 1; omega
      _ ≡ 1^m [MOD 3] := (by decide : 2^2 ≡ 1 [MOD 3]).pow m
      _ = 1 := one_pow m
    have d : 3 ∣ q := Nat.dvd_of_mod_eq_zero (by change (q+1)%3=1%3 at modEq; omega)
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp d).symm

private theorem rootFactor_one (checked : seededProfileOK seeded allowed rows = true) (k j : ℕ) : 1 ≤ directedRootFactor rows k j := by
  unfold directedRootFactor
  dsimp only
  split_ifs with ho hcut hp
  · exact rootWeight_one checked hp.pos
  · rfl
  · unfold terminalFactor
    have h : (1 : ℚ) < ↑(2^k*5^j-1 : ℕ) := by exact_mod_cast (by omega : 1 < 2^k*5^j-1)
    exact (one_le_div (by linarith)).mpr (by linarith)
  · rfl
  · rfl

private theorem rootWeight_le_factor (checked : seededProfileOK seeded allowed rows = true) {q k j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ho : Odd (k+j)) (he : q+1 = 2^k*5^j) : rootWeight rows q ≤ directedRootFactor rows k j := by
  have ep : 2^k*5^j-1=q := by omega
  have allowed := permittedParent_of_prime (c:=1) (D:=∅) hq hq.not_dvd_one (by simp)
  simp only [directedRootFactor, ep, if_pos ho, if_pos hq, allowed, if_true]
  split
  · exact le_rfl
  · exact rootWeight_le checked (lt_of_le_of_ne hq.two_le hq2.symm)

private theorem filteredFactor_one (checked : seededProfileOK seeded allowed rows = true)
    (keep : ℕ → Bool) (k j : ℕ) : 1 ≤ directedRootFilteredFactor keep rows k j := by
  unfold directedRootFilteredFactor
  split
  · exact rootFactor_one checked k j
  · exact le_rfl

private theorem rootWeight_le_filtered (checked : seededProfileOK seeded allowed rows = true)
    {q k j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (kept : keep q = true)
    (ho : Odd (k+j)) (he : q+1 = 2^k*5^j) :
    rootWeight rows q ≤ directedRootFilteredFactor keep rows k j := by
  unfold directedRootFilteredFactor
  rw [show 2^k*5^j-1=q by omega, kept, if_pos rfl]
  exact rootWeight_le_factor checked hq hq2 ho he

private theorem rectangle_root_product (checked : seededProfileOK seeded allowed rows = true) (S : Finset ℕ) (K J : ℕ → ℕ)
    (hp : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ S, keep q = true)
    (index : ∀ q ∈ S, 1 ≤ K q ∧ K q ≤ 20 ∧ J q < 9 ∧
      Odd (K q + J q) ∧ q+1=2^(K q)*5^(J q)) :
    ∏ q ∈ S, rootWeight rows q ≤ directedRootRectangle keep rows := by
  classical
  let key (q : ℕ) := (K q, J q)
  let F (x : ℕ × ℕ) := directedRootFilteredFactor keep rows x.1 x.2
  have inj : ∀ q ∈ S, ∀ r ∈ S, key q = key r → q=r := by
    intro q hq r hr eq
    have hk : K q = K r := congrArg Prod.fst eq
    have hj : J q = J r := congrArg Prod.snd eq
    have e := (index q hq).2.2.2.2
    rw [hk, hj, ← (index r hr).2.2.2.2] at e
    omega
  have sub : S.image key ⊆ (Finset.Icc 1 20) ×ˢ (Finset.range 9) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(index q hq).1, (index q hq).2.1⟩,
      Finset.mem_range.mpr (index q hq).2.2.1⟩
  calc
    _ ≤ ∏ q ∈ S, F (key q) := Finset.prod_le_prod (fun q _ => rootWeight_nonneg checked q)
      (fun q hq => rootWeight_le_filtered checked (hp q hq).1 (hp q hq).2 (kept q hq)
        (index q hq).2.2.2.1 (index q hq).2.2.2.2)
    _ = ∏ x ∈ S.image key, F x := (Finset.prod_image inj).symm
    _ ≤ ∏ x ∈ (Finset.Icc 1 20) ×ˢ (Finset.range 9), F x :=
      Finset.prod_le_prod_of_subset_of_one_le sub
        (fun x _ => zero_le_one.trans (filteredFactor_one checked keep x.1 x.2)) (fun x _ _ => filteredFactor_one checked keep x.1 x.2)
    _ = _ := Finset.prod_product _ _ F

private def fiberCap (j : ℕ) : ℚ :=
  let u : ℕ := 2^20*5^j
  (u : ℚ)/((u : ℚ)-2)

private theorem large_first_index_product (checked : seededProfileOK seeded allowed rows = true) (S : Finset ℕ) (K J : ℕ → ℕ)
    (hp : ∀ q ∈ S, 2 < q)
    (index : ∀ q ∈ S, 20 < K q ∧ J q < 9 ∧ q+1=2^(K q)*5^(J q)) :
    ∏ q ∈ S, rootWeight rows q ≤ ∏ j ∈ Finset.range 9, fiberCap j := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.range 9) (g := J)
    (fun q hq => Finset.mem_range.mpr (index q hq).2.1) (rootWeight rows)]
  refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q) ?_
  intro j _
  let T := S.filter fun q => J q = j
  have sub : T ⊆ S := Finset.filter_subset _ _
  calc
    _ ≤ ∏ q ∈ T, terminalFactor q := Finset.prod_le_prod (fun q _ => rootWeight_nonneg checked q)
      (fun q hq => rootWeight_le checked (hp q (sub hq)))
    _ ≤ fiberCap j := by
      have hpow : 1 ≤ (5 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
      apply fiber_bound (u := 2^20*5^j) (by omega)
      intro q hq
      have eq := (Finset.mem_filter.mp hq).2
      obtain ⟨hk, _, he⟩ := index q (sub hq)
      refine ⟨K q - 20, by omega, ?_⟩
      calc
        q+1 = 2^(K q)*5^j := eq ▸ he
        _ = 2^(K q-20)*(2^20*5^j) := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega

private theorem product_non_three (checked : seededProfileOK seeded allowed rows = true) (S : Finset ℕ)
    (prime : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ S, keep q = true)
    (ne_three : ∀ q ∈ S, q ≠ 3)
    (leaf : ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    ∏ q ∈ S, rootWeight rows q ≤ directedRootRectangle keep rows/(1-directedRootTailLoss) := by
  classical
  choose! K J form using (fun q hq =>
    root_index_form (prime q hq).1 (prime q hq).2 (ne_three q hq) (leaf q hq))
  let C := S.filter fun q => J q < 9
  let Z := S.filter fun q => ¬ J q < 9
  let D := C.filter fun q => K q ≤ 20
  let T := C.filter fun q => ¬ K q ≤ 20
  have csub : C ⊆ S := Finset.filter_subset _ _
  have zsub : Z ⊆ S := Finset.filter_subset _ _
  have dsub : D ⊆ C := Finset.filter_subset _ _
  have tsub : T ⊆ C := Finset.filter_subset _ _
  have gt (q) (hq : q ∈ S) : 2 < q := by have := (prime q hq).1.two_le; have := (prime q hq).2; omega
  have rect := rectangle_root_product checked D K J (fun q hq => prime q (csub (dsub hq)))
    (fun q hq => kept q (csub (dsub hq))) (by
    intro q hq
    obtain ⟨hk, ho, he⟩ := form q (csub (dsub hq))
    exact ⟨hk, (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp (dsub hq)).2, ho, he⟩)
  have tailK := large_first_index_product checked T K J (fun q hq => gt q (csub (tsub hq))) (by
    intro q hq
    exact ⟨lt_of_not_ge (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp (tsub hq)).2,
      (form q (csub (tsub hq))).2.2⟩)
  have tailJ : ∏ q ∈ Z, rootWeight rows q ≤ (5:ℚ)^9/((5:ℚ)^9-3) := by
    refine (Finset.prod_le_prod (g := terminalFactor) (fun q _ => rootWeight_nonneg checked q)
      (fun q hq => rootWeight_le checked (gt q (zsub hq)))).trans ?_
    apply zleaf_bound (z := 5) (by decide) 9 (by decide)
    intro q hq
    obtain ⟨hk, _, he⟩ := form q (zsub hq)
    exact ⟨K q, J q, hk, le_of_not_gt (Finset.mem_filter.mp hq).2, he⟩
  have nn (U : Finset ℕ) : 0 ≤ ∏ q ∈ U, rootWeight rows q := Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q
  have rect_nn := (nn D).trans rect
  have cap_nn := (nn T).trans tailK
  have caps : (∏ j ∈ Finset.range 9, fiberCap j)*((5:ℚ)^9/((5:ℚ)^9-3)) ≤
      1/(1-directedRootTailLoss) := by decide +kernel
  calc
    _ = (∏ q ∈ C, rootWeight rows q)*(∏ q ∈ Z, rootWeight rows q) :=
      (Finset.prod_filter_mul_prod_filter_not S (fun q => J q < 9) (rootWeight rows)).symm
    _ = ((∏ q ∈ D, rootWeight rows q)*(∏ q ∈ T, rootWeight rows q))*(∏ q ∈ Z, rootWeight rows q) := by
      rw [Finset.prod_filter_mul_prod_filter_not C (fun q => K q ≤ 20) (rootWeight rows)]
    _ ≤ (directedRootRectangle keep rows*(∏ j ∈ Finset.range 9, fiberCap j))*((5:ℚ)^9/((5:ℚ)^9-3)) :=
      mul_le_mul (mul_le_mul rect tailK (nn T) rect_nn) tailJ (nn Z) (mul_nonneg rect_nn cap_nn)
    _ = directedRootRectangle keep rows*((∏ j ∈ Finset.range 9, fiberCap j)*((5:ℚ)^9/((5:ℚ)^9-3))) := mul_assoc _ _ _
    _ ≤ directedRootRectangle keep rows*(1/(1-directedRootTailLoss)) := mul_le_mul_of_nonneg_left caps rect_nn
    _ = _ := by ring

/-- A uniform certificate for every finite root set supported on two and five. -/
theorem five_directed_root_product_bound (checked : seededProfileOK seeded allowed rows = true) (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ L, keep q = true)
    (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    (∏ q ∈ L, abundance q*profileWeight rows q) ≤
      (abundance 3*profileWeight rows 3)*directedRootRectangle keep rows/(1-directedRootTailLoss) := by
  classical
  let S := L.filter fun q => ¬q=3
  have sub : S ⊆ L := Finset.filter_subset _ _
  have rest := product_non_three checked S (fun q hq => prime q (sub hq)) (fun q hq => kept q (sub hq))
    (fun _ hq => (Finset.mem_filter.mp hq).2) (fun q hq => leaf q (sub hq))
  have three : ∏ q ∈ L.filter (fun q => q=3), rootWeight rows q ≤ (abundance 3*profileWeight rows 3) := by
    rw [Finset.filter_eq']
    split_ifs
    · rw [Finset.prod_singleton]
    · rw [Finset.prod_empty]
      exact rootWeight_one checked (by decide)
  calc
    _ = (∏ q ∈ L.filter (fun q => q=3), rootWeight rows q)*(∏ q ∈ S, rootWeight rows q) :=
      (Finset.prod_filter_mul_prod_filter_not L (fun q => q=3) (rootWeight rows)).symm
    _ ≤ (abundance 3*profileWeight rows 3)*(directedRootRectangle keep rows/(1-directedRootTailLoss)) :=
      mul_le_mul three rest (Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q) (rootWeight_nonneg checked 3)
    _ = _ := by ring

end

theorem simple_product_lt {a e : ℕ} {P D : Finset ℕ} (sub : D⊆P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p)) :
    (∏ p ∈ D, (p+1)) < 2*(∏ p ∈ D, p) := by
  let T := P \ D
  have hs : (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) = ∏ p ∈ P, (p+1) := Finset.prod_sdiff sub
  have hp : (∏ p ∈ T, p)*(∏ p ∈ D, p) = ∏ p ∈ P, p := Finset.prod_sdiff sub
  have hle : (∏ p ∈ T, p) ≤ ∏ p ∈ T, (p+1) := Finset.prod_le_prod' fun p _ => by omega
  have hpos : 0 < (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) := by
    apply Nat.mul_pos <;> apply Finset.prod_pos <;> intros <;> omega
  by_contra! bad
  have upper : 2*(∏ p ∈ P, p) ≤ ∏ p ∈ P, (p+1) := by
    calc
      _ = (∏ p ∈ T, p)*(2*(∏ p ∈ D, p)) := by rw [←hp]; ring
      _ ≤ (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) := Nat.mul_le_mul hle bad
      _ = _ := hs
  have strict : 2^a*5^e < (2^a+1)*(1+5^e) := by
    calc
      2^a*5^e < (2^a+1)*5^e := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
      _ ≤ (2^a+1)*(1+5^e) := Nat.mul_le_mul_left _ (by omega)
  have contra : 2^(a+1)*5^e*(∏ p ∈ P, p) < (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) := by
    calc
      _ = (2^a*5^e)*(2*(∏ p ∈ P, p)) := by rw [pow_succ]; ring
      _ ≤ (2^a*5^e)*(∏ p ∈ P, (p+1)) := Nat.mul_le_mul_left _ upper
      _ < _ := Nat.mul_lt_mul_of_pos_right strict (hs ▸ hpos)
  exact (Nat.lt_irrefl _) (balance ▸ contra)

theorem five_odd_core_small_primes {a e : ℕ} {P : Finset ℕ}
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P) :
    ∀ p ≤ 85, p ∈ P ↔ p ∈ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) := by
  intro p small
  let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
  change p ∈ P ↔ p ∈ D
  refine ⟨fun hp => ?_,fun h => core h⟩
  by_contra absent
  have grew : insert p D ⊆ P := Finset.insert_subset hp core
  have bound := simple_product_lt grew balance
  rw [Finset.prod_insert absent,Finset.prod_insert absent,
    show (∏ q ∈ D, (q+1)) = 264110109208461967360000000 by decide +kernel,
    show (∏ q ∈ D, q) = 133597401152914293061087803 by decide +kernel] at bound
  omega

def oddFourCore : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}

def oddFourSlots : List (ℕ × ℕ) := [(7,13),(13,103),(19,37),(31,61),(37,73),(79,157),(157,313)]

def oddFourSlotFloor (large : Bool) (p : ℕ) : Prop :=
  if large then 102793≤p else p=997 ∨ 102793≤p

def oddFourTrialDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

def oddFourSlotGate (missing : ℕ) (large : Bool) (p : ℕ) : Bool :=
  decide ((p=3 ∨ p%3=1) ∧ (85<p ∨ p∈oddFourCore) ∧ p≠missing ∧
    ¬3∣p+1 ∧ ¬313∣p+1 ∧ ¬missing∣p+1) &&
  (if large then decide (499∣p+1 → 102793≤p) else decide (499∣p+1 → p=997 ∨ 102793≤p)) &&
  oddFourSlots.all (fun s => decide (p=s.2 ∨ ¬s.1∣p+1)) &&
  oddFourTrialDivisors.all (fun d => decide (p≤d ∨ ¬d∣p))

theorem odd_four_slot_gate_true {a e missing : ℕ} {large : Bool} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (no2mod3 : ∀ p∈P, p%3≠2)
    (core : oddFourCore⊆P) (absent : missing∉P) (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5)
    (no313 : ∀ p∈P, ¬313∣p+1)
    (floor499 : ∀ p∈P, 499∣p+1 → oddFourSlotFloor large p) :
    ∀ p∈P, oddFourSlotGate missing large p = true := by
  obtain ⟨close,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have single5 {c : ℕ} (h : c≠5) : c∉({5}:Finset ℕ) := fun t => h (Finset.mem_singleton.mp t)
  have no3 := blocked 3 (by decide) (by decide) (by decide) (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slots : ∀ s∈oddFourSlots, s.1.Prime ∧ s.1≠2 ∧ s.1≠5 ∧ s.1∣s.2+1 ∧ s.2∈oddFourCore :=
    by decide +kernel
  intro p hp
  have small : 85<p ∨ p∈oddFourCore := by
    by_cases le : p≤85
    · exact Or.inr ((five_odd_core_small_primes balance core p le).mp hp)
    · exact Or.inl (by omega)
  have mod3 : p=3 ∨ p%3=1 := by
    by_cases same : p=3
    · exact Or.inl same
    have nz : p%3≠0 := fun h => same
      (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime p hp).1).mp (Nat.dvd_of_mod_eq_zero h)).symm)
    have n2 := no2mod3 p hp
    exact Or.inr (by omega)
  have opening : decide ((p=3 ∨ p%3=1) ∧ (85<p ∨ p∈oddFourCore) ∧ p≠missing ∧
      ¬3∣p+1 ∧ ¬313∣p+1 ∧ ¬missing∣p+1) = true :=
    decide_eq_true ⟨mod3,small,fun h => absent (h ▸ hp),no3 p hp,no313 p hp,
      fun div => absent (close missing mp m2 (single5 m5) p hp div)⟩
  have lower : (if large then decide (499∣p+1 → 102793≤p)
      else decide (499∣p+1 → p=997 ∨ 102793≤p)) = true := by
    cases large
    · change decide (499∣p+1 → p=997 ∨ 102793≤p) = true
      exact decide_eq_true (floor499 p hp)
    · change decide (499∣p+1 → 102793≤p) = true
      exact decide_eq_true (floor499 p hp)
  have slot : oddFourSlots.all (fun s => decide (p=s.2 ∨ ¬s.1∣p+1)) = true := by
    apply List.all_eq_true.mpr
    intro s hs
    obtain ⟨sp,s2,s5,div,mem⟩ := slots s hs
    apply decide_eq_true
    refine or_iff_not_imp_right.mpr fun d => ?_
    exact unique s.1 sp s2 (single5 s5) p hp s.2 (core mem) (by simpa using d) div
  have trial : oddFourTrialDivisors.all (fun d => decide (p≤d ∨ ¬d∣p)) = true := by
    have nonunit : ∀ d∈oddFourTrialDivisors, 1<d := by decide +kernel
    apply List.all_eq_true.mpr
    intro d hd
    apply decide_eq_true
    by_cases h : p≤d
    · exact Or.inl h
    · right
      intro div
      rcases (Nat.dvd_prime (prime p hp).1).mp div with one|eq
      · have lo := nonunit d hd
        omega
      · omega
  unfold oddFourSlotGate
  rw [opening,lower,slot,trial]
  rfl

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourHighTrialDivisors : List ℕ :=
  [67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,
    167,173,179,181,191,193,197,199]

theorem windowValue_le_of_cases {permitted : ℕ → Bool} {K r : ℕ} {w : ℕ → ℚ} {cap : ℚ}
    (one : 1≤cap) (tail : parentTail K r≤cap)
    (entries : ∀ i : Fin K, permitted (primeParent r i.val)=false ∨
      abundance (primeParent r i.val)*w (primeParent r i.val)≤cap) :
    windowValue permitted K w r≤cap := by
  have maxBound (xs : List ℚ) (all : ∀ x∈xs, x≤cap) : maxList (parentTail K r) xs≤cap := by
    induction xs with
    | nil => exact tail
    | cons x xs ih =>
      change max x (maxList (parentTail K r) xs)≤cap
      exact max_le (all x List.mem_cons_self) (ih (fun y hy => all y (List.mem_cons_of_mem x hy)))
  unfold windowValue
  apply maxBound
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain excluded | charge := entries ⟨i,List.mem_range.mp hi⟩
  · change permitted (primeParent r i) = false at excluded
    simpa only [excluded,Bool.false_eq_true,if_false] using one
  · change abundance (primeParent r i)*w (primeParent r i)≤cap at charge
    change (if permitted (primeParent r i) then abundance (primeParent r i)*w (primeParent r i) else 1)≤cap
    split
    · exact charge
    · exact one

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFour997Slots : List (ℕ × ℕ) := oddFourSlots ++ [(499,997)]

def oddFour997Special : Finset ℕ := {3,7,13,19,31,37,79,157,313,499}

def oddFour997Gate (missing p : ℕ) : Bool :=
  oddFourSlotGate missing false p &&
    oddFourHighTrialDivisors.all (fun d => decide (p≤d ∨ ¬d∣p)) &&
    decide ((499∣p+1 → p=997) ∧ (997∣p+1 → 121633≤p))

def oddFour997Keep (missing p : ℕ) : Bool :=
  if p≤30000 then oddFour997Gate missing p else true

set_option maxRecDepth 12000 in
theorem five_odd_four_997_gate {a e missing : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (absent : missing∉P) (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5)
    (no313 : ∀ p∈P, ¬313∣p+1) (p997 : 997∈P)
    (supplier : ∃ p∈P, 997∣p+1 ∧ 121633≤p) :
    ∀ p∈P, oddFour997Gate missing p=true := by
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have fixed499 (p : ℕ) (hp : p∈P) (div : 499∣p+1) : p=997 :=
    unique 499 (by decide +kernel) (by decide) (by decide) p hp 997 p997 div (by decide)
  have first := odd_four_slot_gate_true (large:=false) prime balance odd no2mod3
    core absent mp m2 m5 no313 (fun p hp d => by
      unfold oddFourSlotFloor
      exact Or.inl (fixed499 p hp d))
  have nonunit : ∀ d∈oddFourHighTrialDivisors, 1<d := by decide +kernel
  obtain ⟨r,hr,div,large⟩ := supplier
  intro p hp
  simp only [oddFour997Gate,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨first p hp,List.all_eq_true.mpr ?_⟩,fixed499 p hp,?_⟩
  · intro d hd
    apply decide_eq_true
    by_cases h : p≤d
    · exact Or.inl h
    · right
      intro eq
      rcases (Nat.dvd_prime (prime p hp).1).mp eq with one|same
      · have lo := nonunit d hd
        omega
      · omega
  · intro pd
    rwa [unique 997 (by decide +kernel) (by decide) (by decide) p hp r hr pd div]

set_option maxRecDepth 12000 in
theorem five_odd_four_997_excludes {a e missing : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddFour997Special (fun _ => oddFour997Gate missing) rows = true)
    (slotCap : ∀ s∈oddFour997Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangle (oddFour997Keep missing) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (core : oddFourCore⊆P) (absent : missing∉P) (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5)
    (no313 : ∀ p∈P, ¬313∣p+1) (p997 : 997∈P)
    (supplier : ∃ p∈P, 997∣p+1 ∧ 121633≤p) : False := by
  have gate := five_odd_four_997_gate prime balance odd no2mod3 core absent mp m2 m5 no313 p997 supplier
  have range := directed_profile_ranges checked
  obtain ⟨_,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slotData : ∀ s∈oddFour997Slots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 ∧ (s.2∈oddFourCore ∨ s.2=997) := by decide +kernel
  have specialData : ∀ r∈oddFour997Special, r=3 ∨ r=313 ∨
      ∃ s∈oddFour997Slots, s.1=r := by decide +kernel
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (sr : r∈oddFour997Special)
      (div : r∣1+p) : abundance p*profileWeight rows p ≤ profileWeight rows r := by
    have dr : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases specialData r sr with rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dr).elim
    · exact (no313 p hp dr).elim
    · obtain ⟨sp,s2,s5,sd,whereMem⟩ := slotData s hs
      have mem : s.2∈P := whereMem.elim (fun h => core h) (fun h => h.symm ▸ p997)
      have same : p=s.2 := unique s.1 sp s2 s5 p hp s.2 mem (eq.symm ▸ dr) sd
      rw [same,←eq]
      exact slotCap s hs
  obtain ⟨L,sub,leaves,lower⟩ :=
    five_directed_weighted_leaves checked prime balance (fun p hp _ _ _ _ => gate p hp) special
  have keep (p : ℕ) (hp : p∈L) : oddFour997Keep missing p=true := by
    unfold oddFour997Keep
    split
    · exact gate p (sub hp)
    · rfl
  have upper := five_directed_root_product_bound (keep := oddFour997Keep missing) range L
    (fun p hp => prime p (sub hp)) keep leaves
  have weight_pos : 0 ≤ ∏ q∈L, abundance q*profileWeight rows q :=
    Finset.prod_nonneg fun q _ => mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (seededProfile_bounds range q).1)
  have seed5 : (1+(5:ℚ)^e)/(5:ℚ)^e = 1+1/(5:ℚ)^e := by
    rw [add_div,div_self (by positivity),add_comm]
  rw [seed5] at lower
  have coeff (b : ℚ) (hb : 1≤b) {i j : ℕ} (h : i≤j) : 1+1/b^j ≤ 1+1/b^i :=
    add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
  have impossible : (2:ℚ) < 2 := calc
    (2:ℚ) ≤ _ := lower
    _ ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*(∏ q∈L, abundance q*profileWeight rows q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (coeff 2 (by norm_num) minimum)
        (coeff 5 (by norm_num) emin) (by positivity) (by positivity)) weight_pos
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (by positivity)
    _ < _ := gap
  exact lt_irrefl _ impossible

private def oddFour997Rows487 : List ParentWeight := [
  ⟨3, 0, 1⟩,
  ⟨7, 0, 35840/32919⟩,
  ⟨13, 0, 33280/32919⟩,
  ⟨19, 0, 22800/21877⟩,
  ⟨31, 0, 71424/70231⟩,
  ⟨37, 0, 22200/21877⟩,
  ⟨61, 28, 70272/70231⟩,
  ⟨73, 13, 21900/21877⟩,
  ⟨79, 0, 316/313⟩,
  ⟨103, 7, 32960/32919⟩,
  ⟨127, 13, 31750/31731⟩,
  ⟨157, 0, 314/313⟩,
  ⟨199, 1, 127360/127029⟩,
  ⟨313, 0, 1⟩,
  ⟨397, 29, 127040/127029⟩,
  ⟨499, 0, 33433/33399⟩,
  ⟨823, 39, 32920/32919⟩,
  ⟨997, 66, 66799/66798⟩,
  ⟨1249, 11, 14988/14987⟩,
  ⟨1279, 1, 163712/163611⟩,
  ⟨1459, 1, 21885/21877⟩,
  ⟨1951, 7, 70236/70231⟩,
  ⟨1999, 4, 127936/127923⟩,
  ⟨2539, 1, 63475/63462⟩,
  ⟨2557, 1, 163648/163611⟩,
  ⟨2683, 29, 236104/236101⟩,
  ⟨2917, 14, 43755/43754⟩,
  ⟨3049, 3, 12196/12195⟩,
  ⟨4999, 15, 79984/79983⟩,
  ⟨5077, 24, 126925/126924⟩,
  ⟨5113, 6, 163616/163611⟩,
  ⟨5119, 24, 127975/127974⟩,
  ⟨8191, 1, 131056/131047⟩,
  ⟨12703, 9, 127030/127029⟩,
  ⟨12799, 9, 127990/127989⟩,
  ⟨15607, 8, 140463/140462⟩,
  ⟨15991, 1, 127928/127923⟩,
  ⟨16381, 7, 131048/131047⟩,
  ⟨17467, 7, 139736/139735⟩,
  ⟨20479, 6, 143353/143352⟩,
  ⟨24979, 1, 74937/74935⟩,
  ⟨31981, 3, 127924/127923⟩,
  ⟨40903, 3, 163612/163611⟩,
  ⟨41149, 3, 164596/164595⟩,
  ⟨49957, 2, 149871/149870⟩,
  ⟨58339, 2, 175017/175016⟩,
  ⟨118051, 1, 236102/236101⟩,
  ⟨121633, 1, 243266/243265⟩
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row0 :
    let r : ParentWeight := ⟨3, 0, 1⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row1 :
    let r : ParentWeight := ⟨7, 0, 35840/32919⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row2 :
    let r : ParentWeight := ⟨13, 0, 33280/32919⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row3 :
    let r : ParentWeight := ⟨19, 0, 22800/21877⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row4 :
    let r : ParentWeight := ⟨31, 0, 71424/70231⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row5 :
    let r : ParentWeight := ⟨37, 0, 22200/21877⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row6 :
    let r : ParentWeight := ⟨61, 28, 70272/70231⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row7 :
    let r : ParentWeight := ⟨73, 13, 21900/21877⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row8 :
    let r : ParentWeight := ⟨79, 0, 316/313⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row9 :
    let r : ParentWeight := ⟨103, 7, 32960/32919⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row10 :
    let r : ParentWeight := ⟨127, 13, 31750/31731⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row11 :
    let r : ParentWeight := ⟨157, 0, 314/313⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row12 :
    let r : ParentWeight := ⟨199, 1, 127360/127029⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row13 :
    let r : ParentWeight := ⟨313, 0, 1⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row14 :
    let r : ParentWeight := ⟨397, 29, 127040/127029⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row15 :
    let r : ParentWeight := ⟨499, 0, 33433/33399⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row16 :
    let r : ParentWeight := ⟨823, 39, 32920/32919⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row17 :
    let r : ParentWeight := ⟨997, 66, 66799/66798⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row18 :
    let r : ParentWeight := ⟨1249, 11, 14988/14987⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row19 :
    let r : ParentWeight := ⟨1279, 1, 163712/163611⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row20 :
    let r : ParentWeight := ⟨1459, 1, 21885/21877⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row21 :
    let r : ParentWeight := ⟨1951, 7, 70236/70231⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row22 :
    let r : ParentWeight := ⟨1999, 4, 127936/127923⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row23 :
    let r : ParentWeight := ⟨2539, 1, 63475/63462⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row24 :
    let r : ParentWeight := ⟨2557, 1, 163648/163611⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row25 :
    let r : ParentWeight := ⟨2683, 29, 236104/236101⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row26 :
    let r : ParentWeight := ⟨2917, 14, 43755/43754⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row27 :
    let r : ParentWeight := ⟨3049, 3, 12196/12195⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row28 :
    let r : ParentWeight := ⟨4999, 15, 79984/79983⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row29 :
    let r : ParentWeight := ⟨5077, 24, 126925/126924⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row30 :
    let r : ParentWeight := ⟨5113, 6, 163616/163611⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row31 :
    let r : ParentWeight := ⟨5119, 24, 127975/127974⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row32 :
    let r : ParentWeight := ⟨8191, 1, 131056/131047⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row33 :
    let r : ParentWeight := ⟨12703, 9, 127030/127029⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row34 :
    let r : ParentWeight := ⟨12799, 9, 127990/127989⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row35 :
    let r : ParentWeight := ⟨15607, 8, 140463/140462⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row36 :
    let r : ParentWeight := ⟨15991, 1, 127928/127923⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row37 :
    let r : ParentWeight := ⟨16381, 7, 131048/131047⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row38 :
    let r : ParentWeight := ⟨17467, 7, 139736/139735⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row39 :
    let r : ParentWeight := ⟨20479, 6, 143353/143352⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row40 :
    let r : ParentWeight := ⟨24979, 1, 74937/74935⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row41 :
    let r : ParentWeight := ⟨31981, 3, 127924/127923⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row42 :
    let r : ParentWeight := ⟨40903, 3, 163612/163611⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row43 :
    let r : ParentWeight := ⟨41149, 3, 164596/164595⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row44 :
    let r : ParentWeight := ⟨49957, 2, 149871/149870⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row45 :
    let r : ParentWeight := ⟨58339, 2, 175017/175016⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row46 :
    let r : ParentWeight := ⟨118051, 1, 236102/236101⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row47 :
    let r : ParentWeight := ⟨121633, 1, 243266/243265⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 487) r.width (profileWeight oddFour997Rows487) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem rowsChecked :
    directedProfileOK oddFour997Special (fun _ => oddFour997Gate 487) oddFour997Rows487=true := by
  apply List.all_eq_true.mpr
  intro row mem
  simp only [oddFour997Rows487,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact decide_eq_true row0
  · exact decide_eq_true row1
  · exact decide_eq_true row2
  · exact decide_eq_true row3
  · exact decide_eq_true row4
  · exact decide_eq_true row5
  · exact decide_eq_true row6
  · exact decide_eq_true row7
  · exact decide_eq_true row8
  · exact decide_eq_true row9
  · exact decide_eq_true row10
  · exact decide_eq_true row11
  · exact decide_eq_true row12
  · exact decide_eq_true row13
  · exact decide_eq_true row14
  · exact decide_eq_true row15
  · exact decide_eq_true row16
  · exact decide_eq_true row17
  · exact decide_eq_true row18
  · exact decide_eq_true row19
  · exact decide_eq_true row20
  · exact decide_eq_true row21
  · exact decide_eq_true row22
  · exact decide_eq_true row23
  · exact decide_eq_true row24
  · exact decide_eq_true row25
  · exact decide_eq_true row26
  · exact decide_eq_true row27
  · exact decide_eq_true row28
  · exact decide_eq_true row29
  · exact decide_eq_true row30
  · exact decide_eq_true row31
  · exact decide_eq_true row32
  · exact decide_eq_true row33
  · exact decide_eq_true row34
  · exact decide_eq_true row35
  · exact decide_eq_true row36
  · exact decide_eq_true row37
  · exact decide_eq_true row38
  · exact decide_eq_true row39
  · exact decide_eq_true row40
  · exact decide_eq_true row41
  · exact decide_eq_true row42
  · exact decide_eq_true row43
  · exact decide_eq_true row44
  · exact decide_eq_true row45
  · exact decide_eq_true row46
  · exact decide_eq_true row47

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root1 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 1 j =
      (9765625/9756537:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 1 0 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^1*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 1 1 = (1:ℚ) := by
    have parity : ¬Odd (1+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 1 2 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^1*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 1 3 = (1:ℚ) := by
    have parity : ¬Odd (1+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 1 4 = (15000/14987:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^1*5^4-1)=true := by decide +kernel
    have parity : Odd (1+4:ℕ) := by decide
    have he : ((2:ℕ)^1*5^4-1)=1249 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 1249≤30000 := by decide
    have prime : Nat.Prime 1249 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 1 5 = (1:ℚ) := by
    have parity : ¬Odd (1+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 1 6 = (15625/15624:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^1*5^6-1)=true := by decide +kernel
    have parity : Odd (1+6:ℕ) := by decide
    have he : ((2:ℕ)^1*5^6-1)=31249 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬31249≤30000 := by decide
    have permitted : permittedParent 1 ∅ 31249 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 1 7 = (1:ℚ) := by
    have parity : ¬Odd (1+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 1 8 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^1*5^8-1)=true := by decide +kernel
    have parity : Odd (1+8:ℕ) := by decide
    have he : ((2:ℕ)^1*5^8-1)=781249 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬781249≤30000 := by decide
    have permitted : permittedParent 1 ∅ 781249 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root2 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 2 j =
      (268000000/243556641:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 2 0 = (1:ℚ) := by
    have parity : ¬Odd (2+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 2 1 = (24000/21877:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^2*5^1-1)=true := by decide +kernel
    have parity : Odd (2+1:ℕ) := by decide
    have he : ((2:ℕ)^2*5^1-1)=19 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 19≤30000 := by decide
    have prime : Nat.Prime 19 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 2 2 = (1:ℚ) := by
    have parity : ¬Odd (2+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 2 3 = (33500/33399:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^2*5^3-1)=true := by decide +kernel
    have parity : Odd (2+3:ℕ) := by decide
    have he : ((2:ℕ)^2*5^3-1)=499 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 499≤30000 := by decide
    have prime : Nat.Prime 499 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 2 4 = (1:ℚ) := by
    have parity : ¬Odd (2+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 2 5 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^2*5^5-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 2 6 = (1:ℚ) := by
    have parity : ¬Odd (2+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 2 7 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^2*5^7-1)=true := by decide +kernel
    have parity : Odd (2+7:ℕ) := by decide
    have he : ((2:ℕ)^2*5^7-1)=312499 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬312499≤30000 := by decide
    have permitted : permittedParent 1 ∅ 312499 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 2 8 = (1:ℚ) := by
    have parity : ¬Odd (2+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root3 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 3 j =
      (655360000000000000000/522597046365696582567:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 3 0 = (40960/32919:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^3*5^0-1)=true := by decide +kernel
    have parity : Odd (3+0:ℕ) := by decide
    have he : ((2:ℕ)^3*5^0-1)=7 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 7≤30000 := by decide
    have prime : Nat.Prime 7 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 3 1 = (1:ℚ) := by
    have parity : ¬Odd (3+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 3 2 = (128000/127029:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^3*5^2-1)=true := by decide +kernel
    have parity : Odd (3+2:ℕ) := by decide
    have he : ((2:ℕ)^3*5^2-1)=199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 199≤30000 := by decide
    have prime : Nat.Prime 199 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 3 3 = (1:ℚ) := by
    have parity : ¬Odd (3+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 3 4 = (80000/79983:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^3*5^4-1)=true := by decide +kernel
    have parity : Odd (3+4:ℕ) := by decide
    have he : ((2:ℕ)^3*5^4-1)=4999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 4999≤30000 := by decide
    have prime : Nat.Prime 4999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 3 5 = (1:ℚ) := by
    have parity : ¬Odd (3+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 3 6 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^3*5^6-1)=true := by decide +kernel
    have parity : Odd (3+6:ℕ) := by decide
    have he : ((2:ℕ)^3*5^6-1)=124999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬124999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 124999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 3 7 = (1:ℚ) := by
    have parity : ¬Odd (3+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 3 8 = (1562500/1562499:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^3*5^8-1)=true := by decide +kernel
    have parity : Odd (3+8:ℕ) := by decide
    have he : ((2:ℕ)^3*5^8-1)=3124999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬3124999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 3124999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root4 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 4 j =
      (640000000000000000/625597395980689899:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 4 0 = (1:ℚ) := by
    have parity : ¬Odd (4+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 4 1 = (320/313:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^4*5^1-1)=true := by decide +kernel
    have parity : Odd (4+1:ℕ) := by decide
    have he : ((2:ℕ)^4*5^1-1)=79 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 79≤30000 := by decide
    have prime : Nat.Prime 79 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 4 2 = (1:ℚ) := by
    have parity : ¬Odd (4+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 4 3 = (128000/127923:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^4*5^3-1)=true := by decide +kernel
    have parity : Odd (4+3:ℕ) := by decide
    have he : ((2:ℕ)^4*5^3-1)=1999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 1999≤30000 := by decide
    have prime : Nat.Prime 1999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 4 4 = (1:ℚ) := by
    have parity : ¬Odd (4+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 4 5 = (25000/24999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^4*5^5-1)=true := by decide +kernel
    have parity : Odd (4+5:ℕ) := by decide
    have he : ((2:ℕ)^4*5^5-1)=49999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬49999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 49999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 4 6 = (1:ℚ) := by
    have parity : ¬Odd (4+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 4 7 = (625000/624999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^4*5^7-1)=true := by decide +kernel
    have parity : Odd (4+7:ℕ) := by decide
    have he : ((2:ℕ)^4*5^7-1)=1249999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬1249999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 1249999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 4 8 = (1:ℚ) := by
    have parity : ¬Odd (4+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root5 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 5 j =
      (153600000000/146314559923:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 5 0 = (73728/70231:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^5*5^0-1)=true := by decide +kernel
    have parity : Odd (5+0:ℕ) := by decide
    have he : ((2:ℕ)^5*5^0-1)=31 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 31≤30000 := by decide
    have prime : Nat.Prime 31 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 5 1 = (1:ℚ) := by
    have parity : ¬Odd (5+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 5 2 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^5*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 5 3 = (1:ℚ) := by
    have parity : ¬Odd (5+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 5 4 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^5*5^4-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 5 5 = (1:ℚ) := by
    have parity : ¬Odd (5+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 5 6 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^5*5^6-1)=true := by decide +kernel
    have parity : Odd (5+6:ℕ) := by decide
    have he : ((2:ℕ)^5*5^6-1)=499999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬499999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 499999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 5 7 = (1:ℚ) := by
    have parity : ¬Odd (5+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 5 8 = (6250000/6249999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^5*5^8-1)=true := by decide +kernel
    have parity : Odd (5+8:ℕ) := by decide
    have he : ((2:ℕ)^5*5^8-1)=12499999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬12499999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 12499999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root6 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 6 j =
      (250000000000/249997400001:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 6 0 = (1:ℚ) := by
    have parity : ¬Odd (6+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 6 1 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^6*5^1-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 6 2 = (1:ℚ) := by
    have parity : ¬Odd (6+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 6 3 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^6*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 6 4 = (1:ℚ) := by
    have parity : ¬Odd (6+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 6 5 = (100000/99999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^6*5^5-1)=true := by decide +kernel
    have parity : Odd (6+5:ℕ) := by decide
    have he : ((2:ℕ)^6*5^5-1)=199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬199999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 6 6 = (1:ℚ) := by
    have parity : ¬Odd (6+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 6 7 = (2500000/2499999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^6*5^7-1)=true := by decide +kernel
    have parity : Odd (6+7:ℕ) := by decide
    have he : ((2:ℕ)^6*5^7-1)=4999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬4999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 4999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 6 8 = (1:ℚ) := by
    have parity : ¬Odd (6+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root7 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 7 j =
      (1280000000/1269208269:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 7 0 = (32000/31731:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^7*5^0-1)=true := by decide +kernel
    have parity : Odd (7+0:ℕ) := by decide
    have he : ((2:ℕ)^7*5^0-1)=127 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 127≤30000 := by decide
    have prime : Nat.Prime 127 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 7 1 = (1:ℚ) := by
    have parity : ¬Odd (7+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 7 2 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^7*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 7 3 = (1:ℚ) := by
    have parity : ¬Odd (7+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 7 4 = (40000/39999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^7*5^4-1)=true := by decide +kernel
    have parity : Odd (7+4:ℕ) := by decide
    have he : ((2:ℕ)^7*5^4-1)=79999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬79999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 79999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 7 5 = (1:ℚ) := by
    have parity : ¬Odd (7+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 7 6 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^7*5^6-1)=true := by decide +kernel
    have parity : Odd (7+6:ℕ) := by decide
    have he : ((2:ℕ)^7*5^6-1)=1999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬1999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 1999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 7 7 = (1:ℚ) := by
    have parity : ¬Odd (7+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 7 8 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^7*5^8-1)=true := by decide +kernel
    have parity : Odd (7+8:ℕ) := by decide
    have he : ((2:ℕ)^7*5^8-1)=49999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬49999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 49999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root8 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 8 j =
      (655360000000000000/654442298445763611:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 8 0 = (1:ℚ) := by
    have parity : ¬Odd (8+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 8 1 = (163840/163611:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^8*5^1-1)=true := by decide +kernel
    have parity : Odd (8+1:ℕ) := by decide
    have he : ((2:ℕ)^8*5^1-1)=1279 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 1279≤30000 := by decide
    have prime : Nat.Prime 1279 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 8 2 = (1:ℚ) := by
    have parity : ¬Odd (8+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 8 3 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^8*5^3-1)=true := by decide +kernel
    have parity : Odd (8+3:ℕ) := by decide
    have he : ((2:ℕ)^8*5^3-1)=31999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬31999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 31999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 8 4 = (1:ℚ) := by
    have parity : ¬Odd (8+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 8 5 = (400000/399999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^8*5^5-1)=true := by decide +kernel
    have parity : Odd (8+5:ℕ) := by decide
    have he : ((2:ℕ)^8*5^5-1)=799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬799999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 799999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 8 6 = (1:ℚ) := by
    have parity : ¬Odd (8+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 8 7 = (10000000/9999999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^8*5^7-1)=true := by decide +kernel
    have parity : Odd (8+7:ℕ) := by decide
    have he : ((2:ℕ)^8*5^7-1)=19999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬19999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 19999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 8 8 = (1:ℚ) := by
    have parity : ¬Odd (8+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root9 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 9 j =
      (12800000000000/12798899872011:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 9 0 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^9*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 9 1 = (1:ℚ) := by
    have parity : ¬Odd (9+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 9 2 = (128000/127989:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^9*5^2-1)=true := by decide +kernel
    have parity : Odd (9+2:ℕ) := by decide
    have he : ((2:ℕ)^9*5^2-1)=12799 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 12799≤30000 := by decide
    have prime : Nat.Prime 12799 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 9 3 = (1:ℚ) := by
    have parity : ¬Odd (9+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 9 4 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^9*5^4-1)=true := by decide +kernel
    have parity : Odd (9+4:ℕ) := by decide
    have he : ((2:ℕ)^9*5^4-1)=319999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬319999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 319999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 9 5 = (1:ℚ) := by
    have parity : ¬Odd (9+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 9 6 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^9*5^6-1)=true := by decide +kernel
    have parity : Odd (9+6:ℕ) := by decide
    have he : ((2:ℕ)^9*5^6-1)=7999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬7999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 7999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 9 7 = (1:ℚ) := by
    have parity : ¬Odd (9+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 9 8 = (100000000/99999999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^9*5^8-1)=true := by decide +kernel
    have parity : Odd (9+8:ℕ) := by decide
    have he : ((2:ℕ)^9*5^8-1)=199999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬199999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 199999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root10 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 10 j =
      (2560000000000/2559479936013:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 10 0 = (1:ℚ) := by
    have parity : ¬Odd (10+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 10 1 = (64000/63987:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^10*5^1-1)=true := by decide +kernel
    have parity : Odd (10+1:ℕ) := by decide
    have he : ((2:ℕ)^10*5^1-1)=5119 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 5119≤30000 := by decide
    have prime : Nat.Prime 5119 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 10 2 = (1:ℚ) := by
    have parity : ¬Odd (10+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 10 3 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^10*5^3-1)=true := by decide +kernel
    have parity : Odd (10+3:ℕ) := by decide
    have he : ((2:ℕ)^10*5^3-1)=127999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬127999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 127999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 10 4 = (1:ℚ) := by
    have parity : ¬Odd (10+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 10 5 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^10*5^5-1)=true := by decide +kernel
    have parity : Odd (10+5:ℕ) := by decide
    have he : ((2:ℕ)^10*5^5-1)=3199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬3199999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 3199999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 10 6 = (1:ℚ) := by
    have parity : ¬Odd (10+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 10 7 = (40000000/39999999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^10*5^7-1)=true := by decide +kernel
    have parity : Odd (10+7:ℕ) := by decide
    have he : ((2:ℕ)^10*5^7-1)=79999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬79999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 79999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 10 8 = (1:ℚ) := by
    have parity : ¬Odd (10+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root11 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 11 j =
      (163840000000000000000/163833589350816025599:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 11 0 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^11*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 11 1 = (1:ℚ) := by
    have parity : ¬Odd (11+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 11 2 = (25600/25599:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^11*5^2-1)=true := by decide +kernel
    have parity : Odd (11+2:ℕ) := by decide
    have he : ((2:ℕ)^11*5^2-1)=51199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬51199≤30000 := by decide
    have permitted : permittedParent 1 ∅ 51199 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 11 3 = (1:ℚ) := by
    have parity : ¬Odd (11+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 11 4 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^11*5^4-1)=true := by decide +kernel
    have parity : Odd (11+4:ℕ) := by decide
    have he : ((2:ℕ)^11*5^4-1)=1279999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬1279999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 1279999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 11 5 = (1:ℚ) := by
    have parity : ¬Odd (11+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 11 6 = (16000000/15999999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^11*5^6-1)=true := by decide +kernel
    have parity : Odd (11+6:ℕ) := by decide
    have he : ((2:ℕ)^11*5^6-1)=31999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬31999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 31999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 11 7 = (1:ℚ) := by
    have parity : ¬Odd (11+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 11 8 = (400000000/399999999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^11*5^8-1)=true := by decide +kernel
    have parity : Odd (11+8:ℕ) := by decide
    have he : ((2:ℕ)^11*5^8-1)=799999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬799999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 799999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root12 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 12 j =
      (29360128000000000/29358370331153919:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 12 0 = (1:ℚ) := by
    have parity : ¬Odd (12+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 12 1 = (17920/17919:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^12*5^1-1)=true := by decide +kernel
    have parity : Odd (12+1:ℕ) := by decide
    have he : ((2:ℕ)^12*5^1-1)=20479 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 20479≤30000 := by decide
    have prime : Nat.Prime 20479 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 12 2 = (1:ℚ) := by
    have parity : ¬Odd (12+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 12 3 = (256000/255999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^12*5^3-1)=true := by decide +kernel
    have parity : Odd (12+3:ℕ) := by decide
    have he : ((2:ℕ)^12*5^3-1)=511999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬511999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 511999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 12 4 = (1:ℚ) := by
    have parity : ¬Odd (12+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 12 5 = (6400000/6399999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^12*5^5-1)=true := by decide +kernel
    have parity : Odd (12+5:ℕ) := by decide
    have he : ((2:ℕ)^12*5^5-1)=12799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬12799999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 12799999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 12 6 = (1:ℚ) := by
    have parity : ¬Odd (12+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 12 7 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^12*5^7-1)=true := by decide +kernel
    have parity : Odd (12+7:ℕ) := by decide
    have he : ((2:ℕ)^12*5^7-1)=319999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬319999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 319999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 12 8 = (1:ℚ) := by
    have parity : ¬Odd (12+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root13 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 13 j =
      (21474836480000000000/21470731757511811047:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 13 0 = (131072/131047:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^13*5^0-1)=true := by decide +kernel
    have parity : Odd (13+0:ℕ) := by decide
    have he : ((2:ℕ)^13*5^0-1)=8191 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 8191≤30000 := by decide
    have prime : Nat.Prime 8191 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 13 1 = (1:ℚ) := by
    have parity : ¬Odd (13+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 13 2 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^13*5^2-1)=true := by decide +kernel
    have parity : Odd (13+2:ℕ) := by decide
    have he : ((2:ℕ)^13*5^2-1)=204799 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬204799≤30000 := by decide
    have permitted : permittedParent 1 ∅ 204799 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 13 3 = (1:ℚ) := by
    have parity : ¬Odd (13+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 13 4 = (2560000/2559999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^13*5^4-1)=true := by decide +kernel
    have parity : Odd (13+4:ℕ) := by decide
    have he : ((2:ℕ)^13*5^4-1)=5119999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬5119999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 5119999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 13 5 = (1:ℚ) := by
    have parity : ¬Odd (13+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 13 6 = (64000000/63999999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^13*5^6-1)=true := by decide +kernel
    have parity : Odd (13+6:ℕ) := by decide
    have he : ((2:ℕ)^13*5^6-1)=127999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬127999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 127999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 13 7 = (1:ℚ) := by
    have parity : ¬Odd (13+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 13 8 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^13*5^8-1)=true := by decide +kernel
    have parity : Odd (13+8:ℕ) := by decide
    have he : ((2:ℕ)^13*5^8-1)=3199999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬3199999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 3199999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root14 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 14 j =
      (1073741824000000000/1073714519107624959:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 14 0 = (1:ℚ) := by
    have parity : ¬Odd (14+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 14 1 = (40960/40959:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^14*5^1-1)=true := by decide +kernel
    have parity : Odd (14+1:ℕ) := by decide
    have he : ((2:ℕ)^14*5^1-1)=81919 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬81919≤30000 := by decide
    have permitted : permittedParent 1 ∅ 81919 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 14 2 = (1:ℚ) := by
    have parity : ¬Odd (14+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 14 3 = (1024000/1023999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^14*5^3-1)=true := by decide +kernel
    have parity : Odd (14+3:ℕ) := by decide
    have he : ((2:ℕ)^14*5^3-1)=2047999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬2047999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 2047999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 14 4 = (1:ℚ) := by
    have parity : ¬Odd (14+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 14 5 = (25600000/25599999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^14*5^5-1)=true := by decide +kernel
    have parity : Odd (14+5:ℕ) := by decide
    have he : ((2:ℕ)^14*5^5-1)=51199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬51199999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 51199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 14 6 = (1:ℚ) := by
    have parity : ¬Odd (14+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 14 7 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^14*5^7-1)=true := by decide +kernel
    have parity : Odd (14+7:ℕ) := by decide
    have he : ((2:ℕ)^14*5^7-1)=1279999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬1279999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 1279999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 14 8 = (1:ℚ) := by
    have parity : ¬Odd (14+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root15 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 15 j =
      (26843545600000000000000/26843477438372106649599:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 15 0 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^15*5^0-1)=true := by decide +kernel
    have parity : Odd (15+0:ℕ) := by decide
    have he : ((2:ℕ)^15*5^0-1)=32767 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬32767≤30000 := by decide
    have permitted : permittedParent 1 ∅ 32767 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 15 1 = (1:ℚ) := by
    have parity : ¬Odd (15+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 15 2 = (409600/409599:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^15*5^2-1)=true := by decide +kernel
    have parity : Odd (15+2:ℕ) := by decide
    have he : ((2:ℕ)^15*5^2-1)=819199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬819199≤30000 := by decide
    have permitted : permittedParent 1 ∅ 819199 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 15 3 = (1:ℚ) := by
    have parity : ¬Odd (15+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 15 4 = (10240000/10239999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^15*5^4-1)=true := by decide +kernel
    have parity : Odd (15+4:ℕ) := by decide
    have he : ((2:ℕ)^15*5^4-1)=20479999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬20479999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 20479999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 15 5 = (1:ℚ) := by
    have parity : ¬Odd (15+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 15 6 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^15*5^6-1)=true := by decide +kernel
    have parity : Odd (15+6:ℕ) := by decide
    have he : ((2:ℕ)^15*5^6-1)=511999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬511999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 511999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 15 7 = (1:ℚ) := by
    have parity : ¬Odd (15+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 15 8 = (6400000000/6399999999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^15*5^8-1)=true := by decide +kernel
    have parity : Odd (15+8:ℕ) := by decide
    have he : ((2:ℕ)^15*5^8-1)=12799999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬12799999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 12799999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root16 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 16 j =
      (1073741824000000000000000/1073741550950812266495999:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 16 0 = (1:ℚ) := by
    have parity : ¬Odd (16+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 16 1 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^16*5^1-1)=true := by decide +kernel
    have parity : Odd (16+1:ℕ) := by decide
    have he : ((2:ℕ)^16*5^1-1)=327679 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬327679≤30000 := by decide
    have permitted : permittedParent 1 ∅ 327679 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 16 2 = (1:ℚ) := by
    have parity : ¬Odd (16+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 16 3 = (4096000/4095999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^16*5^3-1)=true := by decide +kernel
    have parity : Odd (16+3:ℕ) := by decide
    have he : ((2:ℕ)^16*5^3-1)=8191999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬8191999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 8191999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 16 4 = (1:ℚ) := by
    have parity : ¬Odd (16+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 16 5 = (102400000/102399999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^16*5^5-1)=true := by decide +kernel
    have parity : Odd (16+5:ℕ) := by decide
    have he : ((2:ℕ)^16*5^5-1)=204799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬204799999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 204799999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 16 6 = (1:ℚ) := by
    have parity : ¬Odd (16+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 16 7 = (2560000000/2559999999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^16*5^7-1)=true := by decide +kernel
    have parity : Odd (16+7:ℕ) := by decide
    have he : ((2:ℕ)^16*5^7-1)=5119999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬5119999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 5119999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 16 8 = (1:ℚ) := by
    have parity : ¬Odd (16+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root17 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 17 j =
      (562949953421312000000000000000/562941019322842226691042495693:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 17 0 = (65536/65535:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^17*5^0-1)=true := by decide +kernel
    have parity : Odd (17+0:ℕ) := by decide
    have he : ((2:ℕ)^17*5^0-1)=131071 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬131071≤30000 := by decide
    have permitted : permittedParent 1 ∅ 131071 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 17 1 = (1:ℚ) := by
    have parity : ¬Odd (17+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 17 2 = (1638400/1638399:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^17*5^2-1)=true := by decide +kernel
    have parity : Odd (17+2:ℕ) := by decide
    have he : ((2:ℕ)^17*5^2-1)=3276799 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬3276799≤30000 := by decide
    have permitted : permittedParent 1 ∅ 3276799 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 17 3 = (1:ℚ) := by
    have parity : ¬Odd (17+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 17 4 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^17*5^4-1)=true := by decide +kernel
    have parity : Odd (17+4:ℕ) := by decide
    have he : ((2:ℕ)^17*5^4-1)=81919999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬81919999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 81919999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 17 5 = (1:ℚ) := by
    have parity : ¬Odd (17+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 17 6 = (1024000000/1023999999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^17*5^6-1)=true := by decide +kernel
    have parity : Odd (17+6:ℕ) := by decide
    have he : ((2:ℕ)^17*5^6-1)=2047999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬2047999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 2047999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 17 7 = (1:ℚ) := by
    have parity : ¬Odd (17+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 17 8 = (25600000000/25599999999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^17*5^8-1)=true := by decide +kernel
    have parity : Odd (17+8:ℕ) := by decide
    have he : ((2:ℕ)^17*5^8-1)=51199999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬51199999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 51199999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root18 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 18 j =
      (2748779069440000000000000/2748774868156688794255359:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 18 0 = (1:ℚ) := by
    have parity : ¬Odd (18+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 18 1 = (655360/655359:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^18*5^1-1)=true := by decide +kernel
    have parity : Odd (18+1:ℕ) := by decide
    have he : ((2:ℕ)^18*5^1-1)=1310719 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬1310719≤30000 := by decide
    have permitted : permittedParent 1 ∅ 1310719 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 18 2 = (1:ℚ) := by
    have parity : ¬Odd (18+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 18 3 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^18*5^3-1)=true := by decide +kernel
    have parity : Odd (18+3:ℕ) := by decide
    have he : ((2:ℕ)^18*5^3-1)=32767999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬32767999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 32767999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 18 4 = (1:ℚ) := by
    have parity : ¬Odd (18+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 18 5 = (409600000/409599999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^18*5^5-1)=true := by decide +kernel
    have parity : Odd (18+5:ℕ) := by decide
    have he : ((2:ℕ)^18*5^5-1)=819199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬819199999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 819199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 18 6 = (1:ℚ) := by
    have parity : ¬Odd (18+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 18 7 = (10240000000/10239999999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^18*5^7-1)=true := by decide +kernel
    have parity : Odd (18+7:ℕ) := by decide
    have he : ((2:ℕ)^18*5^7-1)=20479999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬20479999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 20479999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 18 8 = (1:ℚ) := by
    have parity : ¬Odd (18+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root19 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 19 j =
      (42949672960000/42949508857857:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 19 0 = (262144/262143:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^19*5^0-1)=true := by decide +kernel
    have parity : Odd (19+0:ℕ) := by decide
    have he : ((2:ℕ)^19*5^0-1)=524287 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬524287≤30000 := by decide
    have permitted : permittedParent 1 ∅ 524287 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 19 1 = (1:ℚ) := by
    have parity : ¬Odd (19+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 19 2 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^19*5^2-1)=true := by decide +kernel
    have parity : Odd (19+2:ℕ) := by decide
    have he : ((2:ℕ)^19*5^2-1)=13107199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬13107199≤30000 := by decide
    have permitted : permittedParent 1 ∅ 13107199 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 19 3 = (1:ℚ) := by
    have parity : ¬Odd (19+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 19 4 = (163840000/163839999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^19*5^4-1)=true := by decide +kernel
    have parity : Odd (19+4:ℕ) := by decide
    have he : ((2:ℕ)^19*5^4-1)=327679999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬327679999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 327679999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 19 5 = (1:ℚ) := by
    have parity : ¬Odd (19+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 19 6 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^19*5^6-1)=true := by decide +kernel
    have parity : Odd (19+6:ℕ) := by decide
    have he : ((2:ℕ)^19*5^6-1)=8191999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬8191999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 8191999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 19 7 = (1:ℚ) := by
    have parity : ¬Odd (19+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 19 8 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^19*5^8-1)=true := by decide +kernel
    have parity : Odd (19+8:ℕ) := by decide
    have he : ((2:ℕ)^19*5^8-1)=204799999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬204799999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 204799999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root20 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 20 j =
      (40960000000/40959999999:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 20 0 = (1:ℚ) := by
    have parity : ¬Odd (20+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 20 1 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^20*5^1-1)=true := by decide +kernel
    have parity : Odd (20+1:ℕ) := by decide
    have he : ((2:ℕ)^20*5^1-1)=5242879 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬5242879≤30000 := by decide
    have permitted : permittedParent 1 ∅ 5242879 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 20 2 = (1:ℚ) := by
    have parity : ¬Odd (20+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 20 3 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^20*5^3-1)=true := by decide +kernel
    have parity : Odd (20+3:ℕ) := by decide
    have he : ((2:ℕ)^20*5^3-1)=131071999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬131071999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 131071999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 20 4 = (1:ℚ) := by
    have parity : ¬Odd (20+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 20 5 = (1:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^20*5^5-1)=true := by decide +kernel
    have parity : Odd (20+5:ℕ) := by decide
    have he : ((2:ℕ)^20*5^5-1)=3276799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬3276799999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 3276799999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 20 6 = (1:ℚ) := by
    have parity : ¬Odd (20+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 20 7 = (40960000000/40959999999:ℚ) := by
    have keep : oddFour997Keep 487 ((2:ℕ)^20*5^7-1)=true := by decide +kernel
    have parity : Odd (20+7:ℕ) := by decide
    have he : ((2:ℕ)^20*5^7-1)=81919999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬81919999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 81919999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 20 8 = (1:ℚ) := by
    have parity : ¬Odd (20+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

private def rootCaps : List ℚ := [9765625/9756537, 268000000/243556641, 655360000000000000000/522597046365696582567, 640000000000000000/625597395980689899, 153600000000/146314559923, 250000000000/249997400001, 1280000000/1269208269, 655360000000000000/654442298445763611, 12800000000000/12798899872011, 2560000000000/2559479936013, 163840000000000000000/163833589350816025599, 29360128000000000/29358370331153919, 21474836480000000000/21470731757511811047, 1073741824000000000/1073714519107624959, 26843545600000000000000/26843477438372106649599, 1073741824000000000000000/1073741550950812266495999, 562949953421312000000000000000/562941019322842226691042495693, 2748779069440000000000000/2748774868156688794255359, 42949672960000/42949508857857, 40960000000/40959999999]

private theorem rootRow (i : Fin 20) :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 (i.val+1) j =
      rootCaps[i.val]! := by
  fin_cases i
  · exact root1
  · exact root2
  · exact root3
  · exact root4
  · exact root5
  · exact root6
  · exact root7
  · exact root8
  · exact root9
  · exact root10
  · exact root11
  · exact root12
  · exact root13
  · exact root14
  · exact root15
  · exact root16
  · exact root17
  · exact root18
  · exact root19
  · exact root20

private theorem rootProduct :
    directedRootRectangle (oddFour997Keep 487) oddFour997Rows487 =
      ∏ i∈Finset.Icc (1:ℕ) 20, rootCaps[i-1]! := by
  unfold directedRootRectangle
  refine Finset.prod_congr rfl ?_
  intro i hi
  obtain ⟨lo,upper⟩ := Finset.mem_Icc.mp hi
  have row := rootRow ⟨i-1,by omega⟩
  change (∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 487) oddFour997Rows487 (i-1+1) j) =
    rootCaps[i-1]! at row
  simpa only [show i-1+1=i by omega] using row

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem five_odd_four_997_forces_487 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (core : oddFourCore⊆P) (no313 : ∀ p∈P, ¬313∣p+1) (p997 : 997∈P)
    (supplier : ∃ p∈P, 997∣p+1 ∧ 121633≤p) : 487∈P := by
  by_contra absent
  have slotCap : ∀ s∈oddFour997Slots, abundance s.2*profileWeight oddFour997Rows487 s.2≤profileWeight oddFour997Rows487 s.1 :=
    by decide +kernel
  have gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight oddFour997Rows487 3)*
      directedRootRectangle (oddFour997Keep 487) oddFour997Rows487/(1-directedRootTailLoss)) < 2 := by
    rw [rootProduct]
    decide +kernel
  exact five_odd_four_997_excludes rowsChecked slotCap gap prime balance odd no2mod3
    minimum emin core absent (by decide +kernel) (by decide) (by decide) no313 p997 supplier

end OddFourSmallest997Proof

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  refine ⟨19,?_⟩
  intro n
  dsimp only
  intro hn repeated odd _aDiv _a14 emin _four no2 core _small no313 _noE _exterior
    minimum _parity p997 p121633
  obtain ⟨prime,_,balance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn repeated
  have hasSupply : ∃ p∈((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5}:Finset ℕ))),
      997∣p+1 ∧ 121633≤p := ⟨121633,p121633,by decide,le_rfl⟩
  have forced := OddFourSmallest997Proof.five_odd_four_997_forces_487 prime balance
    odd no2 minimum (by omega) core no313 p997 hasSupply
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts prime (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 _) balance
  have same := unique 61 (by decide) (by decide) (by decide) 121633 p121633
    487 forced (by decide) (by decide)
  exact ((by decide : (121633:ℕ)≠487) same).elim
