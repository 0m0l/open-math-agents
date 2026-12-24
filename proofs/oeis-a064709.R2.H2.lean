import OMAReductions.R_oeis_a064709_R2
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
# Nine consecutive numbers with two distinct prime factors

We verify the location and congruences in the second step of @Oceanswave's
reduction, by a modular sieve. A direct check first discards starts up to
2304. In each other run, any entry divisible by two different primes p
and q has to equal p^a q^b for some positive exponents.

For each proposed start residue modulo 210 except 1 and 201, consider two
positions in the run. The first is a multiple of 6, and the second has a
prescribed pair of prime divisors. We compute bit masks of the possible
starts modulo an auxiliary multiple M of 210. We only need disjoint masks:
collisions within or between the masks cannot hide a genuine intersection.
In the exceptional test for residue 171 we also use the divisors 3 and 31
of a possible start congruent to 4371 modulo 6814407600.

The period test reduces each positive exponent to the range 1 through
11+k. The cutoff 12 retains the lower bound since 2^12 > 2304. We split
these exponent ranges modulo 12 to check the residue modulo 210 before
computing the lifts, using z^13 ≡ z (mod 210) for every z.
-/

private def fails (m : ℕ) : Bool :=
  (List.range 9).any fun i => decide ((m + i).primeFactors.card ≠ 2)

private theorem chunk (k : ℕ) (h : k ≤ 28) :
    (List.range' (80*k) 80).all fails = true := by
  interval_cases k <;> decide +kernel

private theorem large_start (m : ℕ) (h : ∀ i : ℕ, i < 9 → (m+i).primeFactors.card = 2) :
    2304 < m := by
  by_contra! hm
  have H := List.all_eq_true.mp (chunk (m/80) (by omega)) m
    (List.mem_range'.mpr ⟨m%80, by omega, by omega⟩)
  obtain ⟨i,hi,hs⟩ := List.any_eq_true.mp H
  exact (of_decide_eq_true hs) (h i (List.mem_range.mp hi))

private theorem factor_pair {x p q : ℕ} (hx : x.primeFactors.card = 2)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (dp : p ∣ x) (dq : q ∣ x) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x = p^a * q^b := by
  have h : x ≠ 0 := by rintro rfl; simp at hx
  have eq : ({p,q} : Finset ℕ) = x.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Nat.mem_primeFactors.mpr ⟨hp,dp,h⟩, Nat.mem_primeFactors.mpr ⟨hq,dq,h⟩⟩
    · simp [hx,hne]
  refine ⟨_, _, hp.factorization_pos_of_dvd h dp, hq.factorization_pos_of_dvd h dq, ?_⟩
  have fac := Nat.prod_factorization_pow_eq_self h
  simpa [Finsupp.prod, Nat.support_factorization, ← eq, hne] using fac.symm

private def cyclic (M k p : ℕ) : Prop :=
  0 < k ∧ p ^ (12+k) % M = p ^ 12 % M

private instance (M k p : ℕ) : Decidable (cyclic M k p) := by
  unfold cyclic
  infer_instance

private def mask (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun i a => a ||| f i) n

private def mark (M k r i p q h skip : ℕ) : ℕ :=
  mask 12 fun a => mask 12 fun b =>
    if (p^(a+1) * q^(b+1)) % 210 == (r+i) % 210 then
      mask (k/12+2) fun u => mask (k/12+2) fun v =>
        let n := p^(a+1+12*u) * q^(b+1+12*v)
        let s := (n+M-i)%M
        if 2304 < n ∧ s ≠ skip then 1 <<< (s/210%h) else 0
    else 0

private def test (r M k i j p q h : ℕ) : Bool :=
  decide (210 ∣ M ∧ 9 ≤ M ∧ i < 9 ∧ j < 9 ∧ 6 ∣ r+i ∧
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ 210 ∧ q ∣ 210 ∧ p ∣ r+j ∧ q ∣ r+j ∧
    cyclic M k 2 ∧ cyclic M k 3 ∧ cyclic M k p ∧ cyclic M k q) &&
    ((mark M k r i 2 3 h (if M = 6814407600 then 4371 else M) &&&
      mark M k r j p q h M) == 0)

private def reps (k z : ℕ) : List ℕ :=
  (List.range (k/12 + 2)).map fun i => (z + 12*i)

private theorem lift_exp {u k : ℕ} (p : ℕ) (h : u ∈ List.range' 1 (11+k)) :
    ∃ a ∈ List.range' 1 12, u ∈ reps k a ∧ p^a ≡ p^u [MOD 210] := by
  have period : ∀ z ∈ List.range 210, z^13 % 210 = z % 210 := by decide +kernel
  have step : p^13 ≡ p [MOD 210] := by
    have e : p ≡ p%210 [MOD 210] := (Nat.mod_mod _ _).symm
    exact (e.pow 13).trans ((show (p%210)^13 ≡ p%210 [MOD 210] from
      period _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))).trans e.symm)
  obtain ⟨i,hi,hu⟩ := List.mem_range'.mp h
  simp only [one_mul] at hu
  let a := 1 + i%12
  have ha : 0 < a := by unfold a; omega
  have he : a + 12 * (i/12) = u := by unfold a; omega
  refine ⟨a, List.mem_range'.mpr ⟨i%12, by omega, by simp [a]⟩,
    List.mem_map.mpr ⟨i/12, List.mem_range.mpr (by omega), he⟩, ?_⟩
  rw [← he]
  generalize i/12 = j
  induction j with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; exact .refl _
  | succ j ih =>
    have step₁ : p^13 ≡ p^1 [MOD 210] := by rw [pow_one]; exact step
    have e := step₁.mul (Nat.ModEq.refl (n := 210) (p^(a+12*j-1)))
    rw [← pow_add, ← pow_add, show 13+(a+12*j-1)=a+12*(j+1) by omega,
      show 1+(a+12*j-1)=a+12*j by omega] at e
    exact ih.trans e.symm

private theorem reduce_exp {M k p : ℕ} (c : cyclic M k p) (hp : p.Prime)
    (a : ℕ) (ha : 0 < a) :
    ∃ u ∈ List.range' 1 (11+k), p^a ≡ p^u [MOD M] ∧ (a = u ∨ 2304 < p^u) := by
  have h := c.1
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases w : a < 12 + k
    · exact ⟨a, List.mem_range'.mpr ⟨a-1, by omega, by omega⟩, .refl _, .inl rfl⟩
    obtain ⟨u,hu,e,e'⟩ := ih (a-k) (by omega) (by omega)
    have hc : p^(12+k) ≡ p^12 [MOD M] := c.2
    have r := hc.mul (Nat.ModEq.refl (n := M) (p^(a-(12+k))))
    rw [← pow_add, ← pow_add, show 12+k+(a-(12+k))=a by omega,
      show 12+(a-(12+k))=a-k by omega] at r
    refine ⟨u,hu,r.trans e,.inr ?_⟩
    rcases e' with e'|e'
    · have ht : 2^12 ≤ p^u := Nat.pow_le_pow_left hp.two_le 12 |>.trans
        (Nat.pow_le_pow_right hp.pos (by omega))
      omega
    · exact e'

private theorem in_mask {n i j : ℕ} (f : ℕ → ℕ) (hi : i < n)
    (h : (f i).testBit j = true) : (mask n f).testBit j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((mask n f) ||| f n).testBit j = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases e : i = n
    · subst i; exact .inr h
    exact .inl (ih (by omega))

private theorem mem_starts {M k m i p q : ℕ} (hM : 210 ∣ M) (hle : 9 ≤ M)
    (h : 2304 < m) (hc : (m+i).primeFactors.card = 2) (hi : i < 9)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (cp : cyclic M k p) (cq : cyclic M k q)
    (dp : p ∣ m+i) (dq : q ∣ m+i) (d skip : ℕ) (hn : m%M ≠ skip) :
    (mark M k (m%210) i p q d skip).testBit (m%M/210%d) = true := by
  obtain ⟨a,b,ha,hb,eq⟩ := factor_pair hc hp hq hne dp dq
  obtain ⟨u,hu,eu,bu⟩ := reduce_exp cp hp a ha
  obtain ⟨v,hv,ev,bv⟩ := reduce_exp cq hq b hb
  have em : m+i ≡ p^u * q^v [MOD M] := eq ▸ eu.mul ev
  have bnd : 2304 < p^u * q^v := by
    rcases bu with rfl|b₁
    · rcases bv with rfl|b₂
      · omega
      · exact b₂.trans_le (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
    · exact b₁.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
  have e210 : (p^u*q^v)%210 = (m%210+i)%210 := by
    rw [Nat.mod_add_mod]
    exact (em.of_dvd hM).symm
  obtain ⟨s,hs,rs,es⟩ := lift_exp p hu
  obtain ⟨t,ht,rt,et⟩ := lift_exp q hv
  have e : (p^s * q^t)%210 = (m%210+i)%210 := (es.mul et).trans (show p^u*q^v ≡ m%210+i [MOD 210] from e210)

  have add : (p^u*q^v+(M-i))%M = (m+i+(M-i))%M :=
    em.symm.add (Nat.ModEq.refl _)
  rw [show m+i+(M-i) = m+M by omega, Nat.add_mod_right] at add
  obtain ⟨aa,haa,hs'⟩ := List.mem_range'.mp hs
  obtain ⟨bb,hbb,ht'⟩ := List.mem_range'.mp ht
  obtain ⟨uu,huu,hau⟩ := List.mem_map.mp rs
  obtain ⟨vv,hvv,hbv⟩ := List.mem_map.mp rt
  unfold mark
  apply in_mask _ haa
  apply in_mask _ hbb
  have es' : aa+1=s := by omega
  have et' : bb+1=t := by omega
  simp only [es', et', e, beq_self_eq_true, ↓reduceIte]
  apply in_mask _ (List.mem_range.mp huu)
  apply in_mask _ (List.mem_range.mp hvv)
  simp only [hau,hbv,bnd, show p^u*q^v+M-i = p^u*q^v+(M-i) by omega, add]
  simp [hn, Nat.testBit_shiftLeft]

private theorem not_special (m : ℕ) (hm : 2304 < m) (hc : m.primeFactors.card = 2) :
    m % 6814407600 ≠ 4371 := by
  intro e
  have hr : m % 210 = 171 := by omega
  have h := mem_starts (M := 6814407600) (k := 60) (i := 0) (p := 3) (q := 31)
    (by decide) (by decide) hm (by simpa using hc) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) 3 6814407600 (by omega)
  rw [hr, e] at h
  exact absurd h (by decide +kernel)

-- Each row gives (modulus, period, first offset, second offset, p, q, mask width).
-- The array is indexed by the start modulo 210. Rows 1 and 201 are unused.
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def table : Array Row := #[
  (65520,12,0,0,2,3,1), (0,0,0,0,0,0,0), (65520,12,4,8,2,5,12),
  (65520,12,3,7,2,5,12), (65520,12,2,6,2,5,12), (65520,12,1,5,2,5,12),
  (65520,12,0,4,2,5,12), (65520,12,5,3,2,5,12), (65520,12,4,2,2,5,12),
  (65520,12,3,1,2,5,12), (65520,12,2,0,2,5,12), (65520,12,1,3,2,7,20),
  (65520,12,0,2,2,7,20), (138181680,36,5,2,3,5,18), (138181680,36,4,1,3,5,18),
  (138181680,36,3,0,3,5,18), (65520,12,2,8,2,3,10), (65520,12,1,7,2,3,10),
  (65520,12,0,6,2,3,10), (65520,12,5,2,3,7,9), (65520,12,4,1,3,7,9),
  (65520,12,3,0,3,7,9), (65520,12,2,6,2,7,32), (65520,12,1,5,2,7,32),
  (65520,12,0,4,2,7,32), (65520,12,5,3,2,7,1), (65520,12,4,2,2,7,1),
  (65520,12,3,1,2,7,1), (65520,12,2,0,2,7,1), (65520,12,1,1,2,3,1),
  (65520,12,0,0,2,3,1), (138181680,36,5,4,5,7,1328), (138181680,36,4,8,2,5,160),
  (138181680,36,3,7,2,5,160), (65520,12,2,8,3,7,1), (65520,12,1,7,3,7,1),
  (65520,12,0,6,3,7,1), (65520,12,5,3,2,5,1), (65520,12,4,2,2,5,1),
  (65520,12,3,1,2,5,1), (65520,12,2,0,2,5,1), (65520,12,1,1,2,3,1),
  (65520,12,0,0,2,3,1), (131040,24,5,7,2,5,10), (131040,24,4,6,2,5,10),
  (131040,24,3,5,2,5,10), (131040,24,2,4,2,5,10), (131040,24,1,3,2,5,10),
  (131040,24,0,2,2,5,10), (571924080,84,5,7,2,7,368), (571924080,84,4,6,2,7,368),
  (571924080,84,3,5,2,7,368), (65520,12,2,8,2,5,1), (65520,12,1,7,2,5,1),
  (65520,12,0,6,2,5,1), (65520,12,5,1,2,7,1), (65520,12,4,0,2,7,1),
  (65520,12,3,3,2,3,1), (65520,12,2,2,2,3,1), (65520,12,1,1,2,3,1),
  (65520,12,0,0,2,3,1), (65520,12,5,2,3,7,6), (65520,12,4,1,3,7,6),
  (65520,12,3,0,3,7,6), (65520,12,2,6,2,5,1), (65520,12,1,5,2,5,1),
  (65520,12,0,4,2,5,1), (65520,12,5,3,2,5,1), (65520,12,4,2,2,5,1),
  (65520,12,3,1,2,5,1), (65520,12,2,0,2,5,1), (65520,12,1,7,2,3,3),
  (65520,12,0,6,2,3,3), (65520,12,5,7,2,5,12), (65520,12,4,6,2,5,12),
  (65520,12,3,5,2,5,12), (65520,12,2,8,3,7,1), (65520,12,1,7,3,7,1),
  (65520,12,0,6,3,7,1), (65520,12,5,1,2,5,1), (65520,12,4,0,2,5,1),
  (65520,12,3,3,2,3,1), (65520,12,2,2,2,3,1), (65520,12,1,1,2,3,1),
  (65520,12,0,0,2,3,1), (65520,12,5,5,2,3,1), (65520,12,4,4,2,3,1),
  (65520,12,3,3,2,3,1), (65520,12,2,2,2,3,1), (65520,12,1,1,2,3,1),
  (65520,12,0,0,2,3,1), (4455360,48,5,7,2,7,546), (4455360,48,4,6,2,7,546),
  (4455360,48,3,5,2,7,546), (65520,12,2,8,2,3,3), (65520,12,1,7,2,3,3),
  (65520,12,0,6,2,3,3), (65520,12,5,8,3,7,1), (65520,12,4,7,3,7,1),
  (65520,12,3,6,3,7,1), (65520,12,2,5,3,7,1), (65520,12,1,4,3,7,1),
  (65520,12,0,3,3,7,1), (65520,12,5,2,3,7,1), (65520,12,4,1,3,7,1),
  (65520,12,3,0,3,7,1), (65520,12,2,4,2,5,2), (65520,12,1,3,2,5,2),
  (65520,12,0,2,2,5,2), (65520,12,5,3,2,7,2), (65520,12,4,2,2,7,2),
  (65520,12,3,1,2,7,2), (65520,12,2,0,2,7,2), (65520,12,1,7,2,5,1),
  (65520,12,0,6,2,5,1), (65520,12,5,5,2,3,1), (65520,12,4,4,2,3,1),
  (65520,12,3,3,2,3,1), (65520,12,2,2,2,3,1), (65520,12,1,1,2,3,1),
  (65520,12,0,0,2,3,1), (65520,12,5,5,2,3,1), (65520,12,4,4,2,3,1),
  (65520,12,3,3,2,3,1), (65520,12,2,2,2,3,1), (65520,12,1,1,2,3,1),
  (65520,12,0,0,2,3,1), (65520,12,5,3,2,5,2), (65520,12,4,2,2,5,2),
  (65520,12,3,1,2,5,2), (65520,12,2,0,2,5,2), (65520,12,1,4,3,5,9),
  (65520,12,0,8,2,5,1), (65520,12,5,7,2,5,1), (65520,12,4,6,2,5,1),
  (65520,12,3,5,2,5,1), (65520,12,2,4,2,5,1), (65520,12,1,3,2,5,1),
  (65520,12,0,2,2,5,1), (65520,12,5,1,2,5,1), (65520,12,4,0,2,5,1),
  (20174525280,72,3,6,3,7,1287), (65520,12,2,8,2,5,1), (65520,12,1,7,2,5,1),
  (65520,12,0,6,2,5,1), (65520,12,5,2,3,7,1), (65520,12,4,1,3,7,1),
  (65520,12,3,0,3,7,1), (65520,12,2,2,2,3,1), (65520,12,1,1,2,3,1),
  (65520,12,0,0,2,3,1), (65520,12,5,3,2,7,2), (65520,12,4,2,2,7,2),
  (65520,12,3,1,2,7,2), (65520,12,2,0,2,7,2), (65520,12,1,5,2,5,16),
  (65520,12,0,4,2,5,16), (65520,12,5,8,3,5,3), (65520,12,4,7,3,5,3),
  (65520,12,3,6,3,5,3), (65520,12,2,8,3,7,1), (65520,12,1,7,3,7,1),
  (65520,12,0,6,3,7,1), (65520,12,5,2,3,5,1), (65520,12,4,1,3,5,1),
  (65520,12,3,0,3,5,1), (65520,12,2,2,2,3,1), (65520,12,1,1,2,3,1),
  (65520,12,0,0,2,3,1), (65520,12,5,1,2,5,12), (65520,12,4,0,2,5,12),
  (6814407600,60,3,4,5,7,64090), (65520,12,2,8,2,5,1), (65520,12,1,7,2,5,1),
  (65520,12,0,6,2,5,1), (65520,12,5,0,5,7,1), (65520,12,4,4,2,3,1),
  (65520,12,3,3,2,3,1), (65520,12,2,2,2,3,1), (65520,12,1,1,2,3,1),
  (65520,12,0,0,2,3,1), (65520,12,5,8,3,7,2), (65520,12,4,7,3,7,2),
  (65520,12,3,6,3,7,2), (65520,12,2,5,3,7,2), (65520,12,1,4,3,7,2),
  (65520,12,0,3,3,7,2), (65520,12,5,3,2,5,2), (65520,12,4,2,2,5,2),
  (65520,12,3,1,2,5,2), (65520,12,2,0,2,5,2), (65520,12,1,4,3,5,33),
  (65520,12,0,3,3,5,33), (65520,12,5,3,2,7,26), (65520,12,4,2,2,7,26),
  (65520,12,3,1,2,7,26), (65520,12,2,0,2,7,26), (65520,12,1,3,2,5,12),
  (65520,12,0,2,2,5,12), (138181680,36,5,1,2,5,333), (138181680,36,4,0,2,5,333),
  (0,0,0,0,0,0,0), (65520,12,2,8,3,7,1), (65520,12,1,7,3,7,1),
  (65520,12,0,6,3,7,1), (65520,12,5,5,2,3,1), (65520,12,4,4,2,3,1),
  (65520,12,3,3,2,3,1), (65520,12,2,2,2,3,1), (65520,12,1,1,2,3,1)
]

private def checkRow (r : ℕ) (row : Row) : Bool :=
  let (M,k,i,j,p,q,d) := row
  test r M k i j p q d

private def valid (r : ℕ) : Bool :=
  decide (r = 1 ∨ r = 201) || checkRow r (table[r]?.getD (0,0,0,0,0,0,0))

private theorem rows (k : ℕ) (hk : k < 30) :
    (List.range' (7*k) 7).all valid = true := by
  interval_cases k <;> decide +kernel

private theorem disjoint (m : ℕ) (hm : 2304 < m)
    (hc : ∀ i : ℕ, i < 9 → (m+i).primeFactors.card = 2)
    (row : Row) (h : checkRow (m%210) row = true) : False := by
  obtain ⟨M,k,i,j,p,q,d⟩ := row
  simp only [checkRow, test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hM,le,hi,hj,h6,hp,hq,hne,d1,d2,d3,d4,c2,c3,cp,cq⟩, hz⟩ := h
  have e : m%210 ≡ m [MOD 210] := Nat.mod_mod _ _
  have h6' : 6 ∣ m+i := ((e.add_right i).dvd_iff (by decide)).mp h6
  have hn : m%M ≠ (if M = 6814407600 then 4371 else M) := by
    split
    · subst M
      exact not_special m hm (by simpa using hc 0 (by decide))
    · exact (Nat.mod_lt _ (by omega)).ne
  have h₁ := mem_starts hM le hm (hc i hi) hi (by decide : Nat.Prime 2)
    (by decide : Nat.Prime 3) (by decide) c2 c3
    (dvd_trans (by decide) h6') (dvd_trans (by decide) h6') d _ hn
  have h₂ := mem_starts hM le hm (hc j hj) hj hp hq hne cp cq
    (((e.add_right j).dvd_iff d1).mp d3) (((e.add_right j).dvd_iff d2).mp d4)
    d M (Nat.mod_lt _ (by omega)).ne
  have hh := congrArg (fun z : ℕ => z.testBit (m%M/210%d)) hz
  simp [Nat.testBit_and, h₁, h₂] at hh

theorem OMA.solution : OMA.R_oeis_a064709_R2.H2 := by
  intro m hc
  have hm := large_start m hc
  have r := List.all_eq_true.mp (rows (m%210/7) (by omega)) (m%210)
    (List.mem_range'.mpr ⟨m%210%7, by omega, by omega⟩)
  have good : m%210 = 1 ∨ m%210 = 201 := by
    simp only [valid, Bool.or_eq_true, decide_eq_true_eq] at r
    rcases r with h|h
    · exact h
    · exact (disjoint m hm hc _ h).elim
  rcases good with g|g
  · obtain ⟨a,b,ha,hb,e⟩ := factor_pair (hc 5 (by decide))
      (by decide : Nat.Prime 2) (by decide : Nat.Prime 3) (by decide) (by omega) (by omega)
    exact ⟨a,b,m+5,ha,hb,e,by omega,.inl ⟨rfl, by omega, by omega⟩⟩
  · obtain ⟨a,b,ha,hb,e⟩ := factor_pair (hc 3 (by decide))
      (by decide : Nat.Prime 2) (by decide : Nat.Prime 3) (by decide) (by omega) (by omega)
    exact ⟨a,b,m+3,ha,hb,e,by omega,.inr ⟨rfl, by omega, by omega⟩⟩
