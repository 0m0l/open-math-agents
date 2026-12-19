-- Reduction strategy adapted from the earlier reductions/mo-479382.R1.lean work described in the 2026-12-03 desk note.
-- Credit: @MBimrose
import OMAStatements.S_mo_479382

/-!
# mo-479382: reduction to a second-moment bound for a CRT box

Source: https://mathoverflow.net/questions/479382 (Sieve method works for variant question?).
The question is Question 3 of S. Cambie, Resolution of an Erdos problem on least common multiples,
arXiv 2410.09138, where it is open; no formalized result on it is known to us.

The target asks: for every eps > 0 there is 0 < delta < eps such that for all large k, every interval
of M^eps consecutive integers (M = product of the primes p with sqrt k < p < k) contains an x with
1 <= x mod p <= ceil(p^(1-delta)) for every such p.

Here the target is reduced to one analytic statement. With delta = min(eps/2, 1/8),
  W p = floor((p^(1-delta) - 1)/2),   L = floor(M^eps / 2),
  Good x : for all p in bigPrimes k, 1 <= x mod p <= W p,
  N a = the number of j < L with Good (a + j),   P = prod of W p over bigPrimes k,
we prove that
  H1 (elementary size facts about W and L),
  H2 (the counting identity (L * P) <= sum over a < M of N a),
  H3 (the second-moment bound  M * sum over a < M of N a squared  <  2 * (L * P)^2 )
together imply the target. H2 is an identity plus the Chinese-remainder count of the box
{1 <= x mod p <= W p}: since Good has period M, the total over the M shifts a of N a is exactly
L times the number of good residues, and the latter is at least P.

The assembly is Paley-Zygmund plus a pigeonhole: (sum N)^2 <= #{a : N a is not 0} * sum N^2, and
H2, H3 give more than M/2 shifts a in [0, M) with N a not 0; every c is then a sum of two such
shifts (see pairing), and because 2 * W p + 1 <= ceil(p^(1-delta)) the sum of two good points is
good. H3 is the open analytic core (a variance estimate for the CRT box); H1 and H2 are elementary.
-/

namespace OMA.R_mo_479382_R1

open OMA.S_mo_479382

/-- Elementary size facts about the halved threshold and the half-window length. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let W : ℕ → ℤ := fun p => ⌊((p : ℝ) ^ (1 - min (ε / 2) (1 / 8)) - 1) / 2⌋
    let L : ℕ := ⌊(bigM k : ℝ) ^ ε / 2⌋.toNat
    (∀ p ∈ bigPrimes k, 1 ≤ W p ∧ W p < (p : ℤ)) ∧ 1 ≤ L ∧ 2 * (L : ℝ) ≤ (bigM k : ℝ) ^ ε

/-- The counting (Chinese-remainder) step. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let W : ℕ → ℤ := fun p => ⌊((p : ℝ) ^ (1 - min (ε / 2) (1 / 8)) - 1) / 2⌋
    let L : ℕ := ⌊(bigM k : ℝ) ^ ε / 2⌋.toNat
    let N : ℤ → ℕ := fun a => ((Finset.range L).filter
      (fun j : ℕ => ∀ p ∈ bigPrimes k, 1 ≤ (a + (j : ℤ)) % (p : ℤ) ∧ (a + (j : ℤ)) % (p : ℤ) ≤ W p)).card
    (L : ℤ) * (∏ p ∈ bigPrimes k, W p) ≤ ∑ a ∈ Finset.range (bigM k), (N (a : ℤ) : ℤ)

/-- The second-moment (variance) bound: the open analytic core. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let W : ℕ → ℤ := fun p => ⌊((p : ℝ) ^ (1 - min (ε / 2) (1 / 8)) - 1) / 2⌋
    let L : ℕ := ⌊(bigM k : ℝ) ^ ε / 2⌋.toNat
    let N : ℤ → ℕ := fun a => ((Finset.range L).filter
      (fun j : ℕ => ∀ p ∈ bigPrimes k, 1 ≤ (a + (j : ℤ)) % (p : ℤ) ∧ (a + (j : ℤ)) % (p : ℤ) ≤ W p)).card
    (bigM k : ℤ) * ∑ a ∈ Finset.range (bigM k), ((N (a : ℤ) : ℤ)) ^ 2
      < 2 * ((L : ℤ) * (∏ p ∈ bigPrimes k, W p)) ^ 2

lemma W_spec_ceil (δ : ℝ) (p : ℕ) :
    2 * ⌊((p : ℝ) ^ (1 - δ) - 1) / 2⌋ + 1 ≤ ⌈(p : ℝ) ^ (1 - δ)⌉ := by
  set x : ℝ := (p : ℝ) ^ (1 - δ) with hx
  have h1 : ((⌊(x - 1) / 2⌋ : ℤ) : ℝ) ≤ (x - 1) / 2 := Int.floor_le _
  have h3 : ((2 * ⌊(x - 1) / 2⌋ + 1 : ℤ) : ℝ) ≤ ((⌈x⌉ : ℤ) : ℝ) := by
    push_cast
    have h4 := Int.le_ceil x
    linarith
  exact_mod_cast h3

lemma ceil_le_self (δ : ℝ) (hδ0 : 0 < δ) (p : ℕ) (hp : 1 ≤ p) :
    ⌈(p : ℝ) ^ (1 - δ)⌉ ≤ (p : ℤ) := by
  apply Int.ceil_le.mpr
  have hb : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have he : 1 - δ ≤ 1 := by linarith
  have hle : (p : ℝ) ^ (1 - δ) ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb he
  rw [Real.rpow_one] at hle
  exact_mod_cast hle



lemma pz_finset {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.filter (fun i => f i ≠ 0)).card * ∑ i ∈ s, (f i) ^ 2 := by
  classical
  have hsupp : ∑ i ∈ s.filter (fun i => f i ≠ 0), f i = ∑ i ∈ s, f i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    simp only [Finset.mem_filter, not_and, not_not] at hni
    exact hni hi
  have hsq : ∑ i ∈ s.filter (fun i => f i ≠ 0), (f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hni
    simp only [Finset.mem_filter, not_and, not_not] at hni
    rw [hni hi]; simp
  rw [← hsupp, ← hsq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s.filter (fun i => f i ≠ 0)) (fun i => f i) (fun _ => 1)
  simp only [mul_one, one_pow, Finset.sum_const, smul_eq_mul, mul_one] at hcs
  calc (∑ i ∈ s.filter (fun i => f i ≠ 0), f i) ^ 2
      ≤ (∑ i ∈ s.filter (fun i => f i ≠ 0), (f i) ^ 2) * (s.filter (fun i => f i ≠ 0)).card := hcs
    _ = (s.filter (fun i => f i ≠ 0)).card * ∑ i ∈ s.filter (fun i => f i ≠ 0), (f i) ^ 2 := by ring

lemma emod_add_eq (p : ℤ) (hp : 0 < p) (x y : ℤ) (h : x % p + y % p < p) :
    (x + y) % p = x % p + y % p := by
  rw [Int.add_emod]
  have h0 : 0 ≤ x % p + y % p := by
    have h1 := Int.emod_nonneg x hp.ne'
    have h2 := Int.emod_nonneg y hp.ne'
    linarith
  exact Int.emod_eq_of_lt h0 h

lemma emod_shift (p : ℤ) (_hp : 0 < p) (M : ℤ) (hM : p ∣ M) (t x : ℤ) :
    (x + t * M) % p = x % p := by
  obtain ⟨c, rfl⟩ := hM
  have he : x + t * (p * c) = x + (t * c) * p := by ring
  rw [he, Int.add_mul_emod_self_right]

lemma good_shift (S : Finset ℕ) (W : ℕ → ℤ) (M : ℕ)
    (hpos : ∀ p ∈ S, 0 < (p : ℤ)) (hM : ∀ p ∈ S, (p : ℤ) ∣ (M : ℤ)) (t x : ℤ)
    (hx : ∀ p ∈ S, 1 ≤ x % (p : ℤ) ∧ x % (p : ℤ) ≤ W p) :
    ∀ p ∈ S, 1 ≤ (x + t * (M : ℤ)) % (p : ℤ) ∧ (x + t * (M : ℤ)) % (p : ℤ) ≤ W p := by
  intro p hp
  rw [emod_shift (p : ℤ) (hpos p hp) (M : ℤ) (hM p hp) t x]
  exact hx p hp

lemma pairing (M : ℕ) (hM : 0 < M) (T : Finset ℤ)
    (hT : ∀ t ∈ T, 0 ≤ t ∧ t < (M : ℤ)) (hcard : M < 2 * T.card) (c : ℤ) :
    ∃ a1 a2 : ℤ, c - (M : ℤ) < a1 ∧ a1 ≤ c ∧ 0 ≤ a2 ∧ a2 < (M : ℤ) ∧ a1 + a2 = c ∧
      a1 % (M : ℤ) ∈ T ∧ a2 ∈ T := by
  classical
  set Mc : ℤ := (M : ℤ) with hMc
  have hMcpos : 0 < Mc := by rw [hMc]; exact_mod_cast hM
  have hMcne : Mc ≠ 0 := hMcpos.ne'
  set A1 : Finset ℤ := (Finset.Icc (c - Mc + 1) c).filter (fun a => a % Mc ∈ T) with hA1
  have hcard1 : A1.card = T.card := by
    refine Finset.card_bij (fun a _ => a % Mc) ?hmem ?hinj ?hsurj
    · intro a ha
      exact (Finset.mem_filter.mp ha).2
    · intro a1 h1 a2 h2 he
      obtain ⟨ha1, -⟩ := Finset.mem_filter.mp h1
      obtain ⟨ha2, -⟩ := Finset.mem_filter.mp h2
      rw [Finset.mem_Icc] at ha1 ha2
      have hdvd : Mc ∣ (a1 - a2) := by
        rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
        rw [he]
      have habs : |a1 - a2| < Mc := by
        rw [abs_lt]; constructor <;> linarith
      obtain ⟨k, hk⟩ := hdvd
      have hk0 : k = 0 := by
        have h1' : |Mc * k| < Mc := by rw [← hk]; exact habs
        rw [abs_mul, abs_of_pos hMcpos] at h1'
        have h2' : |k| < 1 := by
          by_contra hcon
          simp only [not_lt] at hcon
          nlinarith
        exact Int.abs_lt_one_iff.mp h2'
      rw [hk0, mul_zero] at hk
      linarith
    · intro t ht
      obtain ⟨ht0, htM⟩ := hT t ht
      have hr0 : 0 ≤ (c - t) % Mc := Int.emod_nonneg _ hMcne
      have hrM : (c - t) % Mc < Mc := Int.emod_lt_of_pos _ hMcpos
      have hdec : c = (c - t) / Mc * Mc + ((c - t) % Mc + t) := by
        have h := Int.ediv_mul_add_emod (c - t) Mc
        linarith
      have haeq : c - (c - t) % Mc = t + ((c - t) / Mc) * Mc := by linarith
      have hres : (c - (c - t) % Mc) % Mc = t := by
        rw [haeq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt ht0 htM]
      refine ⟨c - (c - t) % Mc, ?_, hres⟩
      rw [hA1, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by linarith, by linarith⟩, by rw [hres]; exact ht⟩
  set B : Finset ℤ := A1.image (fun a => c - a) with hB
  have hBcard : B.card = T.card := by
    rw [hB, Finset.card_image_of_injOn, hcard1]
    intro a1 _ a2 _ he
    linarith
  have hBsub : B ⊆ Finset.Icc (0 : ℤ) (Mc - 1) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨haI, -⟩ := Finset.mem_filter.mp ha
    rw [Finset.mem_Icc] at haI ⊢
    constructor <;> linarith
  have hTsub : T ⊆ Finset.Icc (0 : ℤ) (Mc - 1) := by
    intro t ht
    obtain ⟨ht0, htM⟩ := hT t ht
    rw [Finset.mem_Icc]
    constructor <;> linarith
  have hamb : (Finset.Icc (0 : ℤ) (Mc - 1)).card = M := by
    rw [Int.card_Icc]
    have : (Mc - 1 + 1 - 0).toNat = M := by
      rw [hMc]; simp
    exact this
  have hinter : (B ∩ T).Nonempty := by
    rw [← Finset.card_pos]
    have hu := Finset.card_union_add_card_inter B T
    have hle : (B ∪ T).card ≤ (Finset.Icc (0 : ℤ) (Mc - 1)).card :=
      Finset.card_le_card (Finset.union_subset hBsub hTsub)
    rw [hamb] at hle
    have h1' : B.card + T.card ≤ M + (B ∩ T).card := by linarith
    have h2' : T.card + T.card ≤ M + (B ∩ T).card := by
      rw [← hBcard]; linarith
    have : M < (B ∩ T).card + M := by linarith
    omega
  obtain ⟨a2, ha2⟩ := hinter
  obtain ⟨ha2B, ha2T⟩ := Finset.mem_inter.mp ha2
  obtain ⟨a1, ha1, ha1eq⟩ := Finset.mem_image.mp ha2B
  obtain ⟨ha1I, ha1T⟩ := Finset.mem_filter.mp ha1
  rw [Finset.mem_Icc] at ha1I
  refine ⟨a1, a2, ?_, ?_, (hT a2 ha2T).1, (hT a2 ha2T).2, ?_, ha1T, ha2T⟩
  · linarith
  · linarith
  · linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_479382.main := by
  intro h1 h2 h3 ε hε
  have hδ0 : 0 < min (ε / 2) (1 / 8) := lt_min (by linarith) (by norm_num)
  have hδle : min (ε / 2) (1 / 8) ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hδlt : min (ε / 2) (1 / 8) < ε := min_lt_iff.mpr (Or.inl (by linarith))
  obtain ⟨K1, hK1⟩ := h1 ε hε
  obtain ⟨K2, hK2⟩ := h2 ε hε
  obtain ⟨K3, hK3⟩ := h3 ε hε
  refine ⟨min (ε / 2) (1 / 8), hδ0, hδlt, max (max K1 K2) K3, ?_⟩
  intro k hk a
  have hk1 : K1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2 : K2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk3 : K3 ≤ k := le_trans (le_max_right _ _) hk
  have e1 := hK1 k hk1
  have e2 := hK2 k hk2
  have e3 := hK3 k hk3
  dsimp only at e1 e2 e3
  obtain ⟨hsize, hLpos, hLle⟩ := e1
  -- abbreviations
  let W : ℕ → ℤ := fun p => ⌊((p : ℝ) ^ (1 - min (ε / 2) (1 / 8)) - 1) / 2⌋
  let L : ℕ := ⌊(bigM k : ℝ) ^ ε / 2⌋.toNat
  let Good : ℤ → Prop := fun x => ∀ p ∈ bigPrimes k, 1 ≤ x % (p : ℤ) ∧ x % (p : ℤ) ≤ W p
  let N : ℤ → ℕ := fun b => ((Finset.range L).filter (fun j : ℕ => Good (b + (j : ℤ)))).card
  let S : Finset ℕ := (Finset.range (bigM k)).filter (fun b => N (b : ℤ) ≠ 0)
  let T : Finset ℤ := S.image (fun b : ℕ => (b : ℤ))
  -- basic facts about the primes and the product
  have hprime : ∀ p ∈ bigPrimes k, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hprodpos : 0 < bigM k := by
    have h : 0 < ∏ p ∈ bigPrimes k, p := Finset.prod_pos (fun p hp => (hprime p hp).pos)
    simpa [bigM] using h
  have hP1 : (1 : ℤ) ≤ ∏ p ∈ bigPrimes k, W p := by
    have h1' : ∀ p ∈ bigPrimes k, (1 : ℤ) ≤ W p := fun p hp => (hsize p hp).1
    calc (1 : ℤ) = ∏ _p ∈ bigPrimes k, (1 : ℤ) := by simp
      _ ≤ ∏ p ∈ bigPrimes k, W p :=
        Finset.prod_le_prod (fun p hp => by positivity) (fun p hp => h1' p hp)
  have hL1 : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hLpos
  have hLP1 : (1 : ℤ) ≤ (L : ℤ) * (∏ p ∈ bigPrimes k, W p) := by nlinarith
  have hTcard : T.card = S.card := Finset.card_image_of_injOn (fun x _ y _ hxy => Nat.cast_injective hxy)
  -- Paley-Zygmund
  have hPZ := pz_finset (Finset.range (bigM k)) (fun b : ℕ => N (b : ℤ))
  have hBpos : 0 < ∑ b ∈ Finset.range (bigM k), (N (b : ℤ)) ^ 2 := by
    rcases Nat.eq_zero_or_pos (∑ b ∈ Finset.range (bigM k), (N (b : ℤ)) ^ 2) with h | h
    · exfalso
      have hz : ∀ b ∈ Finset.range (bigM k), N (b : ℤ) = 0 := by
        intro b hb
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _)).mp h b hb
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      have hA0 : (∑ b ∈ Finset.range (bigM k), N (b : ℤ)) = 0 := Finset.sum_eq_zero hz
      have hAsum : (∑ b ∈ Finset.range (bigM k), ((N (b : ℤ)) : ℤ))
          = ((∑ b ∈ Finset.range (bigM k), N (b : ℤ) : ℕ) : ℤ) := by push_cast; ring
      have hcontra : ((1 : ℤ) : ℤ) ≤ 0 := by
        calc (1 : ℤ) ≤ L * (∏ p ∈ bigPrimes k, W p) := hLP1
          _ ≤ ∑ b ∈ Finset.range (bigM k), ((N (b : ℤ)) : ℤ) := e2
          _ = 0 := by rw [hAsum, hA0]; simp
      omega
    · exact h
  -- more than half of the shifts see a good point
  have hhalf : bigM k < 2 * T.card := by
    have hcast : ((∑ b ∈ Finset.range (bigM k), N (b : ℤ)) ^ 2 : ℕ)
        ≤ T.card * ∑ b ∈ Finset.range (bigM k), (N (b : ℤ)) ^ 2 := by
      rw [hTcard]; exact hPZ
    set A : ℤ := ∑ b ∈ Finset.range (bigM k), ((N (b : ℤ)) : ℤ) with hA
    set B : ℤ := ∑ b ∈ Finset.range (bigM k), (((N (b : ℤ)) ^ 2 : ℕ) : ℤ) with hB
    have hAcard : A = ((∑ b ∈ Finset.range (bigM k), N (b : ℤ) : ℕ) : ℤ) := by
      rw [hA]; push_cast; ring
    have hBcard : B = ((∑ b ∈ Finset.range (bigM k), (N (b : ℤ)) ^ 2 : ℕ) : ℤ) := by
      rw [hB]; push_cast; ring
    have hBpos' : (0 : ℤ) < B := by
      rw [hBcard]; exact_mod_cast hBpos
    have h1' : (L : ℤ) * (∏ p ∈ bigPrimes k, W p) ≤ A := by rw [hA]; exact e2
    have h3' : (bigM k : ℤ) * B < 2 * ((L : ℤ) * (∏ p ∈ bigPrimes k, W p)) ^ 2 := by
      rw [hB]; exact e3
    have h2' : A ^ 2 ≤ (T.card : ℤ) * B := by
      rw [hAcard, hBcard]; exact_mod_cast hcast
    have hLP0 : (0 : ℤ) < (L : ℤ) * (∏ p ∈ bigPrimes k, W p) := by linarith
    have hsq : ((L : ℤ) * (∏ p ∈ bigPrimes k, W p)) ^ 2 ≤ A ^ 2 := by
      simpa [pow_two] using mul_self_le_mul_self hLP0.le h1'
    have hstep : (bigM k : ℤ) * B < (2 * (T.card : ℤ)) * B := by nlinarith
    have hlt : (bigM k : ℤ) < 2 * (T.card : ℤ) := by
      by_contra hcon
      simp only [not_lt] at hcon
      have hmono : (2 * (T.card : ℤ)) * B ≤ (bigM k : ℤ) * B := by
        have := mul_le_mul_of_nonneg_right hcon hBpos'.le
        linarith
      linarith
    exact_mod_cast hlt
  -- T is a subset of [0, M)
  have hTmem : ∀ t ∈ T, 0 ≤ t ∧ t < (bigM k : ℤ) := by
    intro t ht
    obtain ⟨b, hbS, hbeq⟩ := Finset.mem_image.mp ht
    have hb : b < bigM k := Finset.mem_range.mp (Finset.mem_filter.mp hbS).1
    constructor
    · rw [← hbeq]; exact Int.natCast_nonneg b
    · rw [← hbeq]; exact_mod_cast hb
  -- the pigeonhole: every c is a sum of two good shifts
  obtain ⟨a1, a2, ha1lo, ha1hi, ha2lo, ha2hi, hsum, ha1mod, ha2in⟩ :=
    pairing (bigM k) hprodpos T hTmem hhalf a
  -- extract the good points
  have hmem1 : ∃ j ∈ Finset.range L, Good (a1 % (bigM k : ℤ) + (j : ℤ)) := by
    obtain ⟨b, hbS, hbeq⟩ := Finset.mem_image.mp ha1mod
    have hbne : N ((b : ℕ) : ℤ) ≠ 0 := (Finset.mem_filter.mp hbS).2
    have hbne' : N (a1 % (bigM k : ℤ)) ≠ 0 := by rw [← hbeq]; exact hbne
    have hpos : 0 < ((Finset.range L).filter
        (fun j : ℕ => Good (a1 % (bigM k : ℤ) + (j : ℤ)))).card := Nat.pos_of_ne_zero hbne'
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
  have hmem2 : ∃ j ∈ Finset.range L, Good (a2 + (j : ℤ)) := by
    obtain ⟨b, hbS, hbeq⟩ := Finset.mem_image.mp ha2in
    have hbne : N ((b : ℕ) : ℤ) ≠ 0 := (Finset.mem_filter.mp hbS).2
    have hbne' : N a2 ≠ 0 := by rw [← hbeq]; exact hbne
    have hpos : 0 < ((Finset.range L).filter (fun j : ℕ => Good (a2 + (j : ℤ)))).card :=
      Nat.pos_of_ne_zero hbne'
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
  obtain ⟨j1, hj1mem, hj1good⟩ := hmem1
  obtain ⟨j2, hj2mem, hj2good⟩ := hmem2
  have hj1lt : (j1 : ℤ) < (L : ℤ) := by
    have := Finset.mem_range.mp hj1mem; exact_mod_cast this
  have hj1ge : (0 : ℤ) ≤ (j1 : ℤ) := Int.natCast_nonneg j1
  have hj2lt : (j2 : ℤ) < (L : ℤ) := by
    have := Finset.mem_range.mp hj2mem; exact_mod_cast this
  have hj2ge : (0 : ℤ) ≤ (j2 : ℤ) := Int.natCast_nonneg j2
  -- shift the first point by a multiple of M
  have hshift : a1 % (bigM k : ℤ) + (a1 / (bigM k : ℤ)) * (bigM k : ℤ) = a1 := by
    have h := Int.ediv_mul_add_emod a1 (bigM k : ℤ); linarith
  set t : ℤ := a1 / (bigM k : ℤ) with ht
  have hx1'good : Good (a1 % (bigM k : ℤ) + (j1 : ℤ) + t * (bigM k : ℤ)) :=
    good_shift (bigPrimes k) W (bigM k) (fun p hp => by exact_mod_cast (hprime p hp).pos)
      (fun p hp => by
        have hd : p ∣ bigM k := Finset.dvd_prod_of_mem _ hp
        exact_mod_cast hd) t _ hj1good
  -- the point we exhibit
  refine ⟨(a1 % (bigM k : ℤ) + (j1 : ℤ) + t * (bigM k : ℤ)) + (a2 + (j2 : ℤ)), ?_, ?_, ?_⟩
  · rw [← hsum]
    have h1' : a1 ≤ a1 % (bigM k : ℤ) + (j1 : ℤ) + t * (bigM k : ℤ) := by linarith
    linarith
  · have hxle : (a1 % (bigM k : ℤ) + (j1 : ℤ) + t * (bigM k : ℤ)) + (a2 + (j2 : ℤ))
        < a + 2 * (L : ℤ) := by
      rw [← hsum]; linarith
    have hcast : (((a1 % (bigM k : ℤ) + (j1 : ℤ) + t * (bigM k : ℤ)) + (a2 + (j2 : ℤ)) : ℤ) : ℝ)
        < (a : ℝ) + 2 * (L : ℝ) := by
      have h2 : ((a + 2 * (L : ℤ) : ℤ) : ℝ) = (a : ℝ) + 2 * (L : ℝ) := by push_cast; ring
      calc (((a1 % (bigM k : ℤ) + (j1 : ℤ) + t * (bigM k : ℤ)) + (a2 + (j2 : ℤ)) : ℤ) : ℝ)
          < ((a + 2 * (L : ℤ) : ℤ) : ℝ) := by exact_mod_cast hxle
        _ = (a : ℝ) + 2 * (L : ℝ) := h2
    have h2L : 2 * (L : ℝ) ≤ (bigM k : ℝ) ^ ε := hLle
    linarith
  · intro p hp
    have hceil : 2 * W p + 1 ≤ ⌈(p : ℝ) ^ (1 - min (ε / 2) (1 / 8))⌉ := W_spec_ceil _ p
    have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (hprime p hp).pos
    have hceilp : ⌈(p : ℝ) ^ (1 - min (ε / 2) (1 / 8))⌉ ≤ (p : ℤ) :=
      ceil_le_self _ hδ0 p (hprime p hp).pos
    obtain ⟨hug1, hug2⟩ := hx1'good p hp
    obtain ⟨hv1, hv2⟩ := hj2good p hp
    have hsumlt : (a1 % (bigM k : ℤ) + (j1 : ℤ) + t * (bigM k : ℤ)) % (p : ℤ)
        + (a2 + (j2 : ℤ)) % (p : ℤ) < (p : ℤ) := by linarith
    have hkey := emod_add_eq (p : ℤ) hpz _ _ hsumlt
    have hupper : ((a1 % (bigM k : ℤ) + (j1 : ℤ) + t * (bigM k : ℤ)) % (p : ℤ)
        + (a2 + (j2 : ℤ)) % (p : ℤ) : ℤ) ≤ ⌈(p : ℝ) ^ (1 - min (ε / 2) (1 / 8))⌉ := by linarith
    have hlower : (1 : ℤ) ≤ ((a1 % (bigM k : ℤ) + (j1 : ℤ) + t * (bigM k : ℤ)) % (p : ℤ)
        + (a2 + (j2 : ℤ)) % (p : ℤ) : ℤ) := by linarith
    rw [hkey]
    exact ⟨by exact_mod_cast hlower, by exact_mod_cast hupper⟩

end OMA.R_mo_479382_R1
