import OMAStatements.S_erdos_201

-- Reduction erdos-201.R1: energy-vs-density split of Erdos Problem 201
-- Credit: @emirhanbakir
-- Unconditionally proves:
--   1. R3 N = rothNumberNat N, subadditivity, positivity, and G3 N <= R3 N.
--   2. Komlos-Sulyok-Szemeredi (1975) for k = 3: 7 * R3 N <= 32 * G3 N via finite
--      ZMod p affine-map double counting.
--   3. Cauchy-Schwarz 3-AP-to-additive-energy inequality: 4 * E3(A)^2 <= |A| * E(A).
--   4. Exact Finset.powersetCard deletion bound: whenever 2 * R3 N <= N and
--      8 * (R3 N)^2 * E3(A) <= N * (N - 1) * (N - 2), addRothNumber A >= R3 N.
-- Reduces Erdos Problem 201 to:
--   H1: positive additive energy (BSG-Freiman) regime E(A) >= eta * N^3;
--   H2: subquadratic 3-AP regime strictly between the deletion threshold and delta * N^2.

namespace OMA.R_erdos_201_R1

open OMA.S_erdos_201 Filter Topology Finset

/-- H1: Positive additive energy regime (Balog-Szemeredi-Gowers / Freiman regime).
For every eps > 0 and eta > 0, all sufficiently large N-element integer sets with
additive energy at least eta * N^3 contain a 3-AP-free subset of size at least (1 - eps) * R3 N. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ A : Finset ℤ, A.card = N →
      η * (N : ℝ) ^ 3 ≤
        ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
          (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2)).card : ℝ) →
      (1 - ε) * (R3 N : ℝ) ≤ (addRothNumber A : ℝ)

/-- H2: Intermediate subquadratic 3-AP regime (between the deletion threshold and delta * N^2).
For every eps > 0, there exists delta > 0 such that all sufficiently large N-element integer
sets whose strictly increasing 3-AP count lies strictly above N*(N-1)*(N-2) / (8 * R3(N)^2)
and strictly below delta * N^2 contain a 3-AP-free subset of size at least (1 - eps) * R3 N. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ A : Finset ℤ, A.card = N →
      N * (N - 1) * (N - 2) <
        8 * (R3 N) ^ 2 *
          (((A ×ˢ A) ×ˢ A).filter
            (fun x => x.1.1 < x.1.2 ∧ x.1.2 < x.2 ∧ x.1.1 + x.2 = 2 * x.1.2)).card →
      ((((A ×ˢ A) ×ˢ A).filter
        (fun x => x.1.1 < x.1.2 ∧ x.1.2 < x.2 ∧ x.1.1 + x.2 = 2 * x.1.2)).card : ℝ) <
        δ * (N : ℝ) ^ 2 →
      (1 - ε) * (R3 N : ℝ) ≤ (addRothNumber A : ℝ)

lemma card_Icc_one_nat (N : ℕ) : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
  rw [Int.card_Icc]
  omega

lemma R3_eq_rothNumberNat (N : ℕ) : R3 N = rothNumberNat N := by
  apply le_antisymm
  · obtain ⟨t, ht_sub, ht_card, ht_ap⟩ := addRothNumber_spec (Finset.Icc (1 : ℤ) (N : ℤ))
    let g : ℤ → ℕ := fun x => (x - 1).toNat
    have hg_inj : Set.InjOn g (t : Set ℤ) := by
      intro x hx y hy hxy
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (ht_sub hx)).1
      have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (ht_sub hy)).1
      dsimp [g] at hxy
      omega
    have hs_sub : t.image g ⊆ Finset.range N := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      have hxI := Finset.mem_Icc.mp (ht_sub hx)
      rw [Finset.mem_range]
      dsimp [g]
      omega
    have hs_ap : ThreeAPFree ((t.image g : Finset ℕ) : Set ℕ) := by
      intro a ha b hb c hc habc
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hc) with ⟨z, hz, rfl⟩
      have hxI := Finset.mem_Icc.mp (ht_sub hx)
      have hyI := Finset.mem_Icc.mp (ht_sub hy)
      have hzI := Finset.mem_Icc.mp (ht_sub hz)
      have hxyz : x + z = y + y := by
        dsimp [g] at habc
        omega
      have hxy : x = y := ht_ap hx hy hz hxyz
      rw [hxy]
    have hle : (t.image g).card ≤ rothNumberNat N := by
      rw [rothNumberNat_def]
      exact ThreeAPFree.le_addRothNumber hs_ap hs_sub
    rw [Finset.card_image_of_injOn hg_inj, ht_card] at hle
    exact hle
  · obtain ⟨s, hs_sub, hs_card, hs_ap⟩ := rothNumberNat_spec N
    let f : ℕ → ℤ := fun k => (k : ℤ) + 1
    have hf_inj : Function.Injective f := by
      intro a b hab
      dsimp [f] at hab
      omega
    have ht_sub : s.image f ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      have hkN : k < N := Finset.mem_range.mp (hs_sub hk)
      rw [Finset.mem_Icc]
      dsimp [f]
      omega
    have ht_ap : ThreeAPFree ((s.image f : Finset ℤ) : Set ℤ) := by
      intro x hx y hy z hz hxyz
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨c, hc, rfl⟩
      have habc : a + c = b + b := by
        dsimp [f] at hxyz
        omega
      have hab : a = b := hs_ap ha hb hc habc
      rw [hab]
    have hle := ThreeAPFree.le_addRothNumber ht_ap ht_sub
    rw [Finset.card_image_of_injective s hf_inj, hs_card] at hle
    exact hle

lemma R3_subadd (m n : ℕ) : R3 (m + n) ≤ R3 m + R3 n := by
  rw [R3_eq_rothNumberNat, R3_eq_rothNumberNat, R3_eq_rothNumberNat]
  exact rothNumberNat_add_le m n

lemma R3_pos {N : ℕ} (hN : 1 ≤ N) : 1 ≤ R3 N := by
  have hsub : ({(1 : ℤ)} : Finset ℤ) ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    rw [Finset.mem_Icc]
    omega
  have hap : ThreeAPFree (({(1 : ℤ)} : Finset ℤ) : Set ℤ) := by
    rw [Finset.coe_singleton]
    exact threeAPFree_singleton (1 : ℤ)
  have hle := ThreeAPFree.le_addRothNumber hap hsub
  simpa [R3] using hle

lemma R3_two_le {N : ℕ} (hN : 2 ≤ N) : 2 ≤ R3 N := by
  have hsub : ({(1 : ℤ), 2} : Finset ℤ) ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  have hap : ThreeAPFree (({(1 : ℤ), 2} : Finset ℤ) : Set ℤ) := by
    intro a ha b hb c hc habc
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    omega
  have hle := ThreeAPFree.le_addRothNumber hap hsub
  have hcard : ({(1 : ℤ), 2} : Finset ℤ).card = 2 := by decide
  rw [hcard] at hle
  exact hle

lemma R3_eventually_two_mul_le : ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → 2 * R3 N ≤ N := by
  have ho := rothNumberNat_isLittleO_id
  rw [Asymptotics.isLittleO_iff] at ho
  have hev := ho (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N1, hN1⟩ := hev
  refine ⟨max N1 3, le_max_right _ _, fun N hN => ?_⟩
  have h1 := hN1 N (le_trans (le_max_left _ _) hN)
  rw [Real.norm_natCast, Real.norm_natCast] at h1
  rw [R3_eq_rothNumberNat]
  have h2 : (2 * rothNumberNat N : ℝ) ≤ (N : ℝ) := by linarith
  exact_mod_cast h2

lemma exists_attaining_G3 (N : ℕ) : ∃ A : Finset ℤ, A.card = N ∧ addRothNumber A = G3 N := by
  have hne : {r : ℕ | ∃ A : Finset ℤ, A.card = N ∧ addRothNumber A = r}.Nonempty :=
    ⟨R3 N, Finset.Icc (1 : ℤ) (N : ℤ), card_Icc_one_nat N, rfl⟩
  exact Nat.sInf_mem hne

lemma G3_le_R3 (N : ℕ) : G3 N ≤ R3 N :=
  Nat.sInf_le ⟨Finset.Icc (1 : ℤ) (N : ℤ), card_Icc_one_nat N, rfl⟩

lemma G3_pos {N : ℕ} (hN : 1 ≤ N) : 1 ≤ G3 N := by
  obtain ⟨A, hcard, hA⟩ := exists_attaining_G3 N
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  have hsub : ({a} : Finset ℤ) ⊆ A := Finset.singleton_subset_iff.mpr ha
  have hap : ThreeAPFree (({a} : Finset ℤ) : Set ℤ) := by
    rw [Finset.coe_singleton]
    exact threeAPFree_singleton a
  have hle := ThreeAPFree.le_addRothNumber hap hsub
  rw [Finset.card_singleton, hA] at hle
  exact hle

lemma G3_le_three_five : G3 5 ≤ 3 := by
  let A : Finset ℤ := {0, 2, 3, 4, 6}
  have hcard : A.card = 5 := by decide
  have hroth : addRothNumber A ≤ 3 := by
    obtain ⟨t, ht_sub, ht_card, ht_ap⟩ := addRothNumber_spec A
    by_contra hgt
    have ht4 : 4 ≤ t.card := by omega
    have hnot : ∀ s ∈ A.powerset, 4 ≤ s.card → ¬ (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a + c = b + b → a = b) := by
      decide
    exact hnot t (Finset.mem_powerset.mpr ht_sub) (by omega)
      (fun a ha b hb c hc h => ht_ap ha hb hc h)
  have hle : G3 5 ≤ addRothNumber A := Nat.sInf_le ⟨A, hcard, rfl⟩
  omega

lemma kss_arith {p N L R G : ℕ} (hN1 : 1 ≤ N) (hL1 : 1 ≤ L) (hp1 : 1 < p)
    (h4NL_le : 4 * N * L ≤ p) (hp_lt_4NL : p < 4 * N * L + 4 * N)
    (hp_big : 33 * N ^ 2 + 5 * N + 2 ≤ p)
    (hsum : 2 * ((p - 1) * N * R * L) ≤
      (p - 1) * p * (2 * G) + N * (N - 1) * R * L * (L - 1)) :
    7 * R ≤ 32 * G := by
  have hp_pos : 0 < p := by omega
  have hsumZ : ((2 * ((p - 1) * N * R * L) : ℕ) : ℤ) ≤
      (((p - 1) * p * (2 * G) + N * (N - 1) * R * L * (L - 1) : ℕ) : ℤ) :=
    Nat.cast_le.mpr hsum
  have hp1Z : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Int.ofNat_sub hp_pos
  have hN1Z : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Int.ofNat_sub hN1
  have hL1Z : ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 := Int.ofNat_sub hL1
  push_cast at hsumZ
  rw [hp1Z, hN1Z, hL1Z] at hsumZ
  have h4NL_leZ : 4 * (N : ℤ) * (L : ℤ) ≤ (p : ℤ) := by exact_mod_cast h4NL_le
  have hp_lt_4NLZ : (p : ℤ) < 4 * (N : ℤ) * (L : ℤ) + 4 * (N : ℤ) := by exact_mod_cast hp_lt_4NL
  have hp_bigZ : 33 * (N : ℤ) ^ 2 + 5 * (N : ℤ) + 2 ≤ (p : ℤ) := by exact_mod_cast hp_big
  have hNZ : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN1
  have hLZ : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL1
  have hRZ : (0 : ℤ) ≤ (R : ℤ) := Int.natCast_nonneg _
  have hterm1 : 8 * (N : ℤ) * ((p : ℤ) - 4 * (N : ℤ)) * ((p : ℤ) - 1) ≤
      32 * (N : ℤ) ^ 2 * (L : ℤ) * ((p : ℤ) - 1) := by
    have h1 : (p : ℤ) - 4 * (N : ℤ) ≤ 4 * (N : ℤ) * (L : ℤ) := by linarith
    have h2 : 0 ≤ 8 * (N : ℤ) * ((p : ℤ) - 1) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    linarith
  have hterm2 : 16 * (N : ℤ) ^ 2 * ((N : ℤ) - 1) * (L : ℤ) * ((L : ℤ) - 1) ≤
      ((N : ℤ) - 1) * (p : ℤ) ^ 2 := by
    have h1 : 16 * (N : ℤ) ^ 2 * (L : ℤ) * ((L : ℤ) - 1) ≤ (4 * (N : ℤ) * (L : ℤ)) ^ 2 := by
      have hL0 : 0 ≤ 16 * (N : ℤ) ^ 2 * (L : ℤ) := by positivity
      linarith
    have h2 : (4 * (N : ℤ) * (L : ℤ)) ^ 2 ≤ (p : ℤ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4NL_leZ 2
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (show 0 ≤ (N : ℤ) - 1 by linarith)
    linarith
  have hdiff : 7 * (N : ℤ) * ((p : ℤ) - 1) * (p : ℤ) ≤
      8 * (N : ℤ) * ((p : ℤ) - 4 * (N : ℤ)) * ((p : ℤ) - 1) - ((N : ℤ) - 1) * (p : ℤ) ^ 2 := by
    have hquad : (32 * (N : ℤ) ^ 2 + (N : ℤ)) * (p : ℤ) ≤ (p : ℤ) ^ 2 := by
      have h1 : 32 * (N : ℤ) ^ 2 + (N : ℤ) ≤ (p : ℤ) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (p : ℤ) by linarith)
      linarith
    have hnn : (0 : ℤ) ≤ 32 * (N : ℤ) ^ 2 := by positivity
    linarith
  have hcore : 7 * (N : ℤ) * ((p : ℤ) - 1) * (p : ℤ) ≤
      32 * (N : ℤ) ^ 2 * (L : ℤ) * ((p : ℤ) - 1) -
        16 * (N : ℤ) ^ 2 * ((N : ℤ) - 1) * (L : ℤ) * ((L : ℤ) - 1) := by
    linarith
  have hcoreR := mul_le_mul_of_nonneg_right hcore hRZ
  have hmul16 := mul_le_mul_of_nonneg_left hsumZ (show (0 : ℤ) ≤ 16 * (N : ℤ) by positivity)
  have hcomb : (N : ℤ) * ((p : ℤ) - 1) * (p : ℤ) * (7 * (R : ℤ)) ≤
      (N : ℤ) * ((p : ℤ) - 1) * (p : ℤ) * (32 * (G : ℤ)) := by
    linarith
  have hpos : (0 : ℤ) < (N : ℤ) * ((p : ℤ) - 1) * (p : ℤ) := by
    have h1 : (0 : ℤ) < (N : ℤ) := by omega
    have h2 : (0 : ℤ) < (p : ℤ) - 1 := by omega
    have h3 : (0 : ℤ) < (p : ℤ) := by omega
    positivity
  have hfinalZ : 7 * (R : ℤ) ≤ 32 * (G : ℤ) := le_of_mul_le_mul_left hcomb hpos
  exact_mod_cast hfinalZ

/-- Komlos-Sulyok-Szemeredi (1975) for k = 3: for every N, 7 * R3 N <= 32 * G3 N. -/
lemma kss_three (N : ℕ) : 7 * R3 N ≤ 32 * G3 N := by
  by_cases hN0 : N = 0
  · subst hN0
    have hR0 : R3 0 = 0 := by rw [R3_eq_rothNumberNat, rothNumberNat_zero]
    omega
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  obtain ⟨A, hAcard, hAG⟩ := exists_attaining_G3 N
  rw [← hAG]
  obtain ⟨S, hSsub, hScard, hSap⟩ := rothNumberNat_spec N
  rw [R3_eq_rothNumberNat, ← hScard]
  -- Pick a prime p exceeding all pairwise differences in A and 33 * N^2 + N + 4 * N
  let M : ℕ := (A.image Int.natAbs).sup id
  let bound : ℕ := max (2 * M + 1) (33 * N ^ 2 + 5 * N + 2)
  obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes bound
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have hp_gt1 : 1 < p := hp.one_lt
  have h2M : 2 * M + 1 ≤ p := le_trans (le_max_left _ _) hbp
  have hp_big : 33 * N ^ 2 + 5 * N + 2 ≤ p := le_trans (le_max_right _ _) hbp
  -- Casting A into ZMod p is injective
  have hA_inj : Set.InjOn (fun a : ℤ => (a : ZMod p)) (A : Set ℤ) := by
    intro a ha b hb hab
    have hda : a.natAbs ≤ M := Finset.le_sup (f := id) (Finset.mem_image_of_mem Int.natAbs ha)
    have hdb : b.natAbs ≤ M := Finset.le_sup (f := id) (Finset.mem_image_of_mem Int.natAbs hb)
    have hsub0 : ((a - b : ℤ) : ZMod p) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hab
    have hdvd : (p : ℤ) ∣ (a - b) := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) p).mp hsub0
    have habs : (a - b).natAbs < p := by
      have h1 : (a - b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_sub_le a b
      omega
    have hnatdvd : p ∣ (a - b).natAbs := Int.natCast_dvd.mp hdvd
    have hzero : (a - b).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hnatdvd habs
    have hsubz : a - b = 0 := Int.natAbs_eq_zero.mp hzero
    omega
  let L : ℕ := p / (4 * N)
  have h4N_pos : 0 < 4 * N := by omega
  have h4NL_le : 4 * N * L ≤ p := Nat.mul_div_le p (4 * N)
  have hp_lt_4NL : p < 4 * N * L + 4 * N := by
    have h1 := Nat.lt_mul_div_succ p h4N_pos
    rw [mul_add, mul_one] at h1
    exact h1
  have hL_pos : 1 ≤ L := by
    have : 4 * N ≤ p := by nlinarith
    exact (Nat.le_div_iff_mul_le h4N_pos).mpr (by simpa using this)
  let I : ℕ → Finset ℕ := fun j => Finset.Ico (2 * j * L) ((2 * j + 1) * L)
  have hI_card : ∀ j, (I j).card = L := by
    intro j
    dsimp [I]
    rw [Nat.card_Ico]
    have : (2 * j + 1) * L - 2 * j * L = L := by
      rw [add_mul, one_mul, Nat.add_sub_cancel_left]
    exact this
  have hI_lt : ∀ j ∈ S, ∀ x ∈ I j, 2 * x < p := by
    intro j hj x hx
    have hjN : j < N := Finset.mem_range.mp (hSsub hj)
    have hxhi : x < (2 * j + 1) * L := (Finset.mem_Ico.mp hx).2
    have h1 : (2 * j + 1) * L ≤ 2 * N * L := by
      apply Nat.mul_le_mul_right
      omega
    have h2 : 2 * x < 2 * (2 * N * L) := by omega
    have h3 : 2 * (2 * N * L) = 4 * N * L := by ring
    omega
  have hI_disj : ∀ j1 j2 x, x ∈ I j1 → x ∈ I j2 → j1 = j2 := by
    intro j1 j2 x hx1 hx2
    have h1 := Finset.mem_Ico.mp hx1
    have h2 := Finset.mem_Ico.mp hx2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (2 * j1 + 1) * L ≤ 2 * j2 * L := Nat.mul_le_mul_right L (by omega)
      omega
    · have : (2 * j2 + 1) * L ≤ 2 * j1 * L := Nat.mul_le_mul_right L (by omega)
      omega
  -- Domain of non-zero affine maps (t, s) in (ZMod p)^* x ZMod p
  let units : Finset (ZMod p) := Finset.univ.filter (fun t : ZMod p => t ≠ 0)
  let pairs : Finset (ZMod p × ZMod p) := units ×ˢ (Finset.univ : Finset (ZMod p))
  have hunits_card : units.card = p - 1 := by
    have h1 : units = Finset.univ.erase (0 : ZMod p) := by
      ext t
      simp [units]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hpairs_card : pairs.card = (p - 1) * p := by
    rw [Finset.card_product, hunits_card, Finset.card_univ, ZMod.card]
  -- For each (t, s), the number of intervals I j (j in S) hit by A is <= addRothNumber A
  have hhit_le : ∀ ts : ZMod p × ZMod p,
      (S.filter (fun j => ∃ a ∈ A, (ts.1 * (a : ZMod p) + ts.2).val ∈ I j)).card ≤
        addRothNumber A := by
    intro ts
    let H := S.filter (fun j => ∃ a ∈ A, (ts.1 * (a : ZMod p) + ts.2).val ∈ I j)
    have hspec : ∀ j : ℕ, j ∈ H → ∃ a ∈ A, (ts.1 * (a : ZMod p) + ts.2).val ∈ I j := by
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    let pick : ℕ → ℤ := fun j =>
      if h : j ∈ H then Classical.choose (hspec j h) else 0
    have hpick_mem : ∀ j ∈ H, pick j ∈ A := by
      intro j hj
      simp only [pick, dif_pos hj]
      exact (Classical.choose_spec (hspec j hj)).1
    have hpick_val : ∀ j ∈ H, (ts.1 * (pick j : ZMod p) + ts.2).val ∈ I j := by
      intro j hj
      simp only [pick, dif_pos hj]
      exact (Classical.choose_spec (hspec j hj)).2
    have hpick_inj : Set.InjOn pick (H : Set ℕ) := by
      intro j1 hj1 j2 hj2 heq
      have h1 := hpick_val j1 hj1
      have h2 := hpick_val j2 hj2
      rw [heq] at h1
      exact hI_disj j1 j2 _ h1 h2
    let B : Finset ℤ := H.image pick
    have hB_sub : B ⊆ A := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      exact hpick_mem j hj
    have hB_ap : ThreeAPFree (B : Set ℤ) := by
      intro a ha b hb c hc habc
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨j1, hj1, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨j2, hj2, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hc) with ⟨j3, hj3, rfl⟩
      let x := (ts.1 * (pick j1 : ZMod p) + ts.2).val
      let y := (ts.1 * (pick j2 : ZMod p) + ts.2).val
      let z := (ts.1 * (pick j3 : ZMod p) + ts.2).val
      have hxI : x ∈ I j1 := hpick_val j1 hj1
      have hyI : y ∈ I j2 := hpick_val j2 hj2
      have hzI : z ∈ I j3 := hpick_val j3 hj3
      have hj1S : j1 ∈ S := (Finset.mem_filter.mp hj1).1
      have hj2S : j2 ∈ S := (Finset.mem_filter.mp hj2).1
      have hj3S : j3 ∈ S := (Finset.mem_filter.mp hj3).1
      have hx_lt : 2 * x < p := hI_lt j1 hj1S x hxI
      have hy_lt : 2 * y < p := hI_lt j2 hj2S y hyI
      have hz_lt : 2 * z < p := hI_lt j3 hj3S z hzI
      have hmod : ((x + z : ℕ) : ZMod p) = ((y + y : ℕ) : ZMod p) := by
        push_cast
        have hx' : (x : ZMod p) = ts.1 * (pick j1 : ZMod p) + ts.2 := ZMod.natCast_zmod_val _
        have hy' : (y : ZMod p) = ts.1 * (pick j2 : ZMod p) + ts.2 := ZMod.natCast_zmod_val _
        have hz' : (z : ZMod p) = ts.1 * (pick j3 : ZMod p) + ts.2 := ZMod.natCast_zmod_val _
        rw [hx', hy', hz']
        have hcast : ((pick j1 + pick j3 : ℤ) : ZMod p) = ((pick j2 + pick j2 : ℤ) : ZMod p) := by
          rw [habc]
        push_cast at hcast
        linear_combination ts.1 * hcast
      have hxz_eq : x + z = y + y := by
        have h1 : (x + z) % p = (y + y) % p := by
          have h2 := congrArg ZMod.val hmod
          rw [ZMod.val_natCast, ZMod.val_natCast] at h2
          exact h2
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        exact h1
      have hxB := Finset.mem_Ico.mp hxI
      have hyB := Finset.mem_Ico.mp hyI
      have hzB := Finset.mem_Ico.mp hzI
      have hlo : 2 * (j1 + j3) * L < (2 * (j2 + j2) + 2) * L := by
        have hsum_lo : 2 * j1 * L + 2 * j3 * L ≤ x + z := by omega
        have hsum_hi : y + y < (2 * j2 + 1) * L + (2 * j2 + 1) * L := by omega
        linarith
      have hhi : 2 * (j2 + j2) * L < (2 * (j1 + j3) + 2) * L := by
        have hsum_lo : 2 * j2 * L + 2 * j2 * L ≤ y + y := by omega
        have hsum_hi : x + z < (2 * j1 + 1) * L + (2 * j3 + 1) * L := by omega
        linarith
      have hj13_le : 2 * (j1 + j3) < 2 * (j2 + j2) + 2 := Nat.lt_of_mul_lt_mul_right hlo
      have hj22_le : 2 * (j2 + j2) < 2 * (j1 + j3) + 2 := Nat.lt_of_mul_lt_mul_right hhi
      have hjeq : j1 + j3 = j2 + j2 := by omega
      have hj12 : j1 = j2 := hSap hj1S hj2S hj3S hjeq
      rw [hj12]
    have hle := ThreeAPFree.le_addRothNumber hB_ap hB_sub
    rw [Finset.card_image_of_injOn hpick_inj] at hle
    exact hle
  -- Elementary inequality: 2 * indicator(c > 0) + c * (c - 1) >= 2 * c
  have hpointwise : ∀ ts ∈ pairs,
      2 * (∑ j ∈ S, (A.filter (fun a : ℤ => (ts.1 * (a : ZMod p) + ts.2).val ∈ I j)).card) ≤
        2 * addRothNumber A +
          ∑ j ∈ S,
            (A.filter (fun a : ℤ => (ts.1 * (a : ZMod p) + ts.2).val ∈ I j)).card *
              ((A.filter (fun a : ℤ => (ts.1 * (a : ZMod p) + ts.2).val ∈ I j)).card - 1) := by
    intro ts _
    let c : ℕ → ℕ := fun j => (A.filter (fun a : ℤ => (ts.1 * (a : ZMod p) + ts.2).val ∈ I j)).card
    have hstep : ∀ j ∈ S, 2 * c j ≤ 2 * (if 0 < c j then 1 else 0) + c j * (c j - 1) := by
      intro j _
      rcases Nat.eq_zero_or_pos (c j) with h0 | hpos
      · simp [h0]
      · simp only [if_pos hpos]
        cases hc : c j with
        | zero => omega
        | succ k =>
          cases k with
          | zero => omega
          | succ m =>
            simp only [Nat.add_sub_cancel]
            nlinarith
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hcnt : (∑ j ∈ S, if 0 < c j then (1 : ℕ) else 0) =
        (S.filter (fun j => ∃ a ∈ A, (ts.1 * (a : ZMod p) + ts.2).val ∈ I j)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : 0 < c j ↔ ∃ a ∈ A, (ts.1 * (a : ZMod p) + ts.2).val ∈ I j := by
        dsimp [c]
        rw [Finset.card_pos]
        simp [Finset.Nonempty]
      by_cases h : 0 < c j
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    rw [hcnt] at hsum
    have hle := hhit_le ts
    dsimp [c] at hsum
    omega
  -- Sum hpointwise over all (t, s) in pairs
  have hsum_all := Finset.sum_le_sum hpointwise
  rw [Finset.sum_add_distrib, Finset.sum_const, hpairs_card, smul_eq_mul, ← Finset.mul_sum] at hsum_all
  -- Compute first moment sum: sum_{t,s} sum_{j in S} c(t,s,j) = (p - 1) * N * S.card * L
  have hfirst :
      (∑ ts ∈ pairs, ∑ j ∈ S,
        (A.filter (fun a : ℤ => (ts.1 * (a : ZMod p) + ts.2).val ∈ I j)).card) =
        (p - 1) * N * S.card * L := by
    have h1 : ∀ ts ∈ pairs,
        (∑ j ∈ S, (A.filter (fun a : ℤ => (ts.1 * (a : ZMod p) + ts.2).val ∈ I j)).card) =
          ∑ a ∈ A, ∑ j ∈ S, if (ts.1 * (a : ZMod p) + ts.2).val ∈ I j then (1 : ℕ) else 0 := by
      intro ts _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ A,
        (∑ ts ∈ pairs, ∑ j ∈ S, if (ts.1 * (a : ZMod p) + ts.2).val ∈ I j then (1 : ℕ) else 0) =
          (p - 1) * S.card * L := by
      intro a _
      rw [Finset.sum_comm]
      have hinner_j : ∀ j ∈ S,
          (∑ ts ∈ pairs, if (ts.1 * (a : ZMod p) + ts.2).val ∈ I j then (1 : ℕ) else 0) =
            (p - 1) * L := by
        intro j hj
        rw [Finset.sum_product]
        have hinner_t : ∀ t ∈ units,
            (∑ s : ZMod p, if (t * (a : ZMod p) + s).val ∈ I j then (1 : ℕ) else 0) = L := by
          intro t _
          let f : ℕ → ZMod p := fun x => (x : ZMod p) - t * (a : ZMod p)
          have hf_inj : Set.InjOn f (I j : Set ℕ) := by
            intro x hx y hy hxy
            dsimp [f] at hxy
            have hxy' : (x : ZMod p) = (y : ZMod p) := sub_left_inj.mp hxy
            have h1 := congrArg ZMod.val hxy'
            simp only [ZMod.val_natCast] at h1
            have hxp : x < p := by have := hI_lt j hj x hx; omega
            have hyp : y < p := by have := hI_lt j hj y hy; omega
            rw [Nat.mod_eq_of_lt hxp, Nat.mod_eq_of_lt hyp] at h1
            exact h1
          have hfilt : (Finset.univ.filter (fun s : ZMod p => (t * (a : ZMod p) + s).val ∈ I j)) =
              (I j).image f := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hs
              refine ⟨(t * (a : ZMod p) + s).val, hs, ?_⟩
              dsimp [f]
              rw [ZMod.natCast_zmod_val]
              ring
            · rintro ⟨x, hx, rfl⟩
              dsimp [f]
              have hxp : x < p := by have := hI_lt j hj x hx; omega
              have hsimp : t * (a : ZMod p) + ((x : ZMod p) - t * (a : ZMod p)) = (x : ZMod p) := by ring
              rw [hsimp, ZMod.val_natCast, Nat.mod_eq_of_lt hxp]
              exact hx
          rw [← Finset.card_filter, hfilt, Finset.card_image_of_injOn hf_inj, hI_card j]
        rw [Finset.sum_congr rfl hinner_t, Finset.sum_const, hunits_card, smul_eq_mul]
      rw [Finset.sum_congr rfl hinner_j, Finset.sum_const, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hAcard, smul_eq_mul]
    ring
  -- Compute second moment sum: sum_{t,s} sum_{j in S} c*(c-1) = N * (N - 1) * S.card * L * (L - 1)
  have hsecond :
      (∑ ts ∈ pairs, ∑ j ∈ S,
        (A.filter (fun a : ℤ => (ts.1 * (a : ZMod p) + ts.2).val ∈ I j)).card *
          ((A.filter (fun a : ℤ => (ts.1 * (a : ZMod p) + ts.2).val ∈ I j)).card - 1)) =
        N * (N - 1) * S.card * L * (L - 1) := by
    let offDiagA : Finset (ℤ × ℤ) := A.offDiag
    have hoffA_card : offDiagA.card = N * (N - 1) := by
      dsimp [offDiagA]
      rw [Finset.offDiag_card, hAcard]
      cases N with
      | zero => simp
      | succ k => simp [Nat.mul_succ, Nat.succ_mul]
    have hrewrite : ∀ ts ∈ pairs,
        (∑ j ∈ S,
          (A.filter (fun a : ℤ => (ts.1 * (a : ZMod p) + ts.2).val ∈ I j)).card *
            ((A.filter (fun a : ℤ => (ts.1 * (a : ZMod p) + ts.2).val ∈ I j)).card - 1)) =
          ∑ ab ∈ offDiagA, ∑ j ∈ S,
            if (ts.1 * (ab.1 : ZMod p) + ts.2).val ∈ I j ∧
               (ts.1 * (ab.2 : ZMod p) + ts.2).val ∈ I j then (1 : ℕ) else 0 := by
      intro ts _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      let F := A.filter (fun a : ℤ => (ts.1 * (a : ZMod p) + ts.2).val ∈ I j)
      have hcard_off : F.offDiag.card = F.card * (F.card - 1) := by
        rw [Finset.offDiag_card]
        cases F.card with
        | zero => simp
        | succ k => simp [Nat.mul_succ, Nat.succ_mul]
      rw [← hcard_off, ← Finset.card_filter]
      congr 1
      ext ab
      simp only [Finset.mem_offDiag, Finset.mem_filter, F, offDiagA]
      tauto
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    have hinner : ∀ ab ∈ offDiagA,
        (∑ ts ∈ pairs, ∑ j ∈ S,
          if (ts.1 * (ab.1 : ZMod p) + ts.2).val ∈ I j ∧
             (ts.1 * (ab.2 : ZMod p) + ts.2).val ∈ I j then (1 : ℕ) else 0) =
          S.card * L * (L - 1) := by
      intro ab hab
      have haA : ab.1 ∈ A := (Finset.mem_offDiag.mp hab).1
      have hbA : ab.2 ∈ A := (Finset.mem_offDiag.mp hab).2.1
      have hab_ne : ab.1 ≠ ab.2 := (Finset.mem_offDiag.mp hab).2.2
      have hdiff_ne : ((ab.1 : ZMod p) - (ab.2 : ZMod p)) ≠ 0 := by
        intro h0
        exact hab_ne (hA_inj haA hbA (sub_eq_zero.mp h0))
      rw [Finset.sum_comm]
      have hinner_j : ∀ j ∈ S,
          (∑ ts ∈ pairs,
            if (ts.1 * (ab.1 : ZMod p) + ts.2).val ∈ I j ∧
               (ts.1 * (ab.2 : ZMod p) + ts.2).val ∈ I j then (1 : ℕ) else 0) =
            L * (L - 1) := by
        intro j hj
        let offI : Finset (ℕ × ℕ) := (I j).offDiag
        have hoffI_card : offI.card = L * (L - 1) := by
          dsimp [offI]
          rw [Finset.offDiag_card, hI_card j]
          cases L with
          | zero => simp
          | succ k => simp [Nat.mul_succ, Nat.succ_mul]
        let phi : ℕ × ℕ → ZMod p × ZMod p := fun xy =>
          let t : ZMod p := ((xy.1 : ZMod p) - (xy.2 : ZMod p)) * ((ab.1 : ZMod p) - (ab.2 : ZMod p))⁻¹
          (t, (xy.1 : ZMod p) - t * (ab.1 : ZMod p))
        have hphi_inj : Set.InjOn phi (offI : Set (ℕ × ℕ)) := by
          intro xy1 hxy1 xy2 hxy2 heq
          have hx1I := (Finset.mem_offDiag.mp hxy1).1
          have hy1I := (Finset.mem_offDiag.mp hxy1).2.1
          have hx2I := (Finset.mem_offDiag.mp hxy2).1
          have hy2I := (Finset.mem_offDiag.mp hxy2).2.1
          have ht_eq := congrArg Prod.fst heq
          have hs_eq := congrArg Prod.snd heq
          dsimp [phi] at ht_eq hs_eq
          have hx_mod : (xy1.1 : ZMod p) = (xy2.1 : ZMod p) := by
            rw [ht_eq] at hs_eq
            exact sub_left_inj.mp hs_eq
          have hxy_sub : (xy1.1 : ZMod p) - (xy1.2 : ZMod p) = (xy2.1 : ZMod p) - (xy2.2 : ZMod p) := by
            have h1 := congrArg (fun u => u * ((ab.1 : ZMod p) - (ab.2 : ZMod p))) ht_eq
            simpa [mul_assoc, inv_mul_cancel₀ hdiff_ne] using h1
          have hy_mod : (xy1.2 : ZMod p) = (xy2.2 : ZMod p) := by
            rw [hx_mod] at hxy_sub
            exact sub_right_inj.mp hxy_sub
          have hx_eq : xy1.1 = xy2.1 := by
            have h1 := congrArg ZMod.val hx_mod
            simp only [ZMod.val_natCast] at h1
            have hp1 : xy1.1 < p := by have := hI_lt j hj xy1.1 hx1I; omega
            have hp2 : xy2.1 < p := by have := hI_lt j hj xy2.1 hx2I; omega
            rw [Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2] at h1
            exact h1
          have hy_eq : xy1.2 = xy2.2 := by
            have h1 := congrArg ZMod.val hy_mod
            simp only [ZMod.val_natCast] at h1
            have hp1 : xy1.2 < p := by have := hI_lt j hj xy1.2 hy1I; omega
            have hp2 : xy2.2 < p := by have := hI_lt j hj xy2.2 hy2I; omega
            rw [Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hp2] at h1
            exact h1
          exact Prod.ext hx_eq hy_eq
        have hfilt_eq :
            pairs.filter (fun ts => (ts.1 * (ab.1 : ZMod p) + ts.2).val ∈ I j ∧
              (ts.1 * (ab.2 : ZMod p) + ts.2).val ∈ I j) = offI.image phi := by
          ext ts
          simp only [Finset.mem_filter, Finset.mem_image, offI]
          constructor
          · rintro ⟨hts_mem, h1, h2⟩
            have ht0 : ts.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hts_mem).1).2
            let x := (ts.1 * (ab.1 : ZMod p) + ts.2).val
            let y := (ts.1 * (ab.2 : ZMod p) + ts.2).val
            have hxy_ne : x ≠ y := by
              intro hxy
              have hval : (x : ZMod p) = (y : ZMod p) := by rw [hxy]
              rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hval
              have hmul : ts.1 * ((ab.1 : ZMod p) - (ab.2 : ZMod p)) = 0 := by
                linear_combination hval
              exact (mul_ne_zero ht0 hdiff_ne) hmul
            refine ⟨(x, y), Finset.mem_offDiag.mpr ⟨h1, h2, hxy_ne⟩, ?_⟩
            dsimp [phi]
            have hx' : (x : ZMod p) = ts.1 * (ab.1 : ZMod p) + ts.2 := ZMod.natCast_zmod_val _
            have hy' : (y : ZMod p) = ts.1 * (ab.2 : ZMod p) + ts.2 := ZMod.natCast_zmod_val _
            have ht_rec : ((x : ZMod p) - (y : ZMod p)) * ((ab.1 : ZMod p) - (ab.2 : ZMod p))⁻¹ = ts.1 := by
              rw [hx', hy']
              have hsub : ts.1 * (ab.1 : ZMod p) + ts.2 - (ts.1 * (ab.2 : ZMod p) + ts.2) =
                  ts.1 * ((ab.1 : ZMod p) - (ab.2 : ZMod p)) := by ring
              rw [hsub, mul_assoc, mul_inv_cancel₀ hdiff_ne, mul_one]
            refine Prod.ext ht_rec ?_
            rw [ht_rec, hx']
            ring
          · rintro ⟨xy, hxy, rfl⟩
            have hxI := (Finset.mem_offDiag.mp hxy).1
            have hyI := (Finset.mem_offDiag.mp hxy).2.1
            have hxy_ne := (Finset.mem_offDiag.mp hxy).2.2
            have hxp : xy.1 < p := by have := hI_lt j hj xy.1 hxI; omega
            have hyp : xy.2 < p := by have := hI_lt j hj xy.2 hyI; omega
            have hxy_mod_ne : (xy.1 : ZMod p) - (xy.2 : ZMod p) ≠ 0 := by
              intro h0
              have h1 := congrArg ZMod.val (sub_eq_zero.mp h0)
              simp only [ZMod.val_natCast] at h1
              rw [Nat.mod_eq_of_lt hxp, Nat.mod_eq_of_lt hyp] at h1
              exact hxy_ne h1
            have ht_ne : (phi xy).1 ≠ 0 :=
              mul_ne_zero hxy_mod_ne (inv_ne_zero hdiff_ne)
            have hval1 : (phi xy).1 * (ab.1 : ZMod p) + (phi xy).2 = (xy.1 : ZMod p) := by
              dsimp [phi]
              ring
            have hval2 : (phi xy).1 * (ab.2 : ZMod p) + (phi xy).2 = (xy.2 : ZMod p) := by
              dsimp [phi]
              have h1 : (phi xy).1 * (ab.2 : ZMod p) + ((xy.1 : ZMod p) - (phi xy).1 * (ab.1 : ZMod p)) =
                  (xy.1 : ZMod p) - (phi xy).1 * ((ab.1 : ZMod p) - (ab.2 : ZMod p)) := by ring
              dsimp [phi] at h1 ⊢
              rw [h1, mul_assoc, inv_mul_cancel₀ hdiff_ne, mul_one]
              ring
            refine ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ne⟩, Finset.mem_univ _⟩, ?_, ?_⟩
            · rw [hval1, ZMod.val_natCast, Nat.mod_eq_of_lt hxp]
              exact hxI
            · rw [hval2, ZMod.val_natCast, Nat.mod_eq_of_lt hyp]
              exact hyI
        rw [← Finset.card_filter, hfilt_eq, Finset.card_image_of_injOn hphi_inj, hoffI_card]
      rw [Finset.sum_congr rfl hinner_j, Finset.sum_const, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hoffA_card, smul_eq_mul]
    ring
  rw [hfirst, hsecond] at hsum_all
  exact kss_arith hN1 hL_pos hp_gt1 h4NL_le hp_lt_4NL hp_big hsum_all

/-- Cauchy-Schwarz 3-AP-to-additive-energy inequality: 4 * E3(A)^2 <= |A| * E(A). -/
lemma four_mul_threeAP_sq_le_card_mul_energy (A : Finset ℤ) :
    4 * (((A ×ˢ A) ×ˢ A).filter
      (fun x => x.1.1 < x.1.2 ∧ x.1.2 < x.2 ∧ x.1.1 + x.2 = 2 * x.1.2)).card ^ 2 ≤
      A.card * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2)).card := by
  let E3 := ((A ×ˢ A) ×ˢ A).filter
    (fun x => x.1.1 < x.1.2 ∧ x.1.2 < x.2 ∧ x.1.1 + x.2 = 2 * x.1.2)
  let T := ((A ×ˢ A) ×ˢ A).filter (fun x => x.1.1 + x.2 = 2 * x.1.2)
  let swap : (ℤ × ℤ) × ℤ → (ℤ × ℤ) × ℤ := fun x => ((x.2, x.1.2), x.1.1)
  have hswap_inj : Function.Injective swap := by
    rintro ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩ h
    dsimp [swap] at h
    injection h with h1 h2
    injection h1 with h11 h12
    subst h11; subst h12; subst h2; rfl
  have hE3_sub : E3 ⊆ T := by
    intro x hx
    simp only [E3, T, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.2.2⟩
  have hswap_sub : E3.image swap ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨⟨a, b⟩, c⟩, hx, rfl⟩
    simp only [E3, Finset.mem_filter, Finset.mem_product] at hx
    simp only [T, swap, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨⟨hx.1.2, hx.1.1.2⟩, hx.1.1.1⟩, ?_⟩
    omega
  have hdisj : Disjoint E3 (E3.image swap) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨⟨⟨a, b⟩, c⟩, hy, rfl⟩
    simp only [E3, swap, Finset.mem_filter] at hx1 hy
    omega
  have h2E3_le_T : 2 * E3.card ≤ T.card := by
    have h1 : (E3 ∪ E3.image swap).card ≤ T.card :=
      Finset.card_le_card (Finset.union_subset hE3_sub hswap_sub)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective E3 hswap_inj] at h1
    omega
  -- Express T.card as sum_{b in A} f b where f b = #{(a, c) in A^2 : a + c = 2*b}
  let f : ℤ → ℕ := fun b => ((A ×ˢ A).filter (fun p => p.1 + p.2 = 2 * b)).card
  have hT_eq : T.card = ∑ b ∈ A, f b := by
    have hpart : T.card = ∑ b ∈ A, (T.filter (fun x => x.1.2 = b)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_product]
        constructor
        · intro hx
          exact ⟨x.1.2, hx.1.1.2, hx, rfl⟩
        · rintro ⟨b, _, hx, _⟩
          exact hx
      · intro b1 _ b2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    rw [hpart]
    refine Finset.sum_congr rfl fun b hb => ?_
    dsimp [f]
    refine Finset.card_bij (fun x _ => (x.1.1, x.2)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, T, Finset.mem_product] at hx ⊢
      refine ⟨⟨hx.1.1.1.1, hx.1.1.2⟩, ?_⟩
      rw [← hx.2]
      exact hx.1.2
    · intro x1 hx1 x2 hx2 h
      have hb1 : x1.1.2 = b := (Finset.mem_filter.mp hx1).2
      have hb2 : x2.1.2 = b := (Finset.mem_filter.mp hx2).2
      rcases x1 with ⟨⟨a1, b1⟩, c1⟩
      rcases x2 with ⟨⟨a2, b2⟩, c2⟩
      dsimp at hb1 hb2 h
      injection h with ha hc
      subst ha; subst hc; subst hb1; subst hb2; rfl
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨((p.1, b), p.2), ?_, rfl⟩
      simp only [Finset.mem_filter, T, Finset.mem_product]
      exact ⟨⟨⟨⟨hp.1.1, hb⟩, hp.1.2⟩, hp.2⟩, trivial⟩
  -- Bound sum_{b in A} (f b)^2 <= E(A)
  let E := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2)
  have hsum_sq_le : ∑ b ∈ A, (f b) ^ 2 ≤ E.card := by
    let B : ℤ → Finset ((ℤ × ℤ) × (ℤ × ℤ)) := fun b =>
      ((A ×ˢ A).filter (fun p => p.1 + p.2 = 2 * b)) ×ˢ
        ((A ×ˢ A).filter (fun p => p.1 + p.2 = 2 * b))
    have hB_card : ∀ b ∈ A, (B b).card = (f b) ^ 2 := by
      intro b _
      dsimp [B, f]
      rw [Finset.card_product, sq]
    have hB_disj : Set.PairwiseDisjoint (A : Set ℤ) B := by
      intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [B, Finset.mem_product, Finset.mem_filter] at hx1 hx2
      omega
    have hB_sub : A.biUnion B ⊆ E := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨b, _, hxb⟩
      simp only [B, Finset.mem_product, Finset.mem_filter] at hxb
      simp only [E, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hxb.1.1, hxb.2.1⟩, hxb.1.2.trans hxb.2.2.symm⟩
    calc
      ∑ b ∈ A, (f b) ^ 2 = ∑ b ∈ A, (B b).card := (Finset.sum_congr rfl hB_card).symm
      _ = (A.biUnion B).card := (Finset.card_biUnion hB_disj).symm
      _ ≤ E.card := Finset.card_le_card hB_sub
  -- Apply Cauchy-Schwarz: (sum_{b in A} f b)^2 <= A.card * sum_{b in A} (f b)^2
  have hcsZ : ((∑ b ∈ A, (f b : ℤ)) ^ 2) ≤ (A.card : ℤ) * ∑ b ∈ A, (f b : ℤ) ^ 2 := by
    have h0 : (0 : ℤ) ≤ ∑ x ∈ A, ∑ y ∈ A, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ x ∈ A, ∑ y ∈ A, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        2 * ((A.card : ℤ) * ∑ b ∈ A, (f b : ℤ) ^ 2 - (∑ b ∈ A, (f b : ℤ)) ^ 2) := by
      have h1 : ∀ x ∈ A, ∑ y ∈ A, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
          (A.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (∑ y ∈ A, (f y : ℤ)) +
            ∑ y ∈ A, (f y : ℤ) ^ 2 := by
        intro x _
        have hsq : ∀ y ∈ A, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
            (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ) + (f y : ℤ) ^ 2 := fun y _ => by ring
        rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have hcs : (∑ b ∈ A, f b) ^ 2 ≤ A.card * ∑ b ∈ A, (f b) ^ 2 := by
    exact_mod_cast hcsZ
  have hsq : 4 * E3.card ^ 2 ≤ T.card ^ 2 := by nlinarith
  rw [hT_eq] at hsq
  calc
    4 * E3.card ^ 2 ≤ (∑ b ∈ A, f b) ^ 2 := hsq
    _ ≤ A.card * ∑ b ∈ A, (f b) ^ 2 := hcs
    _ ≤ A.card * E.card := Nat.mul_le_mul_left A.card hsum_sq_le

lemma choose_three_mul (N m : ℕ) (h3 : 3 ≤ m) (hm : m ≤ N) :
    N * (N - 1) * (N - 2) * Nat.choose (N - 3) (m - 3) =
      m * (m - 1) * (m - 2) * Nat.choose N m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hN1 : d + (k + 3) - 1 = d + (k + 2) := by omega
  have hN2 : d + (k + 3) - 2 = d + (k + 1) := by omega
  have hN3 : d + (k + 3) - 3 = d + k := by omega
  have hm1 : k + 3 - 1 = k + 2 := by omega
  have hm2 : k + 3 - 2 = k + 1 := by omega
  have hm3 : k + 3 - 3 = k := by omega
  rw [hN1, hN2, hN3, hm1, hm2, hm3]
  have s1 := Nat.add_one_mul_choose_eq (d + k) k
  have s2 := Nat.add_one_mul_choose_eq (d + (k + 1)) (k + 1)
  have s3 := Nat.add_one_mul_choose_eq (d + (k + 2)) (k + 2)
  have eq1 : d + k + 1 = d + (k + 1) := by omega
  have eq2 : d + (k + 1) + 1 = d + (k + 2) := by omega
  have eq3 : d + (k + 2) + 1 = d + (k + 3) := by omega
  rw [eq1] at s1
  rw [eq2] at s2
  rw [eq3] at s3
  calc
    (d + (k + 3)) * (d + (k + 2)) * (d + (k + 1)) * (d + k).choose k
        = (d + (k + 3)) * (d + (k + 2)) * ((d + (k + 1)) * (d + k).choose k) := by ring
    _ = (d + (k + 3)) * (d + (k + 2)) * ((d + (k + 1)).choose (k + 1) * (k + 1)) := by rw [s1]
    _ = (d + (k + 3)) * ((d + (k + 2)) * (d + (k + 1)).choose (k + 1)) * (k + 1) := by ring
    _ = (d + (k + 3)) * ((d + (k + 2)).choose (k + 2) * (k + 2)) * (k + 1) := by rw [s2]
    _ = ((d + (k + 3)) * (d + (k + 2)).choose (k + 2)) * ((k + 2) * (k + 1)) := by ring
    _ = ((d + (k + 3)).choose (k + 3) * (k + 3)) * ((k + 2) * (k + 1)) := by rw [s3]
    _ = (k + 3) * (k + 2) * (k + 1) * (d + (k + 3)).choose (k + 3) := by ring

/-- Exact powersetCard deletion bound for 3-AP-free subsets. -/
lemma deletion_bound (A : Finset ℤ) (m : ℕ) (h3 : 3 ≤ m) (hm : m ≤ A.card) :
    m * (A.card * (A.card - 1) * (A.card - 2)) ≤
      A.card * (A.card - 1) * (A.card - 2) * addRothNumber A +
        m * (m - 1) * (m - 2) *
          (((A ×ˢ A) ×ˢ A).filter
            (fun x => x.1.1 < x.1.2 ∧ x.1.2 < x.2 ∧ x.1.1 + x.2 = 2 * x.1.2)).card := by
  let bad : Finset ℤ → Finset ((ℤ × ℤ) × ℤ) := fun S =>
    ((S ×ˢ S) ×ˢ S).filter (fun x => x.1.1 < x.1.2 ∧ x.1.2 < x.2 ∧ x.1.1 + x.2 = 2 * x.1.2)
  -- For each m-subset S of A, deleting middle elements of all 3-APs leaves a 3-AP-free set
  have hperS : ∀ S ∈ A.powersetCard m, m ≤ addRothNumber A + (bad S).card := by
    intro S hS
    have hSA : S ⊆ A := (Finset.mem_powersetCard.mp hS).1
    have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
    let del : Finset ℤ := (bad S).image (fun x => x.1.2)
    let T : Finset ℤ := S \ del
    have hTA : T ⊆ A := Finset.Subset.trans Finset.sdiff_subset hSA
    have hTap : ThreeAPFree (T : Set ℤ) := by
      intro a ha b hb c hc habc
      by_contra hne
      have haS : a ∈ S := (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).1
      have hbS : b ∈ S := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)).1
      have hcS : c ∈ S := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hc)).1
      have hb_ndel : b ∉ del := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hbc : b < c := by omega
        have hmem : ((a, b), c) ∈ bad S := by
          simp only [bad, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨⟨haS, hbS⟩, hcS⟩, hlt, hbc, by omega⟩
        exact hb_ndel (Finset.mem_image_of_mem (fun x : (ℤ × ℤ) × ℤ => x.1.2) hmem)
      · have hcb : c < b := by omega
        have hmem : ((c, b), a) ∈ bad S := by
          simp only [bad, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨⟨hcS, hbS⟩, haS⟩, hcb, hgt, by omega⟩
        exact hb_ndel (Finset.mem_image_of_mem (fun x : (ℤ × ℤ) × ℤ => x.1.2) hmem)
    have hTle : T.card ≤ addRothNumber A := ThreeAPFree.le_addRothNumber hTap hTA
    have hcard_le : S.card ≤ T.card + del.card := Finset.card_le_card_sdiff_add_card
    have hdel_le : del.card ≤ (bad S).card := Finset.card_image_le
    omega
  -- Sum over all S in A.powersetCard m
  have hsum := Finset.sum_le_sum hperS
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_powersetCard, smul_eq_mul, smul_eq_mul] at hsum
  -- Double count sum_{S in powersetCard m A} (bad S).card
  have hdouble :
      ∑ S ∈ A.powersetCard m, (bad S).card =
        (bad A).card * Nat.choose (A.card - 3) (m - 3) := by
    have hrewrite : ∀ S ∈ A.powersetCard m,
        (bad S).card = ∑ x ∈ bad A, if x.1.1 ∈ S ∧ x.1.2 ∈ S ∧ x.2 ∈ S then (1 : ℕ) else 0 := by
      intro S hS
      have hSA : S ⊆ A := (Finset.mem_powersetCard.mp hS).1
      rw [← Finset.card_filter]
      congr 1
      ext x
      simp only [bad, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, hcond⟩
        exact ⟨⟨⟨⟨hSA h1, hSA h2⟩, hSA h3⟩, hcond⟩, h1, h2, h3⟩
      · rintro ⟨⟨_, hcond⟩, h1, h2, h3⟩
        exact ⟨⟨⟨h1, h2⟩, h3⟩, hcond⟩
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
    have hinner : ∀ x ∈ bad A,
        (∑ S ∈ A.powersetCard m, if x.1.1 ∈ S ∧ x.1.2 ∈ S ∧ x.2 ∈ S then (1 : ℕ) else 0) =
          Nat.choose (A.card - 3) (m - 3) := by
      intro x hx
      simp only [bad, Finset.mem_filter, Finset.mem_product] at hx
      let t : Finset ℤ := {x.1.1, x.1.2, x.2}
      have ht_sub : t ⊆ A := by
        intro u hu
        simp only [t, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact hx.1.1.1
        · exact hx.1.1.2
        · exact hx.1.2
      have ht_card : t.card = 3 := by
        have h12 : x.1.1 ≠ x.1.2 := ne_of_lt hx.2.1
        have h13 : x.1.1 ≠ x.2 := ne_of_lt (lt_trans hx.2.1 hx.2.2.1)
        have h23 : x.1.2 ≠ x.2 := ne_of_lt hx.2.2.1
        simp [t, h12, h13, h23]
      rw [← Finset.card_filter]
      have hbij :
          ((A.powersetCard m).filter (fun S => x.1.1 ∈ S ∧ x.1.2 ∈ S ∧ x.2 ∈ S)).card =
            ((A \ t).powersetCard (m - 3)).card := by
        refine Finset.card_bij (fun S _ => S \ t) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSp, h1, h2, h3⟩
          rcases Finset.mem_powersetCard.mp hSp with ⟨hSA, hScard⟩
          have htS : t ⊆ S := by
            intro u hu
            simp only [t, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hSA subset_rfl, ?_⟩
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr htS, hScard, ht_card]
        · intro S1 hS1 S2 hS2 heq
          have htS1 : t ⊆ S1 := by
            rcases (Finset.mem_filter.mp hS1).2 with ⟨h1, h2, h3⟩
            intro u hu
            simp only [t, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          have htS2 : t ⊆ S2 := by
            rcases (Finset.mem_filter.mp hS2).2 with ⟨h1, h2, h3⟩
            intro u hu
            simp only [t, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          calc
            S1 = S1 \ t ∪ t := (Finset.sdiff_union_of_subset htS1).symm
            _ = S2 \ t ∪ t := by rw [heq]
            _ = S2 := Finset.sdiff_union_of_subset htS2
        · intro U hU
          rcases Finset.mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
          have hdisj : Disjoint U t := Finset.disjoint_of_subset_left hUsub disjoint_sdiff_self_left
          refine ⟨U ∪ t, ?_, Finset.union_sdiff_cancel_right hdisj⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
          · exact Finset.union_subset (Finset.Subset.trans hUsub Finset.sdiff_subset) ht_sub
          · rw [Finset.card_union_of_disjoint hdisj, hUcard, ht_card]
            omega
          · exact Finset.mem_union_right U (by simp [t])
          · exact Finset.mem_union_right U (by simp [t])
          · exact Finset.mem_union_right U (by simp [t])
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr ht_sub, ht_card]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  rw [hdouble] at hsum
  have hmul := Nat.mul_le_mul_left (A.card * (A.card - 1) * (A.card - 2)) hsum
  rw [mul_add] at hmul
  have hterm : A.card * (A.card - 1) * (A.card - 2) *
      ((bad A).card * Nat.choose (A.card - 3) (m - 3)) =
      Nat.choose A.card m * (m * (m - 1) * (m - 2) * (bad A).card) := by
    have hch := choose_three_mul A.card m h3 hm
    calc
      A.card * (A.card - 1) * (A.card - 2) * ((bad A).card * Nat.choose (A.card - 3) (m - 3))
          = (A.card * (A.card - 1) * (A.card - 2) * Nat.choose (A.card - 3) (m - 3)) * (bad A).card := by ring
      _ = (m * (m - 1) * (m - 2) * Nat.choose A.card m) * (bad A).card := by rw [hch]
      _ = Nat.choose A.card m * (m * (m - 1) * (m - 2) * (bad A).card) := by ring
  rw [hterm] at hmul
  have hch_pos : 0 < Nat.choose A.card m := Nat.choose_pos hm
  have hfact : Nat.choose A.card m * (m * (A.card * (A.card - 1) * (A.card - 2))) ≤
      Nat.choose A.card m *
        (A.card * (A.card - 1) * (A.card - 2) * addRothNumber A +
          m * (m - 1) * (m - 2) * (bad A).card) := by
    linarith
  exact Nat.le_of_mul_le_mul_left hfact hch_pos

lemma addRothNumber_ge_R3_of_few_threeAPs {N : ℕ} (hN3 : 3 ≤ N) (h2R : 2 * R3 N ≤ N)
    {A : Finset ℤ} (hA : A.card = N)
    (hE3 : 8 * (R3 N) ^ 2 *
      (((A ×ˢ A) ×ˢ A).filter
        (fun x => x.1.1 < x.1.2 ∧ x.1.2 < x.2 ∧ x.1.1 + x.2 = 2 * x.1.2)).card ≤
      N * (N - 1) * (N - 2)) :
    R3 N ≤ addRothNumber A := by
  have hR2 : 2 ≤ R3 N := R3_two_le (by omega)
  have hm3 : 3 ≤ 2 * R3 N := by omega
  have hdel := deletion_bound A (2 * R3 N) hm3 (by omega)
  rw [hA] at hdel
  have hcube : 2 * R3 N * (2 * R3 N - 1) * (2 * R3 N - 2) ≤ 8 * (R3 N) ^ 3 := by
    have h1 : 2 * R3 N - 1 ≤ 2 * R3 N := Nat.sub_le _ _
    have h2 : 2 * R3 N - 2 ≤ 2 * R3 N := Nat.sub_le _ _
    have h3 : 2 * R3 N * (2 * R3 N - 1) * (2 * R3 N - 2) ≤
        2 * R3 N * (2 * R3 N) * (2 * R3 N) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    calc
      2 * R3 N * (2 * R3 N - 1) * (2 * R3 N - 2) ≤ 2 * R3 N * (2 * R3 N) * (2 * R3 N) := h3
      _ = 8 * (R3 N) ^ 3 := by ring
  let E3 := (((A ×ˢ A) ×ˢ A).filter
    (fun x => x.1.1 < x.1.2 ∧ x.1.2 < x.2 ∧ x.1.1 + x.2 = 2 * x.1.2)).card
  have hterm : 2 * R3 N * (2 * R3 N - 1) * (2 * R3 N - 2) * E3 ≤
      R3 N * (N * (N - 1) * (N - 2)) := by
    calc
      2 * R3 N * (2 * R3 N - 1) * (2 * R3 N - 2) * E3 ≤ 8 * (R3 N) ^ 3 * E3 :=
        Nat.mul_le_mul_right E3 hcube
      _ = R3 N * (8 * (R3 N) ^ 2 * E3) := by ring
      _ ≤ R3 N * (N * (N - 1) * (N - 2)) := Nat.mul_le_mul_left (R3 N) hE3
  have hNprod_pos : 0 < N * (N - 1) * (N - 2) := by
    have h1 : 0 < N := by omega
    have h2 : 0 < N - 1 := by omega
    have h3 : 0 < N - 2 := by omega
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have hcomb : (N * (N - 1) * (N - 2)) * R3 N ≤
      (N * (N - 1) * (N - 2)) * addRothNumber A := by
    linarith
  exact Nat.le_of_mul_le_mul_left hcomb hNprod_pos

theorem main : H1 → H2 → type_of% @OMA.S_erdos_201.main := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := min ((ε / 2) / (1 + ε / 2)) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (div_pos (by linarith) (by linarith)) (by norm_num)
  have hε'_lt1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h1mε'_pos : 0 < 1 - ε' := by linarith
  have hinv_le : (1 - ε')⁻¹ ≤ 1 + ε / 2 := by
    have hε'_le : ε' ≤ (ε / 2) / (1 + ε / 2) := min_le_left _ _
    have h1pe : 0 < 1 + ε / 2 := by linarith
    have hmul : ε' * (1 + ε / 2) ≤ ε / 2 := (le_div_iff₀ h1pe).mp hε'_le
    have h1 : 1 ≤ (1 - ε') * (1 + ε / 2) := by linarith
    exact (inv_le_iff_one_le_mul₀' h1mε'_pos).mpr h1
  obtain ⟨δ, hδ, N2, hN2⟩ := h2 ε' hε'_pos
  obtain ⟨N1, hN1⟩ := h1 ε' hε'_pos (4 * δ ^ 2) (by positivity)
  obtain ⟨N3, hN3_ge3, hN3⟩ := R3_eventually_two_mul_le
  refine ⟨max (max N1 N2) N3, fun N hN => ?_⟩
  have hN_N1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_N2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_N3 : N3 ≤ N := le_trans (le_max_right _ _) hN
  have hN3_le : 3 ≤ N := le_trans hN3_ge3 hN_N3
  have h2R : 2 * R3 N ≤ N := hN3 N hN_N3
  obtain ⟨A, hAcard, hAG⟩ := exists_attaining_G3 N
  have hG_ge : (1 - ε') * (R3 N : ℝ) ≤ (G3 N : ℝ) := by
    rw [← hAG]
    let E3 := (((A ×ˢ A) ×ˢ A).filter
      (fun x => x.1.1 < x.1.2 ∧ x.1.2 < x.2 ∧ x.1.1 + x.2 = 2 * x.1.2)).card
    by_cases hsparse : 8 * (R3 N) ^ 2 * E3 ≤ N * (N - 1) * (N - 2)
    · have hle : R3 N ≤ addRothNumber A :=
        addRothNumber_ge_R3_of_few_threeAPs hN3_le h2R hAcard hsparse
      have hleR : (R3 N : ℝ) ≤ (addRothNumber A : ℝ) := by exact_mod_cast hle
      have hRnn : (0 : ℝ) ≤ (R3 N : ℝ) := Nat.cast_nonneg _
      nlinarith
    · push Not at hsparse
      by_cases hmid : (E3 : ℝ) < δ * (N : ℝ) ^ 2
      · exact hN2 N hN_N2 A hAcard hsparse hmid
      · push Not at hmid
        have hcs := four_mul_threeAP_sq_le_card_mul_energy A
        rw [hAcard] at hcs
        have hcsR : 4 * (E3 : ℝ) ^ 2 ≤
            (N : ℝ) * ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
              (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2)).card : ℝ) := by
          exact_mod_cast hcs
        have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hE_ge : (4 * δ ^ 2) * (N : ℝ) ^ 3 ≤
            ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
              (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2)).card : ℝ) := by
          have h1 : (δ * (N : ℝ) ^ 2) ^ 2 ≤ (E3 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hmid 2
          have h2 : (N : ℝ) * ((4 * δ ^ 2) * (N : ℝ) ^ 3) ≤
              (N : ℝ) * ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
                (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2)).card : ℝ) := by
            linarith
          exact le_of_mul_le_mul_left h2 hNposR
        exact hN1 N hN_N1 A hAcard hE_ge
  have hG_pos : (0 : ℝ) < (G3 N : ℝ) := by
    exact_mod_cast (show 0 < G3 N from G3_pos (by omega))
  have hG_le : (G3 N : ℝ) ≤ (R3 N : ℝ) := by exact_mod_cast G3_le_R3 N
  have hlo : 1 ≤ (R3 N : ℝ) / (G3 N : ℝ) := (one_le_div hG_pos).mpr hG_le
  have hhi : (R3 N : ℝ) / (G3 N : ℝ) ≤ 1 + ε / 2 := by
    have h1 : (R3 N : ℝ) / (G3 N : ℝ) ≤ (1 - ε')⁻¹ := by
      rw [div_le_iff₀ hG_pos, ← mul_le_mul_iff_of_pos_left h1mε'_pos]
      have h2 : (1 - ε') * ((1 - ε')⁻¹ * (G3 N : ℝ)) = (G3 N : ℝ) := by
        rw [← mul_assoc, mul_inv_cancel₀ h1mε'_pos.ne', one_mul]
      linarith
    exact le_trans h1 hinv_le
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

end OMA.R_erdos_201_R1
