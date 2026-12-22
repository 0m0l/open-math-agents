import OMAStatements.S_oeis_a233293

open OMA.S_oeis_a233293

private theorem trajectory_step {x y : ℕ} (hx : x ≠ 1) :
    InTrajectory x y ↔ y = x ∨ InTrajectory (step x) y := by
  constructor
  · rintro ⟨k, hk, hstop⟩
    cases k with
    | zero => exact Or.inl hk.symm
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      exact Or.inr ⟨k, hk, fun j hj => by
        simpa only [Function.iterate_succ_apply] using hstop (j + 1) (by omega)⟩
  · rintro (rfl | ⟨k, hk, hstop⟩)
    · exact ⟨0, rfl, fun j hj => by omega⟩
    · refine ⟨k + 1, by simpa only [Function.iterate_succ_apply], ?_⟩
      intro j hj
      cases j with
      | zero => exact hx
      | succ j =>
        rw [Function.iterate_succ_apply]
        exact hstop j (by omega)

private theorem max_step {x m : ℕ} (hx : x ≠ 1) (hxm : x ≤ m)
    (h : IsMaxOfTrajectory (step x) m) : IsMaxOfTrajectory x m := by
  refine ⟨(trajectory_step hx).2 (Or.inr h.1), ?_⟩
  intro y hy
  rcases (trajectory_step hx).1 hy with rfl | hy
  · exact hxm
  · exact h.2 y hy

private theorem trajectory_one {y : ℕ} (h : InTrajectory 1 y) : y = 1 := by
  obtain ⟨k, hk, hstop⟩ := h
  cases k with
  | zero => exact hk.symm
  | succ k => exact (hstop 0 (by omega) rfl).elim

private theorem step_double (x : ℕ) : step (2 * x) = x := by
  unfold step
  rw [if_pos (by omega)]
  omega

private theorem step_pow_succ (j y : ℕ) : step (2 ^ (j + 1) * y) = 2 ^ j * y := by
  rw [pow_succ', mul_assoc, step_double]

private theorem pow_max (k : ℕ) : IsMaxOfTrajectory (2 ^ k) (2 ^ k) := by
  refine ⟨⟨0, rfl, fun j hj => by omega⟩, ?_⟩
  intro y hy
  induction k generalizing y with
  | zero =>
    simp only [pow_zero] at hy ⊢
    exact (trajectory_one hy).le
  | succ k ih =>
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    have hstep : step (2 ^ (k + 1)) = 2 ^ k := by rw [pow_succ', step_double]
    have hne : (2 : ℕ) ^ (k + 1) ≠ 1 := by rw [pow_succ']; omega
    rcases (trajectory_step hne).1 hy with rfl | hy
    · exact le_rfl
    · rw [hstep] at hy
      exact (ih y hy).trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- The portion below the maximum of the doubling chain of an odd integer. -/
private def block (y q : ℕ) : Finset ℕ :=
  (Finset.range (q + 1)).image (fun j => 2 ^ j * y)

private theorem mem_block {x y q : ℕ} :
    x ∈ block y q ↔ ∃ j ≤ q, 2 ^ j * y = x := by
  simp [block]

private theorem anchor_mem (y q : ℕ) : y ∈ block y q :=
  mem_block.2 ⟨0, Nat.zero_le _, by simp⟩

private theorem block_card {y q : ℕ} (hy : 0 < y) : (block y q).card = q + 1 := by
  have hins : Function.Injective (fun j : ℕ => 2 ^ j * y) :=
    (strictMono_nat_of_lt_succ fun j => by
      rw [pow_succ', mul_assoc]
      have h : 0 < 2 ^ j * y := by positivity
      omega).injective
  simp [block, Finset.card_image_of_injective _ hins]

private theorem block_bounds {x y q m : ℕ} (hy : 2 ≤ y) (hm : 2 ^ q * y < m)
    (hx : x ∈ block y q) : 2 ≤ x ∧ x < m := by
  obtain ⟨j, hj, rfl⟩ := mem_block.1 hx
  have hp : 0 < (2 : ℕ) ^ j := by positivity
  exact ⟨hy.trans (by simpa using Nat.mul_le_mul_right y hp),
    (Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide) hj)).trans_lt hm⟩

private theorem odd_mem_block {x y q : ℕ} (hx : x ∈ block y q) (hodd : x % 2 = 1) :
    x = y := by
  obtain ⟨j, _, rfl⟩ := mem_block.1 hx
  cases j with
  | zero => simp
  | succ j =>
    rw [pow_succ', mul_assoc] at hodd
    omega

private theorem double_mem {x y q m : ℕ} (hm : m < 2 ^ (q + 1) * y)
    (hx : step x ∈ block y q) (he : x % 2 = 0) (hle : x ≤ m) : x ∈ block y q := by
  obtain ⟨j, hj, heq⟩ := mem_block.1 hx
  have h : x = 2 ^ (j + 1) * y := by
    rw [step, if_pos he] at heq
    rw [pow_succ', mul_assoc, heq]
    omega
  have hj' : j + 1 ≤ q := by
    by_contra! hnot
    have hpow : 2 ^ (q + 1) * y ≤ 2 ^ (j + 1) * y :=
      Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  exact mem_block.2 ⟨j + 1, hj', h.symm⟩

/-- At these doublings, the indicated exponent is the only one of its parity in the
positive range. At the root, the singleton has exponent zero. -/
private def Allowed (q j : ℕ) : Prop :=
  (q = 0 ∧ j = 0) ∨ (q = 1 ∧ j = 1) ∨
    (q = 2 ∧ j = 1) ∨ (q = 2 ∧ j = 2) ∨ (q = 3 ∧ j = 2)

private theorem Allowed.le {q j : ℕ} (h : Allowed q j) : j ≤ q := by
  unfold Allowed at h
  omega

private theorem Allowed.exponent {q j : ℕ} (h : Allowed q j) : j ≤ 2 := by
  unfold Allowed at h
  omega

private theorem odd_parent_unique {y q j x z : ℕ} (ha : Allowed q j)
    (hy : q ≠ 0 → y % 2 = 1) (hx : x % 2 = 1)
    (hz : 2 ^ j * y = 3 * z + 1) (hstep : step x ∈ block y q) : x = z := by
  rw [step, if_neg (by omega)] at hstep
  obtain ⟨i, hi, he⟩ := mem_block.1 hstep
  have hj := ha.exponent
  have hq : q ≤ 3 := by unfold Allowed at ha; omega
  have hi' : i ≤ 3 := hi.trans hq
  have hy' : q = 0 ∨ y % 2 = 1 := by by_cases h : q = 0 <;> simp_all
  interval_cases i <;> interval_cases j <;> norm_num at he hz <;>
    unfold Allowed at ha <;> omega

/-- A finite inverse tree whose only still unexamined predecessors are odd predecessors
of the current doubling chain. -/
private structure Prefix (m y q count : ℕ) (s : Finset ℕ) : Prop where
  root : m ∈ s
  even_root : m % 2 = 0
  active : block y q ⊆ s
  anchor : if q = 0 then y = m else y % 2 = 1 ∧ m % 3 = 1
  bounds : ∀ x ∈ s, 2 ≤ x ∧ x ≤ m
  forward : ∀ x ∈ s, x ≠ m → step x ∈ s
  no_entry : ∀ x ∈ s, x ≠ m → step x ∈ block y q → x ∈ block y q
  close : ∀ x, 2 ≤ x → x ≤ m → step x ∈ s →
    x ∈ s ∨ (x % 2 = 1 ∧ step x ∈ block y q)
  maxima : IsMaxOfTrajectory m m → ∀ x ∈ s, IsMaxOfTrajectory x m
  card : s.card = count

private theorem prefix_root {m : ℕ} (hm : 2 ≤ m) (he : m % 2 = 0) :
    Prefix m m 0 1 {m} := by
  have hblock : block m 0 = {m} := by ext x; simp [mem_block, eq_comm]
  refine ⟨by simp, he, by simp [hblock], by simp, ?_, ?_, ?_, ?_, ?_, by simp⟩
  · simp [hm]
  · simp
  · simp
  · intro x _ hxm hs
    rw [Finset.mem_singleton] at hs
    right
    refine ⟨?_, by simpa [hblock] using hs⟩
    by_contra! h
    have heven : x % 2 = 0 := by omega
    rw [step, if_pos heven] at hs
    omega
  · simp

private theorem Prefix.extend {m y q n j z r : ℕ} {s : Finset ℕ}
    (h : Prefix m y q n s) (ha : Allowed q j) (hr : 0 < r)
    (heq : 2 ^ j * y = 3 * z + 1) (hz : 2 ≤ z) (hoz : z % 2 = 1)
    (hl : 2 ^ r * z < m) (hu : m < 2 ^ (r + 1) * z) :
    Prefix m z r (n + (r + 1)) (s ∪ block z r) := by
  have hzm : z < m := (block_bounds hz hl (anchor_mem z r)).2
  have hsz : step z ∈ block y q := by
    rw [step, if_neg (by omega), ← heq]
    exact mem_block.2 ⟨j, ha.le, rfl⟩
  have hyo : q ≠ 0 → y % 2 = 1 := by
    intro hn
    have hy := h.anchor
    rw [if_neg hn] at hy
    exact hy.1
  have hzne : z ≠ y := by
    intro hz'
    subst z
    have hj := ha.exponent
    interval_cases j <;> norm_num at heq <;> omega
  have hzns : z ∉ s := fun hs =>
    hzne (odd_mem_block (h.no_entry z hs hzm.ne hsz) hoz)
  have hdis : Disjoint s (block z r) := by
    refine Finset.disjoint_left.2 ?_
    intro x hxs hxb
    obtain ⟨i, hi, rfl⟩ := mem_block.1 hxb
    induction i with
    | zero => exact hzns (by simpa using hxs)
    | succ i ih =>
      have hxb' : 2 ^ (i + 1) * z ∈ block z r := mem_block.2 ⟨i + 1, hi, rfl⟩
      have hh := h.forward _ hxs (block_bounds hz hl hxb').2.ne
      rw [step_pow_succ] at hh
      exact ih (by omega) hh (mem_block.2 ⟨i, by omega, rfl⟩)
  have hfrom : ∀ x ∈ block z r, step x ∈ s ∪ block z r := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_block.1 hx
    cases i with
    | zero => simpa using Finset.mem_union_left (block z r) (h.active hsz)
    | succ i =>
      rw [step_pow_succ]
      exact Finset.mem_union_right s (mem_block.2 ⟨i, by omega, rfl⟩)
  refine ⟨Finset.mem_union_left _ h.root, h.even_root, Finset.subset_union_right,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [if_neg hr.ne']
    refine ⟨hoz, ?_⟩
    have hy := h.anchor
    by_cases hq : q = 0
    · simp [hq, Allowed] at ha
      simp [hq] at hy
      simp [ha, hy] at heq
      omega
    · simp [hq] at hy
      exact hy.2
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact h.bounds x hx
    · exact (block_bounds hz hl hx).imp_right Nat.le_of_lt
  · intro x hx hne
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.mem_union_left _ (h.forward x hx hne)
    · exact hfrom x hx
  · intro x hx hne hsx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.disjoint_left.1 hdis (h.forward x hx hne) hsx).elim
    · exact hx
  · intro x hx hxm hsx
    rcases Finset.mem_union.1 hsx with hsx | hsx
    · rcases h.close x hx hxm hsx with hxs | ⟨hxo, hxp⟩
      · exact Or.inl (Finset.mem_union_left _ hxs)
      · have := odd_parent_unique ha hyo hxo heq hxp
        subst x
        exact Or.inl (Finset.mem_union_right _ (anchor_mem z r))
    · by_cases he : x % 2 = 0
      · exact Or.inl (Finset.mem_union_right _ (double_mem hu hsx he hxm))
      · exact Or.inr ⟨by omega, hsx⟩
  · intro hm x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact h.maxima hm x hx
    · obtain ⟨i, hi, rfl⟩ := mem_block.1 hx
      induction i with
      | zero =>
        simpa using max_step (by omega : z ≠ 1) hzm.le (h.maxima hm _ (h.active hsz))
      | succ i ih =>
        have hb := block_bounds hz hl (mem_block.2 ⟨i + 1, hi, rfl⟩)
        apply max_step (by omega) hb.2.le
        rw [step_pow_succ]
        exact ih (by omega)
          (Finset.mem_union_right _ (mem_block.2 ⟨i, by omega, rfl⟩))
          (mem_block.2 ⟨i, by omega, rfl⟩)
  · rw [Finset.card_union_of_disjoint hdis, h.card, block_card (by omega)]

private theorem Prefix.finish {m y q n : ℕ} {s : Finset ℕ}
    (h : Prefix m y q n s) (hy : y % 3 = 0)
    (hm : IsMaxOfTrajectory m m) :
    {x : ℕ | 0 < x ∧ IsMaxOfTrajectory x m}.ncard = n := by
  have hclosed (x : ℕ) (hx : 2 ≤ x) (hxm : x ≤ m) (hs : step x ∈ s) : x ∈ s := by
    rcases h.close x hx hxm hs with hxs | ⟨ho, hb⟩
    · exact hxs
    · obtain ⟨i, _, he⟩ := mem_block.1 hb
      rw [step, if_neg (by omega)] at he
      have hh := Nat.mul_mod (2 ^ i) y 3
      rw [hy, mul_zero, Nat.zero_mod, he] at hh
      omega
  have hreach (k x : ℕ) (hpos : 0 < x) (hmax : IsMaxOfTrajectory x m)
      (hk : step^[k] x = m) (hstop : ∀ j < k, step^[j] x ≠ 1) : x ∈ s := by
    induction k generalizing x with
    | zero =>
      change x = m at hk
      exact hk ▸ h.root
    | succ k ih =>
      have hx1 : x ≠ 1 := hstop 0 (by omega)
      have htail (u : ℕ) (hu : InTrajectory (step x) u) : InTrajectory x u :=
        (trajectory_step hx1).2 (Or.inr hu)
      have hk' : step^[k] (step x) = m := by
        simpa only [Function.iterate_succ_apply] using hk
      have hstop' (j : ℕ) (hj : j < k) : step^[j] (step x) ≠ 1 := by
        simpa only [Function.iterate_succ_apply] using hstop (j + 1) (by omega)
      have hnext : IsMaxOfTrajectory (step x) m :=
        ⟨⟨k, hk', hstop'⟩, fun u hu => hmax.2 u (htail u hu)⟩
      have hpos' : 0 < step x := by unfold step; split <;> omega
      exact hclosed x (by omega) (hmax.2 x ⟨0, rfl, fun j hj => by omega⟩)
        (ih _ hpos' hnext hk' hstop')
  have hs : {x : ℕ | 0 < x ∧ IsMaxOfTrajectory x m} = (s : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨hx, hxmax⟩
      obtain ⟨k, hk, hstop⟩ := hxmax.1
      exact hreach k x hx hxmax hk hstop
    · intro hx
      exact ⟨by have := (h.bounds x hx).1; omega, h.maxima hm x hx⟩
  rw [hs, Set.ncard_coe_finset, h.card]

private theorem two_pow_unit (k : ℕ) : (2 : ℕ) ^ k % 3 ≠ 0 := by
  intro h
  have hdiv : 3 ∣ (2 : ℕ) ^ k := Nat.dvd_of_mod_eq_zero h
  have hf : ¬ (3 : ℕ) ∣ 2 := by decide
  exact hf (Nat.prime_three.dvd_of_dvd_pow hdiv)

private theorem affine_mod_three (a c b : ℕ) (hc : c % 3 ≠ 0) (hb : b < 3) :
    ∃ r : ℕ, (a + c * r) % 3 = b := by
  let r := c % 3 * (b + 3 - a % 3)
  refine ⟨r, ?_⟩
  have h := (Nat.mod_modEq a 3).add ((Nat.mod_modEq c 3).mul_right r)
  change (a % 3 + c % 3 * r) % 3 = (a + c * r) % 3 at h
  rw [← h]
  have hc' : c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases hc' with hh | hh <;> dsimp only [r] <;> rw [hh] <;> omega

private theorem four_mod_three (k : ℕ) : (4 : ℕ) ^ k ≡ 1 [MOD 3] := by
  simpa using (show (4 : ℕ) ≡ 1 [MOD 3] by decide).pow k

/-- Powers of four meet every residue class congruent to one modulo three. -/
private theorem four_mod_pow (d a : ℕ) (ha : a % 3 = 1) :
    ∃ k : ℕ, a ≤ 4 ^ k ∧ (4 : ℕ) ^ k ≡ a [MOD 3 ^ d] := by
  induction d with
  | zero =>
    exact ⟨a, (Nat.lt_pow_self (by decide : 1 < 4)).le, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ d ih =>
    cases d with
    | zero =>
      have h : a ≡ 1 [MOD 3] := ha
      exact ⟨a, (Nat.lt_pow_self (by decide : 1 < 4)).le,
        by simpa using (four_mod_three a).trans h.symm⟩
    | succ d =>
      let N := 3 ^ (d + 1)
      obtain ⟨k, hk, hmod⟩ : ∃ k : ℕ, a ≤ 4 ^ k ∧ (4 : ℕ) ^ k ≡ a [MOD N] := ih
      let M := (4 : ℕ) ^ k
      let P := (4 : ℕ) ^ (3 ^ d)
      obtain ⟨w, hw⟩ := hmod.symm.dvd'
      have hM : M = a + N * w := by change M - a = _ at hw; omega
      obtain ⟨c, hc⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (R := ℕ)
        (u := 3) (v := 3) Nat.prime_three (dvd_refl 3) (by decide) 1 d
      have hP : P = 1 + N * (1 + 3 * c) := by
        simpa [P, N, pow_succ] using hc
      have hlin (j : ℕ) : M * P ^ j ≡ M + N * j [MOD N * 3] := by
        induction j with
        | zero => simpa only [pow_zero, mul_one, mul_zero, add_zero] using Nat.ModEq.refl M
        | succ j ih =>
          have hj : M * P ^ j ≡ 1 [MOD 3] := by
            dsimp [M, P]
            rw [← pow_mul, ← pow_add]
            exact four_mod_three _
          have hj' : M * P ^ j * (1 + 3 * c) ≡ 1 [MOD 3] := by
            have hh : 1 + 3 * c ≡ 1 [MOD 3] := by change (1 + 3 * c) % 3 = 1; omega
            simpa using hj.mul hh
          calc
            M * P ^ (j + 1) = M * P ^ j + N * (M * P ^ j * (1 + 3 * c)) := by
              nth_rw 1 [pow_succ]
              rw [← mul_assoc, hP]
              ring
            _ ≡ (M + N * j) + N * 1 [MOD N * 3] := ih.add (hj'.mul_left' N)
            _ = M + N * (j + 1) := by ring
      let j := 3 - w % 3
      have hj : w + j ≡ 0 [MOD 3] := by change (w + (3 - w % 3)) % 3 = 0; omega
      have hfin : M + N * j ≡ a [MOD N * 3] := by
        have h := (hj.mul_left' N).add_left a
        simpa [hM, mul_add, add_assoc] using h
      refine ⟨k + 3 ^ d * j, hk.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
      rw [pow_add (4 : ℕ) k (3 ^ d * j), pow_mul (4 : ℕ) (3 ^ d) j,
        pow_succ (a := 3) (n := d + 1)]
      exact (hlin j).trans hfin

private theorem four_progression {a d : ℕ} (he : a % 2 = 0) (ha : a % 3 = 1) :
    ∃ k t : ℕ, 4 ^ k = a + (2 * 3 ^ d) * t := by
  obtain ⟨k, hle, hk⟩ := four_mod_pow d a ha
  have hkpos : k ≠ 0 := by
    rintro rfl
    simp at hle
    omega
  have hk2 : a ≡ (4 : ℕ) ^ k [MOD 2] := by
    have h := (show (4 : ℕ) ≡ 0 [MOD 2] by decide).pow k
    simpa [Nat.ModEq, zero_pow hkpos, he] using h.symm
  have hcop := (show Nat.Coprime 2 3 by decide).pow_right d
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hk2, hk.symm⟩
  obtain ⟨t, ht⟩ := hmod.dvd'
  exact ⟨k, t, by omega⟩

/-- The strict ratio bounds at depth `d` after `e` doublings. -/
private def Fits (d e q : ℕ) : Prop :=
  2 ^ (e + q) < 3 ^ d ∧ 3 ^ d < 2 ^ (e + q + 1)

/-- A sequence of single odd predecessors, with `n` nodes in the inverse tree so far. -/
private inductive Plan : ℕ → ℕ → ℕ → ℕ → Prop
  | root : Plan 0 0 0 1
  | extend {d e q n j r : ℕ} :
      Plan d e q n → Allowed q j → 0 < r → Fits (d + 1) (e + j) r →
      Plan (d + 1) (e + j) r (n + (r + 1))

private theorem lt_affine {a b k l t : ℕ} (h : k < l) (ht : a < t) :
    a + k * t < b + l * t := by
  calc
    a + k * t < t + k * t := Nat.add_lt_add_right ht _
    _ = (k + 1) * t := by ring
    _ ≤ l * t := Nat.mul_le_mul_right _ h
    _ ≤ b + l * t := Nat.le_add_left _ _

/-- A plan holds on a progression of possible maxima and current odd anchors.
Restricting the parameter modulo three gives the next odd predecessor, and shifting
the progression ensures that its strict slope inequalities hold at every point. -/
private theorem Plan.realize {d e q n : ℕ} (p : Plan d e q n) :
    ∃ a b : ℕ, ∀ t : ℕ, ∃ s : Finset ℕ,
      Prefix (a + (2 * 3 ^ d) * t) (b + (2 * 2 ^ e) * t) q n s := by
  induction p with
  | root =>
    refine ⟨2, 2, fun t => ⟨_, prefix_root ?_ ?_⟩⟩ <;> simp
  | @extend d e q n j r _ ha hr hf ih =>
    obtain ⟨a, b, hab⟩ := ih
    have hunit : (2 ^ j * (2 * 2 ^ e)) % 3 ≠ 0 := by
      rw [← pow_succ', ← pow_add]
      exact two_pow_unit _
    obtain ⟨u, hu⟩ := affine_mod_three (2 ^ j * b) (2 ^ j * (2 * 2 ^ e)) 1 hunit (by decide)
    let A := a + (2 * 3 ^ d) * u
    let Y := b + (2 * 2 ^ e) * u
    have hY : (2 ^ j * Y) % 3 = 1 := by simpa [Y, mul_add, mul_assoc] using hu
    let B := (2 ^ j * Y - 1) / 3
    have hB : 2 ^ j * Y = 3 * B + 1 := by dsimp [B]; omega
    obtain ⟨s₀, hs₀⟩ : ∃ s : Finset ℕ, Prefix A Y q n s := hab u
    have hYe : (2 ^ j * Y) % 2 = 0 := by
      cases j with
      | zero =>
        have hq : q = 0 := by unfold Allowed at ha; omega
        have hy := hs₀.anchor
        simp [hq] at hy
        simpa [hy] using hs₀.even_root
      | succ j => rw [pow_succ', mul_assoc]; omega
    have hBo : B % 2 = 1 := by omega
    let α := 2 * 2 ^ (e + j)
    let β := 2 * 3 ^ (d + 1)
    have hleft : 2 ^ r * α < β := by
      have h := Nat.mul_lt_mul_of_pos_left hf.1 (by decide : 0 < 2)
      simpa [α, β, pow_add, mul_assoc, mul_comm, mul_left_comm] using h
    have hright : β < 2 ^ (r + 1) * α := by
      have h := Nat.mul_lt_mul_of_pos_left hf.2 (by decide : 0 < 2)
      simpa [α, β, pow_add, mul_assoc, mul_comm, mul_left_comm] using h
    have hA (t : ℕ) : a + (2 * 3 ^ d) * (u + 3 * t) = A + β * t := by
      dsimp [A, β]
      rw [pow_succ]
      ring
    have hchild (t : ℕ) :
        2 ^ j * (b + (2 * 2 ^ e) * (u + 3 * t)) = 3 * (B + α * t) + 1 := by
      calc
        _ = 2 ^ j * Y + 3 * α * t := by dsimp [Y, α]; rw [pow_add]; ring
        _ = _ := by rw [hB]; ring
    let T := 2 + A + 2 ^ r * B
    refine ⟨A + β * T, B + α * T, ?_⟩
    intro t
    obtain ⟨s, hs⟩ := hab (u + 3 * (T + t))
    rw [hA] at hs
    have hzmin : 2 ≤ B + α * (T + t) := by
      have hpos : 0 < α := by dsimp [α]; positivity
      have hmul : T + t ≤ α * (T + t) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (T + t) (show 1 ≤ α from hpos)
      have hbase : 2 ≤ T + t := by dsimp [T]; omega
      exact hbase.trans (hmul.trans (Nat.le_add_left _ _))
    have hzodd : (B + α * (T + t)) % 2 = 1 := by
      dsimp [α]
      rw [mul_assoc]
      omega
    have hl : 2 ^ r * (B + α * (T + t)) < A + β * (T + t) := by
      rw [mul_add, ← mul_assoc]
      exact lt_affine hleft (by dsimp [T]; omega)
    have hu : A + β * (T + t) < 2 ^ (r + 1) * (B + α * (T + t)) := by
      rw [mul_add (2 ^ (r + 1)), ← mul_assoc]
      exact lt_affine hright (by dsimp [T]; omega)
    refine ⟨s ∪ block (B + α * (T + t)) r, ?_⟩
    simpa only [α, β, mul_add, add_assoc] using
      hs.extend ha hr (hchild (T + t)) hzmin hzodd hl hu

private theorem Plan.count {d e q n : ℕ} (p : Plan d e q n) (hq : 0 < q) :
    ∃ m : ℕ, {x : ℕ | 0 < x ∧ IsMaxOfTrajectory x m}.ncard = n := by
  obtain ⟨a, b, hab⟩ := p.realize
  have hunit : (2 * 2 ^ e) % 3 ≠ 0 := by rw [← pow_succ']; exact two_pow_unit _
  obtain ⟨u, hu⟩ := affine_mod_three b (2 * 2 ^ e) 0 hunit (by decide)
  let A := a + (2 * 3 ^ d) * u
  obtain ⟨s₀, hs₀⟩ := hab u
  have haeven : A % 2 = 0 := hs₀.even_root
  have ha : A % 3 = 1 := by
    have hs := hs₀.anchor
    rw [if_neg hq.ne'] at hs
    exact hs.2
  obtain ⟨k, t, hk⟩ := four_progression (d := d + 1) haeven ha
  obtain ⟨s, hs⟩ := hab (u + 3 * t)
  have hA : a + 2 * 3 ^ d * (u + 3 * t) = 4 ^ k := by
    rw [hk]
    dsimp [A]
    rw [pow_succ]
    ring
  rw [hA] at hs
  have hterm : (b + 2 * 2 ^ e * (u + 3 * t)) % 3 = 0 := by
    rw [mul_add, ← add_assoc]
    have h : 2 * 2 ^ e * (3 * t) = 3 * (2 * 2 ^ e * t) := by ring
    rw [h]
    omega
  have hpow : IsMaxOfTrajectory (4 ^ k) (4 ^ k) := by
    simpa [pow_mul] using pow_max (2 * k)
  exact ⟨4 ^ k, hs.finish hterm hpow⟩

/-- A three-node block can always be followed by another three-node block, since
multiplication by three moves the strict ratio bounds by either one or two doublings. -/
private theorem fits_next_two {d e : ℕ} (h : Fits d e 2) :
    ∃ j : ℕ, Allowed 2 j ∧ Fits (d + 1) (e + j) 2 := by
  let L := (2 : ℕ) ^ (e + 2)
  have h₁ : L < 3 ^ d := h.1
  have h₂ : 3 ^ d < 2 * L := by simpa only [L, pow_succ'] using h.2
  have h₃ : 3 ^ (d + 1) = 3 * 3 ^ d := pow_succ' _ _
  have hstep (i j : ℕ) :
      (2 : ℕ) ^ (e + i + 2 + j) = L * 2 ^ (i + j) := by
    rw [show e + i + 2 + j = e + 2 + (i + j) by omega, pow_add]
  have hh (i : ℕ) : Fits (d + 1) (e + i) 2 ↔
      L * 2 ^ i < 3 ^ (d + 1) ∧ 3 ^ (d + 1) < L * 2 ^ (i + 1) := by
    unfold Fits
    have h₀ := hstep i 0
    simp only [Nat.add_zero] at h₀
    rw [h₀, hstep i 1]
  by_cases ht : 3 ^ (d + 1) < 4 * L
  · refine ⟨1, by unfold Allowed; decide, (hh 1).2 ?_⟩
    norm_num
    omega
  · refine ⟨2, by unfold Allowed; decide, (hh 2).2 ?_⟩
    norm_num
    have hodd : (3 : ℕ) ^ (d + 1) % 2 = 1 := by
      simpa [Nat.ModEq] using (show (3 : ℕ) ≡ 1 [MOD 2] by decide).pow (d + 1)
    omega

private theorem Plan.threes {d e n : ℕ} (p : Plan d e 2 n) (h : Fits d e 2) (k : ℕ) :
    ∃ D E : ℕ, Plan D E 2 (n + 3 * k) := by
  have hb (j : ℕ) : ∃ D E : ℕ, Plan D E 2 (n + 3 * j) ∧ Fits D E 2 := by
    induction j with
    | zero => exact ⟨d, e, by simpa, h⟩
    | succ j ih =>
      obtain ⟨D, E, hp, hf⟩ := ih
      obtain ⟨i, hi, hfit⟩ := fits_next_two hf
      refine ⟨D + 1, E + i, ?_, hfit⟩
      simpa only [show n + 3 * (j + 1) = n + 3 * j + (2 + 1) by omega] using
        hp.extend hi (by decide) hfit
  obtain ⟨D, E, hp, _⟩ := hb k
  exact ⟨D, E, hp⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a233293.main := by
  have p1 : Plan 1 0 1 3 :=
    Plan.root.extend (j := 0) (r := 1) (by unfold Allowed; decide) (by decide) (by unfold Fits; decide)
  have p2 : Plan 2 1 2 6 :=
    p1.extend (j := 1) (r := 2) (by unfold Allowed; decide) (by decide) (by unfold Fits; decide)
  have p3a : Plan 3 3 1 8 :=
    p2.extend (j := 2) (r := 1) (by unfold Allowed; decide) (by decide) (by unfold Fits; decide)
  have p3b : Plan 3 2 2 9 :=
    p2.extend (j := 1) (r := 2) (by unfold Allowed; decide) (by decide) (by unfold Fits; decide)
  have p11 : Plan 4 4 2 11 :=
    p3a.extend (j := 1) (r := 2) (by unfold Allowed; decide) (by decide) (by unfold Fits; decide)
  have p12 : Plan 4 4 2 12 :=
    p3b.extend (j := 2) (r := 2) (by unfold Allowed; decide) (by decide) (by unfold Fits; decide)
  have p13 : Plan 4 3 3 13 :=
    p3b.extend (j := 1) (r := 3) (by unfold Allowed; decide) (by decide) (by unfold Fits; decide)
  have p14 : Plan 5 5 2 14 :=
    p11.extend (j := 1) (r := 2) (by unfold Allowed; decide) (by decide) (by unfold Fits; decide)
  have p15 : Plan 5 5 2 15 :=
    p12.extend (j := 1) (r := 2) (by unfold Allowed; decide) (by decide) (by unfold Fits; decide)
  have p16 : Plan 5 5 2 16 :=
    p13.extend (j := 2) (r := 2) (by unfold Allowed; decide) (by decide) (by unfold Fits; decide)
  intro n hn
  by_cases h : n < 14
  · interval_cases n
    · exact p11.count (by decide)
    · exact p12.count (by decide)
    · exact p13.count (by decide)
  let k := (n - 14) / 3
  have hn' : n = 14 + 3 * k ∨ n = 15 + 3 * k ∨ n = 16 + 3 * k := by
    dsimp [k]
    omega
  rcases hn' with hn' | hn' | hn'
  · obtain ⟨_, _, hp⟩ := p14.threes (by unfold Fits; decide) k
    exact hn' ▸ hp.count (by decide)
  · obtain ⟨_, _, hp⟩ := p15.threes (by unfold Fits; decide) k
    exact hn' ▸ hp.count (by decide)
  · obtain ⟨_, _, hp⟩ := p16.threes (by unfold Fits; decide) k
    exact hn' ▸ hp.count (by decide)
