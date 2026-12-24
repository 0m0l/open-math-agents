import OMAReductions.R_oeis_a186752_R1
import Mathlib

/-!
# A lower bound for the shifted reversal

The mathematical lower bound appears in work of Antiufeev, Uskov et al.
and Alaniya. This Lean proof by Antigravity 62c1c436 uses the two-colour
contracted coordinates argument of Codex d6d80914 with a parity refinement.
-/

namespace OMA.S_oeis_a186752

namespace LRXLower

/-! ### Part 1: Sum of absolute values of distinct integers of fixed parity -/

private lemma card_le_max_natAbs_even (S : Finset ℤ) (he : ∀ x ∈ S, x % 2 = 0)
    {x0 : ℤ} (hx0 : x0 ∈ S) (hmax : ∀ x ∈ S, x.natAbs ≤ x0.natAbs) :
    S.card ≤ x0.natAbs + 1 := by
  let M : ℕ := x0.natAbs / 2
  have hM : x0.natAbs = 2 * M := by
    have := he x0 hx0
    omega
  have hsub : S ⊆ (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun q : ℤ => 2 * q) := by
    intro x hx
    rw [Finset.mem_image]
    refine ⟨x / 2, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have h1 := he x hx
      have h2 := hmax x hx
      omega
    · have h1 := he x hx
      omega
  calc S.card
      ≤ ((Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun q : ℤ => 2 * q)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc (-(M : ℤ)) (M : ℤ)).card := Finset.card_image_le
    _ = ((M : ℤ) + 1 - (-(M : ℤ))).toNat := Int.card_Icc _ _
    _ = x0.natAbs + 1 := by omega

private lemma card_le_max_natAbs_odd (S : Finset ℤ) (ho : ∀ x ∈ S, x % 2 = 1)
    {x0 : ℤ} (hx0 : x0 ∈ S) (hmax : ∀ x ∈ S, x.natAbs ≤ x0.natAbs) :
    S.card ≤ x0.natAbs + 1 := by
  let M : ℕ := x0.natAbs / 2
  have hM : x0.natAbs = 2 * M + 1 := by
    have := ho x0 hx0
    omega
  have hsub : S ⊆ (Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).image (fun q : ℤ => 2 * q + 1) := by
    intro x hx
    rw [Finset.mem_image]
    refine ⟨x / 2, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have h1 := ho x hx
      have h2 := hmax x hx
      omega
    · have h1 := ho x hx
      omega
  calc S.card
      ≤ ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).image (fun q : ℤ => 2 * q + 1)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).card := Finset.card_image_le
    _ = ((M : ℤ) + 1 - (-(M : ℤ) - 1)).toNat := Int.card_Icc _ _
    _ = x0.natAbs + 1 := by omega

private lemma sum_natAbs_even (S : Finset ℤ) (he : ∀ x ∈ S, x % 2 = 0) :
    S.card ^ 2 ≤ 2 * (∑ x ∈ S, x.natAbs) + S.card % 2 := by
  induction hn : S.card generalizing S with
  | zero => simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image S Int.natAbs hne
    have hle := card_le_max_natAbs_even S he hx0 hmax
    have hx0e : x0.natAbs % 2 = 0 := by
      have := he x0 hx0
      omega
    have hcard' : (S.erase x0).card = k := by
      rw [Finset.card_erase_of_mem hx0, hn]
      omega
    have hih := ih (S.erase x0) (fun x hx => he x (Finset.mem_of_mem_erase hx)) hcard'
    have hsum : ∑ x ∈ S, x.natAbs = ∑ x ∈ S.erase x0, x.natAbs + x0.natAbs := by
      rw [← Finset.sum_erase_add S _ hx0]
    rw [hsum]
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hk : k % 2 = 0 := by omega
      have hk1 : (k + 1) % 2 = 1 := by omega
      rw [hk] at hih
      rw [hk1]
      nlinarith
    · have hk : k % 2 = 1 := by omega
      have hk1 : (k + 1) % 2 = 0 := by omega
      have hge : k + 1 ≤ x0.natAbs := by omega
      rw [hk] at hih
      rw [hk1]
      nlinarith

private lemma sum_natAbs_odd (S : Finset ℤ) (ho : ∀ x ∈ S, x % 2 = 1) :
    S.card ^ 2 + S.card % 2 ≤ 2 * ∑ x ∈ S, x.natAbs := by
  induction hn : S.card generalizing S with
  | zero => simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x0, hx0, hmax⟩ := Finset.exists_max_image S Int.natAbs hne
    have hle := card_le_max_natAbs_odd S ho hx0 hmax
    have hx0o : x0.natAbs % 2 = 1 := by
      have := ho x0 hx0
      omega
    have hcard' : (S.erase x0).card = k := by
      rw [Finset.card_erase_of_mem hx0, hn]
      omega
    have hih := ih (S.erase x0) (fun x hx => ho x (Finset.mem_of_mem_erase hx)) hcard'
    have hsum : ∑ x ∈ S, x.natAbs = ∑ x ∈ S.erase x0, x.natAbs + x0.natAbs := by
      rw [← Finset.sum_erase_add S _ hx0]
    rw [hsum]
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hk : k % 2 = 0 := by omega
      have hk1 : (k + 1) % 2 = 1 := by omega
      have hge : k + 1 ≤ x0.natAbs := by omega
      rw [hk] at hih
      rw [hk1]
      nlinarith
    · have hk : k % 2 = 1 := by omega
      have hk1 : (k + 1) % 2 = 0 := by omega
      rw [hk] at hih
      rw [hk1]
      nlinarith

private lemma mixed_arith_bound (m a b SA SB : ℕ) (r : ℤ)
    (hab : a + b = m + 2)
    (hA : (a ^ 2 ≤ 2 * SA + a % 2 ∧ (-r) % 2 = 0) ∨
          (a ^ 2 + a % 2 ≤ 2 * SA ∧ (-r) % 2 = 1))
    (hB : (b ^ 2 ≤ 2 * SB + b % 2 ∧ (-r - ((m : ℤ) + 1)) % 2 = 0) ∨
          (b ^ 2 + b % 2 ≤ 2 * SB ∧ (-r - ((m : ℤ) + 1)) % 2 = 1)) :
    a * b ≤ SA + SB := by
  have h2ab : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  have hneq : a ≠ b → 2 * (a * b) + 1 ≤ a ^ 2 + b ^ 2 := by
    intro hne
    have hneZ : (a : ℤ) ≠ b := by omega
    have hsq1 : (1 : ℤ) ≤ ((a : ℤ) - b) ^ 2 := by
      rcases lt_or_gt_of_ne hneZ with h | h <;> nlinarith
    zify
    nlinarith
  rcases hA with ⟨hA, hrA⟩ | ⟨hA, hrA⟩ <;>
  rcases hB with ⟨hB, hrB⟩ | ⟨hB, hrB⟩
  · by_cases hboth : a % 2 = 1 ∧ b % 2 = 1
    · exfalso; omega
    · by_cases hne : a ≠ b
      · have := hneq hne; omega
      · have : a % 2 = 0 ∧ b % 2 = 0 := by omega
        omega
  · by_cases hboth : a % 2 = 1 ∧ b % 2 = 1
    · omega
    · by_cases hne : a ≠ b
      · have := hneq hne; omega
      · have : a % 2 = 0 ∧ b % 2 = 0 := by omega
        omega
  · by_cases hboth : a % 2 = 1 ∧ b % 2 = 1
    · omega
    · by_cases hne : a ≠ b
      · have := hneq hne; omega
      · have : a % 2 = 0 ∧ b % 2 = 0 := by omega
        omega
  · omega

/-! ### Part 2: Elementary properties of `finRotate`, `Fin.revPerm`, and `p*` -/

private abbrev P (m : ℕ) := Equiv.Perm (Fin (m + 2))

private def pstar (m : ℕ) : P m := finRotate (m + 2) ^ 2 * Fin.revPerm

private lemma finRotate_val_mod (m : ℕ) (x : Fin (m + 2)) :
    (finRotate (m + 2) x).val = (x.val + 1) % (m + 2) := by
  rw [finRotate_apply, Fin.val_add]
  simp

private lemma finRotate_val (m : ℕ) (x : Fin (m + 2)) :
    (finRotate (m + 2) x).val = if x.val = m + 1 then 0 else x.val + 1 := by
  rw [finRotate_val_mod]
  have hlt := x.isLt
  split_ifs with h
  · rw [h]; exact Nat.mod_self (m + 2)
  · exact Nat.mod_eq_of_lt (by omega)

private lemma finRotate_inv_val (m : ℕ) (x : Fin (m + 2)) :
    ((finRotate (m + 2))⁻¹ x).val = if x.val = 0 then m + 1 else x.val - 1 := by
  have h1 : finRotate (m + 2) ((finRotate (m + 2))⁻¹ x) = x :=
    Equiv.apply_symm_apply _ _
  have h2 := congrArg Fin.val h1
  rw [finRotate_val] at h2
  have hlt := ((finRotate (m + 2))⁻¹ x).isLt
  have hlt2 := x.isLt
  split_ifs at h2 ⊢ <;> omega

private lemma pstar_val (m : ℕ) (j : Fin (m + 2)) :
    (pstar m j).val =
      if j.val = 0 then 1
      else if j.val = 1 then 0
      else m + 3 - j.val := by
  unfold pstar
  rw [pow_two, mul_assoc, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    finRotate_val, finRotate_val, Fin.revPerm_apply, Fin.val_rev]
  have hlt := j.isLt
  split_ifs <;> omega

private lemma pstar_invol (m : ℕ) (j : Fin (m + 2)) : pstar m (pstar m j) = j := by
  apply Fin.ext
  have h1 := pstar_val m j
  have h2 := pstar_val m (pstar m j)
  have hlt := j.isLt
  split_ifs at h1 h2 <;> omega

private lemma pstar_symm (m : ℕ) : (pstar m).symm = pstar m := by
  refine Equiv.ext fun j => ?_
  rw [Equiv.symm_apply_eq]
  exact (pstar_invol m j).symm

/-! ### Part 3: Generator reachability for all permutations -/

private def Reachable (m : ℕ) (g : P m) : Prop :=
  ∃ w : List (P m), (∀ x ∈ w, x ∈ gens m) ∧ w.prod = g

private lemma reachable_one (m : ℕ) : Reachable m 1 :=
  ⟨[], by simp, by simp⟩

private lemma reachable_mul {m : ℕ} {g1 g2 : P m}
    (h1 : Reachable m g1) (h2 : Reachable m g2) : Reachable m (g1 * g2) := by
  obtain ⟨w1, hw1, hp1⟩ := h1
  obtain ⟨w2, hw2, hp2⟩ := h2
  refine ⟨w1 ++ w2, ?_, by simp [hp1, hp2]⟩
  intro x hx
  exact (List.mem_append.mp hx).elim (hw1 x) (hw2 x)

private lemma reachable_gen {m : ℕ} {g : P m} (hg : g ∈ gens m) : Reachable m g :=
  ⟨[g], by simp [hg], by simp⟩

private lemma reachable_pow {m : ℕ} {g : P m} (hg : g ∈ gens m) (k : ℕ) :
    Reachable m (g ^ k) := by
  induction k with
  | zero => simpa using reachable_one m
  | succ k ih => rw [pow_succ]; exact reachable_mul ih (reachable_gen hg)

private lemma perm_conj_swap {α : Type*} [DecidableEq α] (g : Equiv.Perm α) (a b : α) :
    g * Equiv.swap a b * g⁻¹ = Equiv.swap (g a) (g b) := by
  refine Equiv.ext fun x => ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases ha : x = g a
  · subst ha
    have h1 : g⁻¹ (g a) = a := g.symm_apply_apply a
    rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hb : x = g b
    · subst hb
      have h1 : g⁻¹ (g b) = b := g.symm_apply_apply b
      rw [h1, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have hgx : g (g⁻¹ x) = x := g.apply_symm_apply x
      have ha' : g⁻¹ x ≠ a := fun h => ha (by rw [← h, hgx])
      have hb' : g⁻¹ x ≠ b := fun h => hb (by rw [← h, hgx])
      rw [Equiv.swap_apply_of_ne_of_ne ha' hb', Equiv.swap_apply_of_ne_of_ne ha hb]
      exact hgx

private lemma finRotate_pow_val (m : ℕ) (k : ℕ) (x : Fin (m + 2)) :
    ((finRotate (m + 2) ^ k) x).val = (x.val + k) % (m + 2) := by
  induction k with
  | zero =>
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.add_zero]
    exact (Nat.mod_eq_of_lt x.isLt).symm
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val_mod, ih, Nat.mod_add_mod]
    ring_nf

private lemma reachable_swap_adj (m : ℕ) (a : Fin (m + 2)) :
    Reachable m (Equiv.swap a (finRotate (m + 2) a)) := by
  have hconj :
      finRotate (m + 2) ^ a.val * Equiv.swap 0 1 * (finRotate (m + 2))⁻¹ ^ a.val =
      Equiv.swap a (finRotate (m + 2) a) := by
    have hinv : (finRotate (m + 2))⁻¹ ^ a.val = (finRotate (m + 2) ^ a.val)⁻¹ :=
      (inv_pow _ _).symm
    rw [hinv, perm_conj_swap]
    congr 1
    · apply Fin.ext
      rw [finRotate_pow_val]
      simp [Nat.mod_eq_of_lt a.isLt]
    · apply Fin.ext
      rw [finRotate_pow_val, finRotate_val_mod]
      simp [Nat.add_comm]
  rw [← hconj]
  exact reachable_mul
    (reachable_mul (reachable_pow (by simp [gens]) a.val) (reachable_gen (by simp [gens])))
    (reachable_pow (by simp [gens]) a.val)

private lemma reachable_swap_lt (m : ℕ) (d : ℕ) :
    ∀ a b : Fin (m + 2), a.val < b.val → b.val - a.val = d →
      Reachable m (Equiv.swap a b) := by
  induction d with
  | zero => intro a b hlt hd; omega
  | succ k ih =>
    intro a b hlt hd
    by_cases hk : k = 0
    · have hb : b = finRotate (m + 2) a := by
        apply Fin.ext
        rw [finRotate_val]
        have := b.isLt
        split_ifs <;> omega
      rw [hb]
      exact reachable_swap_adj m a
    · let c : Fin (m + 2) := ⟨b.val - 1, by omega⟩
      have hbc : b = finRotate (m + 2) c := by
        apply Fin.ext
        rw [finRotate_val]
        have := b.isLt
        have hc : c.val = b.val - 1 := rfl
        split_ifs <;> omega
      have hac : a.val < c.val := by simp [c]; omega
      have hdiff : c.val - a.val = k := by simp [c]; omega
      have h1 : Reachable m (Equiv.swap c b) := by
        rw [hbc]; exact reachable_swap_adj m c
      have h2 : Reachable m (Equiv.swap a c) := ih a c hac hdiff
      have heq : Equiv.swap c b * Equiv.swap a c * Equiv.swap c b = Equiv.swap a b := by
        have hinv : Equiv.swap c b = (Equiv.swap c b)⁻¹ := (Equiv.symm_swap c b).symm
        conv_lhs => rw [mul_assoc]
        nth_rw 2 [hinv]
        rw [← mul_assoc, perm_conj_swap]
        have hne1 : a ≠ c := fun h => by have := congrArg Fin.val h; omega
        have hne2 : a ≠ b := fun h => by have := congrArg Fin.val h; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_left]
      rw [← heq]
      exact reachable_mul (reachable_mul h1 h2) h1

private lemma reachable_swap (m : ℕ) (a b : Fin (m + 2)) :
    Reachable m (Equiv.swap a b) := by
  rcases lt_trichotomy a.val b.val with h | h | h
  · exact reachable_swap_lt m (b.val - a.val) a b h rfl
  · have : a = b := Fin.ext h
    subst this
    rw [Equiv.swap_self]
    exact reachable_one m
  · rw [Equiv.swap_comm]
    exact reachable_swap_lt m (a.val - b.val) b a h rfl

private lemma reachable_all (m : ℕ) (g : P m) : Reachable m g := by
  induction g using Equiv.Perm.swap_induction_on with
  | one => exact reachable_one m
  | swap_mul f a b _ ih => exact reachable_mul (reachable_swap m a b) ih

/-! ### Part 4: Syntactic words and contracted-coordinate state machine -/

private inductive Step
  | X
  | L
  | R

private def Step.perm (m : ℕ) : Step → P m
  | .X => Equiv.swap 0 1
  | .L => finRotate (m + 2)
  | .R => (finRotate (m + 2))⁻¹

private lemma lift_word {m : ℕ} (w : List (P m)) (hw : ∀ x ∈ w, x ∈ gens m) :
    ∃ u : List Step, u.length = w.length ∧ (u.map (Step.perm m)).prod = w.prod := by
  induction w with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    have hx : x ∈ gens m := hw x (by simp)
    obtain ⟨u, hlen, hprod⟩ := ih (fun y hy => hw y (by simp [hy]))
    simp only [gens, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨Step.X :: u, by simp [hlen], by simp [Step.perm, hprod]⟩
    · exact ⟨Step.L :: u, by simp [hlen], by simp [Step.perm, hprod]⟩
    · exact ⟨Step.R :: u, by simp [hlen], by simp [Step.perm, hprod]⟩

private def hVal {m : ℕ} (x : Fin (m + 2)) : ℤ := ((x.val - 1 : ℕ) : ℤ)

private lemma hVal_swap01 {m : ℕ} (x : Fin (m + 2)) :
    hVal (Equiv.swap (0 : Fin (m + 2)) 1 x) = hVal x := by
  unfold hVal
  by_cases h0 : x = 0
  · subst h0; simp
  · by_cases h1 : x = 1
    · subst h1; simp
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]

private lemma hVal_L {m : ℕ} (x : Fin (m + 2)) :
    hVal ((finRotate (m + 2))⁻¹ x) - hVal x =
      -1 + (if x.val = 1 then 1 else 0) + ((m : ℤ) + 1) * (if x.val = 0 then 1 else 0) := by
  unfold hVal
  rw [finRotate_inv_val]
  have hlt := x.isLt
  split_ifs <;> omega

private lemma hVal_R {m : ℕ} (x : Fin (m + 2)) :
    hVal (finRotate (m + 2) x) - hVal x =
      1 - (if x.val = 0 then 1 else 0) - ((m : ℤ) + 1) * (if x.val = m + 1 then 1 else 0) := by
  unfold hVal
  rw [finRotate_val]
  have hlt := x.isLt
  split_ifs <;> omega

private lemma perm_mul_symm_apply {α : Type*} (p q : Equiv.Perm α) (x : α) :
    (p * q).symm x = q.symm (p.symm x) := by
  rfl

private structure State (m : ℕ) where
  p : P m
  r : ℤ
  d : Fin (m + 2) → ℤ
  w : Fin (m + 2) → ℤ
  rot : ℕ
  sw : ℕ
  swPair : Fin (m + 2) → Fin (m + 2) → Bool
  swapped : Finset (Finset (Fin (m + 2)))
  visited : Finset (Finset (Fin (m + 2)))

private def initState (m : ℕ) : State m where
  p := 1
  r := 0
  d := fun _ => 0
  w := fun _ => 0
  rot := 0
  sw := 0
  swPair := fun _ _ => false
  swapped := ∅
  visited := {{0, 1}}

private def stepState {m : ℕ} (st : State m) : Step → State m
  | .X =>
    { p := st.p * Equiv.swap 0 1
      r := st.r
      d := st.d
      w := st.w
      rot := st.rot
      sw := st.sw + 1
      swPair := fun i j =>
        if ({i, j} : Finset (Fin (m + 2))) = {st.p 0, st.p 1} then !st.swPair i j
        else st.swPair i j
      swapped := insert {st.p 0, st.p 1} st.swapped
      visited := st.visited }
  | .L =>
    let p' := st.p * finRotate (m + 2)
    { p := p'
      r := st.r + 1
      d := fun j => st.d j + if (st.p.symm j).val = 1 then 1 else 0
      w := fun j => st.w j + if (st.p.symm j).val = 0 then 1 else 0
      rot := st.rot + 1
      sw := st.sw
      swPair := st.swPair
      swapped := st.swapped
      visited := insert {p' 0, p' 1} st.visited }
  | .R =>
    let p' := st.p * (finRotate (m + 2))⁻¹
    { p := p'
      r := st.r - 1
      d := fun j => st.d j - if (st.p.symm j).val = 0 then 1 else 0
      w := fun j => st.w j - if (st.p.symm j).val = m + 1 then 1 else 0
      rot := st.rot + 1
      sw := st.sw
      swPair := st.swPair
      swapped := st.swapped
      visited := insert {p' 0, p' 1} st.visited }

private def run {m : ℕ} (st : State m) (u : List Step) : State m :=
  u.foldl stepState st

private lemma run_cons {m : ℕ} (st : State m) (s : Step) (u : List Step) :
    run st (s :: u) = run (stepState st s) u := rfl

private lemma run_append {m : ℕ} (st : State m) (u v : List Step) :
    run st (u ++ v) = run (run st u) v := List.foldl_append

private lemma run_p {m : ℕ} (st : State m) (u : List Step) :
    (run st u).p = st.p * (u.map (Step.perm m)).prod := by
  induction u generalizing st with
  | nil => simp [run]
  | cons s u ih =>
    rw [run_cons, ih]
    cases s <;> simp [stepState, Step.perm, mul_assoc]

private lemma run_len {m : ℕ} (st : State m) (u : List Step) :
    (run st u).rot + (run st u).sw = st.rot + st.sw + u.length := by
  induction u generalizing st with
  | nil => simp [run]
  | cons s u ih =>
    rw [run_cons, ih]
    cases s <;> simp [stepState] <;> omega

private lemma stepState_h {m : ℕ} (st : State m) (s : Step)
    (hinv : ∀ j : Fin (m + 2),
      hVal (st.p.symm j) - hVal j = -st.r + st.d j + ((m : ℤ) + 1) * st.w j) :
    ∀ j : Fin (m + 2),
      hVal ((stepState st s).p.symm j) - hVal j =
        -(stepState st s).r + (stepState st s).d j + ((m : ℤ) + 1) * (stepState st s).w j := by
  intro j
  have hj := hinv j
  cases s with
  | X =>
    simp only [stepState]
    have hs : (st.p * Equiv.swap (0 : Fin (m + 2)) 1).symm j =
        Equiv.swap (0 : Fin (m + 2)) 1 (st.p.symm j) := by
      rw [perm_mul_symm_apply, Equiv.symm_swap]
    rw [hs, hVal_swap01]
    exact hj
  | L =>
    simp only [stepState]
    have hs : (st.p * finRotate (m + 2)).symm j = (finRotate (m + 2))⁻¹ (st.p.symm j) := rfl
    rw [hs]
    have hL := hVal_L (st.p.symm j)
    linarith
  | R =>
    simp only [stepState]
    have hs : (st.p * (finRotate (m + 2))⁻¹).symm j = finRotate (m + 2) (st.p.symm j) := by
      rw [perm_mul_symm_apply]
      rfl
    rw [hs]
    have hR := hVal_R (st.p.symm j)
    linarith

private lemma run_h {m : ℕ} (st : State m) (u : List Step)
    (hinv : ∀ j : Fin (m + 2),
      hVal (st.p.symm j) - hVal j = -st.r + st.d j + ((m : ℤ) + 1) * st.w j) :
    ∀ j : Fin (m + 2),
      hVal ((run st u).p.symm j) - hVal j =
        -(run st u).r + (run st u).d j + ((m : ℤ) + 1) * (run st u).w j := by
  induction u generalizing st with
  | nil => exact hinv
  | cons s u ih => exact ih _ (stepState_h st s hinv)

private lemma stepState_d_rot {m : ℕ} (st : State m) (s : Step) :
    (∑ j : Fin (m + 2), ((stepState st s).d j - st.d j).natAbs) + st.rot ≤
      (stepState st s).rot := by
  cases s with
  | X =>
    simp [stepState]
  | L =>
    simp only [stepState, add_sub_cancel_left]
    have hsum : ∑ j : Fin (m + 2), (if (st.p.symm j).val = 1 then (1 : ℤ) else 0).natAbs = 1 := by
      have heq : ∀ j : Fin (m + 2),
          (if (st.p.symm j).val = 1 then (1 : ℤ) else 0).natAbs =
            if j = st.p 1 then 1 else 0 := by
        intro j
        by_cases hj : j = st.p 1
        · subst hj; simp
        · have hne : (st.p.symm j).val ≠ 1 := by
            intro h
            apply hj
            have h1 : st.p.symm j = 1 := Fin.ext (by simpa using h)
            exact (Equiv.symm_apply_eq st.p).mp h1
          simp [hj, hne]
      simp_rw [heq]
      simp
    rw [hsum]; omega
  | R =>
    simp only [stepState, sub_sub_cancel_left]
    have hsum : ∑ j : Fin (m + 2), (-(if (st.p.symm j).val = 0 then (1 : ℤ) else 0)).natAbs = 1 := by
      have heq : ∀ j : Fin (m + 2),
          (-(if (st.p.symm j).val = 0 then (1 : ℤ) else 0)).natAbs =
            if j = st.p 0 then 1 else 0 := by
        intro j
        by_cases hj : j = st.p 0
        · subst hj; simp
        · have hne : (st.p.symm j).val ≠ 0 := by
            intro h
            apply hj
            have h0 : st.p.symm j = 0 := Fin.ext h
            exact (Equiv.symm_apply_eq st.p).mp h0
          simp [hj, hne]
      simp_rw [heq]
      simp
    rw [hsum]; omega

private lemma run_d_rot {m : ℕ} (st : State m) (u : List Step) :
    (∑ j : Fin (m + 2), ((run st u).d j - st.d j).natAbs) + st.rot ≤ (run st u).rot := by
  induction u generalizing st with
  | nil => simp [run]
  | cons s u ih =>
    rw [run_cons]
    have h1 := stepState_d_rot st s
    have h2 := ih (stepState st s)
    have htri : ∑ j : Fin (m + 2), ((run (stepState st s) u).d j - st.d j).natAbs ≤
        (∑ j : Fin (m + 2), ((run (stepState st s) u).d j - (stepState st s).d j).natAbs) +
        (∑ j : Fin (m + 2), ((stepState st s).d j - st.d j).natAbs) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      have heq : (run (stepState st s) u).d j - st.d j =
          ((run (stepState st s) u).d j - (stepState st s).d j) +
          ((stepState st s).d j - st.d j) := by ring
      rw [heq]
      exact Int.natAbs_add_le _ _
    omega

/-! ### Part 5: Linear inversion parity and swap/visited tracking -/

private def invBit {m : ℕ} (p : P m) (i j : Fin (m + 2)) : Bool :=
  decide (p.symm j < p.symm i)

private def oddZ (z : ℤ) : Bool := decide (z % 2 ≠ 0)

private lemma oddZ_add_one (z : ℤ) : oddZ (z + 1) = !oddZ z := by
  unfold oddZ; cases h : decide (z % 2 ≠ 0) <;> simp_all <;> omega

private lemma oddZ_sub_one (z : ℤ) : oddZ (z - 1) = !oddZ z := by
  unfold oddZ; cases h : decide (z % 2 ≠ 0) <;> simp_all <;> omega

private lemma xor_not_left (a b : Bool) : xor (!a) b = !(xor a b) := by
  cases a <;> cases b <;> rfl

private lemma xor_not_right (a b : Bool) : xor a (!b) = !(xor a b) := by
  cases a <;> cases b <;> rfl

private lemma stepState_invBit {m : ℕ} (st : State m) (s : Step)
    (hinv : ∀ i j : Fin (m + 2), i < j →
      invBit st.p i j = xor (st.swPair i j) (oddZ (st.w i + st.w j))) :
    ∀ i j : Fin (m + 2), i < j →
      invBit (stepState st s).p i j =
        xor ((stepState st s).swPair i j) (oddZ ((stepState st s).w i + (stepState st s).w j)) := by
  intro i j hij
  have hne : i ≠ j := ne_of_lt hij
  have hcur := hinv i j hij
  set x := st.p.symm i
  set y := st.p.symm j
  have hxy : x ≠ y := fun h => hne (st.p.symm.injective h)
  cases s with
  | X =>
    have hdec : invBit (stepState st Step.X).p i j =
        decide (Equiv.swap (0 : Fin (m + 2)) 1 y < Equiv.swap 0 1 x) := by
      unfold invBit
      apply decide_eq_decide.mpr
      have hx' : (stepState st Step.X).p.symm i = Equiv.swap 0 1 x := by
        change (st.p * Equiv.swap 0 1).symm i = _
        rw [perm_mul_symm_apply, Equiv.symm_swap]
      have hy' : (stepState st Step.X).p.symm j = Equiv.swap 0 1 y := by
        change (st.p * Equiv.swap 0 1).symm j = _
        rw [perm_mul_symm_apply, Equiv.symm_swap]
      rw [hx', hy']
    rw [hdec]
    simp only [stepState]
    unfold invBit at hcur
    by_cases hp : ({i, j} : Finset (Fin (m + 2))) = {st.p 0, st.p 1}
    · rw [if_pos hp]
      have hmem : (i = st.p 0 ∧ j = st.p 1) ∨ (i = st.p 1 ∧ j = st.p 0) := by
        have hi : i ∈ ({st.p 0, st.p 1} : Finset (Fin (m + 2))) := by rw [← hp]; simp
        have hj : j ∈ ({st.p 0, st.p 1} : Finset (Fin (m + 2))) := by rw [← hp]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hne
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hx0 : x = 0 := by simp [x]
        have hy1 : y = 1 := by simp [y]
        have hlhs : decide (Equiv.swap (0 : Fin (m + 2)) 1 y < Equiv.swap 0 1 x) = true := by
          rw [hx0, hy1, Equiv.swap_apply_right, Equiv.swap_apply_left]
          exact decide_eq_true (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_one]; omega)
        have hcur' : false = xor (st.swPair (st.p 0) (st.p 1)) (oddZ (st.w (st.p 0) + st.w (st.p 1))) := by
          have hf : decide (y < x) = false := by
            rw [hx0, hy1]
            exact decide_eq_false (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_one]; omega)
          exact hf.symm.trans hcur
        rw [hlhs, xor_not_left, ← hcur']
        rfl
      · have hx1 : x = 1 := by simp [x]
        have hy0 : y = 0 := by simp [y]
        have hlhs : decide (Equiv.swap (0 : Fin (m + 2)) 1 y < Equiv.swap 0 1 x) = false := by
          rw [hx1, hy0, Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact decide_eq_false (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_one]; omega)
        have hcur' : true = xor (st.swPair (st.p 1) (st.p 0)) (oddZ (st.w (st.p 1) + st.w (st.p 0))) := by
          have ht : decide (y < x) = true := by
            rw [hx1, hy0]
            exact decide_eq_true (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_one]; omega)
          exact ht.symm.trans hcur
        rw [hlhs, xor_not_left, ← hcur']
        rfl
    · rw [if_neg hp]
      have hnotboth : ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) := by
        rintro (⟨hx0, hy1⟩ | ⟨hx1, hy0⟩)
        · apply hp
          have hi : i = st.p 0 := (Equiv.symm_apply_eq st.p).mp hx0
          have hj : j = st.p 1 := (Equiv.symm_apply_eq st.p).mp hy1
          rw [hi, hj]
        · apply hp
          have hi : i = st.p 1 := (Equiv.symm_apply_eq st.p).mp hx1
          have hj : j = st.p 0 := (Equiv.symm_apply_eq st.p).mp hy0
          rw [hi, hj, Finset.pair_comm]
      have heq_lt : decide (Equiv.swap (0 : Fin (m + 2)) 1 y < Equiv.swap 0 1 x) =
          decide (y < x) := by
        apply decide_eq_decide.mpr
        by_cases hx0 : x = 0
        · have hy1 : y ≠ 1 := fun hy1 => hnotboth (Or.inl ⟨hx0, hy1⟩)
          have hy0 : y ≠ 0 := fun hy0 => hxy (hx0.trans hy0.symm)
          rw [hx0, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy0 hy1]
          simp only [Fin.lt_def, Fin.val_zero, Fin.val_one]
          have hyne0 : y.val ≠ 0 := fun h => hy0 (Fin.ext h)
          have hyne1 : y.val ≠ 1 := fun h => hy1 (Fin.ext h)
          omega
        · by_cases hx1 : x = 1
          · have hy0 : y ≠ 0 := fun hy0 => hnotboth (Or.inr ⟨hx1, hy0⟩)
            have hy1 : y ≠ 1 := fun hy1 => hxy (hx1.trans hy1.symm)
            rw [hx1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy0 hy1]
            simp only [Fin.lt_def, Fin.val_zero, Fin.val_one]
            have hyne0 : y.val ≠ 0 := fun h => hy0 (Fin.ext h)
            have hyne1 : y.val ≠ 1 := fun h => hy1 (Fin.ext h)
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]
            by_cases hy0 : y = 0
            · rw [hy0, Equiv.swap_apply_left]
              simp only [Fin.lt_def, Fin.val_zero, Fin.val_one]
              have hxne0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
              have hxne1 : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
              omega
            · by_cases hy1 : y = 1
              · rw [hy1, Equiv.swap_apply_right]
                simp only [Fin.lt_def, Fin.val_zero, Fin.val_one]
                have hxne0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
                have hxne1 : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
                omega
              · rw [Equiv.swap_apply_of_ne_of_ne hy0 hy1]
      rw [heq_lt]
      exact hcur
  | L =>
    have hdec : invBit (stepState st Step.L).p i j =
        decide ((finRotate (m + 2))⁻¹ y < (finRotate (m + 2))⁻¹ x) := by
      unfold invBit
      apply decide_eq_decide.mpr
      rfl
    rw [hdec]
    simp only [stepState]
    unfold invBit at hcur
    change decide (y < x) = _ at hcur
    have hvalx := finRotate_inv_val m x
    have hvaly := finRotate_inv_val m y
    have hneval : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    by_cases hx0 : x.val = 0
    · have hy0 : y.val ≠ 0 := fun h => hneval (hx0.trans h.symm)
      have hlt1 : ¬ y < x := by simp only [Fin.lt_def, hx0]; omega
      have hlt2 : (finRotate (m + 2))⁻¹ y < (finRotate (m + 2))⁻¹ x := by
        simp only [Fin.lt_def, hvalx, hvaly, if_pos hx0, if_neg hy0]
        have := y.isLt; omega
      rw [if_pos hx0, if_neg hy0, add_zero,
        show st.w i + 1 + st.w j = (st.w i + st.w j) + 1 by ring,
        oddZ_add_one, xor_not_right]
      rw [decide_eq_false hlt1] at hcur
      rw [decide_eq_true hlt2, ← hcur]
      rfl
    · by_cases hy0 : y.val = 0
      · have hlt1 : y < x := by simp only [Fin.lt_def, hy0]; omega
        have hlt2 : ¬ (finRotate (m + 2))⁻¹ y < (finRotate (m + 2))⁻¹ x := by
          simp only [Fin.lt_def, hvalx, hvaly, if_neg hx0, if_pos hy0]
          have := x.isLt; omega
        rw [if_neg hx0, if_pos hy0, add_zero,
          show st.w i + (st.w j + 1) = (st.w i + st.w j) + 1 by ring,
          oddZ_add_one, xor_not_right]
        rw [decide_eq_true hlt1] at hcur
        rw [decide_eq_false hlt2, ← hcur]
        rfl
      · rw [if_neg hx0, if_neg hy0, add_zero, add_zero]
        have heq_lt : decide ((finRotate (m + 2))⁻¹ y < (finRotate (m + 2))⁻¹ x) =
            decide (y < x) := by
          apply decide_eq_decide.mpr
          simp only [Fin.lt_def, hvalx, hvaly, if_neg hx0, if_neg hy0]
          omega
        rw [heq_lt]
        exact hcur
  | R =>
    have hdec : invBit (stepState st Step.R).p i j =
        decide (finRotate (m + 2) y < finRotate (m + 2) x) := by
      unfold invBit
      apply decide_eq_decide.mpr
      rfl
    rw [hdec]
    simp only [stepState]
    unfold invBit at hcur
    change decide (y < x) = _ at hcur
    have hvalx := finRotate_val m x
    have hvaly := finRotate_val m y
    have hneval : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have hxlt := x.isLt
    have hylt := y.isLt
    by_cases hxm : x.val = m + 1
    · have hym : y.val ≠ m + 1 := fun h => hneval (hxm.trans h.symm)
      have hlt1 : y < x := by simp only [Fin.lt_def, hxm]; omega
      have hlt2 : ¬ finRotate (m + 2) y < finRotate (m + 2) x := by
        simp only [Fin.lt_def, hvalx, hvaly, if_pos hxm, if_neg hym]
        omega
      rw [if_pos hxm, if_neg hym, sub_zero,
        show st.w i - 1 + st.w j = (st.w i + st.w j) - 1 by ring,
        oddZ_sub_one, xor_not_right]
      rw [decide_eq_true hlt1] at hcur
      rw [decide_eq_false hlt2, ← hcur]
      rfl
    · by_cases hym : y.val = m + 1
      · have hlt1 : ¬ y < x := by simp only [Fin.lt_def, hym]; omega
        have hlt2 : finRotate (m + 2) y < finRotate (m + 2) x := by
          simp only [Fin.lt_def, hvalx, hvaly, if_neg hxm, if_pos hym]
          omega
        rw [if_neg hxm, if_pos hym, sub_zero,
          show st.w i + (st.w j - 1) = (st.w i + st.w j) - 1 by ring,
          oddZ_sub_one, xor_not_right]
        rw [decide_eq_false hlt1] at hcur
        rw [decide_eq_true hlt2, ← hcur]
        rfl
      · rw [if_neg hxm, if_neg hym, sub_zero, sub_zero]
        have heq_lt : decide (finRotate (m + 2) y < finRotate (m + 2) x) = decide (y < x) := by
          apply decide_eq_decide.mpr
          simp only [Fin.lt_def, hvalx, hvaly, if_neg hxm, if_neg hym]
          omega
        rw [heq_lt]
        exact hcur

private lemma run_invBit {m : ℕ} (st : State m) (u : List Step)
    (hinv : ∀ i j : Fin (m + 2), i < j →
      invBit st.p i j = xor (st.swPair i j) (oddZ (st.w i + st.w j))) :
    ∀ i j : Fin (m + 2), i < j →
      invBit (run st u).p i j =
        xor ((run st u).swPair i j) (oddZ ((run st u).w i + (run st u).w j)) := by
  induction u generalizing st with
  | nil => exact hinv
  | cons s u ih => exact ih _ (stepState_invBit st s hinv)

private structure TrackInv {m : ℕ} (st : State m) : Prop where
  sw_mem : ∀ i j : Fin (m + 2), st.swPair i j = true → ({i, j} : Finset (Fin (m + 2))) ∈ st.swapped
  sw_card : st.swapped.card ≤ st.sw
  cur_vis : ({st.p 0, st.p 1} : Finset (Fin (m + 2))) ∈ st.visited
  sub_vis : st.swapped ⊆ st.visited
  vis_card : st.visited.card ≤ st.rot + 1

private lemma init_trackInv (m : ℕ) : TrackInv (initState m) where
  sw_mem := by simp [initState]
  sw_card := by simp [initState]
  cur_vis := by simp [initState]
  sub_vis := by simp [initState]
  vis_card := by simp [initState]

private lemma stepState_trackInv {m : ℕ} {st : State m} (h : TrackInv st) (s : Step) :
    TrackInv (stepState st s) := by
  cases s with
  | X =>
    refine ⟨?_, ?_, ?_, ?_, h.vis_card⟩
    · intro i j hij
      simp only [stepState] at hij ⊢
      by_cases hp : ({i, j} : Finset (Fin (m + 2))) = {st.p 0, st.p 1}
      · rw [hp]; exact Finset.mem_insert_self _ _
      · rw [if_neg hp] at hij
        exact Finset.mem_insert_of_mem (h.sw_mem i j hij)
    · simp only [stepState]
      calc (insert ({st.p 0, st.p 1} : Finset (Fin (m + 2))) st.swapped).card
          ≤ st.swapped.card + 1 := Finset.card_insert_le _ _
        _ ≤ st.sw + 1 := Nat.add_le_add_right h.sw_card 1
    · simp only [stepState]
      have h0 : (st.p * Equiv.swap (0 : Fin (m + 2)) 1) 0 = st.p 1 := by simp
      have h1 : (st.p * Equiv.swap (0 : Fin (m + 2)) 1) 1 = st.p 0 := by simp
      rw [h0, h1, Finset.pair_comm]
      exact h.cur_vis
    · simp only [stepState]
      exact Finset.insert_subset h.cur_vis h.sub_vis
  | L =>
    refine ⟨h.sw_mem, h.sw_card, ?_, ?_, ?_⟩
    · simp only [stepState]; exact Finset.mem_insert_self _ _
    · simp only [stepState]
      exact Finset.Subset.trans h.sub_vis (Finset.subset_insert _ _)
    · simp only [stepState]
      calc (insert ({(st.p * finRotate (m + 2)) 0, (st.p * finRotate (m + 2)) 1} :
            Finset (Fin (m + 2))) st.visited).card
          ≤ st.visited.card + 1 := Finset.card_insert_le _ _
        _ ≤ st.rot + 1 + 1 := Nat.add_le_add_right h.vis_card 1
  | R =>
    refine ⟨h.sw_mem, h.sw_card, ?_, ?_, ?_⟩
    · simp only [stepState]; exact Finset.mem_insert_self _ _
    · simp only [stepState]
      exact Finset.Subset.trans h.sub_vis (Finset.subset_insert _ _)
    · simp only [stepState]
      calc (insert ({(st.p * (finRotate (m + 2))⁻¹) 0, (st.p * (finRotate (m + 2))⁻¹) 1} :
            Finset (Fin (m + 2))) st.visited).card
          ≤ st.visited.card + 1 := Finset.card_insert_le _ _
        _ ≤ st.rot + 1 + 1 := Nat.add_le_add_right h.vis_card 1

private lemma run_trackInv {m : ℕ} {st : State m} (h : TrackInv st) (u : List Step) :
    TrackInv (run st u) := by
  induction u generalizing st with
  | nil => exact h
  | cons s u ih => exact ih (stepState_trackInv h s)

/-! ### Part 6: Unmixed-word invariance and `n = 4` sign parity -/

private def HasMixed {m : ℕ} (col : Fin (m + 2) → Bool) (st : State m) (u : List Step) : Prop :=
  ∃ k ≤ u.length, col ((run st (u.take k)).p 0) ≠ col ((run st (u.take k)).p 1)

private lemma no_mixed_swapped {m : ℕ} (col : Fin (m + 2) → Bool) (c : Bool)
    (st : State m) (u : List Step)
    (h0 : col (st.p 0) = c)
    (hsw : ∀ x y : Fin (m + 2), ({x, y} : Finset (Fin (m + 2))) ∈ st.swapped →
      col x = c ∧ col y = c)
    (hnm : ¬ HasMixed col st u) :
    ∀ x y : Fin (m + 2), ({x, y} : Finset (Fin (m + 2))) ∈ (run st u).swapped →
      col x = c ∧ col y = c := by
  induction u generalizing st with
  | nil => exact hsw
  | cons s u ih =>
    have hcur : col (st.p 0) = col (st.p 1) := by
      by_contra hne
      exact hnm ⟨0, Nat.zero_le _, hne⟩
    have h1 : col (st.p 1) = c := hcur.symm.trans h0
    have hnm' : ¬ HasMixed col (stepState st s) u := by
      rintro ⟨k, hk, hne⟩
      apply hnm
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
      simpa [List.take_succ_cons, run_cons] using hne
    have hnext0 : col ((stepState st s).p 0) = c := by
      cases s with
      | X =>
        have : (stepState st Step.X).p 0 = st.p 1 := by simp [stepState]
        rw [this]; exact h1
      | L =>
        have hrot : finRotate (m + 2) (0 : Fin (m + 2)) = 1 := by
          apply Fin.ext; rw [finRotate_val]; simp
        have : (stepState st Step.L).p 0 = st.p 1 := by
          simp [stepState, Equiv.Perm.mul_apply, hrot]
        rw [this]; exact h1
      | R =>
        have hrot : (finRotate (m + 2))⁻¹ (1 : Fin (m + 2)) = 0 := by
          apply Fin.ext; rw [finRotate_inv_val]; simp
        have hp1 : (stepState st Step.R).p 1 = st.p 0 := by
          simp [stepState, Equiv.Perm.mul_apply, hrot]
        have hcur1 : col ((stepState st Step.R).p 0) = col ((stepState st Step.R).p 1) := by
          by_contra hne
          exact hnm' ⟨0, Nat.zero_le _, hne⟩
        rw [hcur1, hp1]
        exact h0
    have hsw' : ∀ x y : Fin (m + 2),
        ({x, y} : Finset (Fin (m + 2))) ∈ (stepState st s).swapped →
        col x = c ∧ col y = c := by
      intro x y hxy
      cases s with
      | X =>
        simp only [stepState, Finset.mem_insert] at hxy
        rcases hxy with heq | hmem
        · have hx : x ∈ ({st.p 0, st.p 1} : Finset (Fin (m + 2))) := by rw [← heq]; simp
          have hy : y ∈ ({st.p 0, st.p 1} : Finset (Fin (m + 2))) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          constructor
          · rcases hx with rfl | rfl <;> assumption
          · rcases hy with rfl | rfl <;> assumption
        · exact hsw x y hmem
      | L => exact hsw x y hxy
      | R => exact hsw x y hxy
    exact ih (stepState st s) hnext0 hsw' hnm'

private lemma step_sign_four (s : Step) : Equiv.Perm.sign (Step.perm 2 s) = -1 := by
  cases s <;> decide

private lemma pstar_sign_four : Equiv.Perm.sign (pstar 2) = 1 := by
  decide

private lemma word_even_four (u : List Step) (hp : (u.map (Step.perm 2)).prod = pstar 2) :
    u.length % 2 = 0 := by
  have hsign : ∀ v : List Step, Equiv.Perm.sign (v.map (Step.perm 2)).prod = (-1 : ℤˣ) ^ v.length := by
    intro v
    induction v with
    | nil => simp
    | cons s v ih =>
      simp [map_mul, step_sign_four, ih, pow_succ']
  have h1 : (-1 : ℤˣ) ^ u.length = 1 := by
    rw [← hsign u, hp, pstar_sign_four]
  by_contra hodd
  have hmod : u.length % 2 = 1 := by omega
  have hneg : (-1 : ℤˣ) ^ u.length = -1 := by
    rw [← Nat.div_add_mod u.length 2, hmod, pow_add, pow_mul]
    simp
  rw [hneg] at h1
  exact absurd h1 (by decide)

/-! ### Part 7: Main lower bound for any word realizing `pstar m` -/

private lemma card_powersetCard_two_le {m : ℕ} (A B : Finset (Fin (m + 2)))
    (hdisj : Disjoint A B) (swapped : Finset (Finset (Fin (m + 2))))
    (hA : ∀ i j : Fin (m + 2), i ∈ A → j ∈ A → i < j → ({i, j} : Finset (Fin (m + 2))) ∈ swapped)
    (hB : ∀ i j : Fin (m + 2), i ∈ B → j ∈ B → i < j → ({i, j} : Finset (Fin (m + 2))) ∈ swapped) :
    A.card * (A.card - 1) + B.card * (B.card - 1) ≤ 2 * swapped.card := by
  have hsubA : A.powersetCard 2 ⊆ swapped := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨hsub, hcard⟩ := hs
    rw [Finset.card_eq_two] at hcard
    obtain ⟨a, b, hab, rfl⟩ := hcard
    have ha : a ∈ A := hsub (by simp)
    have hb : b ∈ A := hsub (by simp)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hA a b ha hb hlt
    · rw [Finset.pair_comm]; exact hA b a hb ha hgt
  have hsubB : B.powersetCard 2 ⊆ swapped := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨hsub, hcard⟩ := hs
    rw [Finset.card_eq_two] at hcard
    obtain ⟨a, b, hab, rfl⟩ := hcard
    have ha : a ∈ B := hsub (by simp)
    have hb : b ∈ B := hsub (by simp)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hB a b ha hb hlt
    · rw [Finset.pair_comm]; exact hB b a hb ha hgt
  have hdisj2 : Disjoint (A.powersetCard 2) (B.powersetCard 2) := by
    rw [Finset.disjoint_left]
    intro s hsA hsB
    rw [Finset.mem_powersetCard] at hsA hsB
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact Finset.disjoint_left.mp hdisj (hsA.1 hx) (hsB.1 hx)
  have hle : A.card.choose 2 + B.card.choose 2 ≤ swapped.card := by
    rw [← Finset.card_powersetCard 2 A, ← Finset.card_powersetCard 2 B,
      ← Finset.card_union_of_disjoint hdisj2]
    exact Finset.card_le_card (Finset.union_subset hsubA hsubB)
  have hchoose (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨r * (k - 1), ?_⟩
      rw [hr]; ring
    · refine ⟨k * r, ?_⟩
      have : k - 1 = 2 * r := by omega
      rw [this]; ring
  have h2 := Nat.mul_le_mul_left 2 hle
  rw [Nat.mul_add, hchoose, hchoose] at h2
  exact h2

private lemma word_lower (m : ℕ) (hm : 2 ≤ m) (u : List Step)
    (hp : (u.map (Step.perm m)).prod = pstar m) :
    (m + 2) * (m + 1) ≤ 2 * u.length := by
  let stE := run (initState m) u
  have hpE : stE.p = pstar m := by
    simpa [stE, initState] using run_p (initState m) u |>.trans (by simp [initState, hp])
  have hlenE : stE.rot + stE.sw = u.length := by
    simpa [stE, initState] using run_len (initState m) u
  have hh_init : ∀ j : Fin (m + 2),
      hVal ((initState m).p.symm j) - hVal j =
        -(initState m).r + (initState m).d j + ((m : ℤ) + 1) * (initState m).w j := by
    intro j
    show hVal ((1 : P m).symm j) - hVal j = -(0 : ℤ) + 0 + ((m : ℤ) + 1) * 0
    have h1 : (1 : P m).symm j = j := rfl
    rw [h1]
    ring
  have hhE : ∀ j : Fin (m + 2),
      hVal (stE.p.symm j) - hVal j = -stE.r + stE.d j + ((m : ℤ) + 1) * stE.w j :=
    run_h (initState m) u hh_init
  have hinv_init : ∀ i j : Fin (m + 2), i < j →
      invBit (initState m).p i j =
        xor ((initState m).swPair i j) (oddZ ((initState m).w i + (initState m).w j)) := by
    intro i j hij
    have h1 : invBit (initState m).p i j = false := by
      unfold invBit
      apply decide_eq_false
      change ¬ j < i
      exact not_lt.mpr (le_of_lt hij)
    rw [h1]
    simp [initState, oddZ]
  have hinvE : ∀ i j : Fin (m + 2), i < j →
      invBit stE.p i j = xor (stE.swPair i j) (oddZ (stE.w i + stE.w j)) :=
    run_invBit (initState m) u hinv_init
  have htrE : TrackInv stE := run_trackInv (init_trackInv m) u
  let e : Fin (m + 2) → ℤ := fun j => if 2 ≤ j.val then 1 else 0
  let t : Fin (m + 2) → ℤ := fun j => e j - stE.w j
  let col : Fin (m + 2) → Bool := fun j => decide (t j % 2 = 0)
  have h_pstar_h : ∀ j : Fin (m + 2),
      hVal (stE.p.symm j) = ((m : ℤ) + 1) * e j - hVal j := by
    intro j
    rw [hpE, pstar_symm]
    unfold hVal e
    rw [pstar_val]
    have hlt := j.isLt
    split_ifs <;> omega
  have hdE : ∀ j : Fin (m + 2),
      stE.d j = stE.r - 2 * hVal j + ((m : ℤ) + 1) * t j := by
    intro j
    have h1 := hhE j
    have h2 := h_pstar_h j
    dsimp only [t]
    linarith
  have h_pstar_inv : ∀ i j : Fin (m + 2), i < j →
      invBit stE.p i j = oddZ (1 + e i + e j) := by
    intro i j hij
    rw [hpE]
    unfold invBit oddZ e
    rw [pstar_symm]
    apply decide_eq_decide.mpr
    rw [Fin.lt_def, pstar_val, pstar_val]
    have hlt_ij : i.val < j.val := hij
    have hlt_j := j.isLt
    split_ifs <;> omega
  have hsame_swap : ∀ i j : Fin (m + 2), i < j → col i = col j →
      ({i, j} : Finset (Fin (m + 2))) ∈ stE.swapped := by
    intro i j hij hcol
    apply htrE.sw_mem i j
    have h1 := hinvE i j hij
    have h2 := h_pstar_inv i j hij
    rw [h2] at h1
    have hmod : (e i - stE.w i) % 2 = (e j - stE.w j) % 2 := by
      dsimp only [col, t] at hcol
      have hiff := decide_eq_decide.mp hcol
      omega
    have hopp : oddZ (1 + e i + e j) = !oddZ (stE.w i + stE.w j) := by
      unfold oddZ
      cases h : decide ((stE.w i + stE.w j) % 2 ≠ 0) <;> simp_all <;> omega
    rw [hopp] at h1
    cases hsp : stE.swPair i j
    · rw [hsp] at h1
      cases h0 : oddZ (stE.w i + stE.w j) <;> simp [h0] at h1
    · rfl
  let A : Finset (Fin (m + 2)) := Finset.univ.filter (fun j => col j = true)
  let B : Finset (Fin (m + 2)) := Finset.univ.filter (fun j => col j = false)
  have hAB_card : A.card + B.card = m + 2 := by
    have h1 : B = Finset.univ.filter (fun j => ¬ col j = true) := by
      ext j; simp [B]
    rw [h1, Finset.card_filter_add_card_filter_not]
    simp
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hjA hjB
    rw [hjA] at hjB
    exact Bool.noConfusion hjB
  have hsw_lb : A.card * (A.card - 1) + B.card * (B.card - 1) ≤ 2 * stE.swapped.card := by
    refine card_powersetCard_two_le A B hdisj stE.swapped ?_ ?_
    · intro i j hi hj hij
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hsame_swap i j hij (hi.trans hj.symm)
    · intro i j hi hj hij
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hsame_swap i j hij (hi.trans hj.symm)
  by_cases hmix : HasMixed col (initState m) u
  · obtain ⟨k, _, hcol_k⟩ := hmix
    let stK := run (initState m) (u.take k)
    have hcol_k' : col (stK.p 0) ≠ col (stK.p 1) := hcol_k
    have hsplit : run stK (u.drop k) = stE := by
      dsimp only [stK, stE]
      rw [← run_append, List.take_append_drop]
    have hrot1 : ∑ j : Fin (m + 2), (stK.d j).natAbs ≤ stK.rot := by
      have h := run_d_rot (initState m) (u.take k)
      simpa [stK, initState] using h
    have hrot2 : (∑ j : Fin (m + 2), (stE.d j - stK.d j).natAbs) + stK.rot ≤ stE.rot := by
      have h := run_d_rot stK (u.drop k)
      rwa [hsplit] at h
    let x : Fin (m + 2) → ℤ := fun j => 2 * (hVal j + stK.d j) - stE.r - ((m : ℤ) + 1) * t j
    have hx_eq : ∀ j : Fin (m + 2), x j = 2 * stK.d j - stE.d j := by
      intro j
      dsimp only [x]
      linarith [hdE j]
    have hrot_sum : ∑ j : Fin (m + 2), (x j).natAbs ≤ stE.rot := by
      have htri : ∑ j : Fin (m + 2), (x j).natAbs ≤
          (∑ j : Fin (m + 2), (stK.d j).natAbs) +
          (∑ j : Fin (m + 2), (stE.d j - stK.d j).natAbs) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j _
        rw [hx_eq j]
        have heq : 2 * stK.d j - stE.d j = stK.d j + (-(stE.d j - stK.d j)) := by ring
        rw [heq]
        calc (stK.d j + -(stE.d j - stK.d j)).natAbs
            ≤ (stK.d j).natAbs + (-(stE.d j - stK.d j)).natAbs := Int.natAbs_add_le _ _
          _ = (stK.d j).natAbs + (stE.d j - stK.d j).natAbs := by rw [Int.natAbs_neg]
      omega
    have hhK : ∀ j : Fin (m + 2),
        hVal (stK.p.symm j) - hVal j = -stK.r + stK.d j + ((m : ℤ) + 1) * stK.w j :=
      run_h (initState m) (u.take k) hh_init
    have hinj_color : ∀ j1 j2 : Fin (m + 2), col j1 = col j2 → x j1 = x j2 → j1 = j2 := by
      intro j1 j2 hcj hxeq
      have hmodt : t j1 % 2 = t j2 % 2 := by
        dsimp only [col] at hcj
        have hiff := decide_eq_decide.mp hcj
        omega
      have h1 := hhK j1
      have h2 := hhK j2
      dsimp only [x] at hxeq
      obtain ⟨q, hq⟩ : ∃ q : ℤ, t j1 - t j2 = 2 * q := ⟨(t j1 - t j2) / 2, by omega⟩
      have hphi : (hVal j1 + stK.d j1) - (hVal j2 + stK.d j2) = ((m : ℤ) + 1) * q := by
        have hmul : 2 * ((hVal j1 + stK.d j1) - (hVal j2 + stK.d j2)) =
            2 * (((m : ℤ) + 1) * q) := by
          calc 2 * ((hVal j1 + stK.d j1) - (hVal j2 + stK.d j2))
              = ((m : ℤ) + 1) * (t j1 - t j2) := by linarith
            _ = 2 * (((m : ℤ) + 1) * q) := by rw [hq]; ring
        omega
      have hdiff_h : hVal (stK.p.symm j1) - hVal (stK.p.symm j2) =
          ((m : ℤ) + 1) * (q + stK.w j1 - stK.w j2) := by
        linarith
      have hb1 : 0 ≤ hVal (stK.p.symm j1) ∧ hVal (stK.p.symm j1) ≤ m := by
        unfold hVal; have := (stK.p.symm j1).isLt; omega
      have hb2 : 0 ≤ hVal (stK.p.symm j2) ∧ hVal (stK.p.symm j2) ≤ m := by
        unfold hVal; have := (stK.p.symm j2).isLt; omega
      have hzero : q + stK.w j1 - stK.w j2 = 0 := by
        by_contra hnz
        rcases lt_or_gt_of_ne hnz with hlt | hgt
        · nlinarith only [hb1, hb2, hdiff_h, hlt]
        · nlinarith only [hb1, hb2, hdiff_h, hgt]
      have hh_eq : hVal (stK.p.symm j1) = hVal (stK.p.symm j2) := by
        rw [hzero, mul_zero] at hdiff_h
        omega
      unfold hVal at hh_eq
      set y1 := stK.p.symm j1
      set y2 := stK.p.symm j2
      by_cases hy : y1 = y2
      · exact stK.p.symm.injective hy
      · have hne_val : y1.val ≠ y2.val := fun h => hy (Fin.ext h)
        have h01 : (y1 = 0 ∧ y2 = 1) ∨ (y1 = 1 ∧ y2 = 0) := by
          have : (y1.val = 0 ∧ y2.val = 1) ∨ (y1.val = 1 ∧ y2.val = 0) := by omega
          rcases this with ⟨a0, b1⟩ | ⟨a1, b0⟩
          · exact Or.inl ⟨Fin.ext a0, Fin.ext b1⟩
          · exact Or.inr ⟨Fin.ext a1, Fin.ext b0⟩
        rcases h01 with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
        · have hj1 : j1 = stK.p 0 := (Equiv.symm_apply_eq stK.p).mp hy1
          have hj2 : j2 = stK.p 1 := (Equiv.symm_apply_eq stK.p).mp hy2
          rw [hj1, hj2] at hcj
          exact absurd hcj hcol_k'
        · have hj1 : j1 = stK.p 1 := (Equiv.symm_apply_eq stK.p).mp hy1
          have hj2 : j2 = stK.p 0 := (Equiv.symm_apply_eq stK.p).mp hy2
          rw [hj1, hj2] at hcj
          exact absurd hcj.symm hcol_k'
    have hinjA : Set.InjOn x (A : Set (Fin (m + 2))) := by
      intro j1 hj1 j2 hj2 heq
      have h1 : col j1 = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hj1)).2
      have h2 : col j2 = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hj2)).2
      exact hinj_color j1 j2 (h1.trans h2.symm) heq
    have hinjB : Set.InjOn x (B : Set (Fin (m + 2))) := by
      intro j1 hj1 j2 hj2 heq
      have h1 : col j1 = false := (Finset.mem_filter.mp (Finset.mem_coe.mp hj1)).2
      have h2 : col j2 = false := (Finset.mem_filter.mp (Finset.mem_coe.mp hj2)).2
      exact hinj_color j1 j2 (h1.trans h2.symm) heq
    have hsum_split :
        ∑ j : Fin (m + 2), (x j).natAbs =
          (∑ z ∈ A.image x, z.natAbs) + (∑ z ∈ B.image x, z.natAbs) := by
      have h1 : ∑ j : Fin (m + 2), (x j).natAbs =
          (∑ j ∈ A, (x j).natAbs) + (∑ j ∈ B, (x j).natAbs) := by
        have hB : B = Finset.univ.filter (fun j => ¬ col j = true) := by
          ext j; simp [B]
        rw [hB, Finset.sum_filter_add_sum_filter_not]
      rw [h1, Finset.sum_image hinjA, Finset.sum_image hinjB]
    have hcardA : (A.image x).card = A.card := Finset.card_image_of_injOn hinjA
    have hcardB : (B.image x).card = B.card := Finset.card_image_of_injOn hinjB
    have hparA : ∀ z ∈ A.image x, z % 2 = (-stE.r) % 2 := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨j, hj, rfl⟩ := hz
      have ht0 : t j % 2 = 0 := of_decide_eq_true (Finset.mem_filter.mp hj).2
      let q : ℤ := t j / 2
      have htq : t j = 2 * q := by omega
      have hrep : x j = 2 * (hVal j + stK.d j - ((m : ℤ) + 1) * q) + (-stE.r) := by
        dsimp only [x]
        rw [htq]; ring
      rw [hrep]
      omega
    have hparB : ∀ z ∈ B.image x, z % 2 = (-stE.r - ((m : ℤ) + 1)) % 2 := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨j, hj, rfl⟩ := hz
      have ht1 : t j % 2 = 1 := by
        have hne : ¬ t j % 2 = 0 := of_decide_eq_false (Finset.mem_filter.mp hj).2
        omega
      let q : ℤ := t j / 2
      have htq : t j = 2 * q + 1 := by omega
      have hrep : x j = 2 * (hVal j + stK.d j - ((m : ℤ) + 1) * q) +
          (-stE.r - ((m : ℤ) + 1)) := by
        dsimp only [x]
        rw [htq]; ring
      rw [hrep]
      omega
    have hrot_ab : A.card * B.card ≤ stE.rot := by
      set SA := ∑ z ∈ A.image x, z.natAbs
      set SB := ∑ z ∈ B.image x, z.natAbs
      have hS : SA + SB ≤ stE.rot := by omega
      have hA_eo :
          (A.card ^ 2 ≤ 2 * SA + A.card % 2 ∧ (-stE.r) % 2 = 0) ∨
          (A.card ^ 2 + A.card % 2 ≤ 2 * SA ∧ (-stE.r) % 2 = 1) := by
        rcases show (-stE.r) % 2 = 0 ∨ (-stE.r) % 2 = 1 by omega with h0 | h1
        · left
          refine ⟨?_, h0⟩
          have := sum_natAbs_even (A.image x) (fun z hz => (hparA z hz).trans h0)
          rwa [hcardA] at this
        · right
          refine ⟨?_, h1⟩
          have := sum_natAbs_odd (A.image x) (fun z hz => (hparA z hz).trans h1)
          rwa [hcardA] at this
      have hB_eo :
          (B.card ^ 2 ≤ 2 * SB + B.card % 2 ∧ (-stE.r - ((m : ℤ) + 1)) % 2 = 0) ∨
          (B.card ^ 2 + B.card % 2 ≤ 2 * SB ∧ (-stE.r - ((m : ℤ) + 1)) % 2 = 1) := by
        rcases show (-stE.r - ((m : ℤ) + 1)) % 2 = 0 ∨
            (-stE.r - ((m : ℤ) + 1)) % 2 = 1 by omega with h0 | h1
        · left
          refine ⟨?_, h0⟩
          have := sum_natAbs_even (B.image x) (fun z hz => (hparB z hz).trans h0)
          rwa [hcardB] at this
        · right
          refine ⟨?_, h1⟩
          have := sum_natAbs_odd (B.image x) (fun z hz => (hparB z hz).trans h1)
          rwa [hcardB] at this
      have hab_le := mixed_arith_bound m A.card B.card SA SB stE.r hAB_card hA_eo hB_eo
      omega
    have hsw_ge : A.card * (A.card - 1) + B.card * (B.card - 1) ≤ 2 * stE.sw :=
      le_trans hsw_lb (Nat.mul_le_mul_left 2 htrE.sw_card)
    have hmul : (m + 2) * (m + 1) =
        A.card * (A.card - 1) + B.card * (B.card - 1) + 2 * (A.card * B.card) := by
      rcases Nat.eq_zero_or_pos A.card with hA0 | hApos <;>
      rcases Nat.eq_zero_or_pos B.card with hB0 | hBpos
      · omega
      · have hB : B.card = m + 2 := by omega
        rw [hA0, hB]; simp
      · have hA : A.card = m + 2 := by omega
        rw [hA, hB0]; simp
      · zify [Nat.succ_le_of_lt hApos, Nat.succ_le_of_lt hBpos]
        have hsumZ : (A.card : ℤ) + B.card = m + 2 := by omega
        nlinarith only [hsumZ]
    omega
  · let c0 := col 0
    have hconst : ∀ x y : Fin (m + 2),
        ({x, y} : Finset (Fin (m + 2))) ∈ stE.swapped → col x = c0 ∧ col y = c0 := by
      refine no_mixed_swapped col c0 (initState m) u ?_ ?_ hmix
      · simp [initState, c0]
      · intro x y h; simp [initState] at h
    have hother_le : (Finset.univ.filter (fun j : Fin (m + 2) => col j ≠ c0)).card ≤ 1 := by
      by_contra hgt
      have h2 : 1 < (Finset.univ.filter (fun j : Fin (m + 2) => col j ≠ c0)).card := by omega
      rw [Finset.one_lt_card] at h2
      obtain ⟨i, hi, j, hj, hij⟩ := h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hcol_eq : col i = col j := by
        cases hci : col i <;> cases hcj : col j <;> cases hc0 : c0 <;> simp_all
      have hmem : ({i, j} : Finset (Fin (m + 2))) ∈ stE.swapped := by
        rcases lt_or_gt_of_ne hij with hlt | hgt'
        · exact hsame_swap i j hlt hcol_eq
        · rw [Finset.pair_comm]; exact hsame_swap j i hgt' hcol_eq.symm
      exact hi (hconst i j hmem).1
    have hAB_small : A.card ≤ 1 ∨ B.card ≤ 1 := by
      cases hc0 : c0
      · left
        have heq : A = Finset.univ.filter (fun j : Fin (m + 2) => col j ≠ c0) := by
          ext j; simp [A, hc0]
        rwa [heq]
      · right
        have heq : B = Finset.univ.filter (fun j : Fin (m + 2) => col j ≠ c0) := by
          ext j; simp [B, hc0]
        rwa [heq]
    have hvis_lb : stE.swapped.card ≤ stE.rot + 1 :=
      le_trans (Finset.card_le_card htrE.sub_vis) htrE.vis_card
    have hsw_lb2 : stE.swapped.card ≤ stE.sw := htrE.sw_card
    by_cases hzero : A.card = 0 ∨ B.card = 0
    · rcases hzero with hA0 | hB0
      · have hB : B.card = m + 2 := by omega
        rw [hA0, hB] at hsw_lb
        simp only [Nat.zero_mul, Nat.zero_add] at hsw_lb
        rw [show m + 2 - 1 = m + 1 by omega] at hsw_lb
        omega
      · have hA : A.card = m + 2 := by omega
        rw [hA, hB0] at hsw_lb
        simp only [Nat.zero_mul, Nat.add_zero] at hsw_lb
        rw [show m + 2 - 1 = m + 1 by omega] at hsw_lb
        omega
    · have h1 : (A.card = 1 ∧ B.card = m + 1) ∨ (B.card = 1 ∧ A.card = m + 1) := by omega
      have hd_lb : (m + 1) * m ≤ 2 * stE.swapped.card := by
        rcases h1 with ⟨hA, hB⟩ | ⟨hB, hA⟩ <;> (rw [hA, hB] at hsw_lb; simpa using hsw_lb)
      by_cases hm3 : 3 ≤ m
      · nlinarith only [hm3, hd_lb, hvis_lb, hsw_lb2, hlenE]
      · have hm2 : m = 2 := by omega
        subst hm2
        have hge5 : 5 ≤ u.length := by omega
        have heven : u.length % 2 = 0 := word_even_four u hp
        omega

theorem lower (m : ℕ) (hm : 2 ≤ m) :
    (m + 2) * (m + 1) ≤ 2 * len m (finRotate (m + 2) ^ 2 * Fin.revPerm) := by
  have hne : {k | ∃ w : List (P m), w.length = k ∧ (∀ x ∈ w, x ∈ gens m) ∧
      w.prod = finRotate (m + 2) ^ 2 * Fin.revPerm}.Nonempty := by
    obtain ⟨w, hw, hp⟩ := reachable_all m (finRotate (m + 2) ^ 2 * Fin.revPerm)
    exact ⟨w.length, w, rfl, hw, hp⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨w, hlen, hw, hp⟩ := hmem
  obtain ⟨u, hulen, huprod⟩ := lift_word w hw
  have hlb := word_lower m hm u (huprod.trans hp)
  have : len m (finRotate (m + 2) ^ 2 * Fin.revPerm) = w.length := hlen.symm
  omega

end LRXLower
end OMA.S_oeis_a186752

theorem OMA.solution : OMA.R_oeis_a186752_R1.H3 :=
  OMA.S_oeis_a186752.LRXLower.lower
